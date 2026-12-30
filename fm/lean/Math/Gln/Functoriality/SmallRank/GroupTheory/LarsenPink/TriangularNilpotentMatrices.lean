import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.DimensionInequality
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.SesquilinearForm
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
section

open scoped MatrixGroups Matrix
open Module LarsenPink

namespace LarsenPinkRootElements
variable {m : ℕ} {k : Type} [Field k]

def cj (X : GL (Fin m) k) : Mat m k ≃ₐ[k] Mat m k where
  toFun y := X.val * y * X⁻¹.val
  invFun y := X⁻¹.val * y * X.val
  left_inv y := by simp [mul_assoc]
  right_inv y := by simp [mul_assoc]
  map_mul' a b := by simp [mul_assoc]
  map_add' a b := by simp [mul_add, add_mul]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

theorem conjMatrix_apply₂ (X : GL (Fin m) k) (y : Mat m k) : cj X y = X.val * y * X⁻¹.val := rfl

noncomputable def gen (m : ℕ) (k : Type) [Field k] : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) k) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

theorem ev_ev (y : Mat m k) (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) k))
    (R : MvPolynomial (Fin m × Fin m) k) : ev y (ev M R) = ev (M.map (ev y)) R := by
  have := MvPolynomial.comp_aeval (R := k) (fun ij : Fin m × Fin m => M ij.1 ij.2)
    (MvPolynomial.aeval (fun ij : Fin m × Fin m => y ij.1 ij.2))
  exact congrArg (fun f => f R) this

theorem exists_homogeneous_comp_conj (X : GL (Fin m) k) {R : MvPolynomial (Fin m × Fin m) k} {n : ℕ}
    (h : R.IsHomogeneous n) : ∃ R' : MvPolynomial (Fin m × Fin m) k, R'.IsHomogeneous n ∧
      ∀ y, ev y R' = ev (cj X y) R := by
  refine ⟨ev (X.val.map MvPolynomial.C * gen m k * X⁻¹.val.map MvPolynomial.C) R, ?_, fun y => ?_⟩
  · have := h.aeval (fun ij : Fin m × Fin m =>
      (X.val.map MvPolynomial.C * gen m k * X⁻¹.val.map MvPolynomial.C :
        Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) k)) ij.1 ij.2) (n := 1) fun ij => by
        simp only [Matrix.mul_apply]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => ?_
        rw [Matrix.map_apply, mul_comm]
        refine MvPolynomial.IsHomogeneous.C_mul ?_ _
        exact MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ =>
          (MvPolynomial.isHomogeneous_X _ _).C_mul _
    simpa [ev] using this
  · rw [ev_ev]; congr 1
    ext i j
    simp [conjMatrix_apply₂, Matrix.mul_apply, ev, gen]

theorem cnt_conj (Γ : Subgroup (GL (Fin m) k)) (X : GL (Fin m) k) (S : Set (Mat m k)) :
    cnt (Γ.map (MulAut.conj X).toMonoidHom) S = cnt Γ (cj X ⁻¹' S) := by
  unfold cnt
  rw [← Set.ncard_image_of_injective {g | g ∈ Γ ∧ g.val ∈ cj X ⁻¹' S} (MulAut.conj X).injective]
  congr 2
  ext g
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩; exact ⟨a, ⟨ha, h⟩, rfl⟩
  · rintro ⟨a, ⟨ha, h⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, h⟩

theorem conjMatrix_unit (X l : GL (Fin m) k) : cj X l.val = (X * l * X⁻¹).val := rfl

theorem Big.conj {Γ : Subgroup (GL (Fin m) k)} {q E : ℝ} (h : Big Γ q E) (X : GL (Fin m) k) :
    Big (Γ.map (MulAut.conj X).toMonoidHom) q E := by
  have := h.fin
  have fr : ∀ C : Submodule k (Mat m k),
      finrank k (C.comap (cj X).toLinearEquiv.toLinearMap) = finrank k C := fun C => by
    rw [Submodule.comap_equiv_eq_map_symm]; exact LinearEquiv.finrank_map_eq _ _
  have fa : ∀ C : Subalgebra k (Mat m k), finrank k (C.comap (cj X).toAlgHom) = finrank k C :=
    fun C => fr C.toSubmodule
  refine ⟨Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _), ?_, h.q1, ?_, h.E2,
    fun C => ?_, fun C R n hn hR hc => ?_, fun B C s W le nr => ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    simp [h.det1 g hg, X.det_ne_zero]
  · rw [h.card]
    exact congrArg _ (Nat.card_congr (Γ.equivMapOfInjective _ (MulAut.conj X).injective).toEquiv)
  · rw [cnt_conj, ← fr C]; exact h.sub (C.comap (cj X).toLinearEquiv.toLinearMap)
  · obtain ⟨R', h1, h2⟩ := exists_homogeneous_comp_conj X hR
    rw [cnt_conj, ← fr C]
    obtain ⟨c, hc, hc'⟩ := hc
    have := h.hyp (C.comap (cj X).toLinearEquiv.toLinearMap) R' n hn h1
      ⟨(cj X).symm c, by simpa using hc, by rwa [h2, AlgEquiv.apply_symm_apply]⟩
    simp only [h2] at this
    exact this
  · rw [cnt_conj, ← fr W, ← fa B, ← fa C]
    have := h.swp (B.comap (cj X).toAlgHom) (C.comap (cj X).toAlgHom) ((cj X).symm s)
      (W.comap (cj X).toLinearEquiv.toLinearMap) (fun _ hx => le hx) fun b hb w hw => by
        have := nr (X * b * X⁻¹) hb _ hw
        change cj X _ ∈ W
        rw [map_sub, map_mul, map_mul, map_add, AlgEquiv.apply_symm_apply, conjMatrix_unit, conjMatrix_unit]
        simpa [mul_assoc] using this
    convert this using 3
    ext y
    constructor
    · rintro ⟨l, hl, w, hw, e⟩
      refine ⟨X⁻¹ * l * X, ?_, (cj X).symm w, by simpa using hw, (cj X).injective ?_⟩
      · change cj X _ ∈ C
        rw [conjMatrix_unit]; simpa [mul_assoc] using hl
      · rw [e, map_mul, map_mul, ← map_add, AlgEquiv.apply_symm_apply, conjMatrix_unit, conjMatrix_unit]
        simp [mul_assoc]
    · rintro ⟨l, hl, w, hw, rfl⟩
      refine ⟨X * l * X⁻¹, hl, _, hw, ?_⟩
      rw [map_mul, map_mul, map_add, AlgEquiv.apply_symm_apply, conjMatrix_unit, conjMatrix_unit]
      simp [mul_assoc]

theorem Big.mono {Γ : Subgroup (GL (Fin m) k)} {q E E' : ℝ} (h : Big Γ q E) (le : E ≤ E') :
    Big Γ q E' := by
  have q0 : 0 ≤ q := zero_le_one.trans h.q1
  exact ⟨h.fin, h.det1, h.q1, h.card, h.E2.trans le,
    fun C => (h.sub C).trans (by gcongr), fun C R n a b c => (h.hyp C R n a b c).trans (by gcongr),
    fun B C s W a b => (h.swp B C s W a b).trans (by gcongr)⟩

theorem cnt_univ (Γ : Subgroup (GL (Fin m) k)) : cnt Γ Set.univ = Nat.card Γ := by
  unfold cnt; simp only [Set.mem_univ, and_true]; rfl

theorem Big.isGenericSubgroup_of_big [Infinite k] {Γ : Subgroup (GL (Fin m) k)} {q E : ℝ} (h : Big Γ q E) (hm : 0 < m)
    (lt : E < q) : IsGenericSubgroup Γ := by
  intro R n hn hR h0
  by_contra ne
  obtain ⟨c, hc⟩ : ∃ c : Mat m k, ev c R ≠ 0 := by
    by_contra hh
    push Not at hh
    exact ne (MvPolynomial.funext fun x => by
      simpa [ev, MvPolynomial.aeval_eq_eval] using hh (Matrix.of fun i j => x (i, j)))
  have := h.hyp ⊤ R n hn hR ⟨c, trivial, hc⟩
  have e : cnt Γ {c | c ∈ (⊤ : Submodule k (Mat m k)) ∧ ev c R = 0} = Nat.card Γ := by
    rw [← cnt_univ]; unfold cnt; congr 2; ext g
    exact ⟨fun a => ⟨a.1, trivial⟩, fun a => ⟨a.1, trivial, h0 g a.1⟩⟩
  have q0 : 0 < q := zero_lt_one.trans_le h.q1
  obtain ⟨d, hd⟩ : ∃ d, m ^ 2 = d + 1 := ⟨m ^ 2 - 1, by have := pow_pos hm 2; omega⟩
  rw [e, ← h.card, finrank_top, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one, ← sq,
    hd, Nat.add_sub_cancel] at this
  have : q * q ^ (d + 1) ≤ E * q ^ (d + 1) := by convert this using 1; ring
  exact absurd (le_of_mul_le_mul_right this (by positivity)) lt.not_ge

theorem IsRankOneSquareZero.conj {ω : Mat m k} (h : IsRankOneSquareZero ω) (X : GL (Fin m) k) : IsRankOneSquareZero (cj X ω) := by
  obtain ⟨h0, v, φ, e, rfl⟩ := h
  refine ⟨by simpa using h0, X.val *ᵥ v, φ ᵥ* X⁻¹.val, ?_, ?_⟩
  · rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]; simpa using e
  · rw [conjMatrix_apply₂, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

theorem mats_conj (Γ : Subgroup (GL (Fin m) k)) (X : GL (Fin m) k) (y : Mat m k) :
    cj X y ∈ mats (Γ.map (MulAut.conj X).toMonoidHom) ↔ y ∈ mats Γ :=
  ⟨fun ⟨_, ⟨g, hg, e⟩, e'⟩ => ⟨g, hg, (cj X).injective (by rw [← e', ← e]; rfl)⟩,
    fun ⟨g, hg, e⟩ => ⟨_, ⟨g, hg, rfl⟩, e ▸ rfl⟩⟩

theorem RootSubgroupEqSubfield.conj {Γ : Subgroup (GL (Fin m) k)} {ω : Mat m k} {F : Subfield k} (h : RootSubgroupEqSubfield Γ ω F)
    (X : GL (Fin m) k) : RootSubgroupEqSubfield (Γ.map (MulAut.conj X).toMonoidHom) (cj X ω) F :=
  ⟨h.1.conj X, h.2.1, fun a => by rw [← h.2.2, ← mats_conj Γ X, map_add, map_one, map_smul]⟩

end LarsenPinkRootElements
end
section

open scoped MatrixGroups Matrix
open Module LarsenPink

namespace LarsenPinkRootElements.LongRootSubgroupExists
variable {m : ℕ} {k : Type} [Field k]

theorem fib_le {α β γ : Type} {s : Set α} {t : Set β} {U : Set γ} (ht : t.Finite) (hU : U.Finite)
    (f : α → β) (g : α → α → γ) (h1 : ∀ a ∈ s, f a ∈ t)
    (h2 : ∀ a ∈ s, ∀ b ∈ s, f a = f b → g a b ∈ U)
    (h3 : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, f a = f b → f a = f c → g a b = g a c → b = c) :
    s.ncard ≤ U.ncard * t.ncard := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a0, -⟩
  · simp
  have : Nonempty α := ⟨a0⟩
  let r := Function.invFunOn f s
  have r1 : ∀ a ∈ s, r (f a) ∈ s := fun a ha => Function.invFunOn_mem ⟨a, ha, rfl⟩
  have r2 : ∀ a ∈ s, f (r (f a)) = f a := fun a ha => Function.invFunOn_eq ⟨a, ha, rfl⟩
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun a => (g (r (f a)) a, f a))
    (fun a ha => ⟨h2 _ (r1 a ha) a ha (r2 a ha), h1 a ha⟩) (fun a ha b hb e => ?_) (hU.prod ht)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  simp only at e1 e2
  rw [← e2] at e1
  exact h3 _ (r1 a ha) a ha b hb (r2 a ha) ((r2 a ha).trans e2) e1

def NN (m : ℕ) (k : Type) [Field k] (a : ℕ) : Submodule k (Mat m k) where
  carrier := {Y | ∀ i j : Fin m, j.val < i.val + a → Y i j = 0}
  add_mem' ha hb i j h := by rw [Matrix.add_apply, ha i j h, hb i j h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ ha i j h := by rw [Matrix.smul_apply, ha i j h, smul_zero]

theorem nn_mono {a b : ℕ} (h : a ≤ b) {Y : Mat m k} (hY : Y ∈ NN m k b) : Y ∈ NN m k a :=
  fun i j hh => hY i j (by omega)

theorem nn_mul {a b : ℕ} {Y Z : Mat m k} (hY : Y ∈ NN m k a) (hZ : Z ∈ NN m k b) :
    Y * Z ∈ NN m k (a + b) := fun i j h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t.val < i.val + a
  · rw [hY i t ht, zero_mul]
  · rw [hZ t j (by omega), mul_zero]

theorem nn_ent {a b : ℕ} {Y Z : Mat m k} (hY : Y ∈ NN m k a) (hZ : Z ∈ NN m k b) {i t j : Fin m}
    (h1 : t.val = i.val + a) (h2 : j.val = t.val + b) : (Y * Z) i j = Y i t * Z t j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single t (fun s _ hs => ?_) (by simp)
  have : s.val ≠ t.val := fun e => hs (Fin.ext e)
  by_cases ht : s.val < i.val + a
  · rw [hY i s ht, zero_mul]
  · rw [hZ s j (by omega), mul_zero]

theorem nn_one : (1 : Mat m k) ∈ NN m k 0 := fun i j h =>
  Matrix.one_apply_ne (by rintro rfl; omega)

theorem nn_top {Y : Mat m k} (h : Y ∈ NN m k m) : Y = 0 := by
  ext i j; exact h i j (by omega)

theorem nn_inv {g : GL (Fin m) k} (h : g.val ∈ NN m k 0) : g⁻¹.val ∈ NN m k 0 := by
  have := g.invertible
  have h1 : g.val.BlockTriangular id := fun i j hh => h i j hh
  have := Matrix.blockTriangular_inv_of_blockTriangular h1
  rw [Matrix.coe_units_inv]
  exact fun i j hh => this hh

theorem nn_diag {Y Z : Mat m k} (hY : Y ∈ NN m k 0) (hZ : Z ∈ NN m k 0) (i : Fin m) :
    (Y * Z) i i = Y i i * Z i i := nn_ent hY hZ rfl rfl

theorem diag_inv {g : GL (Fin m) k} (h : g.val ∈ NN m k 0) (i : Fin m) :
    g.val i i * g⁻¹.val i i = 1 := by
  rw [← nn_diag h (nn_inv h), Units.mul_inv, Matrix.one_apply_eq]

theorem diag_ne {g : GL (Fin m) k} (h : g.val ∈ NN m k 0) (i : Fin m) : g.val i i ≠ 0 :=
  left_ne_zero_of_mul_eq_one (diag_inv h i)

theorem nn_succ {a : ℕ} {Y : Mat m k} (h : Y ∈ NN m k a)
    (h' : ∀ i j : Fin m, j.val = i.val + a → Y i j = 0) : Y ∈ NN m k (a + 1) := fun i j hh => by
  by_cases e : j.val = i.val + a
  · exact h' i j e
  · exact h i j (by omega)

theorem nn_conj {a : ℕ} {g : GL (Fin m) k} (h : g.val ∈ NN m k 0) {Y : Mat m k} (hY : Y ∈ NN m k a) :
    cj g Y ∈ NN m k a ∧ ∀ i j : Fin m, j.val = i.val + a →
      cj g Y i j = g.val i i / g.val j j * Y i j := by
  have h1 := nn_mul h hY
  rw [zero_add] at h1
  refine ⟨nn_mul h1 (nn_inv h), fun i j e => ?_⟩
  rw [conjMatrix_apply₂, nn_ent h1 (nn_inv h) e rfl, nn_ent h hY rfl e,
    eq_inv_of_mul_eq_one_right (diag_inv h j)]
  ring

def IsRegularStrictUpper (Y : Mat m k) : Prop := Y ∈ NN m k 1 ∧ ∀ i j : Fin m, j.val = i.val + 1 → Y i j ≠ 0

theorem IsRegularStrictUpper.pow {Y : Mat m k} (h : IsRegularStrictUpper Y) (n : ℕ) :
    Y ^ n ∈ NN m k n ∧ ∀ i j : Fin m, j.val = i.val + n → (Y ^ n) i j ≠ 0 := by
  induction n with
  | zero => exact ⟨nn_one, fun i j e => by obtain rfl : j = i := Fin.ext e; simp⟩
  | succ n ih =>
    rw [pow_succ]
    refine ⟨nn_mul ih.1 h.1, fun i j e => ?_⟩
    rw [nn_ent ih.1 h.1 (t := ⟨i.val + n, by omega⟩) rfl e]
    exact mul_ne_zero (ih.2 _ _ rfl) (h.2 _ _ e)

theorem IsRegularStrictUpper.reg {Y : Mat m k} (h : IsRegularStrictUpper Y) (hm : 0 < m) : Y ^ m = 0 ∧ Y ^ (m - 1) ≠ 0 :=
  ⟨nn_top (h.pow m).1, fun e => (h.pow (m - 1)).2 ⟨0, hm⟩ ⟨m - 1, by omega⟩ (by simp) (by simp [e])⟩

theorem IsRegularStrictUpper.flag {Y Z g : Mat m k} (hY : Y ∈ NN m k 1) (hZ : IsRegularStrictUpper Z) (e : g * Y = Z * g) :
    g ∈ NN m k 0 := by
  have p : ∀ n, g * Y ^ n = Z ^ n * g := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, e, ← mul_assoc, ← pow_succ]
  have y : ∀ n, Y ^ n ∈ NN m k n := fun n => by
    induction n with
    | zero => exact nn_one
    | succ n ih => rw [pow_succ]; exact nn_mul ih hY
  suffices H : ∀ d (i j : Fin m), m ≤ i.val + d → j.val < i.val → g i j = 0 from
    fun i j h => H m i j (by omega) h
  intro d
  induction d with
  | zero => intro i j h; omega
  | succ d ih =>
    intro i j h1 h2
    let r : Fin m := ⟨i.val - (j.val + 1), by omega⟩
    have hr : i.val = r.val + (j.val + 1) := by simp only [r]; omega
    have := congrFun (congrFun (p (j.val + 1)) r) j
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun t _ => by
      rw [y _ t j (by omega), mul_zero], Finset.sum_eq_single i (fun s _ hs => ?_) (by simp)] at this
    · exact (mul_eq_zero.1 this.symm).resolve_left ((hZ.pow _).2 _ _ hr)
    · have : s.val ≠ i.val := fun e => hs (Fin.ext e)
      by_cases ht : s.val < i.val
      · rw [(hZ.pow _).1 r s (by omega), zero_mul]
      · rw [ih s j (by omega) (by omega), mul_zero]

end LarsenPinkRootElements.LongRootSubgroupExists
end
section

open scoped MatrixGroups Matrix commutatorElement
open Matrix Matrix.ProjGenLinGroup LarsenPink LarsenPink.D

namespace LarsenPinkRootElements
variable {m : ℕ} {k : Type} [Field k]

theorem ev_smul {R : MvPolynomial (Fin m × Fin m) k} {n : ℕ} (h : R.IsHomogeneous n) (c : k)
    (y : Mat m k) : ev (c • y) R = c ^ n * ev y R := by
  simp only [ev, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (MvPolynomial.mem_support_iff.1 hd)
  rw [← this, Finsupp.weight_apply, Finsupp.sum]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Pi.one_apply, mul_one]
  ring

theorem mem_sup_center {A : Subgroup (GL (Fin m) k)} {g : GL (Fin m) k}
    (h : g ∈ A ⊔ Subgroup.center _) : ∃ u ∈ A, ∃ c : kˣ, g = u * GeneralLinearGroup.scalar _ c := by
  have : g ∈ ((A ⊔ Subgroup.center (GL (Fin m) k) : Subgroup _) : Set _) := h
  rw [Subgroup.mul_normal] at this
  obtain ⟨u, hu, z, hz, rfl⟩ := this
  obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 ((mk_eq_one.2 hz).symm : mk 1 = mk z)
  exact ⟨u, hu, c, by rw [← hc, one_mul]⟩

theorem scalar_center (c : kˣ) : GeneralLinearGroup.scalar (Fin m) c ∈ Subgroup.center _ :=
  mk_eq_one.1 (mk_scalar c)

theorem IsGenericSubgroup.of_le {A B : Subgroup (GL (Fin m) k)} (h : IsGenericSubgroup A) (le : A ≤ B ⊔ Subgroup.center _) :
    IsGenericSubgroup B := fun R n hn hR h0 => h R n hn hR fun g hg => by
  obtain ⟨u, hu, c, rfl⟩ := mem_sup_center (le hg)
  have : (u * GeneralLinearGroup.scalar _ c).val = (c : k) • u.val := by
    simp [GeneralLinearGroup.scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  rw [this, ev_smul hR, h0 u hu, mul_zero]

theorem le_tilde [IsAlgClosed k] (hm : 0 < m) (Γ : Subgroup (GL (Fin m) k)) :
    Γ ≤ tilde Γ ⊔ Subgroup.center _ := fun g hg => by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq g.val.det hm
  have z0 : z ≠ 0 := by rintro rfl; exact g.det_ne_zero (by rw [← hz, zero_pow hm.ne'])
  let c : kˣ := Units.mk0 z z0
  have : g = g * GeneralLinearGroup.scalar _ c⁻¹ * GeneralLinearGroup.scalar _ c := by simp
  rw [this]
  refine Subgroup.mul_mem_sup ⟨Subgroup.mul_mem_sup hg (scalar_center _), ?_⟩ (scalar_center _)
  change GeneralLinearGroup.det _ = 1
  rw [map_mul, scalar_eq, det_diagUnit]
  ext; simp [c, hz, g.det_ne_zero]

theorem map_sup_center (A : Subgroup (GL (Fin m) k)) (X : GL (Fin m) k) :
    (A ⊔ Subgroup.center _).map (MulAut.conj X).toMonoidHom ≤
      A.map (MulAut.conj X).toMonoidHom ⊔ Subgroup.center _ := by
  rw [Subgroup.map_sup]
  refine sup_le_sup_left ?_ _
  rintro _ ⟨z, hz, rfl⟩
  exact (Subgroup.normal_of_characteristic _).conj_mem z hz X

theorem groupMain_of (hB : BigEx) (hU : Uni) (hT : LongRootSubgroupExists) (hR : R1) (hF : Form) (hA : ContainsAllTransvections)
    (hG : GeneratedByTransvections) (hS : Simp) (hm : m.Prime) (h2 : m ≠ 2) : ∃ J, GroupMain m J := by
  have h3 : 3 ≤ m := by have := hm.two_le; omega
  obtain ⟨cU, hU⟩ := hU m h3
  obtain ⟨cT, hT⟩ := hT m h3
  obtain ⟨cR, hR⟩ := hR m h3
  obtain ⟨cA, hA⟩ := hA m h3
  obtain ⟨J, hJ⟩ := hB m (cU + (cT + 1) * (cR + cA + 6)) hm h2
  refine ⟨J, fun l t q k _ _ _ Γ x φ ζ hl hfin hΓ ht h1 h23 ho hζ hx hxΓ hφ hc hn => ?_⟩
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero m := ⟨hm.ne_zero⟩
  obtain ⟨Q, E, B, hE⟩ := hJ t q k Γ x φ ζ hΓ ht h1 ho hζ hx hxΓ hφ hc hn
  have E1 : 1 ≤ E := one_le_two.trans B.E2
  have pw : ∀ n, n ≤ cU + (cT + 1) * (cR + cA + 6) → E ^ n ≤ Q := fun n hn =>
    (pow_le_pow_right₀ E1 hn).trans hE
  obtain ⟨ω, F, tv, hq⟩ := hT l k _ Q E hl B (pw _ (by nlinarith)) (hU l k _ Q E hl B (pw _ (by omega)))
  have le : E ≤ E ^ (cT + 1) := le_self_pow₀ E1 (by omega)
  have B' := B.mono le
  have hq' : Q ≤ E ^ (cT + 1) * Nat.card F := hq.trans (by gcongr; omega)
  have pw' : ∀ n, n ≤ cR + cA + 6 → (E ^ (cT + 1)) ^ n ≤ Q := fun n hn => by
    rw [← pow_mul]; exact pw _ (by nlinarith)
  have E6 := pw' 6 (by omega)
  generalize E ^ (cT + 1) = E' at *
  have e2 := B'.E2
  have e5 : (2 : ℝ) ^ 5 ≤ E' ^ 5 := by gcongr
  have F23 : 23 ≤ Nat.card F := by
    have : E' * E' ^ 5 ≤ E' * Nat.card F := by rw [← pow_succ']; exact E6.trans hq'
    have : (23 : ℝ) ≤ Nat.card F := by nlinarith [le_of_mul_le_mul_left this (by linarith)]
    exact_mod_cast this
  have gn := B'.isGenericSubgroup_of_big (by omega) (show E' < Q by nlinarith)
  obtain ⟨f, F', X, hf, hK, le1, fx⟩ := hF m l k _ ω F h3 hl hfin gn tv F23
    (hR k _ Q E' ω F B' (pw' _ (by omega)) tv hq')
  have fx' : ∀ g ∈ (tilde Γ).map (MulAut.conj X).toMonoidHom, (∃ a : k, g.val = 1 + a • cj X ω) →
      g ∈ fix F' := by
    rintro _ ⟨g, hg, rfl⟩ ⟨a, ha⟩
    exact fx g hg ⟨a, (cj X).injective (by rw [map_add, map_one, map_smul, ← ha]; rfl)⟩
  have al := hA l f k _ Q E' _ F F' hl (B'.conj X) (pw' _ (by omega)) (tv.conj X) hq' hf hK le1 fx'
  have q23 : 23 ≤ l ^ f := hf ▸ F23
  obtain ⟨fi, pf, si, ce⟩ := hS m l f k F' h3 hl q23 hK
    (((B'.conj X).isGenericSubgroup_of_big (by omega) (show E' < Q by nlinarith)).of_le le1) (by
      obtain ⟨g, hg, e⟩ := ((tv.conj X).2.2 1).2 F.one_mem
      exact ⟨g, fx' g hg ⟨1, e⟩, by rw [IsTransvection, e]; simpa using (tv.conj X).1⟩)
  have le2 : Γ.map (MulAut.conj X).toMonoidHom ≤ fix F' ⊔ Subgroup.center _ :=
    (Subgroup.map_mono (le_tilde (by omega) Γ)).trans ((map_sup_center _ X).trans
      (sup_le le1 le_sup_right))
  refine ⟨f, F', SpecialFixedSubgroup F', X, q23, hK, rfl, ?_, le2, pf, der m l f k F' h3 hl q23 hK, si, ?_⟩
  · refine (hG m l f k F' h3 hl q23 hK).trans ((Subgroup.closure_le _).2 fun g hg => ?_)
    exact map_sup_center Γ X (Subgroup.map_mono inf_le_left (al g hg.1 hg.2))
  obtain ⟨inj, -⟩ := cyc_of ht ho hζ hx hc
  have hxt : x ^ t = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hx, Matrix.diagonal_pow, Units.val_one, ← Matrix.diagonal_one]
    congr 1; funext j; rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  have hmt : m < t := lt_trans ((Nat.lt_pow_self (by norm_num)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow two_ne_zero m))) h23
  obtain ⟨u, hu, c, h⟩ := mem_sup_center (le2 ⟨x, hxΓ, rfl⟩)
  obtain ⟨ε, -, g1, -, g3, -⟩ := kind_int hK
  have hdet : GeneralLinearGroup.det u ^ ε = GeneralLinearGroup.det u := by rw [← g3, mem_fix.1 hu]
  have hy : u ^ m * dU (fun _ => (GeneralLinearGroup.det u)⁻¹) ∈ SpecialFixedSubgroup F' :=
    ⟨mul_mem (pow_mem hu _) ((g1 _).trans (congrArg dU (funext fun _ => by
      rw [_root_.inv_zpow, hdet]))), by change _ = 1; simp [det_diagUnit]⟩
  have my : mk (u ^ m * dU (fun _ => (GeneralLinearGroup.det u)⁻¹)) = mk X * mk x ^ m * (mk X)⁻¹ := by
    have : mk u = mk X * mk x * (mk X)⁻¹ := by
      have := congrArg mk h
      simpa using this.symm
    rw [map_mul, ← scalar_eq, mk_scalar, mul_one, map_pow, this, conj_pow]
  have : Fact t.Prime := ⟨ht⟩
  have o : orderOf (QuotientGroup.mk ⟨_, hy⟩ : SpecialFixedSubgroup F' ⧸ Subgroup.center (SpecialFixedSubgroup F')) = t := by
    refine orderOf_eq_prime ?_ fun e => ?_
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      have : (u ^ m * dU (fun _ => (GeneralLinearGroup.det u)⁻¹)) ^ t ∈ Subgroup.center _ := by
        rw [← mk_eq_one, map_pow, my, conj_pow, ← pow_mul, mul_comm m, pow_mul, ← map_pow mk x, hxt]
        simp
      exact Subgroup.mem_center_iff.2 fun a => Subtype.ext (Subgroup.mem_center_iff.1 this a)
    · have := mk_eq_one.2 (ce _ ((QuotientGroup.eq_one_iff _).1 e))
      rw [my] at this
      have a1 : mk x ^ m = 1 := by simpa using this
      have a2 : mk x ^ t = 1 := by rw [← map_pow, hxt, map_one]
      have a3 : mk x = 1 := by
        have := pow_gcd_eq_one.2 ⟨a1, a2⟩
        rwa [(Nat.coprime_of_lt_prime (by omega) hmt ht).symm.gcd_eq_one, pow_one] at this
      obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 (a3.symm : mk 1 = _)
      rw [one_mul, scalar_eq] at hc
      have d : ∀ i : Fin m, ζ ^ q ^ i.val = c := fun i => by
        have := congrArg (fun g : GL (Fin m) k => g.val i i) hc
        simpa [hx, diagUnit_val₂] using this.symm
      have := inj ((d ⟨0, by omega⟩).trans (d ⟨1, by omega⟩).symm)
      simp at this
  exact o ▸ orderOf_dvd_natCard _

end LarsenPinkRootElements
end
section

open scoped MatrixGroups Matrix
open Matrix LarsenPink LarsenPink.D

namespace LarsenPinkRootElements.TransvectionGeneration₂
variable {m : ℕ} {k : Type} [Field k] {φ : k →+* k} {U : Subgroup (GL (Fin m) k)}

def S0 (U : Subgroup (GL (Fin m) k)) : Subgroup (GL (Fin m) k) :=
  Subgroup.closure {g | g ∈ U ∧ IsTransvection g}

theorem S0_le : S0 U ≤ U := (Subgroup.closure_le _).2 fun _ h => h.1

theorem S0_conj {u s : GL (Fin m) k} (hu : u ∈ U) (hs : s ∈ S0 U) : u * s * u⁻¹ ∈ S0 U := by
  have : S0 U ≤ (S0 U).comap (MulAut.conj u).toMonoidHom := (Subgroup.closure_le _).2 fun g h =>
    Subgroup.subset_closure ⟨mul_mem (mul_mem hu h.1) (inv_mem hu), by
      have := IsRankOneSquareZero.conj h.2 u
      rwa [map_sub, map_one] at this⟩
  exact this hs

def Rel (U : Subgroup (GL (Fin m) k)) (v w : Fin m → k) : Prop := ∃ s ∈ S0 U, s.val *ᵥ v = w

theorem Rel.trans {v w y : Fin m → k} (a : Rel U v w) (b : Rel U w y) : Rel U v y := by
  obtain ⟨s, a1, a2⟩ := a
  obtain ⟨r, b1, b2⟩ := b
  exact ⟨r * s, mul_mem b1 a1, by rw [Units.val_mul, ← mulVec_mulVec, a2, b2]⟩

theorem Rel.symm {v w : Fin m → k} (a : Rel U v w) : Rel U w v := by
  obtain ⟨s, a1, rfl⟩ := a
  exact ⟨s⁻¹, inv_mem a1, by rw [mulVec_mulVec, s.inv_mul, one_mulVec]⟩

theorem Rel.of_map {u : GL (Fin m) k} (hu : u ∈ U) {v w : Fin m → k}
    (a : Rel U (u.val *ᵥ v) (u.val *ᵥ w)) : Rel U v w := by
  obtain ⟨s, a1, a2⟩ := a
  refine ⟨u⁻¹ * s * u⁻¹⁻¹, S0_conj (inv_mem hu) a1, ?_⟩
  rw [inv_inv, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, a2, mulVec_mulVec,
    u.inv_mul, one_mulVec]

variable (hU : ∀ g, g ∈ U ↔ D.Uni φ g)
include hU

theorem rel_sub_smul_of_hf_self_eq_zero {c : Fin m → k} {α : k} (hc : Rat φ c) (c0 : hf φ c c = 0) (hα : φ α = -α)
    (v : Fin m → k) : Rel U v (v - (α * hf φ v c) • c) := by
  obtain ⟨g, e, hg⟩ := refl_uni hc (α := α) (by simp [hα]) (by simp [hα, c0])
  refine ⟨g, ?_, by rw [e, refl_mulVec]⟩
  by_cases h1 : g = 1
  · exact h1 ▸ one_mem _
  refine Subgroup.subset_closure ⟨(hU g).2 hg, fun h => h1 (Units.ext (sub_eq_zero.1 h)),
    (-α) • c, φ ∘ c, by rw [dotProduct_smul]; exact smul_eq_zero_of_right _ c0, ?_⟩
  rw [e, D.refl, smul_vecMulVec]; simp

theorem step {v w : Fin m → k} (hv : Rat φ v) (hw : Rat φ w) (v1 : hf φ v v = 1) (w1 : hf φ w w = 1)
    {δ : k} (hδ : φ δ = -δ) (δ0 : δ ≠ 0) (e : hf φ v w = 1 + δ) : Rel U v w := by
  have e' : hf φ w v = 1 - δ := by rw [← hf_conj hw, e]; simp [hδ, sub_eq_add_neg]
  have := rel_sub_smul_of_hf_self_eq_zero hU (c := v - w) (α := -δ⁻¹) (fun i => by simp [hv i, hw i])
    (by rw [hf_sub_l, hf_sub_r, hf_sub_r, v1, w1, e, e']; ring) (by simp [hδ]) v
  rwa [hf_sub_r, v1, e, show -δ⁻¹ * (1 - (1 + δ)) = 1 by field_simp; ring, one_smul,
    sub_sub_cancel] at this

theorem std (F : Fld φ) {δ : k} (hδ : φ δ = -δ) (δ0 : δ ≠ 0) {i j l : Fin m} (ij : i ≠ j) (il : i ≠ l)
    (jl : j ≠ l) {a b : k} (ha : φ (φ a) = a) (hb : φ (φ b) = b) (b0 : b ≠ 0)
    (n : a * φ a + b * φ b = 1) :
    Rel U (a • Pi.single i 1 + b • Pi.single j 1) (Pi.single i 1) := by
  have pb : φ b ≠ 0 := (map_ne_zero φ).2 b0
  set y1 := (1 + δ) * (1 - φ a) / φ b with hy1
  have r1 : φ (φ y1) = y1 := by simp [hy1, hδ, ha, hb]
  obtain ⟨y2, n2, r2⟩ : ∃ y2, y2 * φ y2 = 1 - (1 + δ) * φ (1 + δ) - y1 * φ y1 ∧ φ (φ y2) = y2 := by
    by_cases h : 1 - (1 + δ) * φ (1 + δ) - y1 * φ y1 = 0
    · exact ⟨0, by rw [h, zero_mul], by simp⟩
    · exact F.norm _ (by simp [hδ, r1]; ring) h
  let y : Fin m → k := (1 + δ) • Pi.single i 1 + y1 • Pi.single j 1 + y2 • Pi.single l 1
  have ry : Rat φ y := fun x => by simp [y, rat_single _ x, r1, r2, hδ]
  have y0 : hf φ y y = 1 := by
    simp only [y, hf_add_r, hf_smul_r, hf_single]
    simp [ij, il, jl, ij.symm, il.symm, jl.symm]
    simp only [map_add, map_one] at n2
    linear_combination n2
  refine (step hU ry (fun x => by simp [rat_single _ x, ha, hb]) y0 ?_ hδ δ0 ?_).symm.trans
    (step hU ry (rat_single _) y0 (by simp [hf_single]) hδ δ0 ?_)
  · simp only [hf_add_r, hf_smul_r, hf_single]
    simp [ij, ij.symm]; linear_combination n
  · simp only [y, hf_add_r, hf_smul_r, hf_single]
    simp [ij, il, jl, ij.symm, il.symm, jl.symm, hy1]; field_simp; ring
  · simp [y, hf_single, ij, il]

theorem nondeg (F : Fld φ) {δ : k} (hδ : φ δ = -δ) (δ0 : δ ≠ 0) {i j l : Fin m} (ij : i ≠ j)
    (il : i ≠ l) (jl : j ≠ l) {w : Fin m → k} (hw : Rat φ w) (w1 : hf φ w w = 1)
    (n : w i * φ (w i) ≠ 1) : Rel U w (Pi.single i 1) := by
  obtain ⟨b, b1, b2⟩ := F.norm (1 - w i * φ (w i)) (by simp [hw i, mul_comm]) (sub_ne_zero.2 n.symm)
  have b0 : b ≠ 0 := left_ne_zero_of_mul (b1 ▸ sub_ne_zero.2 n.symm)
  have pb : φ b ≠ 0 := (map_ne_zero φ).2 b0
  have e : hf φ (Pi.single i 1) w = φ (w i) := by rw [← hf_conj (rat_single i), hf_single]
  obtain ⟨s, s1, s2, s3⟩ := mv F (H := U) (fun g _ _ _ _ _ h => (hU g).2 h) (T := {x | x ≠ i})
    (v := b⁻¹ • (w - w i • Pi.single i 1)) (e := Pi.single j 1)
    (fun x => by simp [b2, hw x, hw i, rat_single _ x]) (rat_single _)
    (by
      rw [hf_smul_l, hf_smul_r, hf_sub_r, hf_smul_r, hf_single, hf_sub_l, hf_smul_l, w1, e, map_inv₀,
        ← b1]
      simp; field_simp)
    (by rw [hf_single]; simp) (fun x hx => by obtain rfl : x = i := by simpa using hx
                                              simp)
    (fun x hx => by obtain rfl : x = i := by simpa using hx
                    simp [ij])
  have s4 := s3 i (by simp)
  refine Rel.of_map s1 ?_
  have : w = w i • Pi.single i 1 + b • b⁻¹ • (w - w i • Pi.single i 1) := by
    rw [smul_inv_smul₀ b0]; abel
  rw [this, mulVec_add, mulVec_smul, mulVec_smul _ b, s2, s4]
  exact std hU F hδ δ0 ij il jl (hw i) b2 b0 (by linear_combination b1)

theorem trans (F : Fld φ) {δ : k} (hδ : φ δ = -δ) (δ0 : δ ≠ 0) {i j l : Fin m} (ij : i ≠ j)
    (il : i ≠ l) (jl : j ≠ l) {w : Fin m → k} (hw : Rat φ w) (w1 : hf φ w w = 1) :
    Rel U w (Pi.single i 1) := by
  by_cases n : w i * φ (w i) = 1
  swap; · exact nondeg hU F hδ δ0 ij il jl hw w1 n
  obtain ⟨β, β1, β2, β3⟩ : ∃ β, β * φ β = -1 ∧ φ (φ β) = β ∧ w i + φ β * w j ≠ 0 := by
    obtain ⟨β, β1, β2⟩ := F.norm (-1) (by simp) (by simp)
    obtain ⟨x, y, -, hx, hy, -, xy, -⟩ := F.three
    have r : ∀ x, x * φ x = 1 → φ (φ x) = x := fun x hx => by
      have := congrArg φ hx
      rw [map_mul, map_one] at this
      linear_combination x * this - φ (φ x) * hx
    by_contra h
    push Not at h
    have h1 := h (β * x) (by rw [map_mul]; linear_combination x * φ x * β1 - hx) (by simp [β2, r x hx])
    have h2 := h (β * y) (by rw [map_mul]; linear_combination y * φ y * β1 - hy) (by simp [β2, r y hy])
    have : φ β * (φ x - φ y) * w j = 0 := by rw [map_mul] at h1 h2; linear_combination h1 - h2
    have b0 : β ≠ 0 := by rintro rfl; simp at β1
    have : w j = 0 := by simpa [sub_eq_zero, φ.injective.ne xy, b0] using this
    have : w i = 0 := by simpa [this] using h1
    simp [this] at n
  let c : Fin m → k := Pi.single i 1 + β • Pi.single j 1
  have rc : Rat φ c := fun x => by simp [c, rat_single _ x, β2]
  have c0 : hf φ c c = 0 := by
    simp only [c, hf_add_r, hf_smul_r, hf_single]
    simp [ij, ij.symm]; linear_combination β1
  have wc : hf φ w c = w i + φ β * w j := by simp only [c, hf_add_r, hf_smul_r, hf_single]
  set s := w i + φ β * w j
  have ps : φ s ≠ 0 := (map_ne_zero φ).2 β3
  obtain ⟨α, α1, α2⟩ : ∃ α, φ α = -α ∧ (w i - α * s) * φ (w i - α * s) ≠ 1 := by
    obtain ⟨t, t1, t2, t3⟩ := F.big
    by_contra h
    push Not at h
    have h1 := h δ hδ
    have h2 := h (t * δ) (by simp [t1, hδ])
    simp only [map_sub, map_mul, hδ, t1] at h1 h2
    have : t * (t - 1) * δ ^ 2 * (s * φ s) = 0 := by linear_combination t * h1 - h2 + (1 - t) * n
    simp [t2, sub_eq_zero, t3, δ0, β3] at this
  have r := rel_sub_smul_of_hf_self_eq_zero hU rc c0 α1 w
  refine r.trans (nondeg hU F hδ δ0 ij il jl ?_ ?_ (by simpa [wc, c, ij] using α2))
  · obtain ⟨g, hg, e⟩ := r
    intro x
    rw [← e]; simp [mulVec, dotProduct, ((hU g).1 (S0_le hg)).2, hw _]
  · obtain ⟨g, hg, e⟩ := r
    rw [← e, ((hU g).1 (S0_le hg)).hf, w1]

end LarsenPinkRootElements.TransvectionGeneration₂
end
section

open scoped MatrixGroups Matrix
open Matrix LarsenPink LarsenPink.D

namespace LarsenPinkRootElements.TransvectionGeneration₂
variable {m : ℕ} {k : Type} [Field k] {φ : k →+* k} {U : Subgroup (GL (Fin m) k)}

theorem unitary (hU : ∀ g, g ∈ U ↔ D.Uni φ g) (F : Fld φ) {δ : k} (hδ : φ δ = -δ) (δ0 : δ ≠ 0)
    {i j l : Fin m} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hd : ∀ g ∈ U, dU (Pi.mulSingle i (GeneralLinearGroup.det g)) ∈ U) :
    U ⊓ GeneralLinearGroup.det.ker ≤ S0 U := by
  let dg : GL (Fin m) k →* GL (Fin m) k :=
    dU.comp ((MonoidHom.mulSingle (fun _ => kˣ) i).comp GeneralLinearGroup.det)
  have hd' : ∀ g ∈ U, dg g ∈ U := hd
  let H : Subgroup (GL (Fin m) k) :=
    { carrier := {g | g ∈ U ∧ g * (dg g)⁻¹ ∈ S0 U}
      one_mem' := ⟨one_mem _, by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        have := mul_mem ha.2 (S0_conj (hd' a ha.1) hb.2)
        rw [map_mul]; convert this using 1; group⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have := S0_conj (inv_mem (hd' a ha.1)) (inv_mem ha.2)
        rw [map_inv]; convert this using 1; group⟩ }
  have : U ≤ H := by
    refine D.gen F (fun g u α hu h0 e hg => ⟨(hU g).2 hg, ?_⟩) hU fun _ h => h.1
    obtain ⟨a, a1, a2⟩ := F.norm _ (hf_conj hu) h0
    have a0 : a ≠ 0 := left_ne_zero_of_mul (a1 ▸ h0)
    obtain ⟨s, s1, s2⟩ := trans hU F hδ δ0 ij il jl (w := a⁻¹ • u) (fun j => by simp [a2, hu j])
      (by rw [hf_smul_l, hf_smul_r, ← a1, map_inv₀]; have := (map_ne_zero φ).2 a0; field_simp)
    have s3 : s.val *ᵥ u = a • Pi.single i 1 := by rw [← s2, mulVec_smul, smul_inv_smul₀ a0]
    have e1 : (s * g * s⁻¹).val = diagonal (Function.update 1 i (1 - α * φ a * a)) := by
      ext x y
      have s4 : s.val *ᵥ (s⁻¹.val *ᵥ Pi.single y 1) = Pi.single y 1 := by
        rw [mulVec_mulVec, s.mul_inv, one_mulVec]
      have : (s * g * s⁻¹).val *ᵥ Pi.single y 1 =
          Pi.single y 1 - (α * hf φ (Pi.single y 1) (a • Pi.single i 1)) • a • Pi.single i 1 := by
        rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, e, refl_mulVec, mulVec_sub,
          mulVec_smul, ← ((hU s).1 (S0_le s1)).hf, s4, s3]
      have := congrFun this x
      rw [hf_smul_r, hf_single] at this
      simp only [mulVec_single_one, col_apply] at this
      rw [this]
      by_cases c : x = i <;> by_cases c' : y = i <;> simp [c, c', diagonal_apply, Pi.single_apply, @eq_comm _ i]
    have e2 : g.val.det = 1 - α * φ a * a := by
      have := congrArg det e1
      rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)] at this
      simpa [mul_comm s.val.det, mul_assoc, s.det_ne_zero] using this
    have e3 : dg g = s * g * s⁻¹ := Units.ext (by
      rw [e1, ← e2]
      change (dU _).val = _
      rw [diagUnit_val₂]; congr 1; funext x
      by_cases c : x = i <;> simp [c])
    rw [e3]
    convert mul_mem (S0_conj ((hU g).2 hg) s1) (inv_mem s1) using 1
    group
  intro g hg
  have h := (this hg.1).2
  have : dg g = 1 := by
    have : GeneralLinearGroup.det g = 1 := hg.2
    simp [dg, this]
  simpa [this] using h

theorem diag_eq {F : Type} [Field F] {i j : Fin m} (h : i ≠ j) {c : F} (hc : c ≠ 0) :
    SpecialLinearGroup.diag2n h c hc = SpecialLinearGroup.transvection h c *
      SpecialLinearGroup.transvection h.symm (-c⁻¹) * SpecialLinearGroup.transvection h c *
      (SpecialLinearGroup.transvection h (-1) * SpecialLinearGroup.transvection h.symm 1 *
        SpecialLinearGroup.transvection h (-1)) := by
  have o : ∀ a b : F, single i j a * single i j b = (0 : Matrix (Fin m) (Fin m) F) := fun a b =>
    single_mul_single_of_ne _ _ _ _ h.symm _
  have o' : ∀ a b : F, single j i a * single j i b = (0 : Matrix (Fin m) (Fin m) F) := fun a b =>
    single_mul_single_of_ne _ _ _ _ h _
  have o1 : ∀ a b : F, single i i a * single j i b = (0 : Matrix (Fin m) (Fin m) F) := fun a b =>
    single_mul_single_of_ne _ _ _ _ h _
  have o2 : ∀ a b : F, single j j a * single i j b = (0 : Matrix (Fin m) (Fin m) F) := fun a b =>
    single_mul_single_of_ne _ _ _ _ h.symm _
  have o3 : ∀ (x : Fin m) (a b : F), single x i a * single j j b = (0 : Matrix (Fin m) (Fin m) F) :=
    fun x a b => single_mul_single_of_ne _ _ _ _ h _
  have o4 : ∀ (x : Fin m) (a b : F), single x j a * single i i b = (0 : Matrix (Fin m) (Fin m) F) :=
    fun x a b => single_mul_single_of_ne _ _ _ _ h.symm _
  apply Subtype.ext
  change diagonal _ = (1 + single i j c) * (1 + single j i (-c⁻¹)) * (1 + single i j c) *
    ((1 + single i j (-1)) * (1 + single j i 1) * (1 + single i j (-1)))
  simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single_same, o, o', o1, o2, o3, o4,
    zero_mul, mul_zero]
  ext x y
  simp only [Matrix.add_apply, single_apply, diagonal_apply, one_apply, Matrix.zero_apply]
  by_cases a : i = x <;> by_cases b : j = x <;> by_cases d : i = y <;> by_cases e : j = y <;>
    by_cases z : x = y <;> subst_vars <;> simp_all [eq_comm]

end LarsenPinkRootElements.TransvectionGeneration₂

namespace LarsenPinkRootElements
open TransvectionGeneration₂
theorem transvectionGeneration_holds : GeneratedByTransvections := by
  intro m l f k _ _ _ F' hm hl hq h
  have : Fact l.Prime := ⟨hl⟩
  change _ ≤ S0 (fix F')
  obtain ⟨ε, -, g1, -, g3, -⟩ := kind_int h
  rcases h with h | h
  · let K := (iterateFrobenius k l f).eqLocusField (RingHom.id k)
    have lift : ∀ (M : Matrix (Fin m) (Fin m) K) (z : GL (Fin m) k), z.val = M.map K.subtype →
        z ∈ fix F' := fun M z e => Units.ext (by
          change _ = z.val; rw [h, e]; ext i j; exact (M i j).2)
    intro g hg
    let M : Matrix (Fin m) (Fin m) K := fun i j =>
      ⟨g.val i j, (congrFun (congrFun (h g) i) j).symm.trans (by rw [mem_fix.1 hg.1]; rfl)⟩
    have dM : M.det = 1 := K.subtype.injective (by
      rw [K.subtype.map_det, map_one]
      exact congrArg Units.val (hg.2 : GeneralLinearGroup.det g = 1))
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
    let P : SpecialLinearGroup (Fin m) K → Prop := fun M => ∃ z ∈ S0 (fix F'), z.val = M.1.map K.subtype
    have mu : ∀ A B, P A → P B → P (A * B) := fun A B ⟨a, ha, e⟩ ⟨b, hb, e'⟩ =>
      ⟨a * b, mul_mem ha hb, by
        change _ = (A.1 * B.1).map K.subtype
        rw [Matrix.map_mul, ← e, ← e']; rfl⟩
    have tv : ∀ (i j : Fin m) (hij : i ≠ j) (a : K), P (SpecialLinearGroup.transvection hij a) := by
      intro i j hij a
      have e : (tv0 i j hij (a : k)).val = (SpecialLinearGroup.transvection hij a).1.map K.subtype := by
        simp only [elemTransvection_val, SpecialLinearGroup.transvection_coe, Matrix.map_add, map_add,
          Matrix.map_single, map_zero, map_one, Matrix.map_one, implies_true]; rfl
      refine ⟨_, ?_, e⟩
      by_cases h1 : tv0 i j hij (a : k) = 1
      · exact h1 ▸ one_mem _
      refine Subgroup.subset_closure ⟨lift _ _ e, fun h => h1 (Units.ext (sub_eq_zero.1 h)),
        Pi.single i (a : k), Pi.single j 1, by simp [hij, hij.symm], ?_⟩
      rw [elemTransvection_val, add_sub_cancel_left]
      ext x y; simp [vecMulVec_apply, single_apply, Pi.single_apply, eq_comm, ite_and]
      split_ifs <;> rfl
    obtain ⟨z, hz, e⟩ := SpecialLinearGroup.diagonal_transvection_induction' P ⟨M, dM⟩
      (fun i j hij c hc => by
        rw [diag_eq]
        exact mu _ _ (mu _ _ (mu _ _ (tv ..) (tv ..)) (tv ..)) (mu _ _ (mu _ _ (tv ..) (tv ..)) (tv ..)))
      tv mu
    rwa [show g = z from Units.ext e.symm]
  · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < l ^ f - 1 by omega)
    refine unitary (uni_iff h) (fld hq) (δ := δ) ?_ ?_ (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (l := ⟨2, by omega⟩) (by simp) (by simp) (by simp) fun u hu => ?_
    · rw [iterateFrobenius_def, show l ^ f = l ^ f - 1 + 1 by omega, pow_succ, hδ, neg_one_mul]
    · rintro rfl; rw [zero_pow (by omega)] at hδ; simp at hδ
    · have hdet : GeneralLinearGroup.det u ^ ε = GeneralLinearGroup.det u := by rw [← g3, mem_fix.1 hu]
      exact (g1 _).trans (congrArg dU (funext fun x => by
        simp [Pi.mulSingle_apply, apply_ite (· ^ ε), hdet]))
end LarsenPinkRootElements
end
section

open scoped MatrixGroups Matrix
open MvPolynomial LarsenPink

namespace LarsenPinkRootElements
variable {m : ℕ} {K : Type} [Field K]

theorem eval_co (y : Mat m K) (P : MvPolynomial (Fin m × Fin m) K) : eval (co y) P = ev y P := by
  simp [ev, co, aeval_eq_eval]; rfl

theorem co_inj : Function.Injective (co (m := m) (k := K)) := fun a b e => by
  ext i j; exact congrFun e (i, j)

theorem co_of (s : Fin m × Fin m → K) : co (Matrix.of fun i j => s (i, j)) = s := rfl

noncomputable def evH (y : Mat m K) : MvPolynomial (Fin m × Fin m) K →+* K := eval (co y)

theorem gen_map (y : Mat m K) : (gen m K).map (evH y) = y := by
  ext i j; simp [gen, evH, co]

theorem C_map (a y : Mat m K) : (a.map C).map (evH y) = a := by
  ext i j; simp [evH]

theorem ev_det (y : Mat m K) : ev y (gen m K).det = y.det := by
  rw [← eval_co]; change evH y _ = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, gen_map]

theorem ev_ev' (y : Mat m K) (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) K))
    (R : MvPolynomial (Fin m × Fin m) K) : ev y (ev M R) = ev (M.map (evH y)) R := by
  rw [ev_ev]; congr 2

theorem det_ne : (gen m K).det ≠ 0 := fun h => by
  have := ev_det (1 : Mat m K)
  rw [h] at this; simp [ev] at this

theorem pmap_mat {σ : Type} (M : Matrix (Fin m) (Fin m) (MvPolynomial σ K)) (s : σ → K) :
    pmap (co M) s = co (M.map (eval s)) := rfl

theorem dim_lmul (G : Geo K) (a : Mat m K) {S : Set (Mat m K)} {d : ℕ} (h : DimLt (co '' S) d) :
    DimLt (co '' ((a * ·) '' S)) d := by
  refine G.mono ?_ le_rfl ((G.image (co (a.map C * gen m K))).1 d h)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
  rw [pmap_mat]; change co ((_ : Matrix _ _ _).map (evH y)) = _
  rw [Matrix.map_mul, gen_map, C_map]

theorem dim_cone (G : Geo K) {S : Set (Mat m K)} {d : ℕ} (h : DimLt (co '' S) (d + 1)) :
    DimLt (co '' {z | ∃ c : K, ∃ y ∈ S, z = c • y}) (d + 2) := by
  have := (G.prod (X := co '' S) (Y := (Set.univ : Set (Unit → K)))).1 d 1 h (G.univ Unit).1
  refine G.mono ?_ le_rfl
    ((G.image (fun ij : Fin m × Fin m => X (Sum.inr ()) * X (Sum.inl ij))).1 _ this)
  rintro _ ⟨_, ⟨c, y, hy, rfl⟩, rfl⟩
  refine ⟨Sum.elim (co y) fun _ => c, ⟨⟨y, hy, rfl⟩, trivial⟩, ?_⟩
  funext ij; simp [pmap, co]

theorem exists_poly {S : Set (Mat m K)} (h : DimLt (co '' S) (m ^ 2)) :
    ∃ Q : MvPolynomial (Fin m × Fin m) K, Q ≠ 0 ∧ ∀ y ∈ S, ev y Q = 0 := by
  let e : Fin (m ^ 2) ≃ Fin m × Fin m := (Fintype.equivFinOfCardEq (by simp [sq])).symm
  obtain ⟨Q, h0, hQ⟩ := h fun i => X (e i)
  refine ⟨rename e Q, fun h => h0 (rename_injective _ e.injective (by simpa using h)), fun y hy => ?_⟩
  rw [← eval_co, eval_rename]
  simpa [Function.comp_def] using hQ _ ⟨y, hy, rfl⟩

theorem irr_SL (G : Geo K) (hm : 0 < m) : Irr (co '' {y : Mat m K | y.det = 1}) := by
  have h1 := G.irrOpen (gen m K).det (G.univ (Fin m × Fin m)).2
    ⟨co 1, trivial, by rw [eval_co, ev_det]; simp⟩
  have h2 := (G.inv (gen m K).det).2 h1 fun s hs => hs.2
  let i0 : Fin m := ⟨0, hm⟩
  let M : Matrix (Fin m) (Fin m) (MvPolynomial (Option (Fin m × Fin m)) K) :=
    Matrix.of (fun i j => X (some (i, j))) * Matrix.diagonal (Function.update 1 i0 (X none))
  have hM : ∀ w : Option (Fin m × Fin m) → K, M.map (eval w) =
      Matrix.of (fun i j => w (some (i, j))) * Matrix.diagonal (Function.update 1 i0 (w none)) := by
    intro w; ext i j
    simp only [M, Matrix.map_apply, Matrix.mul_diagonal, Matrix.of_apply, map_mul, eval_X]
    by_cases h : j = i0 <;> simp [h]
  convert (G.image (co M)).2 h2 using 1
  ext s
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy : y.det = 1 := hy
    have e : (fun o : Option (Fin m × Fin m) => o.elim 1 (co y)) ∘ some = co y := rfl
    refine ⟨fun o => o.elim 1 (co y), ⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩
    · rw [e, eval_co, ev_det, hy]; exact one_ne_zero
    · rw [e, eval_co, ev_det, hy]; simp
    · rw [pmap_mat, hM]; simp; rfl
  · rintro ⟨w, ⟨-, hw⟩, rfl⟩
    refine ⟨_, ?_, (pmap_mat M w).symm⟩
    rw [← co_of (w ∘ some), eval_co, ev_det] at hw
    change Matrix.det _ = 1
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _), mul_comm]
    simpa using hw

theorem exists_root [IsAlgClosed K] (hm : 0 < m) {g : Mat m K} (h : g.det ≠ 0) :
    ∃ c : K, ∃ y : Mat m K, y.det = 1 ∧ g = c • y := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq g.det hm
  have z0 : z ≠ 0 := by rintro rfl; exact h (by rw [← hz, zero_pow hm.ne'])
  exact ⟨z, z⁻¹ • g, by simp [hz, h], by simp [smul_smul, z0]⟩

theorem not_dim_SL [IsAlgClosed K] (G : Geo K) (hm : 3 ≤ m) :
    ¬ DimLt (co '' {y : Mat m K | y.det = 1}) (m ^ 2 - 1) := fun h => by
  obtain ⟨d, hd⟩ : ∃ d, m ^ 2 = d + 2 := ⟨m ^ 2 - 2, by have : 9 ≤ m ^ 2 := by nlinarith
                                                        omega⟩
  rw [hd] at h
  refine G.opn (gen m K).det det_ne (G.mono ?_ (by simp [← hd, sq]) (dim_cone G h))
  intro s hs
  refine ⟨Matrix.of fun i j => s (i, j), ?_, rfl⟩
  rw [← co_of s, Set.mem_setOf_eq, eval_co, ev_det] at hs
  exact exists_root (by omega) hs

end LarsenPinkRootElements
end
section

open scoped MatrixGroups Matrix
open MvPolynomial LarsenPink Matrix.ProjGenLinGroup

namespace LarsenPinkRootElements
variable {m : ℕ} {K : Type} [Field K]

def cl (S : Set (Mat m K)) : Set (Mat m K) :=
  {y | ∀ P : MvPolynomial (Fin m × Fin m) K, (∀ s ∈ S, ev s P = 0) → ev y P = 0}

theorem sub_cl (S : Set (Mat m K)) : S ⊆ cl S := fun y hy _ h => h y hy

theorem dim_cl {S : Set (Mat m K)} {d : ℕ} (h : DimLt (co '' S) d) : DimLt (co '' cl S) d := fun f => by
  obtain ⟨Q, h0, hQ⟩ := h f
  have e : ∀ s : Fin m × Fin m → K, eval (fun i => eval s (f i)) Q = eval s (aeval f Q) := fun s => by
    rw [← aeval_eq_eval, ← aeval_eq_eval s, ← AlgHom.comp_apply, comp_aeval]
  refine ⟨Q, h0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [e, eval_co]
  exact hy _ fun s hs => by rw [← eval_co, ← e]; exact hQ _ ⟨s, hs, rfl⟩

theorem ev_lmul (a y : Mat m K) (P : MvPolynomial (Fin m × Fin m) K) :
    ev y (ev (a.map C * gen m K) P) = ev (a * y) P := by
  rw [ev_ev', Matrix.map_mul, gen_map, C_map]

theorem cl_lmul {S T : Set (Mat m K)} {a : Mat m K} (h : ∀ y ∈ S, a * y ∈ cl T) :
    ∀ y ∈ cl S, a * y ∈ cl T := fun y hy P hP => by
  rw [← ev_lmul]
  exact hy _ fun s hs => by rw [ev_lmul]; exact h s hs P hP

theorem irr_prod (G : Geo K) {X : Set (Mat m K)} (h : Irr (co '' X)) (γ : Mat m K) :
    Irr (co '' {z | ∃ x ∈ X, ∃ y ∈ X, z = x * γ * y}) := by
  let M : Matrix (Fin m) (Fin m) (MvPolynomial ((Fin m × Fin m) ⊕ (Fin m × Fin m)) K) :=
    Matrix.of (fun i j => MvPolynomial.X (Sum.inl (i, j))) * γ.map C *
      Matrix.of fun i j => MvPolynomial.X (Sum.inr (i, j))
  have hM : ∀ w, M.map (eval w) = Matrix.of (fun i j => w (Sum.inl (i, j))) * γ *
      Matrix.of fun i j => w (Sum.inr (i, j)) := fun w => by
    ext i j; simp [M, Matrix.mul_apply]
  convert (G.image (co M)).2 (G.prod.2 h h) using 1
  ext s
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨Sum.elim (co x) (co y), ⟨⟨x, hx, rfl⟩, y, hy, rfl⟩, by rw [pmap_mat, hM]; rfl⟩
  · rintro ⟨w, ⟨⟨x, hx, e1⟩, y, hy, e2⟩, rfl⟩
    refine ⟨_, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [pmap_mat, hM]
    congr 3 <;> ext i j
    · exact congrFun e1 (i, j)
    · exact congrFun e2 (i, j)

theorem esc (hG : GeometryOverInfiniteFields) (hN : NormalSL) : Esc := by
  intro m b K _ _ A X hm hA hX hi h0 h1 hb hb'
  classical
  have G := hG K
  by_contra hc
  push Not at hc
  have k1 : ∀ γ ∈ A, ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ X, γ.adjugate * (x.adjugate * x') * γ * y ∈ cl X := by
    intro γ hγ x hx x' hx' y hy P hP
    have inv : γ.adjugate * x.adjugate * (x * γ) = 1 := by
      rw [← Matrix.adjugate_mul_distrib, Matrix.adjugate_mul, Matrix.det_mul, hX x hx, hA.1 γ hγ]; simp
    by_contra ne
    have := G.cut (ev ((γ.adjugate * x.adjugate).map C * gen m K) P) (irr_prod G hi γ) (hc γ hγ)
      ⟨_, ⟨_, ⟨x', hx', y, hy, rfl⟩, rfl⟩, by rw [eval_co, ev_lmul]; simpa [mul_assoc] using ne⟩
    have h2 : DimLt (co '' ((x * γ * ·) '' X)) b := G.mono (by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨fun R hR => hR _ ⟨_, ⟨x, hx, z, hz, rfl⟩, rfl⟩, by
        rw [eval_co, ev_lmul, ← mul_assoc, inv, one_mul]; exact hP z hz⟩) le_rfl this
    have h3 := dim_lmul G (γ.adjugate * x.adjugate) h2
    simp only [Set.image_image, ← mul_assoc _ (x * γ), inv, one_mul] at h3
    exact h0 h3
  have k2 : ∀ γ : Mat m K, γ.det = 1 → ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ cl X,
      γ.adjugate * (x.adjugate * x') * γ * y ∈ cl X := by
    intro γ hγ x hx x' hx'
    refine cl_lmul fun y hy P hP => ?_
    have e : ∀ γ : Mat m K, ev γ (ev ((gen m K).adjugate * (x.adjugate * x').map C * gen m K * y.map C) P)
        = ev (γ.adjugate * (x.adjugate * x') * γ * y) P := fun γ => by
      rw [ev_ev', Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, C_map, C_map, gen_map,
        ← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, gen_map]
    rw [← e]
    exact hA.2 _ (fun γ hγ => by rw [e]; exact k1 γ hγ x hx x' hx' y hy P hP) γ hγ
  have adj : ∀ g : GL (Fin m) K, g.val.det = 1 → g.val.adjugate = g⁻¹.val := fun g hg => by
    rw [Matrix.coe_units_inv, Matrix.inv_def, hg]; simp
  let N : Subgroup (GL (Fin m) K) :=
    { carrier := {h | h.val.det = 1 ∧ ∀ γ : GL (Fin m) K, γ.val.det = 1 → ∀ y ∈ cl X,
        (γ⁻¹ * h * γ).val * y ∈ cl X ∧ (γ⁻¹ * h⁻¹ * γ).val * y ∈ cl X}
      one_mem' := ⟨by simp, fun γ _ y hy => by simpa using hy⟩
      mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun γ hγ y hy =>
        ⟨by simpa [mul_assoc] using (ha.2 γ hγ _ (hb.2 γ hγ y hy).1).1,
         by simpa [mul_assoc] using (hb.2 γ hγ _ (ha.2 γ hγ y hy).2).2⟩⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], fun γ hγ y hy => by
        rw [inv_inv]; exact (ha.2 γ hγ y hy).symm⟩ }
  let u : ∀ x ∈ X, GL (Fin m) K := fun x hx =>
    Matrix.GeneralLinearGroup.mkOfDetNeZero x (by rw [hX x hx]; exact one_ne_zero)
  have hu : ∀ x hx, (u x hx).val = x := fun _ _ => rfl
  have mem : ∀ x hx x' hx', (u x hx)⁻¹ * u x' hx' ∈ N := fun x hx x' hx' =>
    ⟨by simp [hu, hX x hx, hX x' hx'], fun γ hγ y hy => by
      have a := k2 γ hγ (u x hx).val hx (u x' hx').val hx' y hy
      have b := k2 γ hγ (u x' hx').val hx' (u x hx).val hx y hy
      rw [adj γ hγ, adj (u x hx) (hX _ hx)] at a
      rw [adj γ hγ, adj (u x' hx') (hX _ hx')] at b
      exact ⟨a, by rw [mul_inv_rev, inv_inv]; exact b⟩⟩
  obtain ⟨_, x, hx, rfl⟩ := hi.1
  obtain ⟨x', hx', nc⟩ : ∃ x', ∃ hx' : x' ∈ X, (u x hx)⁻¹ * u x' hx' ∉ Subgroup.center _ := by
    by_contra hh
    push Not at hh
    refine h0 (G.mono le_rfl hb (G.one.2 (Set.Finite.image _ ?_)))
    refine (((Polynomial.nthRoots m (1 : K)).toFinset.finite_toSet).image (· • x)).subset fun y hy => ?_
    obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 ((mk_eq_one.2 (hh y hy)).symm : mk 1 = _)
    have e : y = (c : K) • x := by
      have := congrArg Units.val ((eq_inv_mul_iff_mul_eq).1 hc)
      rw [hu y hy] at this
      refine this.symm.trans ?_
      simp [hu, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    refine ⟨c, ?_, e.symm⟩
    have := hX y hy
    rw [e, Matrix.det_smul, hX x hx] at this
    simpa [Polynomial.mem_nthRoots (show 0 < m by omega)] using this
  have all := hN m K N hm (fun g hg => hg.1) (fun g hg y hy => ⟨by simp [hg.1, hy], fun γ hγ z hz => by
    simpa [mul_assoc] using hg.2 (y⁻¹ * γ) (by simp [hy, hγ]) z hz⟩) ⟨_, mem x hx x' hx', nc⟩
  refine not_dim_SL G hm (G.mono (Set.image_mono fun y hy => ?_) (by omega) (dim_cl h1))
  have hy : y.det = 1 := hy
  let v := Matrix.GeneralLinearGroup.mkOfDetNeZero y (by rw [hy]; exact one_ne_zero)
  have := ((all (v * (u x hx)⁻¹) (by simp [v, hu, hy, hX x hx])).2 1 (by simp) (u x hx).val
    (sub_cl X hx)).1
  rw [← Units.val_mul] at this
  simpa [v] using this

end LarsenPinkRootElements
end
section

open scoped MatrixGroups Matrix
open MvPolynomial LarsenPink LarsenPink.D Matrix Matrix.ProjGenLinGroup

namespace LarsenPinkRootElements.Big
variable {m : ℕ} {k : Type} [Field k]

theorem deg_aeval {σ : Type} (f : σ → MvPolynomial σ k) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ k) : (aeval f P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hd))
  refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (d i) (hf i)

noncomputable def tr (a b : Mat m k) :
    MvPolynomial (Fin m × Fin m) k →ₐ[k] MvPolynomial (Fin m × Fin m) k :=
  aeval (co (a.map C * gen m k * b.map C))

theorem ev_tr (a b y : Mat m k) (P) : ev y (tr a b P) = ev (a * y * b) P := by
  have := ev_ev' y (a.map C * gen m k * b.map C) P
  rwa [Matrix.map_mul, Matrix.map_mul, gen_map, C_map, C_map] at this

theorem deg_tr (a b : Mat m k) (P) : (tr a b P).totalDegree ≤ P.totalDegree := by
  refine deg_aeval _ (fun ij => ?_) P
  simp only [co, Matrix.mul_apply, Matrix.map_apply]
  refine totalDegree_finsetSum_le fun x _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  refine totalDegree_finsetSum_le fun x _ => (totalDegree_mul _ _).trans ?_
  simp [gen]

theorem zero_of [Infinite k] {P : MvPolynomial (Fin m × Fin m) k} (h : ∀ y : Mat m k, ev y P = 0) :
    P = 0 := MvPolynomial.funext fun x => by
  rw [← co_of x, eval_co, h, map_zero]

theorem zero_of_GL [Infinite k] {P : MvPolynomial (Fin m × Fin m) k}
    (h : ∀ g : GL (Fin m) k, ev g.val P = 0) : P = 0 := by
  refine (mul_eq_zero.1 (zero_of (P := P * (gen m k).det) fun y => ?_)).resolve_right det_ne
  rw [← eval_co, map_mul, eval_co, eval_co, ev_det]
  by_cases e : y.det = 0
  · rw [e, mul_zero]
  · rw [show ev y P = 0 from h (GeneralLinearGroup.mkOfDetNeZero y e), zero_mul]

noncomputable def Van (H : Subgroup (GL (Fin m) k)) (d : ℕ) :
    Submodule k (MvPolynomial (Fin m × Fin m) k) where
  carrier := {P | P.totalDegree ≤ d ∧ ∀ g ∈ H, ev g.val P = 0}
  zero_mem' := ⟨by simp, fun g _ => map_zero _⟩
  add_mem' := fun {a b} ha hb => ⟨(totalDegree_add _ _).trans (max_le ha.1 hb.1), fun g hg => by
    have := congrArg₂ (· + ·) (ha.2 g hg) (hb.2 g hg)
    simpa [ev] using this⟩
  smul_mem' := fun c a ha => ⟨(totalDegree_smul_le _ _).trans ha.1, fun g hg => by
    have := congrArg (c * ·) (ha.2 g hg)
    simpa [ev] using this⟩

theorem tr_mem {H : Subgroup (GL (Fin m) k)} {d : ℕ} {h : GL (Fin m) k}
    (hh : ∀ P ∈ Van H d, ev h.val P = 0) : ∀ P ∈ Van H d, tr 1 h.val P ∈ Van H d :=
  fun P hP => ⟨(deg_tr _ _ _).trans hP.1, fun g hg => by
    have := hh (tr g.val 1 P) ⟨(deg_tr _ _ _).trans hP.1, fun a ha => by
      rw [ev_tr, mul_one, ← Units.val_mul]; exact hP.2 _ (mul_mem hg ha)⟩
    rw [ev_tr, mul_one] at this
    rwa [ev_tr, one_mul]⟩

def Clo [Infinite k] (H : Subgroup (GL (Fin m) k)) (d : ℕ) : Subgroup (GL (Fin m) k) where
  carrier := {g | ∀ P ∈ Van H d, ev g.val P = 0}
  one_mem' := fun P hP => hP.2 1 (one_mem _)
  mul_mem' := fun {a b} ha hb P hP => by
    have := ha _ (tr_mem hb P hP)
    rwa [ev_tr, one_mul] at this
  inv_mem' := fun {a} ha P hP => by
    have : Module.Finite k (Van H d) := Submodule.finiteDimensional_of_le
      (S₂ := restrictTotalDegree (Fin m × Fin m) k d) fun P hP => (mem_restrictTotalDegree _ _ _).2 hP.1
    let f : Van H d →ₗ[k] Van H d := (tr 1 a.val).toLinearMap.restrict (tr_mem ha)
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x e => Subtype.ext
      (zero_of fun y => by
        have := ev_tr 1 a.val (y * a⁻¹.val) x.1
        rw [show tr 1 a.val x.1 = 0 from congrArg Subtype.val e] at this
        simpa [ev, mul_assoc] using this.symm)
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hf ⟨P, hP⟩
    rw [show P = tr 1 a.val v.1 from (congrArg Subtype.val hv).symm, ev_tr]
    simpa using v.2.2 1 (one_mem _)

def Dat (t : ℕ) (Γ : Subgroup (GL (Fin m) k)) : Prop :=
  ∃ (q : ℕ) (x φ : GL (Fin m) k) (ζ : k), Finite Γ ∧ t.Prime ∧ orderOf (q : ZMod t) = m ∧
    IsPrimitiveRoot ζ t ∧ x.val = Matrix.diagonal (fun j => ζ ^ q ^ j.val) ∧ x ∈ Γ ∧ φ ∈ Γ ∧
    φ * x * φ⁻¹ = x ^ q ∧ ∃ g ∈ Γ, ¬ ∃ τ, Mono g τ

theorem no_poly (hm : m.Prime) (d : ℕ) : ∃ J, ∀ (t : ℕ) (k : Type) [Field k] [Infinite k]
    (Γ : Subgroup (GL (Fin m) k)), J < t → Dat t Γ → ∀ P ∈ Van (Γ ⊔ Subgroup.center _) d, P = 0 := by
  obtain ⟨J, hJ⟩ := torusFull m d hm
  refine ⟨J, fun t k _ _ Γ h1 ⟨q, x, φ, ζ, _, ht, ho, hζ, hx, hxΓ, hφ, hc, hn⟩ P hP => ?_⟩
  have : NeZero m := ⟨hm.ne_zero⟩
  obtain ⟨-, mo⟩ := cyc_of ht ho hζ hx hc
  have le : Γ ⊔ Subgroup.center _ ≤ Clo (Γ ⊔ Subgroup.center _) d := fun g hg P hP => hP.2 g hg
  have hS : CutBy (Clo (Γ ⊔ Subgroup.center _) d) (Van (Γ ⊔ Subgroup.center _) d) := fun _ => Iff.rfl
  have l1 := le_sup_left.trans le
  have := rootFull m k _ _ φ _ hm inferInstance hS
    (hJ k _ _ t q ζ x hS (fun _ h => h.1) (le_sup_right.trans le) inferInstance ht h1 ho hζ hx
      (l1 hxΓ)) (l1 hφ) mo sameCycle_add (hn.imp fun g hg => ⟨l1 hg.1, hg.2⟩)
  exact zero_of_GL fun g => (this ▸ Subgroup.mem_top g : g ∈ Clo _ d) P hP

theorem tilde_fin (hm : 0 < m) {Γ : Subgroup (GL (Fin m) k)} (h : Finite Γ) : Finite (tilde Γ) := by
  classical
  have f : ∀ a : k, {c : kˣ | (c : k) ^ m = a}.Finite := fun a =>
    ((Polynomial.nthRoots m a).toFinset.finite_toSet.preimage Units.val_injective.injOn).subset
      fun c hc => by simpa [Polynomial.mem_nthRoots hm] using hc
  refine Set.Finite.to_subtype (Set.Finite.subset ((Set.toFinite (Γ : Set _)).biUnion fun u _ =>
    (f u.val.det⁻¹).image fun c => u * GeneralLinearGroup.scalar _ c) fun g hg => ?_)
  obtain ⟨u, hu, c, rfl⟩ := mem_sup_center hg.1
  refine Set.mem_biUnion hu ⟨c, ?_, rfl⟩
  have : GeneralLinearGroup.det _ = 1 := hg.2
  rw [map_mul, scalar_eq, det_diagUnit] at this
  exact eq_inv_of_mul_eq_one_right (by simpa using congrArg Units.val this)

theorem tilde_card [IsAlgClosed k] (hm : 2 ≤ m) {t : ℕ} {Γ : Subgroup (GL (Fin m) k)}
    (h : Dat t Γ) : t ≤ Nat.card (tilde Γ) := by
  obtain ⟨q, x, φ, ζ, hΓ, ht, ho, hζ, hx, hxΓ, -, hc, -⟩ := h
  have : NeZero m := ⟨by omega⟩
  have := tilde_fin (by omega) hΓ
  obtain ⟨inj, -⟩ := cyc_of ht ho hζ hx hc
  have hxt : x ^ t = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hx, Matrix.diagonal_pow, Units.val_one, ← Matrix.diagonal_one]
    congr 1; funext j; rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  obtain ⟨u, hu, c, e⟩ := mem_sup_center (le_tilde (by omega) Γ hxΓ)
  have : Fact t.Prime := ⟨ht⟩
  have o : orderOf (ProjGenLinGroup.mk x) = t := by
    refine orderOf_eq_prime (by rw [← map_pow, hxt, map_one]) fun a3 => ?_
    obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 (a3.symm : ProjGenLinGroup.mk 1 = _)
    rw [one_mul, scalar_eq] at hc
    have d : ∀ i : Fin m, ζ ^ q ^ i.val = c := fun i => by
      have := congrArg (fun g : GL (Fin m) k => g.val i i) hc
      simpa [hx, diagUnit_val₂] using this.symm
    have := inj ((d ⟨0, by omega⟩).trans (d ⟨1, by omega⟩).symm)
    simp at this
  rw [e, map_mul, mk_scalar, mul_one] at o
  exact Nat.le_of_dvd Nat.card_pos
    (o ▸ (orderOf_map_dvd ProjGenLinGroup.mk u).trans (Subgroup.orderOf_dvd_natCard _ hu))

end LarsenPinkRootElements.Big
end
section

open scoped MatrixGroups Matrix
open Filter LarsenPink LarsenPinkRootElements.LarsenPinkInequality₂ Module

namespace LarsenPinkRootElements.Big
variable {m : ℕ} {k : ℕ → Type} [∀ n, Field (k n)]

def ultrafilterNullIdeal₇ (k : ℕ → Type) [∀ n, Field (k n)] (U : Ultrafilter ℕ) : Ideal (∀ n, k n) where
  carrier := {a | ∀ᶠ n in (U : Filter ℕ), a n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := fun {a b} ha hb => by
    filter_upwards [ha, hb] with n h1 h2
    simp [h1, h2]
  smul_mem' := fun c a ha => by
    filter_upwards [ha] with n h1
    simp [h1]

theorem isMaximal_nul_ultrafilter (U : Ultrafilter ℕ) : (ultrafilterNullIdeal₇ k U).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x le hx hJ => ?_⟩
  · obtain ⟨n, hn⟩ := Eventually.exists h
    exact one_ne_zero hn
  · have : 1 - (fun n => (x n)⁻¹) * x ∈ ultrafilterNullIdeal₇ k U :=
      (Ultrafilter.eventually_not.2 hx).mono fun n hn => by simp [hn]
    simpa using J.add_mem (le this) (J.mul_mem_left (fun n => (x n)⁻¹) hJ)

variable {K : Type} [Field K] {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K}

theorem alg_closed [∀ n, IsAlgClosed (k n)] (h : IsUltraproduct U π) : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root K fun p hp hi => ?_
  obtain ⟨P, rfl, hd, hP⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective π h.1 p)) hp
  have : ∀ n, ∃ x, (P.map (Pi.evalRingHom k n)).IsRoot x := fun n =>
    IsAlgClosed.exists_root _ (by
      rw [hP.degree_map, ← hP.degree_map π]; exact (Polynomial.degree_pos_of_irreducible hi).ne')
  choose x hx using this
  refine ⟨π x, ?_⟩
  rw [Polynomial.eval_map_apply, show P.eval x = 0 from funext fun n => ?_, map_zero]
  exact (Polynomial.eval_map_apply (Pi.evalRingHom k n) x).symm.trans (hx n)

theorem exists_UP (k : ℕ → Type) [∀ n, Field (k n)] (U : Ultrafilter ℕ) :
    ∃ (K : Type) (_ : Field K) (π : (∀ n, k n) →+* K), IsUltraproduct U π :=
  haveI := isMaximal_nul_ultrafilter (k := k) U
  ⟨_ ⧸ ultrafilterNullIdeal₇ k U, Ideal.Quotient.field _, Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective,
    fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

theorem ev_all {α : ℕ → Type} [∀ n, Nonempty (α n)] {P : ∀ n, α n → Prop}
    (h : ∀ a : ∀ n, α n, ∀ᶠ n in (U : Filter ℕ), P n (a n)) :
    ∀ᶠ n in (U : Filter ℕ), ∀ a, P n a := by
  have : ∀ n, ∃ a, P n a → ∀ b, P n b := fun n => by
    by_cases e : ∀ b, P n b
    · exact ⟨Classical.arbitrary _, fun _ => e⟩
    · obtain ⟨b, hb⟩ := not_forall.1 e
      exact ⟨b, fun x => (hb x).elim⟩
  choose a ha using this
  exact (h a).mono ha

theorem ev_imp {p q : ℕ → Prop} (h : (∀ᶠ n in (U : Filter ℕ), p n) → ∀ᶠ n in (U : Filter ℕ), q n) :
    ∀ᶠ n in (U : Filter ℕ), p n → q n := Ultrafilter.eventually_imp.2 h

theorem ev_ex {α : ℕ → Type} [∀ n, Nonempty (α n)] {P : ∀ n, α n → Prop}
    (h : ∀ᶠ n in (U : Filter ℕ), ∃ a, P n a) :
    ∃ a : ∀ n, α n, ∀ᶠ n in (U : Filter ℕ), P n (a n) := by
  by_contra e
  have := ev_all (U := U) (P := fun n a => ¬ P n a) fun a =>
    Ultrafilter.eventually_not.2 fun x => e ⟨a, x⟩
  obtain ⟨n, ⟨a, h1⟩, h2⟩ := (h.and this).exists
  exact h2 a h1

def limRingHom (π : (∀ n, k n) →+* K) : (∀ n, Mat m (k n)) →+* Mat m K :=
  π.mapMatrix.comp (Matrix.piRingEquiv (ι := ℕ) (n := Fin m) (β := k)).symm.toRingHom

theorem limRingHom_eq (a : ∀ n, Mat m (k n)) : limRingHom π a = lim π a := rfl

theorem lim_smul (c : ∀ n, k n) (a : ∀ n, Mat m (k n)) :
    lim π (fun n => c n • a n) = π c • lim π a := by
  ext i j
  simp only [lim, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← map_mul]
  rfl

theorem lim_eq (h : IsUltraproduct U π) (a b : ∀ n, Mat m (k n)) :
    lim π a = lim π b ↔ ∀ᶠ n in (U : Filter ℕ), a n = b n := by
  simp only [← Matrix.ext_iff, lim, Matrix.of_apply, pi_eq h, eventually_all]

theorem lim_surj (h : IsUltraproduct U π) (y : Mat m K) : ∃ a, lim π a = y := by
  obtain ⟨a, ha⟩ := ultralimitVec_surjective h (co y)
  exact ⟨fun n => un (a n), co_inj ha.symm⟩

theorem mem_star (h : IsUltraproduct U π) (S : ∀ n, Set (Mat m (k n))) (a : ∀ n, Mat m (k n)) :
    lim π a ∈ star U π S ↔ ∀ᶠ n in (U : Filter ℕ), a n ∈ S n := by
  refine ⟨fun ⟨b, hb, e⟩ => ?_, fun ha => ⟨a, ha, rfl⟩⟩
  filter_upwards [hb, (lim_eq h a b).1 e] with n h1 h2
  rwa [h2]

theorem lim_det (a : ∀ n, Mat m (k n)) : (lim π a).det = π fun n => (a n).det := by
  have : (fun n => (a n).det) = (Matrix.of fun i j n => a n i j).det :=
    funext fun n => ((Pi.evalRingHom k n).map_det (Matrix.of fun i j n => a n i j)).symm
  rw [this, π.map_det]; rfl

open MvPolynomial in
theorem lim_ev (a : ∀ n, Mat m (k n)) (P : MvPolynomial (Fin m × Fin m) (∀ n, k n)) :
    ev (lim π a) (map π P) = π fun n => ev (a n) (map (Pi.evalRingHom k n) P) := by
  have key : ∀ {R : Type} [Field R] (f : (∀ n, k n) →+* R) (y : Mat m R),
      (∀ i j, y i j = f fun n => a n i j) →
      ev y (map f P) = f (eval (fun ij n => a n ij.1 ij.2) P) := fun f y hy => by
    rw [← eval_co, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
    congr 1; funext ij; exact hy _ _
  rw [key π (lim π a) fun _ _ => rfl]
  congr 1; funext n
  exact (key (Pi.evalRingHom k n) (a n) fun _ _ => rfl).symm

def sS (h : IsUltraproduct U π) (C : ∀ n, Submodule (k n) (Mat m (k n))) : Submodule K (Mat m K) where
  carrier := star U π fun n => C n
  zero_mem' := ⟨0, Eventually.of_forall fun n => (C n).zero_mem, (map_zero (limRingHom π)).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, (ha.and hb).mono fun n x => add_mem x.1 x.2, (map_add (limRingHom π) a b).symm⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := h.1 c
    exact ⟨_, ha.mono fun n x => (C n).smul_mem (c n) x, (lim_smul c a).symm⟩

def sA (h : IsUltraproduct U π) (C : ∀ n, Subalgebra (k n) (Mat m (k n))) : Subalgebra K (Mat m K) :=
  (sS h fun n => (C n).toSubmodule).toSubalgebra
    ⟨1, Eventually.of_forall fun n => (C n).one_mem, (map_one (limRingHom π)).symm⟩ (by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a * b, (ha.and hb).mono fun n x => (C n).mul_mem x.1 x.2, (map_mul (limRingHom π) a b).symm⟩)

theorem lim_comb {r : ℕ} (c : ∀ n, Fin r → k n) (v : ∀ n, Fin r → Mat m (k n)) :
    lim π (fun n => ∑ i, c n i • v n i) = ∑ i, π (fun n => c n i) • lim π fun n => v n i := by
  rw [show (fun n => ∑ i, c n i • v n i) = ∑ i, fun n => c n i • v n i from funext fun n => by simp,
    ← limRingHom_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => lim_smul _ _

theorem linearIndependent_lim_iff (h : IsUltraproduct U π) {r : ℕ} (v : ∀ n, Fin r → Mat m (k n)) :
    LinearIndependent K (fun i => lim π fun n => v n i) ↔
      ∀ᶠ n in (U : Filter ℕ), LinearIndependent (k n) (v n) := by
  have z : ∀ a : ∀ n, Mat m (k n), lim π a = 0 ↔ ∀ᶠ n in (U : Filter ℕ), a n = 0 := fun a => by
    rw [← map_zero (limRingHom π)]; exact lim_eq h a 0
  simp only [Fintype.linearIndependent_iff]
  refine ⟨fun H => ev_all fun c => ev_imp fun hc => eventually_all.2 fun i => (h.2 _).1 ?_,
    fun H g hg i => ?_⟩
  · exact H (fun i => π fun n => c n i) (by rw [← lim_comb, z]; exact hc) i
  · obtain ⟨c, rfl⟩ := ultralimitVec_surjective h g
    refine (h.2 _).2 ?_
    filter_upwards [H, (z _).1 ((lim_comb c v).trans hg)] with n h1 h2 using h1 _ h2 i

theorem le_rank {F : Type} [Field F] (C : Submodule F (Mat m F)) (r : ℕ) : r ≤ finrank F C ↔
    ∃ v : Fin r → Mat m F, (∀ i, v i ∈ C) ∧ LinearIndependent F v := by
  refine ⟨fun h => ?_, fun ⟨v, h1, h2⟩ => ?_⟩
  · obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h
    exact ⟨fun i => v i, fun i => (v i).2, hv.map' C.subtype C.ker_subtype⟩
  · simpa using (LinearIndependent.of_comp C.subtype
      (v := fun i => (⟨v i, h1 i⟩ : C)) h2).fintype_card_le_finrank

theorem eventually_finrank_eq_limSubmodule (h : IsUltraproduct U π) (C : ∀ n, Submodule (k n) (Mat m (k n))) :
    ∀ᶠ n in (U : Filter ℕ), finrank (k n) (C n) = finrank K (sS h C) := by
  have : ∀ r, r ≤ finrank K (sS h C) ↔ ∀ᶠ n in (U : Filter ℕ), r ≤ finrank (k n) (C n) := fun r => by
    simp only [le_rank]
    refine ⟨fun ⟨v, h1, h2⟩ => ?_, fun H => ?_⟩
    · choose a ha e using h1
      rw [show v = fun i => lim π fun n => (fun n i => a i n) n i from funext e, linearIndependent_lim_iff h] at h2
      filter_upwards [h2, eventually_all.2 ha] with n h3 h4 using ⟨_, h4, h3⟩
    · obtain ⟨v, hv⟩ := ev_ex H
      exact ⟨_, fun i => ⟨_, hv.mono fun n x => x.1 i, rfl⟩, (linearIndependent_lim_iff h v).2 (hv.mono fun n x => x.2)⟩
  filter_upwards [(this _).1 le_rfl, Ultrafilter.eventually_not.2
    (mt (this (finrank K (sS h C) + 1)).2 (by omega))] with n h1 h2
  omega

end LarsenPinkRootElements.Big
end
section

open scoped MatrixGroups Matrix
open Filter LarsenPink LarsenPinkRootElements.LarsenPinkInequality₂ Module MvPolynomial

namespace LarsenPinkRootElements.Big
variable {m : ℕ} {k : ℕ → Type} [∀ n, Field (k n)]
variable {K : Type} [Field K] {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K}

theorem star_det (h : IsUltraproduct U π) {Γ : ∀ n, Subgroup (GL (Fin m) (k n))}
    (hd : ∀ n, ∀ g ∈ Γ n, g.val.det = 1) {y} (hy : y ∈ star U π fun n => mats (Γ n)) : y.det = 1 := by
  obtain ⟨a, ha, rfl⟩ := hy
  rw [lim_det, ← map_one π, pi_eq h]
  exact ha.mono fun n ⟨g, hg, e⟩ => e ▸ hd n g hg

theorem tilde_det {F : Type} [Field F] (Γ : Subgroup (GL (Fin m) F)) :
    ∀ g ∈ tilde Γ, g.val.det = 1 := fun _ hg => congrArg Units.val (MonoidHom.mem_ker.1 hg.2)

theorem dense (hG : GeometryOverInfiniteFields) (hD : Dims) [IsAlgClosed K] [∀ n, IsAlgClosed (k n)] (hm : m.Prime)
    (h3 : 3 ≤ m) (h : IsUltraproduct U π) (Γ : ∀ n, Subgroup (GL (Fin m) (k n))) (t : ℕ → ℕ)
    (ht : Tendsto t U atTop) (hd : ∀ n, Dat (t n) (Γ n)) :
    DenseSL (star U π fun n => mats (tilde (Γ n))) := by
  have d1 := fun y => star_det h (fun n => tilde_det (Γ n)) (y := y)
  refine ⟨d1, fun P hP => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨y, hy, hy'⟩ := hn
  have G := hG K
  obtain ⟨d, e⟩ : ∃ d, m ^ 2 = d + 2 := ⟨m ^ 2 - 2, by have : 9 ≤ m ^ 2 := by nlinarith
                                                       omega⟩
  have a1 := (hD m K (by omega)).1 ⊤
  rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one, ← sq, e] at a1
  have a2 := G.cut P (irr_SL G (by omega)) (G.mono (Set.image_mono fun y hy => And.intro trivial hy)
    le_rfl a1) ⟨_, ⟨y, hy, rfl⟩, by rwa [eval_co]⟩
  have a3 : DimLt (co '' star U π fun n => mats (tilde (Γ n))) (d + 1) := G.mono (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨fun R hR => hR _ ⟨z, d1 z hz, rfl⟩, by rw [eval_co]; exact hP z hz⟩) le_rfl a2
  obtain ⟨Q, Q0, hQ⟩ := exists_poly (e ▸ dim_cone G a3)
  obtain ⟨R, rfl⟩ := map_surjective π h.1 Q
  obtain ⟨J, hJ⟩ := no_poly hm R.totalDegree
  have b1 : ∀ᶠ n in (U : Filter ℕ), ∀ g : GL (Fin m) (k n), g ∈ Γ n ⊔ Subgroup.center _ →
      ev g.val (map (Pi.evalRingHom k n) R) = 0 := ev_all fun g => ev_imp fun hg => by
    obtain ⟨u, hu⟩ := ev_ex (P := fun n (u : GL (Fin m) (k n) × k n) =>
      u.1 ∈ tilde (Γ n) ∧ (g n).val = u.2 • u.1.val) (hg.mono fun n x => by
        obtain ⟨u, hu, c, e⟩ := mem_sup_center
          (sup_le (le_tilde (by omega) (Γ n)) le_sup_right x)
        refine ⟨(u, c), hu, ?_⟩
        rw [e]
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
          ← Matrix.smul_one_eq_diagonal])
    rw [← h.2, ← lim_ev]
    refine hQ _ ⟨π fun n => (u n).2, lim π fun n => (u n).1.val,
      ⟨_, hu.mono fun n x => ⟨_, x.1, rfl⟩, rfl⟩, ?_⟩
    rw [← lim_smul, lim_eq h]
    exact hu.mono fun n x => x.2
  refine Q0 (MvPolynomial.ext _ _ fun s => ?_)
  rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, h.2]
  filter_upwards [b1, ht.eventually_gt_atTop J] with n h1 h2
  have := hJ _ _ _ h2 (hd n) _ ⟨Finset.sup_mono (support_map_subset _ _), h1⟩
  simpa [coeff_map] using congrArg (·.coeff s) this

def limUnit₂ (π : (∀ n, k n) →+* K) (l : ∀ n, GL (Fin m) (k n)) : GL (Fin m) K :=
  ⟨lim π fun n => (l n).val, lim π fun n => (l n)⁻¹.val,
    by rw [← lim_mul]; simp only [Units.mul_inv, Units.inv_mul]; exact map_one (limRingHom π),
    by rw [← lim_mul]; simp only [Units.mul_inv, Units.inv_mul]; exact map_one (limRingHom π)⟩

theorem lim_conj_add (l : ∀ n, GL (Fin m) (k n)) (s w : ∀ n, Mat m (k n)) :
    lim π (fun n => (l n).val * (s n + w n) * (l n)⁻¹.val) =
      (limUnit₂ π l).val * (lim π s + lim π w) * (limUnit₂ π l)⁻¹.val := by
  rw [lim_mul, lim_mul, show lim π (fun n => s n + w n) = _ from map_add (limRingHom π) s w]; rfl

theorem star_sweep (h : IsUltraproduct U π) (C : ∀ n, Subalgebra (k n) (Mat m (k n))) (s : ∀ n, Mat m (k n))
    (W : ∀ n, Submodule (k n) (Mat m (k n))) :
    star U π (fun n => sweep (C n) (s n) (W n)) ⊆ sweep (sA h C) (lim π s) (sS h W) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨l, hl⟩ := ev_ex ha
  obtain ⟨w, hw⟩ := ev_ex (hl.mono fun n x => x.2)
  refine ⟨limUnit₂ π l, ⟨_, hl.mono fun n x => x.1, rfl⟩, _, ⟨w, hw.mono fun n x => x.1, rfl⟩, ?_⟩
  rw [← lim_conj_add, lim_eq h]
  exact hw.mono fun n x => x.2

theorem nrm_lim (h : IsUltraproduct U π) {B : ∀ n, Subalgebra (k n) (Mat m (k n))} {s : ∀ n, Mat m (k n)}
    {W : ∀ n, Submodule (k n) (Mat m (k n))} (hN : ∀ᶠ n in (U : Filter ℕ), Nrm (B n) (s n) (W n)) :
    Nrm (sA h B) (lim π s) (sS h W) := by
  rintro b ⟨a, ha, e⟩ _ ⟨w, hw, rfl⟩
  have h0 := b.det_ne_zero
  rw [e, lim_det, Ne, h.2, ← Ultrafilter.eventually_not] at h0
  obtain ⟨l, hl⟩ := ev_ex (P := fun n (u : GL (Fin m) (k n)) => u.val = a n)
    (h0.mono fun n x => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ x, rfl⟩)
  obtain rfl : limUnit₂ π l = b := Units.ext (((lim_eq h _ _).2 hl).trans e.symm)
  refine ⟨fun n => (l n).val * (s n + w n) * (l n)⁻¹.val - s n, ?_, ?_⟩
  · filter_upwards [ha, hw, hl, hN] with n h1 h2 h3 h4 using h4 _ (h3 ▸ h1) _ h2
  · rw [← lim_conj_add]; exact (map_sub (limRingHom π) _ _).symm

theorem hom_lift (e : ℕ) (R : ∀ n, MvPolynomial (Fin m × Fin m) (k n)) :
    ∃ P : MvPolynomial (Fin m × Fin m) (∀ n, k n), P.IsHomogeneous e ∧
      ∀ n, (R n).IsHomogeneous e → map (Pi.evalRingHom k n) P = R n := by
  classical
  have f : {d : Fin m × Fin m →₀ ℕ | d.degree = e}.Finite :=
    (Finsupp.finite_of_degree_le e).subset fun d hd => le_of_eq hd
  refine ⟨∑ d ∈ f.toFinset, monomial d fun n => (R n).coeff d,
    IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ (by simpa using hd),
    fun n hn => MvPolynomial.ext _ _ fun d => ?_⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with x
  · rfl
  · exact (hn.coeff_eq_zero (by simpa using x)).symm

end LarsenPinkRootElements.Big
end
section

open scoped MatrixGroups Matrix
open Filter LarsenPink LarsenPinkRootElements.LarsenPinkInequality₂ Module MvPolynomial

namespace LarsenPinkRootElements
namespace Big
variable {m : ℕ} {k : ℕ → Type} [∀ n, Field (k n)]
variable {K : Type} [Field K] {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K}

theorem cnt_eq {F : Type} [Field F] (Γ : Subgroup (GL (Fin m) F)) (S : Set (Mat m F)) :
    cnt Γ S = (S ∩ mats Γ).ncard := by
  unfold cnt
  rw [← Set.ncard_image_of_injective _ Units.val_injective]
  congr 2; ext y
  exact ⟨fun ⟨g, hg, e⟩ => ⟨e ▸ hg.2, g, hg.1, e⟩, fun ⟨a, g, hg, e⟩ => ⟨g, ⟨hg, e ▸ a⟩, e⟩⟩

theorem ultra (hL : LarsenPinkInequality) (hD : Dims) [IsAlgClosed K] (c : ℕ) (h3 : 3 ≤ m) (h : IsUltraproduct U π)
    (Γ : ∀ n, Subgroup (GL (Fin m) (k n))) (hf : ∀ n, Finite (Γ n))
    (h1 : ∀ n, ∀ g ∈ Γ n, g.val.det = 1) (hd : DenseSL (star U π fun n => mats (Γ n)))
    (hN : Tendsto (fun n => Nat.card (Γ n)) U atTop) :
    ∀ᶠ n in (U : Filter ℕ), ∃ Q E : ℝ, Big (Γ n) Q E ∧ E ^ c ≤ Q := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast h3
  have hp : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hD' : ((m ^ 2 - 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; simp
  have N1 : ∀ n, (1 : ℝ) ≤ Nat.card (Γ n) := fun n => by exact_mod_cast Nat.card_pos
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, ∀ n, q n = (Nat.card (Γ n) : ℝ) ^ ((m : ℝ) ^ 2 - 1)⁻¹ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, ∀ n, E n = q n ^ ((c : ℝ) + 1)⁻¹ := ⟨_, fun _ => rfl⟩
  have q1 : ∀ n, 1 ≤ q n := fun n => hq n ▸ Real.one_le_rpow (N1 n) (by positivity)
  have E1 : ∀ n, 1 ≤ E n := fun n => hE n ▸ Real.one_le_rpow (q1 n) (by positivity)
  have tE : Tendsto E U atTop := by
    rw [funext hE, funext hq]
    exact (tendsto_rpow_atTop (by positivity)).comp ((tendsto_rpow_atTop (by positivity)).comp
      (tendsto_natCast_atTop_atTop.comp hN))
  have count : ∀ (S : ∀ n, Set (Mat m (k n))) (T : Set (Mat m K)) (r : ℕ), DimLt (co '' T) r →
      (∀ y ∈ star U π S, y.det = 1 → y ∈ T) → ∀ᶠ n in (U : Filter ℕ), ∀ i j,
        (r = 0 ∨ r + i = j + 1) → cnt (Γ n) (S n) * q n ^ i ≤ E n * q n ^ j := by
    intro S T r hr hT
    have sb : co '' star U π (fun n => S n ∩ mats (Γ n)) ⊆ co '' T := Set.image_mono fun y hy => by
      obtain ⟨a, ha, e⟩ := hy
      exact hT y ⟨a, ha.mono fun n x => x.1, e⟩ (hd.1 y ⟨a, ha.mono fun n x => x.2, e⟩)
    have hr' : DimLt (co '' star U π (fun n => S n ∩ mats (Γ n))) r := fun f =>
      (hr f).imp fun Q hQ => ⟨hQ.1, fun s hs => hQ.2 s (sb hs)⟩
    rcases r with _ | d
    · obtain ⟨Q, Q0, hQ⟩ := hr' Fin.elim0
      have : ∀ᶠ n in (U : Filter ℕ), ∀ a, a ∉ S n ∩ mats (Γ n) := ev_all fun a =>
        Ultrafilter.eventually_not.2 fun x => Q0 (by
          have := hQ _ ⟨_, ⟨a, x, rfl⟩, rfl⟩
          rw [eq_C_of_isEmpty Q] at this ⊢
          rw [eval_C] at this
          rw [this, C_0])
      filter_upwards [this] with n hn i j _
      have := q1 n
      have := E1 n
      rw [cnt_eq, Set.eq_empty_of_forall_notMem hn]
      simp only [Set.ncard_empty, Nat.cast_zero, zero_mul]
      positivity
    · filter_upwards [hL m k K U π Γ h3 h hf hd hN _ d (fun n => Set.inter_subset_right) hr'
        (((m : ℝ) ^ 2 - 1)⁻¹ * ((c : ℝ) + 1)⁻¹) (by positivity)] with n hn i j hij
      obtain rfl : j = d + i := by omega
      have := q1 n
      have := N1 n
      rw [Real.rpow_add (by linarith), div_eq_inv_mul, Real.rpow_mul (by linarith),
        Real.rpow_mul (by linarith), ← hq, ← hE, Real.rpow_natCast, ← cnt_eq] at hn
      rw [pow_add, ← mul_assoc, mul_comm (E n)]
      gcongr
  obtain ⟨D1, D2, D3⟩ := hD m K (by omega)
  have s1 := ev_all (U := U) (P := fun n (C : Submodule (k n) (Mat m (k n))) =>
    cnt (Γ n) C * q n ≤ E n * q n ^ finrank (k n) C) fun C => by
      filter_upwards [count (fun n => C n) _ _ (D1 (sS h C)) fun y a b => ⟨a, b⟩, eventually_finrank_eq_limSubmodule h C]
        with n a b
      simpa [b] using a 1 _ (Or.inr rfl)
  have s2 : ∀ e ∈ Set.Iic (4 * m ^ 2), ∀ᶠ n in (U : Filter ℕ),
      ∀ x : Submodule (k n) (Mat m (k n)) × MvPolynomial (Fin m × Fin m) (k n),
      (x.2.IsHomogeneous e ∧ ∃ c ∈ x.1, ev c x.2 ≠ 0) →
      cnt (Γ n) {c | c ∈ x.1 ∧ ev c x.2 = 0} * q n ^ 2 ≤ E n * q n ^ finrank (k n) x.1 :=
    fun e _ => ev_all fun x => ev_imp fun hx => by
      obtain ⟨P, hP, eP⟩ := hom_lift e fun n => (x n).2
      have key : ∀ a, ev (lim π a) (map π P) = 0 ↔ ∀ᶠ n in (U : Filter ℕ), ev (a n) (x n).2 = 0 :=
        fun a => by
          rw [lim_ev, h.2]
          exact eventually_congr (hx.mono fun n y => by rw [eP n y.1])
      obtain ⟨b, hb⟩ := ev_ex (hx.mono fun n y => y.2)
      filter_upwards [count (fun n => {c | c ∈ (x n).1 ∧ ev c (x n).2 = 0}) _ _
        (D2 (sS h fun n => (x n).1) (map π P) e (hP.map π)
          ⟨_, ⟨b, hb.mono fun n y => y.1, rfl⟩, fun z =>
            Ultrafilter.eventually_not.1 (hb.mono fun n y => y.2) ((key b).1 z)⟩) (by
          rintro _ ⟨a, ha, rfl⟩ y
          exact ⟨⟨a, ha.mono fun n z => z.1, rfl⟩, y, (key a).2 (ha.mono fun n z => z.2)⟩),
        eventually_finrank_eq_limSubmodule h fun n => (x n).1] with n a b
      exact a 2 _ (by omega)
  have s3 : ∀ᶠ n in (U : Filter ℕ), ∀ x : (Subalgebra (k n) (Mat m (k n)) ×
      Subalgebra (k n) (Mat m (k n))) × Mat m (k n) × Submodule (k n) (Mat m (k n)),
      (x.1.1 ≤ x.1.2 ∧ Nrm x.1.1 x.2.1 x.2.2) → cnt (Γ n) (sweep x.1.2 x.2.1 x.2.2) *
        q n ^ finrank (k n) x.1.1 ≤ E n * q n ^ (finrank (k n) x.1.2 + finrank (k n) x.2.2) :=
    ev_all fun x => ev_imp fun hx => by
      have le : sA h (fun n => (x n).1.1) ≤ sA h fun n => (x n).1.2 := fun _ ⟨a, ha, e⟩ =>
        ⟨a, (ha.and hx).mono fun n z => z.2.1 z.1, e⟩
      have le' : finrank K (sA h fun n => (x n).1.1) ≤ finrank K (sA h fun n => (x n).1.2) :=
        Submodule.finrank_mono (s := (sA h fun n => (x n).1.1).toSubmodule)
          (t := (sA h fun n => (x n).1.2).toSubmodule) le
      filter_upwards [count (fun n => sweep (x n).1.2 (x n).2.1 (x n).2.2) _ _
        (D3 _ _ _ _ le (nrm_lim h (hx.mono fun n y => y.2))) fun y a _ => star_sweep h _ _ _ a,
        eventually_finrank_eq_limSubmodule h fun n => (x n).1.1.toSubmodule, eventually_finrank_eq_limSubmodule h fun n => (x n).1.2.toSubmodule,
        eventually_finrank_eq_limSubmodule h fun n => (x n).2.2] with n a b1 b2 b3
      have b1 : finrank (k n) (x n).1.1 = finrank K (sA h fun n => (x n).1.1) := b1
      have b2 : finrank (k n) (x n).1.2 = finrank K (sA h fun n => (x n).1.2) := b2
      exact a _ _ (by omega)
  filter_upwards [s1, (eventually_all_finite (Set.finite_Iic _)).2 s2, s3,
    tE.eventually_ge_atTop 2] with n s1 s2 s3 s4
  have := q1 n
  have := N1 n
  refine ⟨q n, E n, ⟨hf n, h1 n, q1 n, ?_, s4, s1, fun C R e he hR hc => s2 e he (C, R) ⟨hR, hc⟩,
    fun B C s W a b => s3 ((B, C), s, W) ⟨a, b⟩⟩, ?_⟩
  · rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hD', inv_mul_cancel₀ hp.ne',
      Real.rpow_one]
  · refine (pow_le_pow_right₀ (E1 n) c.le_succ).trans_eq ?_
    rw [hE, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Nat.cast_succ,
      inv_mul_cancel₀ (by positivity), Real.rpow_one]

end Big
open Big

theorem bigEx (hG : GeometryOverInfiniteFields) (hL : LarsenPinkInequality) (hD : Dims) : BigEx := by
  intro m c hm h2
  have h3 : 3 ≤ m := by have := hm.two_le; omega
  by_contra hn
  have : ∀ J : ℕ, ∃ (t : ℕ) (k : Type) (_ : Field k) (_ : IsAlgClosed k)
      (Γ : Subgroup (GL (Fin m) k)), J < t ∧ Dat t Γ ∧
        ¬ ∃ Q E : ℝ, Big (tilde Γ) Q E ∧ E ^ c ≤ Q := fun J => by
    by_contra e
    refine hn ⟨J, fun t q k i j Γ x φ ζ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => ?_⟩
    by_contra e'
    exact e ⟨t, k, i, j, Γ, a3, ⟨q, x, φ, ζ, a1, a2, a4, a5, a6, a7, a8, a9, a10⟩, e'⟩
  choose t k i j Γ ht hd hb using this
  obtain ⟨K, _, π, h⟩ := exists_UP k (hyperfilter ℕ)
  have := alg_closed h
  have tt : Tendsto t (hyperfilter ℕ) atTop :=
    tendsto_atTop_mono (fun n => (ht n).le) Nat.hyperfilter_le_atTop
  obtain ⟨n, x⟩ := (ultra hL hD c h3 h (fun n => tilde (Γ n))
    (fun n => by obtain ⟨_, _, _, _, f, _⟩ := hd n; exact tilde_fin (by omega) f)
    (fun n => tilde_det _) (dense hG hD hm h3 h Γ t tt hd)
    (tendsto_atTop_mono (fun n => tilde_card (by omega) (hd n)) tt)).exists
  exact hb n x

end LarsenPinkRootElements
end
