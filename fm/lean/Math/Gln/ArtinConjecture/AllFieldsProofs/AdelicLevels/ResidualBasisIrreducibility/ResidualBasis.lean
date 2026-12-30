import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix Polynomial
namespace ArtinAllFieldsProofs.UnipotentResidualBasis.Flag

theorem tri {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) : ∀ (n : ℕ) (ρ : P →* GL (Fin n) k),
    ∃ A : GL (Fin n) k, ∀ g : P, ∀ i j : Fin n, j ≤ i → (A * ρ g * A⁻¹).val i j = if i = j then 1 else 0 := by
  intro n
  induction n with
  | zero => exact fun ρ => ⟨1, fun g i => i.elim0⟩
  | succ n ih =>
    intro ρ
    let _ : Algebra (ZMod p) k := ZMod.algebra k p
    let e₀ : Fin (n + 1) → k := Pi.single 0 1
    let W : Submodule (ZMod p) (Fin (n + 1) → k) := Submodule.span (ZMod p) (Set.range fun g : P => (ρ g).val *ᵥ e₀)
    have hfg : Module.Finite (ZMod p) W := Module.Finite.span_of_finite _ (Set.finite_range _)
    have hfin : Finite W := Module.finite_of_finite (ZMod p)
    have st : ∀ g : P, ∀ w ∈ W, (ρ g).val *ᵥ w ∈ W := by
      intro g w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨h, rfl⟩ := hw
        exact Submodule.subset_span ⟨g * h, by simp [map_mul, mulVec_mulVec]⟩
      | zero => simp
      | add x y _ _ hx hy => rw [mulVec_add]; exact W.add_mem hx hy
      | smul a x _ hx => rw [mulVec_smul]; exact W.smul_mem a hx
    let act : MulAction P W :=
      { smul := fun g w => ⟨(ρ g).val *ᵥ w.1, st g w.1 w.2⟩
        one_smul := fun w => Subtype.ext (show (ρ 1).val *ᵥ w.1 = w.1 by simp)
        mul_smul := fun g h w => Subtype.ext (show (ρ (g * h)).val *ᵥ w.1 = (ρ g).val *ᵥ ((ρ h).val *ᵥ w.1) by
          simp [mulVec_mulVec]) }
    have hW : p ∣ Nat.card W := by
      have he : (⟨e₀, Submodule.subset_span ⟨1, by simp⟩⟩ : W) ≠ 0 := fun h => by
        simpa [e₀] using congrFun (congrArg Subtype.val h) 0
      have h1 : Nontrivial W := nontrivial_of_ne _ _ he
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := W), Nat.card_zmod]
      exact dvd_pow_self p Module.finrank_pos.ne'
    obtain ⟨v, hv, hne⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hW (a := 0)
      (fun g => Subtype.ext (show (ρ g).val *ᵥ (0 : Fin (n + 1) → k) = 0 by simp))
    have hv' : ∀ g : P, (ρ g).val *ᵥ v.1 = v.1 := fun g => congrArg Subtype.val (hv g)
    have hv0 : v.1 ≠ 0 := fun h => hne (Subtype.ext h.symm)
    obtain ⟨B, hB⟩ : ∃ B : GL (Fin (n + 1)) k, B.val *ᵥ e₀ = v.1 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k).updateCol i v.1).submatrix id (Equiv.swap 0 i)
      have hd : M.det ≠ 0 := by
        simp only [M, det_permute']
        refine mul_ne_zero ?_ ?_
        · rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 i)) with h | h <;> simp [h]
        · rw [← cramer_apply, cramer_one]; simpa using hi
      refine ⟨.mkOfDetNeZero M hd, funext fun j => ?_⟩
      simp [M, e₀, GeneralLinearGroup.mkOfDetNeZero]
    let σ : P →* GL (Fin (n + 1)) k := (MulAut.conj B⁻¹).toMonoidHom.comp ρ
    have hσ : ∀ g i, (σ g).val i 0 = if i = 0 then 1 else 0 := by
      intro g i
      have h : (σ g).val *ᵥ e₀ = e₀ := by
        simp only [σ, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv,
          Units.val_mul]
        rw [← mulVec_mulVec, hB, ← mulVec_mulVec, hv' g, ← hB, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]
        simp
      simpa [e₀, Pi.single_apply] using congrFun h i
    let F : P →* Matrix (Fin n) (Fin n) k :=
      { toFun := fun g => (σ g).val.submatrix Fin.succ Fin.succ
        map_one' := by ext a b; simp [Matrix.one_apply]
        map_mul' := fun g h => by
          ext a b
          simp [Matrix.mul_apply, Fin.sum_univ_succ, hσ] }
    obtain ⟨A, hA⟩ := ih F.toHomUnits
    let ext' : Matrix (Fin n) (Fin n) k → Matrix (Fin (n + 1)) (Fin (n + 1)) k := fun X =>
      of (Fin.cons (Pi.single 0 1) fun a => Fin.cons 0 (X a))
    have ext_mul : ∀ X Y, ext' X * ext' Y = ext' (X * Y) := by
      intro X Y; ext a b
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
        simp [ext', Matrix.mul_apply, Fin.sum_univ_succ]
    have ext_one : ext' 1 = 1 := by
      ext a b
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
        simp [ext', Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    let A' : GL (Fin (n + 1)) k := ⟨ext' A.val, ext' A⁻¹.val,
      by rw [ext_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, ext_one],
      by rw [ext_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, ext_one]⟩
    refine ⟨A' * B⁻¹, fun g => ?_⟩
    have e : (A' * B⁻¹) * ρ g * (A' * B⁻¹)⁻¹ = A' * σ g * A'⁻¹ := by
      simp [σ, mul_assoc]
    rw [e]
    intro i j hij
    have hA' : (A' * σ g * A'⁻¹).val = ext' A.val * (σ g).val * ext' A⁻¹.val := rfl
    rw [hA']
    induction j using Fin.cases with
    | zero =>
      induction i using Fin.cases with
      | zero => simp [ext', Matrix.mul_apply, Fin.sum_univ_succ, hσ]
      | succ a => simp [ext', Matrix.mul_apply, Fin.sum_univ_succ, hσ, Fin.succ_ne_zero]
    | succ b =>
      induction i using Fin.cases with
      | zero => exact absurd hij (not_le.2 b.succ_pos)
      | succ a =>
        have h := hA g a b (Fin.succ_le_succ_iff.1 hij)
        have h' : (ext' A.val * (σ g).val * ext' A⁻¹.val) a.succ b.succ = (A * F.toHomUnits g * A⁻¹).val a b := by
          simp [ext', Matrix.mul_apply, Fin.sum_univ_succ, F, Units.val_mul]
        rw [h', h]; simp [Fin.succ_inj]

variable {p : ℕ} [Fact p.Prime]

theorem lift {G : Type*} {N : ℕ} {O k : Type*} [CommRing O] [CommRing k] (r : O →+* k) (hs : Function.Surjective r)
    (hu : ∀ x, IsUnit (r x) → IsUnit x) (X : G → Matrix (Fin N) (Fin N) O) (a : GL (Fin N) k)
    (ha : ∀ g i j, j ≤ i → (a.val * (X g).map r * a⁻¹.val) i j = if i = j then 1 else 0) :
    ∃ L : GL (Fin N) O, ∀ g i j, j ≤ i → r ((L.val * X g * L⁻¹.val) i j) = if i = j then 1 else 0 := by
  choose l hl using fun i j => hs (a.val i j)
  have hLr : (of l).map r = a.val := Matrix.ext hl
  have hL : IsUnit (of l).det := hu _ (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hLr]
    exact (isUnit_iff_isUnit_det _).1 a.isUnit)
  refine ⟨Matrix.nonsingInvUnit _ hL, fun g i j hij => ?_⟩
  have hLi : (Matrix.nonsingInvUnit _ hL)⁻¹.val.map r = a⁻¹.val := by
    have : Units.map (RingHom.mapMatrix r).toMonoidHom (Matrix.nonsingInvUnit _ hL) = a := Units.ext hLr
    rw [← this]; rfl
  rw [← ha g i j hij, ← hLi, ← hLr, ← Matrix.map_mul, ← Matrix.map_mul]
  rfl

def PadicAlgClIntegers (p : ℕ) [Fact p.Prime] : ValuationSubring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := fun {x} hx => by simpa using hx
  add_mem' := fun {x y} hx hy =>
    (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  mul_mem' := fun {x y} hx hy => by
    simp only [Set.mem_setOf_eq, norm_mul] at hx hy ⊢
    exact mul_le_one₀ hx (norm_nonneg y) hy
  mem_or_inv_mem' := fun x => by
    rcases le_total ‖x‖ 1 with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [norm_inv] using inv_le_one_of_one_le₀ h)

theorem res_zero {x : PadicAlgClIntegers p} : IsLocalRing.residue (PadicAlgClIntegers p) x = 0 ↔ ‖(x : PadicAlgCl p)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hx : ‖(x : PadicAlgCl p)‖ ≤ 1 := x.2
  refine ⟨fun h => lt_of_le_of_ne hx fun e => h ?_, fun h ⟨u, hu⟩ => ?_⟩
  · have hne : (x : PadicAlgCl p) ≠ 0 := fun z => by simp [z] at e
    exact IsUnit.of_mul_eq_one ⟨(x : PadicAlgCl p)⁻¹, show ‖_‖ ≤ 1 by rw [norm_inv, e, inv_one]⟩
      (Subtype.ext (mul_inv_cancel₀ hne))
  · have h1 : ‖(x : PadicAlgCl p)‖ * ‖((u⁻¹ : (PadicAlgClIntegers p)ˣ).1 : PadicAlgCl p)‖ = 1 := by
      rw [← norm_mul, ← hu]
      have := congrArg (fun z : PadicAlgClIntegers p => (z : PadicAlgCl p)) u.mul_inv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      rw [this, norm_one]
    have h2 : ‖((u⁻¹ : (PadicAlgClIntegers p)ˣ).1 : PadicAlgCl p)‖ ≤ 1 := (u⁻¹).1.2
    nlinarith [norm_nonneg (x : PadicAlgCl p)]

theorem scale {N : ℕ} {G : Type} [Nonempty G] [TopologicalSpace G] [CompactSpace G]
    (Z : G → Matrix (Fin N) (Fin N) (PadicAlgCl p)) (hc : Continuous Z) (int : ∀ g i j, ‖Z g i j‖ ≤ 1)
    (low : ∀ g i j, j ≤ i → ‖Z g i j - if i = j then 1 else 0‖ < 1) :
    ∃ E : GL (Fin N) (PadicAlgCl p), ∀ g i j, ‖(E.val * Z g * E⁻¹.val - 1) i j‖ < 1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact ⟨1, fun g i => (Fin.elim0 (hN ▸ i : Fin 0))⟩
  let Φ : Fin N × Fin N → G → ℝ := fun q g => if q.2 < q.1 then ‖Z g q.1 q.2‖ else 0
  have bd : ∀ q, ∃ δ, 0 ≤ δ ∧ δ < 1 ∧ ∀ g, Φ q g ≤ δ := by
    intro q
    by_cases h : q.2 < q.1
    · have cq : Continuous fun g => ‖Z g q.1 q.2‖ :=
        ((continuous_apply q.2).comp ((continuous_apply q.1).comp hc)).norm
      obtain ⟨g0, -, hg0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cq.continuousOn
      refine ⟨_, norm_nonneg _, ?_, fun g => by simpa [Φ, h] using hg0 (Set.mem_univ g)⟩
      simpa [if_neg h.ne'] using low g0 q.1 q.2 h.le
    · exact ⟨0, le_rfl, one_pos, fun g => by simp [Φ, h]⟩
  choose δ δ0 δ1 hδ using bd
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨qm, hqm⟩ := Finite.exists_max δ
  have ht : ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ δ qm < ‖t‖ ^ N := by
    have hp0 : (0 : ℝ) < ((p : ℝ))⁻¹ := inv_pos.2 (mod_cast (Fact.out : p.Prime).pos)
    have hp1 : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)
    have hnp : ‖(p : PadicAlgCl p)‖ = ((p : ℝ))⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < m ∧ δ qm ^ m < ((p : ℝ))⁻¹ ^ N := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (pow_pos hp0 N) (δ1 qm)
      exact ⟨m + 1, m.succ_pos, lt_of_le_of_lt (pow_le_pow_of_le_one (δ0 qm) (δ1 qm).le m.le_succ) hm⟩
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hm.1
    have e : ‖t‖ ^ m = ((p : ℝ))⁻¹ := by rw [← norm_pow, ht, hnp]
    refine ⟨t, (pow_lt_one_iff_of_nonneg (norm_nonneg t) hm.1.ne').1 (e.trans_lt hp1), ?_⟩
    refine lt_of_pow_lt_pow_left₀ m (pow_nonneg (norm_nonneg t) N) ?_
    rw [← pow_mul, mul_comm, pow_mul, e]
    exact hm.2
  obtain ⟨t, t1, tN⟩ := ht
  have t0 : t ≠ 0 := fun h => by
    rw [h, norm_zero, zero_pow hN.ne'] at tN; linarith [δ0 qm]
  let E : GL (Fin N) (PadicAlgCl p) := ⟨diagonal fun i => (t ^ i.val)⁻¹, diagonal fun i => t ^ i.val,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (pow_ne_zero _ t0),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (pow_ne_zero _ t0)⟩
  refine ⟨E, fun g i j => ?_⟩
  rw [Matrix.sub_apply]
  change ‖(diagonal (fun i : Fin N => (t ^ i.val)⁻¹) * Z g * diagonal fun i : Fin N => t ^ i.val) i j - _‖ < 1
  rw [mul_diagonal, diagonal_mul, Matrix.one_apply]
  rcases lt_trichotomy i j with h | h | h
  · rw [if_neg h.ne, sub_zero, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow]
    calc (‖t‖ ^ i.val)⁻¹ * ‖Z g i j‖ * ‖t‖ ^ j.val ≤ (‖t‖ ^ i.val)⁻¹ * 1 * ‖t‖ ^ j.val := by
          gcongr; exact int g i j
      _ = ‖t‖ ^ (j.val - i.val) := by
          rw [pow_sub₀ _ (norm_ne_zero_iff.2 t0) h.le]; ring
      _ < 1 := pow_lt_one₀ (norm_nonneg t) t1 (Nat.sub_ne_zero_of_lt h)
  · subst h
    rw [if_pos rfl, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ t0), one_mul]
    simpa using low g i i le_rfl
  · rw [if_neg h.ne', sub_zero, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow]
    have hb := (hδ (i, j) g).trans (hqm (i, j))
    simp only [Φ, if_pos h] at hb
    have hi0 : 0 < (‖t‖ ^ i.val)⁻¹ := inv_pos.2 (pow_pos (norm_pos_iff.2 t0) _)
    calc (‖t‖ ^ i.val)⁻¹ * ‖Z g i j‖ * ‖t‖ ^ j.val ≤ (‖t‖ ^ i.val)⁻¹ * δ qm * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb hi0.le) (pow_le_one₀ (norm_nonneg t) t1.le)
            (pow_nonneg (norm_nonneg t) _) (mul_nonneg hi0.le (δ0 qm))
      _ < (‖t‖ ^ i.val)⁻¹ * ‖t‖ ^ i.val * 1 := by
          rw [mul_one, mul_one]
          exact mul_lt_mul_of_pos_left (tN.trans_le (pow_le_pow_of_le_one (norm_nonneg t) t1.le i.isLt.le)) hi0
      _ = 1 := by rw [mul_one, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 t0))]


set_option maxHeartbeats 1200000 in
theorem basis {N : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (f : G →* GL (Fin N) (PadicAlgCl p)) (hc : Continuous fun g => (f g).val)
    (hr : ∀ g i, ‖((f g).val.charpoly - (Polynomial.X - 1) ^ N).coeff i‖ < 1) :
    ∃ A : GL (Fin N) (PadicAlgCl p), ∀ g i j, ‖((A * f g * A⁻¹).val - 1) i j‖ < 1 := by
  classical
  have hcc : ∀ i j, Continuous fun g => (f g).val i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hc)
  let S0 : Set G := {g | ∀ i j, ‖((f g).val - 1) i j‖ < 1}
  have hS0 : IsOpen S0 := by
    simp only [S0, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((hcc i j).sub continuous_const).norm continuous_const
  have intS : ∀ g ∈ S0, ∀ i j, ‖(f g).val i j‖ ≤ 1 := by
    intro g hg i j
    have h := IsUltrametricDist.norm_add_le_max (((f g).val - 1) i j) ((1 : Matrix (Fin N) (Fin N) (PadicAlgCl p)) i j)
    rw [Matrix.sub_apply, sub_add_cancel] at h
    refine h.trans (max_le (hg i j).le ?_)
    rw [Matrix.one_apply]; split <;> simp
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun c : G => (fun g => c⁻¹ * g) ⁻¹' S0)
    (fun c => hS0.preimage (continuous_const.mul continuous_id)) (fun g _ => Set.mem_iUnion.2 ⟨g, by simp [S0]⟩)
  have cov : ∀ g, ∃ c ∈ T, c⁻¹ * g ∈ S0 := fun g => by simpa using hT (Set.mem_univ g)
  let V : Option T × Fin N → (Fin N → PadicAlgCl p) := fun x i => (f (x.1.elim 1 (·.1))).val i x.2
  let D : (Fin N → Option T × Fin N) → ℝ := fun s => ‖(of fun i j => V (s j) i).det‖
  have : Nonempty (Fin N → Option T × Fin N) := ⟨fun j => (none, j)⟩
  obtain ⟨s, hs⟩ := Finite.exists_max D
  let M : Matrix (Fin N) (Fin N) (PadicAlgCl p) := of fun i j => V (s j) i
  have hM1 : 1 ≤ ‖M.det‖ := by
    have h := hs fun j => (none, j)
    refine le_trans ?_ h
    have e : (of fun i j => V ((none : Option T), j) i) = (1 : Matrix (Fin N) (Fin N) (PadicAlgCl p)) := by
      ext i j; simp [V]
    simp only [D]; rw [e]; simp
  have hM : M.det ≠ 0 := fun h => by rw [h, norm_zero] at hM1; linarith
  let M' : GL (Fin N) (PadicAlgCl p) := .mkOfDetNeZero M hM
  have coef : ∀ x i, ‖(M⁻¹ *ᵥ V x) i‖ ≤ 1 := by
    intro x i
    have e : (M.updateCol i (V x)) = of fun a j => V (Function.update s i x j) a := by
      ext a j
      by_cases h : j = i
      · subst h; simp
      · simp [h, M]
    rw [Matrix.inv_def, smul_mulVec, ← cramer_eq_adjugate_mulVec, Pi.smul_apply, cramer_apply, e, smul_eq_mul,
      Ring.inverse_eq_inv', norm_mul, norm_inv, inv_mul_le_one₀ (by linarith)]
    exact hs _
  have int : ∀ g i j, ‖(M'⁻¹ * f g * M').val i j‖ ≤ 1 := by
    intro g i j
    have e : (M'⁻¹ * f g * M').val = M⁻¹ * (f g).val * M := by
      rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]; rfl
    obtain ⟨c, cT, hc'⟩ := cov (g * (s j).1.elim 1 (·.1))
    have e2 : (f g).val *ᵥ V (s j) = ∑ a, (f (c⁻¹ * (g * (s j).1.elim 1 (·.1)))).val a (s j).2 • V (some ⟨c, cT⟩, a) := by
      ext b
      have h1 : f g * f ((s j).1.elim 1 (·.1)) = f c * f (c⁻¹ * (g * (s j).1.elim 1 (·.1))) := by
        rw [← map_mul, ← map_mul, mul_inv_cancel_left]
      have h2 := congrArg (fun u : GL (Fin N) (PadicAlgCl p) => u.val b (s j).2) h1
      simp only [Units.val_mul, Matrix.mul_apply] at h2
      simp only [mulVec, dotProduct, V, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Option.elim_some]
      rw [h2]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have e3 : (M'⁻¹ * f g * M').val i j = (M⁻¹ *ᵥ ((f g).val *ᵥ V (s j))) i := by
      rw [e, mul_assoc, Matrix.mul_apply]
      simp [mulVec, dotProduct, Matrix.mul_apply, M]
    rw [e3, e2, mulVec_sum, Finset.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ => ?_
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_one₀ (intS _ hc' _ _) (norm_nonneg _) (coef _ _)
  let res := IsLocalRing.residue (PadicAlgClIntegers p)
  let X : G →* Matrix (Fin N) (Fin N) (PadicAlgClIntegers p) :=
    { toFun := fun g => of fun i j => ⟨(M'⁻¹ * f g * M').val i j, int g i j⟩
      map_one' := by
        ext i j
        simp [Matrix.one_apply]
        split <;> rfl
      map_mul' := fun a b => by
        ext i j
        simp only [Matrix.mul_apply, of_apply, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
        rw [show M'⁻¹ * f (a * b) * M' = (M'⁻¹ * f a * M') * (M'⁻¹ * f b * M') by simp [mul_assoc], Units.val_mul,
          Matrix.mul_apply] }
  let ρ : G →* GL (Fin N) (IsLocalRing.ResidueField (PadicAlgClIntegers p)) := ((RingHom.mapMatrix res).toMonoidHom.comp X).toHomUnits
  have : CharP (IsLocalRing.ResidueField (PadicAlgClIntegers p)) p := by
    have : (p : IsLocalRing.ResidueField (PadicAlgClIntegers p)) = 0 := by
      rw [← map_natCast res]
      exact res_zero.2 (by
        rw [show (((p : PadicAlgClIntegers p) : PadicAlgClIntegers p) : PadicAlgCl p) = (p : PadicAlgCl p) from map_natCast (PadicAlgClIntegers p).subtype p]
        rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
        exact inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt))
    exact (CharP.charP_iff_prime_eq_zero Fact.out).2 this
  have hρ : ∀ g, (ρ g).val = (X g).map res := fun g => rfl
  have uni : ∀ g, ((ρ g).val - 1) ^ N = 0 := by
    intro g
    have hmap : ((X g).map (PadicAlgClIntegers p).subtype).charpoly = (f g).val.charpoly := by
      have e : (X g).map (PadicAlgClIntegers p).subtype = (M'⁻¹ * f g * M').val := rfl
      rw [e, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, charpoly_units_conj']
    have hq : ((X g).charpoly.map res) = (Polynomial.X - 1) ^ N := by
      rw [← sub_eq_zero]
      ext i
      rw [show ((Polynomial.X - 1 : (IsLocalRing.ResidueField (PadicAlgClIntegers p))[X]) ^ N) = ((Polynomial.X - 1 : (PadicAlgClIntegers p)[X]) ^ N).map res by simp,
        ← Polynomial.map_sub, coeff_map, Polynomial.coeff_zero, res_zero]
      have h := hr g i
      rw [← hmap, charpoly_map, show ((Polynomial.X - 1 : (PadicAlgCl p)[X]) ^ N) = ((Polynomial.X - 1 : (PadicAlgClIntegers p)[X]) ^ N).map (PadicAlgClIntegers p).subtype by simp,
        ← Polynomial.map_sub, coeff_map] at h
      exact h
    have hch : (ρ g).val.charpoly = (Polynomial.X - 1) ^ N := by
      rw [← hq, ← charpoly_map]; rfl
    have := Matrix.aeval_self_charpoly (ρ g).val
    rw [hch] at this
    simpa using this
  have pg : IsPGroup p ρ.range := by
    rintro ⟨_, g, rfl⟩
    refine ⟨N, Subtype.ext (Units.ext ?_)⟩
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one, Units.val_one]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact Subsingleton.elim _ _
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hz : ((ρ g).val - 1) ^ (p ^ N) = 0 :=
      pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (uni g)
    have e := sub_pow_char_pow_of_commute p N (Commute.one_right (ρ g).val)
    rw [hz, one_pow] at e
    exact sub_eq_zero.1 e.symm
  let S1 : Set G := {g | ρ g = 1}
  have hS1 : IsOpen S1 := by
    have e : S1 = {g | ∀ i j, ‖((M'⁻¹ * f g * M').val - 1) i j‖ < 1} := by
      ext g
      simp only [S1, Set.mem_setOf_eq, Units.ext_iff, Units.val_one, ← Matrix.ext_iff]
      refine forall_congr' fun i => forall_congr' fun j => ?_
      have e1 : (ρ g).val i j - (1 : Matrix (Fin N) (Fin N) (IsLocalRing.ResidueField (PadicAlgClIntegers p))) i j = res ((X g - 1) i j) := by
        rw [hρ, Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.one_apply, Matrix.one_apply, apply_ite res, map_one, map_zero]
      rw [← sub_eq_zero, e1, res_zero]
      by_cases h : i = j
      · subst h; simp [ X, Matrix.one_apply]
      · simp [X, h]
    rw [e]
    simp only [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have c1 : Continuous fun g => (M'⁻¹ * f g * M').val := by
      simp only [Units.val_mul]
      exact (continuous_const.mul hc).mul continuous_const
    exact isOpen_lt ((((continuous_apply j).comp ((continuous_apply i).comp c1))).sub continuous_const).norm continuous_const
  have hopen : IsOpen (ρ.ker : Set G) := hS1
  have : Finite (G ⧸ ρ.ker) := Subgroup.quotient_finite_of_isOpen _ hopen
  have : Finite ρ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv
  obtain ⟨a, ha⟩ := tri pg N ρ.range.subtype
  obtain ⟨L', hL'⟩ := lift (res) Ideal.Quotient.mk_surjective
    (fun x hx => by
      by_contra h
      exact hx.ne_zero ((IsLocalRing.residue_eq_zero_iff _).2 h))
    (fun g => X g) a (fun g i j hij => by
      have h := ha ⟨ρ g, MonoidHom.mem_range.2 ⟨g, rfl⟩⟩ i j hij
      rw [Units.val_mul, Units.val_mul, Subgroup.coe_subtype, hρ] at h
      exact h)
  let Y : G → Matrix (Fin N) (Fin N) (PadicAlgClIntegers p) := fun g => L'.val * X g * L'⁻¹.val
  have low : ∀ g i j, j ≤ i → ‖((Y g i j : PadicAlgClIntegers p) : PadicAlgCl p) - (if i = j then 1 else 0)‖ < 1 := by
    intro g i j hij
    have h' : res (Y g i j - if i = j then 1 else 0) = 0 := by
      rw [map_sub, hL' g i j hij, apply_ite res, map_one, map_zero, sub_self]
    have h := res_zero.1 h'
    rw [AddSubgroupClass.coe_sub] at h
    convert h using 3
    split <;> rfl
  let A1 : GL (Fin N) (PadicAlgCl p) := Units.map (RingHom.mapMatrix (PadicAlgClIntegers p).subtype).toMonoidHom L' * M'⁻¹
  have eY : ∀ g, (A1 * f g * A1⁻¹).val = (Y g).map (PadicAlgClIntegers p).subtype := by
    intro g
    rw [show A1 * f g * A1⁻¹ = Units.map (RingHom.mapMatrix (PadicAlgClIntegers p).subtype).toMonoidHom L' * (M'⁻¹ * f g * M') *
      (Units.map (RingHom.mapMatrix (PadicAlgClIntegers p).subtype).toMonoidHom L')⁻¹ by simp [A1, mul_assoc]]
    simp only [Units.val_mul, Y, Matrix.map_mul, ← map_inv]
    rfl
  have int1 : ∀ g i j, ‖((Y g).map (PadicAlgClIntegers p).subtype) i j‖ ≤ 1 := fun g i j => (Y g i j).2
  have cZ : Continuous fun g => (A1 * f g * A1⁻¹).val := by
    simp only [Units.val_mul]
    exact (continuous_const.mul hc).mul continuous_const
  obtain ⟨E, hE⟩ := scale _ cZ (fun g i j => by rw [eY]; exact int1 g i j) (fun g i j h => by rw [eY]; exact low g i j h)
  refine ⟨E * A1, fun g => ?_⟩
  rw [show E * A1 * f g * (E * A1)⁻¹ = E * (A1 * f g * A1⁻¹) * E⁻¹ by simp [mul_assoc], Units.val_mul, Units.val_mul]
  exact hE g

end ArtinAllFieldsProofs.UnipotentResidualBasis.Flag
