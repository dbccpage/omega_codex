import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.Generators
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers.Hurwitz
open Function

open MulAction SurfaceGroup

variable {Q : Type} [Group Q] {g n s : ℕ}

theorem hom_ext_castSucc {f f' : SurfaceGroup g (n + 1) →* Q} (ha : ∀ i, f (a i) = f' (a i))
    (hb : ∀ i, f (b i) = f' (b i)) (hc : ∀ i : Fin n, f (c i.castSucc) = f' (c i.castSucc)) : f = f' := by
  refine SurfaceGroup.hom_ext ha hb (Fin.lastCases ?_ hc)
  simp [eq_inv_of_mul_eq_one_right ((surfaceWord_succ a b c).symm.trans relation), map_surfaceWord, ha, hb, hc]

theorem exists_developing {U : Subgroup (SurfaceGroup 0 (s + 1))} (w : Fin s → _ ⧸ U → Q) (q : Q) :
    ∃ (F : SurfaceGroup 0 (s + 1) → Q) (f : U →* Q), F 1 = q ∧
      (∀ i x, F (c i.castSucc * x) = w i ↑(c i.castSucc * x) * F x) ∧ ∀ x (u : U), F (x * u) = F x * f u := by
  let v (i : Fin s) : (_ ⧸ U → Q) ⋊[mulAutArrow] SurfaceGroup 0 (s + 1) := ⟨w i, c i.castSucc⟩
  let ρ := lift (n := s + 1) ![] ![] (Fin.snoc v (AnabelianReciprocityLaw.surfaceWord ![] ![] v)⁻¹) (by simp [surfaceWord_succ])
  have hρ : SemidirectProduct.rightHom.comp ρ = .id _ := hom_ext_castSucc (by simp) (by simp) (by simp [ρ, v])
  let F (x : SurfaceGroup 0 (s + 1)) := (ρ x).left x
  have key (x y) : F (x * y) = (ρ x).left ↑(x * y) * F y := by
    simp only [F, map_mul]
    change _ * (ρ y).left ↑((SemidirectProduct.rightHom.comp ρ x)⁻¹ * (x * y)) = _
    simp [hρ]
  have right (x) (u : U) : F (x * u) = F x * F u := by rw [key, sheet_mul]
  exact ⟨(F · * q), .mk' (fun u => q⁻¹ * F u * q) fun u v => by simp [right, mul_assoc], by simp [F],
    fun i x => by simp [key, ρ, v, mul_assoc], fun x u => by simp [right, mul_assoc]⟩

theorem exists_factorisation [Finite Q] {U : Subgroup (SurfaceGroup 0 (s + 1))} [U.FiniteIndex]
    {E : SurfaceGroup g (n + 1) →* U} (hE : Surjective E) (h : 2 * g + n + U.index = s * U.index + 1)
    (φ : SurfaceGroup g (n + 1) →* Q) : ∃ f : U →* Q, f.comp E = φ := by
  choose F f h₁ hc hu using fun p : (Fin s → _ ⧸ U → Q) × Q => exists_developing p.1 p.2
  let onBasis (φ : SurfaceGroup g (n + 1) →* Q) := (φ ∘ a, φ ∘ b, φ ∘ c ∘ Fin.castSucc)
  have basis : Injective onBasis := fun _ _ e =>
    hom_ext_castSucc (congrFun congr($e.1)) (congrFun congr($e.2.1)) (congrFun congr($e.2.2))
  have inj : Injective fun p => (onBasis ((f p).comp E), fun d : _ ⧸ U => F p d.out) := fun p q e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have hF (x : SurfaceGroup 0 (s + 1)) : F p x = F q x := by
      obtain ⟨u, hx⟩ := sheet_eq_iff.1 (QuotientGroup.out_eq' (x : _ ⧸ U)).symm
      rw [hx, hu, hu, congrFun e₂, (MonoidHom.cancel_right hE).1 (basis e₁)]
    refine Prod.ext (funext₂ fun i d => ?_) (by rw [← h₁, hF, h₁])
    have := hF (c i.castSucc * ((c i.castSucc)⁻¹ * d.out))
    rw [hc, hc, hF] at this
    simpa using this
  obtain ⟨p, hp⟩ := (inj.bijective_of_nat_card_le (le_of_eq (by
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← U.index_eq_card, ← pow_add, ← pow_mul, ← pow_succ]
    congr 1; linarith))).2 (onBasis φ, 1)
  exact ⟨f p, basis congr($hp.1)⟩

theorem loop_mul {U : Subgroup Q} (u : U) (v t : Q) (k : ℤ) : loop U v (u * t * v ^ k) = u * loop U v t * u⁻¹ := by
  have e (j : ℤ) : u * t * v ^ k * v ^ j * (u * t * v ^ k)⁻¹ = u * (t * v ^ j * t⁻¹) * (u : Q)⁻¹ := by group
  have : minimalPeriod (v • ·) (↑(u * t * v ^ k)⁻¹ : Q ⧸ U) = minimalPeriod (v • ·) (↑t⁻¹ : Q ⧸ U) :=
    Nat.dvd_right_iff_eq.1 fun j => by
      simp only [← Int.natCast_dvd_natCast, ← conj_zpow_mem_iff, e, mul_mem_cancel_right (inv_mem u.2),
        mul_mem_cancel_left u.2]
  exact Subtype.ext ((e _).trans (by rw [this]; rfl))

theorem loop_of_mem {U : Subgroup Q} {v t : Q} (h : t * v * t⁻¹ ∈ U) : loop U v t = ⟨_, h⟩ := by
  have := Int.eq_one_of_dvd_one (by omega) (conj_zpow_mem_iff.1 (by simpa : t * v ^ (1 : ℤ) * t⁻¹ ∈ U))
  simp only [loop, this, zpow_one]

variable {U : Subgroup (SurfaceGroup 0 s)} {i i' : Fin s} {t t' : SurfaceGroup 0 s}

theorem mem_loops_iff {u : U} : u.1 ∈ loops i t ↔ ∃ k : ℤ, loop U (c i) t ^ k = u := by
  simp only [Subtype.ext_iff, Subgroup.coe_zpow, loop, conj_zpow, ← zpow_mul]
  refine ⟨fun ⟨k, (h : _ * _ = _)⟩ => ?_, fun ⟨_, h⟩ => ⟨_, h⟩⟩
  obtain ⟨j, rfl⟩ := conj_zpow_mem_iff.1 (h ▸ u.2)
  exact ⟨j, h⟩

variable (U i t) in
def cusp : Cusp U := ⟨i, cycle U (c i) t⁻¹⟩

@[simp] theorem cusp_out (κ : Cycles U (c i)) : cusp U i κ.out.out⁻¹ = ⟨i, κ⟩ := by simp [cusp]

theorem cusp_eq_iff : cusp U i t = cusp U i' t' ↔ i = i' ∧ ∃ (u : U) (k : ℤ), t = u.1 * t' * c i ^ k := by
  refine Sigma.mk.inj_iff.trans (and_congr_right ?_)
  rintro rfl
  simp only [heq_eq_eq, cycle_eq_iff, sheet_eq_iff, inv_eq_iff_eq_inv]
  exact ⟨fun ⟨k, u, h⟩ => ⟨u⁻¹, -k, by simp [h, mul_assoc]⟩, fun ⟨u, k, h⟩ => ⟨-k, u⁻¹, by simp [h, mul_assoc]⟩⟩

def IsMarking (e : Cusp U ≃ Fin n) (E : U ≃* SurfaceGroup g n) : Prop :=
  ∀ i t, IsConj (c (e (cusp U i t))) (E (loop U (c i) t))

theorem exists_isMarking (hres : ∀ g n, Group.ResiduallyFinite (SurfaceGroup g (n + 1))) [U.FiniteIndex]
    (e : Cusp U ≃ Fin n) (i : Fin s) : ∃ (g : ℕ) (E : U ≃* SurfaceGroup g n), IsMarking e E ∧
      E (loop U (c i) 1) = c (e (cusp U i 1)) ∧ 2 * g + n + 2 * U.index = s * U.index + 2 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero i.pos.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (e (cusp U i 1)).pos.ne'
  obtain ⟨g, E, hE, hc, hg⟩ := exists_surjective U e
  have inj : Injective E := fun x y h => by_contra fun hxy => by
    obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite x y hxy
    obtain ⟨f, hf⟩ := exists_factorisation hE (by linarith) (QuotientGroup.mk' H.toSubgroup)
    exact hH (congr($hf x).symm.trans ((congrArg f h).trans congr($hf y)))
  let E' := MulEquiv.ofBijective E ⟨inj, hE⟩
  have mark : IsMarking e E'.symm := fun i t => by
    obtain ⟨-, u, k, h⟩ := cusp_eq_iff.1 (cusp_out (cycle U (c i) t⁻¹))
    have := hc i (cycle U (c i) t⁻¹)
    rw [h, loop_mul] at this
    rw [← E'.symm_apply_apply (c _)]
    exact E'.symm.toMonoidHom.map_isConj ((isConj_iff.2 ⟨u, rfl⟩).trans this).symm
  obtain ⟨γ, hγ⟩ := isConj_iff.1 (mark i 1).symm
  exact ⟨g, E'.symm.trans (MulAut.conj γ), fun i t => (mark i t).trans (isConj_iff.2 ⟨γ, rfl⟩), hγ, hg⟩

theorem IsMarking.exists_loop {e : Cusp U ≃ Fin n} {E : U ≃* SurfaceGroup g n} (h : IsMarking e E) {j : Fin n} {y}
    (hy : IsConj (c j) y) : ∃ i t, e (cusp U i t) = j ∧ E (loop U (c i) t) = y := by
  obtain ⟨i, t, rfl⟩ : ∃ i t, e (cusp U i t) = j := 
    ⟨_, _, (congrArg e (cusp_out (e.symm j).2)).trans (e.apply_symm_apply j)⟩
  obtain ⟨γ, hγ⟩ := isConj_iff.1 ((h i t).symm.trans hy)
  exact ⟨i, (E.symm γ).1 * t * c i ^ (0 : ℤ), congrArg e (cusp_eq_iff.2 ⟨rfl, _, _, rfl⟩), by rw [loop_mul]; simpa⟩

theorem card_cycles {B : Type} [Group B] (χ : B →* Q) (V : Subgroup B) [V.FiniteIndex] (hV : V = χ.ker) (v : B) :
    Nat.card (Cycles V v) * orderOf (χ v) = V.index := by
  subst hV
  have := Fintype.ofFinite (Cycles χ.ker v)
  have (d : B ⧸ χ.ker) : minimalPeriod (v • ·) d = orderOf (χ v) := Nat.dvd_right_iff_eq.1 fun j => by
    obtain ⟨t, rfl⟩ := (QuotientGroup.mk_surjective.comp inv_surjective) d
    rw [← Int.natCast_dvd_natCast, comp_apply, ← conj_zpow_mem_iff, orderOf_dvd_iff_pow_eq_one]; simp
  simp [χ.ker.index_eq_sum_minimalPeriod v, this]

theorem exists_numbering {ι : Type} [Finite ι] {K : ι → Prop} {x : ι} (hx : ¬ K x) :
    ∃ (N : ℕ) (e : ι ≃ Fin N), ∀ y, e x < e y ↔ K y := by
  classical
  obtain ⟨n, ⟨e₁⟩⟩ := Finite.exists_equiv_fin {y // ¬ K y}
  obtain ⟨m, ⟨e₂⟩⟩ := Finite.exists_equiv_fin {y // ¬ ¬ K y}
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (e₁ ⟨x, hx⟩).pos.ne'
  refine ⟨_, (Equiv.sumCompl (¬ K ·)).symm.trans (((e₁.setValue ⟨x, hx⟩ (.last n)).sumCongr e₂).trans finSumFinEquiv),
    (Equiv.sumCompl (¬ K ·)).surjective.forall.2 fun y => ?_⟩
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCompl_symm_apply_of_pos (p := (¬ K ·)) hx, Fin.lt_def]
  obtain y | y := y
  · simpa [y.2] using Fin.is_le _
  · simp [not_not.1 y.2]; omega

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers.Hurwitz
