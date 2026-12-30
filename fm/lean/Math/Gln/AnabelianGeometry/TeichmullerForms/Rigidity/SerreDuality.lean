import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Residues

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open WithZero Module

variable {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [IsFunctionField k F]
  {x f : F} {D : Divisor k F}

def weilDifferentials (D : Divisor k F) : Submodule k (Dual k (Place k F →₀ F)) :=
  (solvable D).dualAnnihilator

omit [IsAlgClosed k] in
theorem mem_weilDifferentials {ω : Dual k (Place k F →₀ F)} :
    ω ∈ weilDifferentials D ↔ ∀ a ∈ solvable D, ω a = 0 := Submodule.mem_dualAnnihilator ω

instance instFiniteSubtypeDualFinsuppPlaceMemSubmoduleWeilDifferentials (D : Divisor k F) : Module.Finite k (weilDifferentials D) :=
  have := Module.finite_of_rank_eq_nat (rank_quotient_solvable D)
  .equiv (solvable D).dualQuotEquivDualAnnihilator

theorem finrank_weilDifferentials (D : Divisor k F) :
    finrank k (weilDifferentials D) = arithmeticGenus k F - D.defect := by
  rw [weilDifferentials, ← (solvable D).dualQuotEquivDualAnnihilator.finrank_eq,
    Subspace.dual_finrank_eq, finrank_eq_of_rank_eq (rank_quotient_solvable D),
    Int.toNat_sub_of_le (defect_le D)]

variable (k) in
def residuePairing (x : F) : F →ₗ[k] Dual k (Place k F →₀ F) :=
  (Finsupp.lsum k fun v : Place k F => (LinearMap.mul k F).compr₂ (v.residue x)).flip

theorem residuePairing_apply (x f : F) (a : Place k F →₀ F) :
    residuePairing k x f a = a.sum fun v h => v.residue x (h * f) := by
  simp [residuePairing]

@[simp] theorem residuePairing_single (x f h : F) (v : Place k F) :
    residuePairing k x f (.single v h) = v.residue x (h * f) := by
  simp [residuePairing]

variable [CharZero k]

theorem exists_residue_mul_ne_zero (hx : Transcendental k x) (hf : f ≠ 0) (v : Place k F) :
    ∃ h ∈ v.stalk (canonicalDivisor k x v + 1 + v.ord f), v.residue x (h * f) ≠ 0 := by
  obtain ⟨h, hh⟩ := v.valuation_surjective (exp (canonicalDivisor k x v + 1 + v.ord f))
  refine ⟨h, hh.le, v.residue_ne_zero hx ?_⟩
  rw [map_mul, hh, v.valuation_eq_exp hf, ← exp_add, add_neg_cancel_right]

theorem residuePairing_injective (hx : Transcendental k x) : Function.Injective (residuePairing k x) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => by_contra fun h0 => ?_
  obtain ⟨h, -, hh⟩ := exists_residue_mul_ne_zero hx h0 (Classical.arbitrary _)
  exact hh (by rw [← residuePairing_single, hf, LinearMap.zero_apply])

theorem residuePairing_mem_iff (hx : Transcendental k x) :
    residuePairing k x f ∈ weilDifferentials D ↔ f ∈ sections (canonicalDivisor k x - D) := by
  rw [mem_weilDifferentials]
  constructor
  · refine fun hf => mem_sections.2 <| or_iff_not_imp_left.2 fun h0 v => le_of_not_gt fun hv => ?_
    obtain ⟨h, h₁, h₂⟩ := exists_residue_mul_ne_zero hx h0 v
    rw [Finsupp.sub_apply] at hv
    exact h₂ (by simpa using hf _ (single_mem_solvable (v.stalk_mono (by omega) h₁)))
  · rintro hf a ⟨h, hh⟩
    have (v : Place k F) : v.residue x (h * f) = v.residue x (a v * f) := by
      rw [← sub_eq_zero, ← map_sub, ← sub_mul]
      exact v.residue_eq_zero (Place.mem_stalk.1 (by simpa using Place.mul_mem_stalk (hh v) (hf v)))
    simp only [residuePairing_apply, Finsupp.sum, ← this]
    exact sum_residue fun v hv => by simp [this, Finsupp.notMem_support_iff.1 hv]

theorem exists_residuePairing_eq (hx : Transcendental k x) {ω : Dual k (Place k F →₀ F)}
    (hω : ω ∈ weilDifferentials D) : ∃ f, residuePairing k x f = ω := by
  obtain ⟨B, hB⟩ : ∃ B : Divisor k F,
      B.degree = max (D.degree + 1) (3 * arithmeticGenus k F - (canonicalDivisor k x).degree) :=
    ⟨.single (Classical.arbitrary _) _, Finsupp.degree_single _ _⟩
  let μ : F →ₗ[k] Dual k (Place k F →₀ F) := (Algebra.lsmul k k _).toLinearMap.compr₂ ω
  let Φ : sections B × sections (canonicalDivisor k x - (D - B)) →ₗ[k] weilDifferentials (D - B) :=
    .coprod (μ.restrict fun f hf => mem_weilDifferentials.2 fun a ha =>
        mem_weilDifferentials.1 hω _ (by simpa using smul_mem_solvable hf ha))
      ((residuePairing k x).restrict fun f => (residuePairing_mem_iff hx).2)
  have : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt <| by
    have h₁ := finrank_weilDifferentials (D - B)
    have h₂ := defect_le B
    have h₃ := defect_le (canonicalDivisor k x - (D - B))
    rw [Divisor.defect, sections_eq_bot (by rw [map_sub]; omega), finrank_bot] at h₁
    simp only [Divisor.defect, map_sub, finrank_prod] at h₁ h₂ h₃ ⊢
    omega
  obtain ⟨⟨⟨f, _⟩, ⟨h, _⟩⟩, hΦ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  have key : μ f + residuePairing k x h = 0 := congrArg Subtype.val hΦ
  have hf : f ≠ 0 := by
    rintro rfl
    obtain rfl : h = 0 := residuePairing_injective hx (by simpa using key)
    exact h0 rfl
  refine ⟨-(f⁻¹ * h), Finsupp.lhom_ext fun v a => ?_⟩
  simpa [μ, hf, add_eq_zero_iff_neg_eq', mul_left_comm f a, mul_assoc, -Finsupp.single_mul] using
    LinearMap.congr_fun key (.single v (a * f⁻¹))

theorem weilDifferentials_eq_map (hx : Transcendental k x) (D : Divisor k F) :
    weilDifferentials D = (sections (canonicalDivisor k x - D)).map (residuePairing k x) := by
  refine le_antisymm (fun ω hω => ?_)
    (Submodule.map_le_iff_le_comap.2 fun f => (residuePairing_mem_iff hx).2)
  obtain ⟨f, rfl⟩ := exists_residuePairing_eq hx hω
  exact ⟨f, (residuePairing_mem_iff hx).1 hω, rfl⟩

theorem mittagLeffler (hx : Transcendental k x) (D : Divisor k F) (a : Place k F →₀ F) :
    (∃ f : F, ∀ v : Place k F, v.valuation (f - a v) ≤ exp (D v)) ↔
      ∀ h ∈ sections (canonicalDivisor k x - D), ∑ v ∈ a.support, v.residue x (a v * h) = 0 := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (solvable D) a).symm.trans ?_
  rw [← weilDifferentials, weilDifferentials_eq_map hx]
  simp [residuePairing_apply, Finsupp.sum]

end MainClauses.AnabelianReciprocity.Forms.Rigidity
