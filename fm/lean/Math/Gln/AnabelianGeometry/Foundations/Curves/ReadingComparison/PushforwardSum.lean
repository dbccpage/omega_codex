import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.PushforwardReading
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsV6
variable {Ω F E : Type} [Field Ω] [Field F] [Field E] [Algebra Ω F] [Algebra Ω E]
theorem ne_zero_of_isUnif {V : HPlace Ω F} {t : F} (ht : IsUnif V t) : t ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.2 fun x _ => h x)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have h1 : 1 < V.1.valuation a := by
    by_contra h; push Not at h; exact ha ((ValuationSubring.valuation_le_one_iff _ _).1 h)
  have h2 : V.1.valuation a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := ht.2 a⁻¹ h2
  rw [map_zero] at h3
  have : V.1.valuation a⁻¹ = 0 := le_antisymm h3 zero_le
  rw [Valuation.zero_iff] at this
  exact ha0 (inv_eq_zero.mp this)
theorem pu_zero_zero (φ : F →ₐ[Ω] E) : ZarhinThetaJacobians.IsDivisorPullback₂ φ 0 0 := by
  intro W V t u _ _ _; simp
theorem pu_add_add (φ : F →ₐ[Ω] E) {D₁ D₂ : HDiv Ω F} {D₁' D₂' : HDiv Ω E} (h₁ : ZarhinThetaJacobians.IsDivisorPullback₂ φ D₁ D₁') (h₂ : ZarhinThetaJacobians.IsDivisorPullback₂ φ D₂ D₂') :
    ZarhinThetaJacobians.IsDivisorPullback₂ φ (D₁ + D₂) (D₁' + D₂') := by
  intro W V t u hWV ht hu
  have ht0 : W.1.valuation (φ t) ≠ 0 := by
    intro h; rw [Valuation.zero_iff, map_eq_zero_iff φ (RingHom.injective φ.toRingHom)] at h; exact ne_zero_of_isUnif ht h
  have hu0 : W.1.valuation u ≠ 0 := by intro h; rw [Valuation.zero_iff] at h; exact ne_zero_of_isUnif hu h
  rw [Finsupp.add_apply, Finsupp.add_apply, zpow_add₀ ht0, zpow_add₀ hu0, h₁ W V t u hWV ht hu, h₂ W V t u hWV ht hu]
theorem pu_zsmul_zsmul (φ : F →ₐ[Ω] E) (m : ℤ) {D : HDiv Ω F} {D' : HDiv Ω E} (h : ZarhinThetaJacobians.IsDivisorPullback₂ φ D D') :
    ZarhinThetaJacobians.IsDivisorPullback₂ φ (m • D) (m • D') := by
  intro W V t u hWV ht hu
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, zpow_mul, mul_comm m, zpow_mul,
    h W V t u hWV ht hu]
theorem pu_sum_sum {ι : Type} (φ : F →ₐ[Ω] E) (s : Finset ι) (D : ι → HDiv Ω F) (D' : ι → HDiv Ω E)
    (h : ∀ i ∈ s, ZarhinThetaJacobians.IsDivisorPullback₂ φ (D i) (D' i)) : ZarhinThetaJacobians.IsDivisorPullback₂ φ (∑ i ∈ s, D i) (∑ i ∈ s, D' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using pu_zero_zero φ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact pu_add_add φ (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem ph_zero_zero (q : F →ₐ[Ω] E) : ZarhinThetaJacobians.IsDivisorPushforward q 0 0 := by
  intro V; simp
theorem ph_add_add (q : F →ₐ[Ω] E) {D₁' D₂' : HDiv Ω E} {D₁'' D₂'' : HDiv Ω F} (h₁ : ZarhinThetaJacobians.IsDivisorPushforward q D₁' D₁'') (h₂ : ZarhinThetaJacobians.IsDivisorPushforward q D₂' D₂'') :
    ZarhinThetaJacobians.IsDivisorPushforward q (D₁' + D₂') (D₁'' + D₂'') := by
  intro V
  rw [Finsupp.add_apply, h₁ V, h₂ V, Finsupp.sum_add_index' (fun _ => by split_ifs <;> rfl) (fun _ _ _ => by split_ifs <;> simp)]
theorem ph_zsmul_zsmul (q : F →ₐ[Ω] E) (m : ℤ) {D' : HDiv Ω E} {D'' : HDiv Ω F} (h : ZarhinThetaJacobians.IsDivisorPushforward q D' D'') :
    ZarhinThetaJacobians.IsDivisorPushforward q (m • D') (m • D'') := by
  intro V
  rw [Finsupp.smul_apply, h V, Finsupp.sum_smul_index' (fun _ => by split_ifs <;> rfl), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun W _ => ?_
  split_ifs <;> simp
theorem ph_sum_sum {ι : Type} (q : F →ₐ[Ω] E) (s : Finset ι) (D' : ι → HDiv Ω E) (D'' : ι → HDiv Ω F)
    (h : ∀ i ∈ s, ZarhinThetaJacobians.IsDivisorPushforward q (D' i) (D'' i)) : ZarhinThetaJacobians.IsDivisorPushforward q (∑ i ∈ s, D' i) (∑ i ∈ s, D'' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ph_zero_zero q
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ph_add_add q (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end PXsV6
end PadicSections.G.LocalCurveModels
