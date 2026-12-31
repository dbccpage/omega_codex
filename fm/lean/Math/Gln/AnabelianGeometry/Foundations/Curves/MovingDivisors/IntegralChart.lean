import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.PoleOfParameter
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.BadPlaces
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem exists_const_inv_sub_integral_at_bad_places (hM3 : M3) (M : GaussModel b F) (S : Set M.SpecialFibrePlace) (hS : S.Finite) :
    ∃ c : b.O, ∀ v ∈ S ∪ {v | ¬ M.Gd v}, M.red v.1 (M.t - algebraMap Ω F c)⁻¹ ∈ v.2.1 := by
  have : IsAlgClosed κ := b.ok.1.2.1
  have hS' : (S ∪ {v | ¬ M.Gd v}).Finite := hS.union (hM3 l Ω κ F b M).1
  let val : M.SpecialFibrePlace → κ := fun v => if h : ∃ c, Val v.2 (M.red v.1 M.t) c then h.choose else 0
  obtain ⟨c0, hc0⟩ := Infinite.exists_notMem_finset (hS'.toFinset.image val)
  obtain ⟨c, hc⟩ := b.ok.2.1 c0
  refine ⟨c, fun v hv => ?_⟩
  have hgs := (M.ff.2.2.2 (M.V v.1)).2 ⟨v.1, rfl⟩
  have hy1 : (M.V v.1).valuation (M.t - algebraMap Ω F c) = 1 := hgs.2 c c.2
  have hyV : M.t - algebraMap Ω F c ∈ M.V v.1 := ((M.V v.1).valuation_le_one_iff _).1 (le_of_eq hy1)
  have hy0 : M.t - algebraMap Ω F c ≠ 0 := fun h0 => by rw [h0, map_zero] at hy1; exact zero_ne_one hy1
  have hyi : (M.t - algebraMap Ω F c)⁻¹ ∈ M.V v.1 := by
    apply ((M.V v.1).valuation_le_one_iff _).1
    rw [map_inv₀, hy1, inv_one]
  have hcV : algebraMap Ω F c ∈ M.V v.1 := algebraMap_mem_V_of_mem_O M v.1 c.2
  have htV : M.t ∈ M.V v.1 := by
    have e : M.t = (M.t - algebraMap Ω F c) + algebraMap Ω F c := by ring
    rw [e]; exact (M.V v.1).add_mem _ _ hyV hcV
  have hry : M.red v.1 (M.t - algebraMap Ω F c) = M.red v.1 M.t - algebraMap κ _ c0 := by
    rw [gaussModel_red_sub₂ M v.1 htV hcV, gaussModel_red_algebraMap M v.1 c.2, ← hc]
  have hrinv : M.red v.1 (M.t - algebraMap Ω F c)⁻¹ = (M.red v.1 (M.t - algebraMap Ω F c))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← gaussModel_red_mul₄ M v.1 hyV hyi, mul_inv_cancel₀ hy0, gaussModel_red_one₃]
  have hnot : ¬ Val v.2 (M.red v.1 M.t) c0 := by
    intro hv0
    apply hc0
    have hex : ∃ c, Val v.2 (M.red v.1 M.t) c := ⟨c0, hv0⟩
    refine Finset.mem_image.2 ⟨v, hS'.mem_toFinset.2 hv, ?_⟩
    simp only [val, dif_pos hex]
    exact PoleOfReducedParameter.valeq v.2 _ _ _ hex.choose_spec hv0
  have h1 : 1 ≤ v.2.1.valuation (M.red v.1 M.t - algebraMap κ _ c0) := not_lt.1 hnot
  rw [hrinv, hry]
  apply (v.2.1.valuation_le_one_iff _).1
  rw [map_inv₀]
  exact inv_le_one_of_one_le₀ h1
end PadicSections.G.LocalCurveModels
