import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.GeneratorPowerDivisibility
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem B2_of (hMi : RegularSequenceIdealPowers) : B2 := by
  intro l _ B _ O sh k ϖ q R _ D te θ t X hB ht hX
  have hxi := norm_uniformizer_sub_teichmuller_mul D hMi te θ hB t ht
  have hXn := norm_kernel_generator_mul D te t X hX hxi
  exact ⟨fun y => ⟨hXn y, theta_eq_zero_iff_generator_dvd D te θ hB t ht X hX hXn y, norm_le_one_iff_mem_closure_subring_closure D te θ hB t ht X hX hXn y⟩,
    exists_eq_uniformizer_mul_pow_mul_of_pow_dvd D te θ hB t ht X hX hXn⟩

end PadicSections.G.HilbertFormsHodgeTate
