import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.DataExistence
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Main
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Completeness
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.Inclusion
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.WittArtinianReduction

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps

theorem isField_quotient_level_one {p : ℕ} [Fact p.Prime] (W0 : Subring (PadicAlgCl p)) (hnu : ¬ IsUnit (p : W0))
    (hd : ∀ x : W0, IsUnit x ∨ (p : W0) ∣ x) : IsField (PowerQuotientRing W0 (p : W0) 1) := by
  apply (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1
  rw [pow_one, Ideal.isMaximal_iff]
  refine ⟨fun h1 => hnu (isUnit_iff_dvd_one.2 (Ideal.mem_span_singleton.1 h1)), fun J x hJ hx hxJ => ?_⟩
  rcases hd x with hu | hp
  · rw [Ideal.eq_top_of_isUnit_mem J hxJ hu]; exact Submodule.mem_top
  · exact absurd (Ideal.mem_span_singleton.2 hp) hx

theorem cornerMonoidDataExists_holds : CornerMonoidDataExists := by
  intro p _ K _ X _ hX om hom j W0 Mv hW hMv hTg Md Mu Mt hMd hMu hMt PP _ la hla iom hinj hTio hps
    G _ _ ac ch hsym
  have hWk := wittRing_finite_free R1_holds X hX om
  obtain ⟨hcw, hfw, hnw, -⟩ := R1c_holds p K X hX om hom _ hWk
  obtain ⟨hc0, hf0, hn0, -⟩ := R1c_holds p K X hX om hom W0 hW
  have hk0 := isField_quotient_level_one W0 hW.2.2.1 hW.2.2.2
  have hq := QTwo_holds p K X hX
  exact exists_cornerGroup_matrix_data X om j W0 Mv hMv hTg Md Mu Mt hMd hMu hMt PP la hla iom hinj hTio hps G ac ch hsym
    hfw hf0 hcw hc0 hk0 hnw hWk.2.2.1 hn0 hW.2.2.1 hq

end Hzk
end G
end PadicSections
