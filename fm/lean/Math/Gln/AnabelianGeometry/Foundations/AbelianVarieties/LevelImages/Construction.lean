import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.RelationsDeterminedByPoints
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.SectionFamily
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part04
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Main
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Vanishing

noncomputable section

open Classical

namespace PadicSections.G.Construction₂

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.ScaledTranslatesNonzero PadicSections.G.PointSeparation₂ PadicSections.G.RelationExistence PadicSections.G.RelationsDeterminedByPoints

theorem con_of (hZ1 : Z1) (hF2 : F2) (hF3 : F3) : Con := by
  have hNt : ThetaFunctionFirstStatement := thetaFunctionFirstStatement_of_quadraticProductRelation quadraticProductRelation_holds c0_of
  have hS0a : S0a := s0a_of hNt
  have hS0b : S0b := s0b_of hNt
  have hS0c : S0c := s0c_of c0_of hNt
  have hS0d : S0d := s0d_of hNt
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l e hl hlp he hep hel
  have hpn : ¬ p ∣ (e ^ (jj h + 1)) ^ 2 := by rw [← pow_mul]; exact not_dvd_pow_of_prime_ne hp he hep _
  obtain ⟨N', c, hc⟩ := PadicSections.G.RepresentativesExistence.reps_exist hp hU hT hpn
  refine ⟨e ^ (2 * jj h), Finset.univ.image c, ⟨_, hpn, fun z hz => ?_⟩,
    fun N b hb m W β f hm hΛ hMi hSy κ hκ => ⟨?_, fun X Y => ?_, fun i => ?_, fun G hG h0 => ?_⟩⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
    exact hc.1 j
  · exact scaled_translates_basePointFree hF3 hS0a hS0b hS0c hS0d hp hU hT hl hlp hm hSy hMi he hep hel hb hκ
  · exact psi_par hZ1 hF2 hF3 hS0a hS0b hS0c hS0d hp hU hT hl hlp hm hSy hMi he hep hel hb hκ X Y
  · exact rel_of hF3 hS0a hp hU hT hl hlp hm hSy hMi he hep hel _
      fun j => psi_mem hF3 hS0a hS0b hS0d hp hU hT hl hlp hm hSy hMi he hep hel hb hκ (i j)
  · exact det_of hF3 hS0a hS0b hS0c hS0d hp hU hT hl hlp hm hSy hMi he hep hel _
      (fun j => psi_mem hF3 hS0a hS0b hS0d hp hU hT hl hlp hm hSy hMi he hep hel hb hκ j) c hc G hG
      fun j => h0 (c j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))

end PadicSections.G.Construction₂
