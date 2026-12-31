import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.ConverseData.PartsOnAndOff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteWhittakerFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (cS_spec components_partAway)

theorem main : ConverseTheoremPreliminaries.St_base → MirabolicExpansion.St_co1 → EisensteinSums.St_sh → EisensteinSums.WhittakerFactorisationAtPlace → St_kap := by
  intro hb h1 hsh _ k _ _ _ _ A n S₀ S M a β κ w Θ hSS hUn hbd hA hw
  obtain ⟨⟨r, cΘ, _⟩, iΘ, _, hsat, _, hMd, hLev, ⟨_, hF⟩, hκ1, _⟩ := hA
  have hc := hb.cmp k n
  have hcoC : EisensteinSums.MirabolicCoefficientProperties := GeneralLinearForms.Proofs₂.FourierCoefficientContinuity.main hb.psi hb.avg hb.mat h1
  have hco5 : EisensteinSums.FourierCoefficientKeepsSatake := GeneralLinearForms.Proofs₂.FourierCoefficientSatake.main GeneralLinearForms.Proofs₂.PlaceNormsFirst.main hb.cos hb.psi hb.avg hb.mat h1 hcoC
  set W : G k n → ℂ := co 1 0 Θ with hWd
  set ci : ℂ := ∏ τ, w τ 1 with hci
  have ci0 : ci ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => hw τ
  have hW : ∀ y, glInfiniteComponent y = 1 → W y = κ y * ci := fun y hy => by
    have := hF y 1 hy
    simpa using this
  have gS : ∀ g, glInfiniteComponent (cS S g) = 1 := fun g => (cS_spec hc S g).1
  have gO : ∀ g, glInfiniteComponent (cO S g) = 1 := fun g => (components_partAway hc S g).1
  have ty : ∀ y g, Uni y → W (y * g) = psi (algebraMap k _ 1 * sup 0 y) * W g := fun y g hy =>
    GeneralLinearForms.Proofs₂.WhittakerSupportGauge.co_ne hcoC (hb.mat (Ad k) n) 1 cΘ iΘ y g hy
  have lv : Lev Set.univ M W := GeneralLinearForms.Proofs₂.WhittakerSupportGauge.co_lev (h1 k n 1) hLev
  have tyk : ∀ y g, Uni y → glInfiniteComponent y = 1 → glInfiniteComponent g = 1 → κ (y * g) = psi (algebraMap k _ 1 * sup 0 y) * κ g := fun y g hy e1 e2 => by
    have := ty y g hy
    rw [hW _ (by rw [map_mul, e1, e2, one_mul]), hW _ e2, ← mul_assoc] at this
    exact mul_right_cancel₀ ci0 this
  have lvk : ∀ y g, Near Set.univ 0 M y → glInfiniteComponent g = 1 → κ (g * y) = κ g := fun y g hy e2 => by
    have := lv y g hy
    rw [hW _ (by rw [map_mul, GeneralLinearForms.Proofs₂.TestFunctionConstruction.archComponent_eq_one_of_near hy, e2, one_mul]), hW _ e2] at this
    exact mul_right_cancel₀ ci0 this
  have hshW : ∀ g, κ (cO S g) / κ 1 = (ci * κ 1)⁻¹ * W (cO S g) := fun g => by
    rw [hW _ (gO g)]; field_simp
  refine ⟨fun g => κ (cO S g) / κ 1, ⟨fun g h e => ?_, fun y g hy e1 e2 => ?_, fun u hu => ⟨⟨(hsat u fun h => hu (hSS h)).1.1, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩, hbd u fun h => hu (hSS h)⟩, ?_, ?_⟩,
    fun y g hy hon => ?_, fun y g hy => ?_, fun y x hy hx => ?_⟩
  · show κ (cO S g) / κ 1 = κ (cO S h) / κ 1
    rw [partOff_congr hc S e]
  · show κ (cO S (y * g)) / κ 1 = _ * (κ (cO S g) / κ 1)
    rw [partOff_mul hc, partOff_eq_self hc S ⟨e1, e2⟩, tyk y _ hy e1 (gO g), Int.cast_one, mul_div_assoc]
  · show κ (cO S (g * finitePlaceEmbedding u x)) / κ 1 = κ (cO S g) / κ 1
    have hs : Sat u W (a u) := hco5 k n 1 Θ 0 u (a u) cΘ (hsat u fun h => hu (hSS h)).1
    rw [hshW, hshW, partOff_mul hc, partOff_eq_self hc S (offS_localEmbed hc S hu x), hs.2.1 x hx]
  · have hs : Sat u W (a u) := hco5 k n 1 Θ 0 u (a u) cΘ (hsat u fun h => hu (hSS h)).1
    rw [hecke_smul u (blockScalarDiagonal i ϖ) (ci * κ 1)⁻¹ W (fun g => κ (cO S g) / κ 1) g (cO S g) (fun x => by
      show κ (cO S (g * finitePlaceEmbedding u x)) / κ 1 = _
      rw [hshW, partOff_mul hc, partOff_eq_self hc S (offS_localEmbed hc S hu x)]), hs.2.2 ϖ hϖ i hi]
    show _ = _ * (κ (cO S g) / κ 1)
    rw [hshW]; ring
  · show κ (cO S 1) / κ 1 = 1
    rw [partOff_eq_self hc S (off_one S), div_self hκ1]
  · refine cont_of hc _ fun g y hy => ?_
    show κ (cO S (g * y)) / κ 1 = κ (cO S g) / κ 1
    rw [partOff_mul hc, lvk _ _ (near_partOff hb.bas hb.cmp hSS hMd hy) (gO g)]
  · show κ (cS S (y * g)) = _ * κ (cS S g)
    rw [cS_mul hc, cS_on hc S hon, tyk y _ hy.1 hon.1 (gS g)]
  · show κ (cS S (g * y)) = κ (cS S g)
    have e1 := GeneralLinearForms.Proofs₂.TestFunctionConstruction.archComponent_eq_one_of_near hy
    rw [cS_mul hc, cS_on hc S ⟨e1, hy.2.1⟩, lvk _ _ (GeneralLinearForms.Proofs₂.TestFunctionConstruction.near_mono hy fun _ _ => le_rfl) (gS g)]
  · show κ (y * x) = κ y * (κ (cO S x) / κ 1)
    obtain ⟨Sh, _, _, _, hS⟩ := hsh k n 1 S a (fun _ => 0) ⟨hUn.1, fun D hD u hu => hUn.2 D hD u fun h => hu (hSS h)⟩
      (fun u hu => ⟨by simpa using (hsat u fun h => hu (hSS h)).1.1, (hsat u fun h => hu (hSS h)).2, by simp⟩)
    have hS' := hS 0 Θ cΘ iΘ (fun u hu => by simpa [aZ] using (hsat u fun h => hu (hSS h)).1)
    have f1 := hS' y x (fun u hu => hy.2 u (by simpa using hu)) hx
    have f2 := hS' 1 x (fun u _ => map_one _) hx
    rw [one_mul] at f2
    change W (y * x) = W y * Sh 0 x at f1
    change W x = W 1 * Sh 0 x at f2
    rw [hW _ (by rw [map_mul, hy.1, hx.1, one_mul]), hW _ hy.1] at f1
    rw [hW _ hx.1, hW _ (map_one _)] at f2
    rw [partOff_eq_self hc S hx]
    have g2 : κ x = κ 1 * Sh 0 x := mul_right_cancel₀ ci0 (by rw [f2]; ring)
    have g1 : κ (y * x) = κ y * Sh 0 x := mul_right_cancel₀ ci0 (by rw [f1]; ring)
    rw [g1, g2]; field_simp

end GeneralLinearForms.Proofs₂.FiniteWhittakerFunction
