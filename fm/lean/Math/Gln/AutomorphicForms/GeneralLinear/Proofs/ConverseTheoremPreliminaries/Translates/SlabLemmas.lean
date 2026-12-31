import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem localComponent_det₄ (v : Pl k) (g : G k n) : pv v (GeneralLinearGroup.det g).val = ((gv v g).val).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem archComponent_det (g : G k n) : pinf (GeneralLinearGroup.det g).val = ((glInfiniteComponent g).val).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem logNormDet_finEmbed (hC : AdelicGLComponentProperties k n) (hL : IdeleLogNormProperties k) (v : Pl k) (y : GL (Fin n) (v.adicCompletion k)) :
    lnd (finitePlaceEmbedding v y : G k n) = Real.log ‖(GeneralLinearGroup.det y).val‖ := by
  unfold lnd
  obtain ⟨h1, h2, h3⟩ := hC.jF v y
  rw [hL.fin _ {v} (by rw [archComponent_det, h1]; simp) (fun w hw => by
    rw [localComponent_det₄, h3 w (by simpa using hw)]; simp), Finset.sum_singleton, localComponent_det₄, h2, Matrix.GeneralLinearGroup.val_det_apply]

theorem logNormDet_finEmbed_eq_zero (hC : AdelicGLComponentProperties k n) (hL : IdeleLogNormProperties k) (v : Pl k) (y : GL (Fin n) (v.adicCompletion k))
    (hy : ‖y.val.det‖ = 1) : lnd (finitePlaceEmbedding v y : G k n) = 0 := by
  rw [logNormDet_finEmbed hC hL, Matrix.GeneralLinearGroup.val_det_apply, hy, Real.log_one]

end

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem meas_S (hO : OmApi k m) (a b : ℝ) : MeasurableSet {g : G k m | lnd g ∈ Set.Icc a b} :=
  hO.lnd.1.measurable measurableSet_Icc

theorem tr (hR : St_right) (hT : St_trans) (hO : OmApi k m) (a b : ℝ) (F : G k m → ℂ) (hF : Measurable F)
    (hQ : IsInvariantRationalUnipotentFromRow m F) (y : G k m) (hy : lnd y = 0) :
    ∫ g in {g | lnd g ∈ Set.Icc a b}, F (g * y) ∂qm k m m = ∫ g in {g | lnd g ∈ Set.Icc a b}, F g ∂qm k m m := by
  set S := {g : G k m | lnd g ∈ Set.Icc a b} with hSdef
  have hS : MeasurableSet S := meas_S hO a b
  have hSy : ∀ g, g * y ∈ S ↔ g ∈ S := by
    intro g; simp only [hSdef, Set.mem_ofPred_eq, hO.lnd.2.1, hy, add_zero]
  have hSγ : ∀ γ g, rat γ * g ∈ S ↔ g ∈ S := by
    intro γ g; simp only [hSdef, Set.mem_ofPred_eq, hO.lnd.2.1, hO.lnd.2.2, zero_add]
  have hF0m : Measurable (S.indicator F) := hF.indicator hS
  have hQ0 : IsInvariantRationalUnipotentFromRow m (S.indicator F) := by
    intro γ g hγ
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem ((hSγ γ g).2 hg), Set.indicator_of_mem hg, hQ γ g hγ]
    · rw [Set.indicator_of_notMem (fun h => hg ((hSγ γ g).1 h)), Set.indicator_of_notMem hg]
  have h1 : (fun g => S.indicator F (g * y)) = S.indicator (fun g => F (g * y)) := by
    funext g; simp only [Set.indicator, hSy]
  rw [← integral_indicator hS, ← integral_indicator hS, ← h1]
  have := (hT (G k m) (G k m) (qm k m m) (qm k m m) (fun g => S.indicator F (g * y)) (S.indicator F) 1 one_pos
    (hF0m.comp (continuous_mul_const y).measurable) hF0m (fun h hh _ => by
      rw [ENNReal.ofReal_one, one_mul]
      exact (hR k m m (h ∘ S.indicator F) (hh.comp hF0m) (fun γ g hγ => by
        simp only [Function.comp, hQ0 γ g hγ])).1 y)).2
  rw [this, Complex.ofReal_one, one_mul]

theorem one (hR : St_right) (hT : St_trans) (hO : OmApi k m) (a b : ℝ) (D φ : G k m → ℂ) (hD : Continuous D)
    (hQD : IsInvariantRationalUnipotentFromRow m D) (hφ : IsCuspForm φ) (z : G k m) (hz : lnd z = 0) (c : ℂ) (hE : ∀ g, D (g * z) = c * D g) :
    c * ∫ g in {g | lnd g ∈ Set.Icc a b}, D g * φ (g * z) ∂qm k m m =
      ∫ g in {g | lnd g ∈ Set.Icc a b}, D g * φ g ∂qm k m m := by
  have := tr hR hT hO a b (fun g => D g * φ g) (hD.mul hφ.cont).measurable
    (fun γ g hγ => by simp only [hQD γ g hγ]; rw [show rat γ * g = GeneralLinearGroup.map (algebraMap k (Ad k)) γ * g from rfl,
      hφ.inv]) z hz
  rw [← this, ← integral_const_mul]
  congr 1; funext g; rw [hE]; ring

theorem itg (S : Set (G k m)) (D φ : G k m → ℂ) (hD : IntegrableOn D S (qm k m m)) (hφ : IsCuspForm φ) (z : G k m) :
    IntegrableOn (fun g => D g * φ (g * z)) S (qm k m m) := by
  obtain ⟨C, hC⟩ := hφ.bdd
  have := Integrable.bdd_mul (μ := (qm k m m).restrict S) (f := fun g => φ (g * z)) (c := C) hD
    (hφ.cont.comp (continuous_mul_const z)).aestronglyMeasurable (ae_of_all _ fun g => hC _)
  show Integrable (fun g => D g * φ (g * z)) ((qm k m m).restrict S)
  simpa only [mul_comm] using this
end

end GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation
