import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Preparation.EmbeddingNorms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergFieldExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']

theorem loc_le (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (w : Pl k') (v : Pl k) (e : w.under (𝓞 k) = v)
    (x y : v.adicCompletion k) : ‖X.loc w v e x‖ ≤ ‖X.loc w v e y‖ ↔ ‖x‖ ≤ ‖y‖ := by
  have he : w.asIdeal.ramificationIdx (𝓞 k) ≠ 0 := by
    intro h0
    have := X.val w v e 0
    rw [map_zero, map_zero, h0, pow_zero] at this
    exact zero_ne_one this
  rw [((hb'.nrm w _).2.2 _).1, ((hb.nrm v x).2.2 y).1, X.val, X.val]
  exact pow_le_pow_iff_left₀ zero_le' zero_le' he
theorem loc_one (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (w : Pl k') (v : Pl k) (e : w.under (𝓞 k) = v)
    (x : v.adicCompletion k) : ‖X.loc w v e x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  have := loc_le hb hb' X w v e x 1
  rwa [map_one, norm_one, norm_one] at this
theorem itg (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (x : Ad k) : IsIntegralAdele₂ (X.ι x) ↔ IsIntegralAdele₂ x := by
  constructor
  · intro h v
    obtain ⟨w, hw⟩ := GeneralLinearForms.Proofs₂.PlacesAbove₅.exists_over (k' := k') v
    have := h w
    rwa [X.fin w v hw, loc_one hb hb'] at this
  · intro h w
    rw [X.fin w _ rfl, loc_one hb hb']; exact h _
theorem norm_one_le : ‖(1 : EE k)‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
theorem cont_up (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {m n : ℕ} (h : m ≤ n) :
    Continuous (up (R := R) h) := by
  unfold up
  apply Continuous.units_map
  show Continuous fun g : Matrix (Fin m) (Fin m) R => (1 + inc R n m * (g - 1) * (inc R n m)ᵀ : Matrix (Fin n) (Fin n) R)
  fun_prop
theorem cont_map {R R' : Type} [CommRing R] [TopologicalSpace R] [CommRing R'] [TopologicalSpace R'] {m : ℕ} (f : R →+* R')
    (hf : Continuous f) : Continuous (GeneralLinearGroup.map (n := Fin m) f) := by
  unfold GeneralLinearGroup.map
  apply Continuous.units_map
  show Continuous fun g : Matrix (Fin m) (Fin m) R => g.map f
  exact continuous_id.matrix_map hf

end GeneralLinearForms.Proofs₂.RankinSelbergFieldExtension
