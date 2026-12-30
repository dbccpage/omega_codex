import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Growth.LocalLevelBoundSteps
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.LocalLevelBound (IsWhittakerNormalForm IsFixedByLastRowCongruence IR Ord)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ GeneralLinearForms.Proofs₂.WhittakerLevelInvariance GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

def St_inj : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) h φ₀ h₀ φ, c ≠ 0 → WhittakerRays.InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ φ → ∀ Θ ∈ spn {v} φ,
  (∀ y x, gv v y = 1 → co c 0 Θ (y * up m.le_succ (finitePlaceEmbedding v x)) = 0) → Θ = 0
def St_k1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) ϖ t h φ₀ h₀ Φ, IsUnramifiedCharacterOff c {v}ᶜ → Unif v ϖ → ‖t‖ < 1 → WhittakerRays.InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ Φ → IsWhittakerNormalForm v ϖ c Φ →
  HasLevelAlong v (finitePlaceEmbedding v) t Φ → IsFixedByLastRowCongruence v t (finitePlaceEmbedding v) Φ
def LocalLevelBoundHeckeStep : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (c : k) ϖ t h φ₀ h₀ Φ, IsUnramifiedCharacterOff c {v}ᶜ → Unif v ϖ → t ≠ 0 → ‖t‖ < 1 →
  WhittakerRays.InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ Φ → IsWhittakerNormalForm v ϖ c Φ → IsFixedByLastRowCongruence v t (finitePlaceEmbedding v) Φ → ∃ V : ℝ, 0 < V ∧ ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (IR v t)) Φ g = if e = 0 then V * Φ g else 0
def St_one : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m d : ℕ) (c₀ : k) ϖ h φ₀ h₀ φ M c, IsUnramifiedCharacterOff c₀ {v}ᶜ → Unif v ϖ →
  Chr (fun x : v.adicCompletion k => psi (ev v x)) ‖(ϖ.val ^ d)⁻¹‖ → WhittakerRays.InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ φ → ‖pv v M.val‖ ≤ 1 → IsSimpleVector v M φ → LocalZetaFunction.HasScalarZetaCoefficients v μ ⟨m + 1, h, φ₀, h₀⟩ c → ∀ Φ ∈ spn {v} φ, Φ ≠ 0 → IsWhittakerNormalForm v ϖ c₀ Φ →
  ∃ N : ℕ, 1 ≤ N ∧ IsFixedByLastRowCongruence v (ϖ.val ^ N) (finitePlaceEmbedding v) Φ ∧ Ord c (N + (m + 1) * d)

theorem inj : St_inj := by
  intro k _ _ _ _ v m c h φ₀ h₀ φ hc hφ Θ hΘ h0
  by_contra hne
  obtain ⟨cf, -, M, -, hL⟩ := s_LocalZetaFunction_classClosedUnderSpan k _ φ Θ {v} hφ hΘ hne
  obtain ⟨C, hC⟩ := cf.bdd
  have B := s_converseTheoremPreliminaries_St_base
  have A := B.cmp k (m + 1)
  have cu : IsCuspidalFunction₂ Θ := (B.cusp k (m + 1) Θ).1 cf
  have st : ∀ y g : G k (m + 1), IsUnipotentFromRow m y → IsUnipotentFromRow m (gv v g) → IsUnipotentFromRow m (gv v (y * g)) := fun y g hy hg =>
    map_mul (gv v) y g ▸ ((B.mat _ _).qs m).2.1 _ _ ((((B.mat _ _).map _ (pv v)).2.2.2 y).2.2.1 m hy) hg
  have z : ∀ g, IsUnipotentFromRow m (gv v g) → co c 0 Θ g = 0 := fun g hg => by
    obtain ⟨u, x, hu, e⟩ := ((B.mat _ _).qz m m.le_succ _).1 hg
    have hy : gv v (g * (finitePlaceEmbedding v (gv v g))⁻¹) = 1 := by simp [(A.jF v _).2.1]
    have := Proofs₂.LocalLevelBoundColumnInvariance.eqv B s_EisensteinSums_St_coC (c := c) cf.cont cu.1 hy hu.1 (up m.le_succ (finitePlaceEmbedding v x))
    rwa [h0 _ x hy, mul_zero, show up m.le_succ (finitePlaceEmbedding v x : G k m) = _ from adelicBlockEmbed_localEmbed B.cmp v x, mul_assoc, ← map_mul, ← e, inv_mul_cancel_right] at this
  refine hne (funext fun g => ?_)
  obtain ⟨γ, hγ⟩ := ((congruence_subgroup_weak_approximation k (m + 1) {v} M).2.2 g).1
  rw [← cu.1 γ g ((B.mat _ _).z0 γ).2.2.2.2.1]
  generalize rat γ * g = g at hγ
  have hy : IsUnipotentFromRow m (gv v (g * (finitePlaceEmbedding v (gv v g))⁻¹)) := by simpa [(A.jF v _).2.1] using ((B.mat _ _).qs m).1
  have z' := fun γ : RationalUnipotentCosets k m => z _ (st (up m.le_succ (rat γ.out)) _ ((((B.mat _ _).up m m.le_succ _).2.1 m le_rfl).2 ((B.mat _ _).z0 _).2.2.2.2.1) hy)
  have := s_EisensteinSums_St_expS k m c {g | IsUnipotentFromRow m (gv v g)} Θ hc st cf.cont (fun γ g _ => cf.inv γ g)
    (fun p hp hpm g _ => s_Rw_St_co3 k (m + 1) c (.ofNormedAddCommGroup Θ cf.cont C hC) cu p g hp (Nat.lt_succ_of_le hpm)) _ hy (by simp [z'])
  simp only [z', tsum_zero] at this
  rw [← inv_mul_cancel_right g (finitePlaceEmbedding v (gv v g)), fix_lev B.cmp (M' := M) (fun y g hn => hL y g ⟨hn.1, fun w hw => (hw trivial).elim, hn.2.2⟩)
    (hγ v (by simp)).1 (hγ v (by simp)).2, this]; rfl

end GeneralLinearForms.Growth.LocalLevelBoundSteps
