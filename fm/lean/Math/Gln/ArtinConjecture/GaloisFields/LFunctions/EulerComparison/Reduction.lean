import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerComparison.ContinuationRegion
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a4q
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

def EulerComparisonStatement : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r ∧ ∀ R : ℕ, ∀ e > (0 : ℝ),
  ∀ (Tw : Tower2 k), ∃ K₀ : ℝ, ∀ π π' : (base T).Form,
    (base T).rank π ≤ R → (base T).rank π' ≤ R → ∃ Q : ℂ → ℂ,
    AnalyticOnNhd ℂ Q {z | -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re} ∧
    (∀ z : ℂ, -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re → ‖Q z‖ ≤ K₀ * ((base T).cond π * (base T).cond π') ^ e ∧
      ‖Q z‖⁻¹ ≤ K₀ * ((base T).cond π * (base T).cond π') ^ e) ∧
    ∃ η E, ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r π.out.1 π'.out.1 η ∧
      ArtinGalois.AutomorphicAnalyticInputs.IsFin η (fun s => (s - 1) ^ ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π'.out.1) E ∧
      ∀ z : ℂ, 0 < z.re →
        (if π = π' then z else 1) * Places.D (Places.sh (Places.off (B := (base T).toPlaces) (PlacesOfRealSubfield Tw) ((base T).dat π)) z)
          (Places.st (Places.off (B := (base T).toPlaces) (PlacesOfRealSubfield Tw) ((base T).dat π'))) = Q z * E (1 + z)

theorem reg_lt (R : ℕ) (r r' : ℕ) (hr : r ≤ R) (hr' : r' ≤ R) (z : ℂ) (hz : -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re) :
    -2 / ((max (r : ℝ) (r' : ℝ)) ^ 2 + 1) < z.re := by
  set m : ℝ := max (r : ℝ) (r' : ℝ)
  have hm0 : 0 ≤ m := le_max_of_le_left (Nat.cast_nonneg r)
  have hmR : m ≤ R := max_le (by exact_mod_cast hr) (by exact_mod_cast hr')
  have hp : (0 : ℝ) < m ^ 2 + 1 := by positivity
  have hq : (0 : ℝ) < (R : ℝ) ^ 2 + 1 := by positivity
  have : -2 / (m ^ 2 + 1) < -1 / ((R : ℝ) ^ 2 + 1) := by
    rw [div_lt_div_iff₀ hp hq]; nlinarith
  linarith

theorem join : ArtinGalois.AsaiFamilyMasses.L1D → EulerComparisonStatement → UniformLocalLanglandsBridge := by
  intro hL1 hEC k k' L K _ _ _ _ hS T hB
  obtain ⟨a, ε, r, hIs, hE⟩ := hEC k k' L K hS T hB
  refine ⟨a, ε, r, hIs, ?_⟩
  intro R e he Tw n gc D
  obtain ⟨K₀, hK⟩ := hE R e he Tw
  refine ⟨K₀, fun π π' hπ hπ' => ?_⟩
  obtain ⟨Q, hQa, hQb, η, E, hη, hEf, hid⟩ := hK π π' hπ hπ'
  obtain ⟨C, hC⟩ := hL1 k k' L K hS T gc hB R
  obtain ⟨K₁, hK₁⟩ := hC Tw n 1 le_rfl
  obtain ⟨g, hg, -⟩ := hK₁ π π' hπ hπ'
  refine ⟨Q, hQa, hQb, η, E, hη, hEf, fun z hz => ?_⟩
  have hx := reg_lt R _ _ hπ hπ' z hz
  rw [continuedRankinSelberg_eq_ite_mul T Tw n gc D π π' g hg z hx]
  set U : Set ℂ := {w : ℂ | -1 / ((R : ℝ) ^ 2 + 1) ≤ w.re} with hU
  have hgU : AnalyticOnNhd ℂ g U := fun w _ => hg.1.analyticAt w
  have hEU : AnalyticOnNhd ℂ (fun w => Q w * E (1 + w)) U := by
    intro w hw
    exact (hQa w hw).mul ((hEf.1.analyticAt (1 + w)).comp (analyticAt_const.add analyticAt_id))
  have hpre : IsPreconnected U := (convex_halfSpace_re_ge _).isPreconnected
  have h1 : (1 : ℂ) ∈ U := by
    simp only [hU, Set.mem_ofPred_eq, Complex.one_re]
    have : -1 / ((R : ℝ) ^ 2 + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith
  have hev : g =ᶠ[nhds (1 : ℂ)] fun w => Q w * E (1 + w) := by
    have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (by simp : (0:ℝ) < (1:ℂ).re)] with w hw
    rw [hg.2 w hw]
    exact hid w hw
  have hgz : g z = Q z * E (1 + z) := hgU.eqOn_of_preconnected_of_eventuallyEq hEU hpre h1 hev hz
  rw [hgz]; ring

end ArtinGaloisProofs.a4q
