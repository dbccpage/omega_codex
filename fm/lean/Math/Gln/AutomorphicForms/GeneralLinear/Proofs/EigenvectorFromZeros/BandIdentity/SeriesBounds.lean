import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.FiniteSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem split (c : St_cmp) {S : Finset (Pl k)} {g : G k (m + 1)} (hg : Ofs S g) :
    ∃ (y : GL (Fin (m + 1)) (EE k)) (g₀ : G k (m + 1)), Ofs S g₀ ∧ g = jE y * g₀ := by
  refine ⟨glInfiniteComponent g, (jE (glInfiniteComponent g))⁻¹ * g, fun u hu => ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [map_mul, map_inv, ((c k (m + 1)).jE _).2 u, hg u hu]; simp

theorem hp_bd (c : St_cmp) (l : AllIdeleLogNormProperties) (hh : St_hpR) (X : Dat k m) (hB : X.Bas) (hD : X.Dec) {g : G k (m + 1)}
    (hg : g ∈ Y1 X.S) (j : ℕ) (b : ℝ) : ∃ C, ∀ h : G k m, lnd h ≤ b → ‖hp (ep X.v X.ϖ) m j X.Φ (uh h * g)‖ ≤ C := by
  obtain ⟨μ, μ', h1, -, -, h4, -⟩ := rep hh X hB j
  obtain ⟨y, g₀, hg₀, rfl⟩ := split c hg.2
  obtain ⟨C, r, hC⟩ := hD g₀ hg₀ 0 (b + Real.log (q X.v ^ j))
  refine ⟨∑ x ∈ μ.support, ‖μ x‖ * (C * nm y ^ r), fun h hb => ?_⟩
  rw [h4, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [mul_assoc, commute_adelicBlockEmbed_localEmbed c hg.2 hB.mem, ← mul_assoc, ← map_mul]
  have := hC y (h * finitePlaceEmbedding X.v x) (by rw [logDet_mul₄ l, logDet_localEmbed c l, h1 x hx]; linarith)
  simpa using this

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_cmp → St_hpR → St_Acv → St_Bcv → St_inv → SeriesDifferenceProperties := by
  intro kit c hh hA hBc hI k _ _ _ _ m X T u₀ δ ϖ₀ hB hD hV hT hTS hK g hg
  have l : AllIdeleLogNormProperties := kit.ln
  have mv : ∀ (u : Pl k), u ∈ X.S → ∀ (x : GL (Fin m) (u.adicCompletion k)) (h : G k m),
      uh (h * finitePlaceEmbedding u x) * g = uh h * g * uh (finitePlaceEmbedding u x) := fun u hu x h => by
    rw [map_mul, mul_assoc, mul_assoc, commute_adelicBlockEmbed_localEmbed c hg.2 hu]
  have cm : Continuous fun h : G k m => uh h * g := continuous_adelicBlockEmbed.mul continuous_const
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.sub ?_ ?_
    · refine continuous_iff_continuousAt.mpr fun h₀ => ?_
      obtain ⟨J, hJ⟩ := A_fin hA X hB hV hg (lnd h₀ - 1)
      have hc : Continuous fun h : G k m => ∑ j ∈ Finset.range J, X.α ^ j * hp (ep X.v X.ϖ) m j X.Φ (uh h * g) :=
        continuous_finsetSum _ fun j _ => continuous_const.mul ((hp_cont hh X hB j).comp cm)
      refine hc.continuousAt.congr ?_
      have : {h : G k m | lnd h₀ - 1 < lnd h} ∈ 𝓝 h₀ :=
        (isOpen_lt continuous_const (continuous_logDet₃ l)).mem_nhds (by show lnd h₀ - 1 < lnd h₀; linarith)
      filter_upwards [this] with h hh'
      exact (hJ h (le_of_lt hh')).symm
    · refine (hBc k m X hB hD).1.comp_continuous cm fun h u hu => ⟨gv u h, ?_⟩
      rw [map_mul, hg.2 u hu, mul_one, localComponent_adelicBlockEmbed₂]
  · intro γ h _
    beta_reduce
    rw [map_mul, adelicBlockEmbed_rational, mul_assoc, ((hI k m X hB).1 _ _).1, ((hI k m X hB).1 _ _).2]
  · intro a b
    obtain ⟨J, hJ⟩ := A_fin hA X hB hV hg a
    choose C hC using fun j => hp_bd c l hh X hB hD hg j b
    obtain ⟨y, g₀, hg₀, e⟩ := split c hg.2
    obtain ⟨C', r, hC'⟩ := (hBc k m X hB hD).2 g₀ hg₀ 0 b
    refine ⟨(∑ j ∈ Finset.range J, ‖X.α ^ j‖ * C j) + C' * nm y ^ r, fun h hab => ?_⟩
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [hJ h hab.1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC j h hab.2) (norm_nonneg _)
    · have := hC' y h hab.2
      rw [← e] at this
      simpa using this
  · intro u x h hJ
    obtain ⟨h1, h2, -, -, h5⟩ := hT
    have := tr_ne c hh X hB h2 x _ (fun g' => h5 u x g' hJ) (uh h * g)
    beta_reduce
    rw [mv u₀ h1, this.1, this.2, mul_sub]
  · intro u hu x hx h
    rw [mv u (hTS hu)]
    by_cases huv : u = X.v
    · subst huv
      have := tr_v hh X hB x hx (uh h * g)
      rw [this.1, this.2, one_mul, one_mul]
    · have := tr_ne c hh X hB huv x 1 (fun g' => by rw [one_mul]; exact hK u hu x hx g') (uh h * g)
      rw [this.1, this.2, one_mul, one_mul]

end GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds
