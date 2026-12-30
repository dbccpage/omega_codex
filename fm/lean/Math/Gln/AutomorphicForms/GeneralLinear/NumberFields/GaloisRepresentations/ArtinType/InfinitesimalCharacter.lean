import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Lemmas
import Gln.AutomorphicForms.GeneralLinear.Assembly.EulerProducts.NumeratorDenominator
import Gln.AutomorphicForms.GeneralLinear.Assembly.EulerProducts.FactorsAtFiniteSet
import Gln.AutomorphicForms.GeneralLinear.Assembly.Exponents.GammaRecursion
import Gln.AutomorphicForms.GeneralLinear.Assembly.EulerProducts.EntireCancellation
import Gln.AutomorphicForms.GeneralLinear.Assembly.EulerProducts.RapidConvergence
import Gln.AutomorphicForms.GeneralLinear.Assembly.EulerProducts.PolynomialDecay
import Gln.AutomorphicForms.GeneralLinear.Assembly.Exponents.GammaProductRoots
import Gln.AutomorphicForms.GeneralLinear.Assembly.Exponents.ConjugateEulerFactor

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Link.Artin
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main GeneralLinearForms.Main.Top

theorem match_of_rel {μ m : Multiset ℂ} {H : ℂ → ℂ} (hμ : Half μ) (hE : Eqn μ H) (hR : CayleyRelation.CayleyShiftRelation H (st H) m) : Match m μ := by
  have fast := s_fast
  obtain ⟨A, B, N, D, c, hS⟩ := s_step μ H hμ hE
  obtain ⟨K, hK⟩ := s_cmp _ _ _ _ _ _ m hS hR
  obtain ⟨n0, n2, n3⟩ := fast.2 N
  obtain ⟨d0, d2, d3⟩ := fast.2 D
  have hg := (fast.1 _ _ (fast.1 _ _ (fast.1 _ _ n2 d0).1 n3).1 (fast.1 _ _ (fast.1 _ _ n0 d2).1 d3).1).2
  refine s_poly _ _ _ (K * c * conj c * (-1) ^ μ.card) hg ?_
  filter_upwards [exps_ne n0, exps_ne n3, exps_ne d2, exps_ne d3] with x a0 a3 b2 b3
  obtain ⟨-, a3⟩ := div_ne_zero_iff.1 a3
  obtain ⟨b1, b3⟩ := div_ne_zero_iff.1 b3
  have h1 := hK x
  have h2 : st (fun s => c * (μ.map (s + ·)).prod) (1 - x) = conj c * conj (μ.map (conj (1 - (x : ℂ)) + ·)).prod := map_mul _ _ _
  rw [h2] at h1
  rw [exps_left, mul_assoc (K * c * conj c), ← exps_right]
  generalize (m.map fun z => ((x : ℂ) - 1 + z) * (x - 2 + z)).prod = M at h1 ⊢
  generalize (μ.map ((x : ℂ) - 2 + ·)).prod = P at h1 ⊢
  generalize conj (μ.map (conj (1 - (x : ℂ)) + ·)).prod = P' at h1 ⊢
  field_simp
  linear_combination h1

def CompletedBy (μ : Multiset ℂ) (a : Sys ℚ) : Prop := ∃ β : Nat.Primes → Multiset ℂ, (∀ p, ∀ z ∈ β p, ‖z‖ = 1) ∧ Nonempty (Completion β μ) ∧
  ∀ᶠ p : Nat.Primes in cofinite, ∀ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → β p = a v

theorem eqn_off {μ} {S : Finset (Pl ℚ)} {a : Sys ℚ} (h : CompletedBy μ a) (ha : ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1) :
    ∃ H, Eqn μ H ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹) (H s) := by
  obtain ⟨β, hβ, hC, hev⟩ := h
  obtain ⟨e, he⟩ := rational_places_aux_one
  have hS : ∀ᶠ p in cofinite, e p ∉ S := e.injective.tendsto_cofinite.eventually S.eventually_cofinite_notMem
  obtain ⟨H, hE, hH⟩ := s_move β (fun p => if e p ∈ S then 0 else a (e p)) μ
    (fun p z hz => by
      rcases Multiset.mem_add.1 hz with hz | hz
      · exact (hβ p z hz).le
      · by_cases h : e p ∈ S
        · simp [h] at hz
        · exact (ha _ h z (by simpa [h] using hz)).le)
    ((hS.and hev).mono fun p ⟨h, h'⟩ => by
      rw [ite_eq_right h]
      exact h' _ ((((he p).2 p).1).2 dvd_rfl))
    (completionEulerProductEquation_holds β μ hC)
  refine ⟨H, hE, fun s hs => ?_⟩
  have key : HasProd (Set.mulIndicator {v | v ∉ S} fun v => (eulerFactorPolynomial (a v) (qs v s))⁻¹) (H s) := by
    rw [← e.hasProd_iff]
    convert hH s hs using 2 with p
    by_cases h : e p ∈ S
    · simp [h]
    · simp [h, eulerFactorPolynomial, qs, q, (he p).1, Multiset.prod_map_inv]
  exact hasProd_subtype_iff_mulIndicator.2 key

theorem exists_twist {f : Form ℚ} {S : Finset (Pl ℚ)} {a : Sys ℚ} {τ : ℚ →+* ℂ} {l : Multiset ℂ} (hf : Par f S a) (hu : ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1)
    (hl : HasInfinitesimalCharacter τ f.φ l) : ∃ (t : Form ℚ) (T : Finset (Pl ℚ)) (e : Pl ℚ → ℂ) (m : ℕ), 0 < m ∧ (∀ v ∉ T, e v ^ m = 1) ∧
      Par t T (fun v => (a v).map (· * e v)) ∧ ∀ μ, Half μ → CompletedBy μ (fun v => (a v).map (· * e v)) → Match l μ := by
  have : RankinSelbergDefinitions.AdeleTopologyProperties ℚ := s_Ra_adelesLocallyCompact ℚ
  obtain ⟨M, T, hM, hT⟩ := s_ArchimedeanModels_St_exT ℚ S
  have ha := fun v (hv : v ∉ T) => hf v fun h => hv (hT h)
  have hu' := fun v (hv : v ∉ T) => hu v fun h => hv (hT h)
  have vw := global_archimedean_vectors_aux_three ℚ f T a (fun _ => l) ha fun σ =>
    ⟨f, S.eventually_cofinite_notMem.mono fun v hv => ⟨a v, hf v hv, hf v hv⟩, Subsingleton.elim τ σ ▸ hl⟩
  obtain ⟨j₀, hj⟩ := s_CayleyRelation_St_rel ℚ M T a _ hM vw
  obtain ⟨J, ⟨χ, hχ⟩, hJ, -⟩ := deepCharacters_dch_holds M (max j₀ 2) hM.1 (le_max_right _ _)
  have rel := hj _ (le_max_left _ _) χ (hJ χ hχ)
  rw [Fintype.sum_subsingleton _ τ] at rel
  obtain ⟨N, b, χ', dp, hc, -⟩ := s_MatrixZetaIntegrals_St_T ℚ M _ T χ hM (lt_of_lt_of_le two_pos (le_max_right _ _)) (hJ χ hχ)
  obtain ⟨cu, sat⟩ := ideleClassCharacterIsCuspForm_holds ℚ χ' dp.ch
  let θ : Form ℚ := ⟨1, one_pos, _, cu⟩
  have hθ : ∀ v ∉ T, Sat v θ.φ {DeepCharacters.dc χ v} := fun v hv => sat v _ (hc v hv)
  have he : ∀ v ∉ T, ‖DeepCharacters.dc χ v‖ = 1 := fun v hv => by
    obtain ⟨η, -, -, h⟩ := (adelic_analysis_character_statement ℚ).1 θ
    simpa using (h v _ (hθ v hv)).2
  obtain ⟨t, -, ht, -⟩ := s_ExactTransfers_St_twI ℚ f θ rfl
  obtain ⟨m, hm, hχm⟩ := dirichlet (pow_ne_zero _ (by have := hM.1; omega)) χ
  refine ⟨t, T, DeepCharacters.dc χ, m, hm, fun v hv => hχm _ fun h => ?_, fun v hv => ht v _ _ (ha v hv) (hθ v hv), fun μ hμ hC => ?_⟩
  · have := he v hv
    rw [DeepCharacters.dc, h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨H, hE, hP⟩ := eqn_off (S := T) hC fun v hv z hz => by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, hu' v hv w hw, he v hv, one_mul]
  simp only [ConjugateEulerFactor.eul_twist] at hP
  refine match_of_rel hμ hE (rel H (st H) 1 hP fun s hs => ?_)
  have h := (hP (conj s) (by simpa using hs)).map (starRingEnd ℂ) continuous_conj
  unfold GammaMultiplicativity.LR GammaMultiplicativity.iv st
  convert h using 1
  funext u
  simp only [Function.comp_def, map_inv₀]
  rw [ConjugateEulerFactor.conj_eul _ _ _ (hu' u.1 u.2) (he u.1 u.2), ConjugateEulerFactor.conj_norm_cpow_neg_conj]

end GeneralLinearForms.Link.Artin
