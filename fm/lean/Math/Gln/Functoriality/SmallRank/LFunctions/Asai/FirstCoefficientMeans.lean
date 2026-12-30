import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.BiquadraticEulerPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CentralCharacter
section
open NumberField Filter Topology Polynomial
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.AsaiCoefficientMeans
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
variable {k k' : Fld} [NumberField k] [NumberField k']
def TwistedAsaiFactor (h : k ≤ k') (ρ : CF k') (c : AutomorphicTensorProduct.Pl k → ℂ) (v : AutomorphicTensorProduct.Pl k) : ℂ[X] := (CMBaseChange.asE h {ρ} v).comp (C (c v) * X)
theorem eval_twistedAsaiFactor (h : k ≤ k') (ρ : CF k') (c : AutomorphicTensorProduct.Pl k → ℂ) (v : AutomorphicTensorProduct.Pl k) (x : ℂ) :
    (TwistedAsaiFactor h ρ c v).eval x = (CMBaseChange.asE h {ρ} v).eval (c v * x) := by simp [TwistedAsaiFactor, eval_comp]
theorem tl {f : ℂ → ℂ} (hf : ContinuousAt f 1) : Tendsto (fun s : ℝ => f s) (𝓝[>] 1) (𝓝 (f 1)) := by
  have h1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa using this
  exact hf.tendsto.comp h1
variable {h : k ≤ k'} {ρ : CF k'} {c : AutomorphicTensorProduct.Pl k → ℂ} {S : Finset (AutomorphicTensorProduct.Pl k)} {n : ℕ}
theorem hasPlaceMean_asai_coeff_zero_of_no_pole (lg : LogEulerProductOrderEqMean) (hp : IsSummableNormSystem fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ)) (hg : ∀ v ∉ S, Gd n (TwistedAsaiFactor h ρ c v))
    (hL : AsL h ρ c S 1) : HasPlaceMean (fun v => -(TwistedAsaiFactor h ρ c v).coeff 1) 0 := by
  obtain ⟨f, x₀, df, nz, hf⟩ := hL
  have := (lg _ (fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ)) (TwistedAsaiFactor h ρ c) S n f (f 1) 0 x₀ hp hg df.differentiableOn
    (nz 1 (by simp)) (by simpa using tl df.continuous.continuousAt) (fun s hs => ?_)).1
  · simpa using this
  · obtain ⟨a, ha, e⟩ := hf s hs
    simp only [eval_twistedAsaiFactor]
    have : f s = a := by simpa using e
    rw [this]; exact ha
theorem hasPlaceMean_asai_coeff_order (lg : LogEulerProductOrderEqMean) (hp : IsSummableNormSystem fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ)) (hg : ∀ v ∉ S, Gd n (TwistedAsaiFactor h ρ c v)) (t : ℝ) (e : ℤ)
    (f : ℂ → ℂ) (x₀ : ℝ) (df : Differentiable ℂ f)
    (hf : ∀ z : ℂ, x₀ < z.re → ∃ a, HasProd (fun v : {v // v ∉ S} =>
      ((CMBaseChange.asE h {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹) a ∧ f z = (z - 1 - t * Complex.I) * a)
    (c₀ : ℂ) (h0 : c₀ ≠ 0) (ht : Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ e * (f s / (s - 1 - t * Complex.I))) (𝓝[>] 1) (𝓝 c₀)) :
    HasPlaceMean (fun v => -(TwistedAsaiFactor h ρ c v).coeff 1) e := by
  have nz : ∀ z : ℂ, 1 < z.re → z - 1 - t * Complex.I ≠ 0 := fun z hz e => by
    have := congrArg Complex.re e
    simp at this
    linarith
  refine (lg _ (fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ)) (TwistedAsaiFactor h ρ c) S n (fun z => f z / (z - 1 - t * Complex.I)) c₀ e (max x₀ 1) hp hg
    (df.differentiableOn.div (by fun_prop) fun z hz => nz z hz) h0 ht (fun s hs => ?_)).1
  obtain ⟨a, ha, e'⟩ := hf s (lt_of_le_of_lt (le_max_left _ _) hs)
  simp only [eval_twistedAsaiFactor]
  have : f s / (s - 1 - t * Complex.I) = a := by
    rw [e', mul_div_cancel_left₀ _ (nz s (lt_of_le_of_lt (le_max_right _ _) hs))]
  rw [this]; exact ha
theorem hasPlaceMean_asai_coeff_zero_of_shifted_pole (lg : LogEulerProductOrderEqMean) (hp : IsSummableNormSystem fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ)) (hg : ∀ v ∉ S, Gd n (TwistedAsaiFactor h ρ c v)) (t : ℝ) (t0 : t ≠ 0)
    (hL : AsL h ρ c S fun s => s - 1 - t * Complex.I) : HasPlaceMean (fun v => -(TwistedAsaiFactor h ρ c v).coeff 1) 0 := by
  obtain ⟨f, x₀, df, nz, hf⟩ := hL
  have d0 : (1 : ℂ) - 1 - t * Complex.I ≠ 0 := by
    simpa using t0
  have := hasPlaceMean_asai_coeff_order lg hp hg t 0 f x₀ df hf (f 1 / (1 - 1 - t * Complex.I)) (div_ne_zero (nz 1 (by simp)) d0) (by
    have := tl (f := fun z => f z / (z - 1 - t * Complex.I)) (df.continuous.continuousAt.div (by fun_prop) d0)
    simpa using this)
  simpa using this
theorem hasPlaceMean_asai_coeff_one_of_pole_at_one (lg : LogEulerProductOrderEqMean) (hp : IsSummableNormSystem fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ)) (hg : ∀ v ∉ S, Gd n (TwistedAsaiFactor h ρ c v))
    (hL : AsL h ρ c S fun s => s - 1 - (0 : ℝ) * Complex.I) : HasPlaceMean (fun v => -(TwistedAsaiFactor h ρ c v).coeff 1) 1 := by
  obtain ⟨f, x₀, df, nz, hf⟩ := hL
  have := hasPlaceMean_asai_coeff_order lg hp hg 0 1 f x₀ df hf (f 1) (nz 1 (by simp)) (by
    refine (tl df.continuous.continuousAt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : (s : ℂ) - 1 ≠ 0 := fun e => by
      have := congrArg Complex.re e
      simp at this
      have : (1 : ℝ) < s := hs
      linarith
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, zpow_one]
    field_simp)
  simpa using this
def AsaiRankBound (r : ℕ) : ℕ := r * r + (r + 2 * r.choose 2)
theorem fac {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C' : CycExt k k' 2 s σ η) (ρ' : CF k') (t : Multiset ℂ) {r : ℕ} (v : AutomorphicTensorProduct.Pl k)
    (g : CMBaseChange.IsSplitOrInertPlace C'.le σ v) (hu : η.Unr v) (ht : ∀ a ∈ t, ‖a‖ = 1) (hr : Multiset.card t = r)
    (hT : ∀ w, und C'.le w = v → satI {ρ'} w = t.map (· ^ fd C'.le w)) :
    (CyclicBaseChange.A.cx η v = 1 ∧ ∀ c : ℂ, ‖c‖ = 1 → Gd (AsaiRankBound r) ((CMBaseChange.asE C'.le {ρ'} v).comp (C c * X)) ∧
      -((CMBaseChange.asE C'.le {ρ'} v).comp (C c * X)).coeff 1 = c * t.sum ^ 2) ∨
    (CyclicBaseChange.A.cx η v = -1 ∧ ∀ c : ℂ, ‖c‖ = 1 → Gd (AsaiRankBound r) ((CMBaseChange.asE C'.le {ρ'} v).comp (C c * X)) ∧
      -((CMBaseChange.asE C'.le {ρ'} v).comp (C c * X)).coeff 1 = c * (t.map (· ^ 2)).sum) := by
  rw [CMBaseChange.asaiEuler_eq_asaiFactor_satake]
  rcases g with ⟨w₁, w₂, ne, e, f1, f2, t1, t2⟩ | ⟨w, e, f, -⟩
  · have m1 : w₁ ∈ ov C'.le v := by rw [e]; simp
    have m2 : w₂ ∈ ov C'.le v := by rw [e]; simp
    have u1 := BaseChangeAndInduction.mem_placesOver₆.1 m1
    have u2 := BaseChangeAndInduction.mem_placesOver₆.1 m2
    left
    rcases TotallyRealFunctoriality.sgn C' hu u1 with ⟨-, -, a⟩ | ⟨f', -, -⟩
    · refine ⟨a, fun c hc => ?_⟩
      have e1 : satI {ρ'} w₁ = t := by rw [hT _ u1, f1]; simp
      have e2 : satI {ρ'} w₂ = t := by rw [hT _ u2, f2]; simp
      rw [CMBaseChange.asaiFactor_split _ _ v ne e, e1, e2]
      refine ⟨goodEulerPoly_comp_unit_mul_X (gd_eulP_of_norm_eq_one _ (tens_norm t t ht ht) ?_) hc, ?_⟩
      · rw [tens_card, hr, AsaiRankBound]; omega
      · rw [comp_C_mul_X_coeff, eulerPoly_coeff_one, tens_sum]; ring
    · omega
  · have m1 : w ∈ ov C'.le v := by rw [e]; simp
    have u1 := BaseChangeAndInduction.mem_placesOver₆.1 m1
    right
    rcases TotallyRealFunctoriality.sgn C' hu u1 with ⟨f', -, -⟩ | ⟨-, -, a⟩
    · omega
    · refine ⟨a, fun c hc => ?_⟩
      have e1 : satI {ρ'} w = t.map (· ^ 2) := by rw [hT _ u1, f]
      rw [CMBaseChange.asaiFactor_of_unique_place _ _ v e, e1]
      refine ⟨goodEulerPoly_comp_unit_mul_X (goodEulerPoly_mono (gd_asP_of_norm_eq_one _ (fun a ha => ?_) (by rw [Multiset.card_map, hr])) (by rw [AsaiRankBound]; omega)) hc, ?_⟩
      · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
        simp [ht b hb]
      · rw [comp_C_mul_X_coeff, asaiPoly_coeff_one]; ring
end CyclicBaseChange.A.AsaiCoefficientMeans
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.AsaiCoefficientMeans
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
open CyclicBaseChange.A (cx IsConjugateSelfDualTwist₂ IsTwistedSelfDual AsL AsF Tm p2 Mean HasPlaceMean IsSummableNormSystem Bdd DirichletMeanRules₂ LogEulerProductOrderEqMean PlK)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem isobaricSatake_ofUnitaryCusp (π : UC k) (w : AutomorphicTensorProduct.Pl k) : satI {TotallyRealFunctoriality.ofUnitaryCusp π} w = sa π w := by
  exact Multiset.singleton_bind _ _
theorem unitarySatake_singleton (π : UC k) (w : AutomorphicTensorProduct.Pl k) : saI {π} w = sa π w := by simp [saI]
theorem norm_heckeUniformizerValue_eq_one {χ : Hecke k} (u : UH χ) (v : AutomorphicTensorProduct.Pl k) : ‖cx χ v‖ = 1 := by
  show ‖((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)‖ = 1
  rw [Hecke.loc_apply]; exact u _
theorem und_tau_eq_und (C' : CycExt k k' 2 s σ η) (w : AutomorphicTensorProduct.Pl k') : und C'.le (CMBaseChange.tau σ w) = und C'.le w := by
  have := BaseChangeAndInduction.UnitarityOfLifts.placeUnder_below_generator_pow C' 1 w
  rwa [pow_one] at this
theorem ev_tau (C' : CycExt k k' 2 s σ η) {p : AutomorphicTensorProduct.Pl k' → Prop} (hp : ∀ᶠ w in cofinite, p w) : ∀ᶠ w in cofinite, p (CMBaseChange.tau σ w) := by
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := C'.le) ((BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C'.le)).1 hp)] with w hw
  exact hw _ (BaseChangeAndInduction.mem_placesOver₆.2 (und_tau_eq_und C' w))
theorem fd_tau (C' : CycExt k k' 2 s σ η) {w : AutomorphicTensorProduct.Pl k'} (g : CMBaseChange.IsSplitOrInertPlace C'.le σ (und C'.le w)) :
    fd C'.le (CMBaseChange.tau σ w) = fd C'.le w := by
  have a : w ∈ ov C'.le (und C'.le w) := BaseChangeAndInduction.mem_placesOver₆.2 rfl
  have b : CMBaseChange.tau σ w ∈ ov C'.le (und C'.le w) := BaseChangeAndInduction.mem_placesOver₆.2 (und_tau_eq_und C' w)
  rcases g with ⟨w₁, w₂, ne, e, f1, f2, -, -⟩ | ⟨x, e, f, t⟩
  · rw [e, Finset.mem_insert, Finset.mem_singleton] at a b
    have fa : fd C'.le w = 1 := by rcases a with a | a <;> rw [a] <;> assumption
    have fb : fd C'.le (CMBaseChange.tau σ w) = 1 := by rcases b with b | b <;> rw [b] <;> assumption
    rw [fa, fb]
  · rw [e, Finset.mem_singleton] at a b
    rw [b, a]
theorem conjugateDual_iff (C' : CycExt k k' 2 s σ η) (ρ : UC k) (ρ' : UC k') (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hsa : ∀ᶠ w in cofinite, sa ρ' w = (sa ρ (und C'.le w)).map (· ^ fd C'.le w)) :
    IsConjugateSelfDualTwist₂ (fun _ => True) C'.le σ (TotallyRealFunctoriality.ofUnitaryCusp ρ') c 0 ↔ IsTwistedSelfDual ρ' (fun w => c (und C'.le w) ^ fd C'.le w) := by
  have E : ∀ᶠ w in cofinite, sa ρ' (CMBaseChange.tau σ w) = sa ρ' w := by
    filter_upwards [hsa, ev_tau C' hsa, BaseChangeAndInduction.eventually_placeUnder (h := C'.le) (CMBaseChange.eventually_goodPlace_quadratic AutomorphicTensorProduct.places C')] with w a b g
    rw [b, a, und_tau_eq_und C', fd_tau C' g]
  constructor
  · intro H
    filter_upwards [H, E] with w a b
    have := a trivial
    rw [isobaricSatake_ofUnitaryCusp, isobaricSatake_ofUnitaryCusp, b] at this
    simpa using this
  · intro H
    filter_upwards [H, E] with w a b _
    rw [isobaricSatake_ofUnitaryCusp, isobaricSatake_ofUnitaryCusp, b]
    simpa using a
theorem nb (t : Multiset ℂ) {r : ℕ} (ht : ∀ a ∈ t, ‖a‖ = 1) (hr : Multiset.card t = r) {c : ℂ} (hc : ‖c‖ = 1) :
    ‖c * t.sum ^ 2‖ ≤ (r : ℝ) * r + r ∧ ‖c * (t.map (· ^ 2)).sum‖ ≤ (r : ℝ) * r + r := by
  have a := norm_multiset_sum_le_card₂ t ht
  have b := norm_multiset_sum_le_card₂ (t.map (· ^ 2)) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    simp [ht y hy]
  rw [Multiset.card_map] at b
  rw [hr] at a b
  have r0 : (0 : ℝ) ≤ r := by positivity
  rw [norm_mul, norm_mul, hc, one_mul, one_mul, norm_pow]
  constructor
  · nlinarith [norm_nonneg t.sum]
  · nlinarith
theorem ev_notin (S : Finset (AutomorphicTensorProduct.Pl k)) : ∀ᶠ v in cofinite, v ∉ S :=
  Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => by simpa using hv)
theorem mean_dichotomy_isConjugateSelfDualTwist (lg : LogEulerProductOrderEqMean) (mb : DirichletMeanRules₂) (pk : PlK) (hF : AsF) [IsCMField k] (ρ : UC k) (χ : Hecke k) (tm : Tm {ρ}) (uχ : UH χ)
    (C' : CycExt k k' 2 s σ η) (ρ' : UC k')
    (hsa : ∀ᶠ w in cofinite, sa ρ' w = (sa ρ (und C'.le w)).map (· ^ fd C'.le w)) :
    ∃ m : ℤ, HasPlaceMean (fun v => p2 {ρ} v * cx χ v * (1 + -cx η v)) m ∧
      (IsConjugateSelfDualTwist₂ (fun _ => True) C'.le σ (TotallyRealFunctoriality.ofUnitaryCusp ρ') (cx χ) 0 → m = 1 ∨ m = -1) ∧
      (¬ IsConjugateSelfDualTwist₂ (fun _ => True) C'.le σ (TotallyRealFunctoriality.ofUnitaryCusp ρ') (cx χ) 0 → m = 0) := by
  have hp := (pk k).1
  obtain ⟨sphE, cardP⟩ := (pk k).2.2 ρ
  obtain ⟨-, m2, m3, -⟩ := mb _ _ hp
  obtain ⟨m1, -⟩ := mb _ _ hp
  set r := ρ.1.1 with hrdef
  let Gq : AutomorphicTensorProduct.Pl k → Prop := fun v => η.Unr v ∧ CMBaseChange.IsSplitOrInertPlace C'.le σ v ∧ (∀ a ∈ sa ρ v, ‖a‖ = 1) ∧ Multiset.card (sa ρ v) = r ∧
    ∀ w, und C'.le w = v → sa ρ' w = (sa ρ v).map (· ^ fd C'.le w)
  have hG : ∀ᶠ v in cofinite, Gq v := by
    filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae η, CMBaseChange.eventually_goodPlace_quadratic AutomorphicTensorProduct.places C', tm, sphE, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C'.le)).1 hsa] with v a b c d e
    refine ⟨a, b, fun x hx => c x (by rwa [unitarySatake_singleton]), (cardP v d).2.1, fun w hw => ?_⟩
    have := e w (BaseChangeAndInduction.mem_placesOver₆.2 hw)
    rwa [hw] at this
  obtain ⟨S₀, hS⟩ := hF k k' s σ η C' ‹_› (TotallyRealFunctoriality.ofUnitaryCusp ρ') χ ρ'.2.2 uχ
  let S : Finset (AutomorphicTensorProduct.Pl k) := S₀ ∪ (Filter.eventually_cofinite.1 hG).toFinset
  have hSG : ∀ v ∉ S, Gq v := fun v hv => by
    by_contra c
    exact hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 c))
  have sub : S ⊇ S₀ := Finset.subset_union_left
  have F : ∀ v ∉ S, (cx η v = 1 ∧ ∀ c : ℂ, ‖c‖ = 1 → Gd (AsaiRankBound r) ((CMBaseChange.asE C'.le {TotallyRealFunctoriality.ofUnitaryCusp ρ'} v).comp (C c * X)) ∧
      -((CMBaseChange.asE C'.le {TotallyRealFunctoriality.ofUnitaryCusp ρ'} v).comp (C c * X)).coeff 1 = c * (sa ρ v).sum ^ 2) ∨
    (cx η v = -1 ∧ ∀ c : ℂ, ‖c‖ = 1 → Gd (AsaiRankBound r) ((CMBaseChange.asE C'.le {TotallyRealFunctoriality.ofUnitaryCusp ρ'} v).comp (C c * X)) ∧
      -((CMBaseChange.asE C'.le {TotallyRealFunctoriality.ofUnitaryCusp ρ'} v).comp (C c * X)).coeff 1 = c * ((sa ρ v).map (· ^ 2)).sum) := fun v hv => by
    obtain ⟨a, b, c, d, e⟩ := hSG v hv
    exact fac C' (TotallyRealFunctoriality.ofUnitaryCusp ρ') (sa ρ v) v b a c d fun w hw => by rw [isobaricSatake_ofUnitaryCusp]; exact e w hw
  have n1 : ∀ v, ‖cx χ v‖ = 1 := norm_heckeUniformizerValue_eq_one uχ
  have n2 : ∀ v ∉ S, ‖cx χ v * cx η v‖ = 1 := fun v hv => by
    rcases F v hv with ⟨a, -⟩ | ⟨a, -⟩ <;> simp [a, n1 v]
  have g1 : ∀ v ∉ S, Gd (AsaiRankBound r) (TwistedAsaiFactor C'.le (TotallyRealFunctoriality.ofUnitaryCusp ρ') (cx χ) v) := fun v hv => by
    rcases F v hv with ⟨-, a⟩ | ⟨-, a⟩ <;> exact (a _ (n1 v)).1
  have g2 : ∀ v ∉ S, Gd (AsaiRankBound r) (TwistedAsaiFactor C'.le (TotallyRealFunctoriality.ofUnitaryCusp ρ') (fun v => cx χ v * cx η v) v) := fun v hv => by
    rcases F v hv with ⟨-, a⟩ | ⟨-, a⟩ <;> exact (a _ (n2 v hv)).1
  let a₁ : AutomorphicTensorProduct.Pl k → ℂ := fun v => -(TwistedAsaiFactor C'.le (TotallyRealFunctoriality.ofUnitaryCusp ρ') (cx χ) v).coeff 1
  let a₂ : AutomorphicTensorProduct.Pl k → ℂ := fun v => -(TwistedAsaiFactor C'.le (TotallyRealFunctoriality.ofUnitaryCusp ρ') (fun v => cx χ v * cx η v) v).coeff 1
  have D : ∀ v ∉ S, a₁ v + -1 * a₂ v = p2 {ρ} v * cx χ v * (1 + -cx η v) ∧ ‖a₁ v‖ ≤ (r : ℝ) * r + r ∧ ‖a₂ v‖ ≤ (r : ℝ) * r + r := fun v hv => by
    obtain ⟨-, -, c, d, -⟩ := hSG v hv
    have e2 : p2 {ρ} v = ((sa ρ v).map (· ^ 2)).sum := by rw [p2, unitarySatake_singleton]
    have e1 : a₁ v = -((CMBaseChange.asE C'.le {TotallyRealFunctoriality.ofUnitaryCusp ρ'} v).comp (C (cx χ v) * X)).coeff 1 := rfl
    have e3 : a₂ v = -((CMBaseChange.asE C'.le {TotallyRealFunctoriality.ofUnitaryCusp ρ'} v).comp (C (cx χ v * cx η v) * X)).coeff 1 := rfl
    rcases F v hv with ⟨h, a⟩ | ⟨h, a⟩
    · rw [e1, e3, (a _ (n1 v)).2, (a _ (n2 v hv)).2, e2, h]
      refine ⟨by ring, (nb _ c d (n1 v)).1, (nb _ c d (by simpa [h] using n1 v)).1⟩
    · rw [e1, e3, (a _ (n1 v)).2, (a _ (n2 v hv)).2, e2, h]
      refine ⟨by ring, (nb _ c d (n1 v)).2, (nb _ c d (by simpa [h] using n1 v)).2⟩
  have b1 : Bdd a₁ := ⟨_, (ev_notin S).mono fun v hv => (D v hv).2.1⟩
  have b2 : Bdd fun v => -1 * a₂ v := ⟨(r : ℝ) * r + r, (ev_notin S).mono fun v hv => by
    simpa using (D v hv).2.2⟩
  have two : ∀ x y : ℤ, HasPlaceMean a₁ x → HasPlaceMean a₂ y → HasPlaceMean (fun v => p2 {ρ} v * cx χ v * (1 + -cx η v)) ((x - y : ℤ) : ℂ) := fun x y hx hy => by
    have := m1 _ _ _ ((ev_notin S).mono fun v hv => (D v hv).1) (m2 _ _ _ _ b1 b2 hx (m3 _ _ (-1) hy))
    have e : ((x - y : ℤ) : ℂ) = (x : ℂ) + -1 * (y : ℂ) := by push_cast; ring
    rw [e]; exact this
  by_cases h0 : IsConjugateSelfDualTwist₂ (fun _ => True) C'.le σ (TotallyRealFunctoriality.ofUnitaryCusp ρ') (cx χ) 0
  · rcases (hS S sub).2 0 h0 with ⟨l1, l2⟩ | ⟨l1, l2⟩
    · exact ⟨1 - 0, two 1 0 (by simpa using hasPlaceMean_asai_coeff_one_of_pole_at_one lg hp g1 l1) (by simpa using hasPlaceMean_asai_coeff_zero_of_no_pole lg hp g2 l2), fun _ => by simp, fun c => absurd h0 c⟩
    · exact ⟨0 - 1, two 0 1 (by simpa using hasPlaceMean_asai_coeff_zero_of_no_pole lg hp g1 l1) (by simpa using hasPlaceMean_asai_coeff_one_of_pole_at_one lg hp g2 l2), fun _ => by simp, fun c => absurd h0 c⟩
  · have M : HasPlaceMean a₁ ((0 : ℤ) : ℂ) ∧ HasPlaceMean a₂ ((0 : ℤ) : ℂ) := by
      by_cases ht : ∀ t, ¬ IsConjugateSelfDualTwist₂ (fun _ => True) C'.le σ (TotallyRealFunctoriality.ofUnitaryCusp ρ') (cx χ) t
      · obtain ⟨l1, l2⟩ := (hS S sub).1 ht
        exact ⟨by simpa using hasPlaceMean_asai_coeff_zero_of_no_pole lg hp g1 l1, by simpa using hasPlaceMean_asai_coeff_zero_of_no_pole lg hp g2 l2⟩
      · simp only [not_forall, not_not] at ht
        obtain ⟨t, ht⟩ := ht
        have t0 : t ≠ 0 := fun e => h0 (e ▸ ht)
        rcases (hS S sub).2 t ht with ⟨l1, l2⟩ | ⟨l1, l2⟩
        · exact ⟨by simpa using hasPlaceMean_asai_coeff_zero_of_shifted_pole lg hp g1 t t0 l1, by simpa using hasPlaceMean_asai_coeff_zero_of_no_pole lg hp g2 l2⟩
        · exact ⟨by simpa using hasPlaceMean_asai_coeff_zero_of_no_pole lg hp g1 l1, by simpa using hasPlaceMean_asai_coeff_zero_of_shifted_pole lg hp g2 t t0 l2⟩
    exact ⟨0 - 0, two 0 0 M.1 M.2, fun c => absurd c h0, fun _ => by simp⟩
end CyclicBaseChange.A.AsaiCoefficientMeans
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.AsaiCoefficientMeans
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
open CyclicBaseChange.A (cx IsConjugateSelfDualTwist₂ IsTwistedSelfDual AsL AsF Tm p2 Mean HasPlaceMean IsSummableNormSystem Bdd DirichletMeanRules₂ LogEulerProductOrderEqMean PlK Bes BCq FSk FrobeniusSchurSign FrobeniusSchurCM)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem exists_mean_sign_of_twisted_means (hB : Bes) {ι : Type} (q : ι → ℝ) (g : ι → ℂ) (ψ : ℕ → ι → ℂ) (hq : IsSummableNormSystem q) (hb : Bdd g)
    (h1 : Mean q (fun _ => 1) 1) (hψ : ∀ i, Bdd (ψ i)) (ho : ∀ i j, Mean q (fun v => ψ i v * conj (ψ j v)) (if i = j then 1 else 0))
    (P : Prop) (m : ℕ → ℤ) (hm : ∀ i, Mean q (fun v => g v * (1 + ψ i v)) (m i) ∧ (P → m i = 1 ∨ m i = -1) ∧ (¬ P → m i = 0)) :
    ∃ ε : ℤ, Mean q g ε ∧ (P → ε = 1 ∨ ε = -1) ∧ (¬ P → ε = 0) := by
  by_cases hP : P
  · obtain ⟨x, hx, hmx⟩ := hB ι q g ψ (fun i => (m i : ℂ)) {1, -1} hq hb h1 hψ ho fun i =>
      ⟨by rcases (hm i).2.1 hP with e | e <;> simp [e], (hm i).1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨1, by simpa using hmx, fun _ => by simp, fun c => absurd hP c⟩
    · exact ⟨-1, by simpa using hmx, fun _ => by simp, fun c => absurd hP c⟩
  · obtain ⟨x, hx, hmx⟩ := hB ι q g ψ (fun i => (m i : ℂ)) {0} hq hb h1 hψ ho fun i =>
      ⟨by simp [(hm i).2.2 hP], (hm i).1⟩
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨0, by simpa using hmx, fun c => absurd c hP, fun _ => rfl⟩
theorem bdd_g (ρ : UC k) (pk : PlK) (χ : Hecke k) (tm : Tm {ρ}) (uχ : UH χ) : Bdd fun v => p2 {ρ} v * cx χ v := by
  obtain ⟨sphE, cardP⟩ := (pk k).2.2 ρ
  refine ⟨(ρ.1.1 : ℝ) * ρ.1.1 + ρ.1.1, ?_⟩
  filter_upwards [tm, sphE] with v a b
  have := (nb (sa ρ v) (fun x hx => a x (by rwa [unitarySatake_singleton])) (cardP v b).2.1 (norm_heckeUniformizerValue_eq_one uχ v)).2
  rw [p2, unitarySatake_singleton, mul_comm]
  exact this
theorem bounded_heckeUniformizerValue {χ : Hecke k} (u : UH χ) : Bdd (cx χ) := ⟨1, .of_forall fun v => (norm_heckeUniformizerValue_eq_one u v).le⟩
theorem tempered_of_sa_eq_map_pow {h : k ≤ k'} (ρ : UC k) (ρ' : UC k') (tm : Tm {ρ})
    (hsa : ∀ᶠ w in cofinite, sa ρ' w = (sa ρ (und h w)).map (· ^ fd h w)) : Tm {ρ'} := by
  filter_upwards [hsa, BaseChangeAndInduction.eventually_placeUnder (h := h) tm] with w a b x hx
  rw [unitarySatake_singleton, a] at hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  rw [norm_pow, b y (by rwa [unitarySatake_singleton]), one_pow]
theorem sd_congr (ρ : UC k) {c c' : AutomorphicTensorProduct.Pl k → ℂ} (h : ∀ᶠ w in cofinite, c w = c' w) : IsTwistedSelfDual ρ c ↔ IsTwistedSelfDual ρ c' := by
  constructor <;> intro H <;> filter_upwards [H, h] with w a b
  · rw [← b]; exact a
  · rw [b]; exact a
theorem eventually_cx_nmH (C' : CycExt k k' 2 s σ η) (χ : Hecke k) :
    ∀ᶠ w in cofinite, cx (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C'.le χ) w = cx χ (und C'.le w) ^ fd C'.le w := by
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := C'.le) (LocalCoefficients.BaseChangeRankOne.unr_ae χ)] with w u
  exact (TotallyRealFunctoriality.heckeCharCompNorm_unramified_and_value C' χ rfl u).2
theorem down (mb : DirichletMeanRules₂) (pk : PlK) (C' : CycExt k k' 2 s σ η) (ρ : UC k) (ρ' : UC k') (χ : Hecke k) (uχ : UH χ) (tm : Tm {ρ})
    (hsa : ∀ᶠ w in cofinite, sa ρ' w = (sa ρ (und C'.le w)).map (· ^ fd C'.le w)) (m : ℂ)
    (H : HasPlaceMean (k := k') (fun w => p2 {ρ'} w * cx (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C'.le χ) w) m) :
    HasPlaceMean (fun v => p2 {ρ} v * cx χ v * (1 + cx η v)) m := by
  have hp := (pk k).1
  have hp' := (pk k').1
  obtain ⟨m1, -⟩ := mb _ _ hp
  have uN : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C'.le χ) := fun a => uχ _
  have m8 := (mb _ _ hp).2.2.2.2.2.2.2 (AutomorphicTensorProduct.Pl k') (fun w => (SymplecticTransfer.qv w : ℝ)) (und C'.le)
    (fun w => p2 {ρ'} w * cx (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C'.le χ) w) 2 m hp' (bdd_g ρ' pk _ (tempered_of_sa_eq_map_pow (h := C'.le) ρ ρ' tm hsa) uN)
    (fun w => by
      have e := BaseChangeAndInduction.UnitarityOfLifts.residueCard_eq_pow_inertiaDeg₂ C'.le w
      have g1 := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ (und C'.le w)
      have g2 := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ w
      rcases Nat.lt_or_ge (fd C'.le w) 2 with h | h
      · left
        have f1 : fd C'.le w = 1 := by
          by_contra c
          have f0 : fd C'.le w = 0 := by omega
          rw [f0, pow_zero] at e
          linarith
        rw [e, f1, pow_one]
      · right
        rw [e]
        exact pow_le_pow_right₀ g1.le h)
    (fun v => by
      rw [BaseChangeAndInduction.setOf_placeUnder_eq_placesOver₂]
      refine ⟨Finset.finite_toSet _, ?_⟩
      rw [Set.ncard_coe_finset]
      by_cases sp : SplitIn C'.le v
      · rw [BaseChangeAndInduction.CompositumBaseChange.card_placesOver_of_split AutomorphicTensorProduct.places C' Nat.prime_two sp]
      · obtain ⟨w', hw'⟩ := (AutomorphicTensorProduct.places k k' 2 s σ η C' Nat.prime_two v).2.2.1.1 sp
        rw [hw']; simp)
  refine m1 _ _ _ ?_ (m8.1 H)
  filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae η, LocalCoefficients.BaseChangeRankOne.unr_ae χ, CMBaseChange.eventually_goodPlace_quadratic AutomorphicTensorProduct.places C', (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C'.le)).1 hsa] with v u1 u2 g e
  have hval : ∀ w, und C'.le w = v → fd C'.le w = 1 → p2 {ρ'} w * cx (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C'.le χ) w = p2 {ρ} v * cx χ v := fun w hw hf => by
    have e1 : sa ρ' w = sa ρ v := by
      have := e w (BaseChangeAndInduction.mem_placesOver₆.2 hw)
      rw [hw, hf] at this
      simpa using this
    have e2 : cx (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C'.le χ) w = cx χ v := by
      have := (TotallyRealFunctoriality.heckeCharCompNorm_unramified_and_value C' χ hw u2).2
      rw [hf, pow_one] at this
      exact this
    rw [e2, p2, p2, unitarySatake_singleton, unitarySatake_singleton, e1]
  rcases g with ⟨w₁, w₂, ne, e', f1, f2, -, -⟩ | ⟨x, e', f, -⟩
  · have a1 : und C'.le w₁ = v := BaseChangeAndInduction.mem_placesOver₆.1 (by rw [e']; simp)
    have a2 : und C'.le w₂ = v := BaseChangeAndInduction.mem_placesOver₆.1 (by rw [e']; simp)
    have hη : cx η v = 1 := by
      rcases TotallyRealFunctoriality.sgn C' u1 a1 with ⟨-, -, a⟩ | ⟨f', -, -⟩
      · exact a
      · omega
    have hq : ∀ w, und C'.le w = v → fd C'.le w = 1 → (SymplecticTransfer.qv w : ℝ) = SymplecticTransfer.qv v := fun w hw hf => by
      rw [BaseChangeAndInduction.UnitarityOfLifts.residueCard_eq_pow_inertiaDeg₂ C'.le w, hw, hf, pow_one]
    have hset : {w | und C'.le w = v ∧ (SymplecticTransfer.qv w : ℝ) = SymplecticTransfer.qv v} = {w₁, w₂} := by
      ext w
      constructor
      · rintro ⟨a, -⟩
        have := BaseChangeAndInduction.mem_placesOver₆.2 a
        rw [e'] at this
        simpa using this
      · rintro (rfl | rfl)
        · exact ⟨a1, hq _ a1 f1⟩
        · exact ⟨a2, hq _ a2 f2⟩
    change (∑ᶠ w ∈ {w | und C'.le w = v ∧ (SymplecticTransfer.qv w : ℝ) = SymplecticTransfer.qv v}, p2 {ρ'} w * cx (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C'.le χ) w) = _
    rw [hset, finsum_mem_pair ne, hval _ a1 f1, hval _ a2 f2, hη]
    ring
  · have a1 : und C'.le x = v := BaseChangeAndInduction.mem_placesOver₆.1 (by rw [e']; simp)
    have hη : cx η v = -1 := by
      rcases TotallyRealFunctoriality.sgn C' u1 a1 with ⟨f', -, -⟩ | ⟨-, -, a⟩
      · omega
      · exact a
    have hset : {w | und C'.le w = v ∧ (SymplecticTransfer.qv w : ℝ) = SymplecticTransfer.qv v} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun w hw => ?_
      obtain ⟨a, b⟩ := hw
      have c := BaseChangeAndInduction.mem_placesOver₆.2 a
      rw [e', Finset.mem_singleton] at c
      subst c
      have g1 := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v
      rw [BaseChangeAndInduction.UnitarityOfLifts.residueCard_eq_pow_inertiaDeg₂ C'.le w, a, f] at b
      nlinarith
    change (∑ᶠ w ∈ {w | und C'.le w = v ∧ (SymplecticTransfer.qv w : ℝ) = SymplecticTransfer.qv v}, p2 {ρ'} w * cx (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C'.le χ) w) = _
    rw [hset, finsum_mem_empty, hη]
    ring
end CyclicBaseChange.A.AsaiCoefficientMeans
namespace CyclicBaseChange.A
open AsaiCoefficientMeans
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
theorem frobeniusSchurCM_of (hF : AsF) (hB : BCq) (lg : LogEulerProductOrderEqMean) (mb : DirichletMeanRules₂) (bs : Bes) (pk : PlK) : FrobeniusSchurCM := fun k _ _ ρ χ tm uχ => by
  obtain ⟨Q, ρ', ho, hi⟩ := hB k (Or.inr ‹_›) ρ χ tm uχ
  have : ∀ i, ∃ m : ℤ, HasPlaceMean (fun v => p2 {ρ} v * cx χ v * (1 + -cx (Q i).χ₁ v)) m ∧
      (IsTwistedSelfDual ρ (cx χ) → m = 1 ∨ m = -1) ∧ (¬ IsTwistedSelfDual ρ (cx χ) → m = 0) := fun i => by
    obtain ⟨m, a, b, c⟩ := mean_dichotomy_isConjugateSelfDualTwist lg mb pk hF ρ χ tm uχ (Q i).C₁ (ρ' i) (hi i).1
    have e := (conjugateDual_iff (Q i).C₁ ρ (ρ' i) (cx χ) (hi i).1).trans (hi i).2
    exact ⟨m, a, fun h => b (e.2 h), fun h => c (mt e.1 h)⟩
  choose m hm using this
  exact exists_mean_sign_of_twisted_means bs _ _ (fun i v => -cx (Q i).χ₁ v) (pk k).1 (bdd_g ρ pk χ tm uχ) (pk k).2.1
    (fun i => by
      obtain ⟨C, hC⟩ := bounded_heckeUniformizerValue (TotallyRealFunctoriality.InductionCentralCharacter.quadraticChar_unitary (Q i).C₁)
      exact ⟨C, hC.mono fun v h => by simpa using h⟩)
    (fun i j => by simpa using ho i j) _ m hm
theorem fS (fc : FrobeniusSchurCM) (hB : BCq) (mb : DirichletMeanRules₂) (bs : Bes) (pk : PlK) : FrobeniusSchurSign := fun k _ hk => by
  rcases hk with hk | hk
  · intro ρ χ tm uχ
    obtain ⟨Q, ρ', ho, hi⟩ := hB k (Or.inl hk) ρ χ tm uχ
    have : ∀ i, ∃ m : ℤ, HasPlaceMean (fun v => p2 {ρ} v * cx χ v * (1 + cx (Q i).χ₁ v)) m ∧
        (IsTwistedSelfDual ρ (cx χ) → m = 1 ∨ m = -1) ∧ (¬ IsTwistedSelfDual ρ (cx χ) → m = 0) := fun i => by
      have uN : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (Q i).C₁.le χ) := fun a => uχ _
      obtain ⟨ε, a, b, c⟩ := fc (Q i).E (ρ' i) (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (Q i).C₁.le χ) (tempered_of_sa_eq_map_pow (h := (Q i).C₁.le) ρ (ρ' i) tm (hi i).1) uN
      have e := (sd_congr (ρ' i) (eventually_cx_nmH (Q i).C₁ χ)).trans (hi i).2
      exact ⟨ε, down mb pk (Q i).C₁ ρ (ρ' i) χ uχ tm (hi i).1 _ a, fun h => b (e.2 h), fun h => c (mt e.1 h)⟩
    choose m hm using this
    exact exists_mean_sign_of_twisted_means bs _ _ (fun i v => cx (Q i).χ₁ v) (pk k).1 (bdd_g ρ pk χ tm uχ) (pk k).2.1
      (fun i => bounded_heckeUniformizerValue (TotallyRealFunctoriality.InductionCentralCharacter.quadraticChar_unitary (Q i).C₁)) ho _ m hm
  · have := hk
    exact fc k
end CyclicBaseChange.A
end
end
