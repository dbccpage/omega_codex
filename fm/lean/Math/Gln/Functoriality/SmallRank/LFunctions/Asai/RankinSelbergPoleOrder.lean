import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.EulerProductComparison
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.WeightsAndPlaces
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.EulerProductHolomorphy
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A
namespace TemperedFormProduct
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
open ArtinSatoTate (sa saI pr PlaceNorm₂)
theorem eul_eq {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (x : ℂ) :
    RankinSelbergTheory.eul α β x = ((AutomorphicTensorProduct.tens (ms α) (ms β)).map fun a => 1 - a * x).prod := by
  simp only [RankinSelbergTheory.eul, AutomorphicTensorProduct.tens, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp_def]
  rfl
theorem q_eq {k : Fld} [NumberField k] (v : AutomorphicTensorProduct.Pl k) : ((SymplecticTransfer.qv v : ℝ) : ℂ) = (PlaceNorm₂ v : ℂ) := by
  simp [SymplecticTransfer.qv, PlaceNorm₂]
theorem lim_off {f L : ℂ → ℂ} {t : ℝ} (df : Differentiable ℂ f) (ht : t ≠ 0)
    (e : ∀ s : ℂ, 1 < s.re → f s = (s - 1 - t * Complex.I) * L s) :
    Tendsto (fun s : ℝ => L s) (𝓝[>] 1) (𝓝 (f 1 / (-(t * Complex.I)))) := by
  have h0 : (-(t * Complex.I) : ℂ) ≠ 0 := by simp [ht]
  have c : ContinuousAt (fun s : ℝ => f s / ((s : ℂ) - 1 - t * Complex.I)) 1 := by
    refine ContinuousAt.div ?_ (by fun_prop) (by simpa using h0)
    exact (df.continuous.comp Complex.continuous_ofReal).continuousAt
  have c' : Tendsto (fun s : ℝ => f s / ((s : ℂ) - 1 - t * Complex.I)) (𝓝[>] 1) (𝓝 (f 1 / (-(t * Complex.I)))) := by
    have := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa using this
  refine c'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (1 : ℝ) < s := hs
  have n0 : (s : ℂ) - 1 - t * Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [e s (by simpa using hs'), mul_div_cancel_left₀ _ n0]
theorem lim_on {f L : ℂ → ℂ} (df : Differentiable ℂ f)
    (e : ∀ s : ℂ, 1 < s.re → f s = (s - 1 - ((0 : ℝ) : ℂ) * Complex.I) * L s) :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ 1 * L s) (𝓝[>] 1) (𝓝 (f 1)) := by
  have c : Tendsto (fun s : ℝ => f s) (𝓝[>] 1) (𝓝 (f 1)) := by
    have := ((df.continuous.comp Complex.continuous_ofReal).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa [Function.comp_def] using this
  refine c.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (1 : ℝ) < s := hs
  rw [e s (by simpa using hs')]
  simp
theorem lim_reg {L : ℂ → ℂ} (dL : Differentiable ℂ L) :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ 0 * L s) (𝓝[>] 1) (𝓝 (L 1)) := by
  have := ((dL.continuous.comp Complex.continuous_ofReal).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  simpa [Function.comp_def] using this
theorem data {k : Fld} [NumberField k] {n m : ℕ} (a : Cusp k (Fin n)) (b : Cusp k (Fin m)) (hm : 0 < m) (hb : b.Unitary) :
    ∃ (S₀ : Finset (AutomorphicTensorProduct.Pl k)) (α : AutomorphicTensorProduct.Pl k → Fin n → ℂ) (β : AutomorphicTensorProduct.Pl k → Fin m → ℂ), RankinSelbergTheory.Sat a S₀ α ∧ RankinSelbergTheory.Sat b.dual S₀ β ∧
      ∀ v ∉ S₀, AutomorphicTensorProduct.sat (a.loc v) = ms (α v) ∧ (AutomorphicTensorProduct.sat (b.loc v)).map (·⁻¹) = ms (β v) := by
  obtain ⟨S1, α, h1⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat a
  obtain ⟨S2, β₀, h2⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat b
  obtain ⟨S3, β, h3⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat b.dual
  refine ⟨S1 ∪ S2 ∪ S3, α, β, RankinSelbergTheory.GammaVerticalStrips.sat_mono h1 (by intro x; simp; tauto), RankinSelbergTheory.GammaVerticalStrips.sat_mono h3 (by intro x; simp; tauto),
    fun v hv => ?_⟩
  simp only [Finset.mem_union, not_or] at hv
  refine ⟨AutomorphicTensorProduct.sat_of_hecke (h1 v hv.1.1), ?_⟩
  rw [← (BaseChangeAndInduction.UnitarityOfLifts.sat_dual AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds b hm hb v (h2 v hv.1.2).1).2]
  exact AutomorphicTensorProduct.sat_of_hecke (h3 v hv.2)
theorem heq_of_dual_twist_zero {k : Fld} [NumberField k] {n m : ℕ} {a : Cusp k (Fin n)} {b : Cusp k (Fin m)}
    (h : RankinSelbergTheory.Du a b.dual 0) : HEq a b ∧ n = m := by
  obtain ⟨rfl, e⟩ := h
  simp only [Complex.ofReal_zero, zero_mul, RankinSelbergTheory.GammaVerticalStrips.tw_zero] at e
  have : a = b := by rw [← a.dual_dual, ← b.dual_dual, e]
  exact ⟨heq_of_eq this, rfl⟩
theorem prod_conv {k : Fld} [NumberField k] {n m : ℕ} {a : Cusp k (Fin n)} {b : Cusp k (Fin m)} {S : Finset (AutomorphicTensorProduct.Pl k)}
    {α : AutomorphicTensorProduct.Pl k → Fin n → ℂ} {β : AutomorphicTensorProduct.Pl k → Fin m → ℂ} {L : ℂ → ℂ}
    (H : ∀ v ∉ S, AutomorphicTensorProduct.sat (a.loc v) = ms (α v) ∧ (AutomorphicTensorProduct.sat (b.loc v)).map (·⁻¹) = ms (β v))
    (h : RankinSelbergTheory.IsPartialRankinSelbergL S α β L) (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v : {v // v ∉ S} => ((AutomorphicTensorProduct.tens (AutomorphicTensorProduct.sat (a.loc v)) ((AutomorphicTensorProduct.sat (b.loc v)).map (·⁻¹))).map
      fun x => 1 - x * (PlaceNorm₂ v.1 : ℂ) ^ (-s)).prod⁻¹) (L s) := by
  convert h s hs using 2 with v
  rw [eul_eq, q_eq, (H v.1 v.2).1, (H v.1 v.2).2]

theorem dL {f L : ℂ → ℂ} {t : ℝ} (df : Differentiable ℂ f) (e : ∀ s : ℂ, 1 < s.re → f s = (s - 1 - t * Complex.I) * L s) :
    DifferentiableOn ℂ L {s | 1 < s.re} := by
  have n0 : ∀ s ∈ {s : ℂ | 1 < s.re}, s - 1 - t * Complex.I ≠ 0 := fun s hs h => by
    have hs' : 1 < s.re := hs
    have := congrArg Complex.re h
    simp at this
    linarith
  refine DifferentiableOn.congr (f := fun s => f s / (s - 1 - t * Complex.I)) ?_ ?_
  · exact df.differentiableOn.div (by fun_prop) n0
  · intro s hs
    show L s = _
    rw [e s hs, mul_div_cancel_left₀ _ (n0 s hs)]
theorem rankinSelberg_pole_order_at_one (k : Fld) [NumberField k] (A B : UC k) : ∀ᶠ S : Finset (AutomorphicTensorProduct.Pl k) in atTop, ∃ (L : ℂ → ℂ) (c : ℂ),
    DifferentiableOn ℂ L {s | 1 < s.re} ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} =>
      ((AutomorphicTensorProduct.tens (sa A v) ((sa B v).map (·⁻¹))).map fun a => 1 - a * (PlaceNorm₂ v.1 : ℂ) ^ (-s)).prod⁻¹) (L s)) ∧ c ≠ 0 ∧
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ (if A = B then 1 else 0) * L s) (𝓝[>] 1) (𝓝 c) := by
  obtain ⟨⟨n, a⟩, hn, ha⟩ := A
  obtain ⟨⟨m, b⟩, hm, hb⟩ := B
  replace hn : 0 < n := hn
  replace hm : 0 < m := hm
  obtain ⟨S₀, α, β, h1, h2, H⟩ := data a b hm hb
  filter_upwards [eventually_ge_atTop S₀] with S hS
  have s1 := RankinSelbergTheory.GammaVerticalStrips.sat_mono h1 hS
  have s2 := RankinSelbergTheory.GammaVerticalStrips.sat_mono h2 hS
  have H' : ∀ v ∉ S, AutomorphicTensorProduct.sat (a.loc v) = ms (α v) ∧ (AutomorphicTensorProduct.sat (b.loc v)).map (·⁻¹) = ms (β v) :=
    fun v hv => H v fun h => hv (hS h)
  have P := RankinSelbergTheory.Main.part k n m a b.dual S α β hn hm ha hb.dual s1 s2
  by_cases hAB : (⟨⟨n, a⟩, hn, ha⟩ : UC k) = ⟨⟨m, b⟩, hm, hb⟩
  · simp only [if_pos hAB]
    obtain ⟨e1, e2⟩ : n = m ∧ HEq a b := by
      have := congrArg Subtype.val hAB
      simp only [Sigma.mk.injEq] at this
      exact this
    subst e1
    obtain rfl := eq_of_heq e2
    obtain ⟨f, L, df, -, hL, nz, e⟩ := P.2 0 ⟨rfl, by simp [RankinSelbergTheory.GammaVerticalStrips.tw_zero]⟩
    exact ⟨L, f 1, dL df e, fun s hs => prod_conv H' hL s hs, nz 1 (by simp), lim_on df e⟩
  · simp only [if_neg hAB]
    by_cases hD : ∃ t, RankinSelbergTheory.Du a b.dual t
    · obtain ⟨t, ht⟩ := hD
      have t0 : t ≠ 0 := by
        rintro rfl
        obtain ⟨e2, rfl⟩ := heq_of_dual_twist_zero ht
        obtain rfl := eq_of_heq e2
        exact hAB rfl
      obtain ⟨f, L, df, -, hL, nz, e⟩ := P.2 t ht
      refine ⟨L, f 1 / (-(t * Complex.I)), dL df e, fun s hs => prod_conv H' hL s hs,
        div_ne_zero (nz 1 (by simp)) (by simp [t0]), ?_⟩
      simpa using lim_off df t0 e
    · obtain ⟨L, dL', -, hL, nz⟩ := P.1 fun t ht => hD ⟨t, ht⟩
      exact ⟨L, L 1, dL'.differentiableOn, fun s hs => prod_conv H' hL s hs, nz 1 (by simp), lim_reg dL'⟩
open Polynomial in
theorem eulerPolynomial_cons (x : ℂ) (m : Multiset ℂ) : AutomorphicTensorProduct.eulerPolynomial₂ (x ::ₘ m) = (1 - C x * X) * AutomorphicTensorProduct.eulerPolynomial₂ m := by
  simp [AutomorphicTensorProduct.eulerPolynomial₂]
open Polynomial in
theorem eulerPolynomial_eval (m : Multiset ℂ) (z : ℂ) : (AutomorphicTensorProduct.eulerPolynomial₂ m).eval z = (m.map fun a => 1 - a * z).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.eulerPolynomial₂]
  | cons x m ih => rw [eulerPolynomial_cons, eval_mul, ih]; simp
open Polynomial in
theorem eulerPolynomial_coeff_zero (m : Multiset ℂ) : (AutomorphicTensorProduct.eulerPolynomial₂ m).coeff 0 = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.eulerPolynomial₂]
  | cons x m ih => rw [eulerPolynomial_cons, mul_coeff_zero, ih]; simp
open Polynomial in
theorem eulerPolynomial_coeff_one (m : Multiset ℂ) : (AutomorphicTensorProduct.eulerPolynomial₂ m).coeff 1 = -m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.eulerPolynomial₂, coeff_one]
  | cons x m ih =>
    rw [eulerPolynomial_cons, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul, eulerPolynomial_coeff_zero, ih, Multiset.sum_cons]
    ring
open Polynomial in
theorem eulerPolynomial_natDegree_le_card (m : Multiset ℂ) : (AutomorphicTensorProduct.eulerPolynomial₂ m).natDegree ≤ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.eulerPolynomial₂]
  | cons x m ih =>
    rw [eulerPolynomial_cons, Multiset.card_cons]
    refine natDegree_mul_le.trans ?_
    have : (1 - C x * X : ℂ[X]).natDegree ≤ 1 := by compute_degree
    omega
section
variable {k : Fld} [NumberField k]
theorem core (lg : LogEulerProductOrderEqMean) (hp : IsSummableNormSystem (fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ))) (a b : UC k) (M : AutomorphicTensorProduct.Pl k → Multiset ℂ) (n : ℕ)
    (h : ∀ᶠ v in cofinite, M v = AutomorphicTensorProduct.tens (sa a v) ((sa b v).map (·⁻¹)) ∧ (∀ x ∈ M v, ‖x‖ = 1) ∧ Multiset.card (M v) ≤ n) :
    HasPlaceMean (fun v => (M v).sum) ((if a = b then 1 else 0 : ℤ) : ℂ) := by
  have hF := eventually_cofinite.1 h
  obtain ⟨S, ⟨L, c, dL', hL, c0, lim⟩, hS⟩ := ((rankinSelberg_pole_order_at_one k a b).and (eventually_ge_atTop hF.toFinset)).exists
  have G : ∀ v ∉ S, M v = AutomorphicTensorProduct.tens (sa a v) ((sa b v).map (·⁻¹)) ∧ (∀ x ∈ M v, ‖x‖ = 1) ∧ Multiset.card (M v) ≤ n :=
    fun v hv => by
      by_contra hn
      exact hv (hS (hF.mem_toFinset.2 hn))
  have key := (lg (AutomorphicTensorProduct.Pl k) (fun v => (SymplecticTransfer.qv v : ℝ)) (fun v => AutomorphicTensorProduct.eulerPolynomial₂ (M v)) S n L c (if a = b then 1 else 0) 1 hp
    (fun v hv => ⟨eulerPolynomial_coeff_zero _, (eulerPolynomial_natDegree_le_card _).trans (G v hv).2.2, fun z hz => ?_⟩) dL' c0 ?_ fun s hs => ?_).1
  · have e : (fun v => -(AutomorphicTensorProduct.eulerPolynomial₂ (M v)).coeff 1) = fun v => (M v).sum := funext fun v => by rw [eulerPolynomial_coeff_one, neg_neg]
    rw [e] at key
    exact key
  · rw [eulerPolynomial_eval]
    exact ArtinSatoTate.EulerProductHolomorphy.prod_ne_zero _ hz fun x hx => ((G v hv).2.1 x hx).le
  · by_cases hab : a = b
    · simpa [hab] using lim
    · simpa [hab] using lim
  · have hs' : 1 < s.re := by simpa using hs
    convert hL s hs' using 2 with v
    rw [eulerPolynomial_eval, q_eq, (G v.1 v.2).1]
end
end TemperedFormProduct
end CyclicBaseChange.A
