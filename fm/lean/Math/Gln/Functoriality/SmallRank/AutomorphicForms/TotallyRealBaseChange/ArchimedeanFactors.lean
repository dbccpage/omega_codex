import Gln.Functoriality.SmallRank.Statements.CMFields.BaseChange
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Telescoping
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.InducedCuspForm
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealFunctoriality.Ba
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction
theorem van {ι κ : Type} [Fintype ι] [Fintype κ] (G : (ι → ℂ) × (κ → ℂ) → ℂ) (hG : Differentiable ℂ G)
    (S : Set ((ι → ℝ) × (κ → ℝ))) (hS : Dense S)
    (h : ∀ t ∈ S, G (fun w => t.1 w * I, fun w => t.2 w * I) = 0) (p) : G p = 0 := by
  have jc : Continuous fun t : (ι → ℝ) × (κ → ℝ) => ((fun w => t.1 w * I, fun w => t.2 w * I) : (ι → ℂ) × (κ → ℂ)) := by
    fun_prop
  have h0 : ∀ t : (ι → ℝ) × (κ → ℝ), G (fun w => t.1 w * I, fun w => t.2 w * I) = 0 := fun t =>
    congrFun (Continuous.ext_on hS (hG.continuous.comp jc) continuous_const h) t
  let f : ℂ → ℂ := fun ξ => G (fun w => (((p.1 w).im : ℂ) + ξ * (p.1 w).re) * I, fun w => (((p.2 w).im : ℂ) + ξ * (p.2 w).re) * I)
  have fd : Differentiable ℂ f := hG.comp (by fun_prop)
  have fr : ∀ x : ℝ, f x = 0 := fun x => by
    have := h0 (fun w => (p.1 w).im + x * (p.1 w).re, fun w => (p.2 w).im + x * (p.2 w).re)
    simpa [f] using this
  have tt : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun x hx => by simpa using hx⟩
  have fz := (fd.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ (0 : ℂ)) (tt.frequently (Eventually.of_forall fr).frequently)
  have e : f (-I) = G p := by
    have e0 : ∀ x : ℂ, ((x.im : ℂ) + -I * x.re) * I = x := fun x => by
      linear_combination (-(x.re : ℂ)) * I_sq + Complex.re_add_im x
    simp only [f, e0]
  rw [← e]
  exact fz (Set.mem_univ _)
theorem mprod_d {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : Multiset ι) {f : ι → E → ℂ}
    (h : ∀ i, Differentiable ℂ (f i)) : Differentiable ℂ fun x => (A.map fun i => f i x).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simpa using (h a).fun_mul ih
theorem nz {f : ℂ → ℂ} (hf : Differentiable ℂ f) {s₀ : ℂ} (h : f s₀ ≠ 0) : ∀ᶠ s in codiscrete ℂ, f s ≠ 0 := by
  rcases (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ with z | z
  · exact absurd (z (Set.mem_univ s₀)) h
  · exact z
section
variable {k : Type} [Field k] [NumberField k]
structure InducedArchimedeanData (k : Type) [Field k] [NumberField k] (n : ℕ) where
  e : RP k → Fin n → ℕ
  u : RP k → Fin n → ℂ
  l : CP k → Fin n → ℤ
  z : CP k → Fin n → ℂ
abbrev ArchimedeanContinuousParameter (k : Type) [Field k] [NumberField k] := (RP k → ℂ) × (CP k → ℂ)
abbrev ArchimedeanDiscreteParameter (k : Type) [Field k] [NumberField k] := (RP k → ℕ) × (CP k → ℤ)
def nR (e : ℕ) (u s : ℂ) : ℂ := I ^ (e % 2) * RankinSelbergTheory.iR e (s + u)
def realFactorDenominator (e : ℕ) (u s : ℂ) : ℂ := RankinSelbergTheory.iR e (1 - s - u)
def nC (l : ℤ) (u s : ℂ) : ℂ := I ^ l.natAbs * RankinSelbergTheory.iC l (s + u)
def dC (l : ℤ) (u s : ℂ) : ℂ := RankinSelbergTheory.iC l (1 - s - u)
variable {n m : ℕ}
def gN (d : InducedArchimedeanData k n) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) : ℂ :=
  (∏ w, ∏ i, nR (d.e w i + q.1 w) (d.u w i + p.1 w) s) * ∏ w, ∏ i, nC (d.l w i + q.2 w) (d.z w i + p.2 w) s
def gD (d : InducedArchimedeanData k n) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) : ℂ :=
  (∏ w, ∏ i, realFactorDenominator (d.e w i + q.1 w) (d.u w i + p.1 w) s) * ∏ w, ∏ i, dC (d.l w i + q.2 w) (d.z w i + p.2 w) s
theorem gammaNum_div_gammaDen_eq_prod (d : InducedArchimedeanData k n) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) : gN d q p s / gD d q p s =
    (∏ w, ∏ i, gR (d.e w i + q.1 w) (d.u w i + p.1 w) s) * ∏ w, ∏ i, gC (d.l w i + q.2 w) (d.z w i + p.2 w) s := by
  simp only [gN, gD, gR, gC, nR, realFactorDenominator, nC, dC, Finset.prod_div_distrib, mul_div_mul_comm]
def qj (d : InducedArchimedeanData k m) (j : Fin m) : ArchimedeanDiscreteParameter k := (fun w => d.e w j, fun w => d.l w j)
def pj (d : InducedArchimedeanData k m) (j : Fin m) : ArchimedeanContinuousParameter k := (fun w => d.u w j, fun w => d.z w j)
theorem gammaPair_eq_prod_gammaNum_div_gammaDen (d : InducedArchimedeanData k n) (d' : InducedArchimedeanData k m) (s : ℂ) : gP d.e d.u d.l d.z d'.e d'.u d'.l d'.z s =
    ∏ j, gN d (qj d' j) (pj d' j) s / gD d (qj d' j) (pj d' j) s := by
  simp only [gammaNum_div_gammaDen_eq_prod, Finset.prod_mul_distrib, gP, qj, pj]
  congr 1
  · exact (Finset.prod_congr rfl fun w _ => Finset.prod_comm).trans Finset.prod_comm
  · exact (Finset.prod_congr rfl fun w _ => Finset.prod_comm).trans Finset.prod_comm
theorem nR_d (e : ℕ) (c : ℂ) (w : RP k) : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => nR e (c + x.1.1 w) x.2 :=
  ((RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iR₂ e).comp (f := fun x : ArchimedeanContinuousParameter k × ℂ => x.2 + (c + x.1.1 w)) (by fun_prop)).const_mul _
theorem differentiable_dR (e : ℕ) (c : ℂ) (w : RP k) : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => realFactorDenominator e (c + x.1.1 w) x.2 :=
  (RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iR₂ e).comp (f := fun x : ArchimedeanContinuousParameter k × ℂ => 1 - x.2 - (c + x.1.1 w)) (by fun_prop)
theorem differentiable_nC (e : ℤ) (c : ℂ) (w : CP k) : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => nC e (c + x.1.2 w) x.2 :=
  ((RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iC_int e).comp (f := fun x : ArchimedeanContinuousParameter k × ℂ => x.2 + (c + x.1.2 w)) (by fun_prop)).const_mul _
theorem differentiable_dC (e : ℤ) (c : ℂ) (w : CP k) : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => dC e (c + x.1.2 w) x.2 :=
  (RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iC_int e).comp (f := fun x : ArchimedeanContinuousParameter k × ℂ => 1 - x.2 - (c + x.1.2 w)) (by fun_prop)
theorem differentiable_gN (d : InducedArchimedeanData k n) (q : ArchimedeanDiscreteParameter k) : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => gN d q x.1 x.2 :=
  Differentiable.fun_mul (mprod_d Finset.univ.val fun w => mprod_d Finset.univ.val fun i => nR_d _ _ w)
    (mprod_d Finset.univ.val fun w => mprod_d Finset.univ.val fun i => differentiable_nC _ _ w)
theorem differentiable_gD (d : InducedArchimedeanData k n) (q : ArchimedeanDiscreteParameter k) : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => gD d q x.1 x.2 :=
  Differentiable.fun_mul (mprod_d Finset.univ.val fun w => mprod_d Finset.univ.val fun i => differentiable_dR _ _ w)
    (mprod_d Finset.univ.val fun w => mprod_d Finset.univ.val fun i => differentiable_dC _ _ w)
theorem eventually_codiscrete_dR_ne_zero (e : ℕ) (u : ℂ) : ∀ᶠ s in codiscrete ℂ, realFactorDenominator e u s ≠ 0 := by
  refine nz (s₀ := -u) ((RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iR₂ e).comp (f := fun s => 1 - s - u) (by fun_prop)) ?_
  show RankinSelbergTheory.iR e (1 - -u - u) ≠ 0
  refine inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
  simp
  positivity
theorem eventually_codiscrete_dC_ne_zero (e : ℤ) (u : ℂ) : ∀ᶠ s in codiscrete ℂ, dC e u s ≠ 0 := by
  refine nz (s₀ := -u) ((RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iC_int e).comp (f := fun s => 1 - s - u) (by fun_prop)) ?_
  show RankinSelbergTheory.iC e (1 - -u - u) ≠ 0
  have p : 0 < (1 - -u - u + ((e.natAbs : ℕ) : ℂ) / 2).re := by
    simp
    positivity
  refine inv_ne_zero ?_
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos p)
    (Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re]; simp only [Complex.one_re]; linarith))
theorem eventually_gammaDen_ne_zero (d : InducedArchimedeanData k n) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) : ∀ᶠ s in codiscrete ℂ, gD d q p s ≠ 0 := by
  have a : ∀ᶠ s in codiscrete ℂ, ∀ w, ∀ i, realFactorDenominator (d.e w i + q.1 w) (d.u w i + p.1 w) s ≠ 0 :=
    eventually_all.2 fun w => eventually_all.2 fun i => eventually_codiscrete_dR_ne_zero _ _
  have b : ∀ᶠ s in codiscrete ℂ, ∀ w, ∀ i, dC (d.l w i + q.2 w) (d.z w i + p.2 w) s ≠ 0 :=
    eventually_all.2 fun w => eventually_all.2 fun i => eventually_codiscrete_dC_ne_zero _ _
  filter_upwards [a, b] with s a b
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ => a w i)
    (Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ => b w i)
variable {ι : Type} {r : ι → ℕ}
def mN (A : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) : ℂ := (A.map fun σ => gN (d σ) q p s).prod
def multisetDenominatorProduct (A : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) : ℂ := (A.map fun σ => gD (d σ) q p s).prod
theorem differentiable_mN (A : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (q : ArchimedeanDiscreteParameter k) : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => mN A d q x.1 x.2 :=
  mprod_d A fun i => differentiable_gN (d i) q
theorem differentiable_mD (A : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (q : ArchimedeanDiscreteParameter k) : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => multisetDenominatorProduct A d q x.1 x.2 :=
  mprod_d A fun i => differentiable_gD (d i) q
theorem eventually_codiscrete_mD_ne_zero (A : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) : ∀ᶠ s in codiscrete ℂ, multisetDenominatorProduct A d q p s ≠ 0 := by
  induction A using Multiset.induction_on with
  | empty => simp [multisetDenominatorProduct]
  | cons a A ih =>
    filter_upwards [ih, eventually_gammaDen_ne_zero (d a) q p] with s h h'
    simpa [multisetDenominatorProduct] using ⟨h', by simpa [multisetDenominatorProduct] using h⟩
def ip (t : (RP k → ℝ) × (CP k → ℝ)) : ArchimedeanContinuousParameter k := (fun w => t.1 w * I, fun w => t.2 w * I)
theorem key (A A₀ : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (C C₀ : ℂ) (q : ArchimedeanDiscreteParameter k) (S : Set ((RP k → ℝ) × (CP k → ℝ))) (hS : Dense S)
    (H : ∀ t ∈ S, MeromorphicEq (fun s => C₀ * (mN A d q (ip t) s / multisetDenominatorProduct A d q (ip t) s))
      fun s => C * (mN A₀ d q (ip t) s / multisetDenominatorProduct A₀ d q (ip t) s)) (p : ArchimedeanContinuousParameter k) :
    MeromorphicEq (fun s => C₀ * (mN A d q p s / multisetDenominatorProduct A d q p s)) fun s => C * (mN A₀ d q p s / multisetDenominatorProduct A₀ d q p s) := by
  let T : ArchimedeanContinuousParameter k × ℂ → ℂ := fun x => C₀ * mN A d q x.1 x.2 * multisetDenominatorProduct A₀ d q x.1 x.2 - C * mN A₀ d q x.1 x.2 * multisetDenominatorProduct A d q x.1 x.2
  have Td : Differentiable ℂ T := (((differentiable_const _).fun_mul (differentiable_mN A d q)).fun_mul (differentiable_mD A₀ d q)).fun_sub
    (((differentiable_const _).fun_mul (differentiable_mN A₀ d q)).fun_mul (differentiable_mD A d q))
  have h1 : ∀ t ∈ S, ∀ s, T (ip t, s) = 0 := fun t ht s => by
    have E : MeromorphicEq (fun s => T (ip t, s)) fun _ => 0 := by
      filter_upwards [H t ht, eventually_codiscrete_mD_ne_zero A d q (ip t), eventually_codiscrete_mD_ne_zero A₀ d q (ip t)] with s h a b
      field_simp at h
      show C₀ * mN A d q (ip t) s * multisetDenominatorProduct A₀ d q (ip t) s - C * mN A₀ d q (ip t) s * multisetDenominatorProduct A d q (ip t) s = 0
      linear_combination h
    exact congrFun (E.eq_of_cont (Td.continuous.comp (by fun_prop)) continuous_const) s
  have h2 : ∀ s, T (p, s) = 0 := fun s =>
    van (fun p => T (p, s)) (Td.comp (by fun_prop)) S hS (fun t ht => h1 t ht s) p
  filter_upwards [eventually_codiscrete_mD_ne_zero A d q p, eventually_codiscrete_mD_ne_zero A₀ d q p] with s a b
  have := h2 s
  simp only [T] at this
  field_simp
  linear_combination this
end
end TotallyRealFunctoriality.Ba
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealFunctoriality.Ba
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
theorem ind_ex (π : Cusp k (Fin n)) : ∃ d : InducedArchimedeanData k n, RankinSelbergTheory.Ind π d.e d.u d.l d.z := by
  have hr : ∀ w : RP k, ∃ (e : Fin n → ℕ) (u : Fin n → ℂ), ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e i) (u i)),
      IsGK P ∧ Maps (jR w) P π.1 := fun w => by
    obtain ⟨β, a, ε, -, -, -, m⟩ := (LocalHarmonicAnalysis.parR_iff π w _).2 rfl
    have hs : ∀ i, ∃ (e : ℕ) (u : ℂ), realInducingCharacter β a ε i = chR e u := fun i => by
      rcases hh : a (β.blk i) with ⟨c | c, x⟩
      · exact ⟨c.1.toNat, x + c.2 * I, by simp only [realInducingCharacter, hh]⟩
      · by_cases hb : ∃ b, i < b ∧ β.blk b = β.blk i
        · exact ⟨(c.1 : ℕ) + 1 + ε (β.blk i), x + c.2 * I + ((c.1 : ℕ) : ℂ) / 2, by simp only [realInducingCharacter, hh, if_pos hb]⟩
        · exact ⟨ε (β.blk i), x + c.2 * I - ((c.1 : ℕ) : ℂ) / 2, by simp only [realInducingCharacter, hh, if_neg hb]⟩
    choose e u h using hs
    have t : (fun i => chR (e i) (u i)) = realInducingCharacter β a ε := funext fun i => (h i).symm
    refine ⟨e, u, realStandardModule β a ε, ?_, Loc.realStandardModule_eq_span β a ε ▸ Loc.isLieKModule_span_standard, m⟩
    rw [t]
    exact Submodule.span_mono fun f hf => hf.1
  have hc : ∀ w : CP k, ∃ (l : Fin n → ℤ) (z : Fin n → ℂ), ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chC (l i) (z i)),
      IsGK P ∧ Maps (jC w) P π.1 := fun w => by
    obtain ⟨a, -, -, m⟩ := (LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl
    exact ⟨fun i => (a i).1, fun i => (a i).2, _, le_rfl, Loc.isGK_span_prin, m⟩
  choose e u hr using hr
  choose l z hc using hc
  exact ⟨⟨e, u, l, z⟩, hr, hc⟩
end
theorem multiset_prod_ne_zero_codiscrete {ι : Type} (A : Multiset ι) (y : ι → ℂ → ℂ) (h : ∀ i ∈ A, ∀ᶠ s in codiscrete ℂ, y i s ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, (A.map fun i => y i s).prod ≠ 0 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    filter_upwards [h a (by simp), ih fun i m => h i (by simp [m])] with s p q
    simpa using ⟨p, by simpa using q⟩
variable {F K : Fld} [NumberField F] [NumberField K]
theorem swap {ι : Type} {r : ι → ℕ} {m : ℕ} (B : Multiset ι) (d : ∀ i, InducedArchimedeanData F (r i)) (e : InducedArchimedeanData F m) (s : ℂ) :
    (B.map fun i => ∏ j, gN (d i) (qj e j) (pj e j) s / gD (d i) (qj e j) (pj e j) s).prod =
      ∏ j, mN B d (qj e j) (pj e j) s / multisetDenominatorProduct B d (qj e j) (pj e j) s := by
  induction B using Multiset.induction_on with
  | empty => simp [mN, multisetDenominatorProduct]
  | cons a B ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [mN, multisetDenominatorProduct, Multiset.map_cons, Multiset.prod_cons, div_mul_div_comm]
theorem side (hx : MbX) (h : F ≤ K) {τ : CF K} {A : Isob F} {c} (hG : IsExactInductionWithConstants h τ A c) (d : ∀ σ : CF F, InducedArchimedeanData F σ.rk)
    (hd : ∀ σ : CF F, RankinSelbergTheory.Ind σ.f (d σ).e (d σ).u (d σ).l (d σ).z) (χ : Hecke F) (uχ : UH χ) (e : InducedArchimedeanData F 1)
    (he : RankinSelbergTheory.Ind χ.cusp e.e e.u e.l e.z) {x y : ℂ → ℂ}
    (hxy : RankinSelbergTheory.Gam τ.f ((Hecke.one K).cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ)) x y) :
    MeromorphicEq (fun s => (∏ᶠ v, c v) * (x s / y s)) fun s => mN A d (qj e 0) (pj e 0) s / multisetDenominatorProduct A d (qj e 0) (pj e 0) s := by
  obtain ⟨-, uA, -, -, -, -, -, -, L⟩ := hG
  have uc : χ.cusp.Unitary := BaseChangeAndInduction.QuadraticBaseChangeDatum.hecke_unit uχ
  have ex : ∀ σ : CF F, ∃ a b, σ.f.Unitary → RankinSelbergTheory.Gam σ.f χ.cusp a b := fun σ => by
    by_cases u : σ.f.Unitary
    · obtain ⟨a, b, H⟩ := RankinSelbergTheory.Main.fe F σ.rk 1 σ.f χ.cusp σ.2 one_pos u uc
      exact ⟨a, b, fun _ => H _ _ u uc (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
    · exact ⟨0, 0, fun h => absurd h u⟩
  choose x' y' hg using ex
  have L' := L χ x y x' y' uχ hxy fun π hπ => by rw [Hecke.one_tw]; exact hg π (uA π hπ)
  have e1 : ∀ σ ∈ A, MeromorphicEq (fun s => x' σ s / y' σ s) fun s => gN (d σ) (qj e 0) (pj e 0) s / gD (d σ) (qj e 0) (pj e 0) s :=
    fun σ hσ => (hx F σ.rk 1 σ.f χ.cusp _ _ _ _ _ _ _ _ _ _ σ.2 one_pos (uA σ hσ) uc (hd σ) he (hg σ (uA σ hσ))).trans
      (MeromorphicEq.of_eq fun s => by
        have := gammaPair_eq_prod_gammaNum_div_gammaDen (d σ) e s
        simp only [Fin.prod_univ_one] at this
        exact this)
  have ny : ∀ᶠ s in codiscrete ℂ, y s ≠ 0 := AutomorphicTensorProduct.Ar.gam_ne hxy
  have nY := multiset_prod_ne_zero_codiscrete A y' fun σ hσ => AutomorphicTensorProduct.Ar.gam_ne (hg σ (uA σ hσ))
  filter_upwards [MeromorphicEq.mprod A e1, ny, nY] with s a b b'
  simp only [Multiset.prod_map_div] at a
  rw [mN, multisetDenominatorProduct, ← a]
  have := L' s
  field_simp
  linear_combination this
theorem base_change_archimedean (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) : BaseChangeArchimedeanFactor := by
  intro F K _ _ h n hn τ τ₀ A A₀ c c₀ a g g₀ hG hG₀ ua hS hg hg₀
  choose d hdd using fun σ : CF F => ind_ex σ.f
  have main : ∀ (q : ArchimedeanDiscreteParameter F) (p : ArchimedeanContinuousParameter F), MeromorphicEq (fun s => (∏ᶠ v, c₀ v) * (mN A d q p s / multisetDenominatorProduct A d q p s))
      fun s => (∏ᶠ v, c v) * (mN A₀ d q p s / multisetDenominatorProduct A₀ d q p s) := fun q p =>
    key A A₀ d _ _ q _ (hd F q.1 q.2) (fun t ht => by
      obtain ⟨χ, uχ, iχ⟩ := ht
      obtain ⟨uc, ic⟩ := ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd F χ _ _ _ _ uχ iχ
      have uk : ((Hecke.one K).cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ)).Unitary := by
        rw [Hecke.one_tw]
        exact BaseChangeAndInduction.QuadraticBaseChangeDatum.hecke_unit (BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm h uχ)
      obtain ⟨x, y, H⟩ := RankinSelbergTheory.Main.fe K n 1 τ _ hn one_pos hG.1 uk
      have g1 := H τ _ hG.1 uk (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
      have g2 := H τ₀ _ hG₀.1 uk hS (RankinSelbergTheory.WhittakerModels.same_self _)
      have s1 := side hx h hG d hdd χ uχ ⟨_, _, _, _⟩ ic g1
      have s2 := side hx h hG₀ d hdd χ uχ ⟨_, _, _, _⟩ ic g2
      filter_upwards [s1, s2] with s a b
      refine (congrArg _ a.symm).trans ((?_ : _ = _).trans (congrArg _ b))
      ring) p
  obtain ⟨a1, b1, h1, rfl⟩ := hg
  obtain ⟨a2, b2, h2, rfl⟩ := hg₀
  have E : ∀ (B : Isob F) (uB : AutomorphicTensorProduct.Unit B) (a' b' : CF F → CF F → ℂ → ℂ),
      (∀ π ∈ B, ∀ π' ∈ ({a} : Isob F), RankinSelbergTheory.Gam π.f π'.f (a' π π') (b' π π')) →
      MeromorphicEq (fun s => (B.map fun π => (({a} : Isob F).map fun π' => a' π π' s / b' π π' s).prod).prod)
        fun s => ∏ j, mN B d (qj (d a) j) (pj (d a) j) s / multisetDenominatorProduct B d (qj (d a) j) (pj (d a) j) s := fun B uB a' b' hB => by
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    refine (MeromorphicEq.mprod B fun π hπ => ?_).trans (MeromorphicEq.of_eq fun s => swap B d (d a) s)
    exact (hx F π.rk a.rk π.f a.f _ _ _ _ _ _ _ _ _ _ π.2 a.2 (uB π hπ) ua (hdd π) (hdd a)
      (hB π hπ a (by simp))).trans (MeromorphicEq.of_eq fun s => gammaPair_eq_prod_gammaNum_div_gammaDen (d π) (d a) s)
  have M := MeromorphicEq.prod Finset.univ fun j (_ : j ∈ Finset.univ) => main (qj (d a) j) (pj (d a) j)
  filter_upwards [E A hG.2.1 a1 b1 h1, E A₀ hG₀.2.1 a2 b2 h2, M] with s e1 e2 m
  rw [e1, e2]
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using m
end TotallyRealFunctoriality.Ba
namespace TotallyRealFunctoriality
theorem base_change_archimedean (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) : BaseChangeArchimedeanFactor := Ba.base_change_archimedean hx hd
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Complex
open scoped Topology
noncomputable section
namespace TotallyRealFunctoriality.Rx
open BaseChangeAndInduction SymmetricPowerDeduction AutomorphicRepresentationsGL
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def chM (d : Ba.InducedArchimedeanData k n) (w : RP k) : Ch := Finset.univ.val.map fun i => (d.e w i, d.u w i)
def cE (β : SymplecticTransfer.Blocks n) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ) (i : Fin n) : ℕ × ℂ :=
  match a (β.blk i) with
  | (.inl c, x) => (c.1.toNat, (x : ℂ) + c.2 * I)
  | (.inr c, x) => if ∃ b, i < b ∧ β.blk b = β.blk i then ((c.1 : ℕ) + 1 + ε (β.blk i), (x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2)
      else (ε (β.blk i), (x : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2)
theorem realInducingCharacter_eq₂ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ) :
    realInducingCharacter β a ε = fun i => chR (cE β a ε i).1 (cE β a ε i).2 := by
  funext i
  simp only [realInducingCharacter, cE]
  rcases a (β.blk i) with ⟨c | c, x⟩
  · rfl
  · simp only
    split_ifs <;> rfl
theorem fib (β : SymplecticTransfer.Blocks n) (f : Fin n → ℕ × ℂ) : Finset.univ.val.map f =
    (Finset.univ : Finset (Fin β.r)).val.bind fun b => (Finset.univ.filter fun i => β.blk i = b).val.map f := by
  have e₁ : ∀ s : Finset (Fin n), s.val.map f = ∑ i ∈ s, ({f i} : Multiset (ℕ × ℂ)) := fun s => by
    rw [Finset.sum, ← Multiset.sum_map_singleton (s.val.map f), Multiset.map_map]; rfl
  rw [e₁, ← Finset.sum_fiberwise Finset.univ β.blk]
  simp only [e₁]
  rfl
theorem map_cE_filter_blk_eq_Ex (β : SymplecticTransfer.Blocks n) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ)
    (h : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (b : Fin β.r) :
    (Finset.univ.filter fun i => β.blk i = b).val.map (cE β a ε) = Ex (a b) (ε b) := by
  have hc : (Finset.univ.filter fun i => β.blk i = b).card = (a b).1.dim := by
    rw [← h b, Fintype.card_subtype]
  rcases hab : a b with ⟨c | c, x⟩
  · rw [hab] at hc
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc
    have ib : β.blk i = b := by simpa using (Finset.ext_iff.1 hi i).2 (by simp)
    rw [hi, Finset.singleton_val, Multiset.map_singleton, Ex_l, cE, ib, hab]
  · rw [hab] at hc
    obtain ⟨i, i', ne, hi⟩ := Finset.card_eq_two.1 hc
    have mem : ∀ t, β.blk t = b ↔ t = i ∨ t = i' := fun t => by simpa using Finset.ext_iff.1 hi t
    wlog lt : i < i' generalizing i i'
    · exact this i' i ne.symm (by rw [hi, Finset.pair_comm]) (fun t => (mem t).trans or_comm)
        (lt_of_le_of_ne (not_lt.1 lt) ne.symm)
    have b1 := (mem i).2 (.inl rfl)
    have b2 := (mem i').2 (.inr rfl)
    have c1 : cE β a ε i = ((c.1 : ℕ) + 1 + ε b, (x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2) := by
      rw [cE, b1, hab]
      simp only
      rw [if_pos ⟨i', lt, b2⟩]
    have c2 : cE β a ε i' = (ε b, (x : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2) := by
      rw [cE, b2, hab]
      simp only
      rw [if_neg]
      rintro ⟨t, ht, e⟩
      rcases (mem t).1 e with rfl | rfl
      · exact absurd ht (not_lt.2 lt.le)
      · exact lt_irrefl _ ht
    rw [hi, Ex_r, ← c1, ← c2, Finset.insert_val_of_notMem (by simpa using ne), Multiset.map_cons, Finset.singleton_val,
      Multiset.map_singleton]
theorem ind_blk [IsTotallyReal k] (π : Cusp k (Fin n)) : ∃ d : Ba.InducedArchimedeanData k n, RankinSelbergTheory.Ind π d.e d.u d.l d.z ∧
    ∀ w, ∃ M : Bk, M.map Prod.fst = π.parR w ∧ chM d w = ex M := by
  have h : ∀ w, HasRealParameter (jR w) π.1 (π.parR w) := fun w => (LocalHarmonicAnalysis.parR_iff π w _).2 rfl
  choose β a ε a0 a1 ha hM using h
  refine ⟨⟨fun w i => (cE (β w) (a w) (ε w) i).1, fun w i => (cE (β w) (a w) (ε w) i).2, 0, 0⟩,
    ⟨fun w => ⟨realStandardModule (β w) (a w) (ε w), ?_, Loc.realStandardModule_eq_span _ _ _ ▸ Loc.isLieKModule_span_standard, hM w⟩,
    fun w => absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)⟩, fun w => ?_⟩
  · show _ ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (cE (β w) (a w) (ε w) i).1 (cE (β w) (a w) (ε w) i).2)
    rw [← realInducingCharacter_eq₂]
    exact Submodule.span_mono fun _ h => h.1
  · refine ⟨Finset.univ.val.map fun b => (a w b, ε w b), ?_, ?_⟩
    · rw [Multiset.map_map, ha w]; rfl
    · show Finset.univ.val.map (fun i => (cE (β w) (a w) (ε w) i)) = _
      rw [fib (β w), ex]
      simp only [Multiset.bind, Multiset.map_map, Function.comp_def]
      exact congrArg _ (Multiset.map_congr rfl fun b _ => map_cE_filter_blk_eq_Ex _ _ _ (a0 w) b)
end TotallyRealFunctoriality.Rx
end
end
section
open NumberField Filter Complex
open scoped Topology
noncomputable section
namespace TotallyRealFunctoriality.Rx
open BaseChangeAndInduction SymmetricPowerDeduction AutomorphicRepresentationsGL Ba
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {ι : Type} {r : ι → ℕ}
def realPlaceNumeratorProduct (A : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (w : RP k) (e : ℕ) (x : ℂ) : ℂ :=
  (A.map fun σ => ∏ i, nR ((d σ).e w i + e) ((d σ).u w i) x).prod
def dW (A : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (w : RP k) (e : ℕ) (x : ℂ) : ℂ :=
  (A.map fun σ => ∏ i, realFactorDenominator ((d σ).e w i + e) ((d σ).u w i) x).prod
theorem isEmpty_complexPlace_of_isTotallyReal [IsTotallyReal k] : IsEmpty (CP k) :=
  ⟨fun w => absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)⟩
theorem mN_eq_prod_nW [IsTotallyReal k] (A : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) :
    mN A d q p s = ∏ w, realPlaceNumeratorProduct A d w (q.1 w) (s + p.1 w) := by
  have := isEmpty_complexPlace_of_isTotallyReal (k := k)
  simp only [mN, gN, realPlaceNumeratorProduct, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [Multiset.prod_map_prod]
  refine Finset.prod_congr rfl fun w _ => congrArg _ (Multiset.map_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_)
  simp only [nR]
  rw [show s + ((d σ).u w i + p.1 w) = s + p.1 w + (d σ).u w i by ring]
theorem mD_eq_prod_dW [IsTotallyReal k] (A : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) :
    multisetDenominatorProduct A d q p s = ∏ w, dW A d w (q.1 w) (s + p.1 w) := by
  have := isEmpty_complexPlace_of_isTotallyReal (k := k)
  simp only [multisetDenominatorProduct, gD, dW, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [Multiset.prod_map_prod]
  refine Finset.prod_congr rfl fun w _ => congrArg _ (Multiset.map_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_)
  simp only [realFactorDenominator]
  rw [show 1 - s - ((d σ).u w i + p.1 w) = 1 - (s + p.1 w) - (d σ).u w i by ring]
theorem nR_ne (e : ℕ) (u : ℂ) : ∀ᶠ s in codiscrete ℂ, nR e u s ≠ 0 := by
  refine nz (s₀ := 1 - u) ((RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iR₂ e).comp (f := fun s => s + u) (by fun_prop) |>.const_mul _) ?_
  refine mul_ne_zero (pow_ne_zero _ I_ne_zero) (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_))
  simp
  positivity
theorem eventually_codiscrete_nW_ne_zero (A : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (w : RP k) (e : ℕ) : ∀ᶠ x in codiscrete ℂ, realPlaceNumeratorProduct A d w e x ≠ 0 := by
  refine multiset_prod_ne_zero_codiscrete A _ fun σ _ => ?_
  have : ∀ᶠ x in codiscrete ℂ, ∀ i, nR ((d σ).e w i + e) ((d σ).u w i) x ≠ 0 := eventually_all.2 fun i => nR_ne _ _
  exact this.mono fun x h => Finset.prod_ne_zero_iff.2 fun i _ => h i
theorem eventually_codiscrete_dW_ne_zero (A : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (w : RP k) (e : ℕ) : ∀ᶠ x in codiscrete ℂ, dW A d w e x ≠ 0 := by
  refine multiset_prod_ne_zero_codiscrete A _ fun σ _ => ?_
  have : ∀ᶠ x in codiscrete ℂ, ∀ i, realFactorDenominator ((d σ).e w i + e) ((d σ).u w i) x ≠ 0 := eventually_all.2 fun i => eventually_codiscrete_dR_ne_zero _ _
  exact this.mono fun x h => Finset.prod_ne_zero_iff.2 fun i _ => h i
theorem split_w [IsTotallyReal k] [DecidableEq (RP k)] (f : RP k → ℕ → ℂ → ℂ) (w₀ : RP k) (e : ℕ) (s x : ℂ) :
    ∏ w, f w ((Function.update (0 : RP k → ℕ) w₀ e) w) (s + (Function.update (0 : RP k → ℂ) w₀ (x - s)) w) =
      f w₀ e x * ∏ w ∈ Finset.univ.erase w₀, f w 0 s := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun w hw => ?_
    have := Finset.ne_of_mem_erase hw
    simp [Function.update_of_ne this]
theorem sep [IsTotallyReal k] (A A₀ : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (C₀ C : ℂ) (h₀ : C₀ ≠ 0) (h₁ : C ≠ 0)
    (H : ∀ q p, MeromorphicEq (fun s => C₀ * (mN A d q p s / multisetDenominatorProduct A d q p s)) fun s => C * (mN A₀ d q p s / multisetDenominatorProduct A₀ d q p s))
    (w₀ : RP k) (e : ℕ) : IsProportional₂ (fun x => realPlaceNumeratorProduct A d w₀ e x / dW A d w₀ e x) fun x => realPlaceNumeratorProduct A₀ d w₀ e x / dW A₀ d w₀ e x := by
  classical
  have T : ∀ q p s, C₀ * mN A d q p s * multisetDenominatorProduct A₀ d q p s = C * mN A₀ d q p s * multisetDenominatorProduct A d q p s := fun q p s => by
    let Tf : ArchimedeanContinuousParameter k × ℂ → ℂ := fun x => C₀ * mN A d q x.1 x.2 * multisetDenominatorProduct A₀ d q x.1 x.2 - C * mN A₀ d q x.1 x.2 * multisetDenominatorProduct A d q x.1 x.2
    have Td : Differentiable ℂ Tf := (((differentiable_const _).fun_mul (differentiable_mN A d q)).fun_mul (differentiable_mD A₀ d q)).fun_sub
      (((differentiable_const _).fun_mul (differentiable_mN A₀ d q)).fun_mul (differentiable_mD A d q))
    have E : MeromorphicEq (fun s => Tf (p, s)) fun _ => 0 := by
      filter_upwards [H q p, eventually_codiscrete_mD_ne_zero A d q p, eventually_codiscrete_mD_ne_zero A₀ d q p] with s h a b
      field_simp at h
      show C₀ * mN A d q p s * multisetDenominatorProduct A₀ d q p s - C * mN A₀ d q p s * multisetDenominatorProduct A d q p s = 0
      linear_combination h
    exact sub_eq_zero.1 (congrFun (E.eq_of_cont (Td.continuous.comp (by fun_prop)) continuous_const) s)
  have ev : ∀ᶠ s in codiscrete ℂ, ∀ w, realPlaceNumeratorProduct A d w 0 s ≠ 0 ∧ dW A d w 0 s ≠ 0 ∧ realPlaceNumeratorProduct A₀ d w 0 s ≠ 0 ∧ dW A₀ d w 0 s ≠ 0 :=
    eventually_all.2 fun w => (eventually_codiscrete_nW_ne_zero A d w 0).and ((eventually_codiscrete_dW_ne_zero A d w 0).and ((eventually_codiscrete_nW_ne_zero A₀ d w 0).and (eventually_codiscrete_dW_ne_zero A₀ d w 0)))
  obtain ⟨s, hs⟩ := (ev_cod.1 ev 0).exists
  let P₁ := ∏ w ∈ Finset.univ.erase w₀, realPlaceNumeratorProduct A d w 0 s
  let P₂ := ∏ w ∈ Finset.univ.erase w₀, dW A₀ d w 0 s
  let P₃ := ∏ w ∈ Finset.univ.erase w₀, realPlaceNumeratorProduct A₀ d w 0 s
  let P₄ := ∏ w ∈ Finset.univ.erase w₀, dW A d w 0 s
  have n₁ : P₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => (hs w).1
  have n₂ : P₂ ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => (hs w).2.2.2
  have n₃ : P₃ ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => (hs w).2.2.1
  have n₄ : P₄ ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => (hs w).2.1
  have X : ∀ x, (C₀ * P₁ * P₂) * (realPlaceNumeratorProduct A d w₀ e x * dW A₀ d w₀ e x) = (C * P₃ * P₄) * (realPlaceNumeratorProduct A₀ d w₀ e x * dW A d w₀ e x) := fun x => by
    have t := T (Function.update 0 w₀ e, 0) (Function.update 0 w₀ (x - s), 0) s
    simp only [mN_eq_prod_nW, mD_eq_prod_dW] at t
    rw [split_w (realPlaceNumeratorProduct A d), split_w (dW A₀ d), split_w (realPlaceNumeratorProduct A₀ d), split_w (dW A d)] at t
    linear_combination t
  refine ⟨(C * P₃ * P₄) / (C₀ * P₁ * P₂), div_ne_zero (mul_ne_zero (mul_ne_zero h₁ n₃) n₄) (mul_ne_zero (mul_ne_zero h₀ n₁) n₂), ?_⟩
  filter_upwards [eventually_codiscrete_dW_ne_zero A d w₀ e, eventually_codiscrete_dW_ne_zero A₀ d w₀ e] with x a b
  have := X x
  field_simp
  linear_combination this
theorem nW_div_dW_eq_prod (A : Multiset ι) (d : ∀ i, InducedArchimedeanData k (r i)) (w : RP k) (e : ℕ) (x : ℂ) :
    realPlaceNumeratorProduct A d w e x / dW A d w e x = (A.map fun σ => G (chM (d σ) w) e x).prod := by
  simp only [realPlaceNumeratorProduct, dW, ← Multiset.prod_map_div, G, chM, Multiset.map_map, Function.comp_def]
  refine congrArg _ (Multiset.map_congr rfl fun σ _ => ?_)
  rw [← Finset.prod_div_distrib]
  rfl
end TotallyRealFunctoriality.Rx
end
end
section
open NumberField Filter Complex
open scoped Topology
noncomputable section
namespace TotallyRealFunctoriality.RealPlaceInduction
open BaseChangeAndInduction
structure IsNonzeroEntire (f : ℂ → ℂ) : Prop where
  d : Differentiable ℂ f
  ne : ∃ y, f y ≠ 0
theorem ex_cod {p : ℂ → Prop} (h : ∀ᶠ s in codiscrete ℂ, p s) : ∃ s, p s :=
  (ev_cod.1 h 0).exists
theorem IsNonzeroEntire.ev {f : ℂ → ℂ} (h : IsNonzeroEntire f) : ∀ᶠ s in codiscrete ℂ, f s ≠ 0 :=
  let ⟨_, hy⟩ := h.ne; Ba.nz h.d hy
theorem IsNonzeroEntire.mer {f : ℂ → ℂ} (h : IsNonzeroEntire f) : IsMeromorphicNowhereLocallyZero f := let ⟨_, hy⟩ := h.ne; isMeromorphicNowhereLocallyZero_of_entire h.d hy
theorem IsNonzeroEntire.mul {f g : ℂ → ℂ} (a : IsNonzeroEntire f) (b : IsNonzeroEntire g) : IsNonzeroEntire fun s => f s * g s :=
  ⟨a.d.fun_mul b.d, let ⟨s, x, y⟩ := ex_cod (a.ev.and b.ev); ⟨s, mul_ne_zero x y⟩⟩
theorem IsNonzeroEntire.shift {f : ℂ → ℂ} (a : IsNonzeroEntire f) (c : ℂ) : IsNonzeroEntire fun s => f (s + c) :=
  ⟨a.d.comp (by fun_prop), let ⟨y, hy⟩ := a.ne; ⟨y - c, by simpa using hy⟩⟩
theorem IsNonzeroEntire.const {c : ℂ} (h : c ≠ 0) : IsNonzeroEntire fun _ => c := ⟨differentiable_const _, 0, h⟩
theorem IsNonzeroEntire.mprod {ι : Type} (A : Multiset ι) {f : ι → ℂ → ℂ} (h : ∀ i ∈ A, IsNonzeroEntire (f i)) : IsNonzeroEntire fun s => (A.map fun i => f i s).prod := by
  induction A using Multiset.induction_on with
  | empty => simpa using IsNonzeroEntire.const one_ne_zero
  | cons a A ih => simpa using (h a (by simp)).mul (ih fun i m => h i (by simp [m]))
theorem IsNonzeroEntire.prod {ι : Type} (A : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i ∈ A, IsNonzeroEntire (f i)) : IsNonzeroEntire fun s => ∏ i ∈ A, f i s := IsNonzeroEntire.mprod A.val h
theorem van' {W : Type} [Fintype W] (G : (W → ℂ) → ℂ) (hG : Differentiable ℂ G)
    (S : Set (W → ℝ)) (hS : Dense S) (h : ∀ t ∈ S, G (fun w => t w * I) = 0) (p) : G p = 0 :=
  Ba.van (κ := Empty) (fun x => G x.1) (hG.comp differentiable_fst) (S ×ˢ Set.univ) (hS.prod dense_univ)
    (fun t ht => h t.1 ht.1) (p, isEmptyElim)
theorem prod_add_pi_single {W : Type} [Fintype W] [DecidableEq W] (f : W → ℂ → ℂ) (x₀ : W) (s y : ℂ) :
    ∏ x, f x (s + (Pi.single x₀ y : W → ℂ) x) = f x₀ (s + y) * ∏ x ∈ Finset.univ.erase x₀, f x s := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀), Pi.single_eq_same]
  congr 1
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hx), add_zero]
theorem sep {W : Type} [Fintype W] [DecidableEq W] (a b : W → ℂ → ℂ) (ha : ∀ x, IsNonzeroEntire (a x)) (hb : ∀ x, IsNonzeroEntire (b x))
    (S : Set (W → ℝ)) (hS : Dense S)
    (H : ∀ t ∈ S, ∃ c : ℂ, c ≠ 0 ∧ ∀ s, ∏ x, a x (s + t x * I) = c * ∏ x, b x (s + t x * I)) (x₀ : W) (y₀ : ℂ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h y₀ ∧ h y₀ ≠ 0 ∧ ∀ᶠ y in 𝓝 y₀, a x₀ y = h y * b x₀ y := by
  have dd : ∀ (f : W → ℂ → ℂ), (∀ x, IsNonzeroEntire (f x)) → ∀ s : ℂ, Differentiable ℂ fun p : W → ℂ => ∏ x, f x (s + p x) := fun f hf s =>
    Ba.mprod_d Finset.univ.val fun x => (hf x).d.comp (by fun_prop)
  have T : ∀ (p : W → ℂ) (s s' : ℂ), (∏ x, a x (s + p x)) * ∏ x, b x (s' + p x) = (∏ x, a x (s' + p x)) * ∏ x, b x (s + p x) := fun p s s' => by
    refine sub_eq_zero.1 (van' (fun p : W → ℂ => (∏ x, a x (s + p x)) * (∏ x, b x (s' + p x)) - (∏ x, a x (s' + p x)) * ∏ x, b x (s + p x))
      (((dd a ha s).fun_mul (dd b hb s')).fun_sub ((dd a ha s').fun_mul (dd b hb s))) S hS (fun t ht => ?_) p)
    obtain ⟨c, -, e⟩ := H t ht
    simp only [e]
    ring
  set α : ℂ → ℂ := fun s => ∏ x ∈ Finset.univ.erase x₀, a x s with hα
  set β : ℂ → ℂ := fun s => ∏ x ∈ Finset.univ.erase x₀, b x s with hβ
  have eα : IsNonzeroEntire α := IsNonzeroEntire.prod _ fun x _ => ha x
  have eβ : IsNonzeroEntire β := IsNonzeroEntire.prod _ fun x _ => hb x
  obtain ⟨y₁, a1, b1⟩ := ex_cod ((ha x₀).ev.and (hb x₀).ev)
  set δ := y₁ - y₀ with hδ
  obtain ⟨s, ⟨⟨p1, p2⟩, p3⟩, p4⟩ := ex_cod (((eα.ev.and eβ.ev).and (eα.shift δ).ev).and (eβ.shift δ).ev)
  have E : ∀ y, a x₀ (s + y) * α s * (b x₀ (s + δ + y) * β (s + δ)) = a x₀ (s + δ + y) * α (s + δ) * (b x₀ (s + y) * β s) := fun y => by
    have := T (Pi.single x₀ y : W → ℂ) s (s + δ)
    simpa only [prod_add_pi_single] using this
  have hy : y₀ + δ = y₁ := by rw [hδ]; ring
  have an : ∀ (f : ℂ → ℂ), IsNonzeroEntire f → AnalyticAt ℂ (fun Y => f (Y + δ)) y₀ := fun f hf => ((hf.shift δ).d.analyticAt y₀)
  have bne : b x₀ (y₀ + δ) ≠ 0 := hy ▸ b1
  refine ⟨fun Y => a x₀ (Y + δ) * (α (s + δ) * β s) / (α s * β (s + δ) * b x₀ (Y + δ)),
    ((an _ (ha x₀)).mul analyticAt_const).div (analyticAt_const.mul (an _ (hb x₀))) (mul_ne_zero (mul_ne_zero p1 p4) bne),
    div_ne_zero (mul_ne_zero (hy ▸ a1) (mul_ne_zero p3 p2)) (mul_ne_zero (mul_ne_zero p1 p4) bne), ?_⟩
  filter_upwards [(an _ (hb x₀)).continuousAt.eventually_ne bne] with Y hY
  have e := E (Y - s)
  rw [show s + (Y - s) = Y by ring, show s + δ + (Y - s) = Y + δ by ring] at e
  field_simp
  linear_combination e
def IsQuotientOfEntire (f : ℂ → ℂ) : Prop := ∃ n d, IsNonzeroEntire n ∧ IsNonzeroEntire d ∧ ∀ s, f s = n s / d s
theorem IsQuotientOfEntire.mer {f : ℂ → ℂ} (h : IsQuotientOfEntire f) : IsMeromorphicNowhereLocallyZero f := by
  obtain ⟨n, d, a, b, e⟩ := h
  rw [show f = fun s => n s / d s from funext e]
  exact a.mer.div b.mer
theorem IsQuotientOfEntire.mul {f g : ℂ → ℂ} (a : IsQuotientOfEntire f) (b : IsQuotientOfEntire g) : IsQuotientOfEntire fun s => f s * g s := by
  obtain ⟨n, d, x, y, e⟩ := a
  obtain ⟨n', d', x', y', e'⟩ := b
  exact ⟨_, _, x.mul x', y.mul y', fun s => by show f s * g s = _; rw [e, e', div_mul_div_comm]⟩
theorem IsQuotientOfEntire.one : IsQuotientOfEntire fun _ => 1 := ⟨_, _, IsNonzeroEntire.const one_ne_zero, IsNonzeroEntire.const one_ne_zero, fun s => by simp⟩
theorem IsQuotientOfEntire.mprod {ι : Type} (A : Multiset ι) {f : ι → ℂ → ℂ} (h : ∀ i ∈ A, IsQuotientOfEntire (f i)) : IsQuotientOfEntire fun s => (A.map fun i => f i s).prod := by
  induction A using Multiset.induction_on with
  | empty => simpa using IsQuotientOfEntire.one
  | cons a A ih => simpa using (h a (by simp)).mul (ih fun i m => h i (by simp [m]))
theorem IsQuotientOfEntire.prod {ι : Type} (A : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i ∈ A, IsQuotientOfEntire (f i)) : IsQuotientOfEntire fun s => ∏ i ∈ A, f i s := IsQuotientOfEntire.mprod A.val h
theorem ratio {A B C D c : ℂ} (a : B ≠ 0) (b : D ≠ 0) (e : A / B = c * (C / D)) : A * D = c * (B * C) := by
  rw [(div_eq_iff a).1 e]
  field_simp
theorem meromorphicOrderAt_eq_of_prod_shift_eq {W : Type} [Fintype W] [DecidableEq W] (L R : W → ℂ → ℂ) (hL : ∀ x, IsQuotientOfEntire (L x)) (hR : ∀ x, IsQuotientOfEntire (R x))
    (S : Set (W → ℝ)) (hS : Dense S)
    (H : ∀ t ∈ S, ∃ c : ℂ, c ≠ 0 ∧ MeromorphicEq (fun s => ∏ x, L x (s + t x * I)) fun s => c * ∏ x, R x (s + t x * I)) (x₀ : W) (y₀ : ℂ) :
    meromorphicOrderAt (L x₀) y₀ = meromorphicOrderAt (R x₀) y₀ := by
  choose n d en ed eL using hL
  choose n' d' en' ed' eR using hR
  have ea : ∀ x, IsNonzeroEntire fun s => n x s * d' x s := fun x => (en x).mul (ed' x)
  have eb : ∀ x, IsNonzeroEntire fun s => d x s * n' x s := fun x => (ed x).mul (en' x)
  obtain ⟨h, h1, h2, h3⟩ := sep (fun x s => n x s * d' x s) (fun x s => d x s * n' x s) ea eb S hS (fun t ht => by
    obtain ⟨c, c0, e⟩ := H t ht
    refine ⟨c, c0, fun s => ?_⟩
    have dA : ∀ᶠ s in codiscrete ℂ, (∏ x, d x (s + t x * I)) ≠ 0 := (IsNonzeroEntire.prod Finset.univ fun x _ => (ed x).shift (t x * I)).ev
    have dB : ∀ᶠ s in codiscrete ℂ, (∏ x, d' x (s + t x * I)) ≠ 0 := (IsNonzeroEntire.prod Finset.univ fun x _ => (ed' x).shift (t x * I)).ev
    have Q : MeromorphicEq (fun s => ∏ x, (n x (s + t x * I) * d' x (s + t x * I))) fun s => c * ∏ x, (d x (s + t x * I) * n' x (s + t x * I)) := by
      filter_upwards [e, dA, dB] with s e a b
      simp only [eL, eR, Finset.prod_div_distrib] at e
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      exact ratio a b e
    have cc : ∀ (f : W → ℂ → ℂ), (∀ x, IsNonzeroEntire (f x)) → Continuous fun s => ∏ x, f x (s + t x * I) := fun f hf =>
      (IsNonzeroEntire.prod Finset.univ fun x _ => (hf x).shift (t x * I)).d.continuous
    exact congrFun (Q.eq_of_cont (cc _ ea) (continuous_const.mul (cc _ eb))) s) x₀ y₀
  rw [show L x₀ = fun s => n x₀ s / d x₀ s from funext (eL x₀), show R x₀ = fun s => n' x₀ s / d' x₀ s from funext (eR x₀)]
  have mR := (en' x₀).mer.div (ed' x₀).mer
  have hm : MeromorphicAt h y₀ := h1.meromorphicAt
  have ho : meromorphicOrderAt h y₀ = 0 := by
    rw [h1.meromorphicOrderAt_eq, h1.analyticOrderAt_eq_zero.2 h2]; rfl
  have e : (fun s => n x₀ s / d x₀ s) =ᶠ[𝓝[≠] y₀] fun s => h s * (n' x₀ s / d' x₀ s) := by
    filter_upwards [h3.filter_mono nhdsWithin_le_nhds, ev_cod.1 (ed x₀).ev y₀, ev_cod.1 (ed' x₀).ev y₀] with s e a b
    field_simp
    linear_combination e
  rw [meromorphicOrderAt_congr e]
  have := meromorphicOrderAt_mul hm (mR.at y₀)
  rw [ho, zero_add] at this
  exact this
end TotallyRealFunctoriality.RealPlaceInduction
end
end
