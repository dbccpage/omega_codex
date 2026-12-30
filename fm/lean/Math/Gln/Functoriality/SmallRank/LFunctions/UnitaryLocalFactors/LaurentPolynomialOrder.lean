import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.HermitianForms
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.GoodPlaceRelation
import Gln.Functoriality.SmallRank.Statements.LocalCoefficients.Defs
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.HermitianLaurentSections
open LocalCoefficientsStatement.LocalCoefficientFormulas
variable {q : ℝ}
def LR (q : ℝ) : Subring (ℂ → ℂ) where
  carrier := {f | LocalFactorsTheory.IsLaurentPolynomialInPower q f}
  mul_mem' := fun a b => l1_mul a b
  one_mem' := l1_const 1
  add_mem' := fun a b => l1_add a b
  zero_mem' := l1_const 0
  neg_mem' := fun {a} h => by
    have := l1_sub (l1_const 0) h
    simpa [Pi.neg_def] using this
theorem LR_ent (hq : 1 < q) (r : LR q) : Differentiable ℂ r.1 := (SymplecticTransfer.LF.l1_ent hq r.2).1
theorem laurentRing_analyticAt (hq : 1 < q) (r : LR q) (z : ℂ) : AnalyticAt ℂ r.1 z := (LR_ent hq r).analyticAt z
theorem LR_zero_of (hq : 1 < q) {r : LR q} (h : ∀ᶠ z in 𝓝 (0 : ℂ), r.1 z = 0) : r = 0 :=
  Subtype.ext (((LR_ent hq r).differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (g := 0) (analyticOnNhd_const) h)
instance [hq : Fact (1 < q)] : IsDomain (LR q) := by
  have hq := hq.out
  have : NoZeroDivisors (LR q) := ⟨fun {a b} e => by
    by_contra! z
    have h1 := (laurentRing_analyticAt hq a 0).eventually_eq_zero_or_eventually_ne_zero
    have h2 := (laurentRing_analyticAt hq b 0).eventually_eq_zero_or_eventually_ne_zero
    rcases h1 with h1 | h1
    · exact z.1 (LR_zero_of hq h1)
    rcases h2 with h2 | h2
    · exact z.2 (LR_zero_of hq h2)
    obtain ⟨s, a1, b1⟩ := ((h1.and h2).exists : ∃ s, a.1 s ≠ 0 ∧ b.1 s ≠ 0)
    exact (mul_ne_zero a1 b1) (congrFun (congrArg Subtype.val e) s)⟩
  exact NoZeroDivisors.to_isDomain _
def xm (q : ℝ) : LR q := ⟨fun s => (q : ℂ) ^ s - 1, l1_sub laurent_ofReal_cpow (l1_const 1)⟩
theorem laurentUniformizer_apply_zero : (xm q).1 0 = 0 := by simp [xm]
theorem laurentUniformizer_ne_zero (hq : 1 < q) : xm q ≠ 0 := fun e => by
  have := congrFun (congrArg Subtype.val e) 1
  have h : (q : ℂ) ^ (1 : ℂ) - 1 = 0 := this
  rw [Complex.cpow_one, sub_eq_zero] at h
  have : q = 1 := by exact_mod_cast h
  linarith
theorem exists_eq_xm_mul_of_apply_zero (hq : 1 < q) {r : LR q} (h : r.1 0 = 0) : ∃ r' : LR q, r = xm q * r' := by
  obtain ⟨P, N, hP⟩ := r.2
  have h1 : P.eval 1 = 0 := by simpa [h] using (hP 0).symm
  obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 h1
  have nz := fun s => pow_ne_zero N (ofReal_cpow_ne_zero_of_one_lt hq s)
  refine ⟨⟨fun s => Q.eval ((q : ℂ) ^ s) * (((q : ℂ) ^ s) ^ N)⁻¹, Q, N, fun s => ?_⟩, Subtype.ext (funext fun s => ?_)⟩
  · exact inv_mul_cancel_right₀ (nz s) _
  · show r.1 s = ((q : ℂ) ^ s - 1) * (Q.eval ((q : ℂ) ^ s) * (((q : ℂ) ^ s) ^ N)⁻¹)
    have := hP s
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at this
    field_simp [nz s]
    simpa [mul_comm] using this
theorem exists_pow_laurentUniformizer_not_dvd (hq : 1 < q) {r : LR q} (h : r ≠ 0) : ∃ K : ℕ, ¬ xm q ^ K ∣ r := by
  have h0 : analyticOrderAt r.1 0 ≠ ⊤ := fun e => h (LR_zero_of hq (analyticOrderAt_eq_top.1 e))
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 h0
  refine ⟨N + 1, fun ⟨t, ht⟩ => ?_⟩
  have e : r.1 = (xm q).1 ^ (N + 1) * t.1 := by rw [ht]; rfl
  have a1 := laurentRing_analyticAt hq (xm q) 0
  have e2 : analyticOrderAt r.1 0 = (N + 1) • analyticOrderAt (xm q).1 0 + analyticOrderAt t.1 0 := by
    rw [e, analyticOrderAt_mul (a1.pow _) (laurentRing_analyticAt hq t 0), analyticOrderAt_pow a1]
  have o1 : 1 ≤ analyticOrderAt (xm q).1 0 := ENat.one_le_iff_ne_zero.2 fun z =>
    (a1.analyticOrderAt_eq_zero.1 z) laurentUniformizer_apply_zero
  have : ((N + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt r.1 0 := by
    rw [e2]
    calc ((N + 1 : ℕ) : ℕ∞) = (N + 1) • (1 : ℕ∞) := by simp
      _ ≤ (N + 1) • analyticOrderAt (xm q).1 0 := by gcongr
      _ ≤ _ := le_self_add
  rw [← hN] at this
  have := ENat.coe_le_coe.1 this
  omega
end UnitaryLift.HermitianLaurentSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.HermitianLaurentSections
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalCoefficientsStatement.LocalCoefficientFormulas UnitaryLift.Pk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
instance : Fact (1 < residueCardAbove v) := ⟨q1 v⟩
abbrev EvenUnitarySectionSpace (n : ℕ) (v : V E) := LocalEvenUnitary n v → FnL n v
abbrev RR (v : V E) := LR (residueCardAbove v)
instance (priority := high) instSMulLaurentSectionFamily : SMul (RR v) (ℂ → EvenUnitarySectionSpace n v) := ⟨fun r φ s => r.1 s • φ s⟩
instance (priority := high) instMF : Module (RR v) (ℂ → EvenUnitarySectionSpace n v) where
  one_smul φ := funext fun s => one_smul ℂ (φ s)
  mul_smul a b φ := funext fun s => mul_smul (a.1 s) (b.1 s) (φ s)
  smul_zero a := funext fun s => smul_zero (a.1 s)
  smul_add a φ φ' := funext fun s => smul_add (a.1 s) (φ s) (φ' s)
  add_smul a b φ := funext fun s => add_smul (a.1 s) (b.1 s) (φ s)
  zero_smul φ := funext fun s => zero_smul ℂ (φ s)
def Th (s : ℂ) : EvenUnitarySectionSpace n v →ₗ[ℂ] EvenUnitarySectionSpace n v where
  toFun G := fun x g => (LocalSiegelHeight x : ℂ) ^ s * (abA g : ℂ) ^ s * G x g
  map_add' a b := by funext x g; simp [mul_add]
  map_smul' c a := by funext x g; simp; ring
theorem Th_zero (G : EvenUnitarySectionSpace n v) : Th 0 G = G := by funext x g; simp [Th]
theorem Th_inj (hI : IwasawaProperties n v) (s : ℂ) {G : EvenUnitarySectionSpace n v} (h : Th s G = 0) : G = 0 := by
  funext x g
  have e := congrFun (congrFun h x) g
  have h1 : (LocalSiegelHeight x : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, (ht_pos hI x).ne']
  have h2 : (abA g : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, (absDet_pos₃ g).ne']
  simpa [Th, h1, h2] using e
theorem Th_flat (hI : IwasawaProperties n v) (hS : FlatSectionProperties ψ 𝔉 Λ false) {h} (hf : FlatSec 𝔉 Λ false h) (y : ZZ 𝔉) (s : ℂ) :
    h (fun j => y j + s) = Th s (h y) := by
  funext x g
  obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 x
  rw [(hS.line h hf y s).2 a b k hk g]
  simp only [Th, LinearMap.coe_mk, AddHom.coe_mk, hI.2.2.2.1 a b k hk, boolSignComplex, absDet_mul₂]
  simp only [Bool.false_eq_true, if_false, one_mul]
  push_cast
  rw [Complex.mul_cpow_ofReal_nonneg (absDet_pos₃ g).le (absDet_pos₃ a).le, mul_comm ((abA a : ℂ) ^ s)]
variable (Λ) in
def I0 (y : ZZ 𝔉) : Submodule ℂ (EvenUnitarySectionSpace n v) where
  carrier := {G | ∃ h, FlatSec 𝔉 Λ false h ∧ h y = G}
  zero_mem' := ⟨0, Gm.flat_zero, rfl⟩
  add_mem' := fun ⟨a, ha, ea⟩ ⟨b, hb, eb⟩ => ⟨a + b, Gm.flat_add ha hb, by simp [ea, eb]⟩
  smul_mem' := fun c _ ⟨a, ha, ea⟩ => ⟨c • a, Gm.flat_smul ha c, by simp [ea]⟩
variable (Λ) in
abbrev bI (y : ZZ 𝔉) := Module.Basis.ofVectorSpace ℂ (I0 Λ y)
variable (Λ) in
abbrev FibreBasisIndex (y : ZZ 𝔉) := Module.Basis.ofVectorSpaceIndex ℂ (I0 Λ y)
variable (Λ) in
def bb (y : ZZ 𝔉) (i : FibreBasisIndex Λ y) : EvenUnitarySectionSpace n v := (bI Λ y i).1
theorem linearIndependent_bb (y : ZZ 𝔉) : LinearIndependent ℂ (bb Λ y) :=
  (bI Λ y).linearIndependent.map' (I0 Λ y).subtype (Submodule.ker_subtype _)
def HeightTwistFamily (G : EvenUnitarySectionSpace n v) : ℂ → EvenUnitarySectionSpace n v := fun s => Th s G
variable (Λ) in
def FlatFamilySpan (y : ZZ 𝔉) : Submodule (RR v) (ℂ → EvenUnitarySectionSpace n v) := Submodule.span (RR v) (Set.range fun i => HeightTwistFamily (bb Λ y i))
theorem smul_at (r : RR v) (φ : ℂ → EvenUnitarySectionSpace n v) (s) : (r • φ) s = r.1 s • φ s := rfl
def cR (c : ℂ) : RR v := ⟨fun _ => c, l1_const c⟩
theorem exists_finsupp_coord_of_mem_VV {y : ZZ 𝔉} {φ} (h : φ ∈ FlatFamilySpan Λ y) : ∃ c : FibreBasisIndex Λ y →₀ RR v,
    φ = fun s => Th s (∑ i ∈ c.support, (c i).1 s • bb Λ y i) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  refine ⟨c, funext fun s => ?_⟩
  simp only [Finsupp.sum, Finset.sum_apply, smul_at, map_sum, map_smul, HeightTwistFamily]
theorem Th_sum_smul_bb_mem_VV (y : ZZ 𝔉) {T : Finset (FibreBasisIndex Λ y)} (c : FibreBasisIndex Λ y → RR v) :
    (fun s => Th (n := n) (v := v) s (∑ i ∈ T, (c i).1 s • bb Λ y i)) ∈ FlatFamilySpan Λ y := by
  have : (fun s => Th (n := n) (v := v) s (∑ i ∈ T, (c i).1 s • bb Λ y i)) = ∑ i ∈ T, c i • HeightTwistFamily (bb Λ y i) := by
    funext s; simp only [Finset.sum_apply, smul_at, map_sum, map_smul, HeightTwistFamily]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
theorem flatSection_mem_flatFamilySpan (hI : IwasawaProperties n v) (hS : FlatSectionProperties ψ 𝔉 Λ false) {y : ZZ 𝔉} {h} (hf : FlatSec 𝔉 Λ false h) :
    (fun s => h fun j => y j + s) ∈ FlatFamilySpan Λ y := by
  let G : I0 Λ y := ⟨h y, h, hf, rfl⟩
  have e : ∀ s, h (fun j => y j + s) = Th s (∑ i ∈ ((bI Λ y).repr G).support, (cR (v := v) ((bI Λ y).repr G i)).1 s • bb Λ y i) := fun s => by
    rw [Th_flat hI hS hf y s]
    congr 1
    have := congrArg (I0 Λ y).subtype ((bI Λ y).linearCombination_repr G)
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul] at this
    exact this.symm
  simp only [e]
  exact Th_sum_smul_bb_mem_VV y _
theorem coord_zero {y : ZZ 𝔉} {T : Finset (FibreBasisIndex Λ y)} {a : FibreBasisIndex Λ y → ℂ} (h : ∑ i ∈ T, a i • bb Λ y i = 0) :
    ∀ i ∈ T, a i = 0 := linearIndependent_iff'.1 (linearIndependent_bb y) T a h
theorem VV_eq_zero_of_vanish_on_halfPlane (hI : IwasawaProperties n v) {y : ZZ 𝔉} {φ} (h : φ ∈ FlatFamilySpan Λ y) {c X : ℝ} (hc : c ≠ 0)
    (h0 : ∀ s : ℂ, X < c * s.re → φ s = 0) : φ = 0 := by
  obtain ⟨a, rfl⟩ := exists_finsupp_coord_of_mem_VV h
  have : ∀ i ∈ a.support, a i = 0 := fun i hi => Subtype.ext (SymplecticTransfer.LF.eq_of_half (LR_ent (q1 v) _)
    (differentiable_const 0) c X hc fun s hs => coord_zero (Th_inj hI s (h0 s hs)) i hi)
  funext s
  show Th s _ = 0
  rw [Finset.sum_eq_zero fun i hi => by rw [this i hi]; exact zero_smul ℂ _, map_zero]
theorem div_aux {ι : Type} (K : ℕ) : ∀ c : ι →₀ RR v, (∃ i, ¬ xm (residueCardAbove v) ^ K ∣ c i) →
    ∃ (k : ℕ) (c' : ι →₀ RR v), (∀ i, c i = xm (residueCardAbove v) ^ k * c' i) ∧ ∃ i, (c' i).1 0 ≠ 0 := by
  classical
  induction K with
  | zero => rintro c ⟨i, hi⟩; simp at hi
  | succ K ih =>
    intro c hc
    by_cases h : ∃ i, (c i).1 0 ≠ 0
    · exact ⟨0, c, by simp, h⟩
    push Not at h
    choose dv hdv using fun i => exists_eq_xm_mul_of_apply_zero (q1 v) (h i)
    let c1 : ι →₀ RR v := Finsupp.onFinset c.support dv fun i hi => by
      by_contra z
      have : c i = 0 := by simpa using z
      exact hi ((mul_eq_zero.1 ((hdv i).symm.trans this)).resolve_left (laurentUniformizer_ne_zero (q1 v)))
    obtain ⟨i, hi⟩ := hc
    obtain ⟨k, c', e, i', hi'⟩ := ih c1 ⟨i, fun ⟨t, ht⟩ => hi ⟨t, by
      rw [hdv i, show dv i = c1 i from rfl, ht]; ring⟩⟩
    exact ⟨k + 1, c', fun i => by rw [hdv i, show dv i = c1 i from rfl, e i]; ring, i', hi'⟩
theorem exists_eq_xm_pow_smul_of_ne_zero {y : ZZ 𝔉} {φ} (h : φ ∈ FlatFamilySpan Λ y) (h0 : φ ≠ 0) :
    ∃ (k : ℕ), ∃ φ' ∈ FlatFamilySpan Λ y, φ = xm (residueCardAbove v) ^ k • φ' ∧ φ' 0 ≠ 0 := by
  classical
  obtain ⟨a, rfl⟩ := exists_finsupp_coord_of_mem_VV h
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! z
    exact h0 (funext fun s => by simp [show a = 0 from Finsupp.ext z])
  obtain ⟨K, hK⟩ := exists_pow_laurentUniformizer_not_dvd (q1 v) hi
  obtain ⟨k, c', e, i', hi'⟩ := div_aux K a ⟨i, hK⟩
  have ea : ∀ s, ∑ i ∈ a.support, (a i).1 s • bb Λ y i = ((xm (residueCardAbove v) ^ k).1 s) • ∑ i ∈ a.support ∪ c'.support, (c' i).1 s • bb Λ y i := fun s => by
    rw [Finset.smul_sum]
    have : ∑ i ∈ a.support, (a i).1 s • bb Λ y i = ∑ i ∈ a.support ∪ c'.support, (a i).1 s • bb Λ y i :=
      Finset.sum_subset Finset.subset_union_left fun i _ hi => by simp [Finsupp.notMem_support_iff.1 hi]
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e i, smul_smul]; rfl
  refine ⟨k, _, Th_sum_smul_bb_mem_VV (T := a.support ∪ c'.support) y c', funext fun s => ?_, fun z => ?_⟩
  · simp only [smul_at, ea, map_smul]
  · have z' : ∑ i ∈ a.support ∪ c'.support, (c' i).1 0 • bb Λ y i = 0 := by
      simpa [Th_zero] using z
    refine hi' (coord_zero z' i' ?_)
    exact Finset.mem_union_right _ (Finsupp.mem_support_iff.2 fun e0 => hi' (by rw [e0]; rfl))
end UnitaryLift.HermitianLaurentSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.HermitianLaurentSections
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalCoefficientsStatement.LocalCoefficientFormulas UnitaryLift.Pk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
def rtF (x : LocalEvenUnitary n v) (φ : ℂ → EvenUnitarySectionSpace n v) : ℂ → EvenUnitarySectionSpace n v := fun s => rt x (φ s)
theorem rightTranslateFamily_add (x : LocalEvenUnitary n v) (φ φ') : rtF x (φ + φ') = rtF x φ + rtF x φ' := by
  funext s; exact rightTranslate_add _ _ _
theorem rightTranslateFamily_laurent_smul (x : LocalEvenUnitary n v) (r : RR v) (φ) : rtF x (r • φ) = r • rtF x φ := by
  funext s; exact rightTranslate_smul _ _ _
theorem rightTranslateFamily_zero (x : LocalEvenUnitary n v) : rtF x (0 : ℂ → EvenUnitarySectionSpace n v) = 0 := by
  funext s t; rfl
def laurentRestrictToLine (y : ZZ 𝔉) {ρ : ZZ 𝔉 → ℂ} (h : LocalFactorsTheory.Laurent (residueCardAbove v) ρ) : RR v := ⟨fun s => ρ fun j => y j + s, LF.line (q1 v) h y⟩
theorem laurentRestrictToLine_ne_zero (y : ZZ 𝔉) {ρ : ZZ 𝔉 → ℂ} (h : LocalFactorsTheory.Laurent (residueCardAbove v) ρ) (h0 : NonzeroOnDiagonalLines ρ) : laurentRestrictToLine y h ≠ 0 := fun e => by
  obtain ⟨s, hs⟩ := h0 y
  exact hs (congrFun (congrArg Subtype.val e) s)
def aM (y : ZZ 𝔉) {m : ℕ} (ρ : Fin m → ZZ 𝔉 → ℂ) (f : Fin m → ZZ 𝔉 → EvenUnitarySectionSpace n v) : ℂ → EvenUnitarySectionSpace n v :=
  fun s => ∑ l, ρ l (fun j => y j + s) • f l (fun j => y j + s)
variable (Λ) in
def IsGen (y : ZZ 𝔉) (a : ℂ → EvenUnitarySectionSpace n v) : Prop := ∃ (f' : ZZ 𝔉 → EvenUnitarySectionSpace n v) (D : ZZ 𝔉 → ℂ) (m : ℕ)
  (ρ : Fin m → ZZ 𝔉 → ℂ) (f : Fin m → ZZ 𝔉 → EvenUnitarySectionSpace n v), FlatSec 𝔉 Λ true f' ∧ IsIntertwiningExpansion₂ 𝔉 Λ true f' D ρ f ∧ a = aM y ρ f
variable (Λ) in
def AA (y : ZZ 𝔉) : Submodule (RR v) (ℂ → EvenUnitarySectionSpace n v) := Submodule.span (RR v) {a | IsGen Λ y a}
theorem sum_flatSection_mem_flatFamilySpan (hI : IwasawaProperties n v) (hS : FlatSectionProperties ψ 𝔉 Λ false) {y : ZZ 𝔉} {ι : Type} [Fintype ι] (r : ι → RR v)
    {h : ι → ZZ 𝔉 → EvenUnitarySectionSpace n v} (hf : ∀ l, FlatSec 𝔉 Λ false (h l)) :
    (fun s => ∑ l, (r l).1 s • h l fun j => y j + s) ∈ FlatFamilySpan Λ y := by
  have : (fun s => ∑ l, (r l).1 s • h l fun j => y j + s) = ∑ l, r l • fun s => h l fun j => y j + s := by
    funext s; simp only [Finset.sum_apply, smul_at]
  rw [this]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (flatSection_mem_flatFamilySpan hI hS (hf l))
theorem mem_flatFamilySpan_of_isGenerator (hI : IwasawaProperties n v) (hS : FlatSectionProperties ψ 𝔉 Λ false) {y : ZZ 𝔉} {a} (h : IsGen Λ y a) : a ∈ FlatFamilySpan Λ y := by
  obtain ⟨f', D, m, ρ, f, -, hM, rfl⟩ := h
  exact sum_flatSection_mem_flatFamilySpan hI hS (fun l => laurentRestrictToLine y (hM.2.2.1 l).1) fun l => (hM.2.2.1 l).2
theorem AA_le_VV (hI : IwasawaProperties n v) (hS : FlatSectionProperties ψ 𝔉 Λ false) {y : ZZ 𝔉} : AA Λ y ≤ FlatFamilySpan Λ y :=
  Submodule.span_le.2 fun _ h => mem_flatFamilySpan_of_isGenerator hI hS h
theorem exists_eq_sum_flatSec_of_mem_VV {y : ZZ 𝔉} {φ} (h : φ ∈ FlatFamilySpan Λ y) (hI : IwasawaProperties n v) (hS : FlatSectionProperties ψ 𝔉 Λ false) : ∃ (J : ℕ) (c : Fin J → RR v) (g : Fin J → ZZ 𝔉 → EvenUnitarySectionSpace n v),
    (∀ j, FlatSec 𝔉 Λ false (g j)) ∧ φ = fun s => ∑ j, (c j).1 s • g j fun i => y i + s := by
  have le : FlatFamilySpan Λ y ≤ Submodule.span (RR v) {φ | ∃ g, FlatSec 𝔉 Λ false g ∧ φ = fun s => g fun j => y j + s} :=
    Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨g, hg, e⟩ := (bI Λ y i).2
      exact Submodule.subset_span ⟨g, hg, funext fun s => by
        rw [Th_flat hI hS hg y s, e]; rfl⟩)
  obtain ⟨J, c, g, rfl⟩ := Submodule.mem_span_set'.1 (le h)
  choose g' hg e using fun j => (g j).2
  refine ⟨J, c, g', hg, funext fun s => ?_⟩
  simp only [Finset.sum_apply, smul_at, e]
theorem rightTranslateFamily_mem_flatFamilySpan (hI : IwasawaProperties n v) (hS : FlatSectionProperties ψ 𝔉 Λ false) {y : ZZ 𝔉} (x : LocalEvenUnitary n v) {φ} (h : φ ∈ FlatFamilySpan Λ y) :
    rtF x φ ∈ FlatFamilySpan Λ y := by
  obtain ⟨J, c, g, hg, rfl⟩ := exists_eq_sum_flatSec_of_mem_VV h hI hS
  have e : rtF x (fun s => ∑ j, (c j).1 s • g j fun i => y i + s) =
      ∑ j, c j • rtF x fun s => g j fun i => y i + s := by
    funext s t
    simp [rtF, rightTranslate_apply₂, smul_at, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  obtain ⟨m, ρ, f', hl, he⟩ := hS.tr _ (hg j) x
  have : rtF x (fun s => g j fun i => y i + s) = fun s => ∑ l, (laurentRestrictToLine y (hl l).1).1 s • f' l fun i => y i + s := by
    funext s; exact he _
  rw [this]
  exact sum_flatSection_mem_flatFamilySpan hI hS _ fun l => (hl l).2
end UnitaryLift.HermitianLaurentSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.HermitianLaurentSections
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalCoefficientsStatement.LocalCoefficientFormulas UnitaryLift.Pk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem laurent_mul_smul_family (a b : RR v) (φ : ℂ → EvenUnitarySectionSpace n v) : (a * b) • φ = a • b • φ := funext fun s => mul_smul (a.1 s) (b.1 s) (φ s)
theorem laurent_smul_family_comm (a b : RR v) (φ : ℂ → EvenUnitarySectionSpace n v) : a • b • φ = b • a • φ := funext fun s => smul_comm (a.1 s) (b.1 s) (φ s)
theorem Mint_mul_eq_Mint_rt (f : EvenUnitarySectionSpace n v) (x x' : LocalEvenUnitary n v) (a) : SiegelIntertwiningIntegral f (x' * x) a = SiegelIntertwiningIntegral (rt x f) x' a := by
  simp [SiegelIntertwiningIntegral, rightTranslate_apply₂, mul_assoc]
theorem RR_finset_prod_apply {ι : Type} (t : Finset ι) (d : ι → RR v) (s : ℂ) : (∏ l ∈ t, d l).1 s = ∏ l ∈ t, (d l).1 s := by
  have := map_prod (RR v).subtype d t
  simp only [Subring.subtype_apply] at this
  rw [this, Finset.prod_apply]
theorem exists_smul_rightTranslate_generator_mem (hI : IwasawaProperties n v) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} {B : ℝ} (hB : ∀ j, |(y j).re| ≤ B)
    {a} (ha : IsGen Λ y a) (x : LocalEvenUnitary n v) : ∃ p : RR v, p ≠ 0 ∧ p • rtF x a ∈ AA Λ y := by
  classical
  obtain ⟨f', D, m, ρ, f, hf', hM, rfl⟩ := ha
  have hS := (hA false).2
  obtain ⟨m', ρ', g, hl, he⟩ := (hA true).2.tr f' hf' x
  have : ∀ l, ∃ (D : ZZ 𝔉 → ℂ) (m : ℕ) (ρ : Fin m → ZZ 𝔉 → ℂ) (f : Fin m → ZZ 𝔉 → EvenUnitarySectionSpace n v),
      IsIntertwiningExpansion₂ 𝔉 Λ true (g l) D ρ f := fun l => by
    obtain ⟨D, m, ρ, f, h⟩ := hRat Λ hA true (g l) (hl l).2; exact ⟨D, m, ρ, f, h⟩
  choose Dl ml ρl fl hMl using this
  let d : Fin m' → RR v := fun l => laurentRestrictToLine y (hMl l).1
  refine ⟨∏ l, d l, Finset.prod_ne_zero_iff.2 fun l _ => laurentRestrictToLine_ne_zero y (hMl l).1 (hMl l).2.1, ?_⟩
  let t : Fin m' → RR v := fun l => laurentRestrictToLine y hM.1 * laurentRestrictToLine y (hl l).1 * ∏ l' ∈ Finset.univ.erase l, d l'
  have hal : ∀ l, aM y (ρl l) (fl l) ∈ AA Λ y := fun l =>
    Submodule.subset_span ⟨g l, Dl l, ml l, ρl l, fl l, (hl l).2, hMl l, rfl⟩
  obtain ⟨X0, h0⟩ := hM.2.2.2 B
  choose Xl hXl using fun l => (hMl l).2.2.2 B
  let X : ℝ := |X0| + ∑ l, |Xl l|
  have hX0 : X0 ≤ X := (le_abs_self _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hXl' : ∀ l, Xl l ≤ X := fun l => (le_abs_self _).trans ((Finset.single_le_sum (f := fun l => |Xl l|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans (le_add_of_nonneg_left (abs_nonneg _)))
  have e : (∏ l, d l) • rtF x (aM y ρ f) = ∑ l, t l • aM y (ρl l) (fl l) := by
    have m1 : (∏ l, d l) • rtF x (aM y ρ f) - ∑ l, t l • aM y (ρl l) (fl l) ∈ FlatFamilySpan Λ y :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (rightTranslateFamily_mem_flatFamilySpan hI hS x (mem_flatFamilySpan_of_isGenerator hI hS ⟨f', D, m, ρ, f, hf', hM, rfl⟩)))
        (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (AA_le_VV hI hS (hal l)))
    refine sub_eq_zero.1 (VV_eq_zero_of_vanish_on_halfPlane hI m1 (c := -1) (X := X) (by norm_num) fun s hs => ?_)
    have sg : dualSignReal true = -1 := by simp [dualSignReal]
    have hs0 : X0 < dualSignReal true * s.re := by rw [sg]; linarith
    have hsl : ∀ l, Xl l < dualSignReal true * s.re := fun l => by rw [sg]; linarith [hXl' l]
    funext x' a'
    set z : ZZ 𝔉 := fun j => y j + s with hz
    let Mi : Fin m' → ℂ := fun l => SiegelIntertwiningIntegral (g l z) x' a'
    have k1 : ∑ l', ρ l' z * f l' z (x' * x) a' = D z * SiegelIntertwiningIntegral (f' z) (x' * x) a' :=
      (h0 y hB s hs0 (x' * x) a').2.symm
    have k2 : ∀ l, ∑ l', ρl l l' z * fl l l' z x' a' = Dl l z * Mi l := fun l =>
      (hXl l y hB s (hsl l) x' a').2.symm
    have k3 : SiegelIntertwiningIntegral (f' z) (x' * x) a' = ∑ l, ρ' l z * Mi l := by
      rw [Mint_mul_eq_Mint_rt, he z]
      simp only [SiegelIntertwiningIntegral, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Mi]
      rw [integral_finset_sum _ fun l _ => ((hXl l y hB s (hsl l) _ _).1).const_mul _]
      exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    have L : ((∏ l, d l) • rtF x (aM y ρ f)) s x' a' = (∏ l, Dl l z) * (D z * ∑ l, ρ' l z * Mi l) := by
      rw [smul_at, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, RR_finset_prod_apply, ← k3, ← k1]
      simp only [rtF, aM, rightTranslate_apply₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    have R : (∑ l, t l • aM y (ρl l) (fl l)) s x' a' = ∑ l, D z * ρ' l z * (∏ l' ∈ Finset.univ.erase l, Dl l' z) * (Dl l z * Mi l) := by
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_at, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← k2]
      simp only [aM, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      show (laurentRestrictToLine y hM.1).1 s * (laurentRestrictToLine y (hl l).1).1 s * (∏ l' ∈ Finset.univ.erase l, d l').1 s = _
      rw [RR_finset_prod_apply]; rfl
    show ((∏ l, d l) • rtF x (aM y ρ f) - ∑ l, t l • aM y (ρl l) (fl l)) s x' a' = (0 : ℂ)
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, L, R, sub_eq_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    ring
  rw [e]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hal l)
variable (Λ) in
def Sat (y : ZZ 𝔉) : Submodule (RR v) (ℂ → EvenUnitarySectionSpace n v) where
  carrier := {b | b ∈ FlatFamilySpan Λ y ∧ ∃ p : RR v, p ≠ 0 ∧ p • b ∈ AA Λ y}
  zero_mem' := ⟨zero_mem _, 1, one_ne_zero, by simp⟩
  add_mem' := fun {a b} ⟨ha, p, p0, hp⟩ ⟨hb, p', p0', hp'⟩ => ⟨add_mem ha hb, p * p', mul_ne_zero p0 p0', by
    have e : (p * p') • (a + b) = p' • (p • a) + p • (p' • b) := by
      rw [smul_add, laurent_mul_smul_family p p' a, laurent_smul_family_comm p p' a, laurent_mul_smul_family p p' b]
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ hp) (Submodule.smul_mem _ _ hp')⟩
  smul_mem' := fun c b ⟨hb, p, p0, hp⟩ => ⟨Submodule.smul_mem _ _ hb, p, p0, by
    rw [laurent_smul_family_comm]; exact Submodule.smul_mem _ _ hp⟩
theorem rtF_mem_Sat_of_mem_AA (hI : IwasawaProperties n v) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} {B : ℝ} (hB : ∀ j, |(y j).re| ≤ B)
    (x : LocalEvenUnitary n v) {u} (hu : u ∈ AA Λ y) : rtF x u ∈ Sat Λ y := by
  induction hu using Submodule.span_induction with
  | mem a h =>
    obtain ⟨p, p0, hp⟩ := exists_smul_rightTranslate_generator_mem hI hA hRat hB h x
    exact ⟨rightTranslateFamily_mem_flatFamilySpan hI (hA false).2 x (mem_flatFamilySpan_of_isGenerator hI (hA false).2 h), p, p0, hp⟩
  | zero => rw [rightTranslateFamily_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [rightTranslateFamily_add]; exact add_mem ha hb
  | smul c a _ ha => rw [rightTranslateFamily_laurent_smul]; exact Submodule.smul_mem _ _ ha
theorem rightTranslateFamily_mem_saturation (hI : IwasawaProperties n v) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} {B : ℝ} (hB : ∀ j, |(y j).re| ≤ B)
    (x : LocalEvenUnitary n v) {b} (hb : b ∈ Sat Λ y) : rtF x b ∈ Sat Λ y := by
  obtain ⟨h1, p, p0, hp⟩ := hb
  have h2 := rtF_mem_Sat_of_mem_AA hI hA hRat hB x hp
  rw [rightTranslateFamily_laurent_smul] at h2
  obtain ⟨-, p', p0', hp'⟩ := h2
  exact ⟨rightTranslateFamily_mem_flatFamilySpan hI (hA false).2 x h1, p' * p, mul_ne_zero p0' p0, by rwa [laurent_mul_smul_family]⟩
end UnitaryLift.HermitianLaurentSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.HermitianLaurentSections
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalCoefficientsStatement.LocalCoefficientFormulas UnitaryLift.Pk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem familyParameter_add_zero (y : ZZ 𝔉) : (fun j => y j + (0 : ℂ)) = y := by simp
theorem isSec_apply_zero_of_mem_VV (hI : IwasawaProperties n v) (hS : FlatSectionProperties ψ 𝔉 Λ false) {y : ZZ 𝔉} {b} (hb : b ∈ FlatFamilySpan Λ y) :
    IsSec (WhittakerModelOverPlaces 𝔉 ψ false y) 0 (b 0) := by
  obtain ⟨J, c, g, hg, rfl⟩ := exists_eq_sum_flatSec_of_mem_VV hb hI hS
  simp only [familyParameter_add_zero]
  have := sec_sum (P := WhittakerModelOverPlaces 𝔉 ψ false y) (s := 0) Finset.univ (f := fun j => g j y)
    (fun j => by have := hS.mem _ (hg j) y; simpa using this) fun j => (c j).1 0
  exact this
variable (Λ) in
def P0 (y : ZZ 𝔉) : Submodule ℂ (FnL n v) where
  carrier := {W | ∃ b ∈ Sat Λ y, b 0 1 = W}
  zero_mem' := ⟨0, zero_mem _, rfl⟩
  add_mem' := fun ⟨a, ha, ea⟩ ⟨b, hb, eb⟩ => ⟨a + b, add_mem ha hb, by simp [ea, eb]⟩
  smul_mem' := fun c _ ⟨a, ha, ea⟩ => ⟨cR c • a, Submodule.smul_mem _ _ ha, by
    rw [← ea]; rfl⟩
theorem P0_le (hI : IwasawaProperties n v) (hS : FlatSectionProperties ψ 𝔉 Λ false) {y : ZZ 𝔉} : P0 Λ y ≤ WhittakerModelOverPlaces 𝔉 ψ false y := by
  rintro W ⟨b, hb, rfl⟩
  exact (isSec_apply_zero_of_mem_VV hI hS hb.1).1 1
theorem rInv_P0 (hI : IwasawaProperties n v) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} {B : ℝ} (hB : ∀ j, |(y j).re| ≤ B) :
    IsRightInvariantSpace (P0 Λ y) := by
  rintro a W ⟨b, hb, rfl⟩
  have h1 := rightTranslateFamily_mem_saturation hI hA hRat hB (mH a) hb
  have h2 := (isSec_apply_zero_of_mem_VV hI (hA false).2 hb.1).2.1 a 0 1
  rw [siegelUnipotent_zero₄, mul_one, mul_one] at h2
  have c0 : ((abA a : ℂ) ^ ((0 : ℂ) + n / 2)) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, (absDet_pos₃ a).ne']
  refine ⟨cR ((abA a : ℂ) ^ ((0 : ℂ) + n / 2))⁻¹ • rtF (mH a) b, Submodule.smul_mem _ _ h1, ?_⟩
  show ((abA a : ℂ) ^ ((0 : ℂ) + n / 2))⁻¹ • (b 0 (1 * mH a)) = _
  rw [one_mul, h2, smul_smul, inv_mul_cancel₀ c0, one_smul]
theorem exists_gen (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) (y : ZZ 𝔉) :
    ∃ a, IsGen Λ y a ∧ a ≠ 0 := by
  obtain ⟨W, hW, W0⟩ := (Submodule.ne_bot_iff _).1 ((hA false).1.good y).ne
  obtain ⟨F0, hF0, rfl⟩ := (hA false).1.surj y W hW
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 W0
  have hF1 : (fun z => dualWhittakerFunction₂ (F0 z)) ∈ flatWhittakerFamilies 𝔉 Λ true := (hA false).1.dual F0 hF0
  obtain ⟨f', hf', hopn, -⟩ := (hA true).2.opn _ hF1
  obtain ⟨D, m, ρ, f, hM⟩ := hRat Λ hA true f' hf'
  refine ⟨aM y ρ f, ⟨f', D, m, ρ, f, hf', hM, rfl⟩, fun z => ?_⟩
  obtain ⟨s, hs⟩ := hM.2.1 y
  have v1 := val_all (hA false).1 (hA false).2 hF0 hopn hM (fun j => y j + s) (cS n _ * a₀)
  have e0 : ∑ l, ρ l (fun j => y j + s) * f l (fun j => y j + s) 1 (cS n _ * a₀) = 0 := by
    have := congrFun (congrFun (congrFun z s) 1) (cS n _ * a₀)
    simpa [aM, Finset.sum_apply] using this
  rw [e0, ← mul_assoc, cS_sq, one_mul] at v1
  have l2 := (hA false).1.line F0 hF0 y s a₀
  rw [l2] at v1
  have h1 : (abA a₀ : ℂ) ^ (boolSignComplex false * s) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, (absDet_pos₃ a₀).ne']
  exact (mul_ne_zero hs (mul_ne_zero h1 ha₀)) v1.symm
theorem P0_ne (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} {B : ℝ} (hB : ∀ j, |(y j).re| ≤ B) :
    P0 Λ y ≠ ⊥ := by
  obtain ⟨a, ha, a0⟩ := exists_gen hI hJ hA hRat y
  have hS := (hA false).2
  obtain ⟨k, φ, hφ, e, h0⟩ := exists_eq_xm_pow_smul_of_ne_zero (mem_flatFamilySpan_of_isGenerator hI hS ha) a0
  have hSat : φ ∈ Sat Λ y := ⟨hφ, xm (residueCardAbove v) ^ k, pow_ne_zero _ (laurentUniformizer_ne_zero (q1 v)), by
    rw [← e]; exact Submodule.subset_span ha⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine (Submodule.ne_bot_iff _).2 ⟨φ 0 x, ⟨rtF x φ, rightTranslateFamily_mem_saturation hI hA hRat hB x hSat, ?_⟩, hx⟩
  show φ 0 (1 * x) = _
  rw [one_mul]
theorem P0_eq (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} (hy : ∀ j, (y j).re = 0) :
    P0 Λ y = WhittakerModelOverPlaces 𝔉 ψ false y := by
  have hB : ∀ j, |(y j).re| ≤ 0 := fun j => by simp [hy j]
  exact (whittakerModelOverPlaces_irr hJ hy _ (P0_le hI (hA false).2) (rInv_P0 hI hA hRat hB)).resolve_left (P0_ne hI hJ hA hRat hB)
end UnitaryLift.HermitianLaurentSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.HermitianLaurentSections
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalCoefficientsStatement.LocalCoefficientFormulas UnitaryLift.Pk
theorem rightTranslate_sum_cosets_eq_self {L : Type} [Group L] (J : Subgroup L) (H : Subgroup J) [Fintype (J ⧸ H)] (G : L → ℂ)
    (hG : ∀ u ∈ H, rt u.1 G = G) {j : L} (hj : j ∈ J) :
    rt j (∑ c : J ⧸ H, rt (c.out).1 G) = ∑ c : J ⧸ H, rt (c.out).1 G := by
  let j' : J := ⟨j, hj⟩
  have e : ∀ c : J ⧸ H, rt j (rt (c.out).1 G) = rt ((j' • c).out).1 G := fun c => by
    rw [← rightTranslate_mul₂]
    have e1 : (QuotientGroup.mk ((j' • c).out) : J ⧸ H) = QuotientGroup.mk (j' * c.out) := by
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    have hu := QuotientGroup.eq.1 e1
    have e2 : j = ((j' • c).out).1 * (((j' • c).out)⁻¹ * (j' * c.out)).1 * ((c.out).1)⁻¹ := by
      simp [j']
    have e3 : j * (c.out).1 = ((j' • c).out).1 * (((j' • c).out)⁻¹ * (j' * c.out)).1 := by
      simp [j']
    rw [e3, rightTranslate_mul₂, hG _ hu]
  have e4 : rt j (∑ c : J ⧸ H, rt (c.out).1 G) = ∑ c : J ⧸ H, rt j (rt (c.out).1 G) := by
    funext g; simp [rightTranslate_apply₂, Finset.sum_apply]
  rw [e4, Finset.sum_congr rfl fun c _ => e c]
  exact Equiv.sum_comp (MulAction.toPerm j') fun c : J ⧸ H => rt (c.out).1 G
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
def stZ (G : ZZ 𝔉 → FnL n v) : Subgroup (LocalSiegelLevi n v) := ⨅ z, stab (G z)
theorem mem_whittakerFamilyStabilizer_iff {G : ZZ 𝔉 → FnL n v} {h} : h ∈ stZ G ↔ ∀ z, rt h (G z) = G z := by
  simp [stZ, Subgroup.mem_iInf, mem_stab]
theorem isOpen_whittakerFamilyStabilizer (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ false) {G} (hG : G ∈ flatWhittakerFamilies 𝔉 Λ false) : IsOpen (stZ G : Set (LocalSiegelLevi n v)) := by
  convert hF.lev G hG using 1
  ext h; exact mem_whittakerFamilyStabilizer_iff
theorem sec_K {P : Submodule ℂ (FnL n v)} {f} (h : IsSec P 0 f) {k : LocalSiegelLevi n v} (hk : k ∈ SemilocalIntegralGL (Fin n) v) :
    f (mH k) = rt k (f 1) := by
  have := h.2.1 k 0 1
  rw [siegelUnipotent_zero₄, mul_one, mul_one] at this
  rw [this, absDet_eq_one_of_mem_integralGL hk]; simp
theorem avg_step (hI : IwasawaProperties n v) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} {B : ℝ} (hB : ∀ j, |(y j).re| ≤ B)
    {J : Subgroup (LocalSiegelLevi n v)} (Jc : IsCompact (J : Set (LocalSiegelLevi n v))) (JK : J ≤ SemilocalIntegralGL (Fin n) v) {b} (hb : b ∈ Sat Λ y)
    (hW : ∀ j ∈ J, rt j (b 0 1) = b 0 1) : ∃ b' ∈ Sat Λ y, ∃ N : ℕ, N ≠ 0 ∧ b' 0 1 = (N : ℂ) • b 0 1 ∧
      ∃ (m : ℕ) (c : Fin m → RR v) (G : Fin m → ZZ 𝔉 → FnL n v), (∀ i, G i ∈ flatWhittakerFamilies 𝔉 Λ false ∧
        ∀ z, ∀ j ∈ J, rt j (G i z) = G i z) ∧ ∀ s, b' s 1 = ∑ i, (c i).1 s • G i fun j => y j + s := by
  classical
  have hS := (hA false).2
  have hF := (hA false).1
  obtain ⟨m, c, g, hg, e⟩ := exists_eq_sum_flatSec_of_mem_VV hb.1 hI hS
  let G0 : Fin m → ZZ 𝔉 → FnL n v := fun i z => g i z 1
  have hG0 : ∀ i, G0 i ∈ flatWhittakerFamilies 𝔉 Λ false := fun i => (hg i).2.1 1 (one_mem _)
  let U : Subgroup (LocalSiegelLevi n v) := ⨅ i, stZ (G0 i)
  have Uo : IsOpen (U : Set (LocalSiegelLevi n v)) := by
    have : (U : Set (LocalSiegelLevi n v)) = ⋂ i, (stZ (G0 i) : Set (LocalSiegelLevi n v)) := by simp [U, Subgroup.coe_iInf]
    rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_whittakerFamilyStabilizer hF (hG0 i)
  let H : Subgroup J := U.subgroupOf J
  have Ho : IsOpen (H : Set J) := Uo.preimage continuous_subtype_val
  have : CompactSpace J := isCompact_iff_compactSpace.1 Jc
  have : Finite (J ⧸ H) := Subgroup.quotient_finite_of_isOpen H Ho
  have := Fintype.ofFinite (J ⧸ H)
  let t : J ⧸ H → LocalSiegelLevi n v := fun c => (c.out).1
  have ht : ∀ c, t c ∈ SemilocalIntegralGL (Fin n) v := fun c => JK (c.out).2
  have hSec : ∀ i z, IsSec ⊤ 0 (g i z) := fun i z => (hg i).1 z
  refine ⟨∑ c', rtF (mH (t c')) b, Submodule.sum_mem _ fun c' _ => rightTranslateFamily_mem_saturation hI hA hRat hB _ hb,
    Fintype.card (J ⧸ H), Fintype.card_ne_zero, ?_, m, c, fun i z => ∑ c', rt (t c') (G0 i z), fun i => ⟨?_, ?_⟩, fun s => ?_⟩
  · have : ∀ c', rtF (mH (t c')) b 0 1 = b 0 1 := fun c' => by
      show b 0 (1 * mH (t c')) = _
      rw [one_mul, sec_K (isSec_apply_zero_of_mem_VV hI hS hb.1) (ht c')]
      exact hW _ (c'.out).2
    have e5 : (∑ c', rtF (mH (t c')) b) 0 1 = ∑ c', rtF (mH (t c')) b 0 1 := by simp only [Finset.sum_apply]
    rw [e5]
    simp only [this]
    rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul ℂ]
  · change (fun z => ∑ c', rt (t c') (G0 i z)) ∈ flatWhittakerFamilies 𝔉 Λ false
    have : (fun z => ∑ c', rt (t c') (G0 i z)) = ∑ c', fun z => rt (t c') (G0 i z) := by
      funext z; simp only [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun c' _ => hF.compact_stable _ (hG0 i) _ (ht c')
  · intro z j hj
    exact rightTranslate_sum_cosets_eq_self J H (G0 i z) (fun u hu => mem_whittakerFamilyStabilizer_iff.1 (Subgroup.mem_iInf.1 (Subgroup.mem_subgroupOf.1 hu) i) z) hj
  · have : ∀ c', rtF (mH (t c')) b s 1 = ∑ i, (c i).1 s • rt (t c') (G0 i fun j => y j + s) := fun c' => by
      show b s (1 * mH (t c')) = _
      rw [one_mul, e]
      simp only [Finset.sum_apply, Pi.smul_apply, sec_K (hSec _ _) (ht c')]
      rfl
    simp only [Finset.sum_apply, this]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.smul_sum).symm
end UnitaryLift.HermitianLaurentSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.HermitianLaurentSections
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalCoefficientsStatement.LocalCoefficientFormulas UnitaryLift.Pk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem laurent_sum_apply {ι : Type} (t : Finset ι) (d : ι → RR v) (s : ℂ) : (∑ l ∈ t, d l).1 s = ∑ l ∈ t, (d l).1 s := by
  have := map_sum (RR v).subtype d t
  simp only [Subring.subtype_apply] at this
  rw [this, Finset.sum_apply]
theorem val_sum {ι : Type} [Fintype ι] (r : ι → RR v) (b : ι → ℂ → EvenUnitarySectionSpace n v) (s : ℂ) :
    (∑ t, r t • b t) s 1 = ∑ t, (r t).1 s • b t s 1 := by
  simp only [Finset.sum_apply]; rfl
def FixedFlatWhittaker (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉) (J : Subgroup (LocalSiegelLevi n v)) : Submodule ℂ (ZZ 𝔉 → FnL n v) where
  carrier := {F | F ∈ flatWhittakerFamilies 𝔉 Λ false ∧ ∀ z, ∀ j ∈ J, rt j (F z) = F z}
  zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun z j hj => by
    show rt j (a z + b z) = a z + b z
    rw [rightTranslate_add, ha.2 z j hj, hb.2 z j hj]⟩
  smul_mem' := fun c a ha => ⟨Submodule.smul_mem _ _ ha.1, fun z j hj => by
    show rt j (c • a z) = c • a z
    rw [rightTranslate_smul, ha.2 z j hj]⟩
theorem exists_saturated_section_nakayama (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} (hy : ∀ j, (y j).re = 0)
    {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) : ∃ b ∈ Sat Λ y, ∃ d : RR v, d.1 0 ≠ 0 ∧ ∀ s, b s 1 = d.1 s • F fun j => y j + s := by
  classical
  have hFa := (hA false).1
  have hB : ∀ j, |(y j).re| ≤ 0 := fun j => by simp [hy j]
  let J : Subgroup (LocalSiegelLevi n v) := stZ F ⊓ SemilocalIntegralGL (Fin n) v
  have Jo : IsOpen (J : Set (LocalSiegelLevi n v)) := (isOpen_whittakerFamilyStabilizer hFa hF).inter isOpen_semilocalIntegralGL
  have Jc : IsCompact (J : Set (LocalSiegelLevi n v)) :=
    isCompact_semilocalIntegralGL.of_isClosed_subset (Subgroup.isClosed_of_isOpen J Jo) inf_le_right
  obtain ⟨X, X1, X2⟩ := hFa.adm J Jo
  have : FiniteDimensional ℂ (FixedFlatWhittaker 𝔉 Λ J) := Submodule.finiteDimensional_of_le (S₂ := X) fun f hf => X2 f hf.1 hf.2
  let ε : FixedFlatWhittaker 𝔉 Λ J →ₗ[ℂ] FnL n v := LinearMap.proj y ∘ₗ (FixedFlatWhittaker 𝔉 Λ J).subtype
  let bs := Module.finBasis ℂ (LinearMap.range ε)
  set d := Module.finrank ℂ (LinearMap.range ε)
  choose Ft hFt using fun t => (bs t).2
  have hFt' : ∀ t, (Ft t).1 y = (bs t).1 := hFt
  have hline : ∀ (F' : FixedFlatWhittaker 𝔉 Λ J) (a : Fin d → ℂ), F'.1 y = ∑ t, a t • (Ft t).1 y → ∀ s,
      F'.1 (fun j => y j + s) = ∑ t, a t • (Ft t).1 fun j => y j + s := fun F' a e s => by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hFa.line _ F'.2.1 y s g, e]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hFa.line _ (Ft t).2.1 y s g]; ring
  have hexp : ∀ F' : FixedFlatWhittaker 𝔉 Λ J, ∃ a : Fin d → ℂ, ∀ s,
      F'.1 (fun j => y j + s) = ∑ t, a t • (Ft t).1 fun j => y j + s := fun F' => by
    let e : LinearMap.range ε := ⟨ε F', F', rfl⟩
    refine ⟨bs.repr e, hline F' _ ?_⟩
    have := congrArg Subtype.val (bs.sum_repr e)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    simp only [hFt']
    exact this.symm
  have hP : ∀ t, (bs t).1 ∈ P0 Λ y := fun t => by
    rw [P0_eq hI hJ hA hRat hy, ← hFt']
    exact hFa.mem _ (Ft t).2.1 y
  choose b0 hb0 eb0 using hP
  have hav := fun t => avg_step hI hA hRat hB Jc inf_le_right (hb0 t) (fun j hj => by
    rw [eb0, ← hFt']; exact (Ft t).2.2 y j hj)
  choose b1 hb1 N N0 eN m c G hG eG using hav
  have hexp2 := fun t i => hexp ⟨G t i, hG t i⟩
  choose a ha using hexp2
  have ha' : ∀ t i s, G t i (fun j => y j + s) = ∑ u, a t i u • (Ft u).1 fun j => y j + s := ha
  let Mf : Fin d → Fin d → RR v := fun t u => ∑ i, c t i * cR (a t i u)
  have hM : ∀ t s, b1 t s 1 = ∑ u, (Mf t u).1 s • (Ft u).1 fun j => y j + s := fun t s => by
    rw [eG]
    simp only [ha', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_smul, laurent_sum_apply]
    rfl
  have M0 : ∀ t u, (Mf t u).1 0 = if t = u then (N t : ℂ) else 0 := fun t => by
    have e1 := hM t 0
    rw [eN, eb0, familyParameter_add_zero] at e1
    simp only [hFt'] at e1
    have key : ∑ u, ((Mf t u).1 0 - if t = u then (N t : ℂ) else 0) • (bs u).1 = 0 := by
      have e2 : ∑ u, (if t = u then (N t : ℂ) else 0) • (bs u).1 = (N t : ℂ) • (bs t).1 := by
        rw [Finset.sum_eq_single t (fun u _ hu => by rw [if_neg (Ne.symm hu), zero_smul]) (by simp), if_pos rfl]
      have e3 : ∑ u, ((Mf t u).1 0 - if t = u then (N t : ℂ) else 0) • (bs u).1 =
          ∑ u, (Mf t u).1 0 • (bs u).1 - ∑ u, (if t = u then (N t : ℂ) else 0) • (bs u).1 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => sub_smul _ _ _
      rw [e3, ← e1, e2, sub_self]
    intro u
    have li : LinearIndependent ℂ fun t => (bs t).1 :=
      bs.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 li _ key u)
  let M : Matrix (Fin d) (Fin d) (RR v) := Matrix.of Mf
  let ev : RR v →+* ℂ := (Pi.evalRingHom (fun _ : ℂ => ℂ) 0).comp (RR v).subtype
  have d0 : (M.det).1 0 ≠ 0 := by
    have e : ev M.det = ∏ t, (N t : ℂ) := by
      rw [RingHom.map_det]
      have : ev.mapMatrix M = diagonal fun t => (N t : ℂ) := by
        ext t u
        show (Mf t u).1 0 = _
        rw [M0, diagonal_apply]
      rw [this, det_diagonal]
    have e' : (M.det).1 0 = ev M.det := rfl
    rw [e', e]
    exact Finset.prod_ne_zero_iff.2 fun t _ => Nat.cast_ne_zero.2 (N0 t)
  let b2 : Fin d → ℂ → EvenUnitarySectionSpace n v := fun u => ∑ t, M.adjugate u t • b1 t
  have hb2 : ∀ u, b2 u ∈ Sat Λ y := fun u => Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hb1 t)
  have v2 : ∀ u s, b2 u s 1 = (M.det).1 s • (Ft u).1 fun j => y j + s := fun u s => by
    simp only [b2, val_sum, hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have e : ∀ w, ∑ t, (M.adjugate u t).1 s * (Mf t w).1 s = ((M.adjugate * M) u w).1 s := fun w => by
      rw [Matrix.mul_apply, laurent_sum_apply]; rfl
    simp only [← Finset.sum_smul, e, adjugate_mul, Matrix.smul_apply, one_apply]
    rw [Finset.sum_eq_single u (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  obtain ⟨aF, haF⟩ := hexp ⟨F, hF, fun z j hj => mem_whittakerFamilyStabilizer_iff.1 hj.1 z⟩
  refine ⟨∑ u, cR (aF u) • b2 u, Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (hb2 u), M.det, d0, fun s => ?_⟩
  rw [val_sum]
  simp only [v2]
  show _ = (M.det).1 s • F fun j => y j + s
  rw [show F (fun j => y j + s) = _ from haF s, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => smul_comm _ _ _
end UnitaryLift.HermitianLaurentSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.HermitianLaurentSections
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalCoefficientsStatement.LocalCoefficientFormulas UnitaryLift.Pk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem nonzeroOnDiagonalLines_prod₂ {κ : Type} (t : Finset κ) {G : κ → ZZ 𝔉 → ℂ} (h : ∀ i, LocalFactorsTheory.Laurent (residueCardAbove v) (G i)) (h0 : ∀ i, NonzeroOnDiagonalLines (G i)) :
    NonzeroOnDiagonalLines fun z => ∏ i ∈ t, G i z := fun z₀ => by
  have : ∏ i ∈ t, laurentRestrictToLine z₀ (h i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => laurentRestrictToLine_ne_zero z₀ (h i) (h0 i)
  by_contra! e
  exact this (Subtype.ext (funext fun s => by rw [RR_finset_prod_apply]; exact e s))
theorem nonzeroOnDiagonalLines_mul₂ {e D : ZZ 𝔉 → ℂ} (he : LocalFactorsTheory.Laurent (residueCardAbove v) e) (hD : LocalFactorsTheory.Laurent (residueCardAbove v) D) (h0 : NonzeroOnDiagonalLines e) (h1 : NonzeroOnDiagonalLines D) :
    NonzeroOnDiagonalLines fun z => e z * D z := fun z₀ => by
  have : laurentRestrictToLine z₀ he * laurentRestrictToLine z₀ hD ≠ 0 := mul_ne_zero (laurentRestrictToLine_ne_zero z₀ he h0) (laurentRestrictToLine_ne_zero z₀ hD h1)
  by_contra! k
  exact this (Subtype.ext (funext fun s => k s))
theorem isIntertwiningExpansion_laurent_mul {du : Bool} {f : ZZ 𝔉 → EvenUnitarySectionSpace n v} {D : ZZ 𝔉 → ℂ} {m : ℕ} {ρ : Fin m → ZZ 𝔉 → ℂ} {f' : Fin m → ZZ 𝔉 → EvenUnitarySectionSpace n v}
    (h : IsIntertwiningExpansion₂ 𝔉 Λ du f D ρ f') {e : ZZ 𝔉 → ℂ} (he : LocalFactorsTheory.Laurent (residueCardAbove v) e) (h0 : NonzeroOnDiagonalLines e) :
    IsIntertwiningExpansion₂ 𝔉 Λ du f (fun z => e z * D z) (fun l z => e z * ρ l z) f' := by
  refine ⟨he.mul h.1, nonzeroOnDiagonalLines_mul₂ he h.1 h0 h.2.1, fun l => ⟨he.mul (h.2.2.1 l).1, (h.2.2.1 l).2⟩, fun B => ?_⟩
  obtain ⟨X, hX⟩ := h.2.2.2 B
  refine ⟨X, fun z₀ hz s hs x a => ⟨(hX z₀ hz s hs x a).1, ?_⟩⟩
  rw [mul_assoc, (hX z₀ hz s hs x a).2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring
theorem p58 (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} (hy : ∀ j, (y j).re = 0)
    {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) :
    ∃ (D : ZZ 𝔉 → ℂ) (K : ℕ) (m : Fin K → ℕ) (f' : Fin K → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (ρ : ∀ k, Fin (m k) → ZZ 𝔉 → ℂ)
      (f : ∀ k, Fin (m k) → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (r : Fin K → ℂ → ℂ) (p e : ℂ → ℂ) (J : ℕ) (c : Fin J → ℂ → ℂ)
      (h : Fin J → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v),
      (∀ k, FlatSec 𝔉 Λ true (f' k) ∧ IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D (ρ k) (f k) ∧ LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) (r k)) ∧
      LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) e ∧ e 0 ≠ 0 ∧ (∀ j, LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) (c j) ∧ FlatSec 𝔉 Λ false (h j)) ∧
      ∀ s, (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) 1 = p s • F (fun j => y j + s) ∧
        e s • (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) =
          p s • ∑ j, c j s • h j (fun j' => y j' + s) := by
  classical
  obtain ⟨b, hb, d, d0, hd⟩ := exists_saturated_section_nakayama hI hJ hA hRat hy hF
  obtain ⟨hbV, p1, p0, hp⟩ := hb
  obtain ⟨K, r, g, eg⟩ := Submodule.mem_span_set'.1 hp
  have hgen : ∀ k, IsGen Λ y (g k).1 := fun k => (g k).2
  choose f' Dk m ρ f hf' hM eA using hgen
  obtain ⟨J, c, h, hh, eb⟩ := exists_eq_sum_flatSec_of_mem_VV hbV hI (hA false).2
  have lD : ∀ k, LocalFactorsTheory.Laurent (residueCardAbove v) (Dk k) := fun k => (hM k).1
  have nD : ∀ k, NonzeroOnDiagonalLines (Dk k) := fun k => (hM k).2.1
  let eK : Fin K → ZZ 𝔉 → ℂ := fun k z => ∏ k' ∈ Finset.univ.erase k, Dk k' z
  let D : ZZ 𝔉 → ℂ := fun z => ∏ k, Dk k z
  have lE : ∀ k, LocalFactorsTheory.Laurent (residueCardAbove v) (eK k) := fun k => LC.laurent_finset_prod₂ _ fun i _ => lD i
  have lDD : LocalFactorsTheory.Laurent (residueCardAbove v) D := LC.laurent_finset_prod₂ _ fun i _ => lD i
  have nDD : NonzeroOnDiagonalLines D := nonzeroOnDiagonalLines_prod₂ _ lD nD
  have hM' : ∀ k, IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D (fun l z => eK k z * ρ k l z) (f k) := fun k => by
    have := isIntertwiningExpansion_laurent_mul (hM k) (lE k) (nonzeroOnDiagonalLines_prod₂ _ lD nD)
    have e : (fun z => eK k z * Dk k z) = D := funext fun z => Finset.prod_erase_mul _ _ (Finset.mem_univ k)
    rwa [e] at this
  let DL : RR v := laurentRestrictToLine y lDD
  let r' : Fin K → RR v := fun k => r k * laurentRestrictToLine y (lD k)
  have key : ∀ s, ∑ k, (r' k).1 s • ∑ l, (eK k (fun j => y j + s) * ρ k l (fun j => y j + s)) •
      f k l (fun j => y j + s) = (DL.1 s * p1.1 s) • b s := fun s => by
    have e1 := congrFun eg s
    simp only [Finset.sum_apply, smul_at] at e1
    rw [mul_smul, ← e1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eA k]
    simp only [aM, mul_smul, ← Finset.smul_sum]
    rw [smul_smul, smul_smul]
    congr 1
    show (r k).1 s * Dk k (fun j => y j + s) * eK k (fun j => y j + s) =
      D (fun j => y j + s) * (r k).1 s
    rw [show D (fun j => y j + s) = eK k (fun j => y j + s) * Dk k (fun j => y j + s) from
      (Finset.prod_erase_mul _ _ (Finset.mem_univ k)).symm]
    ring
  refine ⟨D, K, fun k => m k, f', fun k l z => eK k z * ρ k l z, f, fun k => (r' k).1, (DL * p1 * d).1, d.1, J,
    fun j => (c j).1, h, fun k => ⟨hf' k, hM' k, (r' k).2⟩, (DL * p1 * d).2, fun e => ?_, d.2, d0,
    fun j => ⟨(c j).2, hh j⟩, fun s => ⟨?_, ?_⟩⟩
  · have d1 : d ≠ 0 := fun z => d0 (by rw [z]; rfl)
    exact mul_ne_zero (mul_ne_zero (laurentRestrictToLine_ne_zero y lDD nDD) p0) d1 (Subtype.ext e)
  · rw [key s, Pi.smul_apply, hd s, smul_smul]
    rfl
  · rw [key s, smul_smul]
    conv_lhs => rw [eb]
    show _ = ((DL.1 s * p1.1 s) * d.1 s) • _
    rw [mul_comm (d.1 s)]
end UnitaryLift.HermitianLaurentSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals SymplecticTransfer.SphericalLaurentFactors LocalFactorsTheory
theorem analyticOrderAt_le_of_mul_eq_on_halfPlane {p R A B : ℂ → ℂ} (hp : Differentiable ℂ p) (hR : Differentiable ℂ R)
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) {s0 : ℂ} (h0 : B s0 ≠ 0) (c X : ℝ) (hc : c ≠ 0)
    (h : ∀ s : ℂ, X < c * s.re → R s * B s = p s * A s) :
    analyticOrderAt p s0 ≤ analyticOrderAt R s0 := by
  have e : R * B = p * A := LF.eq_of_half (hR.mul hB) (hp.mul hA) c X hc h
  have e2 := congrArg (analyticOrderAt · s0) e
  simp only [analyticOrderAt_mul (hR.analyticAt s0) (hB.analyticAt s0),
    analyticOrderAt_mul (hp.analyticAt s0) (hA.analyticAt s0),
    (hB.analyticAt s0).analyticOrderAt_eq_zero.2 h0, add_zero] at e2
  rw [e2]; exact le_self_add
theorem denom_sum {κ : Type} [Fintype κ] [DecidableEq κ] {c P Q : κ → ℂ → ℂ} (hc : ∀ j, Differentiable ℂ (c j))
    (hP : ∀ j, Differentiable ℂ (P j)) (hQ : ∀ j, Differentiable ℂ (Q j)) :
    ∃ A, Differentiable ℂ A ∧ ∀ (s : ℂ) (Z : κ → ℂ), (∀ j, Z j * Q j s = P j s) →
      (∑ j, c j s * Z j) * ∏ j, Q j s = A s := by
  refine ⟨fun s => ∑ j, c j s * P j s * ∏ j' ∈ Finset.univ.erase j, Q j' s, ?_, fun s Z h => ?_⟩
  · intro s
    refine DifferentiableAt.fun_sum fun j _ => ((hc j s).mul (hP j s)).mul ?_
    exact DifferentiableAt.fun_finset_prod fun i _ => hQ i s
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h j, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]; ring
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem l1lift (n1 : 1 ≤ n) (y : ZZ 𝔉) {r : ℂ → ℂ} (h : IsLaurentPolynomialInPower (residueCardAbove v) r) :
    ∃ r' : ZZ 𝔉 → ℂ, Laurent (residueCardAbove v) r' ∧ ∀ s, r' (fun j => y j + s) = r s := by
  obtain ⟨P, N, hP⟩ := h
  have q := q1 v
  let j0 : FamilyBlockIndex 𝔉 := ⟨chosenPlaceAbove₂ v, (𝔉 (chosenPlaceAbove₂ v)).β.blk ⟨0, n1⟩⟩
  have l1 : Laurent (residueCardAbove v) fun z : ZZ 𝔉 => ((residueCardAbove v : ℝ) : ℂ) ^ (z j0 - y j0) :=
    lq q j0 1 (-y j0) fun z => by push_cast; ring
  have l2 : Laurent (residueCardAbove v) fun z : ZZ 𝔉 => ((residueCardAbove v : ℝ) : ℂ) ^ (-(N : ℂ) * (z j0 - y j0)) :=
    lq q j0 (-(N : ℤ)) (N * y j0) fun z => by push_cast; ring
  refine ⟨_, l2.mul (lpoly l1 P), fun s => ?_⟩
  have e : y j0 + s - y j0 = s := by ring
  simp only [e]
  rw [← hP s, ← Complex.cpow_nat_mul]
  have : ((residueCardAbove v : ℝ) : ℂ) ^ (-(N : ℂ) * s) * ((residueCardAbove v : ℝ) : ℂ) ^ ((N : ℂ) * s) = 1 := by
    rw [neg_mul]; exact cpow_cancel (residueCardAbove_pos₂ v) _
  linear_combination r s * this
variable (ψ 𝔉) in
def G0 (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (ℓ : LTv n v) : Prop :=
  IsUnitaryWhittakerModel ψ 𝒲 ∧ (∃ θ, 0 ≤ θ ∧ θ < 1 / 2 ∧ OddUnitaryExponentBound 𝒲 θ) ∧ LocalZetaRationality ψ 𝔉 𝒲 ∧ ∀ z, eps 𝔉 ℓ z ≠ 0
theorem FunctionalEquationHypothesis.g0 {KN KD : ZZ 𝔉 → ℂ} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {ℓ : LTv n v} {c : ℂ}
    (h : FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c) : G0 ψ 𝔉 𝒲 ℓ := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
section
variable {b0 : ℝ} {y : ZZ 𝔉} {KN KD : ZZ 𝔉 → ℂ} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {ℓ : LTv n v} {c : ℂ}
theorem div_right (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hy : ∀ j, |(y j).re| ≤ b0) (hy0 : ∀ j, (y j).re = 0)
    (hF : G0 ψ 𝔉 𝒲 ℓ) {W} (hW : W ∈ 𝒲) {κ : Type} [Fintype κ] [DecidableEq κ]
    {cj : κ → ℂ → ℂ} (hc : ∀ j, Differentiable ℂ (cj j)) {h : κ → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hh : ∀ j, FlatSec 𝔉 Λ false (h j)) {e P : ℂ → ℂ} (he : Differentiable ℂ e) (e0 : e 0 ≠ 0)
    (hP : Differentiable ℂ P) {fA fB : ℂ → LocalEvenUnitary n v → FnL n v}
    (hrel : ∀ s x, e s * fA s x 1 = P s * ∑ j, cj j s * h j (fun i => y i + s) x 1)
    {c' : ℂ} {R : ℂ → ℂ} (hR : Differentiable ℂ R) (hZ : ZId 𝔉 ℓ y b0 c' 1 1 fA fB W R) :
    analyticOrderAt P 0 ≤ analyticOrderAt R 0 := by
  have q := q1 v
  obtain ⟨hWM, ⟨θ, hθ0, hθ, hE⟩, h22, -⟩ := hF
  have hWs : FSmooth W := hWM.1.2.2.1 W hW
  have H := fun j => h22 θ hθ0 hWM hE Λ hJ hA false W hW (h j) (hh j)
  choose hn hcc Pj Qj lP lQ eq using H
  obtain ⟨A, dA, hAe⟩ := denom_sum (c := cj) (P := fun j s => Pj j fun i => y i + s)
    (Q := fun j s => Qj j fun i => y i + s) hc (fun j => (LF.line_ent q (lP j) y).1) fun j => (LF.line_ent q (lQ j) y).1
  have dL : Differentiable ℂ fun s : ℂ => iL 𝔉 ℓ fun j => (y j + s) + 1 / 2 := (LF.line_ent q (liL 𝔉 ℓ) y).1
  have dQ : Differentiable ℂ fun s => ∏ j, Qj j fun i => y i + s := fun s =>
    DifferentiableAt.fun_finset_prod fun j _ => (LF.line_ent q (lQ j) y).1 s
  refine analyticOrderAt_le_of_mul_eq_on_halfPlane (B := fun s => e s * ∏ j, Qj j fun i => y i + s) (A := fun s => A s * iL 𝔉 ℓ fun j => (y j + s) + 1 / 2)
    hP hR (dA.mul dL) (he.mul dQ) (mul_ne_zero e0 (Finset.prod_ne_zero_iff.2 fun j _ => (eq j _ fun i => ?_).1))
    1 (b0 + 1) one_ne_zero fun s hs => ?_
  · simp only [sgn, Complex.add_re, hy0, Complex.zero_re, add_zero]; linarith
  · rw [one_mul] at hs
    have hn' : ∀ j, zetaIntegrandNorm W (h j fun i => y i + s) < ⊤ := fun j => hn j _ fun i => (tube_of_pos hθ hy hs i).2
    have z1 : EvenUnitaryZetaIntegral W (e s • fA s) = ∑ j, (P s * cj j s) * EvenUnitaryZetaIntegral W (h j fun i => y i + s) :=
      ZH_eq_sum_mul_ZH hWs _ _ _ (fun j => ((hh j).1 _).2.2) hn' fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, hrel, Finset.mul_sum, mul_assoc]
    rw [evenUnitaryZetaIntegral_smul] at z1
    have z2 := hAe s (fun j => EvenUnitaryZetaIntegral W (h j fun i => y i + s)) fun j =>
      (eq j _ fun i => (tube_of_pos hθ hy hs i).2).2
    have z3 := hZ.1 s hs
    simp only [Pi.one_apply, one_mul] at z3
    have ee : (fun j => s + 1 / 2 + y j) = fun j => (y j + s) + 1 / 2 := by funext j; ring
    rw [ee] at z3
    rw [← z3, ← z2]
    simp only [mul_assoc, ← Finset.mul_sum] at z1
    linear_combination (iL 𝔉 ℓ (fun j => (y j + s) + 1 / 2) * ∏ j, Qj j fun i => y i + s) * z1
theorem div_left (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hy : ∀ j, |(y j).re| ≤ b0)
    (hy0 : ∀ j, (y j).re = 0) (hF : G0 ψ 𝔉 𝒲 ℓ) {W} (hW : W ∈ 𝒲) {f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hf' : FlatSec 𝔉 Λ true f') {u D N K : ZZ 𝔉 → ℂ} (lu : Laurent (residueCardAbove v) u) (lD : Laurent (residueCardAbove v) D)
    (lN : Laurent (residueCardAbove v) N) (lK : Laurent (residueCardAbove v) K) (hK : K y ≠ 0) {fA : ℂ → LocalEvenUnitary n v → FnL n v} {c' : ℂ}
    (hc' : c' ≠ 0) {R : ℂ → ℂ} (hR : Differentiable ℂ R)
    (hZ : ZId 𝔉 ℓ y b0 c' 1 1 fA (holomorphicSectionCombination 𝔉 true y (fun _ : Fin 1 => fun z => u z * D z * N z) fun _ => f') W R) :
    analyticOrderAt (fun s => u (fun j => y j + s) * K (fun j => y j + s) * D fun j => y j + s) 0 ≤
      analyticOrderAt R 0 := by
  have q := q1 v
  obtain ⟨hWM, ⟨θ, hθ0, hθ, hE⟩, h22, heps⟩ := hF
  have hWs : FSmooth W := hWM.1.2.2.1 W hW
  obtain ⟨hn, -, P, Q, lP, lQ, e⟩ := h22 θ hθ0 hWM hE Λ hJ hA true W hW f' hf'
  have dn : ∀ {G : ZZ 𝔉 → ℂ}, Laurent (residueCardAbove v) G → Differentiable ℂ fun s : ℂ => G fun j => -y j + -s := fun {G} h =>
    (LF.line_ent q h fun j => -y j).1.comp differentiable_neg
  have dl : ∀ {G : ZZ 𝔉 → ℂ}, Laurent (residueCardAbove v) G → Differentiable ℂ fun s : ℂ => G fun j => y j + s := fun {G} h =>
    (LF.line_ent q h y).1
  refine analyticOrderAt_le_of_mul_eq_on_halfPlane (p := fun s => u (fun j => y j + s) * K (fun j => y j + s) * D fun j => y j + s)
    (B := fun s => c' * (eps 𝔉 ℓ fun j => (y j + s) + 1 / 2) * (Q fun j => -y j + -s) * K fun j => y j + s)
    (A := fun s => N (fun j => y j + s) * (P fun j => -y j + -s) * gD 𝔉 ℓ fun j => y j + s)
    (((dl lu).mul (dl lK)).mul (dl lD)) hR (((dl lN).mul (dn lP)).mul (dl (lgD 𝔉 ℓ)))
    ((((dl (laurent_epsilon_shift 𝔉 ℓ)).const_mul c').mul (dn lQ)).mul (dl lK))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hc' (heps _)) (e _ fun j => ?_).1) (by simpa using hK))
    (-1) (b0 + 1) (by norm_num) fun s hs => ?_
  · simp [hy0]; linarith
  · rw [neg_one_mul, ← Complex.neg_re] at hs
    have hs' : b0 + 1 < -s.re := by simpa using hs
    have hn' : ∀ _ : Fin 1, zetaIntegrandNorm W (f' fun j => y j + s) < ⊤ := fun _ => by
      refine hn (fun j => y j + s) fun j => ?_
      have := (tube_of_neg hθ hy hs' j).2; simpa [sgn] using this
    have z1 := hZ.2 s hs'
    rw [ZH_cmb_eq_sum hI (hA true).2 hWs (fun _ => hf') s hn', Pi.one_apply, one_mul, Fin.sum_univ_one] at z1
    have ez : sgn 𝔉 true (fun j => -y j + -s) = fun j => y j + s := by
      funext j; simp [sgn]; ring
    have z2 := (e (fun j => -y j + -s) fun j => by
      have := (tube_of_neg hθ hy hs' j).2
      simp only [Complex.neg_re, Complex.add_re] at this ⊢; linarith).2
    rw [ez] at z2
    have e1 : (fun j => 1 / 2 - s - y j) = fun j => 1 / 2 - (fun j => y j + s) j := by funext j; ring
    have e2 : (fun j => s + 1 / 2 + y j) = fun j => (fun j => y j + s) j + 1 / 2 := by funext j; ring
    rw [e1, e2] at z1
    beta_reduce at z1
    show _ = _ * (_ * _ * iLd 𝔉 ℓ fun j => 1 / 2 - (y j + s))
    rw [← z2]
    linear_combination -(((Q fun j => -y j + -s) * K fun j => y j + s)) * z1
theorem functionalEquation_intertwining_combination (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hy : ∀ j, |(y j).re| ≤ b0)
    {κ : Type} [Fintype κ] {m : κ → ℕ} {f' : κ → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {D : ZZ 𝔉 → ℂ}
    {ρ : ∀ k, Fin (m k) → ZZ 𝔉 → ℂ} {f : ∀ k, Fin (m k) → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hf' : ∀ k, FlatSec 𝔉 Λ true (f' k)) (hM : ∀ k, IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D (ρ k) (f k))
    (lD : Laurent (residueCardAbove v) D) {t : κ → ZZ 𝔉 → ℂ} (lt : ∀ k, Laurent (residueCardAbove v) (t k)) {u : ZZ 𝔉 → ℂ}
    (lu : Laurent (residueCardAbove v) u) (lN : Laurent (residueCardAbove v) KN) (lK : Laurent (residueCardAbove v) KD) (hF : FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c)
    {W} (hWm : W ∈ 𝒲) : ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ 1 1
      (holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z)) fun i => f i.1 i.2)
      (holomorphicSectionCombination 𝔉 true y (fun k z => u z * D z * KN z * t k z) f') W R := by
  have q := q1 v
  obtain ⟨hW, ⟨θ, hθ0, hθ, hE⟩, h22, hc, heps, a, b, hG, hR⟩ := hF
  have hWs : FSmooth W := hW.1.2.2.1 W hWm
  have hf : ∀ k l, FlatSec 𝔉 Λ false (f k l) := fun k l => ((hM k).2.2.1 l).2
  obtain ⟨la, lb, nzb, η, hη, HG⟩ := hG
  have r0 : ∀ k l, RC (residueCardAbove v) (shiftedOrthantTubeDomain _ θ) fun z => EvenUnitaryZetaIntegral W (f k l z) := fun k l => by
    have := zetaIntegral_rational_continuous_on_tube hθ0 h22 hW hE hJ hA hWm (hf k l); simpa [sgn] using this
  have rA : RC (residueCardAbove v) (shiftedOrthantTubeDomain _ θ) fun z => ∑ k, t k z * ∑ l, ρ k l z * EvenUnitaryZetaIntegral W (f k l z) :=
    RC.sum q _ fun k => RC.mulL q (lt k) (RC.sum q _ fun l => RC.mulL q ((hM k).2.2.1 l).1 (r0 k l))
  have rB : RC (residueCardAbove v) (-shiftedOrthantTubeDomain _ θ) fun z => ∑ k, t k z * EvenUnitaryZetaIntegral W (f' k z) := by
    refine RC.sum q _ fun k => RC.mulL q (lt k) ?_
    have := RC.neg q (zetaIntegral_rational_continuous_on_tube hθ0 h22 hW hE hJ hA hWm (hf' k))
    simpa [sgn] using this
  have hGs : ∀ z ∈ strip (FamilyBlockIndex 𝔉) η, b z * (∑ k, t k z * ∑ l, ρ k l z * EvenUnitaryZetaIntegral W (f k l z)) =
      a z * D z * ∑ k, t k z * EvenUnitaryZetaIntegral W (f' k z) := fun z hz => by
    simp only [Finset.mul_sum (a := b z), Finset.mul_sum (a := a z * D z)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := HG W hWm (f' k) D (m k) (ρ k) (f k) (hf' k) (hM k) z hz
    linear_combination t k z * this
  have hR' : ∀ z, a z * ((eps 𝔉 ℓ fun j => z j + 1 / 2) * iL 𝔉 ℓ fun j => z j + 1 / 2) * KD z =
      c * (KN z * (b z * gD 𝔉 ℓ z)) := hR
  obtain ⟨G, lG, hp, hm⟩ := functionalEquation_of_strip_relation (ZA := fun z => ∑ k, t k z * ∑ l, ρ k l z * EvenUnitaryZetaIntegral W (f k l z))
    (ZB := fun z => ∑ k, t k z * EvenUnitaryZetaIntegral W (f' k z)) (iL := fun z => iL 𝔉 ℓ fun j => z j + 1 / 2)
    (eps := fun z => eps 𝔉 ℓ fun j => z j + 1 / 2) (u := u)
    q hθ hη hc rA rB la lb lN lK lD lu (liL 𝔉 ℓ) (lgD 𝔉 ℓ) (laurent_epsilon_shift 𝔉 ℓ) (ne_zero_of_nonzeroOnDiagonalLines nzb) (fun z => heps _) hGs hR'
  refine ⟨fun s => G fun j => y j + s, LF.line q lG y, fun s hs => ?_, fun s hs => ?_⟩
  · have hn : ∀ i : (Σ k, Fin (m k)), zetaIntegrandNorm W (f i.1 i.2 fun j => y j + s) < ⊤ := fun i =>
      (h22 θ hθ0 hW hE Λ hJ hA false W hWm (f i.1 i.2) (hf _ _)).1 _ fun j => (tube_of_pos hθ hy hs j).2
    have e : (fun j => s + 1 / 2 + y j) = fun j => (fun j => y j + s) j + 1 / 2 := by funext j; ring
    have zc := ZH_cmb_eq_sum (ι := Σ k, Fin (m k)) (r := fun i z => u z * KD z * (t i.1 z * ρ i.1 i.2 z))
      (f := fun i => f i.1 i.2) (y := y) hI (hA false).2 hWs (fun i => hf i.1 i.2) s hn
    rw [zc, Pi.one_apply, one_mul, e]
    show _ = G _
    rw [← hp _ fun j => (tube_of_pos hθ hy hs j).1, Fintype.sum_sigma]
    beta_reduce
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  · have hn : ∀ k, zetaIntegrandNorm W (f' k fun j => y j + s) < ⊤ := fun k => by
      refine (h22 θ hθ0 hW hE Λ hJ hA true W hWm (f' k) (hf' k)).1 (fun j => y j + s) fun j => ?_
      have := (tube_of_neg hθ hy hs j).2; simpa [sgn] using this
    rw [ZH_cmb_eq_sum hI (hA true).2 hWs hf' s hn, Pi.one_apply, one_mul]
    have e1 : (fun j => 1 / 2 - s - y j) = fun j => 1 / 2 - (fun j => y j + s) j := by funext j; ring
    have e2 : (fun j => s + 1 / 2 + y j) = fun j => (fun j => y j + s) j + 1 / 2 := by funext j; ring
    rw [e1, e2, ← hm _ fun j => (tube_of_neg hθ hy hs j).1]
    show _ = _ * _ * gD 𝔉 ℓ _
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by simp only [gD]; ring
end
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem trans5 (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) {b0 : ℝ} {y : ZZ 𝔉} (hy : ∀ j, |(y j).re| ≤ b0)
    {ιA ιB : Type} [Fintype ιA] [Fintype ιB] {rA : ιA → ZZ 𝔉 → ℂ} {fl : ιA → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    {rB : ιB → ZZ 𝔉 → ℂ} {fr : ιB → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hA' : ∀ l, Laurent (residueCardAbove v) (rA l) ∧ FlatSec 𝔉 Λ false (fl l))
    (hB' : ∀ l, Laurent (residueCardAbove v) (rB l) ∧ FlatSec 𝔉 Λ true (fr l)) {KN KD : ZZ 𝔉 → ℂ} {ℓA ℓB : ℂ → ℂ}
    (hFE : ∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧
      ZId 𝔉 ℓ y b0 c⁻¹ ℓA ℓB (holomorphicSectionCombination 𝔉 false y rA fl) (holomorphicSectionCombination 𝔉 true y rB fr) W R)
    {p : ℂ → ℂ} (hDiv : ∀ 𝒲 ℓ, G0 ψ 𝔉 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R →
      ZId 𝔉 ℓ y b0 c ℓA ℓB (holomorphicSectionCombination 𝔉 false y rA fl) (holomorphicSectionCombination 𝔉 true y rB fr) W R →
      analyticOrderAt p 0 ≤ analyticOrderAt R 0)
    {P : ℂ → ℂ} {ξ : FnL n v} (hv : ∀ s : ℂ, b0 + 1 < s.re → holomorphicSectionCombination 𝔉 false y rA fl s 1 = P s • ξ) (a : LocalSiegelLevi n v) :
    ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧ HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
      (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (P s * (abA a : ℂ) ^ s) • rt a ξ) ∧
      (∀ s x, fB s x ≠ 0 → holomorphicSectionCombination 𝔉 true y rB fr s (x * mH a) ≠ 0) ∧
      (∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ ℓA ℓB fA fB W R) ∧
      ∀ 𝒲 ℓ, G0 ψ 𝔉 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c ℓA ℓB fA fB W R →
        analyticOrderAt p 0 ≤ analyticOrderAt R 0 := by
  set κ : ℂ := (abA a : ℂ) ^ (-((n : ℂ) / 2))
  have hκ : κ ≠ 0 := by
    simp [κ, Complex.cpow_eq_zero_iff, (absDet_pos₄ a).ne']
  set x := mH a
  obtain ⟨mA, rA', fA', hA'', eA⟩ := exists_rt_cmb_eq_cmb hI (hA false).2 (fun l => (hA' l).1) (fun l => (hA' l).2) x
  obtain ⟨mB, rB', fB', hB'', eB⟩ := exists_rt_cmb_eq_cmb hI (hA true).2 (fun l => (hB' l).1) (fun l => (hB' l).2) x
  have hlA := holomorphicSectionCombination_isHolomorphic (r := fun l z => κ * rA' l z) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA false).1 (hA false).2 hy
    (fun l => (Laurent.const κ).mul (hA'' l).1) fun l => (hA'' l).2
  have hlB := holomorphicSectionCombination_isHolomorphic (r := fun l z => κ * rB' l z) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA true).1 (hA true).2 hy
    (fun l => (Laurent.const κ).mul (hB'' l).1) fun l => (hB'' l).2
  have fA_eq : ∀ s, holomorphicSectionCombination 𝔉 false y (fun l z => κ * rA' l z) fA' s = κ • rt x (holomorphicSectionCombination 𝔉 false y rA fl s) := fun s => by
    rw [eA, smul_cmb]
  have fB_eq : ∀ s, holomorphicSectionCombination 𝔉 true y (fun l z => κ * rB' l z) fB' s = κ • rt x (holomorphicSectionCombination 𝔉 true y rB fr s) := fun s => by
    rw [eB, smul_cmb]
  have key : ∀ 𝒲 ℓ, G0 ψ 𝔉 𝒲 ℓ → ∀ W ∈ 𝒲, ∃ W' ∈ 𝒲, ∀ (c : ℂ) (R : ℂ → ℂ),
      ZId 𝔉 ℓ y b0 c ℓA ℓB (holomorphicSectionCombination 𝔉 false y rA fl) (holomorphicSectionCombination 𝔉 true y rB fr) W' R ↔
      ZId 𝔉 ℓ y b0 c ℓA ℓB (holomorphicSectionCombination 𝔉 false y (fun l z => κ * rA' l z) fA') (holomorphicSectionCombination 𝔉 true y (fun l z => κ * rB' l z) fB')
        W fun s => κ * R s := by
    rintro 𝒲 ℓ ⟨hWM, ⟨θ, hθ0, hθ, hE⟩, h22, -⟩ W hW
    set W' := rt (emb x)⁻¹ W
    have hW' : W' ∈ 𝒲 := hWM.1.1 _ W hW
    have e' : rt (emb x) W' = W := by simp [W']
    have sm := hWM.1.2.2.1 W' hW'
    have wh := hWM.2.1 W' hW'
    have zA : ∀ s : ℂ, b0 + 1 < s.re → EvenUnitaryZetaIntegral W (holomorphicSectionCombination 𝔉 false y (fun l z => κ * rA' l z) fA' s) =
        κ * EvenUnitaryZetaIntegral W' (holomorphicSectionCombination 𝔉 false y rA fl s) := fun s hs => by
      have hn : ∀ l, zetaIntegrandNorm W' (fl l fun j => y j + s) < ⊤ := fun l =>
        (h22 θ hθ0 hWM hE Λ hJ hA false W' hW' (fl l) (hA' l).2).1 _ fun j => (tube_of_pos hθ hy hs j).2
      rw [fA_eq, evenUnitaryZetaIntegral_smul, ← e', ZH_rt_cmb_eq_ZH_cmb hI (hA false).1 (hA false).2 sm wh (fun l => (hA' l).2) s hn]
    have zB : ∀ s : ℂ, b0 + 1 < -s.re → EvenUnitaryZetaIntegral W (holomorphicSectionCombination 𝔉 true y (fun l z => κ * rB' l z) fB' s) =
        κ * EvenUnitaryZetaIntegral W' (holomorphicSectionCombination 𝔉 true y rB fr s) := fun s hs => by
      have hn : ∀ l, zetaIntegrandNorm W' (fr l fun j => y j + s) < ⊤ := fun l => by
        refine (h22 θ hθ0 hWM hE Λ hJ hA true W' hW' (fr l) (hB' l).2).1 (fun j => y j + s) fun j => ?_
        have := (tube_of_neg hθ hy hs j).2; simpa [sgn] using this
      rw [fB_eq, evenUnitaryZetaIntegral_smul, ← e', ZH_rt_cmb_eq_ZH_cmb hI (hA true).1 (hA true).2 sm wh (fun l => (hB' l).2) s hn]
    refine ⟨W', hW', fun c R => ⟨fun ⟨h1, h2⟩ => ⟨fun s hs => ?_, fun s hs => ?_⟩, fun ⟨h1, h2⟩ => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩⟩
    · rw [zA s hs]; have := h1 s hs; linear_combination κ * this
    · rw [zB s hs]; have := h2 s hs; linear_combination κ * this
    · have := h1 s hs; rw [zA s hs] at this; beta_reduce at this
      refine mul_left_cancel₀ hκ ?_
      linear_combination this
    · have := h2 s hs; rw [zB s hs] at this; beta_reduce at this
      refine mul_left_cancel₀ hκ ?_
      linear_combination this
  refine ⟨_, _, hlA, hlB, fun s hs => ?_, fun s x' hx => ?_, fun 𝒲 ℓ c hF W hW => ?_, fun 𝒲 ℓ hF W hW c hc R hR hZ => ?_⟩
  · have hsec := (holomorphicSectionCombination_isHolomorphic (r := rA) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA false).1 (hA false).2 hy (fun l => (hA' l).1)
      fun l => (hA' l).2).1 s (by simpa [boolSignInt] using hs)
    have := hsec.2.1 a 0 1
    rw [siegelUnipotent_semilocal_zero, mul_one, mul_one, hv s hs] at this
    rw [fA_eq, Pi.smul_apply, rightTranslate_apply₂, one_mul, this, smul_smul, rightTranslate_smul, smul_smul, intCast_boolSignInt]
    congr 1
    simp only [boolSignComplex, Bool.false_eq_true, if_false, one_mul]
    rw [show κ * (abA a : ℂ) ^ (s + (n : ℂ) / 2) * P s = P s * (κ * (abA a : ℂ) ^ (s + (n : ℂ) / 2)) by ring, ht_half]
  · rw [fB_eq] at hx
    intro h; apply hx; simp [rightTranslate_apply₂, h]
  · obtain ⟨W', hW', h⟩ := key 𝒲 ℓ hF.g0 W hW
    obtain ⟨R, lR, h0⟩ := hFE 𝒲 ℓ c hF W' hW'
    exact ⟨_, laurent1_const_mul κ lR, (h _ _).1 h0⟩
  · obtain ⟨W', hW', h⟩ := key 𝒲 ℓ hF W hW
    have e1 : R = fun s => κ * (κ⁻¹ * R s) := funext fun s => by field_simp
    rw [e1] at hZ
    have d0 : Differentiable ℂ fun s => κ⁻¹ * R s := hR.const_mul _
    have e2 := hDiv 𝒲 ℓ hF W' hW' c hc _ d0 ((h _ _).2 hZ)
    refine e2.trans (analyticOrderAt_le_of_mul_eq_on_halfPlane (p := fun s => κ⁻¹ * R s) (R := fun s => κ * (κ⁻¹ * R s)) (A := fun _ => κ) (B := fun _ => 1)
      d0 (d0.const_mul _) (differentiable_const _) (differentiable_const _) one_ne_zero 1 0 one_ne_zero
      fun s _ => by ring) |>.trans_eq ?_
    rw [← e1]
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem exists_local_section_bounded_support (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) (hy0 : ∀ j, (y j).re = 0) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN)
    (lK : Laurent (residueCardAbove v) KD) (nK : NonzeroOnDiagonalLines KD) (hK : KD y ≠ 0) :
    ∃ p : ℂ → ℂ, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ ∃ G : Finset (∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ),
      (∀ g ∈ G, ∀ w, g w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w)) ∧
      WhittakerModelOverPlaces 𝔉 ψ false y ≤ Submodule.span ℂ {W | ∃ g ∈ G, ∃ a : LocalSiegelLevi n v, W = rt a (tensorOverPlaces g)} ∧
      ∀ g ∈ G, ∀ a : LocalSiegelLevi n v, ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧
        HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
        (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (p s * (abA a : ℂ) ^ s) • tensorOverPlaces fun w => rt (gw w a) (g w)) ∧
        (∃ R : ℝ, ∀ s x, fB s x ≠ 0 → ∃ a b β, (∀ i j, ‖(β : Skew n (SemilocalCompletion v)).1 i j‖ ≤ R) ∧
          x = mH a * nH b * wH n _ * nH β) ∧
        (∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ 1 1 fA fB W R) ∧
        ∀ 𝒲 ℓ, G0 ψ 𝔉 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c 1 1 fA fB W R →
          analyticOrderAt p 0 ≤ analyticOrderAt R 0 := by
  classical
  have q := q1 v
  obtain ⟨G, hG, hsp⟩ := pure_gens hA y
  have hb := fun g : G => exists_laurent_zetaIdentity_sectionCombination (b0 := b0) hI hJ hA hRat hy (ξ := tensorOverPlaces g.1)
    (Submodule.subset_span ⟨g.1, hG _ g.2, rfl⟩)
  choose D lD nD m ρ f f' hf hf' hsupp hcore using hb
  have lP : Laurent (residueCardAbove v) fun z => KD z * ∏ g : G, D g z := lK.mul (LC.laurent_finset_prod₂ _ fun g _ => lD g)
  obtain ⟨s0, hs0⟩ := nonzeroOnDiagonalLines_mul q lK (LC.laurent_finset_prod₂ _ fun g _ => lD g) nK
    (nonzeroOnDiagonalLines_prod q Finset.univ (fun g => lD g) fun g _ => nD g) y
  refine ⟨fun s => KD (fun j => y j + s) * ∏ g : G, D g (fun j => y j + s), LF.line q lP y,
    fun h => hs0 (congrFun h s0), G, hG, hsp, fun g hg a => ?_⟩
  set g' : G := ⟨g, hg⟩
  set u : ZZ 𝔉 → ℂ := fun z => ∏ h ∈ Finset.univ.erase g', D h z
  have lu : Laurent (residueCardAbove v) u := LC.laurent_finset_prod₂ _ fun h _ => lD h
  have eu : ∀ z, u z * KD z * D g' z = KD z * ∏ g : G, D g z := fun z => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ g')]; ring
  obtain ⟨hval, hFE⟩ := hcore g' u KN KD lu lN lK
  obtain ⟨fA, fB, h1, h2, h3, h4, h5, h6⟩ := trans5 hI hJ hA hy
    (rA := fun l z => u z * KD z * ρ g' l z) (fl := f g') (rB := fun _ : Fin 1 => fun z => u z * D g' z * KN z)
    (fr := fun _ => f' g') (fun l => ⟨(lu.mul lK).mul (hf g' l).1, (hf g' l).2⟩)
    (fun _ => ⟨(lu.mul (lD g')).mul lN, hf' g'⟩) hFE
    (p := fun s => KD (fun j => y j + s) * ∏ g : G, D g (fun j => y j + s))
    (fun 𝒲 ℓ hF W hW c hc R hR hZ => by
      have := div_left hI hJ hA hy hy0 hF hW (hf' g') lu (lD g') lN lK hK hc hR hZ
      simpa only [eu] using this)
    (P := fun s => KD (fun j => y j + s) * ∏ g : G, D g (fun j => y j + s)) (ξ := tensorOverPlaces g)
    (fun s _ => by rw [hval s]; congr 1; exact eu _) a
  obtain ⟨R, hR⟩ := exists_bigCell_bounded_of_mul_siegelLevi a
  refine ⟨fA, fB, h1, h2, fun s hs => by rw [h3 s hs, rt_tensorOverPlaces₂], ⟨R, fun s x hx => hR x ?_⟩, h5, h6⟩
  have := h4 s x hx
  exact hsupp g' y (x * mH a) fun h => this (by simp [holomorphicSectionCombination, h])
theorem generator_intertwining_combination_scaled (n1 : 1 ≤ n) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) (hy0 : ∀ j, (y j).re = 0) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN)
    (lK : Laurent (residueCardAbove v) KD) {F : ZZ 𝔉 → FnL n v} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) {D : ZZ 𝔉 → ℂ} {K : ℕ} {m : Fin K → ℕ}
    {f' : Fin K → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {ρ : ∀ k, Fin (m k) → ZZ 𝔉 → ℂ}
    {f : ∀ k, Fin (m k) → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {r : Fin K → ℂ → ℂ} {p e : ℂ → ℂ} {J : ℕ} {c : Fin J → ℂ → ℂ}
    {h : Fin J → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hk : ∀ k, FlatSec 𝔉 Λ true (f' k) ∧ IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D (ρ k) (f k) ∧ IsLaurentPolynomialInPower (residueCardAbove v) (r k))
    (le : IsLaurentPolynomialInPower (residueCardAbove v) e) (e0 : e 0 ≠ 0) (hch : ∀ j, IsLaurentPolynomialInPower (residueCardAbove v) (c j) ∧ FlatSec 𝔉 Λ false (h j))
    (H : ∀ s, (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) 1 = p s • F (fun j => y j + s) ∧
      e s • (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) =
        p s • ∑ j, c j s • h j (fun j' => y j' + s))
    {uR Pt : ℂ → ℂ} (lu' : IsLaurentPolynomialInPower (residueCardAbove v) uR) (lP : IsLaurentPolynomialInPower (residueCardAbove v) Pt)
    (ePt : ∀ s, Pt s = KD (fun j => y j + s) * (uR s * p s)) (a : LocalSiegelLevi n v) :
    ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧
      HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
      (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (Pt s * (abA a : ℂ) ^ s) • rt a (F y)) ∧
      (∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ 1 1 fA fB W R) ∧
      ∀ 𝒲 ℓ, G0 ψ 𝔉 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c 1 1 fA fB W R →
        analyticOrderAt Pt 0 ≤ analyticOrderAt R 0 := by
  classical
  have q := q1 v
  obtain ⟨u, lu, hu⟩ := l1lift (𝔉 := 𝔉) n1 y lu'
  choose t lt ht using fun k => l1lift (𝔉 := 𝔉) n1 y (hk k).2.2
  obtain ⟨D', lD, hM⟩ : ∃ D' : ZZ 𝔉 → ℂ, Laurent (residueCardAbove v) D' ∧ ∀ k, IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D' (ρ k) (f k) := by
    rcases isEmpty_or_nonempty (Fin K) with h0 | ⟨⟨k⟩⟩
    · exact ⟨1, Laurent.const 1, fun k => h0.elim k⟩
    · exact ⟨D, (hk k).2.1.1, fun k => (hk k).2.1⟩
  have hfl : ∀ i : (Σ k, Fin (m k)), Laurent (residueCardAbove v) (ρ i.1 i.2) ∧ FlatSec 𝔉 Λ false (f i.1 i.2) :=
    fun i => (hM i.1).2.2.1 i.2
  have key : ∀ (s : ℂ) x b, ∑ i : (Σ k, Fin (m k)), (fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z))
      (fun j => y j + s) * f i.1 i.2 (fun j => y j + s) x b =
      uR s * KD (fun j => y j + s) * (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) •
        f k l (fun j => y j + s)) x b := fun s x b => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sigma, Finset.mul_sum, ht, hu]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hv : ∀ s : ℂ, holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z))
      (fun i => f i.1 i.2) s 1 = Pt s • F y := fun s => by
    funext b
    rw [cmb_apply_eq_cpow_mul_sum hI (hA false).2 (fun i => (hfl i).2), key]
    have v1 := congrFun (H s).1 b
    have v2 := (hA false).1.line F hF y s b
    simp only [Pi.smul_apply, smul_eq_mul] at v1 ⊢
    rw [v1, v2, ePt]
    simp only [boolSignComplex, Bool.false_eq_true, if_false, one_mul]
    have := cpow_cancel (absDet_pos₄ b) s
    linear_combination (uR s * KD (fun j => y j + s) * p s * F y b) * this
  have hrel : ∀ s x, e s * holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z))
      (fun i => f i.1 i.2) s x 1 = Pt s * ∑ j, c j s * h j (fun i => y i + s) x 1 := fun s x => by
    have w1 := congrFun (congrFun (H s).2 x) 1
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at w1
    rw [cmb_apply_eq_cpow_mul_sum hI (hA false).2 (fun i => (hfl i).2), key, ePt]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, boolSignComplex, Bool.false_eq_true, if_false, one_mul]
    simp only [absDet_one₄, Complex.ofReal_one, Complex.one_cpow, one_mul]
    linear_combination (uR s * KD (fun j => y j + s)) * w1
  have hFE : ∀ 𝒲 ℓ c', FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c' → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c'⁻¹ 1 1
      (holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z)) fun i => f i.1 i.2)
      (holomorphicSectionCombination 𝔉 true y (fun k z => u z * D' z * KN z * t k z) f') W R :=
    fun 𝒲 ℓ c' hF W hW => functionalEquation_intertwining_combination hI hJ hA hy (fun k => (hk k).1) hM lD lt lu lN lK hF hW
  have hDv : ∀ 𝒲 ℓ, G0 ψ 𝔉 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c', c' ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c' 1 1
      (holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z)) fun i => f i.1 i.2)
      (holomorphicSectionCombination 𝔉 true y (fun k z => u z * D' z * KN z * t k z) f') W R → analyticOrderAt Pt 0 ≤ analyticOrderAt R 0 :=
    fun 𝒲 ℓ hF W hW c' _ R hR hZ => div_right hJ hA hy hy0 hF hW (cj := c)
      (fun j => (LF.l1_ent q (hch j).1).1) (h := h) (fun j => (hch j).2) (LF.l1_ent q le).1 e0
      (LF.l1_ent q lP).1 hrel hR hZ
  have hA1 : ∀ i : (Σ k, Fin (m k)), Laurent (residueCardAbove v) (fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z)) ∧
      FlatSec 𝔉 Λ false (f i.1 i.2) := fun i => ⟨(lu.mul lK).mul ((lt i.1).mul (hfl i).1), (hfl i).2⟩
  have hB1 : ∀ k, Laurent (residueCardAbove v) (fun z => u z * D' z * KN z * t k z) ∧ FlatSec 𝔉 Λ true (f' k) :=
    fun k => ⟨((lu.mul lD).mul lN).mul (lt k), (hk k).1⟩
  obtain ⟨fA, fB, h1, h2, h3, -, h5, h6⟩ := trans5 hI hJ hA hy hA1 hB1 hFE hDv (fun s _ => hv s) a
  exact ⟨fA, fB, h1, h2, h3, h5, h6⟩
theorem exists_sections_laurent_zetaIdentity (n1 : 1 ≤ n) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) (hy0 : ∀ j, (y j).re = 0) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN)
    (lK : Laurent (residueCardAbove v) KD) (nK : NonzeroOnDiagonalLines KD) :
    ∃ p : ℂ → ℂ, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ ∃ G : Finset (∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ),
      (∀ g ∈ G, ∀ w, g w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w)) ∧
      WhittakerModelOverPlaces 𝔉 ψ false y ≤ Submodule.span ℂ {W | ∃ g ∈ G, ∃ a : LocalSiegelLevi n v, W = rt a (tensorOverPlaces g)} ∧
      ∀ g ∈ G, ∀ a : LocalSiegelLevi n v, ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧
        HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
        (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (p s * (abA a : ℂ) ^ s) • tensorOverPlaces fun w => rt (gw w a) (g w)) ∧
        (∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ 1 1 fA fB W R) ∧
        ∀ 𝒲 ℓ, G0 ψ 𝔉 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c 1 1 fA fB W R →
          analyticOrderAt p 0 ≤ analyticOrderAt R 0 := by
  classical
  have q := q1 v
  haveI : Fact (1 < residueCardAbove v) := ⟨q⟩
  obtain ⟨G, hG, hsp⟩ := pure_gens hA y
  have hξ : ∀ g : G, ∃ F ∈ flatWhittakerFamilies 𝔉 Λ false, F y = tensorOverPlaces g.1 := fun g =>
    (hA false).1.surj y _ (Submodule.subset_span ⟨g.1, hG _ g.2, rfl⟩)
  choose F hF hFy using hξ
  have hb := fun g : G => HermitianLaurentSections.p58 hI hJ hA hRat hy0 (hF g)
  choose D K m f' ρ f r pp e J c h hb using hb
  let pR : G → HermitianLaurentSections.RR v := fun g => ⟨pp g, (hb g).2.1⟩
  let Pt : HermitianLaurentSections.RR v := HermitianLaurentSections.laurentRestrictToLine y lK * ∏ g, pR g
  have Pt0 : Pt ≠ 0 := mul_ne_zero (HermitianLaurentSections.laurentRestrictToLine_ne_zero y lK nK) (Finset.prod_ne_zero_iff.2 fun g _ e =>
    (hb g).2.2.1 (congrArg Subtype.val e))
  refine ⟨Pt.1, Pt.2, fun e => Pt0 (Subtype.ext e), G, hG, hsp, fun g hg a => ?_⟩
  obtain ⟨hk, lp, p0, le, e0, hch, H⟩ := hb ⟨g, hg⟩
  let uR : HermitianLaurentSections.RR v := ∏ h ∈ Finset.univ.erase (⟨g, hg⟩ : G), pR h
  have ePt : ∀ s, Pt.1 s = KD (fun j => y j + s) * (uR.1 s * pp ⟨g, hg⟩ s) := fun s => by
    have : (∏ g, pR g) = uR * pR ⟨g, hg⟩ := (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
    show KD _ * (∏ g, pR g).1 s = _
    rw [this]; rfl
  obtain ⟨fA, fB, h1, h2, h3, h5, h6⟩ := generator_intertwining_combination_scaled n1 hI hJ hA hy hy0 lN lK (hF ⟨g, hg⟩) hk le e0 hch H uR.2 Pt.2 ePt a
  refine ⟨fA, fB, h1, h2, fun s hs => ?_, h5, h6⟩
  rw [h3 s hs, hFy, rt_tensorOverPlaces₂]
end UnitaryLift.Pk
end
end
