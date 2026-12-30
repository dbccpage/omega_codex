import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL)
open AbsoluteGrothendieck.L0 (Qb)

theorem u3_lt {K : Type} [Field K] (O : ValuationSubring K) (w : K) : O.valuation w < 1 ↔ (w = 0 ∨ w⁻¹ ∉ O) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
    simp only [hw, false_or]
    have h0 : O.valuation w ≠ 0 := (Valuation.ne_zero_iff _).2 hw
    exact (one_lt_inv₀ (zero_lt_iff.2 h0)).symm

section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra (RatFunc (Qb p)) E] [FiniteDimensional (RatFunc (Qb p)) E]
  [Algebra (Qb p) E] [IsScalarTower (Qb p) (RatFunc (Qb p)) E]

theorem u3_zero (x : E) (hx : ∀ c : Qb p, x ≠ algebraMap _ E c) : ∃ U : Place (Qb p) E, U.1.valuation x < 1 := by
  by_contra hc
  push Not at hc
  have ho : ∀ V : Place (Qb p) E, 0 ≤ ord V x⁻¹ := fun V => by
    rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_inv]
    have := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.val_lt_one_iff V x).not.1 (not_lt.2 (hc V))
    push Not at this
    have := this.2
    omega
  have h1 : Module.finrank (Qb p) (Submodule.span (Qb p) (LL (0 : Dv (Qb p) E))) = 1 := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dim_riemannRoch_zero
  have m1 : (1 : E) ∈ LL (0 : Dv (Qb p) E) := Or.inr fun V => by simp [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_one]
  have m2 : x⁻¹ ∈ LL (0 : Dv (Qb p) E) := Or.inr fun V => by simpa using ho V
  obtain ⟨c, hc'⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨1, Submodule.subset_span m1⟩ : Submodule.span (Qb p) (LL (0 : Dv (Qb p) E)))
    (fun h => one_ne_zero (congrArg Subtype.val h))).1 h1 ⟨x⁻¹, Submodule.subset_span m2⟩
  have h2 : c • (1 : E) = x⁻¹ := congrArg Subtype.val hc'
  apply hx c⁻¹
  rw [map_inv₀, ← inv_inv x, ← h2, Algebra.smul_def, mul_one]

theorem exists_denominator_regular_off_place (U0 : Place (Qb p) E) (x : E) (hx0 : x ≠ 0) :
    ∃ g : E, g ≠ 0 ∧ ∀ V : Place (Qb p) E, V ≠ U0 → g ∈ V.1 ∧ g * x ∈ V.1 := by
  obtain ⟨γ, hγ, _⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.riemann (k := Qb p) (F := E)
  obtain ⟨D0, hD0⟩ : ∃ D0 : Dv (Qb p) E, D0 = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dv (Qb p) x ⊓ 0 := ⟨_, rfl⟩
  have hd : deg (Finsupp.single U0 (γ - deg D0) + D0) = γ := by
    rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_add, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_single]; ring
  have h1 := hγ (Finsupp.single U0 (γ - deg D0) + D0)
  rw [hd] at h1
  obtain ⟨g, hg0, hg⟩ := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dim_riemannRoch_pos_iff _).1 (by omega : 0 < AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm (Qb p) (LL (Finsupp.single U0 (γ - deg D0) + D0)))
  refine ⟨g, hg0, fun V hV => ?_⟩
  have h2 := hg V
  have e : (Finsupp.single U0 (γ - deg D0) + D0) V = min (ord V x) 0 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hV, zero_add, hD0, Finsupp.inf_apply, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.principal_divisor_apply_eq_ord]
    rfl
  rw [e] at h2
  have a1 := min_le_left (ord V x) 0
  have a2 := min_le_right (ord V x) 0
  rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_mul V hg0 hx0]
  constructor <;> omega

def u3T (U : Place (Qb p) E) (φ : E →+* E) (hφ : Function.Surjective φ) (hc : ∀ c : Qb p, φ (algebraMap _ E c) = algebraMap _ E c) :
    Place (Qb p) E :=
  ⟨U.1.comap φ, fun c => by rw [ValuationSubring.mem_comap, hc]; exact U.2.1 c, fun h => U.2.2 (by
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, rfl⟩ := hφ z
    have : w ∈ U.1.comap φ := by rw [h]; trivial
    exact ValuationSubring.mem_comap.1 this)⟩

theorem valuation_comap_place_lt_one_iff (U : Place (Qb p) E) (φ : E →+* E) (hφ : Function.Surjective φ)
    (hc : ∀ c : Qb p, φ (algebraMap _ E c) = algebraMap _ E c) (z : E) :
    (u3T U φ hφ hc).1.valuation z < 1 ↔ U.1.valuation (φ z) < 1 := by
  rw [u3_lt, u3_lt]
  show (z = 0 ∨ z⁻¹ ∉ U.1.comap φ) ↔ _
  rw [ValuationSubring.mem_comap, map_inv₀, map_eq_zero]
end
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (L' : IntermediateField (Qb p) F)
  [Algebra (RatFunc (Qb p)) L'] [FiniteDimensional (RatFunc (Qb p)) L'] [IsScalarTower (Qb p) (RatFunc (Qb p)) L']

theorem u3_B_int (hu : ∀ c d : Qb p, ‖c + d‖ ≤ max ‖c‖ ‖d‖) (U : Place (Qb p) L') {x : F} (hx : x ∈ L')
    (hxU : U.1.valuation (⟨x, hx⟩ : L') < 1) {a : F} (ha : a ∈ ModelChart L' x) : (⟨a, ha.1⟩ : L') ∈ placeNormValuationSubring hu U := by
  have hR : elementSubring p x ≤ ((placeNormValuationSubring hu U).toSubring).map (algebraMap L' F) := (Subring.closure_le).2 (by
    rintro z (h | ⟨c, hc, rfl⟩)
    · subst h
      exact ⟨⟨z, hx⟩, ⟨0, by simp, by simpa using hxU⟩, rfl⟩
    · exact ⟨algebraMap _ L' c, ⟨c, hc, by rw [sub_self, map_zero]; exact zero_lt_one⟩, rfl⟩)
  have hRL : ∀ r : elementSubring p x, r.1 ∈ L' := fun r => by
    obtain ⟨b, _, e⟩ := hR r.2
    rw [← e]; exact b.2
  let ι : elementSubring p x →+* L' :=
    { toFun := fun r => ⟨r.1, hRL r⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ := ι.toAlgebra
  obtain ⟨P, hm, h0⟩ := ha.2
  have hi : IsIntegral (elementSubring p x) (⟨a, ha.1⟩ : L') := ⟨P, hm, by
    apply (algebraMap L' F).injective
    rw [map_zero, hom_eval₂]
    exact h0⟩
  refine mem_valuationSubring_of_isIntegral₆ hi (placeNormValuationSubring hu U) fun r => ?_
  obtain ⟨b, hb, e⟩ := hR r.2
  have : (algebraMap (elementSubring p x) L') r = b := Subtype.ext e.symm
  rw [this]; exact hb
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
