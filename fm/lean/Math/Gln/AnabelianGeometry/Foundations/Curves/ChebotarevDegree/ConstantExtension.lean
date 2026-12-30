import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.FibreBound
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.FixedResidues
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.SmallDegreePoints
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.ResidueFieldCard

noncomputable section
namespace PadicSections
namespace G
namespace TwistedFrobeniusFixedPlaces
open PadicSections.B PadicSections.G.FunctionFieldChebotarev

variable {ka E E₁ : Type} [Field ka] [Finite ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁]
  {σ : E₁ ≃ₐ[E] E₁}

def fE (T : ConstantExtensionTwist ka E E₁ σ) : E →+* T.L := (algebraMap E₁ T.L).comp (algebraMap E E₁)

omit [Finite ka] in
theorem res1 (T : ConstantExtensionTwist ka E E₁ σ) (y : E₁) :
    T.ps.σ (algebraMap E₁ T.L y) = algebraMap E₁ T.L (σ y) := T.res 1 rfl y

theorem iterate_fixes_base_field (T : ConstantExtensionTwist ka E E₁ σ) (m : ℕ) (x : E) : (⇑T.ps.σ)^[m] (fE T x) = fE T x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    change T.ps.σ (algebraMap E₁ T.L (algebraMap E E₁ x)) = _
    rw [res1, AlgEquiv.commutes]; rfl

theorem hq : 2 ≤ Nat.card ka := Finite.one_lt_card_iff_nontrivial.2 inferInstance

theorem hQ (T : ConstantExtensionTwist ka E E₁ σ) (m : ℕ) (hm : 1 ≤ m) : 1 < (Nat.card ka ^ T.a) ^ m :=
  Nat.one_lt_pow (by omega) (Nat.one_lt_pow (by have := T.a_pos; omega) (by have := hq (ka := ka); omega))

theorem transcendental_not_mem_constants (T : ConstantExtensionTwist ka E E₁ σ) {t : E} (ht : Transcendental ka t) :
    fE T t ∉ Set.range (algebraMap T.k T.L) := by
  rintro ⟨c, hc⟩
  have h1 : T.ps.σ (fE T t) = fE T t := iterate_fixes_base_field T 1 t
  rw [← hc, T.frob] at h1
  have h2 : fE T (t ^ (Nat.card ka ^ T.a)) = fE T t := by rw [map_pow, ← hc, ← map_pow, h1]
  have := hQ T 1 le_rfl
  rw [pow_one] at this
  exact ChebotarevResidueCount.pow_ne_of_trans ht this ((fE T).injective h2)

theorem inv_lt {k L : Type} [Field k] [Field L] [Algebra k L] (V : HPlace k L) {x : L} (hx : x ∉ V.1) :
    V.1.valuation x⁻¹ < 1 := by
  have h1 : 1 < V.1.valuation x := by rw [← not_le, V.1.valuation_le_one_iff]; exact hx
  rw [map_inv₀, inv_lt_one₀ (lt_trans zero_lt_one h1)]; exact h1

theorem finite_fixed_places (T : ConstantExtensionTwist ka E E₁ σ) (hE : IsFunField ka E) : FinFix (HPlace T.k T.L) (K.PlacePermOfAut T.ps) := by
  have := T.ac
  intro m hm
  obtain ⟨t, ht, -⟩ := hE.2.1
  have hb := transcendental_not_mem_constants T ht
  have hb0 : fE T t ≠ 0 := fun h => hb ⟨0, by rw [h, map_zero]⟩
  refine ((finite_places_valuation_lt_one₅ T.fun_field (inv_ne_zero hb0)).union
    (Set.Finite.biUnion (ChebotarevSmallDegreeRoots.rt T.k ((Nat.card ka ^ T.a) ^ m)).finite_toSet fun c _ =>
      finite_places_valuation_lt_one₅ T.fun_field (y := fE T t - algebraMap T.k T.L c)
        (sub_ne_zero.2 fun h => hb ⟨c, h.symm⟩))).subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV
  by_cases hbV : fE T t ∈ V.1
  · right
    have hc := fontaineMazurCompatibleSystem₂_value T.fun_field hbV
    have e := ChebotarevFixedPlaceResidue.fix_val T.ps T.frob hV (iterate_fixes_base_field T m t) hc
    simp only [Set.mem_iUnion]
    exact ⟨_, (ChebotarevSmallDegreeRoots.mem_powFixedRoots_iff (hQ T m hm) _).2 e, hc⟩
  · left; exact inv_lt V hbV

omit [Finite ka] in
theorem frob_gen (T : ConstantExtensionTwist ka E E₁ σ) {s : ℕ} {V : HPlace T.k T.L} (hV : (K.PlacePermOfAut T.ps ^ s) V = V)
    {b : T.L} (hb : b ∈ V.1) :
    V.1.valuation ((⇑T.ps.σ)^[s] b - b ^ (Nat.card ka ^ (T.a * s))) < 1 := by
  have := T.ac
  have hc := fontaineMazurCompatibleSystem₂_value T.fun_field hb
  have h1 := ChebotarevFixedPlaceResidue.fix_res T.ps T.frob hV hc
  rw [← pow_mul] at h1
  have h2 := ChebotarevResidueCount.pow_sub_lt V.1 hb (V.2.1 _) hc (Nat.card ka ^ (T.a * s))
  rw [← map_pow] at h2
  have e : (⇑T.ps.σ)^[s] b - b ^ (Nat.card ka ^ (T.a * s)) =
      ((⇑T.ps.σ)^[s] b - algebraMap T.k T.L (PlaceValue V b ^ Nat.card ka ^ (T.a * s))) -
        (b ^ (Nat.card ka ^ (T.a * s)) - algebraMap T.k T.L (PlaceValue V b ^ Nat.card ka ^ (T.a * s))) := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)


end TwistedFrobeniusFixedPlaces
end G
end PadicSections
