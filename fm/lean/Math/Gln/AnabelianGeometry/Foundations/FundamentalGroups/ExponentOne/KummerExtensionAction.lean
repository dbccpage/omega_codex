import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerCharacterReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.FrobeniusDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Main
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.InertiaClosure

noncomputable section

namespace PadicSections
namespace G

def kummerExtensionField (p : ℕ) [Fact p.Prime] (u : HE.Cl (RatFunc (ZMod p))) :
    IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) :=
  IntermediateField.adjoin (RatFunc (ZMod p)) (HE.kSet (K := RatFunc (ZMod p)) p ∪ {u})

def KummerRootUnramifiedPlace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (c : Fin m → HE.Cl (RatFunc (ZMod p))), Function.Injective c →
    (∀ i, c i ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    ∃ w : ValuationSubring (HE.kz (F := ZMod p) p), w ≠ ⊤ ∧
      ∀ r : ℕ, r.Prime → r ≠ p → ∀ (k : Fin m → ℤ) (u : HE.Cl (RatFunc (ZMod p))),
        u ^ r = ∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ (k i) →
        ∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
          W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w →
          ∀ g : HE.GK (RatFunc (ZMod p)), HE.InertAt g W → g u = u

def KummerExtensionDegreeBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (c : Fin m → HE.Cl (RatFunc (ZMod p))), Function.Injective c →
    (∀ i, c i ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    ∀ r : ℕ, r.Prime → r ≠ p → ∀ k : Fin m → ℤ, (∃ i, ¬ (r : ℤ) ∣ k i) →
    ∀ u : HE.Cl (RatFunc (ZMod p)), u ^ r = ∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ (k i) →
      r ≤ (HE.kz (F := ZMod p) p).relfinrank (kummerExtensionField p u)

def KummerExtensionSeparable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (c : Fin m → HE.Cl (RatFunc (ZMod p))),
    (∀ i, c i ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    ∀ r : ℕ, r.Prime → r ≠ p → ∀ (k : Fin m → ℤ) (u : HE.Cl (RatFunc (ZMod p))),
      u ^ r = ∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ (k i) →
      ∀ x ∈ kummerExtensionField p u, IsSeparable (RatFunc (ZMod p)) x

theorem fixes_constants_of_inertAt (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [CharP E p]
    (W : ValuationSubring (HE.Cl E)) (g : HE.GK E) (hg : HE.InertAt g W) :
    ∀ c ∈ HE.kSet (K := E) p, g c = c := by
  intro c ⟨n, hn1, hc⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : CharP (HE.Cl E) p := charP_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective p
  have hK : p ^ n - 1 ≠ 0 := by
    have : 2 ≤ p ^ n := le_trans hp2 (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn1)
    omega
  have hmem : c ∈ W := by
    by_cases h0 : c = 0
    · rw [h0]; exact W.zero_mem
    rw [← ValuationSubring.valuation_le_one_iff]
    by_contra hlt
    push Not at hlt
    have h1 := congrArg W.valuation (pow_pow_sub_one_eq_one p n hp2 hn1 c h0 hc)
    rw [map_pow, map_one] at h1
    have := one_lt_pow₀ hlt hK
    rw [h1] at this
    exact lt_irrefl _ this
  have hgc : g c ^ (p ^ n) = g c := by rw [← map_pow, hc]
  have hδ : (g c - c) ^ (p ^ n) = g c - c := by rw [sub_pow_char_pow, hgc, hc]
  by_contra hne
  have h0 : g c - c ≠ 0 := sub_ne_zero.mpr hne
  have h1 := congrArg W.valuation (pow_pow_sub_one_eq_one p n hp2 hn1 _ h0 hδ)
  rw [map_pow, map_one] at h1
  have := pow_lt_one₀ zero_le (hg.2 c hmem) hK
  rw [h1] at this
  exact lt_irrefl _ this

theorem fixes_kummer_extension_of_fixes_constants_and_root (p : ℕ) [Fact p.Prime] (u : HE.Cl (RatFunc (ZMod p)))
    (h : HE.GK (RatFunc (ZMod p))) (hc : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, h c = c)
    (hu : h u = u) : ∀ x ∈ kummerExtensionField p u, h x = x := by
  have hle : kummerExtensionField p u ≤ IntermediateField.fixedField (Subgroup.zpowers h) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    have hys : h ∈ MulAction.stabilizer (HE.GK (RatFunc (ZMod p))) y := by
      rcases hy with hy | hy
      · exact hc y hy
      · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hu
    exact (Subgroup.zpowers_le.mpr hys) hf
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ _).mp (hle hx) h (Subgroup.mem_zpowers h)

theorem geometricImageMovesRoot_of_kummer_extension (h3 : UnpairedPointSubsingleton) (h4 : InertialPairFiberFinite) (h1b : InertialPairUniqueUpToInertia)
    (hW : KummerRootUnramifiedPlace) (hD : KummerExtensionDegreeBound) (hS : KummerExtensionSeparable) :
    GeometricImageMovesRoot := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin m c hcinj hck
  obtain ⟨w, hw, hwu⟩ := hW p m c hcinj hck
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  refine ⟨max ((InertialPairPointsOver p th w).ncard + 1) p, ?_⟩
  intro r hr hrB k hk u hu
  have hrp : r ≠ p := by
    intro h; have := lt_of_le_of_lt (le_max_right _ _) hrB; omega
  have hrB' : (InertialPairPointsOver p th w).ncard + 1 < r := lt_of_le_of_lt (le_max_left _ _) hrB
  by_contra hall
  push Not at hall
  have hdeg := hD p m c hcinj hck r hr hrp k hk u hu
  have hkzle : HE.kz (F := ZMod p) p ≤ kummerExtensionField p u :=
    IntermediateField.adjoin_le_iff.mpr (fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl hx))
  have hfixed : IsGeometricImageFixedExtension p th (kummerExtensionField p u) :=
    ⟨hkzle, by have := hr.two_le; omega, hS p m c hck r hr hrp k u hu,
      fun g hg x hx => fixes_kummer_extension_of_fixes_constants_and_root p u (th g) ((hin.ker g).mpr hg) (hall g hg) x hx⟩
  have hin5 : ∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w →
      ∀ g, HE.InertAt g W → ∀ x ∈ kummerExtensionField p u, g x = x :=
    fun W hW g hg x hx => fixes_kummer_extension_of_fixes_constants_and_root p u g (fixes_constants_of_inertAt p W g hg)
      (hwu r hr hrp k u hu W hW g hg) x hx
  have h5 := unramified_degree_bound_holds h3 h4 h1b inertialPairEquivariant_holds hC hN hH p l hl hpl F K' hK th a hin
    (kummerExtensionField p u) hfixed w hw hin5
  omega

end G
end PadicSections
