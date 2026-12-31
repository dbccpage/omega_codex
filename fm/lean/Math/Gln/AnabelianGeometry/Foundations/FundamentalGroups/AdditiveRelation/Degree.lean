import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.Residue
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.InertiaResidueField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.DegreeExistence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.FrobeniusDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.DegreeUniqueness

noncomputable section

namespace PadicSections
namespace G

theorem valuation_lt_one_of_stabilizes_valuationSubring {L : Type} [Field L] (W : ValuationSubring (HE.Cl L)) (h : HE.GK L)
    (hk : ∀ a, h a ∈ W ↔ a ∈ W) {y : HE.Cl L} (hy : W.valuation y < 1) : W.valuation (h y) < 1 := by
  by_cases hy0 : y = 0
  · rw [hy0, map_zero, map_zero]; exact zero_lt_one
  have hhy : h y ≠ 0 := by rwa [ne_eq, map_eq_zero_iff _ h.injective]
  refine (valuation_lt_one_iff_inv_notMem₆ W (h y) hhy).2 ?_
  rw [← map_inv₀, hk]
  exact (valuation_lt_one_iff_inv_notMem₆ W y hy0).1 hy

theorem frobeniusImageAtInertialPair_holds : FrobeniusImageAtInertialPair := by
  intro h1a h1b h1c hVH hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin ha j b hAt s W hhit g N
    hFr hkeep
  have hchK : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have hchF : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_ringHom ((algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).injective p
  have hW : W ≠ ⊤ := by
    rintro rfl
    obtain ⟨ta, -, -, -, -, -, hta, hin', -, -⟩ := hhit
    apply hta
    refine AlgEquiv.ext fun x => ?_
    rw [AlgEquiv.one_apply]
    by_contra hne
    have h2 := hin'.2 x (ValuationSubring.mem_top x)
    exact (valuation_lt_one_iff_inv_notMem₆ _ _ (sub_ne_zero.2 hne)).1 h2 (ValuationSubring.mem_top _)
  obtain ⟨e, he⟩ := automorphismDegreeExists_holds p (RatFunc (ZMod p)) (th g)
  have h1 := hin.deg g e he
  have h2 := frobeniusHasDegree_holds p K' g s N hFr
  have hu := automorphismDegreeUnique_holds p K' g _ _ h1 h2
  have hconst : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g c = c ^ (p ^ N) := by
    intro c hc
    obtain ⟨k, hk, hck⟩ := id hc
    set kk : ℕ+ := ⟨k, by omega⟩ with hkk
    have h3 := he kk c hc hck
    have hek : a.1 kk * e.1 kk = ((N : ℕ) : ZMod kk) := hu kk
    rw [ha kk, one_mul] at hek
    rw [h3, hek, ZMod.val_natCast]
    change c ^ p ^ (N % k) = _
    conv_rhs => rw [← Nat.div_add_mod N k, pow_add, pow_mul, ScalingByConstants.iter hck]
  refine ⟨hFr.1, hkeep, fun x hx => ?_⟩
  obtain ⟨c, hc, hxc⟩ := integralCongruentToConstant_holds p W hW x hx
  have e1 : th g x - x ^ (p ^ N) = th g (x - c) - (x - c) ^ (p ^ N) := by
    rw [map_sub, hconst c hc, sub_pow_char_pow]; ring
  rw [e1]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (valuation_lt_one_of_stabilizes_valuationSubring W (th g) hkeep hxc) ?_)
  rw [map_pow]
  exact pow_lt_one₀ zero_le' hxc (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

end G
end PadicSections
