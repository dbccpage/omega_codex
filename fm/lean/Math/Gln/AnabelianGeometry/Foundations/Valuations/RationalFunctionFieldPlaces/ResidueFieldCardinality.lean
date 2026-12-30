import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.CenterOfPlace

noncomputable section

namespace PadicSections
namespace G
namespace ResidueFieldCardOnLine

open Polynomial HE LineArithmeticStep ConstantResidueUnique PolynomialResidueEval ResidueMapToConstants PlaceOverAlgebraicPoint

variable (p : ℕ) [Fact p.Prime]

section
variable (W : ValuationSubring (RatFuncZModClosure p)) {α : RatFuncZModClosure p} (hαk : α ∈ kF p)
  (hα : W.valuation (cX p - α) < 1)

def phi : W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) →+* kF p :=
  (rW p W hαk hα).comp ((algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).restrict
    (W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))).toSubring W.toSubring (fun _ hx => hx))

theorem phi_apply (x : W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))) :
    W.valuation (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) x - (phi p W hαk hα x : RatFuncZModClosure p)) < 1 :=
  valuation_sub_rW_lt_one p W hαk hα _

instance phi_local : IsLocalHom (phi p W hαk hα) := by
  constructor
  intro x hx
  by_contra hnu
  have hinv : (x : RatFunc (ZMod p))⁻¹ ∉ W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) := by
    intro hi
    apply hnu
    by_cases h0 : (x : RatFunc (ZMod p)) = 0
    · exact absurd hx (by
        have : x = 0 := Subtype.ext h0
        rw [this, map_zero]; exact not_isUnit_zero)
    · refine isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext ?_⟩
      show (x : RatFunc (ZMod p)) * (x : RatFunc (ZMod p))⁻¹ = 1
      exact mul_inv_cancel₀ h0
  have hlt : W.valuation (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) x) < 1 := by
    rw [SplitPlaceFixedPolynomial.lt_one_iff]
    right
    rw [← map_inv₀]
    exact hinv
  have h0 : (phi p W hαk hα x : RatFuncZModClosure p) = 0 :=
    rW_eq_of_valuation_sub_lt_one p W hαk hα _ (kF p).zero_mem (by rw [sub_zero]; exact hlt)
  have : phi p W hαk hα x = 0 := Subtype.ext h0
  rw [this] at hx
  exact not_isUnit_zero hx

theorem phi_mem_iff {m : ℕ} (hO : ChebotarevFiniteFieldSplit.Orb p m α) (t : RatFuncZModClosure p) :
    (∃ x, (phi p W hαk hα x : RatFuncZModClosure p) = t) ↔ t ^ (p ^ m) = t := by
  have hff := (FiniteFieldFrobeniusOrbit.pow_eq_self_iff_aeval_and_card_roots_PX p hO).1
  constructor
  · rintro ⟨x, rfl⟩
    set f : RatFunc (ZMod p) := (x : RatFunc (ZMod p)) with hfx
    have hden : aeval α f.denom ≠ 0 := (comap_iff p W hαk hα f).mp x.2
    set t' := aeval α f.num / aeval α f.denom
    have ht'k : t' ∈ kF p := (kF p).div_mem (aeval_mem p hαk _) (aeval_mem p hαk _)
    have hD1 := valuation_aX_eq_one_of_aeval_ne_zero p W hαk hα f.denom hden
    have hD0 : aX p f.denom ≠ 0 := by
      intro h; rw [h, map_zero] at hD1; exact zero_ne_one hD1
    have hf : algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) f = aX p f.num / aX p f.denom := by
      rw [aX_eq_algebraMap, aX_eq_algebraMap, ← map_div₀, RatFunc.num_div_denom]
    have hclose : W.valuation (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) f - t') < 1 := by
      have e : algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) f - t' =
          ((aX p f.num - aeval α f.num) - t' * (aX p f.denom - aeval α f.denom)) / aX p f.denom := by
        have ht' : t' * aeval α f.denom = aeval α f.num := div_mul_cancel₀ _ hden
        rw [hf]; field_simp; linear_combination -ht'
      rw [e, map_div₀, hD1, div_one]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (valuation_aX_sub_aeval_lt_one p W hαk hα _) ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).mpr
        (mem_valuationSubring_of_mem_kF p W ht'k))) (valuation_aX_sub_aeval_lt_one p W hαk hα _)
    have heq : (phi p W hαk hα x : RatFuncZModClosure p) = t' :=
      residue_unique p W (phi p W hαk hα x).2 ht'k (phi_apply p W hαk hα x) hclose
    rw [heq, div_pow, ← FiniteFieldFrobeniusOrbit.aeval_pow, ← FiniteFieldFrobeniusOrbit.aeval_pow, hO.2.1]
  · intro ht
    obtain ⟨g, rfl⟩ := (hff t).mp ht
    refine ⟨⟨algebraMap _ _ g, ?_⟩, ?_⟩
    · show algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) (algebraMap _ _ g) ∈ W
      rw [← aX_eq_algebraMap]; exact aX_mem_of_cX_mem p W (cX_mem_valuationSubring p W hαk hα) g
    · apply residue_unique p W (phi p W hαk hα _).2 (aeval_mem p hαk g)
        (phi_apply p W hαk hα _)
      have := valuation_aX_sub_aeval_lt_one p W hαk hα g
      rw [aX_eq_algebraMap] at this
      exact this

include hαk hα in
theorem card_res {m : ℕ} (hO : ChebotarevFiniteFieldSplit.Orb p m α) :
    Nat.card (IsLocalRing.ResidueField (W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)))) = p ^ m := by
  classical
  set ψ := IsLocalRing.ResidueField.lift (phi p W hαk hα)
  set ψ' : IsLocalRing.ResidueField (W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))) → RatFuncZModClosure p :=
    fun u => ((ψ u : kF p) : RatFuncZModClosure p)
  have hinj : Function.Injective ψ' := Subtype.val_injective.comp ψ.injective
  have hrange : Set.range ψ' = ↑((FiniteFieldFrobeniusOrbit.FrobeniusFixedPointPolynomial p m).roots.toFinset) := by
    ext t
    rw [Finset.mem_coe, FiniteFieldFrobeniusOrbit.mem_roots_PX_iff p hO.1, ← phi_mem_iff p W hαk hα hO]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective u
      exact ⟨x, by simp [ψ', ψ]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨IsLocalRing.residue _ x, by simp [ψ', ψ]⟩
  rw [← Nat.card_range_of_injective hinj, hrange, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    (FiniteFieldFrobeniusOrbit.pow_eq_self_iff_aeval_and_card_roots_PX p hO).2]

end

end ResidueFieldCardOnLine
end G
end PadicSections
