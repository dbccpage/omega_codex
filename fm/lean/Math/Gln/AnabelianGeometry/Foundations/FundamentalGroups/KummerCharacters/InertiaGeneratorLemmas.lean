import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootsInTower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.RationalPlaces

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

theorem place_valuation_algebraMap_eq_one₁₀ {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F) (d : K)
    (hd : d ≠ 0) : V.1.valuation (algebraMap K F d) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 d)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 d⁻¹)
  refine eq_one_of_le_one_of_mul_eq_one h1 h2 ?_
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ hd, map_one, map_one]

theorem valuation_algebraMap_eq_one_of_comap_eq₂ {L E : Type} [Field L] [Field E] [Algebra L E] (W : ValuationSubring E)
    (U : ValuationSubring L) (hU : W.comap (algebraMap L E) = U) (x : L)
    (hx : U.valuation x = 1) : W.valuation (algebraMap L E x) = 1 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h1 : x ∈ U := (U.valuation_le_one_iff _).1 hx.le
  have h2 : x⁻¹ ∈ U := (U.valuation_le_one_iff _).1 (by rw [map_inv₀, hx, inv_one])
  rw [← hU] at h1 h2
  refine eq_one_of_le_one_of_mul_eq_one ((W.valuation_le_one_iff _).2 h1) ((W.valuation_le_one_iff _).2 h2) ?_
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]

variable {k' : Type} [Field k'] [IsAlgClosed k']

theorem isUnif_X_sub_C_of_overPt (V : HPlace k' (RatFunc k')) (c : k') (hV : OverPt (some c) V) :
    IsUnif V (RatFunc.X - algebraMap k' (RatFunc k') c) := by
  have hV' : V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') c) < 1 := hV
  have hX : V.1.valuation (RatFunc.X : RatFunc k') ≤ 1 := by
    have : (RatFunc.X : RatFunc k') = (RatFunc.X - algebraMap k' (RatFunc k') c) +
        algebraMap k' (RatFunc k') c := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hV'.le ((V.1.valuation_le_one_iff _).2 (V.2.1 c)))
  obtain ⟨b, hb⟩ := exists_isUnif_X_sub_of_valuation_le_one V hX
  by_cases hbc : b = c
  · rw [← hbc]; exact hb
  exfalso
  have e : RatFunc.X - algebraMap k' (RatFunc k') c = (RatFunc.X - algebraMap k' (RatFunc k') b) +
      algebraMap k' (RatFunc k') (b - c) := by rw [map_sub]; ring
  have h1 : V.1.valuation (algebraMap k' (RatFunc k') (b - c)) = 1 :=
    place_valuation_algebraMap_eq_one₁₀ V _ (sub_ne_zero.2 hbc)
  have h2 := Valuation.map_add_eq_of_lt_left (v := V.1.valuation)
    (x := algebraMap k' (RatFunc k') (b - c)) (y := RatFunc.X - algebraMap k' (RatFunc k') b)
    (by rw [h1]; exact hb.1)
  rw [e, add_comm, h2, h1] at hV'
  exact lt_irrefl _ hV'

omit [IsAlgClosed k'] in
theorem valuation_X_sub_C_eq_one_of_ne (V : HPlace k' (RatFunc k')) (c c' : k') (hV : OverPt (some c) V)
    (hc : c' ≠ c) : V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') c') = 1 := by
  have hV' : V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') c) < 1 := hV
  have e : RatFunc.X - algebraMap k' (RatFunc k') c' = (RatFunc.X - algebraMap k' (RatFunc k') c) +
      algebraMap k' (RatFunc k') (c - c') := by rw [map_sub]; ring
  have h1 : V.1.valuation (algebraMap k' (RatFunc k') (c - c')) = 1 :=
    place_valuation_algebraMap_eq_one₁₀ V _ (sub_ne_zero.2 hc.symm)
  rw [e, add_comm, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact hV'), h1]

omit [IsAlgClosed k'] in
theorem isUnif_inv_X_of_overPt_infty (V : HPlace k' (RatFunc k')) (hV : OverPt none V) :
    IsUnif V (RatFunc.X : RatFunc k')⁻¹ := isUnif_inv_X_of_one_lt_valuation V hV

omit [IsAlgClosed k'] in
theorem inf_other (V : HPlace k' (RatFunc k')) (hV : OverPt none V) (c : k') :
    V.1.valuation ((RatFunc.X - algebraMap k' (RatFunc k') c) * (RatFunc.X : RatFunc k')⁻¹) = 1 := by
  have hV' : 1 < V.1.valuation (RatFunc.X : RatFunc k') := hV
  have hX0 : (RatFunc.X : RatFunc k') ≠ 0 := RatFunc.X_ne_zero
  have e : (RatFunc.X - algebraMap k' (RatFunc k') c) * (RatFunc.X : RatFunc k')⁻¹ =
      1 - algebraMap k' (RatFunc k') c * (RatFunc.X : RatFunc k')⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hX0]
  rw [e]
  apply Valuation.map_one_sub_of_lt
  rw [map_mul, map_inv₀]
  calc V.1.valuation (algebraMap k' (RatFunc k') c) * (V.1.valuation RatFunc.X)⁻¹
      ≤ 1 * (V.1.valuation RatFunc.X)⁻¹ :=
        mul_le_mul' ((V.1.valuation_le_one_iff _).2 (V.2.1 c)) le_rfl
    _ = (V.1.valuation RatFunc.X)⁻¹ := one_mul _
    _ < 1 := inv_lt_one_of_one_lt₀ hV'

omit [IsAlgClosed k'] in
theorem valuation_eq_one_of_mem_of_inv_mem₁₂ {E : Type} [Field E] (W : ValuationSubring E) (y : E) (hy0 : y ≠ 0)
    (h1 : y ∈ W) (h2 : y⁻¹ ∈ W) : W.valuation y = 1 := by
  refine eq_one_of_le_one_of_mul_eq_one ((W.valuation_le_one_iff _).2 h1) ((W.valuation_le_one_iff _).2 h2) ?_
  rw [← map_mul, mul_inv_cancel₀ hy0, map_one]

omit [IsAlgClosed k'] in
theorem kummerCharacter_inertiaGenerator_of_valuation {l n : ℕ} [Fact l.Prime] (a : Fin n → Option k') (z : ℕ → k')
    (hz : twRoots k' l z) (r : ℕ → MarkedLineTower l a) (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (ch : MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l])
    (hrel : ∀ (σ : MarkedLineGaloisGroup l a) m, σ (r m) =
      cM l a (z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch σ))).val) * r m)
    (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)) (si : MarkedLineGaloisGroup l a)
    (hsi : twCan z W si) (V : HPlace k' (RatFunc k'))
    (hV : W.1.comap (algebraMap (RatFunc k') (MarkedLineTower l a)) = V.1)
    (t : RatFunc k') (ht : IsUnif V t) (m : ℤ)
    (hc : W.1.valuation (r 0 * algebraMap (RatFunc k') (MarkedLineTower l a) t ^ (-m)) = 1) :
    Multiplicative.toAdd (ch si) = (m : ℤ_[l]) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro A
  set x := (PadicInt.toZModPow A (Multiplicative.toAdd (ch si))).val with hx
  have hW := hsi.2 V hV t ht A m (r A) (hr0 A) (by rw [PadicKummerCharacter.root_pow r hrs A]; exact hc)
  rw [hrel si A, mul_div_cancel_right₀ _ (hr0 A)] at hW
  have hzA : z A ≠ 0 := (hz A).1.ne_zero (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
  have e : cM l a (z A ^ x) - algebraMap (RatFunc k') (MarkedLineTower l a)
      (algebraMap k' (RatFunc k') (z A)) ^ m =
      algebraMap (RatFunc k') (MarkedLineTower l a) (algebraMap k' (RatFunc k') (z A ^ (x : ℤ) - z A ^ m)) := by
    simp only [cM, map_sub, map_zpow₀, zpow_natCast, map_pow]
  rw [e] at hW
  have heq : z A ^ (x : ℤ) = z A ^ m := by
    by_contra hd
    have hd' := sub_ne_zero.2 hd
    have hv := valuation_eq_one_of_mem_of_inv_mem₁₂ W.1 _ ((map_ne_zero _).2 ((map_ne_zero _).2 hd'))
      (W.2.2 _) (by rw [← map_inv₀, ← map_inv₀]; exact W.2.2 _)
    rw [hv] at hW
    exact lt_irrefl _ hW
  have h1 : z A ^ ((x : ℤ) - m) = 1 := by
    rw [zpow_sub₀ hzA, heq, div_self (zpow_ne_zero _ hzA)]
  rw [(hz A).1.zpow_eq_one_iff_dvd] at h1
  have h2 : ((m : ℤ) : ZMod (l ^ A)) = (((x : ℕ) : ℤ) : ZMod (l ^ A)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact_mod_cast h1
  rw [map_intCast, h2, Int.cast_natCast, hx, ZMod.natCast_zmod_val]

end HR
end G
end PadicSections
