import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProperCurveRank.PicardDivisibility
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProperCurveRank.HurwitzPrimeIndex
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.RankGenusFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow

noncomputable section

namespace PadicSections
namespace G

open B

theorem twRoots_pow_prime_pow {k : Type} [Field k] {l : ℕ} {z : ℕ → k} (hz : twRoots k l z) (n : ℕ) :
    z (1 + n) ^ (l ^ n) = z 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, show 1 + (n + 1) = (1 + n) + 1 by omega, pow_succ', pow_mul, (hz (1 + n)).2]

theorem character_lifting_unramified_tower (hK : TowerKummerTheory) {k L A : Type} [Field k] [Field L] [Algebra k L]
    [Field A] [Algebra L A] (l : ℕ) (S : Set (HPlace k L)) (hTow : twTowHyp k L A l S)
    (hS0 : S.ncard = 0) : CgLift l (towerGaloisGroup₂ k L A l S) := by
  have hFun := fun H hH => (ptFun_holds k L A l S hTow H hH).1
  obtain ⟨hk, hCI, hF, hA, halg, hl, hl0, hHS⟩ := hTow
  haveI := hk
  have hB : twBase k L A l := ⟨hk, hF, hA, halg, hl, hl0⟩
  have hS : S = ∅ := (Set.ncard_eq_zero hHS.1).1 hS0
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := k) hl hl0
  haveI : NeZero l := ⟨hl.ne_zero⟩
  intro H hH χ c hc
  haveI : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  letI := layerConstantAlgebra H
  have hFH : IsFunField k (towerLayerField H) := hFun H hH
  have hSH := layerPlaces_empty hS H
  obtain ⟨f, hf, hrel1⟩ := (hK k L A l S hB z hz H hH 1).2.1 (characterPowOneEquiv H χ).1
    (characterPowOneEquiv H χ).2
  obtain ⟨D, hD, hDl⟩ := hf
  have hDl' : ∀ V, (l : ℤ) ∣ D V := fun V => by
    have := hDl V (by rw [hSH]; exact Set.notMem_empty V)
    simpa using this
  obtain ⟨u, D', hD', hD'l⟩ := exists_isDivOf_mul_inv_pow_prime_pow_dvd hCI hFH hl hl0 c hc f D hD hDl'
  have hf'U : f * (u ^ l)⁻¹ ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c) := ⟨D', hD', fun V _ => hD'l V⟩
  obtain ⟨ψ, hψo, hψ⟩ := (hK k L A l S hB z hz H hH c).2.2.2.1 _ hf'U
  obtain ⟨Y, hY⟩ := (hK k L A l S hB z hz H hH c).1 _ hf'U
  refine ⟨ψ, hψo, fun h => ?_⟩
  let Z : ℕ → (twT k L A l S) := fun a => algebraMap L (twT k L A l S) (algebraMap k L (z a))
  let uu : (twT k L A l S) := ((u : towerLayerField H) : (twT k L A l S))
  let w : (twT k L A l S) := Y ^ (l ^ (c - 1)) * uu
  have hu0 : uu ≠ 0 := by
    intro h0
    exact u.ne_zero (Subtype.ext (by simpa [uu] using h0))
  have hcc : l ^ (c - 1) * l = l ^ c := by rw [← pow_succ]; congr 1; omega
  have hw : w ^ (l ^ 1) = (((f : towerLayerField H)) : (twT k L A l S)) := by
    have hY' : Y ^ (l ^ c) = ((f : towerLayerField H) : (twT k L A l S)) * (uu ^ l)⁻¹ := by
      rw [hY]
      simp [uu, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    rw [pow_one, mul_pow, ← pow_mul, hcc, hY', mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu0),
      mul_one]
  have hfix : (h : towerGaloisGroup₂ k L A l S) uu = uu :=
    (IntermediateField.mem_fixedField_iff _ _).1 (u : towerLayerField H).2 h h.2
  have h1 := hrel1 h w hw
  have h2 : (h : towerGaloisGroup₂ k L A l S) w = Z 1 ^ (Multiplicative.toAdd (ψ h)).val * w := by
    have hzc : Z c ^ (l ^ (c - 1)) = Z 1 := by
      have := twRoots_pow_prime_pow hz (c - 1)
      rw [show 1 + (c - 1) = c by omega] at this
      simp only [Z, ← map_pow, this]
    simp only [w, map_mul, map_pow, hfix]
    rw [hψ h Y hY, mul_pow, ← pow_mul, mul_comm _ (l ^ (c - 1)), pow_mul, hzc]
    ring
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero _ hl.ne_zero)] at hw
    exact f.ne_zero (Subtype.ext (by simpa using hw.symm))
  have he : Z 1 ^ (Multiplicative.toAdd (ψ h)).val =
      Z 1 ^ (Multiplicative.toAdd ((characterPowOneEquiv H χ).1 h)).val :=
    mul_right_cancel₀ hw0 (h2.symm.trans h1)
  have hZ1 : IsPrimitiveRoot (Z 1) l := by
    have := ((hz 1).1.map_of_injective (algebraMap k L).injective).map_of_injective
      (algebraMap L (twT k L A l S)).injective
    simpa using this
  have hval : (Multiplicative.toAdd ((characterPowOneEquiv H χ).1 h)).val =
      (Multiplicative.toAdd (χ.1 h)).val := ZMod.ringEquivCongr_val _ _
  rw [hval, ← pow_mod_orderOf, ← hZ1.eq_orderOf] at he
  have hmod := hZ1.pow_inj (Nat.mod_lt _ hl.pos) (ZMod.val_lt _) he
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_mod, hmod, ZMod.natCast_zmod_val]

end G
end PadicSections

end
