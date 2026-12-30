import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.GenericCurveStatement
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.GeometryGluing
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def PicZeroPrimaryTorsionPushUnit {F : Type} [Field F] {Y : Type} [Field Y] [Algebra (RatFuncClosure F) Y] (l : ℕ)
    (io : Y ≃ₐ[RatFuncClosure F] Y) : (AddMonoid.End (PicZeroPrimaryTorsion (RatFuncClosure F) Y l))ˣ where
  val := PrimaryTorsionPush l (ConstAutOfAlgEquiv io)
  inv := PrimaryTorsionPush l (ConstAutOfAlgEquiv io⁻¹)
  val_inv := by
    rw [← primaryTorsionPush_mul, ← constAutOfAlgEquiv_mul, mul_inv_cancel, constAutOfAlgEquiv_one, primaryTorsionPush_one]
  inv_val := by
    rw [← primaryTorsionPush_mul, ← constAutOfAlgEquiv_mul, inv_mul_cancel, constAutOfAlgEquiv_one, primaryTorsionPush_one]

theorem exists_add_mul_ne_zero {F : Type} [Field F] (c d : F) (hd : d ≠ 0) : ∃ t₀ : F, c + d * t₀ ≠ 0 := by
  by_cases hc : c = 0
  · exact ⟨1, by rw [hc, zero_add, mul_one]; exact hd⟩
  · exact ⟨0, by rw [mul_zero, add_zero]; exact hc⟩

theorem kloostermanJacobianExists_of_parts (hTF : FrobeniusTraceFormula.TraceFormulaModPrimePower) (hDiv : TorsionDivisibleOfCard) (hGen : KloostermanGenericCurveExists)
    (hRed : KloostermanGoodReduction) (hUnr : KloostermanInertiaFixesTrace) (hOp : KloostermanOpenStabilizer) (hFix : KloostermanFixedPlaces) :
    KloostermanJacobianTorsionExists := by
  intro l _ hl2 F _ _ _ hF c d hd
  have hl : l.Prime := Fact.out
  have : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  obtain ⟨Y, _, _, z, y, σ, κ, io, hG⟩ := hGen F hF c d hd
  have hcnt : ∃ r : ℕ, ∀ n : ℕ, Finite (Pic0Tors (RatFuncClosure F) Y (l ^ n)) ∧
      Nat.card (Pic0Tors (RatFuncClosure F) Y (l ^ n)) = l ^ (r * n) := by
    obtain ⟨t₀, ht₀⟩ := exists_add_mul_ne_zero c d hd
    obtain ⟨Y₀, _, _, z₀, y₀, κ₀, hFib, ⟨w, hw, hv⟩, hW⟩ :=
      hRed l hl2 F hF c d hd Y z y σ κ io hG t₀ ht₀
    obtain ⟨g₀, hg₀⟩ := hFib.2.1
    refine ⟨2 * g₀, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hs : Subsingleton (Pic0Tors (RatFuncClosure F) Y (l ^ 0)) :=
        ⟨fun a b => Subtype.ext (by
          have key : ∀ v : PicardZero (RatFuncClosure F) Y, (l ^ 0) • v = 0 → v = 0 := fun v hv => by
            rwa [pow_zero, one_smul] at hv
          rw [key _ a.2, key _ b.2])⟩
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_eq_one_iff_unique.mpr ⟨hs, ⟨0⟩⟩]; simp
    · obtain ⟨φ, -, -⟩ := hW w hw hv n hn
      have hN : ((l ^ n : ℕ) : AlgebraicClosure F) ≠ 0 := by
        rw [Nat.cast_pow]; exact pow_ne_zero _ (natCast_prime_ne_zero_of_ne_char 2 l Nat.prime_two hl hl2 _)
      obtain ⟨hfin, hcard⟩ := PadicSections.K.picZero_torsion_card_finiteField_closure (AlgebraicClosure F) Y₀ (algebraicClosure_isAlgebraicOverFiniteField F)
        hFib.1 g₀ hg₀ (l ^ n) (Nat.one_le_pow _ _ hl.pos) hN
      refine ⟨Finite.of_equiv _ φ.symm.toEquiv, ?_⟩
      rw [Nat.card_congr φ.toEquiv, hcard, ← pow_mul, mul_comm]
  obtain ⟨r, hr⟩ := hcnt
  refine ⟨PicZeroPrimaryTorsion (RatFuncClosure F) Y l, inferInstance, PrimaryTorsionGaloisRep l σ (isKloostermanGenericCurve_sig hG),
    PrimaryTorsionDeckRep 2 l κ, PicZeroPrimaryTorsionPushUnit l io, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, n, hn⟩
    exact ⟨n, Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hn)⟩
  · rintro ⟨x, n, hn⟩
    obtain ⟨y', hy1, hy2⟩ := hDiv (PicardZero (RatFuncClosure F) Y) l r hl (fun n => by
      have := (hr n).1
      exact ⟨Finite.of_equiv (Pic0Tors (RatFuncClosure F) Y (l ^ n)) (Equiv.subtypeEquivRight (fun _ => Iff.rfl)),
       by rw [← (hr n).2]; exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))⟩) n x hn
    exact ⟨⟨y', n + 1, hy2⟩, Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hy1)⟩
  · have h1 := (hr 1).1
    refine Finite.of_injective (fun x : {x : PicZeroPrimaryTorsion (RatFuncClosure F) Y l | l • x = 0} =>
      (⟨((x : PicZeroPrimaryTorsion (RatFuncClosure F) Y l) : PicardZero (RatFuncClosure F) Y), by
        change l ^ 1 • ((x : PicZeroPrimaryTorsion (RatFuncClosure F) Y l) : PicardZero (RatFuncClosure F) Y) = 0
        rw [pow_one, ← AddSubgroup.coe_nsmul, x.2]; rfl⟩ : Pic0Tors (RatFuncClosure F) Y (l ^ 1))) ?_
    intro a b hab
    apply Subtype.ext; apply Subtype.ext
    have h2 := congrArg Subtype.val hab
    exact h2
  · intro g h
    apply Units.ext
    refine AddMonoidHom.ext fun x => Subtype.ext ?_
    change PicardZero.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g)
        (PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ h⁻¹)) (x : PicardZero (RatFuncClosure F) Y)) =
      PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ h⁻¹))
        (PicardZero.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g) (x : PicardZero (RatFuncClosure F) Y))
    rw [← pic0_push_mul_apply, ← pic0_push_mul_apply]
    have e : ConstantPreservingAutPowers.mul (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g) (ConstAutOfAlgEquiv (κ h⁻¹)) =
        ConstantPreservingAutPowers.mul (ConstAutOfAlgEquiv (κ h⁻¹)) (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g) :=
      semilinearAut_ext_sigma (RingEquiv.ext fun u => hG.2.2.2.2.2.2.2.1 g h⁻¹ u)
    rw [e]
  · intro g
    apply Units.ext
    refine AddMonoidHom.ext fun x => Subtype.ext ?_
    change PicardZero.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g)
        (PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv io) (x : PicardZero (RatFuncClosure F) Y)) =
      PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv io)
        (PicardZero.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g) (x : PicardZero (RatFuncClosure F) Y))
    rw [← pic0_push_mul_apply, ← pic0_push_mul_apply]
    have e : ConstantPreservingAutPowers.mul (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g) (ConstAutOfAlgEquiv io) =
        ConstantPreservingAutPowers.mul (ConstAutOfAlgEquiv io) (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g) :=
      semilinearAut_ext_sigma (RingEquiv.ext fun u => hG.2.2.2.2.2.2.2.2.1 g u)
    rw [e]
  · intro h
    apply Units.ext
    change PrimaryTorsionPush l (ConstAutOfAlgEquiv io) * PrimaryTorsionPush l (ConstAutOfAlgEquiv (κ h⁻¹)) =
      PrimaryTorsionPush l (ConstAutOfAlgEquiv (κ (h.1, h.2⁻¹)⁻¹)) * PrimaryTorsionPush l (ConstAutOfAlgEquiv io)
    rw [← primaryTorsionPush_mul, ← primaryTorsionPush_mul, ← constAutOfAlgEquiv_mul, ← constAutOfAlgEquiv_mul]
    congr 2
    refine AlgEquiv.ext fun u => ?_
    have hk := hG.2.2.2.2.2.2.2.2.2.2.1 h⁻¹ u
    have hp : ((h⁻¹).1, (h⁻¹).2⁻¹) = (h.1, h.2⁻¹)⁻¹ := rfl
    rw [hp] at hk
    exact hk
  · rintro ⟨x, n, hn⟩
    have := hOp l hl2 F hF c d hd Y z y σ κ io hG n ⟨x, hn⟩
    convert this using 1
    ext g
    simp only [Set.mem_ofPred_eq]
    rw [Subtype.ext_iff, Subtype.ext_iff]
    rfl
  · intro w hw hv g hg x
    obtain ⟨n, hn⟩ := x.2
    apply Subtype.ext
    change PicardZero.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g)
        ((x : PicardZero (RatFuncClosure F) Y) + PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv io) (x : PicardZero (RatFuncClosure F) Y)) =
      (x : PicardZero (RatFuncClosure F) Y) + PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv io) (x : PicardZero (RatFuncClosure F) Y)
    exact congrArg Subtype.val (hUnr l hl2 F hF c d hd Y z y σ κ io hG n w hw hv g hg ⟨_, hn⟩)
  · intro t₀ ht₀ w hw hv g hg m hm h n hn Mc _ _ e T hT
    obtain ⟨Y₀, _, _, z₀, y₀, κ₀, hFib, -, hW⟩ := hRed l hl2 F hF c d hd Y z y σ κ io hG t₀ ht₀
    obtain ⟨φ, hφκ, hφg⟩ := hW w hw hv n hn
    obtain ⟨s, hs, hφs⟩ := hφg g hg
    obtain ⟨horb, -, hcard⟩ := hFix F hF (c + d * t₀) ht₀ Y₀ z₀ y₀ κ₀ hFib s hs m hm h
    have h1 : ∀ A : Pic0Tors (RatFuncClosure F) Y (l ^ n),
        Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹)))
          (l ^ n) (φ A) =
        φ (Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) (g ^ m)) (l ^ n)
          (Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ h⁻¹)) (l ^ n) A)) := by
      intro A
      rw [pic0Tors_push_constantPreservingAut_mul, ← hφκ, pic0Tors_push_pow, genericCurveGaloisAut_pow, pic0Tors_push_pow,
        map_iterate_eq_iterate_map_of_semiconj φ _ _ hφs]
    let e'' := e.trans ((PrimaryTorsionLevelEquiv (RatFuncClosure F) Y l n).trans φ)
    have key : ∀ x : Mc, T (e''.symm (Pic0Tors.push placeDegreeAutInvariant_holds.{0}
        (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) (l ^ n) (e'' x))) =
        (Fintype.card F ^ m) • x := by
      intro x
      apply hT x
      apply Subtype.ext
      rw [← map_pow]
      simp only [e'', AddEquiv.symm_trans_apply, AddEquiv.apply_symm_apply, AddEquiv.trans_apply]
      change ((φ.symm (Pic0Tors.push placeDegreeAutInvariant_holds.{0}
          (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) (l ^ n)
            (φ (PrimaryTorsionLevelEquiv (RatFuncClosure F) Y l n (e x))))) : PicardZero (RatFuncClosure F) Y) = _
      rw [h1, AddEquiv.symm_apply_apply]
      rfl
    have hconst : ∀ a : AlgebraicClosure F,
        (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))).σ (algebraMap _ Y₀ a) =
          algebraMap _ Y₀ a ^ (Fintype.card F ^ m) := by
      intro a
      rw [ConstantPreservingAutPowers.mul_apply]
      change (ConstantPreservingAutPowers.pow s m).σ ((κ₀ h⁻¹) (algebraMap _ Y₀ a)) = _
      rw [AlgEquiv.commutes, semilinearAut_pow_apply_const s hs.1 m a, map_pow]
    have hQ : ∃ k : ℕ, 1 ≤ k ∧ Fintype.card F ^ m = ringChar (AlgebraicClosure F) ^ k :=
      ⟨6 * m, by omega, by
        rw [ringChar.eq (AlgebraicClosure F) 2, hF, pow_mul]; norm_num⟩
    obtain ⟨-, hTFc⟩ := hTF (AlgebraicClosure F) Y₀ inferInstance hFib.1 placeDegreeAutInvariant_holds.{0}
      (Fintype.card F ^ m) (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) hQ hconst horb l n hl hn
      (natCast_prime_ne_zero_of_ne_char 2 l Nat.prime_two hl hl2 _) Mc e'' T key
    rw [hcard] at hTFc
    exact hTFc

end G
end PadicSections

namespace PadicSections
namespace G

theorem charTwo_geometric_gluing : KloostermanJacobianTorsionOfParts := kloostermanJacobianExists_of_parts

end G
end PadicSections
