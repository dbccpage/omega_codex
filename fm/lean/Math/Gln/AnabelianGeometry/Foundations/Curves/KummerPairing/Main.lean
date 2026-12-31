import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPairing.Surjectivity
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.KummerCover
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.GoodReduction

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedCoverNorm

open B V K UnramifiedGaloisCover KummerValueOnTorsion KummerPairingAdditive KummerSplittingField KummerPairingNondegenerate KummerPairingSurjective Polynomial

theorem t0_holds : KummerPairing := by
  classical
  intro k F _ _ _ _ hk hF Om _ _ _ l c hl hc hlk ζ hζ
  have hn0 : l ^ c ≠ 0 := pow_ne_zero _ hl.ne_zero
  have : NeZero (l ^ c) := ⟨hn0⟩
  have hnk : ((l ^ c : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hlk
  have : IsAlgClosed Om := IsAlgClosure.isAlgClosed F
  have : Normal F Om := IsAlgClosure.normal F Om
  obtain ⟨g, hg⟩ := (CBaseT_base k F hF).1
  obtain ⟨hfin, -⟩ := picZero_torsion_card_finiteField_closure k F hk hF g hg (l ^ c) (Nat.one_le_iff_ne_zero.2 hn0) hnk
  let := Fintype.ofFinite (Pic0Tors k F (l ^ c))
  choose D f r hD hf hfD hr using fun x : Pic0Tors k F (l ^ c) => data (Om := Om) x
  have hnF : ((l ^ c : ℕ) : F) ≠ 0 := by
    rw [← map_natCast (algebraMap k F)]; exact (_root_.map_ne_zero _).2 hnk
  obtain ⟨hdeg, hsurj⟩ := count hF hζ D f r hD hf hfD hr hnF
  refine ⟨kp hF hζ, kummerPairing_isKummerValue hF hζ, kummerPairing_mul hF hζ, hsurj, ?_⟩
  have := E_fin (Om := Om) f
  have := E_gal (Om := Om) f hnF hf
  let : Algebra k (KummerRootField₂ (Om := Om) f) :=
    ((algebraMap F (KummerRootField₂ (Om := Om) f)).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F (KummerRootField₂ (Om := Om) f) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hFE : IsFunField k (KummerRootField₂ (Om := Om) f) := PadicSections.H.isFunField_of_finiteDimensional₆ k F _ hF
  have hSf : (((KummerRootField₂ (Om := Om) f).val) ⁻¹' ((kummerPolynomial (l ^ c) f).rootSet Om)).Finite :=
    Set.Finite.preimage (Subtype.val_injective.injOn) (rootSet_finite _ _)
  have hadj : IntermediateField.adjoin F ((hSf.toFinset : Finset (KummerRootField₂ (Om := Om) f)) :
      Set (KummerRootField₂ (Om := Om) f)) = ⊤ := by
    rw [Set.Finite.coe_toFinset]; exact adjoin_preimage_top _
  have hroots : ∀ z ∈ hSf.toFinset, ∃ (f0 : F) (D0 : HDiv k F), f0 ≠ 0 ∧
      IsDivOf k F f0 ((l ^ c) • D0) ∧ z ^ (l ^ c) = algebraMap F (KummerRootField₂ (Om := Om) f) f0 := by
    intro z hz
    rw [Set.Finite.mem_toFinset, Set.mem_preimage] at hz
    obtain ⟨x, hx⟩ := (mem_kummerPolynomial_rootSet (Nat.pos_of_ne_zero hn0) f _).1 hz
    refine ⟨f x, (D x : HDiv k F), hf x, hfD x, Subtype.ext ?_⟩
    exact hx
  have hU := KummerUnramifiedCover.kummerExtensionIsUnramified_holds k F (KummerRootField₂ (Om := Om) f) hF inferInstance inferInstance (l ^ c)
    (Nat.one_le_iff_ne_zero.2 hn0) hnk hSf.toFinset hadj hroots
  refine ⟨KummerRootField₂ (Om := Om) f, inferInstance, inferInstance, inferInstance, inferInstance,
    (KummerRootField₂ (Om := Om) f).val, hFE, hU, hdeg, fun σ => ?_⟩
  rw [fix_iff hF hζ D f r hD hf hfD hr σ]
  rfl

end UnramifiedCoverNorm
end G
end PadicSections
