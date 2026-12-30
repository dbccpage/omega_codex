import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.InvolutionOnCharacters

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace InvolutionNegOnCharacters

open LiftFamilyAction InvolutionKummerRestriction

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
  {f : Om[X]} {C : KCurve Om F f} {p : ℕ}

def restrictedAutomorphism₂ (s : S3M Om F E p ≃+* S3M Om F E p) (h1 : Keep s) (h2 : Keep s.symm)
    (hc : ∀ c : Om, s (algebraMap F (S3M Om F E p) (algebraMap Om F c)) =
      algebraMap F (S3M Om F E p) (algebraMap Om F c)) : B.ConstantPreservingAut₃ Om F where
  σ := restr s h1 h2
  keep c := ⟨c, by
    apply (algebraMap F (S3M Om F E p)).injective
    rw [restr_spec, hc]⟩
  keep_symm c := ⟨c, by
    rw [RingEquiv.symm_apply_eq]
    apply (algebraMap F (S3M Om F E p)).injective
    rw [restr_spec, hc]⟩

theorem isDivOf_push (s : B.ConstantPreservingAut₃ Om F) {h : F} {D : B.HDiv Om F} (hD : B.IsDivOf Om F h D) :
    B.IsDivOf Om F (s.σ h) (B.HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push s V = W := ⟨_, B.HPlace.push_inv s W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V _ (B.IsUnif.of_push s V ht)

theorem isDivOf_mul {h h' : F} {D D' : B.HDiv Om F} (hD : B.IsDivOf Om F h D)
    (hD' : B.IsDivOf Om F h' D') : B.IsDivOf Om F (h * h') (D + D') := by
  intro V t ht
  rw [map_mul, hD V t ht, hD' V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem involutionActsAsNegOne_of_negates_classes (hSurj : EveryCharacterIsKummerCharacter) (hKer : KummerRootFixedIffPrincipal) (hDeg : HyperellipticPrincipalDegreeZero.{0})
    (hDiv : InvolutionNegatesDegreeZeroClasses.{0}) : InvolutionActsAsNegOne := by
  intro p g Om F E _ _ _ _ _ f C hH ι hc hx hy k φ hφ σ τ hστ
  have := hH.closed
  have := hH.char0
  have hp := hH.prime
  haveI : NeZero ((p ^ k : ℕ) : Om) := ⟨by exact_mod_cast pow_ne_zero k hp.ne_zero⟩
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Om (p ^ k)
  obtain ⟨h, D, w, hh0, hhD, hw, hσw⟩ := hSurj p g Om F E f C hH k ζ hζ φ hφ
  have k1 : Keep ι := keepOf C ι (fun c => ⟨_, hc c⟩) ⟨_, hx⟩ ⟨-C.y, by rw [hy, map_neg]⟩
  have k2 : Keep ι.symm := keepOf C ι.symm
    (fun c => ⟨algebraMap Om F c, by rw [RingEquiv.symm_apply_eq, hc]⟩)
    ⟨C.x, by rw [RingEquiv.symm_apply_eq, hx]⟩
    ⟨-C.y, by rw [RingEquiv.symm_apply_eq, map_neg, map_neg, hy, neg_neg]⟩
  let I : B.ConstantPreservingAut₃ Om F := restrictedAutomorphism₂ ι k1 k2 hc
  have hIc : ∀ c : Om, I.σ (algebraMap Om F c) = algebraMap Om F c := fun c => by
    apply (algebraMap F (S3M Om F E p)).injective
    exact (restr_spec ι k1 k2 _).trans (hc c)
  have hIx : I.σ C.x = C.x := by
    apply (algebraMap F (S3M Om F E p)).injective
    exact (restr_spec ι k1 k2 _).trans hx
  have hIy : I.σ C.y = -C.y := by
    apply (algebraMap F (S3M Om F E p)).injective
    rw [map_neg]
    exact (restr_spec ι k1 k2 _).trans hy
  have hD0 : D ∈ B.DegreeZeroDivisors Om F := by
    have h0 := hDeg Om F f g C hH.smooth h ((p ^ k) • D) hh0 hhD
    change B.degHom Om F D = 0
    have : B.degHom Om F ((p ^ k) • D) = 0 := h0
    rw [map_nsmul, nsmul_eq_mul] at this
    have hpk : ((p ^ k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero k hp.ne_zero
    exact (mul_eq_zero.1 this).resolve_left hpk
  have hP := hDiv Om F f g C hH.smooth I hIc hIx hIy D hD0
  have hdiv : B.IsDivOf Om F (h * I.σ h) ((p ^ k) • (D + B.HDiv.push I D)) := by
    rw [smul_add, ← map_nsmul]
    exact isDivOf_mul hhD (isDivOf_push I hhD)
  have hu : (w * ι w) ^ (p ^ k) = algebraMap F (S3M Om F E p) (h * I.σ h) := by
    rw [mul_pow, ← map_pow, hw, map_mul]
    exact congrArg _ (restr_spec ι k1 k2 h).symm
  have hIh : I.σ h ≠ 0 := by
    intro h0
    exact hh0 (I.σ.injective (h0.trans (map_zero _).symm))
  have hfix := (hKer p g Om F E f C hH k (h * I.σ h) (D + B.HDiv.push I D) (w * ι w)
    (mul_ne_zero hh0 hIh) hdiv hu).2 hP
  have hw0 : w ≠ 0 := by
    intro h0
    apply hh0
    apply (algebraMap F (S3M Om F E p)).injective
    rw [← hw, h0, zero_pow (pow_ne_zero k hp.ne_zero), map_zero]
  have hιw0 : ι w ≠ 0 := fun h0 => hw0 (ι.injective (h0.trans (map_zero _).symm))
  set z : ℕ → S3M Om F E p := fun n => algebraMap F (S3M Om F E p) (algebraMap Om F (ζ ^ n))
    with hz
  have hιz : ∀ n, ι (z n) = z n := fun n => hc _
  have hzadd : ∀ m n, z m * z n = z (m + n) := fun m n => by
    simp only [hz, pow_add, map_mul]
  have e1 : ∀ ρ : MaximalProPGaloisGroup Om F E p, ρ (ι w) * z (Multiplicative.toAdd (φ ρ)).val = ι w := by
    intro ρ
    have := hfix ρ
    rw [map_mul, hσw ρ] at this
    apply mul_left_cancel₀ hw0
    rw [← this]
    ring
  have e2 : τ (ι w) = z (Multiplicative.toAdd (φ σ)).val * ι w := by
    rw [hστ, RingEquiv.symm_apply_apply, hσw, map_mul, hιz]
  have e3 : z ((Multiplicative.toAdd (φ σ)).val + (Multiplicative.toAdd (φ τ)).val) = 1 := by
    have := e1 τ
    rw [e2] at this
    rw [← hzadd]
    apply mul_right_cancel₀ hιw0
    calc _ = z (Multiplicative.toAdd (φ σ)).val * ι w * z (Multiplicative.toAdd (φ τ)).val := by ring
      _ = ι w := this
      _ = 1 * ι w := (one_mul _).symm
  have e4 : ζ ^ ((Multiplicative.toAdd (φ σ)).val + (Multiplicative.toAdd (φ τ)).val) = 1 := by
    apply (algebraMap Om F).injective
    apply (algebraMap F (S3M Om F E p)).injective
    rw [map_one, map_one]
    exact e3
  have e5 := (ZMod.natCast_eq_zero_iff _ _).2 (hζ.pow_eq_one_iff_dvd _ |>.1 e4)
  push_cast at e5
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at e5
  apply Multiplicative.toAdd.injective
  rw [toAdd_inv]
  linear_combination e5

end InvolutionNegOnCharacters
end K
end PadicSections

end
