import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.Statement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

theorem exists_qq_eq_pow {K : Type} [Field K] {p : ℕ} {X : Src K} (hX : SrcAx p X) :
    ∃ r : ℕ, qq X = p ^ r := by
  have : Finite X.k := hX.1
  have : CharP X.k p := hX.2.1
  haveI := Fintype.ofFinite X.k
  obtain ⟨n, -, hn⟩ := FiniteField.card X.k p
  exact ⟨n, by rw [qq, Nat.card_eq_fintype_card, hn]⟩

theorem extensionChoice_of_rationalPlaceEnlargement (h : ExistsRationalPlaceEnlargement) : BCPick := by
  intro p hp K' _ K2 X hfd hX hFr
  obtain ⟨K3, hle, hfd3, T, hT, hT', hG0, hGj⟩ := h p hp K' K2 X hfd hX hFr
  refine ⟨K3, hle, hfd3, T, hT, hT', ?_⟩
  obtain ⟨r, hr⟩ := exists_qq_eq_pow hX
  intro X3 f _ _ hX3 hS hJ ht hh1 hh2
  revert hh1 hh2
  obtain ⟨k3, c3, S3, J3, t3, h3, cw3, la3, s3⟩ := X3
  change J3 = X.J at hJ
  change t3 = X.t at ht
  subst hJ ht
  intro hh1 hh2
  have hfin : Finite k3 := hX3.1
  have : CharP k3 p := hX3.2.1
  have hfun : B.IsFunField k3 K3 := hX3.2.2.1
  have hch : ringChar k3 = p := ringChar.eq k3 p
  refine ⟨?_, ?_⟩
  · obtain ⟨y₀, F₀, th₀, hMD, hSS⟩ := hG0 k3 hfin hfun
    exact ⟨y₀, F₀, th₀, hMD, hS.trans hSS⟩
  · intro jj
    obtain ⟨ist, hist, b, y, hy, hk⟩ := hGj jj
    obtain ⟨Fs, th, hMD, hsub, Kt, h1, h2, h3', h4, h5⟩ := hk k3 hfin hfun
    have hsub' : S3 ⊆ NonUnitPlacesOfTranslates k3 y Fs := by
      have hS' : S3 = placesOverSet₂ hle X.S ∪ T := hS
      rw [hS']
      exact hsub
    rcases hist with ⟨i, rfl⟩ | ⟨j', hj', rfl⟩
    · refine ⟨Sum.inr i, Or.inl ⟨i, rfl⟩, b, y, Fs, th, ?_, hMD, hsub', Kt, h1, h2, h3', h4, h5⟩
      rw [hch]
      apply Subtype.val_injective
      have := hh2 i
      simp only [Fin.cast_eq_self] at this
      rw [this, ← hy]
      rfl
    · refine ⟨Sum.inl (j', 0), Or.inr ⟨j', hj', rfl⟩, b + r * (X.la j' f).val, y, Fs, th, ?_, hMD,
        hsub', Kt, h1, h2, h3', h4, h5⟩
      rw [hch]
      apply Subtype.val_injective
      have := hh1 j' 0
      simp only [Fin.cast_eq_self] at this
      rw [this, ← hy, hr, ← pow_mul, ← pow_mul, pow_add, pow_mul, ← pow_mul]
      norm_cast

end KummerReductionSourceData
end G
end PadicSections
