import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FlatRibbon
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionIndependence
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorProducts.GenericCompression
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorProducts.ThinProduct
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.EigenvalueRatio
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

theorem Ctx.IsForm.mono {X : Ctx W A} {𝔭 𝔮 g} {a : X.OperatorForm n S} (h : X.IsForm b m 𝔭 g a) (l : 𝔮 ≤ 𝔭) : X.IsForm b m 𝔮 g a := by
  have hk : overK 𝔮 ≤ overK 𝔭 := Ideal.comap_mono l
  obtain ⟨⟨⟨u, hu, v, hv, e⟩, thin⟩, one, eq⟩ := h
  exact ⟨⟨⟨u, fun h => hu (hk h), v, fun h => hv (hk h), e⟩, thin⟩, fun h => one (hk h), eq⟩
namespace Ctx.Ok
variable {X : Ctx W A} (ok : X.Ok) (s : IsSeg D 0 n b)
include ok s

theorem nonempty_gen : ∀ᶠ S in high A, ∀ m > 0, Nonempty (X.Gen n b m S) := by
  filter_upwards [ok.smooth s, ok.ribbon s] with S hs hr m hm
  exact ArtinAllFieldsProofs.ThinOperatorProduct.gen_nonempty hs.1 hr.1.prime (hr.2 m).2.1 hm
theorem thin_mul : ∀ᶠ S in high A, ∀ (m) (𝔭 : Ideal _) (g F : X.Poly n S), X.Smooth n b S 𝔭 → X.IsThin b m 𝔭 g → X.UnitAt b 𝔭 F →
    X.IsThin b m 𝔭 (F * g * F) := by
  filter_upwards [ok.line 0 n b, ok.letter n, ok.ribbon s, ok.nonempty_gen s] with S hl hZ hr hne m 𝔭 g F hs hg hF
  obtain ⟨γ₁⟩ := hne 1 one_pos
  exact ArtinAllFieldsProofs.ThinOperatorProduct.thin_mul_of hl hZ hr.1.prime γ₁ hs hg hF
theorem form_le : ∀ᶠ S in high A, ∀ (m 𝔭 g) (a : X.OperatorForm n S), X.Smooth n b S 𝔭 → X.IsForm b m 𝔭 g a → ∀ k ≤ m, X.IsForm b k 𝔭 g a :=
  (ThinPolynomials.eventually_isHighLevel ok s (ok.ribbon s)).mono fun _ L _ _ _ _ sm h _ => ThinPolynomials.form_le L sm.reg.le h
theorem form_comp : ∀ᶠ S in high A, ∀ m > 0, ∀ a : X.OperatorForm n S, X.FormAt b m (X.B.P 0 n b S) a → ∃ γ : X.Gen n b m S, ∀ T ∈ X.polys n S,
    γ.x (a T) = γ.x (a 1) * γ.val T ∧ (X.𝔱.fr n S).ThU (X.Y n b S) T (plainToLadder _ D n (a T)) (plainToLadder _ D n (a 1)) := by
  filter_upwards [ok.line 0 n b, ok.letter n, ok.ribbon s, ok.nonempty_gen s, ok.smooth s] with S hl hZ hr hne hs m hm a ha
  obtain ⟨g, hF⟩ := ha
  obtain ⟨γ₀⟩ := hne m hm
  obtain ⟨γ₁⟩ := hne 1 one_pos
  have hu := ArtinAllFieldsProofs.ThinOperatorCompressionProduct.EigenvalueRatio.unit_sq hl hZ hr.1.prime γ₁ (ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.le_of_regAt hs.1.reg) hF.unit γ₀
  obtain ⟨val, hc, hval⟩ := ArtinAllFieldsProofs.ThinOperatorCompressionProduct.EigenvalueRatio.exists_val γ₀ hZ g hu
  let γ : X.Gen n b m S := { R := γ₀.R, x := γ₀.x, val := val, pt := γ₀.pt, ker := γ₀.ker, comp := hc }
  have h1 : ∀ T ∈ X.polys n S, γ.x (a T) = γ.x (a 1) * γ.val T := by
    intro T hT
    have eq := hF.eq γ₀ ⟨T, hT⟩
    have hv := hval ⟨T, hT⟩
    change γ₀.x (a T) = γ₀.x (a 1) * val T
    rw [hv] at eq
    apply hu.mul_left_cancel
    linear_combination -eq
  exact ⟨γ, fun T hT => ⟨h1 T hT, ArtinAllFieldsProofs.ThinOperatorCompressionProduct.EigenvalueRatio.eigenvalueRatio_of_compression hl hr.1.prime γ T (h1 T hT)⟩⟩
end Ctx.Ok

end ArtinAllFields.EF.Rat
