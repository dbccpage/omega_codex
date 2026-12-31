import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomialHartogs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.HeckeCoefficientForm
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.Twist
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.TwoFlagLocus
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.FormAgreement
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}
namespace Ctx.Ok
variable {X : Ctx W A} (ok : X.Ok) (s : IsSeg D 0 n b)
include ok s

theorem exists_free : ∀ᶠ S in high A, ∀ m > 0, ∃ a : X.OperatorForm n S, X.Free b m a := by
  filter_upwards [ThinPolynomials.eventually_isHighLevel ok s (ok.ribbon s), ThinPolynomials.site ok ok.ribbon s, ThinPolynomials.regAt_P (n := n) (b := b) ok] with S L h r m
  exact L.exists_free h.1 (r L h.1)
theorem exists_pair : ∀ᶠ S in high A, ∀ m > 0, ∀ F : X.Poly _ S, (∀ T, FrameFree (F.coeff T)) → X.UnitAt b (X.B.Z 0 n b S) F → ∃ g a₁ a₂,
    X.IsForm b m (X.B.Z 0 n b S) (F * g * F) a₁ ∧ X.FormAt (n + 1 + b) m (X.B.Z 0 n b S) a₂ ∧ X.Swaps b m a₁ a₂ ∧
      X.Free b m a₁ ∧ X.Free (n + 1 + b) m a₂ := by
  have s₁ : IsSeg D 0 (n + n + 1) b := ⟨s.1, s.2.trans ⟨2, by omega⟩, s.3, by have := s.4; omega⟩
  have s₂ : IsSeg D 0 (n + n + 1) (n + 1 + b) := ⟨s.1, s₁.2, dvd_add s.2 s.3, by have := s.4; omega⟩
  filter_upwards [ThinPolynomials.eventually_isHighLevel ok s₁ (ok.ribbon s₁), ThinPolynomials.eventually_isHighLevel ok s₂ (ok.ribbon s₂), ThinPolynomials.site ok ok.ribbon s, ThinPolynomials.site ok ok.ribbon s₁, ThinPolynomials.site ok ok.ribbon s₂,
    ThinPolynomials.regAt_P (n := n + n + 1) (b := b) ok, ThinPolynomials.regAt_P (n := n + n + 1) (b := n + 1 + b) ok, ok.exchange s, ok.segmentFamilies.exchange s, ThinPolynomials.exists_flags ok s]
  rintro S L₁ L₂ ⟨-, z⟩ ⟨p₁, -⟩ ⟨p₂, -⟩ r₁ r₂ ex rb ⟨U, _, x₁, x₂, G, J, 𝔷, h⟩ m pos F fr un
  have z₁ := z b (.head _); have z₂ := z _ (.tail _ (.head _))
  obtain ⟨f, hf, h₁, h₂⟩ := ThinPolynomials.exists_simple L₁ L₂ pos z₁ z₂
  obtain ⟨Q₁, c₁, k₁⟩ := h₁.plain.imp fun _ => ThinPolynomials.exists_form L₁ pos z₁
  obtain ⟨Q₂, c₂, k₂⟩ := h₂.plain.imp fun _ => ThinPolynomials.exists_form L₂ pos z₂
  obtain ⟨K, wd, sc, mate⟩ := ThinPolynomials.exists_mates _ (CompressionFaces.forgetFrame (OO W) D _).toRingHom x₁ x₂ (ThinPolynomials.forms_eq L₁ L₂ pos ex rb h hf h₁ h₂ k₁ k₂)
  obtain ⟨F₁, mem, e⟩ := ThinPolynomials.exists_same (P := X.polys (n + n + 1) S) rfl (fun γ : X.Gen _ b m S => γ.x) (fun γ => ThetaCoefficients.valAdd (L₁.gen γ).1.has) K (F := F) (by
    rintro T (i | i | ⟨a, e⟩)
    · exact .inl (wd _ (Subring.subset_closure (.inl i)))
    · exact .inl (wd _ (Subring.subset_closure (.inr i)))
    · refine .inr ⟨_, sc _ (h.free _ (ThinPolynomials.frameFree_dataP ((X.𝔱.fr _ S).x a))), fun γ y z => ThetaCoefficients.val_smul (L₁.gen γ).1.has a fun i => ?_⟩
      rw [e]; exact (congrArg (· * z i) (mul_smul_one (a i) (y i))).trans (smul_mul_assoc ..)) fun T => sc _ (h.free _ (fr T))
  obtain ⟨F₂, fr₂, one, eq⟩ := mate _ mem
  have n₁ := (ThinPolynomials.unitAt_form L₁ pos z₁ k₁ e).1 un
  have n₂ : ThinPolynomials.lin X c₂ F₂ ∉ overK (X.B.Z 0 n b S) := fun i => h.prime.mul_notMem (mt (h.z₁.le ·) n₁) (mt (h.z₂.le ·) k₂.one)
    ((𝔷.sub_mem_iff_left (𝔷.mul_mem_right _ (h.z₂.ge i))).1 (h.le (h.ribbonData.one.le (h.ribbonData.anti pos one))))
  have a₁ := ThinPolynomials.isForm_twist L₁ pos z₁ k₁ e n₁
  have a₂ := ThinPolynomials.isForm_twist L₂ pos z₂ k₂ (fun _ => RingCon.refl _ _) n₂
  refine ⟨_, _, _, a₁, ⟨_, a₂⟩, h.swaps _ _ _ a₁.one a₂.one fun T i => ?_, ThinPolynomials.free_twist L₁ pos z₁ p₁ (r₁ L₁ p₁) h₁ k₁ e n₁ fr,
    ThinPolynomials.free_twist L₂ pos z₂ p₂ (r₂ L₂ p₂) h₂ k₂ (fun _ => RingCon.refl _ _) n₂ (ThinPolynomials.free_iff.2 fr₂)⟩
  lift T to X.polys (n + n + 1) S using Subring.subset_closure (.inl i)
  rw [ThinPolynomials.twist_eq, ThinPolynomials.twist_eq, ThinPolynomials.twist_one, ThinPolynomials.twist_one]
  exact h.ribbonData.cancel _ _ _ (fun i => k₁.one (h.z₁.le (h.le i))) (eq T (Subring.subset_closure (.inl i)))
end Ctx.Ok

end ArtinAllFields.EF.Rat
