import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.NormalSubgroup

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace S3Base

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]

theorem isGalois_of (h0 : CharZero F) (hE : IsAlgClosed E) (halg : Algebra.IsAlgebraic F E) :
    IsGalois F E := by
  have : IsAlgClosure F E := ⟨hE, halg⟩
  exact IsAlgClosure.isGalois F E

theorem hypGalois {p g : ℕ} {f : Om[X]} {C : KCurve Om F f} (h : SmoothCurveCharZeroSetting E p g C) :
    IsGalois F E := by
  have := h.char0
  have h0 : CharZero F := charZero_of_injective_algebraMap (algebraMap Om F).injective
  exact isGalois_of h0 h.closedE h.alg

theorem hypNormal {p g : ℕ} {f : Om[X]} {C : KCurve Om F f} (h : SmoothCurveCharZeroSetting E p g C) :
    Normal F E := by
  have := hypGalois h
  infer_instance

variable (p : ℕ)

theorem fixing [IsGalois F E] :
    (S3M Om F E p).fixingSubgroup = S3N Om F E p :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨S3N Om F E p, nClosed Om F E p⟩

theorem galois [IsGalois F E] : IsGalois F (S3M Om F E p) := by
  rw [← InfiniteGalois.normal_iff_isGalois, fixing]
  exact nNormal Om F E p

theorem ker [IsGalois F E] (τ : E ≃ₐ[F] E) :
    (∀ a : S3M Om F E p, τ a = a) ↔ τ ∈ S3N Om F E p := by
  rw [← fixing, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h a => h a.1 a.2⟩

theorem fixed [IsGalois F E] (a : S3M Om F E p) (h : ∀ σ : MaximalProPGaloisGroup Om F E p, σ a = a) :
    ∃ b : F, a = algebraMap F _ b := by
  have := galois (Om := Om) (F := F) (E := E) p
  have ha : a ∈ (⊥ : IntermediateField F (S3M Om F E p)) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField F (S3M Om F E p)),
      IntermediateField.mem_fixedField_iff]
    intro σ _
    exact h σ
  rw [IntermediateField.mem_bot] at ha
  obtain ⟨b, hb⟩ := ha
  exact ⟨b, hb.symm⟩

theorem lift [Normal F E] (σ : MaximalProPGaloisGroup Om F E p) :
    ∃ τ : E ≃ₐ[F] E, ∀ a : S3M Om F E p, (τ a : E) = σ a :=
  ⟨σ.liftNormal E, fun a => σ.liftNormal_commutes E a⟩

end S3Base
end K
end PadicSections

end
