import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace GaloisActionLift

open PadicSections.B

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem lift_eq (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (φ : C.F →+* C.F)
    (h1 : ∀ a : Ω, φ (algebraMap Ω C.F a) = algebraMap Ω C.F (σ a))
    (h2 : ∀ f ∈ C.F₀, φ f = f) (f : C.F) : (C.lift σ).σ f = φ f := by
  have hE : Set.EqOn ((C.lift σ).σ.toRingHom) φ
      ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' ((⊤ : IntermediateField K Ω) : Set Ω)) := by
    rintro x (hx | ⟨a, -, rfl⟩)
    · change (C.lift σ).σ x = φ x
      rw [(hC.2.2.2.2.2.2.1 σ).2 x hx, h2 x hx]
    · change (C.lift σ).σ (algebraMap Ω C.F a) = φ (algebraMap Ω C.F a)
      rw [(hC.2.2.2.2.2.2.1 σ).1 a, h1 a]
  have hx : f ∈ Subfield.closure
      ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' ((⊤ : IntermediateField K Ω) : Set Ω)) := by
    have htop := hC.2.2.2.2.1
    unfold Cv.FunctionSubfieldOver at htop
    rw [htop]; exact Subfield.mem_top f
  exact RingHom.eqOn_field_closure hE hx

theorem lift_one (hC : C.IsCurveModel) (f : C.F) : (C.lift 1).σ f = f :=
  lift_eq C hC 1 (RingHom.id _) (fun a => by simp) (fun f _ => rfl) f

theorem lift_mul (hC : C.IsCurveModel) (σ τ : Ω ≃ₐ[K] Ω) (f : C.F) :
    (C.lift (σ * τ)).σ f = (C.lift σ).σ ((C.lift τ).σ f) :=
  lift_eq C hC (σ * τ) ((C.lift σ).σ.toRingHom.comp (C.lift τ).σ.toRingHom)
    (fun a => by
      change (C.lift σ).σ ((C.lift τ).σ (algebraMap Ω C.F a)) = _
      rw [(hC.2.2.2.2.2.2.1 τ).1 a, (hC.2.2.2.2.2.2.1 σ).1 (τ a)]; rfl)
    (fun f hf => by
      change (C.lift σ).σ ((C.lift τ).σ f) = f
      rw [(hC.2.2.2.2.2.2.1 τ).2 f hf, (hC.2.2.2.2.2.2.1 σ).2 f hf]) f

theorem lift_alg (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (a : Ω) :
    (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F (σ a) := (hC.2.2.2.2.2.2.1 σ).1 a

theorem lift_symm_alg (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (a : Ω) :
    (C.lift σ).σ.symm (algebraMap Ω C.F a) = algebraMap Ω C.F (σ.symm a) := by
  apply (C.lift σ).σ.injective
  rw [RingEquiv.apply_symm_apply, lift_alg C hC, AlgEquiv.apply_symm_apply]

theorem lift_F0 (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) {f : C.F} (hf : f ∈ C.F₀) :
    (C.lift σ).σ f = f := (hC.2.2.2.2.2.2.1 σ).2 f hf

theorem lift_symm_F0 (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) {f : C.F} (hf : f ∈ C.F₀) :
    (C.lift σ).σ.symm f = f := by
  apply (C.lift σ).σ.injective
  rw [RingEquiv.apply_symm_apply, lift_F0 C hC σ hf]

theorem push_id {F : Type} [Field F] [Algebra Ω F] (s : ConstantPreservingAut₃ Ω F) (hs : ∀ f, s.σ f = f)
    (V : HPlace Ω F) : HPlace.push s V = V := by
  apply Subtype.ext
  ext x
  change s.σ.symm x ∈ V.1 ↔ x ∈ V.1
  have : s.σ.symm x = x := by
    apply s.σ.injective; rw [RingEquiv.apply_symm_apply, hs]
  rw [this]

theorem push_comp {F : Type} [Field F] [Algebra Ω F] (s u w : ConstantPreservingAut₃ Ω F)
    (hs : ∀ f, s.σ f = u.σ (w.σ f)) (V : HPlace Ω F) :
    HPlace.push s V = HPlace.push u (HPlace.push w V) := by
  apply Subtype.ext
  ext x
  change s.σ.symm x ∈ V.1 ↔ w.σ.symm (u.σ.symm x) ∈ V.1
  have : s.σ.symm x = w.σ.symm (u.σ.symm x) := by
    apply s.σ.injective; rw [RingEquiv.apply_symm_apply, hs]; simp
  rw [this]

theorem galois_one_smul_divisor (hC : C.IsCurveModel) (X : C.Dv) : C.gs 1 X = X := by
  have h : HPlace.push (C.lift 1) = id := funext fun V => push_id _ (lift_one C hC) V
  simp only [Cv.gs, HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, h, Finsupp.mapDomain_id]

theorem galois_mul_smul_divisor (hC : C.IsCurveModel) (σ τ : Ω ≃ₐ[K] Ω) (X : C.Dv) :
    C.gs (σ * τ) X = C.gs σ (C.gs τ X) := by
  have h : HPlace.push (C.lift (σ * τ)) = HPlace.push (C.lift σ) ∘ HPlace.push (C.lift τ) :=
    funext fun V => push_comp _ _ _ (lift_mul C hC σ τ) V
  simp only [Cv.gs, HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, h, Finsupp.mapDomain_comp]

theorem galois_one_smul_place (hC : C.IsCurveModel) (V : C.CurvePlace₂) : C.gp 1 V = V := push_id _ (lift_one C hC) V

end GaloisActionLift
end PadicSections.G.ThetaVarieties
