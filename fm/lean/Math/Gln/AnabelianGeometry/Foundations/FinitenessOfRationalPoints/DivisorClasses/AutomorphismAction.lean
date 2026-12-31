import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.CoverAndWildPlace

namespace PadicSections
namespace B
namespace ConstantAutPlaceAction

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem place_comp (s t u : ConstantPreservingAut₃ K F) (h : ∀ f, s.σ f = t.σ (u.σ f)) (V : HPlace K F) :
    HPlace.push s V = HPlace.push t (HPlace.push u V) := by
  apply Subtype.ext
  ext x
  show s.σ.symm x ∈ V.1 ↔ u.σ.symm (t.σ.symm x) ∈ V.1
  have : s.σ.symm x = u.σ.symm (t.σ.symm x) := by
    rw [RingEquiv.symm_apply_eq, h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rw [this]

theorem place_id (s : ConstantPreservingAut₃ K F) (h : ∀ f, s.σ f = f) (V : HPlace K F) : HPlace.push s V = V := by
  apply Subtype.ext
  ext x
  show s.σ.symm x ∈ V.1 ↔ x ∈ V.1
  have : s.σ.symm x = x := by rw [RingEquiv.symm_apply_eq, h]
  rw [this]

theorem div_comp (s t u : ConstantPreservingAut₃ K F) (h : ∀ f, s.σ f = t.σ (u.σ f)) (D : HDiv K F) :
    HDiv.push s D = HDiv.push t (HDiv.push u D) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr fun V _ => place_comp s t u h V

theorem div_id (s : ConstantPreservingAut₃ K F) (h : ∀ f, s.σ f = f) (D : HDiv K F) : HDiv.push s D = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [Finsupp.mapDomain_congr (g := id) fun V _ => place_id s h V, Finsupp.mapDomain_id]

theorem pic_comp (s t u : ConstantPreservingAut₃ K F) (h : ∀ f, s.σ f = t.σ (u.σ f)) (x : PicardZero K F) :
    PicardZero.push placeDegreeAutInvariant_holds s x =
      PicardZero.push placeDegreeAutInvariant_holds t (PicardZero.push placeDegreeAutInvariant_holds u x) := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    show (QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds s D) : PicardZero K F) =
      QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds t (DegreeZeroDivisors.push placeDegreeAutInvariant_holds u D))
    congr 1
    apply Subtype.ext
    exact div_comp s t u h D.1

theorem pic_id (s : ConstantPreservingAut₃ K F) (h : ∀ f, s.σ f = f) (x : PicardZero K F) :
    PicardZero.push placeDegreeAutInvariant_holds s x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    show (QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds s D) : PicardZero K F) = QuotientAddGroup.mk D
    congr 1
    apply Subtype.ext
    exact div_id s h D.1

def auxiliary_term : ConstantPreservingAut₃ K F := ⟨RingEquiv.refl F, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩

theorem pic_congr (s t : ConstantPreservingAut₃ K F) (h : ∀ f, s.σ f = t.σ f) (x : PicardZero K F) :
    PicardZero.push placeDegreeAutInvariant_holds s x = PicardZero.push placeDegreeAutInvariant_holds t x := by
  rw [pic_comp s t auxiliary_term (fun f => by rw [h]; rfl), pic_id auxiliary_term (fun f => rfl)]

theorem pow_apply (σ : F ≃+* F) (n : ℕ) (f : F) : (σ ^ (n + 1)) f = (σ ^ n) (σ f) := by
  rw [pow_succ]; rfl

theorem pow_fix (σ : F ≃+* F) (h : ∀ z : K, σ (algebraMap K F z) = algebraMap K F z) (n : ℕ)
    (z : K) : (σ ^ n) (algebraMap K F z) = algebraMap K F z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_apply, h, ih]

theorem pow_symm_fix (σ : F ≃+* F) (h : ∀ z : K, σ (algebraMap K F z) = algebraMap K F z) (n : ℕ)
    (z : K) : (σ ^ n).symm (algebraMap K F z) = algebraMap K F z := by
  rw [RingEquiv.symm_apply_eq, pow_fix σ h]

def constantFixingPow (δ : ConstantPreservingAut₃ K F) (h : ∀ z : K, δ.σ (algebraMap K F z) = algebraMap K F z) (n : ℕ) : ConstantPreservingAut₃ K F :=
  ⟨δ.σ ^ n, fun c => ⟨c, pow_fix δ.σ h n c⟩, fun c => ⟨c, pow_symm_fix δ.σ h n c⟩⟩

theorem kpow_sigma_eq_pow (δ : ConstantPreservingAut₃ K F) (h : ∀ z : K, δ.σ (algebraMap K F z) = algebraMap K F z) (n : ℕ) :
    (constantFixingPow δ h n).σ = δ.σ ^ n := rfl

theorem pow_comm (σ τ : F ≃+* F) (h : ∀ f, σ (τ f) = τ (σ f)) (n : ℕ) (f : F) :
    σ ((τ ^ n) f) = (τ ^ n) (σ f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [pow_apply, pow_apply, ih, h]

theorem pow_mul_apply (σ : F ≃+* F) (a b : ℕ) (f : F) : (σ ^ (a + b)) f = (σ ^ a) ((σ ^ b) f) := by
  rw [pow_add]; rfl

end ConstantAutPlaceAction
end B
end PadicSections
