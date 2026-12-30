import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.ContinuousStatement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

theorem trace_corner_eq_trace_toMatrix_codRestrict (e g : Module.End R M) (he : e * e = e) {n : ℕ}
    (b : Module.Basis (Fin n) R (LinearMap.range e)) :
    LinearMap.trace R M (e * g * e) =
      (LinearMap.toMatrix b b (((e * g).codRestrict (LinearMap.range e)
        (fun x => LinearMap.mem_range_self e (g x))) ∘ₗ (LinearMap.range e).subtype)).trace := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hee : ∀ z, e (e z) = e z := fun z => by rw [← Module.End.mul_apply, he]
  let r : M →ₗ[R] LinearMap.range e :=
    e.codRestrict (LinearMap.range e) (fun x => LinearMap.mem_range_self e x)
  let F : LinearMap.range e →ₗ[R] LinearMap.range e := r ∘ₗ g ∘ₗ (LinearMap.range e).subtype
  have h1 : e * g * e = (LinearMap.range e).subtype ∘ₗ (F ∘ₗ r) := by
    ext x
    simp [F, r]
  rw [h1, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace R b]
  congr 2
  ext ⟨x, y, rfl⟩
  simp [F, r, hee]

theorem trace_mul_eq_trace_corner_mul (e U Kk : Module.End R M) (hK : e * Kk * e = Kk) :
    LinearMap.trace R M (U * Kk) = LinearMap.trace R M ((e * U * e) * Kk) := by
  conv_lhs => rw [← hK]
  rw [show U * (e * Kk * e) = (U * e * Kk) * e by simp only [mul_assoc],
    LinearMap.trace_mul_comm R (U * e * Kk) e]
  simp only [mul_assoc]

theorem trace_mul_idempotent_eq_trace_corner (e U : Module.End R M) (he : e * e = e) :
    LinearMap.trace R M (U * e) = LinearMap.trace R M (e * U * e) := by
  conv_lhs => rw [← he, ← mul_assoc]
  rw [LinearMap.trace_mul_comm R (U * e) e, mul_assoc]

end

theorem trace_map_ringHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : (A.map f).trace = f A.trace := by
  simp [Matrix.trace, map_sum]

theorem trace_corner_eq_trace_toMatrix_cornerMap {W : Type} [CommRing W] {pW : W} {Sg : Type} (Mu : Model W pW Sg) (hAx : Mu.IsNonemptyWordModel)
    (κ : ℕ) (e g : Mu.L κ →ₗ[PowerQuotientRing W pW κ] Mu.L κ) (he : e * e = e) {n : ℕ}
    (b : Module.Basis (Fin n) (PowerQuotientRing W pW κ) (LinearMap.range e)) :
    LinearMap.trace (PowerQuotientRing W pW κ) (Mu.L κ) (e * g * e) =
      (LinearMap.toMatrix b b (IdempotentCornerMaps.cornerMap Mu κ e g e)).trace := by
  have : Module.Free (PowerQuotientRing W pW κ) (Mu.L κ) := (hAx.1 κ).1
  have : Module.Finite (PowerQuotientRing W pW κ) (Mu.L κ) := (hAx.1 κ).2.1
  exact trace_corner_eq_trace_toMatrix_codRestrict e g he b

end Hzk
end G
end PadicSections
