import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem deg_eq_sum (hD1 : ∀ V : B.HPlace K F, V.deg = 1) (D : B.HDiv K F) :
    B.HDiv.deg D = D.sum fun _ n => n := by
  unfold B.HDiv.deg
  exact Finsupp.sum_congr fun V _ => by rw [hD1 V]; simp

theorem deg_add (D E : B.HDiv K F) : B.HDiv.deg (D + E) = B.HDiv.deg D + B.HDiv.deg E :=
  (B.degHom K F).map_add D E

theorem deg_neg (D : B.HDiv K F) : B.HDiv.deg (-D) = -B.HDiv.deg D :=
  (B.degHom K F).map_neg D

theorem deg_single (hD1 : ∀ V : B.HPlace K F, V.deg = 1) (V : B.HPlace K F) (n : ℤ) :
    B.HDiv.deg (Finsupp.single V n) = n := by
  rw [deg_eq_sum hD1, Finsupp.sum_single_index rfl]

theorem deg_push (hD1 : ∀ V : B.HPlace K F, V.deg = 1) (s : B.ConstantPreservingAut₃ K F) (D : B.HDiv K F) :
    B.HDiv.deg (B.HDiv.push s D) = B.HDiv.deg D := by
  rw [deg_eq_sum hD1, deg_eq_sum hD1, B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

theorem div_push (s : B.ConstantPreservingAut₃ K F) {h : F} {D : B.HDiv K F} (hD : B.IsDivOf K F h D) :
    B.IsDivOf K F (s.σ h) (B.HDiv.push s D) := fun W t ht => by
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push s V = W := ⟨_, B.HPlace.push_inv s W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V _ (B.IsUnif.of_push s V ht)

theorem sigma_aeval (σ : F ≃+* F) (hK : ∀ c : K, σ (algebraMap K F c) = algebraMap K F c)
    (z : F) (p : K[X]) : σ (aeval z p) = aeval (σ z) p := by
  rw [aeval_def, aeval_def]
  have e := Polynomial.hom_eval₂ (p := p) (f := algebraMap K F) (g := σ.toRingHom) (x := z)
  have e2 : σ.toRingHom.comp (algebraMap K F) = algebraMap K F := RingHom.ext hK
  rw [e2] at e
  exact e

end HyperellipticPrincipalDivisors
end K
end PadicSections
