import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusAscent
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace CastelnuovoDegreeLemmas

open B

def MCa : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → IsFunField k F →
  ∀ (g l : ℕ) (x u : F) (D E : HDiv k F), IsGenus k F g → 1 ≤ l → 0 ≤ D → 0 ≤ E →
    D.deg = l → E.deg = l → x ∈ LSp D → u ∈ LSp E →
    LinearIndependent k (fun a : ℕ × Fin l => x ^ a.1 * u ^ (a.2 : ℕ)) → g ≤ (l - 1) ^ 2

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_nonneg {X : HDiv k F} (hX : 0 ≤ X) : 0 ≤ X.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_nonneg fun V _ => mul_nonneg (hX V) (Nat.cast_nonneg _)

theorem deg_mono {X Y : HDiv k F} (h : X ≤ Y) : X.deg ≤ Y.deg := by
  have h1 : (Y - X).deg = Y.deg - X.deg := by
    change degHom k F (Y - X) = degHom k F Y - degHom k F X
    exact map_sub _ _ _
  have h2 := deg_nonneg (X := Y - X) (sub_nonneg.2 h)
  linarith

theorem lin_pow {x : F} (hx : Transcendental k x) : LinearIndependent k (fun i : ℕ => x ^ i) := by
  have hinj : Function.Injective (Polynomial.aeval (R := k) x) :=
    (transcendental_iff_injective).1 hx
  have := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval (R := k) x).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  have e : (⇑(Polynomial.aeval (R := k) x).toLinearMap ∘ ⇑(Polynomial.basisMonomials k)) =
      fun i : ℕ => x ^ i := by
    funext i
    simp [Polynomial.coe_basisMonomials]
  rw [e] at this
  exact this

theorem inL_one {D : HDiv k F} (hD : 0 ≤ D) : InL D (1 : F) := by
  intro V t ht
  rw [map_one]
  have h1 : V.1.valuation t ≤ 1 := ht.1.le
  have h0 : 0 < V.1.valuation t := ResidueValueDivisor.unif_pos ht
  exact one_le_zpow_of_nonpos₀ h0 h1 (by have := hD V; simp at this; omega)

end CastelnuovoDegreeLemmas

end PadicSections.G.Mv
