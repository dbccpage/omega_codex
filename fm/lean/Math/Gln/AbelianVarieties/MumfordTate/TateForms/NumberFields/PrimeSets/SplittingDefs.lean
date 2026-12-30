import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.Defs

open Matrix Filter Topology Fintype NumberField
noncomputable section
namespace MumfordTateTateForms.N

structure Vals (G : Type) [Group G] [Fintype G] where
  r : (ℂ ≃+* ℂ) →* G
  H : Matrix G G ℂ
  h : ℝ
  h_ge : 0 ≤ h
  int : ∀ g k, IsIntegral ℤ (H g k)
  gal : ∀ s g k, s (H g k) = H (g * (r s)⁻¹) k
  le : ∀ g k, ‖H g k‖ ≤ Real.exp h
  rank : 8 * (card G - H.rank) ≤ card G

variable {G : Type} [Group G] [Fintype G]
structure Spl (V : Vals G) : Type 1 where
  L : Type
  [fld : Field L]
  [nf : NumberField L]
  [gal : IsGalois ℚ L]
  ι : L →+* ℂ
  Hm : Matrix G G (𝓞 L)
  H_lift_eq : ∀ g k, ι (Hm g k) = V.H g k
  gi : GaussianInt →+* 𝓞 L
  gi_eq : ∀ x, ι (gi x) = GaussianInt.toComplex x
  res : (ℂ ≃+* ℂ) →* (L ≃ₐ[ℚ] L)
  res_eq : ∀ s x, ι (res s x) = s (ι x)
  surj : Function.Surjective res
  fix : ∀ s, V.r s = 1 → s Complex.I = Complex.I → res s = 1
attribute [instance] Spl.fld Spl.nf Spl.gal
def Spl.Fr {V : Vals G} (S : Spl V) (p : ℕ) (I : Ideal (𝓞 S.L)) (s : ℂ ≃+* ℂ) : Prop :=
  ∀ x y : 𝓞 S.L, S.ι y = s (S.ι x) → y - x ^ p ∈ I
def rkI {R ι κ : Type} [CommRing R] [Fintype ι] (I : Ideal R) (A : Matrix κ ι R) : ℕ := (A.map (Ideal.Quotient.mk I)).rank

end MumfordTateTateForms.N
