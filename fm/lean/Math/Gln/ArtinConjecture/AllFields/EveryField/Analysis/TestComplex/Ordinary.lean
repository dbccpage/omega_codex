import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.RootPermutation
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.OrdinaryResolution.Main
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An.Places
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory _root_.ArtinAllFields.Cx Sh
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] (V : Places p K) (𝒱 : Weight N) (k : V.ι → ℤ) (e : ℕ) (X : Side p K)

theorem ordinary : ∃ c : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], IsNilpotent (p : R) → ∀ (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) δ a, V.IsOrd 𝒱 k j X δ a →
    ∃ f : V.test (V.alg 𝒱 k j) 0 (V.ordRoots 𝒱 a) ⟶ one.obj (Sh.ps X V.set δ), IsIsogenyQuasiIsoUpToScalar ((p : R) ^ c) f := OrdinaryResolution.ordinary V 𝒱 X k

theorem ordinary_perm (gap : ∀ i i', 𝒱.wt i + 1 ≠ 𝒱.wt i') : ∃ c : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], IsNilpotent (p : R) →
    ∀ (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) δ a, V.IsOrd 𝒱 k j X δ a → ∀ π : V.ι → Equiv.Perm (Fin N),
    ∃ f : V.test (V.alg 𝒱 k j) 0 (fun u => V.ordRoots 𝒱 a u ∘ π u) ⟶ one.obj (Sh.ps X V.set δ), IsIsogenyQuasiIsoUpToScalar ((p : R) ^ c) f := by
  obtain ⟨c, h⟩ := V.ordinary 𝒱 k X
  obtain ⟨b, d⟩ := OrdinaryResolution.roots_dvd V 𝒱 gap
  obtain ⟨c', h'⟩ := V.perm 𝒱 k 0 b
  refine ⟨c' * 2 + c, fun R _ _ nil j δ a io π => ?_⟩
  obtain ⟨f, q⟩ := h R nil j δ a io
  obtain ⟨g, r⟩ := h' R nil j (V.ordRoots 𝒱 a) (fun u i => (d R nil a u i).1) (fun u i i' _ => (d R nil a u i').2 i) π
  exact ⟨g ≫ f, by simpa only [pow_add, pow_mul, Nat.cast_pow] using r.qIsog_comp q⟩

end ArtinAllFields.EF.An.Places
