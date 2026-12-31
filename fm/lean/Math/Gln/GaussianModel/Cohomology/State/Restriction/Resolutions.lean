import Gln.GaussianModel.Cohomology.GenericBundles.Defs
import Gln.GaussianModel.Cohomology.GenericBundles.Syzygy.Koszul
import Gln.GaussianModel.Cohomology.GenericBundles.Syzygy.Hilbert

namespace GaussianCohomology.State
open Angles Matrix MvPolynomial
variable (k : Type) [Field k] (r : ℕ)

theorem exists_koszul : ∃ F : Resolution k r (r + 1), IsEmpty (F.ι 0) ∧ Nonempty (F.ι 1) ∧ (∀ n (a : F.ι (n + 1)), F.twist a + n = r + 1) ∧
    ∀ n u, u ᵥ* F.d n = 0 → (n = 0 → ∀ a, constantCoeff (u a) = 0) → ∃ w, w ᵥ* F.d (n + 1) = u :=
  ⟨{ ι := Syzygy.Face r
     finite := ⟨r + 3, fun n _ => ⟨fun ⟨_, _⟩ => by omega⟩⟩
     twist a := a.1.card
     twist_le a := card_finset_fin_le a.1
     d := Syzygy.boundary k r
     homogeneous _ := Syzygy.boundary_homogeneous
     sq _ := Syzygy.boundary_mul
     exact n u h i := ⟨1, Syzygy.boundary_exact _ (by rw [smul_vecMul, h, smul_zero]) (by simp)⟩ },
    ⟨fun ⟨T, _⟩ => by have := card_finset_fin_le T; omega⟩, ⟨.univ, by simp⟩, fun _ a => Nat.succ_injective a.2, fun _ => Syzygy.boundary_exact⟩

variable {k r} in
theorem exists_resolution {s : Set (MvPolynomial (Fin (r + 1)) k)} (h : ∀ p ∈ s, ∃ j, p.IsHomogeneous j) :
    ∃ (D : ℕ) (F : Resolution k r D) (b : F.ι 0), (∀ a, a = b) ∧ Ideal.span (.range (F.d 0 · b)) = Ideal.span s ∧
      ∀ n u, u ᵥ* F.d n = 0 → ∃ w, w ᵥ* F.d (n + 1) = u := by
  let S : Syzygy.Stage k (Fin (r + 1)) := ⟨Unit, 0, .span _ ((fun p _ => p) '' s), Submodule.span_mono fun v m => ⟨Submodule.subset_span m, by
    obtain ⟨p, hp, rfl⟩ := m
    obtain ⟨j, hj⟩ := h p hp
    exact ⟨j, fun _ m hm => by simp [Syzygy.weight_eq, hj hm]⟩⟩⟩
  obtain ⟨T, d, e, c, N, hN⟩ := S.exists_chain
  obtain ⟨b, hb, sp⟩ : ∃ b, (∀ a, a = b) ∧ (T 0).N.map (LinearMap.proj b) = Ideal.span s := by
    rw [e]
    exact ⟨(), fun _ => rfl, by simp [S, Submodule.map_span, Set.image_image]⟩
  obtain ⟨D, hD⟩ := Finite.exists_le fun a : Σ n : Fin N, (T n).ι => ((T a.1).deg a.2).natAbs
  have le {n} a : ((T n).deg a).natAbs ≤ D := hD ⟨⟨n, not_le.1 fun l => (hN n l).false a⟩, a⟩
  have ex n u (z : u ᵥ* d n = 0) : ∃ w, w ᵥ* d (n + 1) = u := (c (n + 1)).range.ge ((c n).ker.le z)
  refine ⟨2 * D, {
    ι n := (T n).ι
    finite := ⟨N, hN⟩
    twist {n} a := (D - (T n).deg a).toNat
    twist_le a := by have := le a; omega
    d := d
    homogeneous n a b := by convert (c n).degree a b using 1; have := le a; have := le b; omega
    sq n := funext fun a => (c n).ker.ge ((c (n + 1)).range.le ((range_vecMulLinear _).ge (Submodule.subset_span ⟨a, rfl⟩)))
    exact n u z i := ⟨0, by simpa using ex n u z⟩ }, b, hb, ?_, ex⟩
  rw [← sp, ← (c 0).range, range_vecMulLinear, Submodule.map_span, ← Set.range_comp]
  rfl

end GaussianCohomology.State
