import Mathlib

namespace PadicSections
namespace V

section
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

omit [Algebra k F] [IsScalarTower k F F'] in
theorem powerBasis_component_mem_of_stable (N : ℕ) (hN : (N : k) ≠ 0) {ζ : k} (hζ : IsPrimitiveRoot ζ N)
    (pb : PowerBasis F F') (hdim : pb.dim = N) (σ : ℕ → F' →ₐ[F] F')
    (hσ : ∀ i, σ i pb.gen = ζ ^ i • pb.gen) (L : Submodule k F')
    (hL : ∀ i, ∀ x ∈ L, σ i x ∈ L) {x : F'} (hx : x ∈ L) (j : Fin pb.dim) :
    algebraMap F F' (pb.basis.repr x j) * pb.gen ^ (j : ℕ) ∈ L := by
  have hN0 : N ≠ 0 := fun h => hN (by rw [h, Nat.cast_zero])
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN0
  have hj : (j : ℕ) < N := lt_of_lt_of_eq j.2 hdim
  have eig : ∀ (i l : ℕ) (a : F), σ i (algebraMap F F' a * pb.gen ^ l) =
      (ζ ^ l) ^ i • (algebraMap F F' a * pb.gen ^ l) := by
    intro i l a
    rw [map_mul, map_pow, AlgHom.commutes, hσ, smul_pow, mul_smul_comm]
    congr 1
    rw [← pow_mul, ← pow_mul, mul_comm]
  let P : F' → F' := fun z => ∑ i ∈ Finset.range N, ((ζ ^ (j : ℕ))⁻¹) ^ i • σ i z
  have hPL : P x ∈ L := Submodule.sum_mem _ (fun i _ => L.smul_mem _ (hL i x hx))
  have hpow : ∀ n : ℕ, (ζ ^ n) ^ N = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hsum : ∀ l : ℕ, l < N → ∑ i ∈ Finset.range N, ((ζ ^ (j : ℕ))⁻¹) ^ i * (ζ ^ l) ^ i =
      if l = (j : ℕ) then (N : k) else 0 := by
    intro l hl
    simp_rw [← mul_pow]
    split_ifs with hlj
    · subst hlj
      rw [inv_mul_cancel₀ (pow_ne_zero _ hζ0)]
      simp
    · have hr : (ζ ^ (j : ℕ))⁻¹ * ζ ^ l ≠ 1 := by
        intro h1
        apply hlj
        rw [inv_mul_eq_one₀ (pow_ne_zero _ hζ0)] at h1
        exact hζ.pow_inj hl hj h1.symm
      rw [geom_sum_eq hr, mul_pow, inv_pow, hpow, hpow, inv_one, one_mul, sub_self, zero_div]
  have hPz : ∀ (l : ℕ) (a : F), l < N → P (algebraMap F F' a * pb.gen ^ l) =
      (if l = (j : ℕ) then (N : k) else 0) • (algebraMap F F' a * pb.gen ^ l) := by
    intro l a hl
    simp only [P, eig, smul_smul]
    rw [← Finset.sum_smul, hsum l hl]
  have hPadd : ∀ (z : Fin pb.dim → F'), P (∑ l, z l) = ∑ l, P (z l) := by
    intro z
    simp only [P, map_sum, Finset.smul_sum]
    exact Finset.sum_comm
  have hx' : x = ∑ l : Fin pb.dim, algebraMap F F' (pb.basis.repr x l) * pb.gen ^ (l : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr x]
    simp only [PowerBasis.coe_basis, Algebra.smul_def]
  have hPx : P x = (N : k) • (algebraMap F F' (pb.basis.repr x j) * pb.gen ^ (j : ℕ)) := by
    conv_lhs => rw [hx']
    rw [hPadd, Finset.sum_congr rfl (fun (l : Fin pb.dim) _ => hPz (l : ℕ) _ (lt_of_lt_of_eq l.2 hdim)),
      Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg (fun h => hb (Fin.ext h)), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have := L.smul_mem ((N : k)⁻¹) hPL
  rw [hPx, smul_smul, inv_mul_cancel₀ hN, one_smul] at this
  exact this

theorem finrank_eq_sum_finrank_components (pb : PowerBasis F F') (L' : Submodule k F')
    (Lj : Fin pb.dim → Submodule k F) [∀ j, FiniteDimensional k (Lj j)]
    (hkey : ∀ (j : Fin pb.dim) (a : F), algebraMap F F' a * pb.gen ^ (j : ℕ) ∈ L' ↔ a ∈ Lj j)
    (hproj : ∀ x ∈ L', ∀ j : Fin pb.dim,
      algebraMap F F' (pb.basis.repr x j) * pb.gen ^ (j : ℕ) ∈ L') :
    Module.finrank k L' = ∑ j, Module.finrank k (Lj j) := by
  let ι : F →ₗ[k] F' := (IsScalarTower.toAlgHom k F F').toLinearMap
  let Φ : (∀ j, Lj j) →ₗ[k] F' := ∑ j : Fin pb.dim,
    (LinearMap.mulRight k (pb.gen ^ (j : ℕ))).comp (ι.comp ((Lj j).subtype.comp (LinearMap.proj j)))
  have hΦ : ∀ a, Φ a = ∑ j, algebraMap F F' (a j : F) * pb.gen ^ (j : ℕ) := by
    intro a
    simp [Φ, ι]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    rw [hΦ] at ha
    have hli := pb.basis.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun j => (a j : F)) (by simpa [PowerBasis.coe_basis, Algebra.smul_def] using ha)
    funext j
    exact Subtype.ext (this j)
  have hrange : LinearMap.range Φ = L' := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      rw [hΦ]
      exact Submodule.sum_mem _ (fun j _ => (hkey j _).2 (a j).2)
    · intro hx
      refine ⟨fun j => ⟨pb.basis.repr x j, (hkey j _).1 (hproj x hx j)⟩, ?_⟩
      rw [hΦ]
      conv_rhs => rw [← pb.basis.sum_repr x]
      simp [PowerBasis.coe_basis, Algebra.smul_def]
  have e := LinearEquiv.ofInjective Φ hinj
  rw [← Module.finrank_pi_fintype (R := k), e.finrank_eq, hrange]

end

end V
end PadicSections
