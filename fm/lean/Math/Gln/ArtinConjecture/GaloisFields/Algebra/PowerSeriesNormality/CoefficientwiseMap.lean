import Mathlib

set_option autoImplicit false
noncomputable section

namespace ArtinGaloisProofs.TensorReducedCharP

open MvPowerSeries TensorProduct

section CoefficientMap
variable {σ K F : Type*} [CommRing K] [CommRing F]

def coeffwiseAddMap (c : K →+ F) (h : MvPowerSeries σ K) : MvPowerSeries σ F := fun m => c (coeff m h)

theorem coeff_cmap_eq_map_coeff (c : K →+ F) (h : MvPowerSeries σ K) (m : σ →₀ ℕ) :
    coeff m (coeffwiseAddMap c h) = c (coeff m h) := rfl

theorem coeffwiseAddMap_add (c : K →+ F) (h h' : MvPowerSeries σ K) :
    coeffwiseAddMap c (h + h') = coeffwiseAddMap c h + coeffwiseAddMap c h' := by
  ext m; simp [coeff_cmap_eq_map_coeff]

theorem cmap_map_algebraMap_mul [Algebra F K] (c : K →ₗ[F] F) (u : MvPowerSeries σ F) (h : MvPowerSeries σ K) :
    coeffwiseAddMap c.toAddMonoidHom (map (algebraMap F K) u * h) = u * coeffwiseAddMap c.toAddMonoidHom h := by
  classical
  ext m
  rw [coeff_cmap_eq_map_coeff, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_cmap_eq_map_coeff, ← Algebra.smul_def]
  simp

theorem cmap_pow_char (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]
    (c c' : K →+ F) (hc : ∀ k, c' (k ^ p) = c k ^ p) (h : MvPowerSeries σ K) :
    coeffwiseAddMap c' (h ^ p) = (coeffwiseAddMap c h) ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← map_frobenius_expand p hp (f := h), ← map_frobenius_expand p hp (f := coeffwiseAddMap c h)]
  ext m
  rw [coeff_cmap_eq_map_coeff, coeff_map, coeff_map]
  simp only [frobenius_def]
  by_cases hm : ∀ i, p ∣ m i
  · obtain ⟨m', rfl⟩ : ∃ m' : σ →₀ ℕ, m = p • m' := by
      refine ⟨m.mapRange (· / p) (by simp), ?_⟩
      ext i; simp [Nat.mul_div_cancel' (hm i)]
    rw [coeff_expand_smul, coeff_expand_smul, coeff_cmap_eq_map_coeff, hc]
  · obtain ⟨i, hi⟩ := not_forall.mp hm
    rw [coeff_expand_of_not_dvd _ _ _ hi, coeff_expand_of_not_dvd _ _ _ hi]
    simp [zero_pow hp]

end CoefficientMap

theorem exists_frob_coord {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite F] (p : ℕ)
    [Fact p.Prime] [CharP F p] [CharP K p] {ι : Type*} (b : Module.Basis ι F K) (i : ι) :
    ∃ c' : K →ₗ[F] F, ∀ k, c' (k ^ p) = (b.coord i k) ^ p := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hli : LinearIndependent F (fun j => b j ^ p) := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    let r : ι → F := fun j => (frobeniusEquiv F p).symm (g j)
    have hr : ∀ j, r j ^ p = g j := fun j => by
      have := frobenius_apply_frobeniusEquiv_symm F p (g j)
      rwa [frobenius_def] at this
    have h0 : (∑ j ∈ s, r j • b j) ^ p = 0 := by
      rw [sum_pow_char]
      simp_rw [smul_pow, hr]
      exact hg
    have h1 := linearIndependent_iff'.mp b.linearIndependent s r (pow_eq_zero_iff hp |>.mp h0) j hj
    rw [← hr j, h1, zero_pow hp]
  let f0 : Submodule.span F (Set.range fun j => b j ^ p) →ₗ[F] F := (Finsupp.lapply i).comp hli.repr
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f0
  refine ⟨g, fun k => ?_⟩
  have hk : Finsupp.linearCombination F (fun j => b j ^ p) ((b.repr k).mapRange (· ^ p) (zero_pow hp))
      = k ^ p := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    conv_rhs => rw [← b.linearCombination_repr k, Finsupp.linearCombination_apply]
    rw [Finsupp.sum, Finsupp.sum, sum_pow_char]
    simp_rw [smul_pow]
  have hmem : k ^ p ∈ Submodule.span F (Set.range fun j => b j ^ p) := by
    rw [← hk]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h2 := LinearMap.congr_fun hg ⟨k ^ p, hmem⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at h2
  rw [h2]
  simp only [f0, LinearMap.coe_comp, Function.comp_apply, Finsupp.lapply_apply]
  rw [hli.repr_eq (l := (b.repr k).mapRange (· ^ p) (zero_pow hp)) (by rw [hk])]
  simp [Module.Basis.coord_apply]

section gam
variable {σ A B T F K : Type*} [CommRing A] [CommRing B] [CommRing T] [Field F] [Field K]
  [Algebra A B] [Algebra A T] [Algebra F K]

def Gam (rB : B →+* MvPowerSeries σ K) (rA : A →+* MvPowerSeries σ F)
    (hcomp : ∀ a, rB (algebraMap A B a) = MvPowerSeries.map (algebraMap F K) (rA a))
    (ψ : MvPowerSeries σ F →+* T) (hψ : ∀ a, ψ (rA a) = algebraMap A T a)
    (c : K →ₗ[F] F) : B ⊗[A] T →ₗ[A] T :=
  TensorProduct.lift (LinearMap.mk₂ A (fun g t => ψ (coeffwiseAddMap c.toAddMonoidHom (rB g)) * t)
    (fun g g' t => by rw [map_add, coeffwiseAddMap_add, map_add, add_mul])
    (fun a g t => by
      rw [Algebra.smul_def, map_mul, hcomp, cmap_map_algebraMap_mul, map_mul, hψ, Algebra.smul_def, mul_assoc])
    (fun g t t' => mul_add _ _ _)
    (fun a g t => by rw [mul_smul_comm]))

theorem Gam_tmul (rB : B →+* MvPowerSeries σ K) (rA : A →+* MvPowerSeries σ F)
    (hcomp : ∀ a, rB (algebraMap A B a) = MvPowerSeries.map (algebraMap F K) (rA a))
    (ψ : MvPowerSeries σ F →+* T) (hψ : ∀ a, ψ (rA a) = algebraMap A T a)
    (c : K →ₗ[F] F) (g : B) (t : T) :
    Gam rB rA hcomp ψ hψ c (g ⊗ₜ t) = ψ (coeffwiseAddMap c.toAddMonoidHom (rB g)) * t := by
  simp [Gam]

theorem Gam_pow (rB : B →+* MvPowerSeries σ K) (rA : A →+* MvPowerSeries σ F)
    (hcomp : ∀ a, rB (algebraMap A B a) = MvPowerSeries.map (algebraMap F K) (rA a))
    (ψ : MvPowerSeries σ F →+* T) (hψ : ∀ a, ψ (rA a) = algebraMap A T a)
    (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p] [CharP T p] [CharP (B ⊗[A] T) p]
    (c c' : K →ₗ[F] F) (hcc : ∀ k, c' (k ^ p) = (c k) ^ p) (x : B ⊗[A] T) :
    Gam rB rA hcomp ψ hψ c' (x ^ p) = (Gam rB rA hcomp ψ hψ c x) ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction x using TensorProduct.induction_on with
  | zero => simp [zero_pow hp]
  | tmul g t =>
    rw [Algebra.TensorProduct.tmul_pow, Gam_tmul, Gam_tmul, map_pow,
      cmap_pow_char p c.toAddMonoidHom c'.toAddMonoidHom (fun k => hcc k), map_pow, mul_pow]
  | add x y hx hy => rw [add_pow_char, map_add, map_add, hx, hy, add_pow_char]

end gam

theorem exists_X_decomp {W : Type*} [CommRing W] {d : ℕ} (g : MvPowerSeries (Fin d) W) :
    ∃ gs : Fin d → MvPowerSeries (Fin d) W, g = C (constantCoeff g) + ∑ i, X i * gs i := by
  classical
  let r : Fin d → MvPowerSeries (Fin d) W := fun i m =>
    if m i ≠ 0 ∧ ∀ j < i, m j = 0 then coeff m g else 0
  have hr : ∀ i m, coeff m (r i) = if m i ≠ 0 ∧ ∀ j < i, m j = 0 then coeff m g else 0 :=
    fun _ _ => rfl
  have hdiv : ∀ i, (X i : MvPowerSeries (Fin d) W) ∣ r i := by
    intro i; rw [X_dvd_iff]; intro m hm
    rw [hr, if_neg (by simp [hm])]
  choose gs hgs using hdiv
  refine ⟨gs, ?_⟩
  simp_rw [← hgs]
  ext m
  rw [map_add, map_sum, coeff_C]
  simp_rw [hr]
  by_cases hm : m = 0
  · subst hm; simp [coeff_zero_eq_constantCoeff]
  · rw [if_neg hm, zero_add]
    have hne : (Finset.univ.filter fun i => m i ≠ 0).Nonempty := by
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra h
        exact hm (Finsupp.ext fun i => by_contra fun hi => h ⟨i, hi⟩)
      exact ⟨i, by simpa using hi⟩
    set i0 := (Finset.univ.filter fun i => m i ≠ 0).min' hne
    have hi0 : m i0 ≠ 0 := by simpa using Finset.min'_mem _ hne
    have hlt : ∀ j < i0, m j = 0 := by
      intro j hj; by_contra h
      exact absurd (Finset.min'_le _ j (by simpa using h)) (not_le.mpr hj)
    rw [Finset.sum_eq_single i0]
    · rw [if_pos ⟨hi0, hlt⟩]
    · intro i _ hi
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_trichotomy i i0 with h | h | h
      · exact h1 (hlt i h)
      · exact hi h
      · exact hi0 (h2 i0 h)
    · intro h; exact absurd (Finset.mem_univ _) h

theorem map_mem_smul_top {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (I : Ideal R) {y : M}
    (hy : y ∈ I • (⊤ : Submodule R M)) : φ y ∈ I • (⊤ : Submodule R N) := by
  have := Submodule.mem_map_of_mem (f := φ) hy
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono (le_refl I) le_top this

end ArtinGaloisProofs.TensorReducedCharP
