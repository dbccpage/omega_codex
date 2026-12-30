import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.FibreSum
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem trace_unitary_le {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖U.trace‖ ≤ N := by
  unfold Matrix.trace
  calc ‖∑ i, U.diag i‖ ≤ ∑ i, ‖U.diag i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => entry_norm_bound_of_unitary hU i i)
    _ = N := by simp

theorem unitary_smul {N : ℕ} (z : Circle) (U : Matrix (Fin N) (Fin N) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (z : ℂ) • U ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [star_smul, smul_mul_smul_comm, hU]
  have : (z : ℂ) * star (z : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
  rw [this, one_smul]

theorem unitary_pow {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (m : ℕ) :
    U ^ m ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  Submonoid.pow_mem _ hU m

variable {B : Base}

theorem norm_tracePower_le_rank (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (g : W.K) : ‖W.tracePowerAtPrime i p g‖ ≤ 2 * W.n + 1 := by
  have hU : (g (pl p)).val.val ∈ Matrix.unitaryGroup (Fin (2 * W.n + 1)) ℂ := (g (pl p)).val.2
  have h1 := trace_unitary_le _ (unitary_pow _ (unitary_smul (W.ζ i (pl p)) _ hU) (deg p))
  have h2 := trace_unitary_le _ (unitary_pow _ hU (deg p))
  push_cast at h1 h2
  unfold TowerWithFamilies.tracePowerAtPrime
  split_ifs
  · rw [Complex.norm_conj]; exact h1
  · exact h1
  · exact h2

theorem bar_side (p : B.P) (h : B.split (pl p)) : (bar p).1.2.1 = !p.1.2.1 := by
  obtain ⟨⟨v, b, m⟩, hp⟩ := p
  have h' : B.split v := h
  simp [bar, h']

theorem tracePower_conjugate_of_split (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (g : W.K) (h : B.split (pl p)) :
    W.tracePowerAtPrime i (bar p) g = conj (W.tracePowerAtPrime i p g) := by
  unfold TowerWithFamilies.tracePowerAtPrime
  rw [place_conjugate₂, deg_bar, bar_side p h, if_pos h, if_pos h]
  cases p.1.2.1 <;> simp

end ArtinGaloisProofs.MeanTestUnramified
