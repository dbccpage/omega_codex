import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open scoped Classical
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.e_e53

theorem trMv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : LinearMap.trace ℂ _ A.mulVecLin = A.trace := by
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]

theorem mvPow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : (A ^ k).mulVecLin = A.mulVecLin ^ k := by
  simpa [← Matrix.toLin'_apply'] using Matrix.toLin'_pow A k

theorem projOne {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {f : Module.End ℂ V}
    (hf : f.IsSemisimple) {p : ℂ[X]} (h1 : p.eval 1 = 1) (h0 : ∀ a, f.HasEigenvalue a → a ≠ 1 → p.eval a = 0) :
    LinearMap.IsProj (f.eigenspace 1) (aeval f p) := by
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · have hv : v ∈ ⨆ a, f.eigenspace a := by
      have h : ⨆ a, f.eigenspace a = ⊤ := by
        rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
        exact iSup_congr fun a => (hf.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace a).symm
      rw [h]; trivial
    refine Submodule.iSup_induction (motive := fun v => aeval f p v ∈ f.eigenspace 1) _ hv ?_ ?_ ?_
    · intro a w hw
      by_cases hz : w = 0
      · simp [hz]
      have he : f.HasEigenvector a w := ⟨hw, hz⟩
      rw [Module.End.aeval_apply_of_hasEigenvector he]
      by_cases ha : a = 1
      · subst ha; exact Submodule.smul_mem _ _ hw
      · simp [h0 a (Module.End.hasEigenvalue_of_hasEigenvector he) ha]
    · simp
    · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · by_cases hz : v = 0
    · simp [hz]
    rw [Module.End.aeval_apply_of_hasEigenvector ⟨hv, hz⟩, h1, one_smul]

theorem linOne {ι : Type} [Fintype ι] {n : ι → ℕ} (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) (c : ι → ℂ)
    (hs : ∀ i, Module.End.IsSemisimple (A i).mulVecLin)
    (h : ∀ k : ℕ, 0 < k → ∑ i, c i * (A i ^ k).trace = 0) :
    ∑ i, c i * (Module.finrank ℂ (Module.End.eigenspace (A i).mulVecLin 1) : ℂ) = 0 := by
  have fin : ∀ i, ({a | Module.End.HasEigenvalue (A i).mulVecLin a} : Set ℂ).Finite := fun i =>
    Module.End.finite_hasEigenvalue _
  let R : Finset ℂ := (Finset.univ.biUnion fun i => (fin i).toFinset ∪ {0}).erase 1 ∪ {0}
  have hR : (1 : ℂ) ∉ R := by simp [R]
  let d : ℂ := ∏ a ∈ R, (1 - a)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha e => hR (by rwa [sub_eq_zero.1 e])
  let p : ℂ[X] := C d⁻¹ * ∏ a ∈ R, (X - C a)
  have h1 : p.eval 1 = 1 := by simp [p, eval_prod, d]; exact inv_mul_cancel₀ hd
  have hz : ∀ a ∈ R, p.eval a = 0 := fun a ha => by
    simp [p, eval_prod, Finset.prod_eq_zero ha]
  have hp0 : p.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact hz 0 (by simp [R])
  have key : ∀ i, (Module.finrank ℂ (Module.End.eigenspace (A i).mulVecLin 1) : ℂ) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (A i ^ k).trace := by
    intro i
    have hP := projOne (hs i) h1 fun a ha ha1 => hz a (by
      simp only [R, Finset.mem_union, Finset.mem_erase, Finset.mem_biUnion]
      exact Or.inl ⟨ha1, i, Finset.mem_univ _, Or.inl (by simpa using ha)⟩)
    rw [← hP.trace, aeval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, ← mvPow, trMv, smul_eq_mul]
  simp only [key, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hp0]
  · rw [show ∑ i, c i * (p.coeff k * (A i ^ k).trace) = p.coeff k * ∑ i, c i * (A i ^ k).trace by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, h k hk, mul_zero]

end ArtinGaloisProofs.e_e53
