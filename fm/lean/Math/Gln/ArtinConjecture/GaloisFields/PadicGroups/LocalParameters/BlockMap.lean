import Mathlib
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.SumParameterDictionary

variable {x : LocalCorrespondence.LF} {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ}

theorem iso_refl (V : LocalCorrespondence.WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem mat_ext {A B : LocalCorrespondence.Mat n} (h : ∀ a, A *ᵥ a = B *ᵥ a) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext h)

def P (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i

theorem P_apply (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (z : ∀ i, Fin (d i) → ℂ) : P j z = ∑ i, j i *ᵥ z i := by
  simp [P, LinearMap.sum_apply]

theorem P_bij {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} (hn : n = ∑ i, d i)
    (h : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) : Function.Bijective (P j) := by
  classical
  have hs : Function.Surjective (P j) := by
    refine LinearMap.range_eq_top.1 (eq_top_iff.2 (h ▸ iSup_le fun i => ?_))
    rintro y ⟨a, rfl⟩
    refine ⟨Pi.single i a, ?_⟩
    rw [P_apply, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  refine ⟨?_, hs⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_pi_fintype, hn])).2 hs

theorem P_move (A : LocalCorrespondence.Mat n) (B : ∀ i, LocalCorrespondence.Mat (d i)) (k : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ)
    (hk : ∀ i, A * k i = k i * B i) (z : ∀ i, Fin (d i) → ℂ) : A *ᵥ P k z = P k (fun i => B i *ᵥ z i) := by
  simp only [P_apply, Matrix.mulVec_sum, Matrix.mulVec_mulVec, hk]

theorem sum_uniq {s : ι → ℂ} {U : ∀ i, LocalCorrespondence.WD x (d i)} {V V' : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum U s V)
    (h' : LocalCorrespondence.WD.IsSum U s V') : V.Iso V' := by
  obtain ⟨hn, j, hj, hi⟩ := h
  obtain ⟨-, j', hj', hi'⟩ := h'
  let e := LinearEquiv.ofBijective (P j) (P_bij hn hj)
  let L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := P j' ∘ₗ e.symm.toLinearMap
  have hL : Function.Surjective L := (P_bij hn hj').2.comp e.symm.surjective
  let X : LocalCorrespondence.Mat n := LinearMap.toMatrix' L
  have hX : ∀ y, X *ᵥ y = L y := fun y => LinearMap.toMatrix'_mulVec L y
  have hu : IsUnit X := Matrix.mulVec_surjective_iff_isUnit.1 (by
    intro y; obtain ⟨z, hz⟩ := hL y; exact ⟨z, by rw [hX, hz]⟩)
  have key : ∀ z, L (P j z) = P j' z := fun z => by
    show P j' (e.symm (e z)) = _
    rw [e.symm_apply_apply]
  have core : ∀ (A A' : LocalCorrespondence.Mat n) (B : ∀ i, LocalCorrespondence.Mat (d i)), (∀ i, A * j i = j i * B i) →
      (∀ i, A' * j' i = j' i * B i) → A' * X = X * A := by
    intro A A' B hA hA'
    refine mat_ext fun y => ?_
    obtain ⟨z, rfl⟩ := (P_bij hn hj).2 y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, key, P_move A' B j' hA', P_move A B j hA, hX, key]
  refine ⟨hu.unit, ?_, fun w => ?_⟩
  · rw [IsUnit.unit_spec]
    exact core V.N V'.N (fun i => (U i).N) (fun i => (hi i).1) (fun i => (hi' i).1)
  · rw [IsUnit.unit_spec]
    exact core (V.ρ w) (V'.ρ w) (fun i => LocalCorrespondence.LF.nrm (s i) w • (U i).ρ w)
      (fun i => by rw [(hi i).2 w, Matrix.mul_smul]) (fun i => by rw [(hi' i).2 w, Matrix.mul_smul])

theorem isSum_of_iso {s : ι → ℂ} {U U' : ∀ i, LocalCorrespondence.WD x (d i)} {V : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum U s V)
    (hI : ∀ i, (U' i).Iso (U i)) : LocalCorrespondence.WD.IsSum U' s V := by
  obtain ⟨hn, j, hj, hi⟩ := h
  choose X hX using hI
  have hr : ∀ i, LinearMap.range (j i * (X i).val).mulVecLin = LinearMap.range (j i).mulVecLin := fun i => by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.2 (Matrix.mulVec_surjective_iff_isUnit.2 (X i).isUnit)
  refine ⟨hn, fun i => j i * (X i).val, by simp only [hr]; exact hj, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [← Matrix.mul_assoc, (hi i).1, Matrix.mul_assoc, (hX i).1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, (hi i).2 w, Matrix.smul_mul, Matrix.mul_assoc, (hX i).2 w]
    simp only [Matrix.mul_assoc]

theorem isSum_cast {d' : ι → ℕ} (hd : ∀ i, d i = d' i) {s : ι → ℂ} (V : ∀ i, LocalCorrespondence.WD x (d i))
    (U : LocalCorrespondence.WD x n) : LocalCorrespondence.WD.IsSum V s U ↔ LocalCorrespondence.WD.IsSum (fun i => (hd i ▸ V i : LocalCorrespondence.WD x (d' i))) s U := by
  obtain rfl : d = d' := funext hd
  exact Iff.rfl

theorem pick {a b : ℕ} (h : a = b) (Q : LocalCorrespondence.WD x a → Prop) (Y : LocalCorrespondence.WD x b)
    (hQ : ∀ V : LocalCorrespondence.WD x a, Q V ↔ (h ▸ V : LocalCorrespondence.WD x b).Iso Y) : ∃ U : LocalCorrespondence.WD x a, Q U ∧ (h ▸ U : LocalCorrespondence.WD x b) = Y := by
  subst h
  exact ⟨Y, (hQ Y).2 (iso_refl Y), rfl⟩

end ArtinGaloisProofs.SumParameterDictionary
