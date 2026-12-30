import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.UnitConstantTerm
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem norm_le_one_of_mem_integerSubring₂ {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (c : ℂ_[l]) (hc : c ∈ IntegerSubring₃ k) : ‖c‖ ≤ 1 := by
  induction hc using Subring.closure_induction with
  | mem x hx => exact hx.2
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact padicComplex_norm_add_le_of_le₃ hx hy
  | neg x _ hx => simpa using hx
  | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

theorem almostAdditive_zero_and_zsmul {A Q : Type} [AddCommGroup A] [AddCommGroup Q] (H : AddSubgroup A) (G : AddSubgroup Q) (φ : A → Q)
    (hφ : ∀ p ∈ H, ∀ p' ∈ H, φ (p + p') - φ p - φ p' ∈ G) : φ 0 ∈ G ∧ ∀ x ∈ H, ∀ b : ℤ, φ (b • x) - b • φ x ∈ G := by
  have h0 : φ 0 ∈ G := by
    have := neg_mem (hφ 0 (zero_mem _) 0 (zero_mem _))
    simpa using this
  refine ⟨h0, fun x hx b => ?_⟩
  have hn : φ (-x) + φ x ∈ G := by
    have h := hφ x hx (-x) (neg_mem hx)
    rw [add_neg_cancel] at h
    have := sub_mem h0 h
    convert this using 1; abel
  induction b using Int.induction_on with
  | zero => simpa using h0
  | succ n ih =>
    have h := hφ ((n : ℤ) • x) (zsmul_mem hx _) x hx
    rw [show ((n : ℤ) + 1) • x = (n : ℤ) • x + x by rw [add_smul, one_smul]]
    convert add_mem h ih using 1
    rw [add_smul, one_smul]; abel
  | pred n ih =>
    have h := hφ ((-(n : ℤ)) • x) (zsmul_mem hx _) (-x) (neg_mem hx)
    rw [show (-(n : ℤ) - 1) • x = (-(n : ℤ)) • x + -x by rw [sub_smul, one_smul, sub_eq_add_neg]]
    convert add_mem (add_mem h ih) hn using 1
    rw [sub_smul, one_smul]; abel

theorem almostAdditive_finsupp_sum {A Q ι : Type} [AddCommGroup A] [AddCommGroup Q] (H : AddSubgroup A) (G : AddSubgroup Q) (φ : A → Q)
    (hφ : ∀ p ∈ H, ∀ p' ∈ H, φ (p + p') - φ p - φ p' ∈ G) (d : ι → A) (hd : ∀ i, d i ∈ H) (s : ι →₀ ℤ) :
    (s.sum fun i m => m • d i) ∈ H ∧ φ (s.sum fun i m => m • d i) - (s.sum fun i m => m • φ (d i)) ∈ G := by
  obtain ⟨h0, hz⟩ := almostAdditive_zero_and_zsmul H G φ hφ
  induction s using Finsupp.induction with
  | zero => simpa using h0
  | single_add a b f ha hb ih =>
    rw [Finsupp.sum_add_index' (h := fun i (m : ℤ) => m • d i) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_add_index' (h := fun i (m : ℤ) => m • φ (d i)) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_single_index (h := fun i (m : ℤ) => m • d i) (zero_smul _ _),
      Finsupp.sum_single_index (h := fun i (m : ℤ) => m • φ (d i)) (zero_smul _ _)]
    have hm : b • d a ∈ H := zsmul_mem (hd a) _
    refine ⟨add_mem hm ih.1, ?_⟩
    have h := hφ _ hm _ ih.1
    convert add_mem (add_mem h (hz _ (hd a) b)) ih.2 using 1
    abel

end PadicSections.G.LocalCurveModels
