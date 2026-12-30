import Gln.ArtinConjecture.GaloisFields.LFunctions.FlatExpansion.GroupRank
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnnestingProof
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly ArtinGaloisProofs.LoneResidue
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {r m : ℕ} {s : Finset (Fin r)}

theorem continuous_alv (g : Fin m → Option (Fin r)) (a : Fin m) : Continuous fun θ : s → ℝ => alv W i s g θ a := by
  unfold alv
  rcases g a with _ | l
  · exact continuous_const
  · by_cases h : l ∈ s <;> simp only [h, dite_true, dite_false] <;> fun_prop

theorem alv_eq_zero_or_on_line (g : Fin m → Option (Fin r)) (θ : s → ℝ) (a : Fin m) :
    alv W i s g θ a = 0 ∨ ∃ x : ℝ, alv W i s g θ a = ((4 * W.ι i : ℝ) : ℂ) + x * I := by
  unfold alv
  rcases g a with _ | l
  · simp
  · by_cases h : l ∈ s
    · simp only [h, dite_true]; exact Or.inr ⟨_, rfl⟩
    · simp [h]

theorem alv_on_line_of_some {g : Fin m → Option (Fin r)} (hg : IsAdmissibleGroupMap s g) {a : Fin m} {l : Fin r} (ha : g a = some l) (θ : s → ℝ) :
    ∃ x : ℝ, alv W i s g θ a = ((4 * W.ι i : ℝ) : ℂ) + x * I := by
  refine ⟨θ ⟨l, hg a l ha⟩, ?_⟩
  simp [alv, ha, hg a l ha]

theorem alv_eq_zero_of_none {g : Fin m → Option (Fin r)} {a : Fin m} (ha : g a = none) (θ : s → ℝ) : alv W i s g θ a = 0 := by
  simp [alv, ha]

theorem re_nn (hι : 0 < W.ι i) (g : Fin m → Option (Fin r)) (θ : s → ℝ) (a : Fin m) :
    0 ≤ (alv W i s g θ a).re ∧ (alv W i s g θ a).re ≤ 4 * W.ι i := by
  rcases alv_eq_zero_or_on_line (W := W) (i := i) g θ a with h | ⟨x, h⟩ <;> rw [h] <;> simp <;> linarith

theorem shift_alv (hι : 0 < W.ι i) (g : Fin m → Option (Fin r)) (θ : s → ℝ) (a : Fin m) : Shift W i (alv W i s g θ a) := by
  rcases alv_eq_zero_or_on_line (W := W) (i := i) g θ a with h | ⟨x, h⟩
  · exact Or.inl h
  · right; rw [h]; simp; constructor <;> linarith

theorem shift_alv_add_alv (hι : 0 < W.ι i) {g : Fin m → Option (Fin r)} (hg : IsAdmissibleGroupMap s g) (θ : s → ℝ) {a b : Fin m}
    (hne : g a ≠ g b) : Shift W i (alv W i s g θ a + alv W i s g θ b) := by
  right
  rcases ha : g a with _ | l <;> rcases hb : g b with _ | l'
  · exact absurd (ha.trans hb.symm) hne
  · obtain ⟨x, hx⟩ := alv_on_line_of_some (W := W) (i := i) hg hb θ
    rw [alv_eq_zero_of_none ha, hx]; simp; constructor <;> linarith
  · obtain ⟨x, hx⟩ := alv_on_line_of_some (W := W) (i := i) hg ha θ
    rw [alv_eq_zero_of_none hb, hx]; simp; constructor <;> linarith
  · obtain ⟨x, hx⟩ := alv_on_line_of_some (W := W) (i := i) hg ha θ
    obtain ⟨x', hx'⟩ := alv_on_line_of_some (W := W) (i := i) hg hb θ
    rw [hx, hx']; simp; constructor <;> linarith

theorem nprod_le {ι : Type*} (t : Finset ι) (f : ι → ℂ) {b : ℝ} (h : ∀ x ∈ t, ‖f x‖ ≤ b) :
    ‖∏ x ∈ t, f x‖ ≤ b ^ t.card := by
  refine (Finset.norm_prod_le _ _).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h

theorem pow_le_R {b : ℝ} (hb : 1 ≤ b) {m R : ℕ} (h : m ≤ R) : b ^ m ≤ b ^ R := pow_le_pow_right₀ hb h

theorem vg_canon (ms : Fin (s.card + 1) → ℕ) : IsAdmissibleGroupMap s (canon s ms) := by
  intro a l h
  unfold canon blk at h
  split_ifs at h with h0
  simp only [Option.some.injEq] at h
  rw [← h]
  exact (Finset.mem_sort _).1 (List.getElem_mem _)

end ArtinGaloisProofs.UnnestingProof
