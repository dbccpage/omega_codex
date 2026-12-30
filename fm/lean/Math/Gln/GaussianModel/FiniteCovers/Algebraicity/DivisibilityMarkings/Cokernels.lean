import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Main

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {M : Model I}

namespace Model.Rank
variable (r : M.Rank) {Y Z K K₁ : M.Noise (int I)} {N π π' : I.Z} {w w' w₁ t : I.K}

def coker (w : I.K) (N : I.Z) (Y : M.Noise (int I)) : I.K := r.gap (M.β w) (N • M.β (w - N.size) ⊔ Y)

theorem coker_nonneg (w N Y) : 0 ≤ r.coker w N Y := r.gap_nonneg ..

theorem coker_le_gap_β (w N Y) : r.coker w N Y ≤ r.gap (M.β w) Y := r.gap_mono le_rfl le_sup_right

theorem coker_le_size (w Y) (hN : N ≠ 0) : r.coker w N Y ≤ N.size := by
  have a := r.gap_mono (M.β_le_smul_sup hN (sub_add_cancel w _).ge le_rfl) (le_refl (N • M.β (w - N.size) ⊔ Y))
  have b := r.gap_sup_sup (N • M.β (w - N.size)) (M.β N.size) (N • M.β (w - N.size)) Y
  have c := r.gap_le_dim (M.β N.size) Y
  rw [r.dim_β N.size_nonneg] at c
  rw [gap_self] at b
  unfold coker
  linarith

theorem coker_add_gap (w N Y) : r.coker w N Y + r.gap (N • M.β (w - N.size)) Y = r.gap (M.β w) Y := by
  rw [coker, ← gap_sup, sup_eq_left.2 (M.smul_β_le (by simp))]

theorem coker_add_gap' (hN : N ≠ 0) (hw : N.size ≤ w) (hY : Y ≤ M.β w) :
    r.coker w N Y + r.gap Y (N • M.β (w - N.size)) = N.size := by
  rw [coker, r.gap_of_ge (sup_le (M.smul_β_le (by simp)) hY), gap, sup_comm, r.dim_smul _ hN, r.dim_β (sub_nonneg.2 hw),
    r.dim_β (N.size_nonneg.trans hw)]
  ring

theorem coker_le_add (w N Y Z) : r.coker w N Z ≤ r.coker w N Y + r.gap Y Z := by
  have := r.gap_sup_sup (N • M.β (w - N.size)) Y (N • M.β (w - N.size)) Z
  rw [gap_self, zero_add] at this
  exact (r.gap_triangle ..).trans (add_le_add le_rfl this)

theorem coker_anti (w N) (h : Y ≤ Z) : r.coker w N Z ≤ r.coker w N Y := r.gap_mono le_rfl (sup_le_sup_left h _)

theorem coker_le_of_subset (hN : N ≠ 0) (hY : Y ≤ M.β w) (h : ∀ x ∈ M.β w, ∃ c, x - N • c ∈ Z) :
    r.coker w N Y ≤ r.gap Z (N • K ⊔ Y) := by
  obtain ⟨t, -, ht⟩ := M.le_β (M.β w ⊔ Z)
  have a : M.β w ≤ N • M.β (t - N.size) ⊔ Z := fun x hx => by
    obtain ⟨c, hc⟩ := h x hx
    have : N • c ∈ M.β t := by simpa using sub_mem (ht (Noise.mem_sup_left hx)) (ht (Noise.mem_sup_right hc))
    exact Noise.mem_sup.2 ⟨_, Noise.smul_mem_smul N (M.cancel hN this), _, hc, by simp⟩
  have b : M.β w ⊓ (N • M.β (t - N.size) ⊔ (N • K ⊔ Y)) ≤ M.β w ⊓ (N • M.β (w - N.size) ⊔ Y) := by
    rw [← sup_assoc, ← Noise.smul_sup]
    refine le_inf inf_le_left fun x hx => ?_
    obtain ⟨hx, k⟩ := Noise.mem_inf.1 hx
    obtain ⟨_, k', y, hy, rfl⟩ := Noise.mem_sup.1 k
    obtain ⟨c, -, rfl⟩ := Noise.mem_smul.1 k'
    exact Noise.add_mem_sup ((M.mem_smul_β hN).2 ⟨by simpa using sub_mem hx (hY hy), c, rfl⟩) hy
  have c := (r.gap_mono a le_rfl).trans (r.gap_sup_sup _ _ (N • M.β (t - N.size)) (N • K ⊔ Y))
  rw [gap_self, r.gap_eq (M.β w)] at c
  rw [coker, gap_eq]
  linarith [r.mono b]

theorem coker_le_of_dvd (w Y) (h : π ∣ π') (ne : π' ≠ 0) : r.coker w π Y ≤ r.coker w π' Y := by
  obtain ⟨c, rfl⟩ := h
  refine r.gap_mono le_rfl (sup_le_sup_right ?_ _)
  rw [mul_smul, Index.Z.size_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)]
  exact Noise.smul_mono (M.smul_β_le (by linarith))

theorem coker_le_of_mod (hN : N ≠ 0) (hw : N.size ≤ w) (hZ : Z ≤ M.β w') (h : ∀ y ∈ Y, ∃ c, y - N • c ∈ Z) :
    r.coker w' N Z ≤ r.coker w N Y := by
  obtain ⟨t, -, ht⟩ := M.le_β (Y ⊔ Z)
  refine (r.coker_le_of_subset (Z := M.β w) (K := M.β (w - N.size) ⊔ M.β (t - N.size)) hN hZ fun x hx => ?_).trans
    (r.gap_mono le_rfl ?_)
  · obtain ⟨y, -, z, hz, rfl⟩ := M.divide hN hx
    exact ⟨y, by simpa using M.β_mono hw hz⟩
  · rw [Noise.smul_sup, sup_assoc]
    refine sup_le_sup_left (fun y hy => ?_) _
    obtain ⟨c, hc⟩ := h y hy
    have : N • c ∈ M.β t := by simpa using sub_mem (ht (Noise.mem_sup_left hy)) (ht (Noise.mem_sup_right hc))
    exact Noise.mem_sup.2 ⟨_, Noise.smul_mem_smul N (M.cancel hN this), _, hc, by simp⟩

theorem coker_le_of_le (hN : N ≠ 0) (hw : N.size ≤ w) (hZ : Z ≤ M.β w') (h : Y ≤ Z) : r.coker w' N Z ≤ r.coker w N Y :=
  r.coker_le_of_mod hN hw hZ fun _ k => ⟨0, by simpa using h k⟩

theorem coker_le_gcd (hπ : π ≠ 0) (ht : π.size ≤ t) (hY : Y ≤ M.β w) {a b : I.Z} (h : a * π + b * N = π') :
    r.coker w π Y ≤ r.coker w π' Y + r.gap (N • M.β t) Y := by
  obtain ⟨s, -, hs⟩ := M.le_β (M.β w ⊔ π' • M.β (w - π'.size) ⊔ N • M.β t)
  have le : π' • M.β (w - π'.size) ≤ π • M.β (s - π.size) ⊔ N • M.β t := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Noise.mem_smul.1 hx
    obtain ⟨c, -, z, hz, e⟩ := M.divide hπ (M.smul_mem (N := b) hy le_rfl)
    have mem := Noise.smul_mem_smul N (M.β_mono ht hz)
    refine Noise.mem_sup.2 ⟨π' • y - N • z, (M.mem_smul_β hπ).2 ⟨sub_mem (hs (Noise.mem_sup_left (Noise.mem_sup_right hx)))
      (hs (Noise.mem_sup_right mem)), a • y + N • c, ?_⟩, _, mem, by simp⟩
    rw [← h]
    linear_combination (norm := module) N • e
  have h₁ := r.coker_le_of_subset (Z := M.β w) (K := M.β (s - π.size)) hπ hY fun x hx => ⟨0, by simpa⟩
  have h₂ := r.gap_triangle (M.β w) (π' • M.β (w - π'.size) ⊔ Y) (π • M.β (s - π.size) ⊔ Y)
  have h₃ := (r.gap_mono ((sup_le_sup_right le Y).trans (sup_assoc ..).le) le_rfl).trans
    (r.gap_sup_sup _ _ (π • M.β (s - π.size)) Y)
  have h₄ := r.gap_sup_le (N • M.β t) Y Y
  rw [gap_self] at h₃ h₄
  unfold coker at *
  linarith

theorem coker_le_gap (hπ : π ≠ 0) (h : IsCoprime π N) (ht : π.size ≤ t) (hY : Y ≤ M.β w) :
    r.coker w π Y ≤ r.gap (N • M.β t) Y := by
  obtain ⟨a, b, e⟩ := h
  simpa [coker, r.gap_of_le le_sup_left] using r.coker_le_gcd hπ ht hY e

theorem coker_le_part {p : I.P} (hπ : p.IsPow π) (hN : N ≠ 0) (ht : π.size ≤ t) (hY : Y ≤ M.β w) :
    r.coker w π Y ≤ r.coker w (p.part N) Y + r.gap (N • M.β t) Y := by
  obtain ⟨a, b, e, -⟩ := N.bezout π
  refine (r.coker_le_gcd hπ.ne_zero ht hY ((add_comm ..).trans e)).trans (add_le_add (r.coker_le_of_dvd _ _ ?_ (p.isPow_part N).ne_zero) le_rfl)
  exact ((hπ.gcd N).isCoprime (p.not_dvd_rest hN)).dvd_of_dvd_mul_right ((p.part_mul_rest N).symm ▸ N.gcd_dvd_left π)

theorem gap_le_gap_smul (hY : Y ≤ M.β w₁) (h : N • K₁ ≤ K) :
    r.gap Y K₁ + r.gap (N • M.β w₁) K ≤ r.gap (N • Y) K + r.gap (M.β w₁) K₁ := by
  have a := r.gap_inf Y ((M.β w₁).pull (N • .id _) K) K₁
  have b := r.gap_inf (M.β w₁) ((M.β w₁).pull (N • .id _) K) K₁
  have e {Z} (hZ : Z ≤ M.β w₁) : r.gap Z ((M.β w₁).pull (N • .id _) K) = r.gap (N • Z) K ∧
      r.gap Z ((M.β w₁).pull (N • .id _) K ⊓ K₁) = r.gap Z K₁ := by
    simp only [Noise.smul_def, gap_map_eq]
    simp only [gap_eq]
    have := Noise.smul_le_iff.1 h
    constructor <;> congr 2 <;> ext x <;> simp <;> tauto
  rw [(e hY).1, (e hY).2] at a
  rw [(e le_rfl).1, (e le_rfl).2] at b
  linarith [r.gap_mono (inf_le_inf_right ((M.β w₁).pull (N • .id _) K) hY) (le_refl K₁)]

theorem gap_rest_le {p : I.P} (hπ : π ≠ 0) (dvd : p.part N ∣ π) (hN : N ≠ 0) (ht : t + N.size ≤ w₁) (h : π • K₁ ≤ K) :
    r.gap (p.rest N • M.β t) K₁ + r.gap (M.β (w₁ + π.size)) K ≤
      r.coker (w₁ + π.size) π K + r.gap (N • M.β (t + π.size)) K + r.gap (M.β w₁) K₁ := by
  have s := p.size_part_add hN
  have a := r.gap_le_gap_smul (M.smul_β_le (N := p.rest N) (w := t) (w' := w₁) (by linarith [(p.part N).size_nonneg])) h
  have b := r.coker_add_gap (w₁ + π.size) π K
  have c : π • p.rest N • M.β t ≤ N • M.β (t + π.size) := by
    obtain ⟨c, e⟩ := dvd
    rw [smul_smul, show π * p.rest N = N * c by rw [e, mul_right_comm, p.part_mul_rest], mul_smul]
    exact Noise.smul_mono (M.smul_β_le (add_le_add le_rfl (Index.Z.size_le_of_dvd (Dvd.intro_left _ e.symm) hπ)))
  rw [add_sub_cancel_right] at b
  linarith [r.gap_mono c (le_refl K)]

end Model.Rank
end FiniteCoverTheory.DivisibilityMarkings
