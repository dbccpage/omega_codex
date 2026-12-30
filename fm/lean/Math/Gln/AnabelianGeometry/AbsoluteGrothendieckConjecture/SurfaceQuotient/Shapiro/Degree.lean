import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.ProportionalForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.Degree

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProPSurfaceGroupDuality
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

theorem sh_ext {W : Subgroup F} {l : W → ℤ_[p]} (hl : IsHom p ⊤ l) :
    ∃ L : F → ℤ_[p], IsHom p W L ∧ ∀ w : W, L w = l w := by
  classical
  have e : ∀ w : W, (fun x : F => if h : x ∈ W then l ⟨x, h⟩ else 0) w = l w := fun w => dif_pos w.2
  refine ⟨fun x : F => if h : x ∈ W then l ⟨x, h⟩ else 0, ⟨?_, fun x hx y hy => ?_⟩, e⟩
  · rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous l := continuousOn_univ.1 hl.1
    exact hc.congr fun w => (e w).symm
  · exact (e (⟨x, hx⟩ * ⟨y, hy⟩)).trans ((hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)).trans
      (congrArg₂ (· + ·) (e ⟨x, hx⟩).symm (e ⟨y, hy⟩).symm))

theorem sh_hom_conj {W : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p W l) {t x : F} (ht : t ∈ W) (hx : x ∈ W) :
    l (t * x * t⁻¹) = l x := by
  have h1 := hl.2 (t * x * t⁻¹) (W.mul_mem (W.mul_mem ht hx) (W.inv_mem ht)) t ht
  rw [inv_mul_cancel_right, hl.2 t ht x hx] at h1
  linear_combination -h1

theorem sh_idx {F : Type} [Group F] {W W' : Subgroup F} {m : ℕ} {t : Fin m → F} (ht : ∀ q, t q ∈ W)
    (hu : ∀ w ∈ W, ∃! q : Fin m, (t q)⁻¹ * w ∈ W') : W'.relIndex W = m := by
  have hb : Function.Bijective fun q : Fin m => (((⟨t q, ht q⟩ : W) : W ⧸ W'.subgroupOf W)) := by
    refine ⟨fun q r h => ?_, fun x => ?_⟩
    · have h2 : (⟨t q, ht q⟩ : W)⁻¹ * ⟨t r, ht r⟩ ∈ W'.subgroupOf W := QuotientGroup.eq.1 h
      exact (hu (t r) (ht r)).unique h2 (by rw [inv_mul_cancel]; exact W'.one_mem)
    · obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨q, hq, -⟩ := hu w w.2
      exact ⟨q, QuotientGroup.eq.2 hq⟩
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card,
    Fintype.card_fin]

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem sh_deg (hP : ProP p F) {W W' : Subgroup F} (hW : IsOpen (W : Set F)) (hW' : IsOpen (W' : Set F))
    (hle : W' ≤ W) (hne : W'.relIndex W ≠ 0) {g g' : ℕ} {s : Gen g 0 → W} {s' : Gen g' 0 → W'}
    (hS : SurfSys p W g (fun i => s (ga i)) fun i => s (gb i))
    (hS' : SurfSys p W' g' (fun i => s' (ga i)) fun i => s' (gb i)) :
    ∃ ε : ℤ_[p]ˣ, (∀ l l' : W → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' →
      omG p (Subgroup.inclusion hle ∘ s') l l' = ((ε : ℤ_[p]) * W'.relIndex W) * omG p s l l') ∧
    ∀ t ∈ W, ∀ e : W' →* W', (∀ w : W', (e w : F) = t * w * t⁻¹) →
      ∀ l l' : W' → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' → omG p (e ∘ s') l l' = 1 * omG p s' l l' := by
  obtain ⟨ε, hε⟩ := WeightTowerSplitting.Sub.cupForm_open_subgroup_eq_unit_mul_relIndex_mul p hP hW hW' hle hS hS'
  refine ⟨ε, fun l l' hl hl' => ?_, fun t ht e he l l' hl hl' => ?_⟩
  · obtain ⟨L, hL, eL⟩ := sh_ext hl
    obtain ⟨L', hL', eL'⟩ := sh_ext hl'
    have := hε L L' hL hL'
    simp only [omG, Function.comp_apply, ← eL, ← eL']
    exact this
  · obtain ⟨y, hy⟩ := OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p F W' g' g' _ _ (fun i => e (s' (ga i))) (fun i => e (s' (gb i))) hS' (by
      have h0 := congrArg e hS'.2.1
      rw [map_list_prod, List.map_ofFn, map_one] at h0
      simpa [Function.comp_def] using h0)
    obtain ⟨l0, m0, hl0, hm0, h1⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hS
    have rs : ∀ {l : F → ℤ_[p]}, IsHom p W l → IsHom p W' l := fun hl =>
      ⟨hl.1.mono hle, fun x hx y hy => hl.2 x (hle hx) y (hle hy)⟩
    have e1 := hy l0 m0 (rs hl0) (rs hm0)
    have e2 : om p (fun i => e (s' (ga i))) (fun i => e (s' (gb i))) l0 m0 =
        om p (fun i => s' (ga i)) (fun i => s' (gb i)) l0 m0 := by
      simp only [om, he, sh_hom_conj hl0 ht (hle (s' _).2), sh_hom_conj hm0 ht (hle (s' _).2)]
    rw [e2, hε l0 m0 hl0 hm0, h1, mul_one] at e1
    have hy1 : y = 1 := mul_right_cancel₀ (mul_ne_zero ε.ne_zero (Nat.cast_ne_zero.2 hne))
      (e1.symm.trans (one_mul _).symm)
    obtain ⟨L, hL, eL⟩ := sh_ext hl
    obtain ⟨L', hL', eL'⟩ := sh_ext hl'
    have := hy L L' hL hL'
    rw [hy1] at this
    simp only [omG, Function.comp_apply, ← eL, ← eL']
    exact this

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
