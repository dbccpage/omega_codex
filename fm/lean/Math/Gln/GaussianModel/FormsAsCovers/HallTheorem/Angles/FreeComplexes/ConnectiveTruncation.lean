import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.MapsFromFree

noncomputable section

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Finset
open scoped ENNReal

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G}
  [GradedRing (Deg ω)] [Height ω] {r : ℕ} {𝔸 : Axes (Deg ω) r} {R : Type} [Ring R] [BigLength R] {a b d : G}
  {X Y Z : 𝔸.Mod R} {j : ℤ}

theorem homology_length_cone {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) (a j) :
    Z.obj.hl a j + hrank f.hom a (j + 1) + hrank f.hom a j = X.obj.hl a (j + 1) + Y.obj.hl a j := by
  obtain ⟨h, k⟩ := FinPart.isTri_iff.1 t
  have u : IsTri g.hom h := isTri_of_mem (Pretriangulated.rot_of_distTriang _ k)
  have v : IsTri h (-f.hom⟦(1 : ℤ)⟧') := isTri_of_mem (Pretriangulated.rot_of_distTriang _ (Pretriangulated.rot_of_distTriang _ k))
  rw [← cohomologyLength_shift₂, cohomologyLength_eq_hrank_add u, cohomologyLength_eq_hrank_add v, cohomologyLength_eq_hrank_add (FinPart.isTri_iff.1 t), hrank_neg, hrank_shift]
  ring

theorem homology_length_cone_le (t : IsExt X Y Z) (a j) : Z.obj.hl a j ≤ Y.obj.hl a j + X.obj.hl a (j + 1) := by
  simpa using cohomologyLength_le_add (FinPart.isExt_iff.1 t).rot a j

theorem cohomologyLength_cone_zero {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) (h : hrank f.hom a 0 = Y.obj.hl a 0) (z : X.obj.hl a 1 = 0) : Z.obj.hl a 0 = 0 :=
  (add_eq_zero.1 (((ENNReal.add_left_inj (cohomologyLength_ne_top₂ Y.2 a 0)).1 (h ▸ homology_length_cone t a 0)).trans z)).1

variable [Cells 𝔸]

structure Harmless (d : G) (f : X ⟶ Y) : Prop where
  inj {F} : IsGood d F → F.r f = F.dim X
  extend {Z : 𝔸.Mod R} : Connective d Z → ∀ g : X ⟶ Z, ∃ k, f ≫ k = g

theorem Harmless.id : Harmless d (𝟙 X) := ⟨fun _ => rfl, by simp⟩

theorem Harmless.comp {f : X ⟶ Y} {g : Y ⟶ Z} (h : Harmless d f) (k : Harmless d g) : Harmless d (f ≫ g) := by
  refine ⟨fun p => (RankFn.comp_inj _ _ (k.inj p)).trans (h.inj p), fun c u => ?_⟩
  obtain ⟨u, rfl⟩ := h.extend c u
  obtain ⟨u, rfl⟩ := k.extend c u
  exact ⟨u, by simp⟩

theorem exists_kill [Split R] (l : d ≤ a + Cells.ρ 𝔸) (l' : a ≤ d) (X : 𝔸.Mod R) (k : ℕ) : ∃ (Y : _) (f : X ⟶ Y), Harmless d f ∧
    (∀ j > 0, j ≤ (k : ℤ) → Y.obj.hl a j = 0) ∧
    ∀ b, a ≤ b + Cells.ρ 𝔸 → ∀ j, Y.obj.hl b j ≤ X.obj.hl b j + if j < k then Fintype.card (Mon ω a b) * X.obj.hl a (j + 1) else 0 := by
  induction k with
  | zero => exact ⟨X, _, .id, by omega, fun _ _ _ => le_self_add⟩
  | succ k ih =>
    obtain ⟨Y, f, h, z, bd⟩ := ih
    obtain ⟨W, c, e, o⟩ := exists_cover a (Y⟦(k + 1 : ℤ)⟧)
    obtain ⟨Z, _, t⟩ := IsTri.cone c
    obtain ⟨u, g, s⟩ := (t.isExt.shift (-(k + 1))).iso₂ (shiftShiftNeg ..)
    have self := le_add_ρ 𝔸 (le_refl a)
    refine ⟨_, f ≫ g, h.comp ⟨fun p => RankFn.inj _ s (p.free a W l l' _ (by omega)), fun c v => s.desc v ?_⟩, fun j p q => ?_, fun b m j => ?_⟩
    · refine (Perp.shift_iff _).2 (fun w => eq_zero_of_hrank w (nonpos_iff_eq_zero.1 ((hrank_le_tgt ..).trans ?_))) _
      rw [cohomologyLength_shift_obj, c a l _ (by omega)]
    · obtain rfl | rfl | q : j = k + 1 ∨ j = k ∨ j < k := by omega
      · rw [cohomologyLength_shift_obj, add_neg_cancel]; exact cohomologyLength_cone_zero t o (cohomologyLength_O_of_ne_zero W self one_ne_zero)
      · have := le_self_add.trans (homology_length_cone t a (-1)).le
        rw [neg_add_cancel, cohomologyLength_O_self, o, e, cohomologyLength_shift_obj Y _ _ (-1), z _ (by omega) (by omega), add_comm _ 0,
          ENNReal.add_le_add_iff_right (cohomologyLength_ne_top₂ (Y⟦_⟧).2 _ _)] at this
        rw [cohomologyLength_shift_obj]; simpa using this
      · have := homology_length_cone_le s.isExt a j
        rwa [cohomologyLength_shift_obj ((O ..).obj _), cohomologyLength_O_of_ne_zero W self (by omega), z j p q.le, add_zero, nonpos_iff_eq_zero] at this
    · grw [homology_length_cone_le s.isExt, cohomologyLength_shift_obj, cohomologyLength_O_eq_ite W m, bd b m]
      obtain rfl | n := eq_or_ne j k
      · have := bd a self (k + 1)
        simp [e, cohomologyLength_shift_obj] at this ⊢; gcongr
      · simp only [show j + 1 + -(k + 1 : ℤ) ≠ 0 by omega, show j < (k + 1 : ℕ) ↔ j < k by omega, ite_false, add_zero, le_rfl]

variable (d) in
def width (Y : 𝔸.Mod R) : ℝ := (Y.obj.hl d 0).toReal + (Y.obj.hl (d + 𝔸.h) (-1)).toReal

variable (𝔸 d) in
theorem exists_connective [LocallyFiniteOrder G] : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] [Split R] (X : 𝔸.Mod R),
    ∃ (Y : _) (f : X ⟶ Y), Harmless d f ∧ Connective d Y ∧ width d Y ≤ C * ‖X‖ := by
  have key (T : Finset G) (h : ∀ a ∈ T, d ≤ a + Cells.ρ 𝔸 ∧ a ≤ d) : ∃ C : G → ℕ, ∀ (R : Type) [Ring R] [BigLength R] [Split R] (X : 𝔸.Mod R),
      ∃ (Y : _) (f : X ⟶ Y), Harmless d f ∧ (∀ b ∈ T, ∀ j > 0, Y.obj.hl b j = 0) ∧ ∀ b, d ≤ b + Cells.ρ 𝔸 → ∀ j, Y.obj.hl b j ≤ C b * esize X.obj := by
    induction T using induction_on_max_value (f := ht ω) with
    | empty =>
      choose C h using 𝔸.exists_tsum_cohomologyLength_le
      exact ⟨C, fun R _ _ _ X => ⟨X, _, .id, by simp, fun b _ j => (ENNReal.le_tsum j).trans (h b R _)⟩⟩
    | insert a T new max ih =>
      rw [forall_mem_insert] at h
      obtain ⟨C, ih⟩ := ih h.2
      refine ⟨fun b => C b + Fintype.card (Mon ω a b) * C a, fun R _ _ _ X => ?_⟩
      obtain ⟨Y, f, p, z, bd⟩ := ih R X
      obtain ⟨N, top⟩ := exists_degrees Y.2 a
      obtain ⟨Z, g, q, z', bd'⟩ := exists_kill h.1.1 h.1.2 Y N
      refine ⟨Z, _, p.comp q, (forall_mem_insert ..).2 ⟨fun j l => (le_or_gt j N).elim (z' j l) fun m => ?_, fun b m j l => ?_⟩, fun b l j => ?_⟩
      · simpa [m.not_gt, top j (m.trans_le (le_abs_self _))] using bd' a (le_add_ρ 𝔸 le_rfl) j
      · have : IsEmpty (Mon ω a b) := ⟨fun e => new (e.2.eq (max b m) ▸ m)⟩
        simpa [z b m j l, Fintype.card_eq_zero] using bd' b (h.1.2.trans (h.2 b m).1) j
      · grw [bd' b (h.1.2.trans l), ite_le_sup, max_eq_left zero_le, bd b l, bd a h.1.1]
        simp [add_mul, mul_assoc]
  obtain ⟨C, h⟩ := key (Icc (d - Cells.ρ 𝔸) d) (by simp)
  refine ⟨C d + C (d + 𝔸.h), fun R _ _ _ X => ?_⟩
  obtain ⟨Y, f, p, z, bd⟩ := h R X
  have k (b) (l : d ≤ b) (j) : (Y.obj.hl b j).toReal ≤ C b * ‖X‖ := by
    simpa [FinPart.norm_def] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ne_of_lt X.2)) (bd b (le_add_ρ 𝔸 l) j)
  refine ⟨Y, f, p, Cells.spread fun b l m => z b (by simp [l, m]), ?_⟩
  rw [Nat.cast_add, add_mul]
  exact add_le_add (k _ le_rfl _) (k _ (le_add_of_nonneg_right Cells.h_nonneg) _)

end FormsAsCovers.Hall.Angles.Free
