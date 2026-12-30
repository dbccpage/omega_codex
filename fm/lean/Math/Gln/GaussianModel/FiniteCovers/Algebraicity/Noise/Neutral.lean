import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.State
import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Properties
open scoped FiniteCoverTheory.Flags

noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings
variable {G : Type} {W : Ground G} {I : Index} {Ω Ω' : Space I} {A B : FinAb I}

namespace Ground
variable (W) {α : Type} [Finite α] [Nonempty α]

theorem exists_nearNeutralFlag (y : W.Flag α) : ∃ z : W.Flag α, Av.Neutral z ∧ ∀ x : W.Flag α, Av.Neutral x → dist y z ^ 2 ≤ dist y x ^ 2 + 1 := by
  have : Nonempty {z : W.Flag α // Av.Neutral z} := ⟨0, Av.neutral_zero⟩
  obtain ⟨z, h⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ z : {z : W.Flag α // Av.Neutral z}, dist y z.1 ^ 2))
  refine ⟨z, z.2, fun x k => h.le.trans (add_le_add_left ?_ _)⟩
  exact ciInf_le (f := fun z : {z : W.Flag α // Av.Neutral z} => dist y z.1 ^ 2) ⟨0, Set.forall_mem_range.2 fun _ => sq_nonneg _⟩ ⟨x, k⟩

def nearNeutralFlag (y : W.Flag α) : W.Flag α := (W.exists_nearNeutralFlag y).choose

theorem neutral_nearNeutralFlag (y : W.Flag α) : Av.Neutral (W.nearNeutralFlag y) := (W.exists_nearNeutralFlag y).choose_spec.1

theorem neutral_pi {y : ℕ → W.Flag α} (h : ∀ j, Av.Neutral (y j)) (n) : Av.Neutral (L := W.L (Fin n → α)) (W.pi y n) := by
  induction n with
  | zero => exact Av.neutral_zero
  | succ n ih => exact W.neutral_move _ (W.neutral_oplus (h n) ih)

end Ground

namespace Fibre.Flag

def Neutral (Y : (W.generic I).Flag Ω) : Prop := ∃ y : ∀ i, W.Flag (Ω i), Y.RepresentsFlag y ∧ ∀ i, Av.Neutral (y i)

variable {Y Z : (W.generic I).Flag Ω} {Y' : (W.generic I).Flag Ω'}

theorem neutral_zero : (0 : (W.generic I).Flag Ω).Neutral := ⟨_, is_zero, fun _ => Av.neutral_zero⟩

theorem neutral_one (b : I.K) : ((W.generic I).one Ω b).Neutral := ⟨_, is_one b.is_out, fun _ => W.neutral_chart _ isChart_bot⟩

theorem Neutral.add (h : Y.Neutral) (k : Z.Neutral) : (Y + Z).Neutral :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := k; ⟨_, a.add c, fun i => Av.neutral_flag_add (b i) (d i)⟩

theorem Neutral.smul (h : Y.Neutral) (t : I.K) : (t • Y).Neutral := by
  obtain ⟨y, a, b⟩ := h
  refine ⟨_, a.smul t.is_out, fun i => (le_total 0 (t.out i)).elim (Av.neutral_dil · (b i)) fun h => ?_⟩
  rw [dil_nonpos h]
  exact Av.neutral_zero

theorem Neutral.move (h : Y.Neutral) (e : ∀ i, Ω i ≃ Ω' i) : (Y.move e).Neutral :=
  let ⟨_, a, b⟩ := h; ⟨_, a.move e, fun i => W.neutral_move _ (b i)⟩

theorem Neutral.oplus (h : Y.Neutral) (k : Y'.Neutral) : (Y.oplus Y').Neutral :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := k; ⟨_, a.oplus c, fun i => W.neutral_oplus (b i) (d i)⟩

theorem Neutral.left (h : (Y.oplus Y').Neutral) : Y.Neutral := by
  obtain ⟨y, a, b⟩ := h
  exact ⟨_, by simpa only [slice_oplus] using a.slice, fun i => W.neutral_slice (b i)⟩

theorem Neutral.right (h : (Y.oplus Y').Neutral) : Y'.Neutral :=
  .left (Y' := Y) (oplus_comm (Y := Y) (Y' := Y') ▸ h.move (Ω' := Ω'.prod Ω) fun _ => .prodComm _ _)

theorem RepresentsFlag.nearNeutralFlag {y : ∀ i, W.Flag (Ω i)} (h : Y.RepresentsFlag y) (k : Y.Neutral) : Y.RepresentsFlag fun i => W.nearNeutralFlag (y i) := by
  obtain ⟨z, a, b⟩ := k
  refine h.of_near <| (Index.Tiny.add ((h.eq_iff a).1 rfl) (I.tame_const 1).div_U).of_le <| .of_forall fun i => ?_
  have := I.U_pos i
  rw [abs_of_nonneg (by positivity), ← add_div]
  exact div_le_div_of_nonneg_right ((W.exists_nearNeutralFlag (y i)).choose_spec.2 _ (b i)) this.le

end Fibre.Flag

namespace Fibre.State

structure Neutral (Y : (W.generic I).State A) : Prop where
  flag : Y.flag.Neutral

variable {Y Z : (W.generic I).State A} {Y' : (W.generic I).State B}

theorem neutral_bot : (⊥ : (W.generic I).State A).Neutral := ⟨Flag.neutral_zero⟩
theorem neutral_one : (1 : (W.generic I).State A).Neutral := ⟨Flag.neutral_one 1⟩

theorem neutral_of_read {q : ∀ i, Setoid (A i)} (k : ∀ i, IsEquipartitionReading (q i))
    (h : Y.RepresentsState fun i => (W.read (q i) + W.whole (A i) (-1))) : Y.Neutral :=
  ⟨_, h, fun i => Av.neutral_flag_add (W.neutral_chart _ (k i).isChart) (W.neutral_chart _ isChart_bot)⟩

theorem neutral_subgroup (H : ∀ i, AddSubgroup (A i)) : ((W.generic I).subgroup H).Neutral :=
  neutral_of_read (fun i => isReading_leftRel (H i)) (is_subgroup H)

namespace Neutral

theorem add (h : Y.Neutral) (k : Z.Neutral) : (Y + Z).Neutral := ⟨h.1.add k.1⟩
theorem smul (h : Y.Neutral) (t : I.K) : (t • Y).Neutral := ⟨h.1.smul t⟩
theorem prod (h : Y.Neutral) (k : Y'.Neutral) : (Y.prod Y').Neutral := ⟨h.1.oplus k.1⟩

private theorem split (h : Y.Neutral) (f : A.Hom B) (k : Y'.Neutral) : (Y.pull f Y').Neutral ∧ (Y.map f ⊔ Y').Neutral := by
  obtain ⟨y, hy, ny⟩ := h
  obtain ⟨z, hz, nz⟩ := k
  obtain ⟨a, a0, ha⟩ := Y.exists_le_smul_one
  obtain ⟨b, b0, hb⟩ := Y'.exists_le_smul_one
  replace ha := ha.trans (smul_le_smul (le_add_of_nonneg_right b0) le_rfl)
  replace hb := hb.trans (smul_le_smul (le_add_of_nonneg_left a0) le_rfl)
  have e (i) (c : ℝ) := W.neutral_oplus (W.neutral_chart (Ω := A i) (fun _ => c) isChart_bot) (Av.neutral_zero (L := W.L (B i)))
  have n (i) (c : ℝ) : Av.Neutral (L := W.L (A i × B i)) (W.parts c (W.move (gate (f i)) (W.oplus (y i) (z i)))) :=
    Av.neutral_flag_add (Av.neutral_flag_add (W.neutral_move _ (W.neutral_oplus (ny i) (nz i))) (e i _)) (e i _)
  exact ⟨⟨_, is_pull hy hz (a + b).is_out (add_nonneg a0 b0) ha hb f, fun i => W.neutral_slice (n i _)⟩,
    ⟨_, is_push hy hz (a + b).is_out (add_nonneg a0 b0) ha hb f, fun i => W.neutral_slice (W.neutral_move _ (n i _))⟩⟩

theorem pull (h : Y.Neutral) (f : A.Hom B) (k : Y'.Neutral) : (Y.pull f Y').Neutral := (split h f k).1
theorem map (h : Y.Neutral) (f : A.Hom B) : (Y.map f).Neutral := by simpa using (split h f neutral_bot).2
theorem sup (h : Y.Neutral) (k : Z.Neutral) : (Y ⊔ Z).Neutral := by simpa using (split h (.id A) k).2
theorem inf (h : Y.Neutral) (k : Z.Neutral) : (Y ⊓ Z).Neutral := by simpa using h.pull (.id A) k

end Neutral

theorem neutral_pi {n : I.N} {V : I.N → (W.generic I).State A} (h : Internal V) (k : ∀ j < n, (V j).Neutral) :
    (pi n V).Neutral := by
  obtain ⟨y, e⟩ := exists_is h n
  exact ⟨_, is_pi (y := fun i j => W.nearNeutralFlag (y i j)) h fun j lt => Flag.RepresentsFlag.nearNeutralFlag (e j lt) (k j lt).1,
    fun i => W.neutral_pi (fun _ => W.neutral_nearNeutralFlag _) _⟩

end Fibre.State
end FiniteCoverTheory.DivisibilityMarkings
