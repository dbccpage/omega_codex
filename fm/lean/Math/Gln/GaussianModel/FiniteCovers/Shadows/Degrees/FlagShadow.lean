import Gln.GaussianModel.FiniteCovers.Shadows.Notation
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Main

namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Set Filter Topology
variable {L : Lin} [World L] {Ω : SubField L} {A B z : L.SubspaceFlag} {a b c : ℝ}

theorem Raise.exists_bounded (A : L.SubspaceFlag) : ∃ z : ℕ → L.SubspaceFlag, Converges z atTop A ∧ ∀ n, (z n).IsFinite ∧ (∃ a b, a ≤ b ∧ (z n).LawSupportedIn (Icc a b)) ∧
    (z n).height ≤ A.height ∧ ∀ P : Class L, A.In (P ·) → (z n).In (P ·) := by
  choose z f d _ h m using fun n : ℕ => exists_isFinite A (Nat.one_div_pos_of_nat (n := n))
  refine ⟨z, .of_le tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall d), fun n => ⟨f n, ?_, h n, fun P => m n _ (isLat_class P)⟩⟩
  obtain ⟨a, p⟩ := (f n).exists_top
  obtain ⟨b, q⟩ := (f n).exists_bot
  exact ⟨a, a ⊔ b, le_sup_left, lawSupportedIn_Icc_iff.2 ⟨p, fun t l => bot_unique (((z n).step_le (le_sup_right.trans l.le)).trans q.le)⟩⟩

theorem Raise.d2_shadow_le {E E' : L.SubspaceFlag} (h : IsShadow (Ω ·) A.meanOn E) (k : IsShadow (Ω ·) B.meanOn E') : d2 E E' ≤ d2 A B := by
  have i := k.nearest h.mem
  rw [d2_comm E'] at i
  by_contra! n
  linarith [h.nearest k.mem, d2_cross_le A B E E', mul_lt_mul_of_pos_right n ((d2_nonneg ..).trans_lt n)]

variable (Ω A) in
theorem isShadow_shade : IsShadow (Ω ·) A.meanOn (shade Ω A) := by
  obtain ⟨z, t, k⟩ := Raise.exists_bounded A
  have s (n) : IsShadow (Ω ·) (z n).meanOn (shade Ω (z n)) :=
    let ⟨_, _, _, s⟩ := (k n).2.1; (supermodular_meanOn s).isShadowOf (isLat_class Ω.toClass) (Ω.closed _)
  obtain ⟨E, e⟩ := exists_converges (y := fun n => shade Ω (z n)) fun ε p =>
    (Metric.cauchySeq_iff'.1 t.sq.cauchySeq ε p).imp fun N h n l => (Raise.d2_shadow_le (s n) (s N)).trans_lt (h n l)
  have mem : E.In (Ω ·) := e.isIn (Ω.closed _) (.of_forall fun n => (s n).mem)
  have le {X} (x : Ω X) : A.meanOn X ≤ E.meanOn X := by
    simpa using le_of_tendsto_of_tendsto' (t.pair (.const (ind X))) (e.pair (.const (ind X))) fun n => by simpa using (s n).le x
  have mean : E.mean = A.mean := tendsto_nhds_unique (e.mean.congr fun n => (s n).mean_eq) t.mean
  have eq : pair A E = pair E E := tendsto_nhds_unique (t.pair e) ((e.pair e).congr fun n => by rw [(s n).pair_self, pair_self])
  have c (y : L.SubspaceFlag) : Continuous y.meanOn := continuous_iff_continuousAt.2 fun X => by
    have : Converges ind (𝓝 X) (ind X) := by
      simp only [Converges, d2_ind]; exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    simpa [ContinuousAt] using (Converges.const y).pair this
  have : IsShadow (Ω ·) A.meanOn E := ⟨mem, le, in_of_ae E (isClosed_eq (c A) (c E))
    (((integrates_pair A E).ae_eq (integrates_pair E E) (fun t => by simpa [mean] using le (mem t)) eq.ge).mono (by simp [mean])), by simpa using mean⟩
  rwa [shade, this.shadowOf_eq]

theorem shade_mem : (shade Ω A).In (Ω ·) := (isShadow_shade Ω A).mem

@[simp] theorem mean_shade : (shade Ω A).mean = A.mean := (isShadow_shade Ω A).mean_eq

theorem pair_le_shade (h : z.In (Ω ·)) : pair A z ≤ pair (shade Ω A) z := (isShadow_shade Ω A).pair_le h

theorem norm_shade_le : ‖shade Ω A‖ ≤ ‖A‖ :=
  le_of_sq_le_sq (by linarith [(isShadow_shade Ω A).pair_self, d2_sq A (shade Ω A), sq_nonneg (d2 A (shade Ω A))]) (Real.sqrt_nonneg _)

theorem d2_shade_le : d2 (shade Ω A) (shade Ω B) ≤ d2 A B := Raise.d2_shadow_le (isShadow_shade Ω A) (isShadow_shade Ω B)

theorem d2_self_shade_le (h : z.In (Ω ·)) : d2 A (shade Ω A) ≤ d2 A z :=
  le_of_sq_le_sq (by linarith [(isShadow_shade Ω A).nearest h, sq_nonneg (d2 (shade Ω A) z)]) (d2_nonneg ..)

theorem shade_eq_self (h : A.In (Ω ·)) : shade Ω A = A := IsShadow.shadowOf_eq ⟨h, fun _ => le_rfl, fun _ => rfl, by simp⟩

theorem shade_lawSupportedIn_Icc (h : A.LawSupportedIn (Icc a b)) : (shade Ω A).LawSupportedIn (Icc a b) :=
  (isShadow_shade Ω A).lawSupportedIn_of_supermodular (isLat_class Ω.toClass) (supermodular_meanOn h)

theorem shade_mono (h : A ≤ B) : shade Ω A ≤ shade Ω B := fun t =>
  ge_of_tendsto ((shade Ω B).tendsto_lt t) <| eventually_nhdsWithin_of_forall fun s l =>
    inf_eq_left.1 <| eq_of_le_of_rk_le inf_le_left <| le_of_mul_le_mul_left (a := t - s) (by
      linarith [(isShadow_shade Ω A).max t (Ω.toClass.inf (shade_mem (A := A) t) (shade_mem (A := B) s)),
        (isShadow_shade Ω B).max s (Ω.toClass.sup (shade_mem (A := A) t) (shade_mem (A := B) s)),
        Shadow.meanOn_sub_mono h (inf_le_left (a := shade Ω A t) (b := shade Ω B s)), Shadow.meanOn_add_le B (shade Ω A t) (shade Ω B s),
        congrArg (s * ·) (rk_sup_add_inf (shade Ω A t) (shade Ω B s))]) (sub_pos.2 l)

theorem shade_shift (c : ℝ) : shade Ω (A.shift c) = (shade Ω A).shift c := ((isShadow_shade Ω A).flag_shift c).shadowOf_eq

theorem shade_smul (h : 0 ≤ c) : shade Ω (c • A) = c • shade Ω A := ((isShadow_shade Ω A).flag_smul (isLat_class Ω.toClass) h).shadowOf_eq

variable (Ω) in
theorem Raise.converges_shade {z : ℕ → L.SubspaceFlag} (t : Converges z atTop A) : Converges (fun n => shade Ω (z n)) atTop (shade Ω A) :=
  .of_le t (.of_forall fun _ => d2_shade_le)

end FiniteCoverTheory.Shadows
