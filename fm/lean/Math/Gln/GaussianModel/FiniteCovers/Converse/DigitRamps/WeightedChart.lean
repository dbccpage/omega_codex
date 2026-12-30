import Gln.GaussianModel.FiniteCovers.Converse.DigitRamps.Bits
import Gln.GaussianModel.Foundations.Motives.Boxes.ThinMarks

noncomputable section
namespace FiniteCoverTheory.Converse.RampLaws
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Function Real Filter ProbabilityTheory

variable {s N : ℕ} {α : Type} {L : Lin} [World L] {C : Constants L} {G : Gauss C}

abbrev Axis (s : ℕ) := Fin s ⊕ Fin s

def bit (v : Point s N) (c : Axis s) (l : ℕ) : Bool := (c.elim v.1 v.2).val.testBit l

def Agree (P : Axis s → ℕ → Prop) (v v' : Point s N) : Prop := ∀ c l, P c l → bit v c l = bit v' c l

variable {P : Axis s → ℕ → Prop} {k : Point s N → α}

theorem agree_iff {v v' : Point s N} : Agree P v v' ↔ ∀ p : Axis s × Fin N, P p.1 p.2 → bit v p.1 p.2 = bit v' p.1 p.2 :=
  ⟨fun h _ => h _ _, fun h c l => (lt_or_ge l N).elim (fun p => h (c, ⟨l, p⟩)) fun p => by simp [bit, testBit_val _ p]⟩

variable (s N) in
def toBits : Point s N ≃ (Axis s × Fin N → Bool) := .ofBijective (fun v p => bit v p.1 p.2) <| by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun v v' e => ?_, by simp; ring⟩
  have (c : Axis s) := ZMod.val_injective _ (Nat.eq_of_testBit_eq fun l => (agree_iff (P := fun _ _ => True)).2 (fun p _ => congrFun e p) c l trivial)
  exact Prod.ext (funext fun j => this (.inl j)) (funext fun j => this (.inr j))

theorem ent_bit (p) : ent (toBits s N · p) = 1 :=
  ((uniform_equiv (toBits s N)).ent_eq (· p)).trans ((Lens.apply (A := fun _ => Bool) p).uniform.ent_self.trans (by simp))

def read (P : Axis s → ℕ → Prop) (v : Point s N) := {p : Axis s × Fin N | P p.1 p.2}.domRestrict (toBits s N v)

theorem read_iff {v v' : Point s N} : read P v = read P v' ↔ Agree P v v' := by
  rw [agree_iff, funext_iff, Subtype.forall]; rfl

variable (M : Model G (Point s N)) (c c' : Axis s × Fin N → ℝ)

def chart : L.SubspaceFlag := (M.exists_chart (toBits s N)).choose c

theorem law_chart : (chart M c).law = gaussianReal 0 (∑ p, c p ^ 2).toNNReal := by
  have := ((M.exists_chart (toBits s N)).choose_spec.1 c).2.2
  exact this.trans (by simp only [ent_bit, mul_one])

theorem inside_chart : Inside G (chart M c) :=
  have h := (M.exists_chart (toBits s N)).choose_spec.1 c
  ⟨fun t => ⟨h.1 t, h.2.1 t⟩, Rules.mean_of_law h.2.2⟩

theorem chart_add : chart M (c + c') = chart M c + chart M c' := ((M.exists_chart (toBits s N)).choose_spec.2.1 c c').1

theorem pair_chart : pair (chart M c) (chart M c') = ∑ p, c p * c' p :=
  ((M.exists_chart (toBits s N)).choose_spec.2.1 c c').2.trans (by simp only [ent_bit, mul_one])

theorem chart_smul {t : ℝ} (p : 0 ≤ t) : chart M (t • c) = t • chart M c := (M.exists_chart (toBits s N)).choose_spec.2.2.1 c t p

theorem chart_zero : chart M 0 = 0 := Flag.Additive.zero (chart_add M)

theorem norm_chart : ‖chart M c‖ ^ 2 = ∑ p, c p ^ 2 := by rw [← pair_self, pair_chart]; simp only [sq]

theorem flat_chart : SlidingFunctions.IsFlatCone (.range (chart M)) where
  neutral := by rintro _ ⟨c, rfl⟩ t; exact C.neutral ((inside_chart M c).const t).1
  zero := ⟨0, chart_zero M⟩
  add := by rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩; exact ⟨_, chart_add ..⟩
  smul := by rintro _ t p ⟨c, rfl⟩; exact ⟨_, chart_smul M c p⟩
  pair_add := by rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩; simp only [← chart_add, pair_chart, Pi.add_apply, add_mul, Finset.sum_add_distrib]

def weightedFlag₂ (w : Axis s → ℕ → ℕ) : L.SubspaceFlag := chart M fun p => w p.1 p.2

theorem weightedFlag_add (w w') : weightedFlag₂ M (w + w') = weightedFlag₂ M w + weightedFlag₂ M w' := by simp only [weightedFlag₂, ← chart_add]; congr; ext; simp

theorem weightedFlag_zero : weightedFlag₂ M 0 = 0 := by rw [weightedFlag₂, ← chart_zero M]; congr; ext; simp

theorem flag_eq_ramp_indicator [∀ c l, Decidable (P c l)] (e : ∀ v v', k v = k v' ↔ Agree P v v') : M.flag k = weightedFlag₂ M fun c l => if P c l then 1 else 0 := by
  refine (M.flag_congr fun _ _ => (e ..).trans read_iff.symm).trans (((M.exists_chart (toBits s N)).choose_spec.2.2.2 _).1.symm.trans ?_)
  exact congrArg (chart M) (funext fun p => by simp [Set.indicator_apply])

def Keeps (γ : Point s N → Point s N) (w : Axis s → ℕ → ℕ) : Prop :=
  ∀ c, ∀ l < N, 0 < w c l → ∀ v v', Agree (w c l ≤ w · ·) v v' → bit (γ v) c l = bit (γ v') c l

variable {w : Axis s → ℕ → ℕ} {γ : Equiv.Perm (Point s N)}

theorem Keeps.gate (h : Keeps γ w) : M.gate γ • weightedFlag₂ M w = weightedFlag₂ M w := by
  suffices ∀ n, M.gate γ • weightedFlag₂ M (fun c l => min (w c l) n) = weightedFlag₂ M fun c l => min (w c l) n by
    obtain ⟨n, l⟩ := Finite.exists_le fun p : Axis s × Fin N => w p.1 p.2
    simpa only [weightedFlag₂, min_eq_left (l _)] using this n
  intro n
  induction n with
  | zero => simp [show weightedFlag₂ M (fun _ _ => 0) = 0 from weightedFlag_zero M]
  | succ n ih =>
    have : (fun c l => min (w c l) (n + 1)) = (fun c l => min (w c l) n) + fun c l => if n < w c l then 1 else 0 := by ext; simp; grind
    rw [this, weightedFlag_add, aut_add, ih, ← flag_eq_ramp_indicator M fun _ _ => read_iff]; congr 1
    have f : (fun v => read (n < w · ·) (γ v)).FactorsThrough (read (n < w · ·)) := fun v v' e => read_iff.2 <| agree_iff.2 fun p l =>
      h _ _ p.2.2 (by omega) _ _ fun _ _ m => read_iff.1 e _ _ (l.trans_le m)
    have := M.d2_flag_of_factors f
    rw [given_of_factors f, (uniform_equiv γ).ent_eq, sub_self, sqrt_zero, d2_eq_zero] at this
    nth_rw 1 [← this]; simp [M.gate_smul_flag_eq_flag_comp_symm]

def lower (w : Axis s → ℕ → ℕ) (a : Axis s) (d : ℕ) (c : Axis s) (l : ℕ) : ℕ := w c l - if c = a then d else 0

theorem serves_ramp_lower_of_gate {a e₂ e Λ δ} (h : ∀ d ≤ 1, Keeps γ (lower w a d)) (k : Point s N → α) (few : √(ent k) ≤ δ)
    (along : ∀ v v', Agree (fun c l => c = a → w c l = 0) v v' → k v = k v' → ∃ l : ℤ, |(l : ℝ)| ≤ Λ ∧
      ∀ j, (γ v).1 j - (γ v').1 j = l * (e₂ j : ℤ_[2]).toZModPow N ∧
        ∃ w : ℤ, |(((γ v).2 j).val - ((γ v').2 j).val - l * e j - w * 2 ^ N : ℝ)| ≤ 4 + ‖(e : Fin s → ℝ)‖) :
    Serves M (weightedFlag₂ M w) (weightedFlag₂ M (lower w a 1)) δ e₂ e Λ := by
  let r := read (N := N) fun c l => c = a → w c l = 0
  have E : weightedFlag₂ M w + M.neg r = weightedFlag₂ M (lower w a 1) := by
    have : chart M _ = M.neg r := ((M.exists_chart (toBits s N)).choose_spec.2.2.2 _).2
    rw [← this, weightedFlag₂, ← chart_add]; refine congrArg (chart M) (funext fun ⟨c, l⟩ => ?_)
    by_cases e : c = a
    · subst e; rcases q : w c l with _ | n <;> simp [lower, q]
    · simp [lower, e]
  replace E := congrArg (M.gate γ • ·) E
  have : lower w a 0 = w := by ext; simp [lower]
  simp only [aut_add, (h 1 le_rfl).gate, (this ▸ h 0 (by simp)).gate, M.gate_smul_neg] at E
  obtain ⟨K, hK⟩ : ∃ K : Point s N → ℕ, ∀ v v', K v = K v' ↔ (k (γ.symm v), r (γ.symm v)) = (k (γ.symm v'), r (γ.symm v')) := by
    obtain ⟨f, i⟩ := exists_injective_nat (Quotient (.ker fun v => (k (γ.symm v), r (γ.symm v))))
    exact ⟨fun v => f ⟦v⟧, fun _ _ => i.eq_iff.trans Quotient.eq⟩
  refine ⟨K, fun v v' q => ?_, ?_⟩
  · obtain ⟨p, q⟩ := Prod.mk.inj ((hK ..).1 q)
    simpa only [γ.apply_symm_apply] using along _ _ (read_iff.1 q) p
  · grw [← E, add_comm (weightedFlag₂ M w), add_comm (weightedFlag₂ M w), Flag.d2_add_le, M.neg_congr hK, M.d2_neg, d2_comm, M.d2_flag_pair_right, given_le_ent,
      (uniform_equiv γ.symm).ent_eq, few]

theorem pair_support_le (e : ∀ v v', k v = k v' ↔ Agree (0 < w · ·) v v') (Q : L.SubspaceFlag) :
    pair Q (M.flag k) ≤ ∑ a, (pair Q (weightedFlag₂ M w) - pair Q (weightedFlag₂ M (lower w a 1))) := by
  have S : ∑ a, pair Q (weightedFlag₂ M (lower w a 1)) ≤ pair Q (weightedFlag₂ M (∑ a, lower w a 1)) := by
    induction (Finset.univ : Finset (Axis s)) using Finset.cons_induction with
    | empty => simp [weightedFlag_zero]
    | cons a S n h => grw [Finset.sum_cons, Finset.sum_cons, weightedFlag_add, ← le_pair_add_right, h]
  have : M.flag k + weightedFlag₂ M (∑ a, lower w a 1) = (Fintype.card (Axis s) : ℝ) • weightedFlag₂ M w := by
    rw [flag_eq_ramp_indicator M e, ← weightedFlag_add, weightedFlag₂, weightedFlag₂, ← chart_smul _ _ (by positivity)]; congr; ext ⟨c, l⟩
    rcases (w c l).eq_zero_or_pos with q | q
    · simp [lower, q]
    have (a : Axis s) : (lower w a 1 c l : ℝ) = w c l - if c = a then 1 else 0 := by rw [lower]; split_ifs <;> simp [q]
    simp [this, q, -Fintype.sum_sum_type]
  grw [Finset.sum_sub_distrib, le_sub_iff_add_le, S, le_pair_add_right, this, pair_smul_right _ _ (by positivity)]; simp

variable (s G) in
theorem isRamp : ∀ᶠ N in atTop, ∀ (M : Model G (Point s N)) (w : Axis s → ℕ → ℕ) {α : Type} (k : Point s N → α), (∀ c, ∀ l < N, w c l ≤ 2 * N) →
    (∀ v v', k v = k v' ↔ Agree (0 < w · ·) v v') → IsDigitRamp M k (weightedFlag₂ M w) fun a => weightedFlag₂ M (lower w a 1) := by
  filter_upwards [eventually_ge_atTop (8 * s), ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Boxes.gauss4]
    with N big four M w α k l e
  have H (w' : Axis s → ℕ → ℕ) (m : w' ≤ w) : ‖weightedFlag₂ M w'‖ ≤ N ^ 2 ∧ (weightedFlag₂ M w').MomentLE (N ^ 10) := by
    have : ∑ p : Axis s × Fin N, (w' p.1 p.2 : ℝ) ^ 2 ≤ (N ^ 2) ^ 2 := by
      norm_cast
      calc _ ≤ ∑ _ : Axis s × Fin N, (2 * N) ^ 2 := by gcongr with p; exact (m _ _).trans (l _ _ p.2.2)
        _ = 8 * s * N ^ 3 := by simp; ring
        _ ≤ _ := by grw [big]; linarith
    refine ⟨le_of_sq_le_sq ((norm_chart ..).trans_le this) (by positivity), ?_⟩
    rw [MomentLE, weightedFlag₂, law_chart, Boxes.lintegral_gauss4, coe_toNNReal _ (by positivity)]; gcongr
    have g : Boxes.gauss4 ≤ (N : ℝ) ^ 2 := four
    grw [g, this]; linarith
  have H' a := H (lower w a 1) fun _ _ => Nat.sub_le ..
  exact ⟨inside_chart .., fun _ => inside_chart .., (H w le_rfl).1, fun a => (H' a).1, (H w le_rfl).2, fun a => (H' a).2, pair_support_le M e⟩

def Falls (N : ℕ) (w : Axis s → ℕ → ℕ) : Prop := ∀ j j', ∀ l < N, ∀ l' < l, w (.inl j) l ≤ w (.inl j') l'

theorem Falls.low (f : Falls N w) {j l} (p : l < N) {v v' : Point s N} (h : Agree (w (.inl j) l ≤ w · ·) v v') (i) :
    (v.1 i).val % 2 ^ l = (v'.1 i).val % 2 ^ l := mod_iff.2 fun m q => h (.inl i) m (f _ _ _ p _ q)

theorem Falls.bit_eq (f : Falls N w) {j l} (p : l < N) {v v' u u' : Point s N} (h : Agree (w (.inl j) l ≤ w · ·) v v')
    (d : 2 ^ (l + 1) ∣ u.1 j - u'.1 j - (v.1 j - v'.1 j)) : bit u (.inl j) l = bit u' (.inl j) l := by
  refine mod_iff.1 ((dvd_iff p).1 ((dvd_sub_left ((dvd_iff p).2 (mod_iff.2 fun m q => h (.inl j) m ?_))).1 d)) l l.lt_succ_self
  rcases Nat.lt_succ_iff_lt_or_eq.1 q with q | rfl; exacts [f _ _ _ p _ q, le_rfl]

end FiniteCoverTheory.Converse.RampLaws
