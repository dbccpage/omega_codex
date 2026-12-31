import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic

open Filter Topology Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype
namespace Scale
variable {s : Scale} {f g e : ℕ → ℝ} {a b : ℝ}

theorem r_pos (s : Scale) (j) : 0 < s.r j := one_pos.trans_le (s.r_ge j)
theorem w_pos (s : Scale) (j) : 0 < s.w j := one_pos.trans_le (s.w_ge j)
theorem et_pos (s : Scale) (j) : 0 < s.et j := one_pos.trans_le (s.et_ge j)
theorem rw_pos (s : Scale) (j) : 0 < s.r j * s.w j := mul_pos (s.r_pos j) (s.w_pos j)
theorem NormalizedTendsto.add (h : s.NormalizedTendsto f a) (h' : s.NormalizedTendsto g b) : s.NormalizedTendsto (fun j => f j + g j) (a + b) := by
  simpa only [NormalizedTendsto, add_div] using Tendsto.add h h'
theorem NormalizedTendsto.sub (h : s.NormalizedTendsto f a) (h' : s.NormalizedTendsto g b) : s.NormalizedTendsto (fun j => f j - g j) (a - b) := by
  simpa only [NormalizedTendsto, sub_div] using Tendsto.sub h h'
theorem NormalizedTendsto.mul (h : s.NormalizedTendsto f a) (c : ℝ) : s.NormalizedTendsto (fun j => c * f j) (c * a) := by
  simpa only [NormalizedTendsto, mul_div_assoc] using Tendsto.const_mul c h
theorem NormalizedTendsto.mul₀ (h : s.NormalizedTendsto f 0) (c : ℝ) : s.NormalizedTendsto (fun j => c * f j) 0 := by simpa using h.mul c
theorem NormalizedTendsto.add₀ (h : s.NormalizedTendsto f 0) (h' : s.NormalizedTendsto g 0) : s.NormalizedTendsto (fun j => f j + g j) 0 := by simpa using h.add h'
theorem NormalizedTendsto.unique (h : s.NormalizedTendsto f a) (h' : s.NormalizedTendsto f b) : a = b := tendsto_nhds_unique h h'
theorem NormalizedTendsto.congr (h : s.NormalizedTendsto f a) (h' : ∀ᶠ j in (s.U : Filter ℕ), f j = g j) : s.NormalizedTendsto g a :=
  Tendsto.congr' (h'.mono fun j hj => by simp only [hj]) h
theorem to_of_tendsto (h : Tendsto f s.U (𝓝 a)) : s.NormalizedTendsto (fun j => s.r j * s.w j * f j) a :=
  h.congr fun j => (mul_div_cancel_left₀ _ (s.rw_pos j).ne').symm
theorem to_const (s : Scale) (c : ℝ) : s.NormalizedTendsto (fun j => c * (s.r j * s.w j)) c :=
  (to_of_tendsto (s := s) (f := fun _ => c) tendsto_const_nhds).congr (.of_forall fun _ => mul_comm _ _)
theorem to_zero (s : Scale) : s.NormalizedTendsto (fun _ => 0) 0 := by simpa using s.to_const 0
theorem NormalizedTendsto.le' (h : s.NormalizedTendsto f a) (h' : s.NormalizedTendsto g b) (l : ∀ᶠ j in (s.U : Filter ℕ), f j ≤ g j) : a ≤ b :=
  le_of_tendsto_of_tendsto h h' (l.mono fun j hj => div_le_div_of_nonneg_right hj (s.rw_pos j).le)
theorem NormalizedTendsto.le (h : s.NormalizedTendsto f a) (h' : s.NormalizedTendsto g b) (he : s.NormalizedTendsto e 0) (l : ∀ᶠ j in (s.U : Filter ℕ), f j ≤ g j + e j) :
    a ≤ b := by simpa using h.le' (h'.add he) l
theorem NormalizedTendsto.squeeze (he : s.NormalizedTendsto e 0) (l : ∀ᶠ j in (s.U : Filter ℕ), |f j| ≤ e j) : s.NormalizedTendsto f 0 :=
  squeeze_zero_norm' (l.mono fun j hj => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (s.rw_pos j)]
    exact div_le_div_of_nonneg_right hj (s.rw_pos j).le) he
theorem NormalizedTendsto.of_near (h : s.NormalizedTendsto g b) (he : s.NormalizedTendsto e 0) (l : ∀ᶠ j in (s.U : Filter ℕ), |f j - g j| ≤ e j) : s.NormalizedTendsto f b := by
  simpa using (he.squeeze l).add h
theorem NormalizedTendsto.eventually_le (h : s.NormalizedTendsto f a) (l : a < b) : ∀ᶠ j in (s.U : Filter ℕ), f j ≤ b * (s.r j * s.w j) :=
  (Tendsto.eventually_lt_const l h).mono fun j hj => ((div_lt_iff₀ (s.rw_pos j)).1 hj).le

def HasNegligibleMargin (s : Scale) (n : ℕ → ℕ) : Prop := s.NormalizedTendsto (fun j => er (s.et j) (n j)) 0
variable {n n' : ℕ → ℕ}
theorem errorTerm_mono_right {h : ℝ} (h0 : 0 ≤ h) {m m' : ℕ} (l : m ≤ m') : er h m ≤ er h m' :=
  add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast l) h0) (mu_mono l)
theorem HasNegligibleMargin.of_le (h : s.HasNegligibleMargin n') (l : ∀ᶠ j in (s.U : Filter ℕ), n j ≤ n' j) : s.HasNegligibleMargin n :=
  NormalizedTendsto.squeeze h (l.mono fun j hj => by
    rw [abs_of_nonneg (errorTerm_nonneg (s.et_pos j).le _)]; exact errorTerm_mono_right (s.et_pos j).le hj)
theorem HasNegligibleMargin.add (h : s.HasNegligibleMargin n) (h' : s.HasNegligibleMargin n') : s.HasNegligibleMargin fun j => n j + n' j :=
  NormalizedTendsto.squeeze ((NormalizedTendsto.add₀ h h').mul₀ 4) (.of_forall fun j => by
    rw [abs_of_nonneg (errorTerm_nonneg (s.et_pos j).le _)]
    have := mu_add_le (n j) (n' j)
    have h1 : 0 ≤ s.et j * n j := mul_nonneg (s.et_pos j).le (Nat.cast_nonneg _)
    have h2 : 0 ≤ s.et j * n' j := mul_nonneg (s.et_pos j).le (Nat.cast_nonneg _)
    simp only [er]; push_cast; linarith)
theorem HasNegligibleMargin.er (h : s.HasNegligibleMargin n) {C : ℝ} (hC : 0 ≤ C) (K : ℝ) : s.NormalizedTendsto (fun j => K * er (C * s.et j) (n j)) 0 :=
  NormalizedTendsto.mul₀ (NormalizedTendsto.squeeze (NormalizedTendsto.mul₀ h (C + 1)) (.of_forall fun j => by
    rw [abs_of_nonneg (errorTerm_nonneg (mul_nonneg hC (s.et_pos j).le) _)]
    have h1 : 0 ≤ s.et j * n j := mul_nonneg (s.et_pos j).le (Nat.cast_nonneg _)
    have := mul_nonneg hC (mu_nonneg (n j))
    simp only [HeightLimitLattices.er]; nlinarith)) K
theorem HasNegligibleMargin.mu (h : s.HasNegligibleMargin n) (K : ℝ) : s.NormalizedTendsto (fun j => K * mu (n j)) 0 := by
  simpa [HeightLimitLattices.er] using h.er le_rfl K
theorem HasNegligibleMargin.of_bdd {C : ℝ} (h : ∀ᶠ j in (s.U : Filter ℕ), (n j : ℝ) ≤ C * s.w j) : s.HasNegligibleMargin n := by
  have h0 := (to_of_tendsto s.small).mul₀ (|C| * (1 + |C|))
  refine h0.squeeze (h.mono fun j hj => ?_)
  rw [abs_of_nonneg (errorTerm_nonneg (s.et_pos j).le _)]
  have hw := s.w_pos j
  have hr := (s.r_pos j).ne'
  have he := s.et_ge j
  have hC := abs_nonneg C
  have h1 : (n j : ℝ) ≤ |C| * s.w j := hj.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hw.le)
  have hl : 0 ≤ Real.log (2 * s.w j + 2) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 * n j + 2) ≤ |C| + Real.log (2 * s.w j + 2) := by
    have : Real.log (|C| + 1) ≤ |C| := by linarith [Real.log_le_sub_one_of_pos (show 0 < |C| + 1 by linarith)]
    refine le_trans ?_ (add_le_add_left this _)
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h3 : s.et j + Real.log (2 * n j + 2) ≤ (1 + |C|) * (s.et j + Real.log (2 * s.w j + 2)) := by nlinarith
  have h4 := mul_le_mul h1 h3 (by linarith [log_nonneg' (n j)]) (by positivity)
  calc HeightLimitLattices.er (s.et j) (n j) = n j * (s.et j + Real.log (2 * n j + 2)) := by simp only [HeightLimitLattices.er, HeightLimitLattices.mu]; ring
    _ ≤ _ := h4
    _ = _ := by field_simp
theorem Amb.sm (k : s.Amb) : s.HasNegligibleMargin fun j => card (k.k j) := k.bdd.elim fun _ => HasNegligibleMargin.of_bdd

variable {A : Arith} {k k' k'' : s.Amb} {X Y Z : Seq A k}
theorem Adm.ok (h : Adm X) : ∀ᶠ j in (s.U : Filter ℕ), (X j).IsAdmissibleObject := h.1
theorem Adm.sm (h : Adm X) : s.HasNegligibleMargin fun j => (X j).n := h.2
theorem Adm.congr (h : Adm X) (e : ∀ᶠ j in (s.U : Filter ℕ), X j = Y j) : Adm Y :=
  ⟨(h.1.and e).mono fun _ c => c.2 ▸ c.1, NormalizedTendsto.congr h.2 (e.mono fun _ c => by rw [c])⟩
theorem Adm.add (M : MorLaws A) (h : Adm X) (h' : Adm Y) : Adm fun j => (X j).add (Y j) :=
  ⟨(h.1.and h'.1).mono fun _ c => M.ok_add c.1 c.2,
    (h.sm.add h'.sm).of_le (.of_forall fun _ => (card_sum).le)⟩
theorem Adm.meet (M : MorLaws A) (h : Adm X) (h' : Adm Y) : Adm fun j => (X j).meet (s.r j) (Y j) :=
  ⟨(h.1.and h'.1).mono fun _ c => M.admissible_meet _ c.1 c.2,
    (h.sm.add h'.sm).of_le (.of_forall fun _ => (card_sum).le)⟩
theorem Adm.plain (M : MorLaws A) {S : ∀ j, A.M.Sub (k.k j)} (h : ∀ᶠ j in (s.U : Filter ℕ), A.Word (S j)) :
    Adm (k := k) fun j => Obj.plain (S j) := ⟨h.mono fun _ c => M.admissible_plain c, k.sm⟩
theorem Adm.top (M : MorLaws A) (k : s.Amb) : Adm (k := k) fun j => Obj.top A (k.k j) :=
  Adm.plain M (.of_forall fun _ => Arith.word_top)
theorem Adm.bot (M : MorLaws A) (k : s.Amb) : Adm (k := k) fun j => Obj.bot A (k.k j) :=
  ⟨.of_forall fun _ => M.ok_bot _, k.sm.of_le (.of_forall fun _ => (card_empty).le.trans (Nat.zero_le _))⟩
theorem Adm.map (M : MorLaws A) (h : Adm X) (t : AmbientOperator k' k) : Adm (k := k') fun j => (X j).map (t j) :=
  ⟨h.1.mono fun _ c => M.ok_map _ c, h.2⟩
theorem Adm.comap (M : MorLaws A) (h : Adm X) (t : AmbientOperator k k') : Adm (k := k') fun j => (X j).comap (s.r j) (t j) :=
  ⟨h.1.mono fun _ c => M.admissible_comap _ _ c, (h.sm.add k'.sm).of_le (.of_forall fun _ => (card_sum).le)⟩
theorem Adm.on (h : Adm X) {S : ∀ j, A.M.Sub (X j).ι} (hS : ∀ᶠ j in (s.U : Filter ℕ), A.Word (S j)) :
    Adm (k := k) fun j => (X j).on (S j) := ⟨(h.1.and hS).mono fun _ c => ⟨c.2, c.1.pos, c.1.le⟩, h.2⟩
theorem Adm.admissible_relabel (h : Adm X) (g : ℕ → GG Name) : Adm (k := k) fun j => (X j).ren (g j) :=
  h.on (h.1.mono fun _ c => Arith.word_act _ c.word)

theorem Mor.of (M : MorLaws A) (h : Adm X) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) {η : ℕ → ℝ}
    (hη : ∀ j, η j ≤ C * s.et j + c) (m : ∀ᶠ j in (s.U : Filter ℕ), Obj.Mor (s.r j) (η j) (X j) (Y j)) : Mor X Y :=
  ⟨C + c, by positivity, (h.1.and m).mono fun j c' => M.mono c'.1 (by nlinarith [hη j, s.et_ge j]) c'.2⟩
theorem Mor.const (M : MorLaws A) (h : Adm X) {c : ℝ} (hc : 0 ≤ c)
    (m : ∀ᶠ j in (s.U : Filter ℕ), Obj.Mor (s.r j) c (X j) (Y j)) : Mor X Y :=
  Mor.of M h le_rfl hc (fun _ => by simp) m
theorem Mor.refl (M : MorLaws A) (h : Adm X) : Mor X X := Mor.const M h le_rfl (h.1.mono fun _ => M.refl _)
theorem Mor.of_eq (M : MorLaws A) (h : Adm X) (e : ∀ᶠ j in (s.U : Filter ℕ), X j = Y j) : Mor X Y :=
  Mor.const M h le_rfl ((h.1.and e).mono fun _ c => c.2 ▸ M.refl _ c.1)
theorem Mor.trans (M : MorLaws A) (h : Adm X) : Mor X Y → Mor Y Z → Mor X Z
  | ⟨C, hC, m⟩, ⟨C', hC', m'⟩ => Mor.of M h (add_nonneg hC hC') zero_le_one (fun _ => by rw [add_mul])
    ((h.1.and (m.and m')).mono fun j c =>
      M.trans c.1 (mul_nonneg hC (s.et_pos j).le) (mul_nonneg hC' (s.et_pos j).le) c.2.1 c.2.2)
theorem Mor.inl (M : MorLaws A) (h : Adm X) (Y : Seq A k) : Mor X fun j => (X j).add (Y j) :=
  Mor.const M h zero_le_one (h.1.mono fun _ => M.inl _)
theorem Mor.inr (M : MorLaws A) (X : Seq A k) (h : Adm Y) : Mor Y fun j => (X j).add (Y j) :=
  Mor.const M h zero_le_one (h.1.mono fun _ => M.inr _)
theorem Mor.sup (M : MorLaws A) (h : Adm X) (h' : Adm Y) (h'' : Adm Z) :
    Mor X Z → Mor Y Z → Mor (fun j => (X j).add (Y j)) Z
  | ⟨C, hC, m⟩, ⟨C', hC', m'⟩ => ⟨C + C', add_nonneg hC hC', by
    filter_upwards [h.1, h'.1, h''.1, m, m'] with j a b c d e
    exact M.sup c (M.mono a (by nlinarith [s.et_pos j]) d) (M.mono b (by nlinarith [s.et_pos j]) e)⟩
theorem Mor.fst (M : MorLaws A) (h : Adm X) (h' : Adm Y) : Mor (fun j => (X j).meet (s.r j) (Y j)) X :=
  Mor.const M (h.meet M h') le_rfl ((h.1.and h'.1).mono fun _ c => M.fst _ c.1 c.2)
theorem Mor.snd (M : MorLaws A) (h : Adm X) (h' : Adm Y) : Mor (fun j => (X j).meet (s.r j) (Y j)) Y :=
  Mor.const M (h.meet M h') le_rfl ((h.1.and h'.1).mono fun _ c => M.snd _ c.1 c.2)
theorem Mor.inf (M : MorLaws A) (h : Adm Z) : Mor Z X → Mor Z Y → Mor Z fun j => (X j).meet (s.r j) (Y j)
  | ⟨C, hC, m⟩, ⟨C', hC', m'⟩ => Mor.of M h (add_nonneg hC hC') zero_le_one (fun _ => le_rfl) (by
    filter_upwards [h.1, m, m'] with j a d e
    exact M.inf a (M.mono a (by nlinarith [s.et_pos j]) d) (M.mono a (by nlinarith [s.et_pos j]) e))
theorem Mor.top (M : MorLaws A) (h : Adm X) : Mor X fun j => Obj.top A (k.k j) :=
  Mor.const M h zero_le_one (h.1.mono fun _ => M.top _)
theorem Mor.bot (M : MorLaws A) (X : Seq A k) : Mor (fun j => Obj.bot A (k.k j)) X :=
  Mor.const M (Adm.bot M k) le_rfl (.of_forall fun _ => M.bot _ _)

variable {dg : Degree A} {C : ℝ}
def limitLength (dg : Degree A) (X : Seq A k) : ℝ := ulim s.U fun j => (X j).len dg (s.r j) / (s.r j * s.w j)
theorem len_top (Ln : LenLaws dg C) (κ) [Fintype κ] {r : ℝ} (hr : 0 ≤ r) :
    |(Obj.top A κ).len dg r - r * card κ| ≤ C * mu (card κ) := by
  simpa [length_top_eq, A.mass, Obj.top] using Ln.plain (⊤ : A.M.Sub κ) hr Arith.word_top
theorem Adm.tendsto_sequenceLength (M : MorLaws A) (Ln : LenLaws dg C) (h : Adm X) :
    s.NormalizedTendsto (fun j => (X j).len dg (s.r j)) (limitLength dg X) := by
  obtain ⟨K, hK⟩ := k.bdd
  obtain ⟨C', hC', m⟩ := Mor.top M h
  have e := (((h.sm.add (Adm.top M k).sm).er hC' C).add₀ (k.sm.mu C)).eventually_le one_pos
  refine tendsto_ultralimit_of_bounded s.U (C := K + 1) ?_
  filter_upwards [h.1, hK, m, e, (Adm.top M k).1] with j a b c d o
  have h1 := Ln.mono a o (mul_nonneg hC' (s.et_pos j).le) c
  have h2 := (abs_le.1 (len_top Ln (k.k j) (s.r_pos j).le)).2
  rw [abs_of_nonneg (div_nonneg (Ln.nonneg _ a) (s.rw_pos j).le), div_le_iff₀ (s.rw_pos j)]
  nlinarith [mul_le_mul_of_nonneg_left b (s.r_pos j).le]
theorem sequenceLength_nonneg (M : MorLaws A) (Ln : LenLaws dg C) (h : Adm X) : 0 ≤ limitLength dg X :=
  s.to_zero.le' (h.tendsto_sequenceLength M Ln) (h.1.mono fun _ => Ln.nonneg _)
theorem sequenceLength_mono (M : MorLaws A) (Ln : LenLaws dg C) (h : Adm X) (h' : Adm Y) : Mor X Y → limitLength dg X ≤ limitLength dg Y
  | ⟨C', hC', m⟩ => (h.tendsto_sequenceLength M Ln).le (h'.tendsto_sequenceLength M Ln) ((h.sm.add h'.sm).er hC' C) (by
    filter_upwards [h.1, h'.1, m] with j a b c
    exact Ln.mono a b (mul_nonneg hC' (s.et_pos j).le) c)
theorem sequenceLength_modular (M : MorLaws A) (Ln : LenLaws dg C) (h : Adm X) (h' : Adm Y) :
    limitLength dg (fun j => (X j).add (Y j)) + limitLength dg (fun j => (X j).meet (s.r j) (Y j)) = limitLength dg X + limitLength dg Y :=
  (((h.add M h').tendsto_sequenceLength M Ln).add ((h.meet M h').tendsto_sequenceLength M Ln)).unique
    (((h.tendsto_sequenceLength M Ln).add (h'.tendsto_sequenceLength M Ln)).of_near ((h.sm.add h'.sm).mu C) (by
      filter_upwards [h.1, h'.1] with j a b
      simpa only [sub_sub] using Ln.modular (s.r j) a b))
theorem sequenceLength_bot (M : MorLaws A) (Ln : LenLaws dg C) : limitLength dg (k := k) (fun j => Obj.bot A (k.k j)) = 0 :=
  ((Adm.bot M k).tendsto_sequenceLength M Ln).unique (s.to_zero.congr (.of_forall fun _ => (Ln.bot _ _).symm))

end Scale
end HeightLimitLattices
