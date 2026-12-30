import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Laws
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.Cones
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.PointSystem

open Filter Matrix Fintype Topology
open scoped NNReal
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open FiniteVariables Finset Function
open PeriodBoundConeSystems
variable {b : Base} {ι κ : ExponentialSizeIndexSets b}
abbrev Pt (ι : ExponentialSizeIndexSets b) := Σ j, ι.ι j
def ae (ι : ExponentialSizeIndexSets b) : Filter (Pt ι) where
  sets := {A | ι.Lil fun j => Set.ncard {s | (⟨j, s⟩ : Pt ι) ∉ A}}
  univ_sets := ExponentialSizeIndexSets.Lil.zero.congr fun _ => by simp
  sets_of_superset h l := ExponentialSizeIndexSets.Lil.of_le h (.of_forall fun _ => ⟨Nat.cast_nonneg _, Nat.cast_le.2 (Set.ncard_le_ncard fun _ m k => m (l k))⟩)
  inter_sets h h' := (ExponentialSizeIndexSets.Lil.add h h').of_le (.of_forall fun _ => ⟨Nat.cast_nonneg _, by
    rw [← Nat.cast_add]; exact Nat.cast_le.2 ((Set.ncard_le_ncard fun _ m => not_and_or.1 m).trans (Set.ncard_union_le _ _))⟩)
theorem ae_iff {p : Pt ι → Prop} : (∀ᶠ x in ae ι, p x) ↔ ι.Lil fun j => Set.ncard {s | ¬p ⟨j, s⟩} := Iff.rfl
theorem ae_all {p : Pt ι → Prop} (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ s, p ⟨j, s⟩) : ∀ᶠ x in ae ι, p x :=
  ae_iff.2 (ExponentialSizeIndexSets.Lil.zero.abs_le (h.mono fun j h => by simp [h]))
theorem ae_fst : Tendsto (fun x : Pt ι => x.1) (ae ι) b.U := fun _ h => ae_all (p := fun x => x.1 ∈ _) (Eventually.mono h fun _ a _ => a)
theorem ae_lev {p : ℕ → Prop} (h : ∀ᶠ j in (b.U : Filter ℕ), p j) : ∀ᶠ x in ae ι, p x.1 := ae_fst.eventually h
theorem ae_mul : Tendsto (fun x : Pt (ι.mul κ) => (⟨x.1, x.2.1⟩ : Pt ι)) (ae _) (ae ι) := fun A h => ((ExponentialSizeIndexSets.Lil.mul h κ).1).congr fun j => by
  rw [← Nat.cast_mul, ← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← Set.ncard_prod]
  congr 2; ext; simp
def Bnd (f : Pt ι → ℝ) : Prop := ∃ C, ∀ᶠ j in (b.U : Filter ℕ), ∀ s, |f ⟨j, s⟩| ≤ C
abbrev MeanCondition (f : Pt ι → ℝ) (c : ℝ) : Prop := Tendsto (fun j => (∑ s, f ⟨j, s⟩) / card (ι.ι j)) b.U (𝓝 c)
theorem MeanCondition.lev {f : ℕ → ℝ} {c} (h : Tendsto f b.U (𝓝 c)) : MeanCondition (ι := ι) (fun x => f x.1) c ∧ Bnd (ι := ι) fun x => f x.1 :=
  ⟨h.congr fun j => by simp, |c| + 1, (h.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ a _ => a.le⟩
theorem MeanCondition.le {f g : Pt ι → ℝ} {c c'} (h : MeanCondition f c) (h' : MeanCondition g c') (B : Bnd f) (B' : Bnd g) (l : ∀ ε > 0, ∀ᶠ x in ae ι, f x ≤ g x + ε) : c ≤ c' := by
  obtain ⟨C, B⟩ := B
  obtain ⟨C', B'⟩ := B'
  refine le_of_forall_pos_le_add fun ε e => ?_
  have t := (h'.add_const ε).add (Tendsto.const_mul (C + C') (ae_iff.1 (l ε e)))
  rw [mul_zero, add_zero] at t
  refine le_of_tendsto_of_tendsto h t ((B.and B').mono fun j ⟨B, B'⟩ => ?_)
  have p := ι.pos j
  have : ∑ s, f ⟨j, s⟩ ≤ ∑ s, (g ⟨j, s⟩ + ε + (C + C') * if ¬f ⟨j, s⟩ ≤ g ⟨j, s⟩ + ε then 1 else 0) := sum_le_sum fun s _ => by
    have := abs_le.1 (B s); have := abs_le.1 (B' s)
    split_ifs <;> linarith
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul, ← Set.ncard_coe_finset, coe_filter_univ] at this
  refine (div_le_div_of_nonneg_right this p.le).trans_eq ?_
  field_simp
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k) {z z' y y' : ∀ j, ι.ι j → (W j).M.F}
theorem tight_bd (h : Tight W z) : ∃ C, ∀ᶠ j in (b.U : Filter ℕ), ∀ s, nrm (z j s) ≤ C := let ⟨c, h⟩ := h 1 one_pos
  ⟨1 + c, h.mono fun j h s => (dist_triangle _ _ _).trans (add_le_add (h s) ((Fil.within_clip_self _ c).nrm_le c.2 (W j).mass.le))⟩
theorem tight_zero : Tight W (ι := ι) fun _ _ => 0 := tight_of (C := 0) (.of_forall fun _ _ => nrm_zero.le) fun _ _ =>
  ⟨0, _, plus_F (Vars.loc_const ()), (HCone.zero_smul _).symm⟩
theorem par_zero : S.par (ι := ι) (fun _ _ => 0) = 0 := by simpa using S.par_smul 0 _ tight_zero
theorem tight_renaming_smul (h : Tight W z) (g : ∀ j, κ.ι j → Ren) (e : ∀ j, κ.ι j → ι.ι j) : Tight W fun j s => g j s • z j (e j s) := fun ε p =>
  (h ε p).imp fun _ h => h.mono fun j h s => (Fil.dist_clip_eq_of_law_eq₂ (g_mean _ _).1 _).trans_le (h _)
theorem bounded_inner_of_tight (h : Tight W z) (h' : Tight W z') : Bnd fun x => ip (z x.1 x.2) (z' x.1 x.2) := let ⟨C, h⟩ := tight_bd h; let ⟨C', h'⟩ := tight_bd h'
  ⟨C * C', (h.and h').mono fun _ a s => (abs_coneInner_le _ _).trans (mul_le_mul (a.1 s) (a.2 s) (nrm_nonneg _) ((nrm_nonneg _).trans (a.1 s)))⟩
theorem bounded_dist_sq_of_tight (h : Tight W z) (h' : Tight W z') : Bnd fun x => dist (z x.1 x.2) (z' x.1 x.2) ^ 2 := let ⟨C, h⟩ := tight_bd h; let ⟨C', h'⟩ := tight_bd h'
  ⟨(C + C') ^ 2, (h.and h').mono fun _ a s => (abs_of_nonneg (sq_nonneg _)).trans_le
    (pow_le_pow_left₀ dist_nonneg ((dist_triangle_right _ _ 0).trans (add_le_add (a.1 s) (a.2 s))) 2)⟩
theorem mean_norm_sq_of_tight (h : Tight W z) : MeanCondition (fun x => nrm (z x.1 x.2) ^ 2) (nrm (S.par z) ^ 2) := by
  have := S.par_dist _ _ h tight_zero
  rwa [par_zero] at this
theorem mean_inner_of_tight (h : Tight W z) (h' : Tight W z') : MeanCondition (fun x => ip (z x.1 x.2) (z' x.1 x.2)) (ip (S.par z) (S.par z')) := by
  have := (((mean_norm_sq_of_tight S h).add (mean_norm_sq_of_tight S h')).sub (S.par_dist _ _ h h')).div_const 2
  rw [dist_sq_eq, show ∀ a c : ℝ, (a - (a - 2 * c)) / 2 = c from fun _ _ => by ring] at this
  refine this.congr fun j => ?_
  simp only [dist_sq_eq, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  ring
theorem inner_limit_le_of_pointwise_le {F' k' : ℕ → Type} [∀ j, Field (F' j)] [∀ j, Field (k' j)] {W' : ∀ j, LeveledPartitionPartyModel (F' j)} (S' : Sys W' b k') {y y' : ∀ j, ι.ι j → (W' j).M.F}
    (h : Tight W z) (h' : Tight W z') (t : Tight W' y) (t' : Tight W' y')
    (l : ∀ ε > 0, ∀ᶠ x in ae ι, ip (z x.1 x.2) (z' x.1 x.2) ≤ ip (y x.1 x.2) (y' x.1 x.2) + ε) : ip (S.par z) (S.par z') ≤ ip (S'.par y) (S'.par y') :=
  (mean_inner_of_tight S h h').le (mean_inner_of_tight S' t t') (bounded_inner_of_tight h h') (bounded_inner_of_tight t t') l
theorem inner_limit_eq_of_tendsto (h : Tight W z) (h' : Tight W z') {c} (l : Tendsto (fun x : Pt ι => ip (z x.1 x.2) (z' x.1 x.2)) (ae ι) (𝓝 c)) : ip (S.par z) (S.par z') = c :=
  have k := MeanCondition.lev (ι := ι) (tendsto_const_nhds (x := c))
  le_antisymm ((mean_inner_of_tight S h h').le k.1 (bounded_inner_of_tight h h') k.2 fun _ e => (l.eventually (gt_mem_nhds (lt_add_of_pos_right _ e))).mono fun _ => le_of_lt)
    (k.1.le (mean_inner_of_tight S h h') k.2 (bounded_inner_of_tight h h') fun _ e => (l.eventually (lt_mem_nhds (sub_lt_self _ e))).mono fun _ a => (sub_lt_iff_lt_add.1 a).le)
theorem le_inner_limit_of_eventually_le (h : Tight W z) (h' : Tight W z') {c} (l : ∀ᶠ x in ae ι, c ≤ ip (z x.1 x.2) (z' x.1 x.2)) : c ≤ ip (S.par z) (S.par z') :=
  have k := MeanCondition.lev (ι := ι) (tendsto_const_nhds (x := c))
  k.1.le (mean_inner_of_tight S h h') k.2 (bounded_inner_of_tight h h') fun _ e => l.mono fun _ a => a.trans (le_add_of_nonneg_right e.le)
theorem par_sq_le (h : Tight W z) (h' : Tight W z') {c} (l : ∀ ε > 0, ∀ᶠ x in ae ι, dist (z x.1 x.2) (z' x.1 x.2) ^ 2 ≤ c + ε) : dist (S.par z) (S.par z') ^ 2 ≤ c :=
  have k := MeanCondition.lev (ι := ι) (tendsto_const_nhds (x := c))
  MeanCondition.le (f := fun x => dist (z x.1 x.2) (z' x.1 x.2) ^ 2) (S.par_dist _ _ h h') k.1 (bounded_dist_sq_of_tight h h') k.2 l
def Nea (z z' : ∀ j, ι.ι j → (W j).M.F) : Prop := Tendsto (fun x : Pt ι => dist (z x.1 x.2) (z' x.1 x.2)) (ae ι) (𝓝 0)
theorem limit_eq_of_near (h : Tight W z) (h' : Tight W z') (l : Nea z z') : S.par z = S.par z' := dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
  (par_sq_le S h h' fun ε e => ((Tendsto.pow l 2).eventually (gt_mem_nhds (by simpa using e))).mono fun _ => le_of_lt) (sq_nonneg _)))
theorem Nea.of_eq (l : ∀ᶠ x in ae ι, z x.1 x.2 = z' x.1 x.2) : Nea z z' := tendsto_const_nhds.congr' (l.mono fun _ e => (dist_eq_zero.2 e).symm)
theorem par_ae (h : Tight W z) (h' : Tight W z') (l : ∀ᶠ x in ae ι, z x.1 x.2 = z' x.1 x.2) : S.par z = S.par z' := limit_eq_of_near S h h' (.of_eq l)
theorem Nea.symm (h : Nea z z') : Nea z' z := Tendsto.congr (fun _ => dist_comm _ _) h
theorem Nea.trans (h : Nea z z') (h' : Nea z' y) : Nea z y :=
  squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _) (by simpa using Tendsto.add h h')
theorem Nea.box (h : Nea z z') (h' : Nea y y') : Nea (fun j s => z j s ⊞₂ y j s) fun j s => z' j s ⊞₂ y' j s :=
  squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_box _ _ _ _) (by simpa using Tendsto.add h h')
theorem limit_finsetBoxSum_of_tight {σ : Type} (s : Finset σ) {z : σ → ∀ j, ι.ι j → (W j).M.F} (t : ∀ α, Tight W (z α)) :
    Tight W (fun j a => finsetBoxSum s fun α => z α j a) ∧ S.par (fun j a => finsetBoxSum s fun α => z α j a) = finsetBoxSum s fun α => S.par (z α) := by
  unfold finsetBoxSum
  induction s.toList with
  | nil => exact ⟨tight_zero, par_zero S⟩
  | cons α l ih => exact ⟨(t α).box ih.1, (S.par_box _ _ (t α) ih.1).trans (congrArg _ ih.2)⟩
theorem limit_boxSum_of_tight {z : ℕ → ∀ j, ι.ι j → (W j).M.F} (N : ℕ) (t : ∀ i < N, Tight W (z i)) :
    Tight W (fun j a => HCone.boxSum (z · j a) N) ∧ S.par (fun j a => HCone.boxSum (z · j a) N) = HCone.boxSum (fun i => S.par (z i)) N := by
  induction N with
  | zero => exact ⟨tight_zero, par_zero S⟩
  | succ n ih =>
    have ih := ih fun i l => t i (by omega)
    exact ⟨ih.1.box (t n (by omega)), (S.par_box _ _ ih.1 (t n (by omega))).trans (congrArg (· ⊞₂ _) ih.2)⟩
theorem map_finsetBoxSum_of_iso {X Y : Type} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {f : X → Y} (h : Iso f) {σ : Type} (s : Finset σ)
    (u : σ → X) : f (finsetBoxSum s u) = finsetBoxSum s fun α => f (u α) := by
  unfold finsetBoxSum
  induction s.toList with
  | nil => exact h.zero
  | cons α l ih => exact (h.box _ _).trans (congrArg _ ih)

def Sml (t : ℕ → ℝ) {Γ : ℕ → Type} (X : ∀ j, ι.ι j → NameSampleSpace → Γ j) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ x in ae ι, Loc (X x.1 x.2) ∧ H (X x.1 x.2) ≤ ε * t x.1
variable {t : ℕ → ℝ} {Γ Δ Θ : ℕ → Type} {X : ∀ j, ι.ι j → NameSampleSpace → Γ j} {Y : ∀ j, ι.ι j → NameSampleSpace → Δ j} {Z : ∀ j, ι.ι j → NameSampleSpace → Θ j}
theorem Sml.mono (h : Sml t X) (f : ∀ᶠ x in ae ι, FunOf (Y x.1 x.2) (X x.1 x.2)) : Sml t Y := fun ε e =>
  ((h ε e).and f).mono fun _ a => ⟨a.1.1.funOf a.2, (H_mono a.1.1 a.2).trans a.1.2⟩
theorem Sml.pair (h : Sml t X) (h' : Sml t Y) : Sml t fun j s => pair (X j s) (Y j s) := fun ε e =>
  ((h (ε / 2) (by positivity)).and (h' (ε / 2) (by positivity))).mono fun _ a => ⟨a.1.1.pair a.2.1, (H_pair_le a.1.1 a.2.1).trans (by linarith [a.1.2, a.2.2])⟩
theorem Sml.two (h : Sml t X) (h' : Sml t Y) (f : ∀ j, ι.ι j → Γ j → Δ j → Θ j) (e : ∀ᶠ x in ae ι, ∀ ω, Z x.1 x.2 ω = f x.1 x.2 (X x.1 x.2 ω) (Y x.1 x.2 ω)) : Sml t Z :=
  (h.pair h').mono (e.mono fun _ e _ _ k => (e _).trans ((congrArg₂ _ (congrArg Prod.fst k) (congrArg Prod.snd k)).trans (e _).symm))
theorem H_le_card {Γ : Type} {X : NameSampleSpace → Γ} (l : Loc X) {N : ℕ} (h : (Set.range X).ncard ≤ N) : H X ≤ 2 + Real.log N := by
  have c := condEntropy_le_fano l (Vars.loc_const (X default)) h
  have z : H (fun _ : NameSampleSpace => X default) ≤ 0 := (H_mono (Vars.loc_const ()) fun _ _ _ => rfl).trans (by simpa [prob_eq_zero_of_forall_not] using H_le_fano (Vars.loc_const ()) ())
  have e := Vars.binEntropy_le (eventProb_nonneg fun ω => X ω ≠ X default) (eventProb_le_one _)
  have s := Real.sqrt_le_one.2 (eventProb_le_one fun ω => X ω ≠ X default)
  linarith [H_mono (l.pair (Vars.loc_const (X default))) (funOf_fst _ _), mul_le_of_le_one_left (Real.log_natCast_nonneg N) (eventProb_le_one fun ω => X ω ≠ X default)]
theorem Sml.small_of_ncard_range_le (T : Tendsto t b.U atTop) (N : ℕ) (h : ∀ᶠ x in ae ι, Loc (X x.1 x.2) ∧ (Set.range (X x.1 x.2)).ncard ≤ N) : Sml t X := fun ε e =>
  (h.and (ae_lev ((T.const_mul_atTop e).eventually_ge_atTop (2 + Real.log N)))).mono fun _ a => ⟨a.1.1, (H_le_card a.1.1 a.1.2).trans a.2⟩
theorem Sml.const (T : Tendsto t b.U atTop) (c : ∀ j, ι.ι j → Γ j) : Sml t fun j s _ => c j s :=
  .small_of_ncard_range_le T 1 (.of_forall fun _ => ⟨Vars.loc_const _, by simp⟩)
theorem Sml.pi (T : Tendsto t b.U atTop) {σ : Type} [Fintype σ] {X : σ → ∀ j, ι.ι j → NameSampleSpace → Γ j} (h : ∀ α, Sml t (X α)) : Sml t fun j s ω α => X α j s ω := by
  have : ∀ A : Finset σ, Sml t fun j s ω α => if α ∈ A then some (X α j s ω) else none := fun A => by
    induction A using Finset.induction with
    | empty => simpa using Sml.const T fun j _ (_ : σ) => (none : Option (Γ j))
    | insert α A _ ih => exact ih.two (h α) (fun _ _ f y => update f α (some y)) (.of_forall fun _ _ => funext fun γ => by by_cases e : γ = α <;> simp [e])
  exact (this univ).mono (.of_forall fun _ _ _ e => funext fun α => by simpa using congrFun e α)

end JetModuleSystems.U
