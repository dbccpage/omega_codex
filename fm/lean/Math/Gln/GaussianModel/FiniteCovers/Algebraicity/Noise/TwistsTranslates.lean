import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.TightLayers
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings.Marks
open Av Fibre Heights
variable {I : Index} {G : Type} {W : Ground G} {A B : FinAb I} [Group G] [Finite G] {ξ ξ' : I → ℝ} {H H' a b u u' : I.K}
  {Y Y' N N' m : (W.generic I).State A} {Z : (W.generic I).State B} {y c : ∀ i, W.Flag (A i)} (C D : Marks W A)

variable {C D} in
theorem average_congr₂ (h : ∀ᶠ i in I.𝒰, ∀ v, C.flag i v = D.flag i v) : C.av ξ = D.av ξ :=
  State.ext <| (C.av_is_translateAverage ξ).unique <| (D.av_is_translateAverage ξ).congr <| h.mono fun _ h => by rw [funext h]

theorem loc_twist (Δ : Weights W I) : (C.add (Δ.twist A)).loc ξ Y = C.loc ξ Y + Δ.total * Y.dim := by
  refine le_antisymm ?_ (Δ.loc_add_mul_pair_le_loc_add_smul C.isTame C.neutral (is_one' _ A) fun _ => W.neutral_whole _)
  have n := is_neg_one (W.generic I) A
  have := Δ.loc_add_mul_pair_le_loc_add_smul (ξ := ξ) (Y := Y.flag) (C.add (Δ.twist A)).isTame (neutral _) n fun _ => W.neutral_whole _
  rw [Heights.pair_one, Flag.loc_congr ((isTame _).isTame_add (Δ.isTame n)) C.isTame ((C.weight + Δ).tiny_mass_sq fun v => ?_)] at this
  · unfold Marks.loc; linarith
  obtain ⟨-, Z, z, -, -, -, -, s, e⟩ := C.state_of_le v fun i => le_add_of_nonneg_right (Δ.nonneg i (v i))
  obtain ⟨a, -, -, r, p, -⟩ := (Δ.twist A).state_of_le v fun i => le_add_of_nonneg_left (a := Δ.val i (v i)) (C.weight.nonneg i (v i))
  refine ⟨_, (((s.add ((is_one I.is_one).smul r)).add (n.smul r)).eq_iff s).1 (by simp [Flag.smul_one p, Z.isState.add_one_add_one]),
    e.mono fun i e => ?_⟩
  have q := (C.weight + Δ).nonneg i (v i)
  have z : (C.weight + Δ).val i (v i) * (Δ.val i (v i) / (C.weight + Δ).val i (v i)) = Δ.val i (v i) :=
    mul_div_cancel_of_imp' fun z => ((add_eq_zero_iff_of_nonneg (C.weight.nonneg _ _) (Δ.nonneg _ _)).1 z).2
  rw [← dist_dil q, flag_smul_add, flag_smul_add]
  erw [GaussianFoundations.Flag.smul_smul _ q (div_nonneg (Δ.nonneg _ _) q), GaussianFoundations.Flag.smul_smul _ q (div_nonneg (Δ.nonneg _ _) q), z, ← e]
  rfl

theorem average_add_twist (Δ : Weights W I) : (C.add (Δ.twist A)).av ξ = C.av ξ + Δ.total • 1 := by
  have p := (C.add (Δ.twist A)).deg_le_pair (C.ht_shift (Y' := C.av ξ + Δ.total • 1) (C.tight_average (ξ := ξ))
    (congrArg _ (State.flag_smul_one Δ.total_nonneg).symm))
  have q := C.deg_le_pair ((C.add (Δ.twist A)).tight_average (ξ := ξ))
  rw [loc_twist] at p q
  have e (Z) := State.shift_pair (Y := C.av ξ) (Z := Z) Δ.total_nonneg
  refine (State.ext (Flag.eq_of_sqDist_nonpos ?_)).symm
  change State.pair _ _ + State.pair _ _ - 2 * State.pair _ _ ≤ 0
  rw [State.pair_comm ((C.add _).av ξ)] at p
  linarith [e ((C.add (Δ.twist A)).av ξ), e (C.av ξ), e (C.av ξ + Δ.total • 1), (C.av ξ).pair_comm (C.av ξ + Δ.total • 1)]

theorem average_le_shift (h : I.IsTameRepresentative (fun i => |ξ i - ξ' i|) a) : C.av ξ ≤ C.av ξ' + (a * C.weight.total) • 1 := by
  suffices key : ∀ {ξ ξ'}, I.IsTameRepresentative (fun i => |ξ i - ξ' i|) a → (∀ᶠ i in I.𝒰, ξ' i ≤ ξ i) →
      C.av ξ ≤ C.av ξ' + (a * C.weight.total) • 1 ∧ C.av ξ' ≤ C.av ξ + (a * C.weight.total) • 1 from
    (Ultrafilter.eventually_or.1 (.of_forall fun i => le_total (ξ' i) (ξ i))).elim (key h · |>.1)
      (key (by simpa only [abs_sub_comm] using h) · |>.2)
  intro ξ ξ' h le
  let κ (i) := Real.exp (-|ξ i - ξ' i|)
  have κ0 (i) : 0 ≤ κ i := Real.exp_nonneg _
  have κ1 (i) : κ i ≤ 1 := by simp [κ]
  obtain ⟨k, r⟩ : ∃ k, I.IsTameRepresentative κ k := ⟨_, ((I.tame_const 1).of_le (.of_forall fun i => (abs_of_nonneg (κ0 i)).trans_le (κ1 i))).is⟩
  have k0 := I.is_zero.le r (.of_forall κ0)
  have k1 := r.le I.is_one (.of_forall κ1)
  have ka : (1 - k) * C.weight.total ≤ a * C.weight.total := mul_le_mul_of_nonneg_right
    ((I.is_one.sub r).le h (.of_forall fun i => by linarith [Real.add_one_le_exp (-|ξ i - ξ' i|)])) C.weight.total_nonneg
  have split (Y : (W.generic I).State A) : Y = k • Y + (1 - k) • Y := by simp [← State.add_smul k0 (sub_nonneg.2 k1)]
  have small (Y : (W.generic I).State A) : k • Y ≤ Y := (State.smul_le_smul k1 le_rfl).trans_eq State.one_smul
  have comm (i v) (y : W.Flag (A i)) : ((κ i : ℝ) • ((C.weight.val i v : ℝ) • y)) = ((C.weight.val i v : ℝ) • ((κ i : ℝ) • y)) := by
    rw [GaussianFoundations.Flag.smul_smul _ (κ0 i) (C.weight.nonneg i v), GaussianFoundations.Flag.smul_smul _ (C.weight.nonneg i v) (κ0 i), mul_comm]
  let D : Marks W A := ⟨fun i v => ((κ i : ℝ) • C.flag i v), C.weight.scale r κ0, fun i => (C.isMarking i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul _),
    C.neutral.mono fun i h v => neutral_dil (κ0 i) (h v), fun v => let ⟨Y, y, l, s, e⟩ := C.state v
      ⟨Y, y, l, s, e.mono fun i e => (congrArg _ e).trans (GaussianFoundations.Flag.smul_smul _ (κ0 i) (C.weight.nonneg _ _))⟩⟩
  have e : D.av ξ = k • C.av ξ' := State.ext <| (D.av_is_translateAverage ξ).unique <| ((C.av_is_translateAverage ξ').smul r).congr <| le.mono fun i le => by
    refine .trans ?_ (translateAverage_dil (C.flag i) (Real.exp_pos _) (Real.exp_pos _) 1).symm
    rw [← Real.exp_add, show ξ i + -|ξ i - ξ' i| = ξ' i by rw [abs_of_nonneg (sub_nonneg.2 le)]; ring]
  have low := (maps_of_forall (C := D) (C' := C) (f := .id A) C.weight fun v => let ⟨Y, y, _, s, e⟩ := C.state v
    ⟨k • Y, Y, _, _, s.smul r, s, by simpa using small Y, e.mono fun i e => ⟨(congrArg _ e).trans (comm ..), e⟩⟩).map_av_le_av (ξ := ξ)
  have up := (maps_of_forall (C := C) (C' := D.add ((C.weight.scale (I.is_one.sub r) fun i => sub_nonneg.2 (κ1 i)).twist A))
    (f := .id A) C.weight fun v => let ⟨Y, y, l, s, e⟩ := C.state v
    ⟨Y, k • Y + (1 - k) • 1, _, _, s, (s.smul r).add ((is_one' _ A).smul (I.is_one.sub r)),
      (State.map_id.trans (split Y)).trans_le (by gcongr), e.mono fun i e => ⟨e, by
        rw [flag_smul_add, ← comm, ← e, GaussianFoundations.Flag.smul_smul _ (C.weight.nonneg _ _) (sub_nonneg.2 (κ1 i)), mul_comm]; rfl⟩⟩).map_av_le_av (ξ := ξ)
  rw [State.map_id, e] at low
  rw [State.map_id, average_add_twist, e, Weights.total_scale] at up
  exact ⟨up.trans (State.add_le_add (small _) (State.smul_le_smul ka le_rfl)), (split _).trans_le <| State.add_le_add low <|
    (State.smul_le_smul le_rfl C.av_le_total_smul_one).trans ((State.smul_smul (sub_nonneg.2 k1)).trans_le (State.smul_le_smul ka le_rfl))⟩

theorem loc_add (h : ∀ᶠ i in I.𝒰, ∀ v, C.flag i v = 0 ∨ D.flag i v = 0) : (C.add D).loc ξ Y = C.loc ξ Y + D.loc ξ Y :=
  ((C.add D).is_loc ξ Y.flag.is_out).unique ((C.is_loc ξ Y.flag.is_out).add (D.is_loc ξ Y.flag.is_out)) <| h.mono fun i h => by
    rw [← add_div]
    refine congrArg (· / _) (.trans (congrArg mass (funext fun v => ?_))
      (mass_add (((C.isMarking i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul _)).supp_J _) (((D.isMarking i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul _)).supp_J _)))
    rcases h v with h | h <;> simp [h]

theorem loc_marks (Δ : Weights W I) (h : m.RepresentsState c) (le k) : (Δ.marks h le k).loc ξ Y = Δ.loc ξ Y m := (Δ.term_eq h).symm

theorem loc_marks_of_le (Δ : Weights W I) (h : m.RepresentsState c) (le k) (n : N.IsSelfPairedStateNoise) (sub : N ≤ m) :
    (Δ.marks h le k).loc ξ N = Δ.total * N.dim := by
  classical
  have hm : m.Neutral := ⟨fun i => if Neutral (c i) then c i else 0, h.congr (k.mono fun _ k => (ite_eq_left k).symm),
    fun i => by dsimp only; split_ifs with k; exacts [k, Av.neutral_zero]⟩
  refine (loc_marks ..).trans ((Δ.loc_le hm le).antisymm ?_)
  have := Δ.le_term_add (ξ := ξ) (Y := N.flag) Flag.neutral_zero hm.flag
  rw [Δ.term_zero, zero_add, zero_add] at this
  exact (mul_le_mul_of_nonneg_left (n.pair_self.ge.trans (State.pair_mono le_rfl sub)) Δ.total_nonneg).trans this

theorem average_add_le_add_total : (C.add D).av ξ ≤ D.av ξ + C.weight.total • 1 := by
  rw [← average_add_twist, average_congr₂ (C := C.add D) (D := D.add C) (.of_forall fun _ _ => add_comm ..)]
  exact State.map_id.ge.trans (Maps.map_av_le_av (D.maps_self.add C.maps_twist D.isTame C.isTame D.isTame (isTame _)))

theorem average_le_average_add : D.av ξ ≤ (C.add D).av ξ := State.map_id.ge.trans <| Maps.map_av_le_av <| by
  simpa using! C.maps_zero.add D.maps_self (C.weight.isTame Flag.is_zero) D.isTame C.isTame D.isTame

theorem le_of_isLayer (Δ : Weights W I) (h : m.RepresentsState c) (le k) (n : m.IsSelfPairedStateNoise) (l : ((C.add (Δ.marks h le k)).av ξ).IsLayer u N)
    (lt : C.weight.total < u) : N ≤ m := by
  obtain ⟨t, pos, lt⟩ := exists_between (sub_pos.2 lt)
  refine State.map_id.ge.trans (((n.isLayer pos (le_max_left t Δ.total)).shift C.weight.total_nonneg).map_le (u := u) l.isSelfPairedNoise ?_ (by linarith))
  rw [State.map_id]
  refine l.smul_le.trans ((average_add_le_add_total ..).trans ?_)
  rw [average_marks_eq_total_smul]
  exact State.add_le_add (State.smul_le_smul (le_max_right _ _) le_rfl) le_rfl

variable (L : Laws W) {S : I → Finset ℕ}

def IsSupportedAtGoodPrimes (S : I → Finset ℕ) : Prop := ∀ᶠ i in I.𝒰, MarkedAt W.Split L.Good (S i) (C.flag i)

abbrev _root_.FiniteCoverTheory.DivisibilityMarkings.Laws.place (v : I → ℕ × G) : Fibre I := ⟨fun i => L.fibre (v i), fun _ => L.exact _, fun _ => L.slices _⟩
abbrev _root_.FiniteCoverTheory.DivisibilityMarkings.Laws.reduce (v : I → ℕ × G) (i : I) : ((W.generic I).S i).Hom ((L.place v).S i) := L.red (v i)

variable {C L}

theorem IsSupportedAtGoodPrimes.turn (h : C.IsSupportedAtGoodPrimes L S) (σ : G) : (C.turn σ).IsSupportedAtGoodPrimes L S := Eventually.mono h fun _ h => h.colour (· * σ⁻¹)

theorem IsSupportedAtGoodPrimes.pair_self (h : C.IsSupportedAtGoodPrimes L S) (σ : G) (ξ ξ') : ((C.turn σ).av ξ).pair ((C.turn σ).av ξ) = (C.av ξ').pair (C.av ξ') :=
  (C.av_turn_is_translateAverage ξ σ).size.unique (C.av_is_translateAverage ξ').size <| (C.neutral.and h).mono fun i ⟨n, h⟩ => by
    rw [L.norm_translateAverage _ h n (Real.exp_pos _), L.norm_translateAverage _ h n (Real.exp_pos _)]

protected theorem IsSupportedAtGoodPrimes.pair (h : C.IsSupportedAtGoodPrimes L S) (σ : G) (ξ ξ') (k : m.Neutral) : ((C.turn σ).av ξ).pair m = (C.av ξ').pair m :=
  let ⟨_, s, k⟩ := k.flag
  ((C.av_turn_is_translateAverage ξ σ).pair s).unique ((C.av_is_translateAverage ξ').pair s) <| (C.neutral.and h).mono fun i ⟨n, h⟩ => by
    rw [L.pair_translateAverage _ h n (Real.exp_pos _) (k i), L.pair_translateAverage _ h n (Real.exp_pos _) (k i)]

theorem IsSupportedAtGoodPrimes.pair_prod (h : C.IsSupportedAtGoodPrimes L S) (σ : G) (ξ ξ') {m : (W.generic I).State (A.prod B)} (hZ : Z.Neutral) (k : m.Neutral) :
    (((C.turn σ).av ξ).prod Z).pair m = ((C.av ξ').prod Z).pair m := by
  obtain ⟨x, s, k⟩ := k.flag
  obtain ⟨z, t, hz⟩ := hZ.flag
  obtain ⟨q, prime, good⟩ := ((frequently_atTop.2 Nat.exists_infinite_primes).and_eventually L.eventually_good).exists
  refine (((C.av_turn_is_translateAverage ξ σ).oplus t).pair s).unique (((C.av_is_translateAverage ξ').oplus t).pair s) ((C.neutral.and h).mono fun i ⟨n, h⟩ => ?_)
  have g : ∀ p ∈ insert q (S i), L.Good p := Finset.forall_mem_insert .. |>.2 ⟨good prime, h.good⟩
  have e {s : ℝ} (p : 0 < s) (σ : G) : translateAverage (only G q (z i)) s σ = z i := by
    rw [translateAverage, show Av.turn (only G q (z i)) s σ = fun v => ((only G q s v : ℝ) • z i) from
      funext fun v => by unfold Av.turn only; split_ifs <;> simp [dil_nonpos le_rfl],
      av_smul_of_neutral (isMarking_only _ _) (fun _ => by unfold only; positivity) (hz i), mass_only, GaussianFoundations.Flag.smul_smul _ (by positivity) p.le,
      inv_mul_cancel₀ p.ne']
    simp
  have key {s : ℝ} (p : 0 < s) (σ : G) := L.pair_translateAverage σ ((h.mono (Finset.subset_insert q _) g).map₂
    ((markedAt_only (good prime) (z i)).mono (by simp) g) W.oplus)
    (fun v => W.neutral_oplus (n v) (by unfold only; split_ifs; exacts [hz i, Av.neutral_zero])) p (k i)
  have := (key (Real.exp_pos (ξ i)) σ).trans (key (Real.exp_pos (ξ' i)) 1).symm
  simp only [W.translateAverage_oplus h.isMarking (isMarking_only q (z i)), e (Real.exp_pos _)] at this
  exact congrArg (· / _) this

protected theorem IsSupportedAtGoodPrimes.dim_inf (h : C.IsSupportedAtGoodPrimes L S) (σ : G) (ξ ξ') (k : m.Neutral) : ((C.turn σ).av ξ ⊓ m).dim = (C.av ξ' ⊓ m).dim := by
  simp only [dim_inf, h.pair_prod σ ξ ξ' k (State.neutral_subgroup _)]

theorem IsSupportedAtGoodPrimes.dim_above (h : C.IsSupportedAtGoodPrimes L S) (σ : G) (ξ ξ' u) : (((C.turn σ).av ξ).above u).dim = ((C.av ξ').above u).dim := by
  simp only [Heights.dim_above, h.dim_inf σ ξ ξ' (State.neutral_one.smul u)]
  exact congrArg (· - _) (h.pair σ ξ ξ' State.neutral_one)

theorem IsSupportedAtGoodPrimes.dim_inf_le (h : C.IsSupportedAtGoodPrimes L S) {σ : G} (l : (C.av ξ).IsLayer u N) (l' : ((C.turn σ).av ξ').IsLayer u' N') (lt : u' < u)
    (k : m.Neutral) (n : m.IsSelfPairedStateNoise) : (N ⊓ m).dim ≤ (N' ⊓ m).dim := by
  have layer {Y N : (W.generic I).State A} {t} (l : Y.IsLayer t N) (le : t ≤ u) : (Y ⊓ u • m).IsLayer t (N ⊓ m) := by
    obtain ⟨b, hb⟩ := l.above_le
    refine ⟨l.pos, l.isSelfPairedNoise.inf n, State.smul_inf.trans_le (inf_le_inf l.smul_le (State.smul_le_smul le le_rfl)), max b u, ?_⟩
    rw [State.smul_inf]
    exact le_inf ((State.above_le_iff.2 (inf_le_left.trans (State.above_le_iff.1 hb))).trans (State.smul_le_smul (le_max_left _ _) le_rfl))
      (State.above_le_iff.2 (inf_le_right.trans ((State.smul_le_smul (le_max_right _ _) le_rfl).trans (le_sup_left.trans State.sup_le_add))))
  have p := sub_pos.2 lt
  have slab (Y : (W.generic I).State A) : (Y.above u' ⊓ (u - u') • 1).dim = (Y ⊓ u • 1).dim - (Y ⊓ u' • 1).dim := by
    have := Heights.dim_above (Y.above u') (u - u')
    rw [State.above_above l'.pos.le p.le, add_sub_cancel, Heights.dim_above, Heights.dim_above] at this
    linarith
  have a := State.dim_mono (State.IsLayer.smul_le_above_inf_of_isLayer (u := u') (b := u - u') (by simpa using layer l le_rfl) l'.pos.le)
  have b := State.dim_mono ((layer l' lt.le).above_inf_smul_one_le (b := u - u'))
  simp only [slab, inf_assoc, State.dim_smul p.le, h.dim_inf σ ξ' ξ ((k.smul u).inf (State.neutral_one.smul _))] at a b
  exact le_of_mul_le_mul_left (a.trans b) p

theorem IsSupportedAtGoodPrimes.dim_ker_le (h : C.IsSupportedAtGoodPrimes L S) {σ : G} (l : (C.av ξ).IsLayer u N) (l' : ((C.turn σ).av ξ').IsLayer u' N') (lt : u' < u)
    (f : A.Hom B) : (N.pull f ⊥).dim ≤ (N'.pull f ⊥).dim := by
  have e {N : (W.generic I).State A} (n : N.IsSelfPairedStateNoise) : N.pull f ⊥ = N ⊓ State.pull 1 f ⊥ :=
    State.ext_mem fun x => by simpa using fun h _ => n.le_one h
  rw [e l.isSelfPairedNoise, e l'.isSelfPairedNoise]
  exact h.dim_inf_le l l' lt (State.neutral_one.pull f State.neutral_bot) (State.isSelfPairedNoise_one.pull f State.isSelfPairedNoise_bot)

theorem IsSupportedAtGoodPrimes.exists_period (h : C.IsSupportedAtGoodPrimes L S) {v : I → ℕ × G} (k : ∀ᶠ i in I.𝒰, L.Good (v i).1 ∧ (v i).1 ∉ S i) (ξ₀ ξ : I → ℝ) (σ : G) :
    ∃ ξ' σ', (∀ᶠ i in I.𝒰, ξ' i ∈ Set.Icc (ξ₀ i) (ξ₀ i + Real.log (v i).1)) ∧ ((∀ᶠ i in I.𝒰, W.Split (v i).1) → σ' = σ) ∧
      ((C.turn σ).av ξ).red (L.reduce v) = ((C.turn σ').av ξ').red (L.reduce v) := by
  have : ∀ᶠ i in I.𝒰, ∃ σ' x, x ∈ Set.Icc (ξ₀ i) (ξ₀ i + Real.log (v i).1) ∧ (W.Split (v i).1 → σ' = σ) ∧
      (L.red (v i)).flag (translateAverage (C.flag i) (Real.exp x) σ') = (L.red (v i)).flag (translateAverage (C.flag i) (Real.exp (ξ i)) σ) := by
    filter_upwards [h, k, C.neutral] with i h k n
    obtain ⟨φ, split, cross⟩ := L.cross k.1
    have one : (1 : ℝ) < (v i).1 := mod_cast (L.prime k.1).one_lt
    let F (j : ℤ) := (L.red (v i)).flag (translateAverage (C.flag i) (Real.exp (ξ i + j • Real.log (v i).1)) ((φ ^ j) σ))
    have per : F.Periodic 1 := fun j => by
      refine .trans ?_ (cross _ h n k.2 (Real.exp_pos _))
      simp only [F]
      rw [add_one_zsmul, ← add_assoc, Real.exp_add, Real.exp_log (one_pos.trans one), mul_comm, add_comm j, zpow_one_add]
      rfl
    obtain ⟨j, mem, -⟩ := existsUnique_add_zsmul_mem_Ico (Real.log_pos one) (ξ i) (ξ₀ i)
    exact ⟨(φ ^ j) σ, _, Set.Ico_subset_Icc_self mem, fun h => by simp [split h], by simpa [F] using per.int_mul_eq j⟩
  obtain ⟨σ', this⟩ := Ultrafilter.eventually_exists_iff.1 this
  obtain ⟨ξ', e⟩ := Index.eventually_exists.1 this
  exact ⟨ξ', σ', e.mono fun _ => And.left, fun h => let ⟨_, a, b⟩ := (e.and h).exists; a.2.1 b, State.ext <|
    (State.is_red _ (C.av_turn_is_translateAverage ξ σ)).unique ((State.is_red (L.reduce v) (C.av_turn_is_translateAverage ξ' σ')).congr (e.mono fun _ e => e.2.2))⟩

end FiniteCoverTheory.DivisibilityMarkings.Marks
