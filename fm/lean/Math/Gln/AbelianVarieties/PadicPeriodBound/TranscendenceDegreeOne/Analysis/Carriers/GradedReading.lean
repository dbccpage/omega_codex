import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.FrameInvariants
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CentralMaps

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory.FiniteVariables
variable {v : Win c.F} {σ σ' σ₁ σ₂ τ : Type} [Fintype σ] [Fintype σ'] [Fintype σ₁] [Fintype σ₂] [Fintype τ] {Γ Δ : ℕ → Type} {Y : Vr Γ} {Y' : Vr Δ} {N N' m M R R' D s μ : ℕ → ℕ}
  {ν ν' : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {B : σ → Prop} {h h' : c.IntegralMapPair} {p : σ → LetterRow g δ × ℕ} {X X' : Set ℕ} {f f' : ℕ → ℕ} {b i a x x' : ℕ} {y y' : Lt}
variable {e e' e₀ : BoxSides c.b c.V} {s' s₀ M' : ℕ → ℕ} {w w' : c.S.X (P v)} {q : SignedMove}
attribute [local instance] Und.met Und.had Und.cone
variable (c) in
abbrev ScaleComparison (i : ℕ) (f f' : ℕ → ℕ) : Prop := Le' (c := c) i (f ·) (f' ·)
theorem powerGap_iff_eventually_mul_pow_le {f f' : ℕ → ℕ} : ScaleComparison c i f f' ↔ ∀ᶠ j in c.UU, f j * c.τ j ^ i ≤ f' j := eventually_congr (.of_forall fun _ => by beta_reduce; norm_cast)
theorem lt' {f f' f'' : ℕ → ℝ} {i' i''} (a : Le' (c := c) i f f') (a' : Le' (c := c) i' f' f'') (o : i'' ≤ i + i' := by omega) (p : ∀ j, 0 ≤ f j := by intro; positivity) :
    Le' (c := c) i'' f f'' := by
  filter_upwards [a, a', c.τ_pos] with j a a' t
  have t : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 t
  calc _ ≤ f j * c.τ j ^ i * c.τ j ^ i' := by rw [mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t o) (p j)
    _ ≤ _ := (mul_le_mul_of_nonneg_right a (by positivity)).trans a'
theorem le0 {f : ℕ → ℝ} : Le' (c := c) 0 f f := .of_forall fun _ => by simp
theorem dvd_of_le_of_dvd_prime_pow {l a b n n' : ℕ} (p : l.Prime) (h : a ∣ l ^ n) (h' : b ∣ l ^ n') (o : a ≤ b) : a ∣ b := by
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow p).1 h
  obtain ⟨i', -, rfl⟩ := (Nat.dvd_prime_pow p).1 h'
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right p.one_lt).1 o)
variable (v) in
structure CarrierHypotheses : Prop where
  H : c.Regs
  I : c.WindowInRange v
  Mo : More v
  Or : Ort v
  T : ∀ e s M, Thin v e s → Le' (c := c) 0 (M ·) (c.Q · ^ c.lam) → SideOperationFacts v e s M
  U : ∀ e s D, Thin v e s → ScaleComparison c (c.C + 12) (c.wt (Rc.pw v 1)) D → ScaleComparison c 4 D s → Nonempty (Und v e D)
variable (v) in
def L0 (e : BoxSides c.b c.V) (s M : ℕ → ℕ) : Prop := Thin v e s ∧ ScaleComparison c 8 s M ∧ Le' (c := c) 0 (M ·) (c.Q · ^ c.lam)
variable (v) in
def LevelScaleCondition (i : ℕ) (e : BoxSides c.b c.V) (s M R R' : ℕ → ℕ) : Prop := Thin v e s ∧ ScaleComparison c (c.C + 16 * i) (c.wt (Rc.pw v 1)) s ∧ ScaleComparison c 8 s M ∧
  ScaleComparison c 2 M R ∧ IsPowerInCellRange (c := c) R ∧ IsPowerInCellRange (c := c) R' ∧ ∃ C, ∀ᶠ j in c.UU, R j ≤ s j * c.τ j ^ C ∧ R j ≤ R' j ∧ R' j ≤ c.Q j ^ (2 * k) ∧ R' j ^ (8 * δ + 8) ≤ c.Q j ^ c.lam
theorem LevelScaleCondition.mono {i'} (L : LevelScaleCondition v i e s M R R') (o : i' ≤ i) : LevelScaleCondition v i' e s M R R' := ⟨L.1, lt' L.2.1 le0, L.2.2⟩
theorem LevelScaleCondition.l0 (L : LevelScaleCondition v i e s M R R') : L0 v e s M := ⟨L.1, L.2.2.1, lt' (i' := 0) L.2.2.2.1 (L.2.2.2.2.2.2.choose_spec.mono fun j a => by
  rw [pow_zero, mul_one]; beta_reduce; exact_mod_cast a.2.1.trans ((Nat.le_self_pow (by omega) _).trans a.2.2.2))⟩
theorem Sml.of (a : Sml c R) (o : ∀ᶠ j in c.UU, m j ∣ R j) : Sml c m := fun C => ((a C).and o).mono fun _ ⟨a, o⟩ =>
  ⟨Nat.pos_of_dvd_of_pos o a.1, (Nat.mul_le_mul_left _ (Nat.le_of_dvd a.1 o)).trans_lt a.2⟩
theorem LevelScaleCondition.num (I : c.WindowInRange v) (L : LevelScaleCondition v i e s M R R') : (∀ᶠ j in c.UU, R j ∣ R' j ∧ R' j ^ (8 * δ + 8) ∣ l ^ c.ν j ∧ 2 ≤ R j) ∧ Sml c R' := by
  obtain ⟨t, -, a, b, d, d', C, o⟩ := L
  have r : ∀ C, ∀ᶠ j in c.UU, C < R j := fun C => by
    filter_upwards [powerGap_iff_eventually_mul_pow_le.1 (lt' (i'' := 1) a b), th_num I t, c.τ_top.eventually_gt_atTop C] with j a t u
    nlinarith [t.2.2.2.1]
  refine ⟨?_, fun C => ?_⟩
  · filter_upwards [d, d', o, r 1, N_bd (c := c)] with j d d' o r u
    exact ⟨dvd_of_le_of_dvd_prime_pow c.std.1 d d' o.2.1, dvd_of_le_of_dvd_prime_pow c.std.1 (pow_mul l _ _ ▸ pow_dvd_pow_of_dvd d' _) dvd_rfl (o.2.2.2.trans (le_trans (by simpa [Rc.LP] using LP_le u.1 one_le_two) u.2.1)), r⟩
  · filter_upwards [o, r C] with j o r
    have := (Nat.pow_le_pow_right (by omega) (show 2 ≤ 8 * δ + 8 by omega)).trans o.2.2.2
    exact ⟨by omega, by rw [Rc.LP, one_mul]; nlinarith [o.2.1]⟩
variable (v) in
structure Stg (s₀ D m s R : ℕ → ℕ) : Prop where
  a : ScaleComparison c 12 s₀ D
  b : ScaleComparison c 4 D s
  w : ScaleComparison c (c.C + 12) (c.wt (Rc.pw v 1)) D
  d : ScaleComparison c 6 m D
  dv : ∀ᶠ j in c.UU, m j ∣ R j
  lg : FrameInvariantSequenceCondition c R m
def CarrierDomain (v : Win c.F) (e : BoxSides c.b c.V) (s M : ℕ → ℕ) : Set (c.S.X (P v)) := {w | w ∈ K₁ v ∧ ∃ y : CarrierSpace v e, Car s M w y}
def NearCarrierSet (v : Win c.F) (e : BoxSides c.b c.V) (s M : ℕ → ℕ) (ε : ℝ) : Set (c.S.X (P v)) :=
  {w | w ∈ K₁ v ∧ ∀ ε' > ε, ∃ y ∈ Lo s e, ∀ α : At (c := c) s M, dist (α.see y) (α.pl w) ≤ ε'}
def cr (e : BoxSides c.b c.V) (s M : ℕ → ℕ) (w : c.S.X (P v)) : CarrierSpace v e := @epsilon _ ⟨0⟩ (Car s M w)
def lf (e' : BoxSides c.b c.V) (y : CarrierSpace v e) : CarrierSpace v e' := @epsilon _ ⟨0⟩ (Up y)
theorem isCarrier_carrier (a : w ∈ CarrierDomain v e s M) : Car s M w (cr e s M w) := epsilon_spec a.2
theorem carrier_mono₃ {y : CarrierSpace v e} (o : ScaleComparison c 0 D M) (a : Car s M w y) : Car s D w y := ⟨a.1, fun α => a.2 { α with
  ok := ⟨α.ok.1, α.ok.2.1, α.ok.2.2.1, α.ok.2.2.2.1, α.ok.2.2.2.2.1, (α.ok.2.2.2.2.2.1.and o).mono fun _ q => q.1.trans (by simpa using q.2), α.ok.2.2.2.2.2.2⟩ }⟩
structure Rl (S : Set (c.S.X (P v))) (F : c.S.X (P v) → CarrierSpace v e) (s M : ℕ → ℕ) : Prop where
  see : See S F
  fam : ∀ w ∈ S, Fam e (F w)
  cen : ∀ h, ∀ w ∈ S, Cen h → matrixMovePoint v h w ∈ K₁ v → matrixMovePoint v h w ∈ S ∧ F (matrixMovePoint v h w) = Tm v e h (F w)
  fx : ∀ q D, ∀ w ∈ S, q.IsAdmissibleMove δ → ScaleComparison c 0 (c.wt (Rc.pw v 1)) D → ScaleComparison c 4 D s → IsFixedByMove v q M w → IsFixedByMove₂ v e q D (F w)
def hE (v : Win c.F) (e : BoxSides c.b c.V) (q : τ → SignedMove) (D : ℕ → ℕ) : IsometryFamily (CarrierSpace v e) := ⟨{f | Iso f ∧ ∃ t, f ∈ Hat v e (q t) D}, fun _ a => a.1⟩
theorem transport_isometry (u : IntegralMapPairCondition h) : Iso (Tm v e h) := c.K.S.op_iso _ (qk (qk (q_both u) _) _)
theorem move_comp_eq_of_mul_eq {h₁ h₂ : c.IntegralMapPair} (u : IntegralMapPairCondition h) (u' : IntegralMapPairCondition h') (u₁ : IntegralMapPairCondition h₁) (u₂ : IntegralMapPairCondition h₂) (o : ∀ᶠ j in c.UU, ∀ t, h t j * h' t j = h₁ t j * h₂ t j) (y) :
    Tm v e h' (Tm v e h y) = Tm v e h₂ (Tm v e h₁ y) := op_op_eq_of_mul_eq (qk (qk (q_both u') _) _) (qk (qk (q_both u) _) _) (qk (qk (q_both u₂) _) _) (qk (qk (q_both u₁) _) _) (by
  filter_upwards [u, u', u₁, u₂, o] with j a a' b b' o
  have E : ∀ h h' : c.IntegralMapPair, (∀ t, IsUnit (h t j)) → (∀ t, IsUnit (h' t j)) → both v K h' j * both v K h j = both v K (h * h') j := fun h h' a a' => by
    simp only [both, ← mul_kronecker_mul, Pi.mul_apply, lin_mul, affineActionMatrix_mul, permutationMatrix_mul_of_isUnit (lin_unit (a _)) (lin_unit (a' _))]
  simp only [← mul_kronecker_mul, E _ _ (a · |>.1) (a' · |>.1), E _ _ (b · |>.1) (b' · |>.1)]
  simp only [both, Pi.mul_apply, o]) y
variable (z : CarrierHypotheses v)
include z
theorem LevelScaleCondition.step (L : LevelScaleCondition v (i + 1) e s M R R') : ∃ e₀ s₀ D m, LevelScaleCondition v i e₀ s₀ M R R' ∧ Stg v s₀ D m s R := by
  obtain ⟨t, u, a, b, d, d', C, o⟩ := L
  have u₀ : ScaleComparison c (c.C + 16 * i) (c.wt (Rc.pw v 1)) (s / c.τ ^ 16) := powerGap_iff_eventually_mul_pow_le.2 (((powerGap_iff_eventually_mul_pow_le.1 u).and c.τ_pos).mono fun j q =>
    (Nat.le_div_iff_mul_le (pow_pos q.2 _)).2 (le_of_eq_of_le (by ring) q.1))
  have u₁ : ScaleComparison c 16 (s / c.τ ^ 16) s := powerGap_iff_eventually_mul_pow_le.2 (.of_forall fun j => Nat.div_mul_le_self _ _)
  have p : ∀ᶠ j in c.UU, 0 < (s / c.τ ^ 16) j ∧ R j ≤ (s / c.τ ^ 16) j * c.τ j ^ (C + 17) := by
    filter_upwards [powerGap_iff_eventually_mul_pow_le.1 u₀, wt_pos z.I, c.τ_top.eventually_ge_atTop 2, o] with j a b t o
    have p := (Nat.mul_pos b (pow_pos (by omega) _)).trans_le a
    have r : s j < c.τ j ^ 16 * ((s / c.τ ^ 16) j + 1) := Nat.lt_mul_div_succ _ (pow_pos (by omega) _)
    have : (s / c.τ ^ 16) j + 1 ≤ (s / c.τ ^ 16) j * c.τ j := by nlinarith
    exact ⟨p, o.1.trans ((Nat.mul_le_mul_right _ (r.le.trans (Nat.mul_le_mul_left _ this))).trans_eq (by ring))⟩
  obtain ⟨e₀, r⟩ := z.Mo.side (s / c.τ ^ 16) ((p.and (th_num z.I t)).mono fun j q => ⟨q.1.1, (Nat.div_le_self _ _).trans q.2.2.2.2.2⟩)
  generalize s / c.τ ^ 16 = s₀ at *
  have u₂ : ScaleComparison c 12 s₀ (s₀ * c.τ ^ 12) := powerGap_iff_eventually_mul_pow_le.2 (.of_forall fun j => le_rfl)
  have u₃ : ScaleComparison c 4 (s₀ * c.τ ^ 12) s := powerGap_iff_eventually_mul_pow_le.2 ((powerGap_iff_eventually_mul_pow_le.1 u₁).mono fun j q => le_of_eq_of_le (by simp only [Pi.mul_apply, Pi.pow_apply]; ring) q)
  have u₄ : ScaleComparison c 0 (fun j => l ^ Nat.log l (s₀ j)) s₀ := powerGap_iff_eventually_mul_pow_le.2 (p.mono fun j q => by simpa using Nat.pow_log_le_self l q.1.ne')
  have u₅ := powerGap_iff_eventually_mul_pow_le.1 (lt' (i'' := 0) u₄ (lt' (i'' := 0) u₁ (lt' (i'' := 0) a b)))
  refine ⟨e₀, s₀, _, _, ⟨⟨r, lt' u₀ le0, lt' u₁ t.2.2⟩, u₀, lt' u₁ a, b, d, d', C + 17, (p.and o).mono fun _ q => ⟨q.1.2, q.2.2⟩⟩, u₂, u₃, lt' u₀ u₂, lt' u₄ u₂,
    (u₅.and d).mono fun j q => dvd_of_le_of_dvd_prime_pow c.std.1 dvd_rfl q.2 (by simpa using q.1), squeeze_zero' ?_ ?_
      (by simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp c.tendsto_logScale_atTop₃).const_mul ((C + 18 : ℕ) : ℝ))⟩
  · exact u₅.mono fun j q => div_nonneg (Real.log_nonneg ((one_le_div (Nat.cast_pos.2 (pow_pos c.std.1.pos _))).2 (Nat.cast_le.2 (by simpa using q)))) (Real.log_natCast_nonneg _)
  · filter_upwards [p, pos_N d, c.tau_le_log_and_log_lt_tau_add_one, c.τ_top.eventually_ge_atTop l] with j p r t u
    have m0 : (0 : ℝ) < (l ^ Nat.log l (s₀ j) : ℕ) := Nat.cast_pos.2 (pow_pos c.std.1.pos _)
    have : R j ≤ c.τ j ^ (C + 18) * l ^ Nat.log l (s₀ j) := p.2.trans ((Nat.mul_le_mul_right _ ((Nat.lt_pow_succ_log_self c.std.1.one_lt _).le.trans
      (Nat.mul_le_mul_left (l ^ Nat.log l (s₀ j)) u))).trans_eq (by ring))
    have := Real.log_le_log (div_pos (Nat.cast_pos.2 r) m0) (((div_le_iff₀ m0).2 (by exact_mod_cast this)).trans (pow_le_pow_left₀ (Nat.cast_nonneg (c.τ j)) t.1 (C + 18)))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by simpa using this) (Real.log_natCast_nonneg _)
theorem up_iff_eq_lift (t : Thin v e s) (t' : Thin v e' s') (o : ScaleComparison c 1 s s') {y : CarrierSpace v e} (a : Fam e y) (y') : Up y y' ↔ y' = lf e' y :=
  let ⟨_, _, u, _⟩ := z.Mo.lift e s e' s' t t' o
  ((u y a).2 y').trans (by rw [((u y a).2 (lf e' y)).1 (epsilon_spec ⟨_, ((u y a).2 _).2 rfl⟩)])
theorem underlying_reading_on_hull (u : Und v e D) : See (K₁ v) fun w => u.pl (ind c.S w) := have a := See.of (c.isClosed_boundCone _ _) (c.isCone_boundCone _ _) u.iso
  ⟨c.isClosed_boundCone _ _, c.isCone_boundCone _ _, fun x m => (a.nrm _ (z.Mo.ind.2 x m)).trans (z.Mo.ind.1.nrm_eq x), fun x m y m' =>
    (a.iso _ (z.Mo.ind.2 x m) _ (z.Mo.ind.2 y m')).trans (z.Mo.ind.1.dist_eq x y)⟩
theorem underlying_act_induced (u : Und v e D) (o : IntegralMapPairCondition h) (w) : u.act h (u.pl (ind c.S w)) = u.pl (ind c.S (matrixMovePoint v h w)) := ((u.act_isometry_compatible h o).2.1 _).trans (congrArg _ (z.Mo.to1 h w o))
variable (L : L0 v e s M)
include L
theorem tl : SideOperationFacts v e s M := z.T e s M L.1 L.2.2
theorem ex_at : Nonempty (At (c := c) s M) := let ⟨x, m⟩ := c.Z_finite_nonempty_le.2.1; let ⟨α, _⟩ := (tl z L).ex L.2.1 x m; ⟨α⟩
theorem reading_lower_part (α : At (c := c) s M) : See (Lo (v := v) s e) α.see :=
  .of ((z.Mo.cone e s L.1).2.inter (c.isClosed_boundCone _ _)) ((z.Mo.cone e s L.1).1.inter (c.isCone_boundCone _ _)) ((tl z L).see α).2.1
theorem reading_placement (α : At (c := c) s M) : See (K₁ v) α.pl := .of (c.isClosed_boundCone _ _) (c.isCone_boundCone _ _) ((tl z L).see α).2.2.1
theorem carrier_unique {y y' : CarrierSpace v e} (a : Car s M w y) (a' : Car s M w y') : y = y' := let ⟨α⟩ := ex_at z L; (reading_lower_part z L α).inj a.1 a'.1 ((a.2 α).trans (a'.2 α).symm)
theorem cc_nr (ε) : IsClosedConvex (NearCarrierSet v e s M ε) := let ⟨α⟩ := ex_at z L
  cc_close (.of (reading_placement z L α).cl (reading_placement z L α).cn) (.of (reading_lower_part z L α).cl (reading_lower_part z L α).cn) (reading_placement z L) (reading_lower_part z L) ε
theorem nr_mv {ε} (o : Cen h) (a : w ∈ NearCarrierSet v e s M ε) (k : matrixMovePoint v h w ∈ K₁ v) : matrixMovePoint v h w ∈ NearCarrierSet v e s M ε := ⟨k, fun ε' p => let ⟨y, m, d⟩ := a.2 ε' p
  ⟨_, ((tl z L).cen h o).2.2.1.1 m, fun α => (z.Mo.cen e s M α h y w _ L.1 L.2.2 o m.1 (z.Mo.to1 h w o.1)).trans_le (d α)⟩⟩
theorem near_zero_eq_domain : NearCarrierSet v e s M 0 = CarrierDomain v e s M := Set.ext fun w => and_congr_right fun _ => ⟨fun a => by
  choose u m d using fun J : ℕ => a _ (Nat.one_div_pos_of_nat (n := J))
  choose y p t r using fun α => (reading_lower_part z L α).lim m (squeeze_zero (fun _ => dist_nonneg) (d · α) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨α⟩ := ex_at z L
  exact ⟨y α, p α, fun β => tendsto_nhds_unique (t β) (t α) ▸ r β⟩, fun ⟨y, a⟩ ε p => ⟨y, a.1, fun α => by rw [a.2, dist_self]; exact p.le⟩⟩
theorem mem_fixedSet_iff_forall_fixed_move {q : τ → SignedMove} (o : ∀ t, (q t).IsAdmissibleMove δ) (a : ScaleComparison c 0 (c.wt (Rc.pw v 1)) D) (b : ScaleComparison c 4 D s) {y} : y ∈ (hE v e q D).Fix ↔ ∀ t, IsFixedByMove₂ v e (q t) D y :=
  ⟨fun u t f m => u f ⟨(((tl z L).hat _ D (o t) a b).2 f m).1, t, m⟩, fun u f ⟨_, t, m⟩ => u t f m⟩
theorem lower_part_of_fixed_by_moves {q : τ → SignedMove} (o : ∀ t, (q t).IsAdmissibleMove δ ∧ IsFixedByMove v (q t) M w) (a : ScaleComparison c 0 (c.wt (Rc.pw v 1)) D) (b : ScaleComparison c 4 D s) (k : w ∈ K₁ v) (α : At (c := c) s M) :
    Lower (hE v e q D) (Lo s e) α.see (α.pl w) := fun f ⟨i, t, m⟩ y u => by
  obtain ⟨-, -, r, -, d⟩ := ((tl z L).hat _ D (o t).1 a b).2 f m
  have := congrArg (· ^ 2) (d w k (o t).2 α y u.1)
  simp only [dist_sq_eq, (reading_lower_part z L α).nrm _ u, (reading_lower_part z L α).nrm _ (r.1 u), i.nrm_eq] at this
  exact ⟨r.1 u, by linarith⟩
theorem rl0 : Rl (CarrierDomain v e s M) (cr e s M) s M := by
  obtain ⟨α⟩ := ex_at z L
  have a := reading_lower_part z L
  have b := reading_placement z L
  refine ⟨⟨near_zero_eq_domain z L ▸ (cc_nr z L 0).1, ⟨⟨(b α).cn.zero, 0, (a α).cn.zero, fun β => ((a β).isoOn.zero (a β).cn).trans ((b β).isoOn.zero (b β).cn).symm⟩,
    fun t w ⟨m, y, u⟩ => ⟨(b α).cn.smul t m, _, (a α).cn.smul t u.1, fun β => by rw [(a β).isoOn.1 t y u.1, (b β).isoOn.1 t w m, u.2]⟩,
    fun w ⟨m, y, u⟩ w' ⟨m', y', u'⟩ => ⟨(b α).cn.box m m', _, (a α).cn.box u.1 u'.1, fun β => by rw [((a β).isoOn.2 y u.1 y' u'.1).2, ((b β).isoOn.2 w m w' m').2, u.2, u'.2]⟩⟩,
    fun w m => by rw [← (a α).nrm _ (isCarrier_carrier m).1, (isCarrier_carrier m).2, (b α).nrm _ m.1],
    fun w m w' m' => by rw [← (a α).iso _ (isCarrier_carrier m).1 _ (isCarrier_carrier m').1, (isCarrier_carrier m).2, (isCarrier_carrier m').2, (b α).iso _ m.1 _ m'.1]⟩, fun w m => (isCarrier_carrier m).1.1, fun h w m o k => ?_,
    fun q D w m o d d' u f r => ?_⟩
  · have : Car s M (matrixMovePoint v h w) (Tm v e h (cr e s M w)) := ⟨((tl z L).cen h o).2.2.1.1 (isCarrier_carrier m).1, fun β => dist_eq_zero.1
      ((z.Mo.cen e s M β h _ w _ L.1 L.2.2 o (isCarrier_carrier m).1.1 (z.Mo.to1 h w o.1)).trans (dist_eq_zero.2 ((isCarrier_carrier m).2 β)))⟩
    exact ⟨⟨k, _, this⟩, carrier_unique z L (isCarrier_carrier ⟨k, _, this⟩) this⟩
  · obtain ⟨-, -, t, -, p⟩ := ((tl z L).hat q D o d d').2 f r
    exact carrier_unique z L ⟨t.1 (isCarrier_carrier m).1, fun β => dist_eq_zero.1 ((p w m.1 u β _ (isCarrier_carrier m).1.1).trans (dist_eq_zero.2 ((isCarrier_carrier m).2 β)))⟩ (isCarrier_carrier m)
theorem rl1 (t' : Thin v e' s') (o : ScaleComparison c 1 s s') : Rl (CarrierDomain v e s M) (fun w => lf e' (cr e s M w)) s M := by
  have r := rl0 z L
  have p := fun w m => (up_iff_eq_lift z L.1 t' o (r.fam w m) _).2 rfl
  obtain ⟨U, i, u, k⟩ := z.Mo.lift e s e' s' L.1 t' o
  have a := fun w m => ((u _ (r.fam w m)).2 _).1 (p w m)
  exact ⟨⟨r.see.cl, r.see.cn, fun w m => by rw [a w m, i.nrm_eq, r.see.nrm w m], fun w m w' m' => by rw [a w m, a w' m', i.dist_eq, r.see.iso w m w' m']⟩,
    fun w m => by rw [a w m]; exact (u _ (r.fam w m)).1, fun h w m d t => ⟨(r.cen h w m d t).1, by rw [a w m, a _ (r.cen h w m d t).1, (r.cen h w m d t).2, k _ _ d.1]⟩,
    fun q D w m t d d' f => (((tl z L).up e' s' w _ _ t' (lt' o le0) (p w m)).2 q D t d d').1 (r.fx q D w m t d d' f)⟩
theorem mem_domain_and_carrier_eq_lift (L' : L0 v e' s' M) (o : ScaleComparison c 1 s s') (m : w ∈ CarrierDomain v e s M) : w ∈ CarrierDomain v e' s' M ∧ cr e' s' M w = lf e' (cr e s M w) :=
  have a := ((tl z L).up e' s' w _ _ L'.1 (lt' o le0) ((up_iff_eq_lift z L.1 L'.1 o (isCarrier_carrier m).1.1 _).2 rfl)).1 (isCarrier_carrier m)
  ⟨⟨m.1, _, a⟩, carrier_unique z L' (isCarrier_carrier ⟨m.1, _, a⟩) a⟩
theorem mem_domain_and_reading_eq (k : w ∈ K₁ v) (a : Con v w) : w ∈ CarrierDomain v e s M ∧ cr e s M w = cn c.S e w := have a := (tl z L).con w k a.1 a.2
  ⟨⟨k, _, a⟩, carrier_unique z L (isCarrier_carrier ⟨k, _, a⟩) a⟩
theorem gradedReading_lift_carrier_eq (t' : Thin v e' s') (u : Und v e' D) (a : ScaleComparison c 12 s D) (b : ScaleComparison c 4 D s') (d : ScaleComparison c 0 D M) (m : w ∈ CarrierDomain v e s M) : u.f (lf e' (cr e s M w)) = u.pl (ind c.S w) :=
  u.car e s w _ _ L.1 a (carrier_mono₃ d (isCarrier_carrier m)) ((up_iff_eq_lift z L.1 t' (lt' a b) (isCarrier_carrier m).1.1 _).2 rfl)
theorem underlying_act_fixes (u : Und v e D) {r r' : TT g → Lt} (U) (o : ∀ t, SignedMove.IsAdmissibleMove δ [(1, r t, r' t)] ∧ ∀ t', (r' t).c ≠ (r t').c) (b : ScaleComparison c 4 D s) (d : ScaleComparison c 6 m D) (p : Sml c m)
    {y} (f : Fam e y) (a : ∀ t, IsFixedByMove₂ v e [(1, r t, r' t)] D y) : u.act (fun _ j => 1 + nS c r r' U m j) (u.f y) = u.f y := let ⟨C, k⟩ := mu_bd U
  (z.Mo.fix e D u _ (fun t => [(1, r t, r' t)]) (mu U m) y (fun t => ⟨(o t).1, a t, fun i => lt' (i := 5) (i' := 0) (by
    filter_upwards [powerGap_iff_eventually_mul_pow_le.1 d, p 0, c.τ_top.eventually_ge_atTop C] with j d p u
    have : (C * m j : ℕ) * c.τ j ^ 5 ≤ D j := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u)).trans (le_of_eq_of_le (by ring) d)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast k m t j i p.1) (by positivity)).trans (show ((C * m j : ℕ) : ℝ) * _ ≤ _ by exact_mod_cast this)) le0,
    fun t' => by simpa using fun e => (o t).2 t' (congrArg _ e)⟩) (lt' b (lt' (i'' := 0) L.2.1 L.2.2)) f).2

end TranscendenceDegreeOne.E.Ca
