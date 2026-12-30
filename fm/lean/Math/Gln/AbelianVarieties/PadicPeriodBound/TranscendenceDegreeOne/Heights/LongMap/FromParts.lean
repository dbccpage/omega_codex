import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.ArrowStep
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.ApproximationChain

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
variable {v : Win c.F} {σ τ : Type} [Fintype σ] [Fintype τ] {N m M R R' D s s₀ μ μ' : ℕ → ℕ} {ν : σ → ℕ → ℕ} {B : σ → Prop} {h : c.IntegralMapPair} {p : σ → LetterRow g δ × ℕ}
  {X : Set ℕ} {f : ℕ → ℕ} {b i a i' a' x x' o J : ℕ} {y y' : Lt} {e e' e₀ : BoxSides c.b c.V} {w w' : c.S.X (P v)} {q : SignedMove} {S : Set (c.S.X (P v))} {cp : ℕ × TT g → ℕ} {ε : ℝ}
variable {H : TwoLevelData v} {𝒟 : Set (CarrierSpace v H.e)} {ρ : CarrierSpace v H.e → CarrierSpace v H.e'} {F : c.S.X (P v) → CarrierSpace v H.e'} {β : Bool}
theorem k1_eq (e₁ : μ = μ') (e₂ : i = i') (e₃ : a = a') (e₄ : x = x') : k1 v N μ i a x True = k1 v N μ' i' a' x' True := by subst_vars; rfl
abbrev ms (δ : ℕ) (N R R' : ℕ → ℕ) (i : ℕ) := N / R' ^ (2 * δ) * R ^ i
variable (c) in
def LevelSequenceCondition (N R R' : ℕ → ℕ) : Prop := ∀ᶠ j in c.UU, 0 < N j ∧ R j ∣ R' j ∧ R' j ^ (2 * δ + 1) ∣ N j
theorem LevelSequenceCondition.dvd (k : LevelSequenceCondition c N R R') (hi : i ≤ 2 * δ) : ∀ᶠ j in c.UU, ms δ N R R' i j ∣ N j := k.mono fun j k =>
  (mul_dvd_mul_left _ ((pow_dvd_pow_of_dvd k.2.1 i).trans (pow_dvd_pow _ hi))).trans (Nat.div_mul_cancel ((pow_dvd_pow _ (by omega)).trans k.2.2)).dvd
theorem LevelSequenceCondition.lo (k : LevelSequenceCondition c N R R') : LevelSequenceCondition c N R R := k.mono fun _ k => ⟨k.1, dvd_rfl, (pow_dvd_pow_of_dvd k.2.1 _).trans k.2.2⟩
theorem LevelSequenceCondition.hi (k : LevelSequenceCondition c N R R') : LevelSequenceCondition c N R' R' := k.mono fun _ k => ⟨k.1, dvd_rfl, k.2.2⟩
theorem LevelSequenceCondition.cell (k : LevelSequenceCondition c N R R') : Cell (c := c) R' N (N / R ^ (2 * δ)) := k.mono fun j k => by
  have := (mul_dvd_mul_right (pow_dvd_pow_of_dvd k.2.1 (2 * δ)) (R' j)).trans k.2.2
  exact ⟨Nat.div_dvd_of_dvd ((dvd_mul_right _ _).trans this), (Nat.le_div_iff_mul_le (Nat.pos_of_mul_pos_right (Nat.pos_of_dvd_of_pos this k.1))).2 (Nat.le_of_dvd k.1 (mul_comm (R' j) _ ▸ this))⟩
theorem kc0 (d) : kc v N (ms δ N R R') d 0 x = k1 v N (N / R' ^ (2 * δ)) (2 * d) (d + δ) x True := k1_eq (by simp [ms]) rfl rfl rfl
variable (z : CarrierHypotheses v)
include z
theorem TwoLevelData.nu : LevelSequenceCondition c H.N H.R H.R' := ((H.dvd.and (H.L.num z.I).1).and (pos_N (H.pw z))).mono fun _ a => ⟨a.2, a.1.2.1, a.1.1.2.1⟩
theorem chain_top_eq (k : LevelSequenceCondition c N R R) (d) : kc v N (ms δ N R R) d (2 * δ) x = k1 v N N (2 * d) d x True := (k1_eq rfl (by omega) (by omega) rfl).trans
  (rowCarrier_congr_cell z.H z.I p1_inj (k.mono fun _ k _ => Nat.div_mul_cancel ((pow_dvd_pow _ (by omega)).trans k.2.2)))
variable (Z : HasTwistPowerCarriers v)
include Z
theorem chain_source_mem_domain (hi : i ≤ 2 * δ) {R} (k : LevelSequenceCondition c H.N R H.R') : ∀ e s, LevelScaleCondition v (2 * δ + i) e s M R H.R' → ∀ x, kc v H.N (ms δ H.N R H.R') 0 i x ∈ CarrierDomain v e s M :=
  chain z 0 (by omega) (H.pw z) (growth_bound (c := c) k) (fun e s L x => Set.mem_of_eq_of_mem ((kc0 0).trans (k1_eq rfl rfl (zero_add δ) rfl)) (Z e s M R _ _ _ x L (H.dvd.mono fun _ a => a.1) k.hi.cell).1) hi
theorem chain_target_mem_domain (hi : i ≤ 2 * δ) (x) : kc v H.N (ms δ H.N H.R H.R) δ i x ∈ CarrierDomain v H.e H.u H.M :=
  chain z δ le_rfl (H.pw z) (growth_bound (c := c) (TwoLevelData.nu (H := H) z).lo) (fun e s L x => Set.mem_of_eq_of_mem ((kc0 δ).trans (k1_eq rfl rfl (two_mul δ).symm rfl))
    (Z e s _ _ _ _ _ x L (H.dvd.mono fun _ a => a.1) (TwoLevelData.nu (H := H) z).cell).2) hi _ _ (H.L.mono (by omega)) x
variable (W : Tw' H 𝒟 ρ) (Jj : H.IsJetSystem) (V : H.LongMapFirstCondition) (Q : LongMapSecondCondition v) (W' : ∀ μ i a x w, w = k1 v H.N μ 0 δ x True ∨ w = k1 v H.N 1 i a x True → w ∈ CarrierDomain v H.e H.u H.M → w ∈ CarrierDomain v H.e' H.u' H.M' →
    cr H.e H.u H.M w ∈ 𝒟 ∧ ρ (cr H.e H.u H.M w) = H.hi w)
include W Jj V Q W'
theorem run (r : IsCellRepresentation S F s M H.N R) (us : ScaleComparison c 0 H.u s) (k : LevelSequenceCondition c H.N R R) (mt : ∀ i ≤ 2 * δ, ∀ x, kc v H.N (ms δ H.N R R) (cond β δ 0) i x ∈ S) {𝒯}
    (eT : 𝒯 = {t | ∃ i ≤ 2 * δ, t = F (kc v H.N (ms δ H.N R R) (cond β δ 0) i (i % 2))}) (pos : ∀ μ i a, ∀ x ≥ 2, k1 v H.N μ i a x True ∈ CarrierDomain v H.e' H.u' H.M' → H.hi (k1 v H.N μ i a x True) ∈ AdmissiblePoints 𝒯)
    (bas : ∀ x ≥ 2, Arr (H.G β 0 δ x 0) (H.r (F (kc v H.N (ms δ H.N R R) (cond β δ 0) 0 0))) (H.r (H.hi (k1 v H.N (H.N / H.R' ^ (2 * δ)) 0 δ x True)))) (hi : i ≤ 2 * δ) :
    ∀ x ≥ 2, kc v H.N (ms δ H.N H.R H.R') 0 i x ∈ SourcePoints 𝒯 𝒟 ρ ∧ Arr (H.G β (2 * 0 + i % 2) (0 + (δ - i / 2)) x (i % 2))
      (H.r (F (kc v H.N (ms δ H.N R R) (cond β δ 0) i (i % 2)))) (H.r (ρ (cr H.e H.u H.M (kc v H.N (ms δ H.N H.R H.R') 0 i x)))) := by
  have n := TwoLevelData.nu (H := H) z
  have f := fun i a x => W' 1 i a x _ (.inr rfl) (full_mem_carriers z H.L.l0 (H.pw z) i a x).1 (full_mem_carriers z H.L'.l0 (H.pw z) i a x).1
  induction i with
  | zero =>
    intro x o
    have m := (Z _ _ _ _ _ _ _ x (H.L.mono (by omega)) (H.dvd.mono fun _ a => a.1) n.hi.cell).1
    have m' := (Z _ _ _ _ _ _ _ x (H.L'.mono (by omega)) (H.dvd.mono fun _ a => a.1) n.hi.cell).1
    have a := W' _ 0 0 x _ (.inl rfl) m m'
    rw [(kc0 0).trans (k1_eq rfl (mul_zero 2) (zero_add δ) rfl), a.2, zero_add]
    exact ⟨⟨⟨m, a.1⟩, a.2 ▸ pos _ _ _ x o m'⟩, bas x o⟩
  | succ i ih =>
    intro x o
    obtain ⟨e₀, s₀, D, m, L₀, t⟩ := (H.L.mono (i' := 2 * δ + i + 1) (by omega)).step z
    obtain ⟨φ, fi⟩ := exists_injective_nat (ℕ × TT g)
    have ci : Injective fun t => x + 1 + φ t := (add_right_injective _).comp fi
    have cx : ∀ t, x < x + 1 + φ t := fun t => by omega
    have G := pairingCondition (c := c) 0 (by omega) hi
    have m₂ := chain_source_mem_domain z Z hi n _ _ (H.L.mono (by omega)) x
    have U := fun ε => up_approximation (ε := ε) z G L₀.l0 H.L t (chain_source_mem_domain z Z (by omega) n _ _ L₀) (H.pw z) (growth_bound (c := c) n i hi) ci (fun t => (cx t).ne') m₂
    have hT : ∀ t ∈ 𝒯, IsPointOnFirstCopies H t := by
      rw [eT]; rintro _ ⟨i, l, rfl⟩
      exact isPointOnFirstCopies_of_lt_two z r us p1_inj ((k.dvd l).mono fun _ a _ => a) (mt i l _) fun _ => Nat.mod_lt _ two_pos
    have m₁ : k1 v H.N 1 (2 * 0 + (i + 1) % 2) (0 + (δ - (i + 1) / 2)) x True ∈ SourcePoints 𝒯 𝒟 ρ :=
      ⟨⟨(full_mem_carriers z H.L.l0 (H.pw z) _ _ x).1, (f _ _ x).1⟩, (f _ _ x).2 ▸ pos _ _ _ x o (full_mem_carriers z H.L'.l0 (H.pw z) _ _ x).1⟩
    have m₃ := mem_step z W hT G.1 (lt' t.w le0) t.b ci cx o (fun x o => (ih (by omega) x o).1) m₁ U m₂
    exact ⟨m₃, arrow_step z (lt' t.w le0) t.b W hT Jj V r us (isCellRepresentation_of_power z Q H.L (H.pw z) (membership_relation_twist z W) (fun _ a => a.1)
      (fun w m h u e => ((W.2 _ m.2).2.1 h u).2.symm.trans (congrArg ρ e)) fun i a x => ⟨⟨(full_mem_carriers z H.L.l0 (H.pw z) i a x).1, (f i a x).1⟩,
        (f i a x).2.trans (full_mem_carriers z H.L'.l0 (H.pw z) i a x).2⟩) G.1 ci cx o (by omega) (by omega) ((pairingCondition (c := c) _ (by cases β <;> simp) hi).1 _ _ (by omega))
      (by filter_upwards [k.dvd (i := i) (by omega), growth_bound (c := c) k i hi, n.dvd (i := i) (by omega), n.dvd hi] with j a b d e using ⟨⟨a, b.2.1, b.1.ge⟩, d, e⟩)
      (mt _ (by omega) _) (mt _ hi _) rfl rfl (eT ▸ ⟨i, by omega, rfl⟩) (eT ▸ ⟨_, hi, rfl⟩) (ih (by omega)) m₁ m₃ U⟩
omit Z W Jj V Q W' in
theorem top_nrm : nrm (k1 v H.N (ms δ H.N H.R H.R' (2 * δ)) 0 0 x True) ^ 2 ≤ nrm (k1 v H.N H.N 0 0 x' True) ^ 2 + 2 * δ := by
  have n := TwoLevelData.nu (H := H) z
  have := le_of_tendsto (b := (2 * δ : ℝ)) (cell_limit_of_powerInCellRange (v := v) (ν := fun _ => ms δ H.N H.R H.R' (2 * δ)) (H.pw z) (inj (p1_inj (i := 0) (a := 0) (x := x))) ((n.dvd le_rfl).mono fun _ a _ => a)) (by
    filter_upwards [n, (ut c.toRc).pos, H.L.2.2.2.2.2.2.choose_spec, th_num z.I H.L.1, powerGap_iff_eventually_mul_pow_le.1 (lt' (i'' := 0) H.L.2.2.1 H.L.2.2.2.1), Rc.WindowInRange.wt z.I, Rc.WindowInRange.bd z.I,
      (c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0, n.dvd le_rfl, c.Q_top.eventually_gt_atTop 0] with j n p a b d e q s u Q0
    have k₁ : H.R' j ≤ c.Q j * H.R j := a.2.2.1.trans (by
      rw [show 2 * k = 2 * k - 1 + 1 by have := c.pos; omega, pow_succ']
      exact Nat.mul_le_mul_left _ (((Nat.pow_le_pow_left q.1.1 _).trans ((Nat.le_mul_of_pos_right _ s).trans_eq e.1.symm)).trans (b.2.2.1.trans (by simpa using d))))
    have k₂ : H.N j ≤ c.Q j ^ (2 * δ) * ms δ H.N H.R H.R' (2 * δ) j := (Nat.div_mul_cancel ((pow_dvd_pow _ (show 2 * δ ≤ _ by omega)).trans n.2.2)).ge.trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left k₁ _)).trans_eq (by simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; ring))
    have m0 : (0 : ℝ) < ms δ H.N H.R H.R' (2 * δ) j := Nat.cast_pos.2 (Nat.pos_of_dvd_of_pos u n.1)
    have k₃ := Real.log_le_log (div_pos (Nat.cast_pos.2 n.1) m0) ((div_le_iff₀ m0).2 (show _ ≤ (c.Q j : ℝ) ^ (2 * δ) * _ by exact_mod_cast k₂))
    have k₄ : (card (ShapedRows g δ 0 0) : ℝ) ≤ 1 := Nat.cast_le_one.2 (card_le_one_iff.2 fun α γ => shapedRow_ext (funext fun s => 
      (show α.1.1 s = none by simpa using α.2.2 s).trans (show γ.1.1 s = none by simpa using γ.2.2 s).symm))
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_two] at k₃
    rw [div_le_iff₀ (show 0 < c.lg j from p), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left k₃ (Nat.cast_nonneg _)).trans (mul_le_of_le_one_left (mul_nonneg (by positivity) (le_of_lt p)) k₄))
  rw [norm_sq_carrier_eq z.H z.I sl_one (inj p1_inj), norm_sq_carrier_eq z.H z.I sl_one (inj p1_inj)]
  linarith [sq_nonneg (nrm (pp v (ce H.N (fun _ => H.N) (ra c (p1 g δ 0 0 x')) 1)))]
omit Z W V Q W' in
theorem arrow_and_box_eq (Y : LongMapThirdCondition v) (l : a ≤ δ) (d : ∀ᶠ j in c.UU, μ j ∣ H.N j) (n : x ≠ x') (m : ∀ x, k1 v H.N μ 0 a x True ∈ CarrierDomain v H.e' H.u' H.M') {y y'} (e : y = H.hi (k1 v H.N μ 0 a x True))
    (e' : y' = H.hi (k1 v H.N μ 0 a x' True)) : Arr (H.G false 0 a x x') (H.r y') (H.r y) ∧ H.r y' ⊞₂ H.G false 0 a x x' (H.r y') = H.r y' ⊞₂ H.r y := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := Y _ _ 0 a x x' _ _ (H.pw z) d n rfl rfl
  have r := rl0 z H.L'.l0
  have o := (Jj.iso false 0 (by omega) a l x x' n).2 rfl
  have t : ∀ w ∈ CarrierDomain v H.e' H.u' H.M', matrixMovePoint v (aD 0 a x x') w ∈ K₁ v → H.G false 0 a x x' (H.r (H.hi w)) = H.r (H.hi (matrixMovePoint v (aD 0 a x x') w)) := fun w m k =>
    (o.2 _ (r.fam w m)).symm.trans (congrArg _ (r.cen _ w m a₁ k).2.symm)
  have b : ∀ w ∈ CarrierDomain v H.e' H.u' H.M', ∀ w' ∈ CarrierDomain v H.e' H.u' H.M', H.r (H.hi w) ⊞₂ H.r (H.hi w') = H.r (H.hi (w ⊞₂ w')) := fun w m w' m' =>
    (map_box_of_mem₂ Jj.see (r.fam w m) (r.fam w' m')).symm.trans (congrArg _ (r.box m m').symm)
  have s := r.see.cn.box (m x') (m x)
  subst e e'
  exact ⟨⟨o.1, (Jj.see.ip (r.fam _ (m _)) (r.fam _ (m _))).trans ((r.see.ip (m _) (m _)).trans a₃.perp), by rw [t _ (m x) (a₃.fix.symm ▸ (m x).1), a₃.fix],
    by rw [b _ (m x') _ (m x), t _ s (a₃.sum.symm ▸ s.1), a₃.sum]⟩, by rw [t _ (m x') a₂, b _ (m x') _ (r.cen _ _ (m x') a₁ a₂).1, a₄, b _ (m x') _ (m x)]⟩
omit W W' in
theorem thn (Y : LongMapThirdCondition v) (T : H.HasScalarTwist) (Ba : H.Bas) (En : H.End) {y : CarrierSpace v H.e} (hy : Car H.u H.M (letterAtom v H.N (Uz δ)) y) (i) :
    ∃ t z, IsConstantInFlatFrames v H.s.z H.o (H.s.bA v ℂ (colP i)) t ∧ c.bk.Val H.Ψ y z ∧ dist (c.S.op t z) z ≤ 4 * √(2 * δ) := by
  obtain ⟨𝒟, ρ, W₁, W₂, W'⟩ := T.2
  have W : Tw' H 𝒟 ρ := ⟨W₁, W₂⟩
  have n := TwoLevelData.nu (H := H) z
  have r := highLow_high_condition z H Q
  have r₁ := highLow_low_condition z H Q T
  have x₀ := fun x => mem_domain_and_reading_eq z H.L'.l0 (rowCarrier_mem_hull z p1_inj) (con_base (N := H.N) (μ := H.N) (x := x) (B := True) z.H z.I z.Mo)
  have mh := fun i l => chain_source_mem_domain (i := i) z Z l n.hi _ _ (H.L'.mono (by omega))
  have p₁ : ∀ μ i a, ∀ x ≥ 2, k1 v H.N μ i a x True ∈ CarrierDomain v H.e' H.u' H.M' → H.hi (k1 v H.N μ i a x True) ∈
      AdmissiblePoints {t | ∃ i ≤ 2 * δ, t = H.lo (kc v H.N (ms δ H.N H.R H.R) (cond true δ 0) i (i % 2))} := fun μ i a x o m => ⟨r.fam _ m, by
    rintro _ ⟨i, l, rfl⟩
    exact (inner_lift_eq_zero_of_ne z H.L.l0 H.L'.l0 H.le.1 (chain_target_mem_domain z Z l _) m ((Nat.mod_lt _ two_pos).trans_le o).ne).ge⟩
  have p₂ : ∀ μ i a, ∀ x ≥ 2, k1 v H.N μ i a x True ∈ CarrierDomain v H.e' H.u' H.M' → H.hi (k1 v H.N μ i a x True) ∈
      AdmissiblePoints {t | ∃ i ≤ 2 * δ, t = H.hi (kc v H.N (ms δ H.N H.R' H.R') (cond false δ 0) i (i % 2))} := fun μ i a x o m => ⟨r.fam _ m, by
    rintro _ ⟨i, l, rfl⟩
    exact ((r.see.ip (mh i l _) m).trans (rowCarrier_sum_elim_and_inner_eq_zero z.H z.I (sum_elim_injective_of_ne p1_inj p1_inj fun _ _ => ((Nat.mod_lt _ two_pos).trans_le o).ne)).2).ge⟩
  have e₀ := fun x => (kc0 (v := v) (N := H.N) (R := H.R') (R' := H.R') (x := x) 0).trans (k1_eq rfl (mul_zero 2) (zero_add δ) rfl)
  obtain ⟨a₁, A₁⟩ := run (β := true) z Z W Jj V Q W' r₁ le0 n.lo (fun i l => chain_target_mem_domain z Z l) rfl p₁ (fun x o =>
    ((kc0 (v := v) (N := H.N) (R := H.R) (R' := H.R) (x := 0) δ).trans (k1_eq rfl rfl (two_mul δ).symm rfl)).symm ▸ Ba x 0 (by omega)) le_rfl 2 le_rfl
  obtain ⟨a₂, A₂⟩ := run (β := false) z Z W Jj V Q W' r (lt' H.le.1 le0) n.hi mh rfl p₂ (fun x o =>
    (arrow_and_box_eq z Jj Y le_rfl (n.hi.cell.mono fun _ a => a.1) (by omega) (fun x => Set.mem_of_eq_of_mem (e₀ x).symm (mh 0 (by omega) x)) rfl (congrArg _ (e₀ 0))).1) le_rfl 2 le_rfl
  have b := fun {𝒯} => mem_higherCopyPoints_of_two_le (𝒯 := 𝒯) z (membership_relation_twist z W) le_rfl p1_inj a₁.1
  have b' := fun {𝒯} => mem_higherCopyPoints_of_two_le (𝒯 := 𝒯) z r.toRl le_rfl p1_inj (x₀ 2).1
  have P₁ := (perp1 (𝒯 := {t | ∃ i ≤ 2 * δ, t = H.lo (kc v H.N (ms δ H.N H.R H.R) (cond true δ 0) i (i % 2))}) z r₁.toRl le_rfl
    (Nat.mod_lt (2 * δ) two_pos) (chain_target_mem_domain z Z le_rfl _) ⟨_, le_rfl, rfl⟩ (A₁ := ∅) (by simp)).mono le_rfl
    (Set.pair_subset (.inr (b a₁.2 fun _ => le_rfl)) (.inr (b' (p₁ _ _ _ 2 le_rfl (x₀ 2).1) fun _ => le_rfl)))
  have P₂ := (perp1 (𝒯 := {t | ∃ i ≤ 2 * δ, t = H.hi (kc v H.N (ms δ H.N H.R' H.R') (cond false δ 0) i (i % 2))}) z r.toRl le_rfl
    (Nat.mod_lt (2 * δ) two_pos) (mh _ le_rfl _) ⟨_, le_rfl, rfl⟩ (A₁ := ∅) (by simp)).mono le_rfl
    (Set.pair_subset (.inr (b' (p₂ _ _ _ 2 le_rfl (x₀ 2).1) fun _ => le_rfl)) (.inr (b a₂.2 fun _ => le_rfl)))
  have n₁ := (membership_relation_twist z W).see.nrm _ a₁.1
  have f := a₁.2.1
  have t₁ : H.lo (kc v H.N (ms δ H.N H.R H.R) δ (2 * δ) (2 * δ % 2)) = lf H.e' y := by
    have m := chain_target_mem_domain (H := H) z Z le_rfl (2 * δ % 2)
    rw [chain_top_eq z n.lo, Nat.mul_mod_right, En.1] at m ⊢
    exact congrArg (lf H.e') (carrier_unique z H.L.l0 (isCarrier_carrier m) hy)
  have t₂ : kc v H.N (ms δ H.N H.R' H.R') 0 (2 * δ) (2 * δ % 2) = k1 v H.N H.N 0 0 0 True := (chain_top_eq z n.hi 0).trans (k1_eq rfl rfl rfl (by omega))
  have t₃ := (congrArg (nrm · ^ 2) (k1_eq (μ := ms δ H.N H.R H.R' (2 * δ)) (i := 2 * 0 + 2 * δ % 2) (a := 0 + (δ - 2 * δ / 2)) rfl (by omega) (by omega) rfl)).trans_le (top_nrm (H := H) (x := 2) (x' := 0) z)
  have g : ∀ β, H.G β (2 * 0 + 2 * δ % 2) (0 + (δ - 2 * δ / 2)) 2 (2 * δ % 2) = H.G β 0 0 2 0 := fun _ => by congr <;> omega
  have h := arrow_and_box_eq z Jj Y (Nat.zero_le δ) (.of_forall fun _ => dvd_rfl) (two_ne_zero) (fun x => (x₀ x).1) rfl rfl
  rw [g, cond_true, t₁] at A₁
  rw [g, cond_false, t₂] at A₂
  rw [show H.lo _ = _ from t₁] at P₁
  rw [show k1 v _ _ _ _ _ True = _ from t₂] at P₂
  generalize ρ _ = y' at *
  have f₀ := fun x => r.fam _ (x₀ x).1
  have l : ∀ {A}, A ⊆ {y : CarrierSpace v H.e' | Fam H.e' y} → co A ⊆ _ := co_le Jj.see.cl Jj.see.cn
  have o := A₂.O h.2 (by simpa only [Set.image_pair, Set.image_singleton] using P₂.isoOn Jj.see.isoOn Jj.see.cn (l (Set.singleton_subset_iff.2 (f₀ 0))) (l (Set.pair_subset (f₀ 2) f)))
  rw [Jj.see.ip (f₀ 2) f, Jj.see.nrm _ (f₀ 0), r.see.nrm _ (x₀ 0).1] at o
  refine En.2 2 two_ne_zero y y' _ i hy f A₁ (by rwa [← En.1, ← (x₀ 2).2]) (Real.le_sqrt_of_sq_le ?_)
  have u : nrm (k1 v H.N H.N 0 0 2 True) ^ 2 = nrm (k1 v H.N H.N 0 0 0 True) ^ 2 := by
    rw [norm_sq_carrier_eq z.H z.I sl_one (inj p1_inj), norm_sq_carrier_eq z.H z.I sl_one (inj p1_inj), tendsto_nhds_unique (cell_limit_of_powerInCellRange (H.pw z) (inj p1_inj) (.of_forall fun _ _ => dvd_rfl))
      (cell_limit_of_powerInCellRange (H.pw z) (inj (p1_inj (x := 0))) (.of_forall fun _ _ => dvd_rfl))]
  rw [← En.1, ← (x₀ 2).2, dist_sq_eq, coneInner_comm, n₁]
  linarith [congrArg (· ^ 2) ((rl0 z H.L'.l0).see.nrm _ (x₀ 2).1)]
omit Z W Jj V Q W' in
theorem exists_highLow_data {u m} (L : Lev v e u M R R') (d : ∀ᶠ j in c.UU, N j ∣ AuxiliaryLevelNumber (c := c) R' (2 * δ) j ∧ c.μ () j ≤ N j * c.τ j ^ 2) (a : ScaleComparison c 8 M m) (b : ScaleComparison c 12 m R')
    (q : ∀ᶠ j in c.UU, R' j ≤ m j * c.τ j ^ 14 ∧ R' j * c.τ j ^ c.C ≤ c.Q j ^ (2 * k)) : (∀ᶠ j in c.UU, R' j ^ (2 * δ + 1) ∣ N j) ∧
    ∃ e' u' M', LevelScaleCondition v (4 * δ + 2) e' u' M' R' R' ∧ ScaleComparison c 1 u u' ∧ ScaleComparison c 4 u' m ∧ ScaleComparison c 4 m M' := by
  have u₁ : ScaleComparison c 4 (m / c.τ ^ 4) m := powerGap_iff_eventually_mul_pow_le.2 (.of_forall fun j => Nat.div_mul_le_self _ _)
  have u₀ : ScaleComparison c 1 u (m / c.τ ^ 4) := powerGap_iff_eventually_mul_pow_le.2 (((powerGap_iff_eventually_mul_pow_le.1 (lt' (i'' := 5) L.2.2.1 a)).and c.τ_pos).mono fun j q => (Nat.le_div_iff_mul_le (pow_pos q.2 _)).2 (le_of_eq_of_le (by ring) q.1))
  have u₂ : ScaleComparison c 4 m (m * c.τ ^ 4) := powerGap_iff_eventually_mul_pow_le.2 (.of_forall fun j => le_rfl)
  have u₃ : ScaleComparison c 2 (m * c.τ ^ 4) R' := powerGap_iff_eventually_mul_pow_le.2 ((powerGap_iff_eventually_mul_pow_le.1 (lt' (i'' := 6) b le0)).mono fun j q => le_of_eq_of_le (by simp only [Pi.mul_apply, Pi.pow_apply]; ring) q)
  have u₄ : Le' (c := c) c.C (R' ·) (c.Q · ^ (2 * k)) := q.mono fun j q => show (R' j : ℝ) * c.τ j ^ c.C ≤ c.Q j ^ (2 * k) by exact_mod_cast q.2
  have p : ∀ᶠ j in c.UU, 0 < (m / c.τ ^ 4) j ∧ R' j ≤ (m / c.τ ^ 4) j * c.τ j ^ 19 := by
    filter_upwards [powerGap_iff_eventually_mul_pow_le.1 u₀, th_num z.I L.1, c.τ_top.eventually_ge_atTop 2, q] with j a b t o
    have p := (Nat.mul_pos b.2.2.2.1 (pow_pos (by omega) _)).trans_le a
    have r : m j < c.τ j ^ 4 * ((m / c.τ ^ 4) j + 1) := Nat.lt_mul_div_succ _ (pow_pos (by omega) _)
    have : (m / c.τ ^ 4) j + 1 ≤ (m / c.τ ^ 4) j * c.τ j := by nlinarith
    exact ⟨p, o.1.trans ((Nat.mul_le_mul_right _ (r.le.trans (Nat.mul_le_mul_left _ this))).trans_eq (by ring))⟩
  have o := L.2.2.2.2.2.2.choose_spec
  obtain ⟨e', r⟩ := z.Mo.side (m / c.τ ^ 4) (((p.and o).and (powerGap_iff_eventually_mul_pow_le.1 (lt' (i'' := 0) u₁ b))).mono fun j q => ⟨q.1.1.1, le_trans (by simpa using q.2) q.1.2.2.2.1⟩)
  refine ⟨?_, e', _, _, ⟨⟨r, lt' L.1.2.1 u₀, lt' u₁ (lt' (i'' := c.C) b u₄)⟩, lt' L.2.1 u₀, lt' u₁ u₂, u₃, L.2.2.2.2.2.1, L.2.2.2.2.2.1, 19,
    (p.and o).mono fun _ q => ⟨q.1.2, le_rfl, q.2.2.2⟩⟩, u₀, u₁, u₂⟩
  filter_upwards [d, o, (LevelScaleCondition.num z.I L).1, (LevelScaleCondition.nn z.I L le_rfl).1, c.num, (c.τ_Q 2).lt, (LevelScaleCondition.num z.I L).2 0] with j d o n t w s p
  refine dvd_of_le_of_dvd_prime_pow c.std.1 ((pow_dvd_pow _ (by omega)).trans n.2.1) (d.1.trans t) ((Nat.pow_le_pow_right p.1 (by omega)).trans (o.2.2.2.trans ?_))
  have := (w.2.2.2.2.2 ()).1.trans (d.2.trans (Nat.mul_le_mul_left _ (s.le.trans (Nat.le_self_pow (n := c.lam) (by have := c.lam_ge; omega) _))))
  rw [two_mul c.lam, pow_add] at this
  exact Nat.le_of_mul_le_mul_right this (pow_pos (by omega) _)
omit z Z W Jj V Q W'
theorem map3Stmt_of (T : BasicLawsStatement) (U : MovesAndCarriersStatement) (Rg : PartsDef34) (Mo : CarrierOrthogonalityProperty) (O : CarrierOrthogonality) (J : JetProperty) (C : CarrierStatement) (Sd : IndexMapProposition)
    (p₁ : LongMapFirstPart) (p₂ : LongMapShearPart) (p₃ : ScalarTwistExists) (p₄ : TwistPowerCarriersExist) (p₅ : LongMapBaseCase) (p₆ : LongMapEndPart) : IndexMapStatement := ⟨32, fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [T k A dg 𝒮 𝒮₁, U k A dg 𝒮 𝒮₁, Rg k A dg 𝒮 𝒮₁, Mo k A dg 𝒮 𝒮₁, O k A dg 𝒮 𝒮₁, J k A dg 𝒮 𝒮₁, C k A dg 𝒮 𝒮₁, Sd k A dg 𝒮 𝒮₁, p₁ k A dg 𝒮 𝒮₁, p₂ k A dg 𝒮 𝒮₁,
    p₃ k A dg 𝒮 𝒮₁, p₄ k A dg 𝒮 𝒮₁, p₅ k A dg 𝒮 𝒮₁, p₆ k A dg 𝒮 𝒮₁] with C' T U Rg Mo O J C Sd p₁ p₂ p₃ p₄ p₅ p₆ K₀ n g Φ K _ l δ Ax _ _ c a₁ a₂ a₃ a₄ a₅ _ _ _ _ _ _ _ _
    v e u M R R' N y m I L d hy s b₁ b₂ b₃ o Ψ i j₁ j₂
  have z : CarrierHypotheses v := ⟨Rg _ _ _ c.toRc a₁ a₂ a₃ a₄, I, Mo _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v I, O _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v I, T _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v I,
    U _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v I⟩
  have J := J _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅
  have Sd := Sd _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v I
  have C := (C _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v I).2.2
  obtain ⟨q, e', u', M', L', le⟩ := exists_highLow_data z L d b₁ b₂ b₃
  let H : TwoLevelData v := ⟨e, e', u, M, R, R', u', M', m, N, s, o, Ψ, L, L', le, ⟨j₁, j₂⟩, (d.and q).mono fun _ a => ⟨a.1.1, a.2, a.1.2⟩⟩
  have p₁ := p₁ _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v z J Sd C H
  have p₂ := p₂ _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v z J Sd C
  have p₄ := p₄ _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v z J Sd C
  obtain ⟨t, x, k₁, k₂, k₃⟩ := thn z p₄.1 p₁ (p₂.2 H) p₂.1 p₄.2 (p₃ _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v z J Sd C H)
    (p₅ _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v z J Sd C p₂.1 p₄.1 H p₁ (p₂.2 H)) (p₆ _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ v z J Sd C p₂.1 H p₁ (p₂.2 H)) hy i
  exact ⟨t, x, ((Sd.col i).2 s o t).2 k₁, k₂, k₃.trans (Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith))⟩⟩

end TranscendenceDegreeOne.E.Ca
