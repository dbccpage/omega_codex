import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.InnerProductUpward
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.Freeness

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
  {ν ν' : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {h h' : c.IntegralMapPair} {p : σ → LetterRow g δ × ℕ} {X X' : Set ℕ} {f f' : ℕ → ℕ} {b i a x x' : ℕ} {y y' : Lt}
variable {e e' e₀ : BoxSides c.b c.V} {s' s₀ M' : ℕ → ℕ} {w w' : c.S.X (P v)} {q : SignedMove}
attribute [local instance] Und.met Und.had Und.cone
variable {S : Set (c.S.X (P v))} {F : c.S.X (P v) → CarrierSpace v e} {cp : TT g → ℕ} {o : ℕ}
variable (z : CarrierHypotheses v)
include z
section
variable (hi : i < 2 * δ) (L₀ : LevelScaleCondition v i e₀ s₀ M R R') (t : Stg v s₀ D m s R) (kc : Cell (c := c) R' (NN c R' (i + 1)) μ)
include hi L₀ t kc
theorem dn_num : (∀ᶠ j in c.UU, μ j * R j * m j ∣ NN c R' i j ∧ m j ∣ R j) ∧ Sml c R ∧ Sml c m ∧
    ∀ᶠ j in c.UU, μ j ∣ NN c R' i j ∧ ∀ u : TT g, νT (NN c R' i) μ R m u j ∣ NN c R' i j ∧ R j * μ j ≤ νT (NN c R' i) μ R m u j ∧ R' j ≤ νT (NN c R' i) μ R m u j := by
  obtain ⟨a, b⟩ := L₀.num z.I
  obtain ⟨d, n⟩ := L₀.nn z.I hi.le
  have q : ∀ᶠ j in c.UU, μ j * R j * m j ∣ NN c R' i j ∧ m j ∣ R j := by
    filter_upwards [a, n, kc, t.dv] with j a n kc u
    exact ⟨n.1 ▸ mul_dvd_mul (mul_dvd_mul kc.1 a.1) (u.trans a.1), u⟩
  have r := b.of (a.mono fun _ a => a.1)
  refine ⟨q, r, r.of t.dv, ?_⟩
  filter_upwards [q, pos_N d, kc, r 0] with j q p kc r
  exact ⟨(dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans q.1, fun u => have y := cellModulus_dvd_and_le p q.1 u; ⟨y.1, y.2, (kc.2.trans (Nat.le_mul_of_pos_left _ r.1)).trans y.2⟩⟩
theorem dn_cell (u : TT g) : Cell (c := c) R' (NN c R' i) (νT (NN c R' i) μ R m u) := (dn_num z hi L₀ t kc).2.2.2.mono fun _ q => ⟨(q.2 u).1, (q.2 u).2.2⟩
variable (ci : Injective cp) (cx : ∀ t, cp t ≠ x) (B : Prop)
include ci cx
theorem downMove_admissible_and_isFixedByMove (u) : (freenessAuxTerm i cp x u).IsAdmissibleMove δ ∧ IsFixedByMove v (freenessAuxTerm i cp x u) M (w1 v (NN c R' i) μ R m i cp B x) := have q := dn_num z hi L₀ t kc
  ⟨admissible_single_move (cx u).symm (by omega), fixed_by_move z.H z.I z.Mo (L₀.nn z.I hi.le).1 (sum_elim_injective_of_ne (pT_inj ci) p1_inj fun α _ => cx α.1) (cx u) L₀.2.2.2.1 q.2.1
    (q.2.2.2.mono fun j q => by rintro (α | α); exacts [(q.2 _).1, q.1]) (by
      rintro (α | α) r e o
      exacts [⟨.inr ⟨r, o⟩, rfl, And.right, q.2.2.2.mono fun j q => (q.2 _).2.1⟩, (cx u e.symm).elim])⟩
variable (h₀ : FreenessStageCondition v R' i)
include h₀
omit cx in
theorem dn_w0 : w0 v (NN c R' i) μ R m i cp B ∈ CarrierDomain v e₀ s₀ M := rowCarrier_of_forall_single_mem z.H z.I (rl0 z L₀.l0).see.cn (B := fun u => u.2 = true ∧ B) (μ := νT (NN c R' i) μ R m) ci fun u => h₀ _ _ _ _ L₀ _ _ _ (dn_cell z hi L₀ t kc u)
theorem dn_of (L' : L0 v e' s' M') (b : ScaleComparison c 4 D s') (d : ScaleComparison c 0 D M) (u : Und v e' D) {y} (a : y = lf e' (cr e₀ s₀ M (w0 v (NN c R' i) μ R m i cp B))) :
    LowerBoundData (hE v e' (freenessAuxTerm i cp x) D) {y | Fam e' y} y u.f (u.act fun _ j => 1 + shiftedModulusData c m i cp x j) ∧
    u.f y ⊞₂ u.act (fun _ j => 1 + shiftedModulusData c m i cp x j) (u.f y) = u.pl (ind c.S (w1 v (NN c R' i) μ R m i cp B x)) ∧
    nrm (w1 v (NN c R' i) μ R m i cp B x) ^ 2 = 2 * nrm y ^ 2 := by
  have q := dn_num z hi L₀ t kc
  have m₀ := dn_w0 z hi L₀ t kc ci B h₀
  have r := rl1 z L₀.l0 L'.1 (lt' t.a b)
  have n := (nilpotentShift_family_property (U := Φ.E⁻¹) (z := fun _ => ⟨i + 1, i + 1, x⟩) (z' := fun t => ⟨i, i, cp t⟩) (fun t _ => cx t) q.2.2.1).1
  obtain ⟨a₁, a₂, a₃, a₄⟩ := dn_law z.H z.I z.Mo (L₀.nn z.I hi.le).1 hi ci cx (B := B) q.1 q.2.2.1 t.lg rfl rfl
  have f := gradedReading_lift_carrier_eq z L₀.l0 L'.1 u t.a b d m₀
  have ok := fun u => (downMove_admissible_and_isFixedByMove z hi L₀ t kc ci cx B u).1
  subst a
  exact ⟨⟨(z.Mo.cone _ _ L'.1).2, (z.Mo.cone _ _ L'.1).1, r.fam _ m₀, fun y a => ⟨(u.lip y y 0 a a).1, fun y' a' => (u.lip y y' 0 a a').2.2⟩, (u.act_isometry_compatible _ n).1,
    fun y a => underlying_act_fixes z L' u _ (fun u => ⟨ok u, fun _ => cx u⟩) b t.d q.2.2.1 a.1 ((mem_fixedSet_iff_forall_fixed_move z L' ok (lt' t.w le0) b).1 a.2),
    by rw [f, underlying_act_induced z u n]; exact (((underlying_reading_on_hull z u).ip m₀.1 a₁).trans a₂).le⟩,
    by rw [f, underlying_act_induced z u n, ← a₄]; exact ((underlying_reading_on_hull z u).isoOn.2 _ m₀.1 _ a₁).2.symm, a₃.trans (by rw [← r.see.nrm _ m₀])⟩
theorem dn_w1 (L : L0 v e s M) : w1 v (NN c R' i) μ R m i cp B x ∈ CarrierDomain v e s M := by
  obtain ⟨u⟩ := z.U e s D L.1 t.w t.b
  have j₁ := sum_elim_injective_of_ne (pT_inj (g := g) (δ := δ) (i := i) (a := i) ci) (p1_inj (i := i + 1) (a := i + 1) (x := x)) fun α _ => cx α.1
  obtain ⟨m₁, a⟩ := mem_domain_and_carrier_eq_lift z L₀.l0 L (lt' t.a t.b) (dn_w0 z hi L₀ t kc ci B h₀)
  obtain ⟨d, -, n⟩ := dn_of z hi L₀ t kc ci cx B h₀ L t.b (lt' t.b L.2.1) u a
  have j := rowCarrier_sum_elim_and_inner_eq_zero (N := NN c R' i) (ν := fun q => νT (NN c R' i) μ R m q.1) (ν' := fun _ => μ) (B := fun q => q.1.2 = true ∧ B) (B' := fun _ => B) z.H z.I j₁
  have := fun α => d.down (reading_lower_part z L α) (fun _ a => a.1) (isCarrier_carrier m₁).1 (lower_part_of_fixed_by_moves z L (downMove_admissible_and_isFixedByMove z hi L₀ t kc ci cx B) (lt' t.w le0) t.b (rowCarrier_mem_hull z j₁) α)
    (by rw [(isCarrier_carrier m₁).2, (reading_placement z L α).ip m₁.1 (rowCarrier_mem_hull z j₁), j.1, HadamardCones.inner_box_self₄, j.2, add_zero, (rl0 z L).see.nrm _ m₁])
    (by rw [(reading_placement z L α).nrm _ (rowCarrier_mem_hull z j₁), n])
  obtain ⟨α⟩ := ex_at z L
  exact ⟨rowCarrier_mem_hull z j₁, _, (this α).1.1, fun β => (this β).2.1⟩
end
theorem dn_drop (d : IsPowerInCellRange (c := c) N) (ci : Injective cp) (cx : ∀ t, cp t ≠ x) (q : ∀ t, cp t < b) (q' : x < b) (B : Prop) : InClosedConvexHull (fun a => km v N (Sum.elim (fun q => νT N μ R m q.1) fun _ => μ)
    (ra c (Sum.elim (pT g δ i i cp) (p1 g δ (i + 1) (i + 1) x))) (Sum.elim (fun q => q.1.2 = true ∧ B) fun _ => B) (sh c (Set.range cp) (sp b a) 1)) (k1 v N μ (i + 1) (i + 1) x B) :=
  drop (ν := Sum.elim (fun q => νT N μ R m q.1) fun _ => μ) (B := Sum.elim (fun q => q.1.2 = true ∧ B) fun _ => B) (X := Set.range cp)
    (p := Sum.elim (pT g δ i i cp) (p1 g δ (i + 1) (i + 1) x)) (i₁ := Sum.inr) (i₂ := Sum.inl) z.H z.I rl d (sum_elim_injective_of_ne (pT_inj ci) p1_inj fun α _ => cx α.1) (by rintro (α | α); exacts [q _, q']) (Set.forall_mem_range.2 q) (fun _ ⟨t, e⟩ => cx t e) fun α => ⟨α.1, rfl⟩
theorem dn_mod (hi : i < 2 * δ) (L : LevelScaleCondition v o e s M R R') (k : Cell (c := c) R' (NN c R' (i + 1)) μ) (q : x < b) (B : Prop) :
    InClosedConvexHull (fun a => km v (NN c R' i) (fun _ => μ) (ra c (p1 g δ (i + 1) (i + 1) x)) (fun _ => B) (sh c {x} (sp b a) (uN (NN c R' (i + 1))))) (k1 v (NN c R' (i + 1)) μ (i + 1) (i + 1) x B) :=
  modn z.H z.I (L.nn z.I hi.le).1 (((L.nn z.I hi.le).2.and k).mono fun _ a => ⟨a.1.1 ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _, fun _ => a.2.1⟩) p1_inj fun _ => ⟨q, rfl⟩
theorem dn_half (hi : i < 2 * δ) (h₀ : FreenessStageCondition v R' i) (L : LevelScaleCondition v (i + 1) e s M R R') (k : Cell (c := c) R' (NN c R' (i + 1)) μ) (x B) : k1 v (NN c R' i) μ (i + 1) (i + 1) x B ∈ CarrierDomain v e s M := by
  obtain ⟨e₀, s₀, D, m, L₀, t⟩ := L.step z
  have cx := fun t : TT g => (freshCopy_bounds (x := x) t).1.ne'
  exact ((rl0 z L.l0).ch z (sum_elim_injective_of_ne (pT_inj freshCopy_injective) p1_inj fun α _ => cx α.1) (dn_w1 z hi L₀ t k freshCopy_injective cx B h₀ L.l0) boundedMultiplier_one (Set.forall_mem_range.2 fun t => (freshCopy_bounds t).2)
    (dn_drop z (L.nn z.I hi.le).1 freshCopy_injective cx (fun t => (freshCopy_bounds t).2) (by omega) B)).1
theorem dw (i : ℕ) (hi : i ≤ 2 * δ) : FreenessStageCondition v R' i := by
  induction i with
  | zero => exact fun e s M R L x μ B _ => (mem_domain_and_reading_eq z L.l0 (rowCarrier_mem_hull z p1_inj) (con_base z.H z.I z.Mo)).1
  | succ i ih => exact fun e s M R L x μ B k => ((rl0 z L.l0).ch z p1_inj (dn_half z hi (ih (by omega)) L k x B) (upperBound_of_modulus_lt_pow ((L.nn z.I (by omega)).2.mono fun _ a => a.2.2))
      (fun _ a => a ▸ Nat.lt_succ_self x) (dn_mod z hi L k (Nat.lt_succ_self x) B)).1
theorem down : Down v := fun e s M R R' L i hi x μ k => by
  rw [kap_eq z.H z.I]; exact (dw z i hi e s M R (LevelScaleCondition.mono L (by omega)) x μ True k).2
theorem up_step {i' a' μ'} (G : Prg δ Φ.E i a i' a') (L : LevelScaleCondition v (o + 1) e s M R R') (h₀ : ∀ e₀ s₀, LevelScaleCondition v o e₀ s₀ M R R' → ∀ x, k1 v N μ i a x True ∈ CarrierDomain v e₀ s₀ M) (d : IsPowerInCellRange (c := c) N)
    (q : ∀ᶠ j in c.UU, μ' j = R j * μ j ∧ μ' j ∣ N j ∧ R j ∣ μ j) (x) : k1 v N μ' i' a' x True ∈ CarrierDomain v e s M := by
  obtain ⟨e₀, s₀, D, m, L₀, t⟩ := L.step z
  obtain ⟨ok, U, φ, φi, φe⟩ := G
  obtain ⟨u⟩ := z.U e s D L.1 t.w t.b
  obtain ⟨f, fi⟩ := exists_injective_nat (ℕ × TT g)
  have ci : Injective fun t => x + 1 + f t := (add_right_injective _).comp fi
  have cx : ∀ t, x + 1 + f t ≠ x := fun t => by omega
  have sR := (L.num z.I).2.of ((L.num z.I).1.mono fun _ a => a.1)
  rw [← near_zero_eq_domain z L.l0]
  refine ⟨rowCarrier_mem_hull z p1_inj, fun ε p => ?_⟩
  obtain ⟨J, l⟩ := exists_nat_gt ((card (ShapedRows g δ i' a') * (4 * c.lam : ℕ) : ℝ) / (ε / 2) ^ 2)
  have J0 : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) l
  have j₁ := upwardPosition_injective (g := g) (δ := δ) (i := i) (a := a) (i' := i') (a' := a') (J := J) ci cx
  have m₀ : wU v N 1 μ i a i' a' x J (fun t => x + 1 + f t) ∈ CarrierDomain v e₀ s₀ M := Set.mem_of_eq_of_mem (rowCarrier_sum_elim_and_inner_eq_zero z.H z.I j₁).1 <| (rl0 z L₀.l0).see.cn.box
    (mem_domain_and_reading_eq z L₀.l0 (rowCarrier_mem_hull z p1_inj) (con_full z.H z.I z.Mo d)).1 (rowCarrier_of_forall_single_mem (cp := fun t : Fin J × TT g => x + 1 + f (t.1, t.2)) z.H z.I (rl0 z L₀.l0).see.cn (μ := fun _ => μ) (B := fun _ => True)
      (fun _ _ e => have e := Prod.ext_iff.1 (ci e); Prod.ext (Fin.ext e.1) e.2) fun _ => h₀ _ _ L₀ _)
  obtain ⟨m₁, a₁⟩ := mem_domain_and_carrier_eq_lift z L₀.l0 L.l0 (lt' t.a t.b) m₀
  have n := fun b => (nilpotentShift_family_property (U := U) (z := fun t => ⟨i, a, x + 1 + f (b, t)⟩) (z' := fun _ => ⟨i', a', x⟩) (fun _ _ => (cx _).symm) (sR.of t.dv)).1
  obtain ⟨k₁, k₂⟩ := up_law (J := J) z.H z.I z.Mo d φi φe ci cx ((q.and t.dv).mono fun _ q => ⟨q.1.1, q.1.2.1, q.2, q.2.trans q.1.2.2⟩) (sR.of t.dv) t.lg fun _ => rfl
  have := fun α => up_count (E := hE v e (fun t : Fin J × TT g => [(1, ⟨i, a, x + 1 + f (t.1, t.2)⟩, ⟨i', a', x⟩)]) D) (τ := α.pl (wU v N μ' μ i a i' a' x J fun t => x + 1 + f t))
    (reading_lower_part z L.l0 α) (isCarrier_carrier m₁).1 (lower_part_of_fixed_by_moves z L.l0 (fun t => ⟨ok _ _ (cx _), fixed_by_move z.H z.I z.Mo d j₁ (cx _).symm L.2.2.2.1 sR
      (q.mono fun j q => by rintro (α | α); exacts [q.2.1, (dvd_mul_left _ _).trans (q.1 ▸ q.2.1)]) (by
        rintro (α | α) r e o
        exacts [⟨.inr (t, ⟨r, o⟩), rfl, id, q.mono fun j q => q.1.ge⟩, (cx _ e).elim])⟩) (lt' t.w le0) t.b (rowCarrier_mem_hull z j₁) α)
    (by rw [(isCarrier_carrier m₁).2, (reading_placement z L.l0 α).ip m₁.1 (rowCarrier_mem_hull z j₁), inner_upward_eq_norm_sq z.H z.I ci cx, (reading_placement z L.l0 α).nrm _ (rowCarrier_mem_hull z j₁)]) (lo := u.f) (D := {y | Fam e y})
    (fun y a => ⟨(u.lip y y 0 a a).1, fun y' a' => (u.lip y y' 0 a a').2.2⟩) (fun _ a => a.1) (Nat.cast_pos.1 J0)
    (fun b l => ⟨(u.act_isometry_compatible _ (n b)).1, fun y a => underlying_act_fixes z L.l0 u _ (fun _ => ⟨ok _ _ (cx _), fun _ => (cx _).symm⟩) t.b t.d (sR.of t.dv) a.1
      fun r => (mem_fixedSet_iff_forall_fixed_move z L.l0 (fun _ => ok _ _ (cx _)) (lt' t.w le0) t.b).1 a.2 (⟨b, l⟩, r)⟩) (ε := (ε / 2) ^ 2) (by
      simp only [a₁, gradedReading_lift_carrier_eq z L₀.l0 L.1 u t.a t.b (lt' t.b L.2.2.1) m₀, underlying_act_induced z u (n _)]
      rw [← reading_boxSum (underlying_reading_on_hull z u) k₁, (underlying_reading_on_hull z u).nrm _ ((c.isCone_boundCone _ _).boxSum k₁), (reading_placement z L.l0 α).nrm _ (rowCarrier_mem_hull z j₁)]
      rw [div_lt_iff₀ (by positivity)] at l
      nlinarith [mul_le_mul_of_nonneg_left l.le J0.le])
  obtain ⟨α⟩ := ex_at z L.l0
  have r : wU v N μ' μ i a i' a' x J (fun t => x + 1 + f t) ∈ NearCarrierSet v e s M (ε / 2) := ⟨rowCarrier_mem_hull z j₁, fun ε' p' => ⟨_, (this α).1, fun β =>
    ((pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (this β).2).trans p'.le⟩⟩
  obtain ⟨b, w⟩ := (Set.finite_range fun α => (upwardIndexFamily g δ i a i' a' x J (fun t => x + 1 + f t) α).2).bddAbove
  have w := fun α => Nat.lt_succ_of_le (w ⟨α, rfl⟩)
  have o : ∀ y ∈ Set.Iio (b + 1) \ {x}, y < b + 1 := fun _ a => a.1
  refine (drop (ν := Sum.elim (fun _ => μ') fun _ => μ) (B := Sum.elim (fun _ => True) fun _ => True) z.H z.I lr d j₁ w o (fun _ a => a.2 rfl) (fun α => ⟨w _, cx _⟩) _ (cc_nr z L.l0 (ε / 2)) fun n => ?_).2 ε (half_lt_self p)
  have s := sh_sl (boundedMultiplier_one (c := c)) (spareCopy_notMem (a := n) o)
  have y := carrierMove_carrier_one (N := N) (ν := Sum.elim (fun _ => μ') fun _ => μ) (B := Sum.elim (fun _ => True) fun _ => True) z.H z.I z.Mo s (inj j₁)
  exact Set.mem_of_eq_of_mem y.symm (nr_mv z L.l0 (sh_cen boundedMultiplier_one (spareCopy_notMem o)) r (Set.mem_of_eq_of_mem y (cellPoint_mem₂ z.H z.I s (inj j₁))))
theorem chainToWeightZero_upward : ChainToWeightZero v := fun e s M R R' N L n i hi x => by
  have a := ((LevelScaleCondition.num z.I L).1.and ((LevelScaleCondition.num z.I L).2 0)).and (LevelScaleCondition.nn z.I L le_rfl).2
  have d := (LevelScaleCondition.nn z.I L le_rfl).1
  rw [show NN c R' (2 * δ) = N from n.symm] at a d
  have : ∀ e s, LevelScaleCondition v (2 * δ + i) e s M R R' → ∀ x, k1 v N (fun j => N j / R j ^ (2 * δ - i)) (2 * δ + i % 2) (2 * δ - i / 2) x True ∈ CarrierDomain v e s M := by
    induction i with
    | zero =>
      subst n
      refine fun e s L x => dw z _ le_rfl e s M R L x _ _ ((a.and (pos_N d)).mono fun j ⟨a, p⟩ => ?_)
      have := (mul_dvd_mul_right (pow_dvd_pow_of_dvd a.1.1.1 (2 * δ)) (R' j)).trans a.2.2.1
      exact ⟨Nat.div_dvd_of_dvd ((dvd_mul_right _ _).trans this), (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).2 (Nat.le_of_dvd p (mul_comm (R' j) _ ▸ this))⟩
    | succ i ih =>
      refine fun e s L => up_step z ?_ L (ih (by omega)) d (a.mono fun j a => ?_)
      · rcases Nat.mod_two_eq_zero_or_one i with o | o
        · rw [show 2 * δ + (i + 1) % 2 = 2 * δ + i % 2 + 1 by omega, show (i + 1) / 2 = i / 2 by omega]; exact progression_rise (by omega) (by omega)
        · rw [show 2 * δ + i % 2 = 2 * δ + (i + 1) % 2 + 1 by omega, show 2 * δ - i / 2 = 2 * δ - (i + 1) / 2 + 1 by omega]
          exact progression_fall (by omega) (by omega) c.E_unit ⟨0, by have := c.std.2.2.2.2; omega⟩
      · obtain ⟨w, e⟩ := (pow_dvd_pow (R j) (show 2 * δ - (i + 1) + 2 ≤ 2 * δ + 1 by omega)).trans ((pow_dvd_pow_of_dvd a.1.1.1 _).trans a.2.2.1)
        have p : 0 < R j := by omega
        rw [show 2 * δ - i = 2 * δ - (i + 1) + 1 by omega, Nat.div_eq_of_eq_mul_right (k := R j * w) (pow_pos p (2 * δ - (i + 1) + 1)) (e.trans (by ring)),
          Nat.div_eq_of_eq_mul_right (k := R j * (R j * w)) (pow_pos p (2 * δ - (i + 1))) (e.trans (by ring))]
        exact ⟨rfl, ⟨R j ^ (2 * δ - (i + 1)), e.trans (by ring)⟩, dvd_mul_right _ _⟩
  rw [kap_eq z.H z.I]; exact (this e s (LevelScaleCondition.mono L (by omega)) x).2

end TranscendenceDegreeOne.E.Ca
