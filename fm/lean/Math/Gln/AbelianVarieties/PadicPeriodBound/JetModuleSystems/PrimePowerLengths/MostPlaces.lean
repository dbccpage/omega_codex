import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.HeightSubmodularity
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NormalisedLength
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedDistanceUltraproducts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical ValLat PeriodBoundConeSystems.Gw PeriodBoundGradedLattices.Gr PeriodBoundJetGap.Gq
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
namespace Ww
section
open PeriodBoundGradedLattices.Gd
variable {α : Type 1} {N : Type} [RkLat N] {𝓜 : Filter α} [CountableInterFilter 𝓜] {K : Set N} {G : α → Type} [∀ v, RkLat (G v)]
theorem most_eq' (e e' : ∀ v, LengthPreservingMonotoneMap N (G v)) (h : ∀ a ∈ K, ∀ᶠ v in 𝓜, (e v).f a = (e' v).f a) {x : Fil N} (hx : ∀ a, x.step a ∈ cl K) :
    ∀ᶠ v in 𝓜, (e v).fil x = (e' v).fil x := by
  obtain ⟨D, s, c, d⟩ := sep hx
  exact ((eventually_countable_ball c).2 fun a ha => h a (s ha)).mono fun v k => Fil.ext (funext fun a => Gw.eq_cl _ _ k (d a))
theorem most_dist' {G' : Type} [RkLat G'] (e : ∀ v, LengthPreservingMonotoneMap N (G v)) (e' : LengthPreservingMonotoneMap N G')
    (h : ∀ a ∈ K, ∀ b ∈ K, ∀ᶠ v in 𝓜, val ((e v).f a ⊔ (e v).f b) = val (e'.f a ⊔ e'.f b)) {x y : Fil N} (hx : ∀ a, x.step a ∈ cl K)
    (hy : ∀ a, y.step a ∈ cl K) : ∀ᶠ v in 𝓜, dist ((e v).fil x) ((e v).fil y) = dist (e'.fil x) (e'.fil y) := by
  obtain ⟨D, s, c, d⟩ := sep hx
  obtain ⟨D', s', c', d'⟩ := sep hy
  exact ((eventually_countable_ball c).2 fun a ha => (eventually_countable_ball c').2 fun b hb => h a (s ha) b (s' hb)).mono fun v k =>
    le_antisymm (dist_le_cl _ _ (fun a ha b hb => (k a ha b hb).le) d d') (dist_le_cl _ _ (fun a ha b hb => (k a ha b hb).ge) d d')
end
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} (m : LevelwiseModuleStructure W.L) {ι κ : ExponentialSizeIndexSets b} {d : ℕ → ℕ}
def WindowAuxiliaryData {v : Win F} (o : PrimePowerQuotientRing v d) := ∀ j, OneLevelWindow (v j) (d j) (m.mo j) (o.ρ j)
section
variable {m} {v : Win F} {o : PrimePowerQuotientRing v d} (w : WindowAuxiliaryData m o)
def WindowAuxiliaryData.S : UltrafilterModuleSystem b o.O fun _ => GG Name := UltrafilterModuleSystem.of b (fun j => (w j).α) fun j => (w j).mass
def WindowAuxiliaryData.D : DgL m w.S o.ρ where
  r j := (w j).r
  preserves_length j := (w j).preserves_length
  r_map j := (w j).r_map
  r_act j := (w j).r_act
  v ι j := m.ms.vm w.S ((w j).r _) ((w j).preserves_length _)
  e_v _ := w.S.e.apply_symm_apply _
theorem WindowAuxiliaryData.e_v {j} (x : W.L.T ι j) : w.S.e ((w.D.v ι j).f x) = (w j).r _ (m.e x) := w.D.e_v x
end
variable (d) in
theorem most_of {H : ℕ → ℝ} (f : ∀ j, Plc (F.L j) → ℝ) (f0 : ∀ j v, 0 ≤ f j v) (C : ℝ) (h : ∀ᶠ j in (b.U : Filter ℕ),
    ∀ Q : Finset (Plc (F.L j)), ∑ v ∈ Q, Real.log v.p.1 * f j v ≤ C * (H j * card (ι.ι j × B (F.L j)))) :
    ∀ᶠ v in Most b F fun j => H j / (d j : ℕ), Tendsto (fun j => (card (ι.ι j) : ℝ)⁻¹ * (cw (v j) (d j) * f j (v j))) b.U (𝓝 0) :=
  Filter.CountableGenerateSets.basic ⟨fun j v => (card (ι.ι j) : ℝ)⁻¹ * (cw v (d j) * f j v),
    ⟨fun j v => mul_nonneg (by positivity) (mul_nonneg (levelWeight_nonneg _ _) (f0 j v)), C, h.mono fun j h Q => by
      have g : (0 : ℝ) < card (B (F.L j)) := Nat.cast_pos.2 card_pos
      have n := ι.pos j
      beta_reduce
      rw [Finset.sum_congr rfl (g := fun v => ((d j : ℝ)⁻¹ * (card (ι.ι j × B (F.L j)) : ℝ)⁻¹) * (Real.log v.p.1 * f j v)) fun v _ => by
        have := lq v
        rw [Plc.wt, Module.finrank_eq_card_basis (integralBasis _), cw, card_prod, Nat.cast_mul, div_mul_eq_div_div_swap, div_eq_mul_inv _ (d j : ℝ)]
        generalize (d j : ℝ)⁻¹ = u
        field_simp, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (h Q) (by positivity)).trans_eq ?_
      rw [div_eq_mul_inv, card_prod, Nat.cast_mul]
      generalize (d j : ℝ)⁻¹ = u
      field_simp⟩, rfl⟩
variable {H : ℕ → ℝ} (hH : Bud b H)
include hH
theorem chain_colength_small_at_most_primes (z : ∀ j, ℕ → A.M.Sub Unit) (n : ℕ → ℕ) (s : ∀ j i, z j i ∈ A.steps) (hn : ∀ j, n j * b.H₀ j ≤ 2 * H j)
    (c : ∀ j, ℕ → W.L.T ι j) (e : ∀ j i, c j i = (W.L.dsV ι j).f fun _ => z j i) (hc : ∀ j, PeriodBoundGradedLattices.Chn (c j) (n j)) {x y : ∀ j, W.L.T ι j} {C₁ C₂}
    (hx : ∀ᶠ j in (b.U : Filter ℕ), x j ∈ (W.g H ι).Low C₁ j) (hy : ∀ᶠ j in (b.U : Filter ℕ), y j ∈ (W.g H ι).Low C₂ j) :
    ∀ᶠ v in Most b F fun j => H j / (d j : ℕ), ∀ (o : PrimePowerQuotientRing v d) (w : WindowAuxiliaryData m o), Tendsto (fun j => PeriodBoundGradedLattices.jt (fun i => (w.D.v ι j).f (c j i)) (n j)
      ((w.D.v ι j).f (x j)) ((w.D.v ι j).f (y j)) - PeriodBoundGradedLattices.jt (c j) (n j) (x j) (y j)) b.U (𝓝 0) := by
  obtain ⟨Ta, ⟨C, Hl, Fl⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  obtain ⟨a, ha⟩ := GB.exists_eventually_size_bound W.small ι
  let δ := fun j v (p q : W.L.T ι j) => csW v (d j) (W.L.e p) (W.L.e q)
  refine (Ww.most_of d (ι := ι) (fun j v => ∑ i ∈ Finset.range (n j), (δ j v (x j ⊓ c j i) (c j (i + 1)) + δ j v (y j ⊓ c j i) (c j (i + 1)) +
    δ j v (x j ⊓ c j i ⊔ c j (i + 1)) (y j ⊓ c j i ⊔ c j (i + 1)))) (fun j v => Finset.sum_nonneg fun _ _ =>
      add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) (C₁ + C₂ + 16 * (1 + 40 * (C * a))) ?_).mono fun v t o w => ?_
  · filter_upwards [ha, hx, hy] with j u hx hy Q
    have C0 : 0 ≤ C := zero_le_one.trans Hl.one_le
    have o := b.ge j
    have a0 : 0 ≤ C * a := mul_nonneg C0 (nonneg_of_mul_nonneg_left u.cH (one_pos.trans_le o))
    have N0 : (0 : ℝ) ≤ card (ι.ι j × B (F.L j)) := Nat.cast_nonneg _
    have p0 := mul_nonneg (zero_le_one.trans o) N0
    have p1 := mul_nonneg a0 p0
    have t := height_telescope_chain (hc j) (w := fun p => A.Word (W.L.e p)) (fun p q k k' => by
        rw [W.L.e_sup, W.L.e_inf]; exact ⟨Arith.word_sup k k', Arith.word_inf k k'⟩) (fun p => HeightForForm dg (W.L.e p) (EmbeddingNormSqForm (F.L j) (ι.ι j)))
      (fun p q => ∑ v ∈ Q, Real.log v.p.1 * δ j v p q) (m := (1 + 40 * (C * a)) * (b.H₀ j * card (ι.ι j × B (F.L j))))
      (fun p q k k' => by
        rw [W.L.e_sup, W.L.e_inf]
        exact (Ww.sum_cs dg Q Ta Hl (st W p) k (st W q) k').trans (add_le_add le_rfl (by linarith [mul_le_mul_of_nonneg_left u.mu_le C0])))
      (fun p k => le_trans (by linarith) (u.lower C0 (Fl _) _ k))
      (fun i => by
        rw [e, W.L.lattice_directSum_eq]
        exact (GK.height_restriction_le Ta Hl (Fl _) u fun _ => s j i).imp_right fun k => k.trans (by linarith))
      (low' hH hx).1 (low' hH hy).1
    simp only [Finset.mul_sum, mul_add]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib] at t ⊢
    have q : (7 * n j + 2) * b.H₀ j ≤ 16 * H j := by nlinarith [hn j, hH j]
    have q' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q N0) (show 0 ≤ 1 + 40 * (C * a) by positivity)
    linarith [(low' hH hx).2, (low' hH hy).2]
  · refine squeeze_zero_norm (fun j => (abs_joinSum_sub_le (w.D.v ι j) (hc j) _ _).trans_eq ?_) (by simpa only [mul_zero] using t.const_mul 2)
    have k : ∀ p q, cs (w.D.v ι j) p q = (card (ι.ι j) : ℝ)⁻¹ * (cw (v j) (d j) * δ j (v j) p q) := fun p q => by
      rw [cs, w.S.val_e, w.S.val_e, OrderIso.map_sup, w.e_v, w.e_v, w.e_v, OrderIso.map_sup, ← mul_sub]
      exact congrArg _ (((w j).d_sup _ _ _).trans (by rw [m.ε_e, m.ε_e]; rfl))
    simp only [cj, k, ← mul_add, ← Finset.mul_sum]
theorem most_gr {n} {ρ : RenamingFamily ι} (f : Fib n ρ) {x : ∀ j, W.L.T ι j} {C₁} (hx : ∀ᶠ j in (b.U : Filter ℕ), x j ∈ (W.g H ι).Low C₁ j) :
    ∀ᶠ v in Most b F fun j => H j / (d j : ℕ), ∀ (o : PrimePowerQuotientRing v d) (w : WindowAuxiliaryData m o), Tendsto (fun j => d1 ((w.S.grV ι j (n j) (ρ j)).f ((w.D.v ι j).f (x j)))
      ((w.D.v ι j).f ((W.L.grV ι j (n j) (ρ j)).f (x j)))) b.U (𝓝 0) := by
  obtain ⟨Ta, ⟨C, Hl, Fl⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  obtain ⟨c, ha⟩ := GB.exists_eventually_size_bound W.small ι
  choose d' lt o _ using fun j => @cutGoal A _ _ (n j)
  refine (Ww.most_of d (ι := ι) (fun j v => Ww.dc v (d j) (d' j) (Nat.log 2 (card (ι.ι j)) + 1) (W.L.e (x j))) (fun j v => Ww.levelDefect_nonneg _ _ _)
    (C₁ + C * (2 * c) + (8 * c + 6) * (C * (64 * c))) ?_).mono fun v t _ w => ?_
  · filter_upwards [ha, hx] with j u hx Q
    obtain ⟨w, l⟩ := low' hH hx
    have C0 : 0 ≤ C := zero_le_one.trans Hl.one_le
    refine (Ww.sum_placeTerms_le_sum_log_mul dg Q (d' j) _ _ (st W _) w).trans ?_
    have t := height_cutTorsion_bound Ta Hl (Q := EmbeddingNormSqForm (F.L j) (ι.ι j)) (chartLaws_holds.pos _) (E := PeriodBoundGradedLattices.Gr.ev (d' j) _) numberFieldForm_coordProj_le (Q.image (·.p)) (Nat.log 2 (card (ι.ι j)) + 1) _ w
    have m := marg u (hH j) C0 (Nat.le_mul_of_pos_left _ four_pos)
    have lo := u.lower C0 (Fl _) _ (cuts_word (E := PeriodBoundGradedLattices.Gr.ev (d' j) _) (Nat.log 2 (card (ι.ι j)) + 1) w)
    have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left u.cH (one_pos.trans_le u.one)
    have hh : C * (2 * c * (b.H₀ j * card (ι.ι j × B (F.L j)))) ≤ C * (2 * c * (H j * card (ι.ι j × B (F.L j)))) := by
      gcongr; nlinarith [b.ge j, hH j]
    have p := mul_nonneg C0 (mu_nonneg (2 * card (ι.ι j × B (F.L j))))
    have p' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (card (ι.ι j)) + 1)) p
    linarith
  · refine squeeze_zero' (.of_forall fun _ => d1_nonneg _ _) (.of_forall fun j => ?_) (by simpa only [mul_zero] using t.const_mul 2)
    have k := (w j).gr (e := d' j) (s := ρ j) (fun a a' h => f j a a' (le_antisymm ((o j _ _).1 h.le) ((o j _ _).1 h.ge))) _ (m.e (x j))
      (heightTerm_top_of_lt_two_pow fun a => (lt j a).trans (Nat.lt_pow_succ_log_self one_lt_two _))
    rw [grR_congr (o j), grR_congr (o j), m.ε_e] at k
    rw [d1, w.S.val_e, w.S.val_e, OrderIso.map_sup, OrderIso.map_inf, w.S.e_gr _ _ _ (f j), w.e_v, w.e_v, m.e_gr _ _ _ (f j), ← mul_sub, mul_left_comm]
    exact mul_le_mul_of_nonneg_left k (by positivity)
theorem most_places_quasiInvertible (θ : Mat (fun j => 𝓞 (F.L j)) κ ι) (C₁ : ℝ) (q : IsQuasiIsomorphism₂ (k := F.L) fun j => up (θ j)) (s : ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C₁ * H j) (θ j)) :
    ∀ᶠ v in Most b F fun j => H j / (d j : ℕ), ∀ (o : PrimePowerQuotientRing v d) (w : WindowAuxiliaryData m o), w.S.AsymptoticMatrixCondition fun j => (θ j).map (o.ρ j) := by
  obtain ⟨Ta, ⟨C, Hl, Fl⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  obtain ⟨c, hc, hc'⟩ := ((GK.eventually_size_bound_atTop W.small ι).and (GK.eventually_size_bound_atTop W.small κ)).exists
  refine (Ww.most_of d (ι := ι) (fun j v => df (av v) (d j) (A.bar v.p (Arith.img (zM (θ j)) ⊤)) ((A.bar v.p ⊤).map (zM (θ j))))
    (fun _ _ => ENNReal.toReal_nonneg) (1 + |C₁| + c + 56 * (C * c)) ?_).mono fun v t o w => ?_
  · filter_upwards [hc, hc', s, q.sim.le] with j u u' s l Q
    have e : b.H₀ j ≤ H j := (le_self_pow₀ (b.ge j) two_ne_zero).trans (hH j)
    replace u := GK.heightBound_mono u le_rfl e
    replace u' := GK.heightBound_mono u' le_rfl e
    have C0 : 0 ≤ C := zero_le_one.trans Hl.one_le
    have tw : A.Word (⊤ : A.M.Sub (ι.ι j × B (F.L j))) := Word.top _
    obtain ⟨t, et, ht⟩ := GK.int_mat chartLaws_holds u u' s
    rw [← et, ← cast_integralMatrix_eq_rationalMatrix] at ht
    have g := Hl.gate _ _ _ _ _ tw (chartLaws_holds.pos _) (chartLaws_holds.pos _) ht
    have a₁ := u'.lower C0 (Fl _) _ (Arith.word_map (intCastMatrix₂ ℚ (zM (θ j))) tw)
    have a₂ := u.lower C0 (Fl _) _ (Arith.word_inf tw (Arith.word_comap (intCastMatrix₂ ℚ (zM (θ j))) Arith.word_bot))
    have a₃ := (GK.height_restriction_le Ta Hl (Fl _) u fun _ => A.top_mem_steps).2
    have a₄ := mul_le_mul_of_nonneg_left ((mu_mono (Nat.le_mul_of_pos_left _ two_pos)).trans (GK.mu2 u u')) C0
    have H0 := zero_le_one.trans u.one
    have a₅ := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self C₁) H0) (le_refl (c * H j)))
      ((length_map_le₆ (intCastMatrix₂ ℚ (zM (θ j))) (⊤ : A.M.Sub _)).trans (Wa.subobject_length_le_card₂ _)) (sub_length_nonneg _) (add_nonneg (by positivity) u.cH)
    have a₆ : (card (κ.ι j × B (F.L j)) : ℝ) ≤ 2 * card (ι.ι j × B (F.L j)) := by
      rw [card_prod, card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right l.1 (Nat.cast_nonneg _)
    have a₇ := mul_le_mul_of_nonneg_left a₆ (mul_nonneg C0 u.cH)
    rw [subobjectDirectSum_top (W := A.toLeveledPartitionPartyModel)] at a₃
    rw [(Ta.int _ _ tw).1] at g
    refine ((sum_map dg Q _ (fun _ => le_top) tw).trans (le_tau dg _ _ tw)).trans ?_
    linarith
  · refine UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨q.sim, ((IsQuasiIsomorphism₂.iff.1 q).2.add (t.congr fun j => (div_eq_inv_mul _ _).symm)).congr fun j => ?_⟩
    have k := (w j).d_map (θ j) ⊤
    rw [(w j).preserves_length, ← (m.mo j).rank, (w j).top, TopHomClass.map_top] at k
    rw [← k, w.S.rk_eq, sub_add_sub_cancel]; rfl
omit hH
theorem stp (c : Chain) (j i) : PeriodBoundGradedLattices.chn (A.F (c.x j)) (c.n j) i ∈ A.steps := by
  unfold PeriodBoundGradedLattices.chn; split_ifs; exacts [A.top_mem_steps, ⟨_, _, c.plus j, rfl⟩, A.bot_mem_steps]
section
variable {m} {v : Win F} {o : PrimePowerQuotientRing v d} (w : WindowAuxiliaryData m o) (c : Chain)
abbrev WindowAuxiliaryData.G := GrW w.S (fun j i => w.D.r j Unit (m.chn c j i)) fun j => 2 * c.n j
theorem ex_g (hG : LayerGroundStatement) : Nonempty (w.G c) := hG _ _ _ _ _ _ fun j => by
  have ch := PeriodBoundGradedLattices.Gd.isChain_filtrationChain (A.F (c.x j)) _ (c.pos j)
  refine ⟨⟨fun _ _ l => ((w j).r _).monotone (OrderHomClass.mono (m.mo j).up (ch.1 l)), ?_, ?_⟩,
    fun i => (w j).pure_reduction_of_word (o.surj j) (o.ker j) dg (o.pos j) (x := (m.mo j).up (PeriodBoundGradedLattices.chn (A.F (c.x j)) (c.n j) i)) ?_⟩
  · change (w j).r _ ((m.mo j).up (PeriodBoundGradedLattices.chn _ _ 0)) = (⊤ : (w j).M.Sub _)
    rw [ch.2.1, TopHomClass.map_top, (w j).top]
  · change (w j).r _ ((m.mo j).up (PeriodBoundGradedLattices.chn _ _ _)) = (⊥ : (w j).M.Sub _)
    rw [ch.2.2, BotHomClass.map_bot, (w j).bot]
  · rw [(m.mo j).ε_up, Sub.pow_eq]; exact Word.finsetInf _ fun _ _ => Word.comap _ (Arith.word_step (stp c j i))
theorem g_val (g : w.G c) {j} (x y : w.S.T ι j) : val ((g.D.v ι j).f x ⊔ (g.D.v ι j).f y) =
    PeriodBoundGradedLattices.jt (fun i => (w.D.v ι j).f ((W.L.dsV ι j).f fun _ => PeriodBoundGradedLattices.chn (A.F (c.x j)) (c.n j) i)) (2 * c.n j) x y := by
  have e : ∀ U, m.e ((W.L.dsV ι j).f fun _ => U) = ((m.mo j).up U).pow _ := fun U =>
    (m.mo j).inj ((m.ε_e _).trans ((W.L.lattice_directSum_eq fun _ => U).trans ((m.mo j).ε_pow _).symm))
  rw [UltrafilterModuleSystem.val_e, OrderIso.map_sup, Dg.e_v, Dg.e_v, GrW.jt, inv_mul_eq_iff_eq_mul₀ (ι.pos j).ne',
    ← PeriodBoundGradedLattices.Ov.graded_join_term_map_of_scaling w.S.e _ (OrderIso.map_sup _) (OrderIso.map_inf _) fun x => by
      rw [UltrafilterModuleSystem.val_e, mul_inv_cancel_left₀ (ι.pos j).ne']; rfl]
  exact congrArg (PeriodBoundGradedLattices.jt · _ _ _) (funext fun i => ((w.e_v _).trans ((congrArg _ (e _)).trans ((w j).pow _))).symm)
end
theorem fil_c {L L' L'' : Type} [RkLat L] [RkLat L'] [RkLat L''] (e' : LengthPreservingMonotoneMap L' L'') (e : LengthPreservingMonotoneMap L L') (x) : (e'.comp e).fil x = e'.fil (e.fil x) := rfl
theorem f_c {L L' L'' : Type} [RkLat L] [RkLat L'] [RkLat L''] (e' : LengthPreservingMonotoneMap L' L'') (e : LengthPreservingMonotoneMap L L') (x) : (e'.comp e).f x = e'.f (e.f x) := rfl
theorem sg {𝓜 : Filter (Win F)} (p : ∀ v, PrimePowerQuotientRing v d → Prop) : (∀ᶠ s : Σ v, PrimePowerQuotientRing v d in 𝓜.comap (·.1), p s.1 s.2) ↔ ∀ᶠ v in 𝓜, ∀ o, p v o :=
  eventually_comap.trans (eventually_congr (.of_forall fun v => ⟨fun h o => h ⟨v, o⟩ rfl, fun h s e => by subst e; exact h _⟩))
instance instCountableInterFilterWinMost_abelianVarieties (H) : CountableInterFilter (Most b F H) := by unfold Most; infer_instance
variable {m} (w : ∀ {v} (o : PrimePowerQuotientRing (F := F) v d), WindowAuxiliaryData m o)
abbrev PlaceIndexedFamily (ι : ExponentialSizeIndexSets b) (s : Σ v, PrimePowerQuotientRing v d) := um (W.L.U ι) ((w s.2).S.U ι) ((w s.2).D.v ι)
include hH
theorem w_iso {x y} (hx : x ∈ W.K H ι) (hy : y ∈ W.K H ι) : ∀ᶠ v in Most b F fun j => H j / (d j : ℕ), ∀ o : PrimePowerQuotientRing v d,
    dist ((w o).D.red x) ((w o).D.red y) = dist x y := by
  refine (sg fun _ o => dist ((w o).D.red x) ((w o).D.red y) = dist x y).1 (most_dist' (PlaceIndexedFamily @w ι) (identityValuationMap _) ?_ hx hy)
  rintro _ ⟨x, C, rfl, hx⟩ _ ⟨y, C', rfl, hy⟩
  have k : ∀ {L : Type} [RkLat L], PeriodBoundGradedLattices.Chn (fun i => if i = 0 then (⊤ : L) else ⊥) 1 :=
    ⟨fun i i' l => by dsimp only; split_ifs <;> first | omega | simp, rfl, rfl⟩
  have q : ∀ {L : Type} [RkLat L] {c : ℕ → L}, PeriodBoundGradedLattices.Chn c 1 → ∀ x y, PeriodBoundGradedLattices.jt c 1 x y = val (x ⊔ y) := fun h x y => by
    simp [PeriodBoundGradedLattices.jt, h.2.1, h.2.2, RkLat.val_bot]
  have hc := fun j => PeriodBoundGradedLattices.Gd.chain_map_valuation_map (W.L.dsV ι j) (c := fun i _ => if i = 0 then ⊤ else ⊥) (n := 1) ⟨fun _ _ l _ => k.1 l, rfl, rfl⟩
  refine ((sg _).2 (chain_colength_small_at_most_primes m hH (fun _ i => if i = 0 then ⊤ else ⊥) (fun _ => 1) (fun _ i => by
    split_ifs; exacts [A.top_mem_steps, A.bot_mem_steps]) (fun j => by have := b.ge j; have := hH j; push_cast; nlinarith)
    _ (fun _ _ => rfl) hc hx hy)).mono fun s t => ?_
  have t := (t (w s.2)).congr fun j => congrArg₂ (· - ·) (q (PeriodBoundGradedLattices.Gd.chain_map_valuation_map ((w s.2).D.v ι j) (hc j)) _ _) (q (hc j) _ _)
  rw [ultraproductMap_class, ultraproductMap_class, ← SupHomClass.map_sup]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((((w s.2).S.U ι).tendsto_val _).sub ((W.L.U ι).tendsto_val (x ⊔ y))) t)).trans
    (congrArg _ (SupHomClass.map_sup _ _ _))
theorem w_gr {e} {ρ : RenamingFamily ι} (f : Fib e ρ) {x} (hx : x ∈ W.K H ι) : ∀ᶠ v in Most b F fun j => H j / (d j : ℕ), ∀ o : PrimePowerQuotientRing v d,
    (w o).D.red (W.S.gr e ρ x) = (w o).S.gr e ρ ((w o).D.red x) := by
  refine (sg fun _ o => (w o).D.red (W.S.gr e ρ x) = (w o).S.gr e ρ ((w o).D.red x)).1 ((most_eq'
    (fun s => (PlaceIndexedFamily @w ι s).comp (um (W.L.U ι) (W.L.U ι) fun j => W.L.grV ι j (e j) (ρ j)))
    (fun s => LengthPreservingMonotoneMap.comp (um ((w s.2).S.U ι) ((w s.2).S.U ι) fun j => (w s.2).S.grV ι j (e j) (ρ j)) (PlaceIndexedFamily @w ι s)) ?_ hx).mono
      fun s h => (fil_c _ _ _).symm.trans (h.trans (fil_c _ _ _)))
  rintro _ ⟨x, C, rfl, hx⟩
  refine ((sg _).2 (most_gr m hH f hx)).mono fun s t => ?_
  rw [f_c, f_c, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class]
  exact (eq_of_d1 (tendsto_nhds_unique (((w s.2).S.U ι).tendsto_d1 _ _) (t (w s.2)))).symm
theorem w_Gr (c : Chain) (g : ∀ {v} (o : PrimePowerQuotientRing v d), (w o).G c) (hn : ∀ j, c.n j * b.H₀ j ≤ H j) {x y} (hx : x ∈ W.K H ι) (hy : y ∈ W.K H ι) :
    ∀ᶠ v in Most b F fun j => H j / (d j : ℕ), ∀ o : PrimePowerQuotientRing v d,
      dist ((g o).D.red ((w o).D.red x)) ((g o).D.red ((w o).D.red y)) = dist ((W.S.Gr c ι).f x) ((W.S.Gr c ι).f y) := by
  have ch := fun j => PeriodBoundGradedLattices.Gd.isChain_filtrationChain (A.F (c.x j)) _ (c.pos j)
  refine (sg fun _ o => dist ((g o).D.red ((w o).D.red x)) ((g o).D.red ((w o).D.red y)) = _).1
    ((most_dist' (fun s => (um ((w s.2).S.U ι) ((g s.2).S'.U ι) ((g s.2).D.v ι)).comp (PlaceIndexedFamily @w ι s)) (W.L.g c ι) ?_ hx hy).mono
      fun s h => (congrArg₂ dist (fil_c _ _ _) (fil_c _ _ _)).symm.trans h)
  rintro _ ⟨x, C, rfl, hx⟩ _ ⟨y, C', rfl, hy⟩
  refine ((sg _).2 (chain_colength_small_at_most_primes m hH (fun j i => PeriodBoundGradedLattices.chn (A.F (c.x j)) (c.n j) i) (fun j => 2 * c.n j) (stp c)
    (fun j => by push_cast; linarith [hn j]) _ (fun _ _ => rfl) (fun j => PeriodBoundGradedLattices.Gd.chain_map_valuation_map (W.L.dsV ι j) (c := fun i _ => PeriodBoundGradedLattices.chn (A.F (c.x j)) (c.n j) i)
      ⟨fun _ _ l _ => (ch j).1 l, funext fun _ => (ch j).2.1, funext fun _ => (ch j).2.2⟩) hx hy)).mono fun s t => ?_
  rw [f_c, f_c, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class, ← SupHomClass.map_sup]
  exact sub_eq_zero.1 (tendsto_nhds_unique (((((g s.2).S'.U ι).tendsto_val _).congr fun j => g_val _ c (g s.2) _ _).sub (W.L.tendsto_pair_law c ι x y)) (t (w s.2)))
end Ww
open Ww
theorem primePowerLengths_at_most_places (hG : LayerGroundStatement) : ThirdFoundationStatement := fun _ dg _ F _ m _ =>
  have w : ∀ {v d} (o : PrimePowerQuotientRing (F := F) v d), WindowAuxiliaryData m o := fun o j => (ex_wd (o.surj j) (o.ker j) dg _ (o.pos j)).some
  ⟨{ S := fun o => (w o).S
     D := fun o => (w o).D
     rk := fun o j _ _ _ _ θ => (w o j).rk (o.surj j) (o.ker j) dg (o.pos j) θ
     g := fun o c => (ex_g (w o) c hG).some
     red_iso := fun _ _ _ hH _ hx _ hy => w_iso hH (fun o => w o) hx hy
     red_gr := fun _ _ _ _ _ hH f _ hx => w_gr hH (fun o => w o) f hx
     red_Gr := fun _ _ _ c hH hn _ hx _ hy => w_Gr hH (fun o => w o) c _ hn hx hy
     qi := fun _ _ _ _ θ C hH q s => (most_places_quasiInvertible m hH θ C q s).mono fun _ h o => h o _ }⟩
theorem most_top {b : Base} {F : Fld} {H : ℕ → ℝ} (h : Tendsto (fun j => H j * Module.finrank ℚ (F.L j)) b.U (𝓝 0)) : Most b F H = ⊤ := by
  refine top_unique (Filter.le_countableGenerate_iff_of_countableInterFilter.2 ?_)
  rintro _ ⟨f, ⟨f0, C, l⟩, rfl⟩
  refine Filter.mem_top.2 <| Set.eq_univ_of_forall fun v => squeeze_zero' (.of_forall fun _ => f0 _ _) (l.mono fun j l => ?_) (by simpa using h.const_mul (C / Real.log 2))
  have a := l {v j}
  have n : (0 : ℝ) < Module.finrank ℚ (F.L j) := Nat.cast_pos.2 Module.finrank_pos
  have q : Real.log 2 ≤ Real.log (Nat.card (v j).k) := Real.log_le_log two_pos (by
    have : (1 : ℝ) < Nat.card (v j).k := (Real.log_pos_iff (Nat.cast_nonneg _)).1 (lq _)
    exact_mod_cast this)
  rw [Finset.sum_singleton, Plc.wt, div_mul_eq_mul_div, div_le_iff₀ n] at a
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
  nlinarith [f0 j (v j)]

end JetModuleSystems
