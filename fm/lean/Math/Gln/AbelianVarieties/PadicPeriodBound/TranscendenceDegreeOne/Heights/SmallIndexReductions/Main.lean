import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.SmallIndexReductions.PairDistances
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallNorm.MonicReduction

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open ValLat PeriodBoundGradedLattices PP NearJoinPreservingMaps
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {W : BoundedHeightWordSystem dg b (cF K)} {m : LevelwiseModuleStructure W.L} {d : CurveBoxChainData m} {ι κ : ExponentialSizeIndexSets b}
theorem CurveBoxReadingData.lb_fin (i : CurveBoxReadingData d) {j} (x : W.L.T (ι.mul d.ix) j) {η : ℝ}
    (h : card (i.ϱ.Ω.ι j) * (lg (m.e x) / (d.n j * d.δ) - η * card (ι.ι j)) ≤ lg (valueOnModule (i.ϱ.ψ j) (i.D.r j _ (m.e x)))) : val x - val (i.ev ι j x) ≤ η := by
  rw [m.val_e, UltrafilterModuleSystem.val_e, i.e_ev, sub_le_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (inv_pos.2 ((ι.mul i.ϱ.Ω).pos j)).le)
  have := ι.pos j; have := i.ϱ.Ω.pos j
  simp only [card_prod, Fintype.card_fin, Nat.cast_mul]; field_simp
theorem one_le_H {H : ℕ → ℝ} (h : Bud b H) (j) : 1 ≤ H j := (b.ge j).trans (GK.H_le h j).1
theorem CurveBoxChainData.bm (c : Crv d.f d.δ) (t : Tendsto d.H b.U atTop) (n : ∀ j, d.H j ^ 2 ≤ d.n j) (s : PM (fun _ => 𝓞 K) Bool κ ι) (ϱ : Rdg W) (l : ϱ.Low d.H s) :
    Nonempty (d.BoxMatrixModel s) := by
  obtain ⟨C, h⟩ := MumfordTateTateForms.LU.exists_monic_reduction_coeff_bound d.f d.δ c.2.2
  let p := fun j k a (e : d.ix.ι j) (c : d.ix.ι j → 𝓞 K) => d.f ∣ s j k a * mn K e - ∑ e', .C (c e') * mn K e' ∧ ∀ e' (σ : K →+* ℂ), ‖σ (c e')‖ ≤ Real.exp (C * d.H j)
  refine ⟨⟨fun j y x => if h : ∃ c, p j y.1 x.1 x.2 c then h.choose y.2 else 0, fun j e => ¬((e.1 : ℕ) + C * d.H j < d.n j), C, .of_forall fun j y x σ => ?_,
    l.2.mono fun j l k a e g => ?_, ?_⟩⟩
  · beta_reduce; split_ifs with h
    exacts [h.choose_spec.2 _ σ, by simpa using Real.exp_nonneg _]
  · have : ∃ c, p j k a e c := h _ _ _ e (one_le_H d.bud j) ((l 0).1 k a) (fun μ => (l μ).2 k a) (not_not.1 g)
    simp only [dif_pos this]; exact this.choose_spec.1
  · refine squeeze_zero (fun j => by positivity) (fun j => ?_) (t.const_div_atTop (C + 1))
    have o := one_le_H d.bud j
    have a := card_le_of_injective (α := {e : d.ix.ι j // ¬((e.1 : ℕ) + C * d.H j < d.n j)}) (β := Fin (⌊C * d.H j⌋₊ + 1) × Fin d.δ)
      (fun e => (⟨d.n j - e.1.1, Nat.lt_succ_of_le (Nat.le_floor (by rw [Nat.cast_sub e.1.1.2.le]; linarith [not_lt.1 e.2]))⟩, e.1.2)) fun e e' q => by
        have := e.1.1.2; have := e'.1.1.2
        simp only [Prod.mk.injEq, Fin.mk.injEq] at q
        exact Subtype.ext (Prod.ext (Fin.ext (by omega)) q.2)
    rw [div_le_div_iff₀ (d.ix.pos j) (one_pos.trans_le o)]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_of_eq_of_le (by congr!) a)) (by positivity)).trans ?_
    simp only [card_prod, Fintype.card_fin]; push_cast
    have f := Nat.floor_le (show 0 ≤ C * d.H j by positivity)
    have : (⌊C * d.H j⌋₊ + 1) * d.H j ≤ (C + 1) * d.n j := by nlinarith [n j, mul_le_mul_of_nonneg_left (n j) (Nat.cast_nonneg C)]
    nlinarith [(Nat.cast_nonneg d.δ : (0 : ℝ) ≤ _)]
variable (d) in
def CurveBoxChainData.rK (Ω : ExponentialSizeIndexSets b) (ψ) {a} (o : (readingOverField m Ω ψ).IsModuleOnCurveFibre d.f (fun _ => algebraMap _ K) a) : CurveBoxReadingData d where
  ϱ := readingOverField m Ω ψ
  ρ _ := algebraMap _ K
  D := { r := fun _ _ _ => OrderHom.id, preserves_length := fun _ _ _ _ => rfl, r_map := fun _ _ _ _ _ _ _ => le_rfl, r_act := fun _ _ _ _ _ => rfl
         v := fun _ _ => identityValuationMap _, e_v := fun _ => rfl }
  red ι x := Fil.ext (funext fun c => let ⟨u, e⟩ := (m.ms.U ι).surj (x.step c)
    e.symm.trans ((ultraproductMap_class (m.ms.U ι) (m.ms.U ι) (fun _ => identityValuationMap _) u).symm.trans (congrArg _ e)))
  on := o.choose_spec.mono fun _ a => ⟨a.2.1, a.2.2.2⟩
  fine := ⟨fun _ _ _ _ e => .of_forall fun _ _ _ _ _ => ((congrArg _ (rel_of_le le_rfl)).trans (mul_zero _)).trans_le e.le,
    fun _ _ _ _ _ _ _ _ e => .of_forall fun _ _ _ => ((congrArg _ (rel_of_le le_rfl)).trans (mul_zero _)).trans_le e.le,
    fun _ _ _ _ _ _ e => .of_forall fun _ _ _ => ((congrArg _ (rel_of_le le_rfl)).trans (mul_zero _)).trans_le e.le⟩
  g := d.g
theorem CurveBoxChainData.gen_K (h : GeneralPointLengthStatement) (c : Crv d.f d.δ) {s} (g : s ∈ d.gen) :
    ∃ E : ℕ → Finset K, ∀ Ω ψ a o, (∀ᶠ j in (b.U : Filter ℕ), a j ∉ E j) → d.rK Ω ψ (a := a) o ∈ s := by
  obtain ⟨ι, -, F, f, -, rfl⟩ := g
  have p := fun j => one_pos.trans_le (d.le j).1
  choose E k using fun j (x : W.L.T (ι.mul d.ix) j) => h K d.f d.δ c (m.mo j).M (ι.ι j) (d.n j) j (m.e x) (1 / ((j : ℝ) + 1) / d.wt j) (div_pos (by positivity) (p j))
  refine ⟨fun j => (f j).toFinset.biUnion (E j), fun Ω ψ a o n ε e => ?_⟩
  obtain ⟨C, o'⟩ := id o
  filter_upwards [n, o', b.le (eventually_ge_atTop C), b.le ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const e)] with j n o' l t x y
  refine ((le_div_iff₀' (p j)).1 ((d.rK Ω ψ o).lb_fin x (le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (Nat.cast_nonneg _))
    (k j x (a j) (fun q => n (Finset.mem_biUnion.2 ⟨x, (f j).mem_toFinset.2 y, q⟩)) _ (ψ j) (o'.1.trans l) o'.2)))).trans (le_of_lt t)
  exact le_mul_of_one_le_right (div_pos (by positivity) (p j)).le (Nat.one_le_cast.2 card_pos)
theorem CurveBoxChainData.all_K (h : GeneralPointLengthStatement) (c : Crv d.f d.δ) {s} (g : s ∈ d.Φ) : ∃ E : ℕ → Finset K, ∀ Ω ψ a o, (∀ j, a j ∉ E j) → d.rK Ω ψ (a := a) o ∈ s := by
  obtain ⟨S, l, n, i⟩ := mem_countableGenerate_iff.1 g
  rcases S.eq_empty_or_nonempty with rfl | e
  · exact ⟨fun _ => ∅, fun _ _ _ _ _ => i (by simp)⟩
  obtain ⟨t, rfl⟩ := n.exists_eq_range e
  choose E k using fun q => CurveBoxChainData.gen_K h c (l ⟨q, rfl⟩)
  exact ⟨fun j => (Finset.range (j + 1)).biUnion (E · j), fun Ω ψ a o n => i (Set.forall_mem_range.2 fun q => k q Ω ψ a o
    (((eventually_ge_atTop q).filter_mono b.le).mono fun j l y => n j (Finset.mem_biUnion.2 ⟨q, Finset.mem_range.2 (Nat.lt_succ_of_le l), y⟩)))⟩
theorem nums {C D H L n t s ρ r h : ℝ} (o : 1 ≤ H) (l : H ≤ L) (c : 0 ≤ C) (g : 8 * C ≤ H) (g' : C * D ≤ H) (n₀ : 0 ≤ n) (n₁ : n ≤ 4 * H ^ 2) (t₀ : L ^ 4 ≤ t)
    (t₁ : t ≤ L ^ 4 + 1) (s₁ : L ^ 7 ≤ s) (ρ₁ : 0 ≤ ρ) (r₁ : s * (ρ + s) ≤ r) (h₁ : h ≤ D * L) :
    C * (n + t + 1) ≤ s ∧ ρ + C * n * t ≤ (L ^ 2)⁻¹ * r ∧ C * h ≤ (L ^ 2)⁻¹ * t := by
  have o' := o.trans l
  have p : ∀ i k, i ≤ k → L ^ i ≤ L ^ k := fun i k => pow_le_pow_right₀ o'
  have q : H ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) l 2
  have a := p 0 4 (by omega); have a₂ := p 2 6 (by omega); have a₃ := p 4 6 (by omega); have a₄ := p 2 7 (by omega)
  have k : C * (8 * L ^ 6) ≤ s := le_trans (by nlinarith [mul_le_mul_of_nonneg_right (g.trans l) (show 0 ≤ L ^ 6 by positivity)]) s₁
  rw [pow_zero] at a
  refine ⟨(mul_le_mul_of_nonneg_left (by linarith) c).trans k, ?_, ?_⟩ <;> rw [le_inv_mul_iff₀ (by positivity)]
  · have : n * t ≤ 8 * L ^ 6 := (mul_le_mul (n₁.trans (show _ ≤ 4 * L ^ 2 by linarith)) (show t ≤ 2 * L ^ 4 by linarith) (by linarith) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul (a₄.trans s₁) (by linarith [mul_le_mul_of_nonneg_left this c]) (add_nonneg ρ₁ (mul_nonneg (mul_nonneg c n₀) (by linarith)))
      (le_trans (by positivity) s₁)).trans r₁
  · have : C * h ≤ L ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h₁ c, mul_le_mul_of_nonneg_right (g'.trans l) (zero_le_one.trans o')]
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ L ^ 2 by positivity)]
theorem wg_of (hq : SmallIndexReductionStatement) (hw : FreePointLengthStatement) (hk : GeneralPointLengthStatement) : WgStmt := ⟨7, by
  rintro A dg b K _ _ W m hW p _ io r o w wf f x hx s ρ₀ H ι u u' ch pr ⟨δ, cδ⟩ bud top hc ⟨C₀, lH⟩ sc
  obtain ⟨ix, fi⟩ := hq A dg b K W m hW p io r o w wf
  obtain ⟨g, hg⟩ := (limitLawsStatement_holds m).gr ch
  have o₁ := one_le_H bud
  have n₁ : ∀ j, H j ^ 2 ≤ (⌈H j ^ 2⌉₊ : ℕ) ∧ ((⌈H j ^ 2⌉₊ : ℕ) : ℝ) ≤ 4 * H j ^ 2 := fun j =>
    ⟨Nat.le_ceil _, by nlinarith [Nat.ceil_lt_add_one (sq_nonneg (H j)), o₁ j]⟩
  have n₀ : ∀ j, 0 < ⌈H j ^ 2⌉₊ := fun j => Nat.ceil_pos.2 (by have := o₁ j; positivity)
  have δ₀ : (0 : ℝ) < δ := Nat.cast_pos.2 cδ.1
  let d : CurveBoxChainData m :=
    { hW := hW, f := f, n := fun j => ⌈H j ^ 2⌉₊, δ := δ, ne := fun j => ⟨⟨0, n₀ j⟩, 0, cδ.1⟩, H := H, bud := bud, wt := fun j => 2 * H j, ch := ch, g := g
      le := fun j => ⟨by linarith [o₁ j], by push_cast; nlinarith [hc j, b.ge j, (Nat.cast_nonneg (ch.n j) : (0 : ℝ) ≤ _)]⟩
      small := ⟨4 * δ + 2 * C₀, lH.mono fun j a => by
        have := o₁ j
        simp only [card_prod, Fintype.card_fin, Nat.cast_mul]
        refine (Real.log_le_log (mul_pos (Nat.cast_pos.2 (n₀ j)) δ₀) (show _ ≤ 4 * δ * H j ^ 2 by nlinarith [(n₁ j).2])).trans ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        nlinarith [Real.log_le_self (show 0 ≤ 4 * (δ : ℝ) by positivity), b.ge j]⟩ }
  have c : Crv d.f d.δ := ⟨pr, cδ⟩
  have lp : ∀ j, 0 ≤ Real.log (r j * Module.finrank ℚ_[p] (o.k j)) := fun j => by exact_mod_cast Real.log_natCast_nonneg _
  have fine := fi H (fun j => d.wt j * card (d.ix.ι j)) bud (fun j => mul_nonneg (zero_le_one.trans (d.le j).1) (Nat.cast_nonneg _))
    (squeeze_zero' (.of_forall fun j => div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (zero_le_one.trans (d.le j).1) (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
      (sc.mono fun j a => by
        have h := o₁ j
        have a₁ : H j ^ 6 ≤ s j := (pow_le_pow_right₀ h (by omega)).trans ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (lp j)) 7).trans a.2.1)
        have a₂ : (s j : ℝ) ≤ r j := Nat.cast_le.2 (by nlinarith [a.2.2])
        rw [div_le_div_iff₀ (Nat.cast_pos.2 (o.fin j).2.1) (by positivity)]
        simp only [card_prod, Fintype.card_fin, Nat.cast_mul, d]
        nlinarith [mul_le_mul_of_nonneg_left (n₁ j).2 (show 0 ≤ H j ^ 4 * δ by positivity), mul_le_mul_of_nonneg_left (a₁.trans a₂) δ₀.le]) (top.const_div_atTop (8 * δ)))
  let rw : ∀ Ω ψ, (w.fixedPlaceWindowReading Ω ψ).IsModuleOnCurveFibre f o.ρ₀ (fun j => o.π j ⟨x, hx j⟩) → CurveBoxReadingData d := fun Ω ψ on =>
    { ϱ := w.fixedPlaceWindowReading Ω ψ, ρ := o.ρ₀, red := fun _ _ => rfl, on := on.choose_spec.mono fun _ a => ⟨a.2.1, a.2.2.2⟩, fine := fine, g := w.g ch
      D := { r := w.D.r, preserves_length := w.D.preserves_length, r_map := fun j _ _ _ _ => (ix j).1.map, r_act := w.D.r_act, v := w.D.v, e_v := w.D.e_v } }
  obtain ⟨C, hC⟩ := hw A dg K f δ c
  have pu : ∀ Ω ψ on, pure (rw Ω ψ on) ≤ d.Φ := fun Ω ψ on => (principal_singleton _).ge.trans <| le_countableGenerate_iff_of_countableInterFilter.2 (by
    rintro _ ⟨κ, D, F, -, l, rfl⟩ _ rfl ε e
    obtain ⟨D', sm⟩ := (κ.mul Ω).small
    filter_upwards [l, sm, sc, on.choose_spec, top.eventually_ge_atTop (8 * C), top.eventually_ge_atTop (C * (|D| + |D'| + 2 * p + 2)),
      top.eventually_ge_atTop (8 / ε)] with j l sm sc on' g₁ g₂ g₃ y hy
    have lo := (GK.low W bud).1 (l hy)
    rw [← m.ε_e] at lo
    have h := o₁ j
    have hl := le_add_of_nonneg_right (a := H j) (lp j)
    have := (o.fin j).1
    have rf : (1 : ℝ) ≤ r j * Module.finrank ℚ_[p] (o.k j) := by exact_mod_cast Nat.mul_pos (o.fin j).2.1 Module.finrank_pos
    have p₁ : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
    have c₁ : (1 : ℝ) ≤ card (κ.ι j) * card (Ω.ι j) := by exact_mod_cast Nat.mul_pos card_pos card_pos
    rw [card_prod, Nat.cast_mul] at sm
    obtain ⟨k₁, k₂, k₃⟩ := nums (h := |D| * H j + 1 + Real.log (1 + card (κ.ι j) * card (Ω.ι j) * Real.log (Nat.card (o.O j)))) h hl (Nat.cast_nonneg C) g₁ g₂
      (Nat.cast_nonneg _) (n₁ j).2 (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity)).le sc.2.1 (Nat.cast_nonneg (ρ₀ j)) (r := r j) (by exact_mod_cast sc.2.2) (by
        rw [(ix j).2, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
        have a := Real.log_le_self (zero_le_one.trans p₁)
        have a' := Real.log_nonneg p₁
        have a₁ := one_le_mul_of_one_le_of_one_le c₁ rf
        have t := Real.log_le_log (by positivity) (show 1 + card (κ.ι j) * card (Ω.ι j) * (r j * Module.finrank ℚ_[p] (o.k j) * Real.log p) ≤
          card (κ.ι j) * card (Ω.ι j) * (r j * Module.finrank ℚ_[p] (o.k j)) * (2 * p) by nlinarith)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at t
        nlinarith [Real.log_le_self (show (0 : ℝ) ≤ 2 * p by positivity), mul_le_mul_of_nonneg_left hl (abs_nonneg D), lp j,
          mul_le_mul (le_abs_self D') ((GK.H_le bud j).1.trans hl) (zero_le_one.trans (b.ge j)) (abs_nonneg _), mul_le_mul_of_nonneg_left (h.trans hl) (zero_le_one.trans p₁)])
    refine (mul_le_mul_of_nonneg_left ((rw Ω ψ on).lb_fin y (hC p io r o j (m.mo j) _ (w.D.r j) ⟨x, hx j⟩ _ _ (ψ j) _ _ (s j) (ρ₀ j) (|D| * H j) _ (m.e y) (ix j).1
      on'.2 sc.1 lo.1 (lo.2.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)).trans_eq (mul_assoc _ _ _).symm)) (by positivity)
      (by exact_mod_cast k₁) k₂ k₃)) (zero_le_one.trans (d.le j).1)).trans ?_
    rw [← mul_assoc, mul_inv_le_iff₀ (pow_pos (one_pos.trans_le (h.trans hl)) 2)]
    nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ e).1 g₃) (zero_le_one.trans h), mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) e.le,
      show d.wt j = 2 * H j from rfl])
  by_cases ex : ∃ Ω ψ on, (rw Ω ψ on).ϱ.Fit H u ∧ (rw Ω ψ on).ϱ.Fit H u'
  · obtain ⟨Ω₀, ψ₀, on₀, h, h'⟩ := ex
    obtain ⟨s₁, s₂, k⟩ := CurveBoxChainData.pair (d := d) (CurveBoxChainData.bm c top fun j => (n₁ j).1) (pu Ω₀ ψ₀ on₀) h h'
    obtain ⟨E, e⟩ := CurveBoxChainData.all_K hk c k
    refine ⟨E, fun Ω ψ Ω' ψ' a n on on' _ _ => ?_⟩
    have a₁ := mem_pure.1 (pu Ω ψ on k)
    have a₂ := e Ω' ψ' a on' n
    exact ⟨a₂.1, a₁.2.1.trans a₂.2.1.symm, a₁.2.2.trans (a₂.2.2.symm.trans (hg _ _ _))⟩
  · exact ⟨fun _ => ∅, fun Ω ψ _ _ _ _ on _ h h' => (ex ⟨Ω, ψ, on, h, h'⟩).elim⟩⟩

end TranscendenceDegreeOne.E
