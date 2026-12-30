import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.Extension
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.ClassicalFunctions
noncomputable section
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
set_option linter.unusedSectionVars false
variable {p N h : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) {s : Bool} {ι V V' : Type} {c c' : ℝ}
  [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℂ_[p] V'] [CompleteSpace V'] {f g : GL (Fin N) K → V}

namespace DistributionRules
variable {𝔅 : Set (GL (Fin N) K → ℂ_[p])}

theorem le_norm (v : C.Rec.M p (F.Idx N)) (α) : ‖v α‖ ≤ ‖v‖ := v.toBCF.norm_coe_le_norm α

theorem lc_map (d : GL (Fin N) K →₀ V') (ℓ : V' →L[ℂ_[p]] ℂ_[p]) (f : GL (Fin N) K → V) :
    Finsupp.linearCombination ℂ_[p] f (d.mapRange ℓ ℓ.map_zero) = d.sum fun x v => ℓ v • f x :=
  (Finsupp.linearCombination_apply ..).trans (Finsupp.sum_mapRange_index fun _ => zero_smul ..)

theorem ev_apply (v : C.Rec.M p (F.Idx N)) (α) : C.Rec.Symb.ev α v = v α := rfl

theorem sum_apply (d : GL (Fin N) K →₀ C.Rec.M p (F.Idx N)) (f : GL (Fin N) K → ℂ_[p]) (α) :
    (d.sum fun x v => v α • f x) = (d.sum fun x v => f x • v) α :=
  by rw [← ev_apply F (d.sum _), map_finsuppSum]; simp only [map_smul, ev_apply, smul_eq_mul, mul_comm]

theorem under_congr (hf : Under 𝔅 c f) (e : ∀ x, g x = f x) : Under 𝔅 c g := funext e ▸ hf

theorem under_smul {f : GL (Fin N) K → ℂ_[p]} (hf : Under 𝔅 c f) (a : ℂ_[p]) : Under 𝔅 (‖a‖ * c) (a • f) := by
  have := hf.map (ContinuousLinearMap.mul ℂ_[p] ℂ_[p] a)
  rwa [ContinuousLinearMap.opNorm_mul_apply] at this

theorem under_add {f g : GL (Fin N) K → ℂ_[p]} (hf : Under 𝔅 c f) (hg : Under 𝔅 c' g) : Under 𝔅 (c + c') (f + g) :=
  (hf.mono (le_add_of_nonneg_right hg.nonneg)).add (hg.mono (le_add_of_nonneg_left hf.nonneg))

variable (V N s h) in
theorem cauchy {ε : ℝ} (hε : 0 < ε) : ∃ k, ∀ m ≥ k, ∀ n ≥ k, ∀ c (f : GL (Fin N) K → V), Under (doms N K s h) c f →
    ∀ α, ‖((dirac N F s m).sum fun x v => v α • f x) - (dirac N F s n).sum fun x v => v α • f x‖ ≤ c * ε := by
  refine (Metric.uniformCauchySeqOn_iff.1 ((isDirac N F s).cauchy h) ε hε).imp fun k hk m hm n hn c f hf α => ?_
  have := hf ((dirac N F s m).mapRange _ (C.Rec.Symb.ev α).map_zero - (dirac N F s n).mapRange _ (C.Rec.Symb.ev α).map_zero) ε hε.le
  simp only [map_sub, lc_map, ev_apply] at this
  refine this fun g hg => le_trans ?_ (hk m hm n hn g hg).le
  rw [sum_apply, sum_apply, dist_eq_norm]
  exact le_norm F (_ - _) α

variable (s h) in
theorem exists_bound_norm_doms (x : GL (Fin N) K) : ∃ B, 0 ≤ B ∧ ∀ g ∈ doms N K s h, ‖g x‖ ≤ B := by
  have p1 : (1 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).pos
  refine ⟨∏ σ ∈ cmType K s, (∏ i, ∏ j, max 1 ‖embIn ℂ_[p] σ (x⁻¹ i j)‖ ^ h) / ‖embIn ℂ_[p] σ x.det‖ ^ N, by positivity, ?_⟩
  rintro _ ⟨f, ⟨a, m, -, e⟩, g, ⟨n, le, e'⟩, rfl⟩
  refine (norm_mul_le (f x) (g x)).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_)
  · rw [e]
    split_ifs with k
    · simp only [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => by positivity) fun σ _ => Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ =>
        Finset.prod_le_one₀ (fun _ _ => by positivity) fun j _ => (norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) ?_)
      rw [norm_div, norm_mul, norm_pow, LocalModelProperties.norm_p]
      exact div_le_one_of_le₀ ((mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ p1)).trans
        ((C.Rec.norm_emb (cEmb σ) _).trans_le (k i j))) (by positivity)
    · simp
  · simp only [e', norm_prod, norm_div, norm_pow]
    gcongr ∏ σ ∈ _, (∏ i, ∏ j, ?_) / _ with σ _ i _ j
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _).trans (pow_le_pow_right₀ (le_max_left ..) (le ..))

end DistributionRules
open DistributionRules

theorem tt_lim (hf : Under (doms N K s h) c f) (α) : Tendsto (fun n => (dirac N F s n).sum fun x v => v α • f x) atTop (𝓝 (tt F s f α)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt hε c
  exact (cauchy N h F s V δ0).imp fun k hk m hm n hn => by rw [dist_eq_norm]; exact (hk m hm n hn c f hf α).trans_lt lt

variable (V N s h) in
theorem tt_approx {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ c (f : GL (Fin N) K → V), Under (doms N K s h) c f →
    ∀ α, ‖tt F s f α - (dirac N F s n).sum fun x v => v α • f x‖ ≤ c * ε :=
  eventually_atTop.2 ((cauchy N h F s V hε).imp fun k hk n hn c f hf α =>
    le_of_tendsto ((tt_lim F hf α).sub_const _).norm (eventually_atTop.2 ⟨k, fun m hm => hk m hm n hn c f hf α⟩))

variable (V N s h) in
theorem tt_null : ∃ b : _ → ℝ, Tendsto b cofinite (𝓝 0) ∧ ∀ c (f : GL (Fin N) K → V), Under (doms N K s h) c f → ∀ α, ‖tt F s f α‖ ≤ c * b α := by
  choose n hn using fun ε : Set.Ioi (0 : ℝ) => (tt_approx N h F s V ε.2).exists
  choose B B0 hB using exists_bound_norm_doms (N := N) (K := K) h s
  let b (α) (ε : Set.Ioi (0 : ℝ)) : ℝ := ((dirac N F s (n ε)).sum fun x v => ‖v α‖ * B x) + ε
  have b0 (α ε) : 0 ≤ b α ε := add_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (B0 x)) ε.2.out.le
  refine ⟨fun α => iInf (b α), tendsto_order.2 ⟨fun a ha => .of_forall fun α => ha.trans_le (le_ciInf (b0 α)), fun a ha => ?_⟩, fun c f hf α => ?_⟩
  · obtain ⟨ε, lt⟩ : ∃ ε : Set.Ioi (0 : ℝ), ε < a := ⟨⟨_, half_pos ha⟩, half_lt_self ha⟩
    have := (tendsto_finsetSum (dirac N F s (n ε)).support fun x _ => (C.Rec.M.tendsto (dirac N F s (n ε) x)).norm.mul_const (B x)).add_const ε.1
    exact (this.eventually (eventually_lt_nhds (b := a) (by simpa using lt))).mono fun α k => (ciInf_le ⟨0, Set.forall_mem_range.2 (b0 α)⟩ ε).trans_lt k
  · refine (le_ciInf fun ε => ?_).trans (Real.mul_iInf_of_nonneg hf.nonneg (b α)).ge
    rw [mul_add, Finsupp.mul_sum]
    refine (norm_le_insert' _ _).trans (add_le_add (norm_sum_le_of_le _ fun x _ => ?_) (hn ε c f hf α))
    have := hf (.single x 1) _ (B0 x)
    simp only [Finsupp.linearCombination_single, one_smul] at this
    beta_reduce
    grw [norm_smul, this (hB x), mul_left_comm]

theorem tt_add (hf : Under (doms N K s h) c f) {h'} (hg : Under (doms N K s h') c' g) : tt F s (f + g) = tt F s f + tt F s g :=
  funext fun α => Tendsto.limUnder_eq (by simpa only [Pi.add_apply, smul_add, Finsupp.sum_add] using (tt_lim F hf α).add (tt_lim F hg α))
theorem tt_map (hf : Under (doms N K s h) c f) (L : V →L[ℂ_[p]] V') (α) : tt F s (L ∘ f) α = L (tt F s f α) :=
  Tendsto.limUnder_eq (by simpa only [Function.comp_def, map_finsuppSum, map_smul] using (L.continuous.tendsto _).comp (tt_lim F hf α))
theorem tt_smul (hf : Under (doms N K s h) c f) (a : ℂ_[p]) : tt F s (a • f) = a • tt F s f := 
  funext fun α => Tendsto.limUnder_eq (by simpa only [Pi.smul_apply, Finsupp.smul_sum, smul_smul, mul_comm] using (tt_lim F hf α).const_smul a)

theorem tt_tendsto {l : Filter ι} {φ : ι → GL (Fin N) K → V} (hφ : ∀ᶠ i in l, Under (doms N K s h) c (φ i)) (k : ∀ x, Tendsto (φ · x) l (𝓝 (f x))) :
    TendstoUniformly (fun i => tt F s (φ i)) (tt F s f) l := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  obtain rfl | _ := l.eq_or_neBot
  · exact eventually_bot
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt (div_pos hε three_pos) c
  obtain ⟨n, hn⟩ := (tt_approx N h F s V δ0).exists
  generalize dirac N F s n = d at hn
  simp only [← dist_eq_norm] at hn
  have := tendsto_finsetSum d.support fun x _ => ((tendsto_const_nhds (x := f x)).dist (k x)).const_mul ‖d x‖
  filter_upwards [hφ, this.eventually (eventually_lt_nhds (b := ε / 3) (by simpa using hε))] with i hi sm α
  have : dist (d.sum fun x v => v α • f x) (d.sum fun x v => v α • φ i x) < ε / 3 :=
    (dist_sum_sum_le_of_le _ fun x _ => by grw [dist_smul₀, le_norm]).trans_lt sm
  linarith [hn c f (.of_tendsto hφ k) α, hn c _ hi α,
    dist_triangle4_right (tt F s f α) (tt F s (φ i) α) (d.sum fun x v => v α • f x) (d.sum fun x v => v α • φ i x)]

theorem distribution_classicalFunction (s) {Ψ : Matrix (Fin N) (Fin N) K → ℂ_[p]} (hΨ : IsCc Ψ) (g Q) : tt F s (cfn F s Ψ g Q) = polynomialClassVector F s Ψ g Q :=
  funext fun α => Tendsto.limUnder_eq (by
    simp only [DistributionRules.sum_apply]; exact ((C.Rec.Symb.ev α).continuous.tendsto _).comp ((isDirac N F s).lim Ψ g Q hΨ))

theorem DistributionRules.norm_single (ℓ : C.Rec.M p (F.Idx N) →L[ℂ_[p]] ℂ_[p]) (α) : ‖ℓ (.single α)‖ ≤ ‖ℓ‖ :=
  ℓ.unit_le_opNorm _ ((BoundedContinuousFunction.norm_le (f := (C.Rec.M.single α).toBCF) zero_le_one).2 fun β => by
    rw [ZeroAtInftyContinuousMap.toBCF_apply, C.Rec.M.single_apply]; split_ifs <;> simp)

theorem tt_summable [IsUltrametricDist V] (hf : Under (doms N K s h) c f) {μ : _ → ℂ_[p]} {B : ℝ} (le : ∀ α, ‖μ α‖ ≤ B) :
    Summable fun α => μ α • tt F s f α := by
  obtain ⟨b, b0, hb⟩ := tt_null N h F s V
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (a := fun α => B * (c * b α)) (fun α => ?_)
    (by simpa using (b0.const_mul c).const_mul B))
  rw [norm_smul]
  exact mul_le_mul (le α) (hb c f hf α) (norm_nonneg _) ((norm_nonneg _).trans (le α))

variable (V N s h) in
theorem tt_form_approx [IsUltrametricDist V] (ℓ : C.Rec.M p (F.Idx N) →L[ℂ_[p]] ℂ_[p]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c (f : GL (Fin N) K → V), Under (doms N K s h) c f →
      ‖∑' α, ℓ (.single α) • tt F s f α - (dirac N F s n).sum fun x v => ℓ v • f x‖ ≤ ‖ℓ‖ * (c * ε) := by
  refine (tt_approx N h F s V hε).mono fun n hn c f hf => ?_
  generalize dirac N F s n = d at hn
  have c0 := hf.nonneg
  rw [Finsupp.sum, ← ((tt_summable F hf (norm_single F ℓ)).hasSum.sub
    (hasSum_sum (s := d.support) fun x _ => (ℓ.hasSum (C.Rec.M.hasSum_single (d x))).smul_const (f x))).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun α => ?_
  simp only [map_smul, smul_eq_mul, mul_comm _ (ℓ _), mul_smul, ← Finset.smul_sum, ← smul_sub, norm_smul]
  exact mul_le_mul (norm_single F ℓ α) (hn c f hf α) (norm_nonneg _) (norm_nonneg ℓ)

theorem tt_translate [IsUltrametricDist V] (hf : Under (doms N K s h) c f) (a b : GL (Fin N) K) (β) :
    HasSum (fun α => F.pull a b (.single α) β • tt F s f α) (tt F s (fun x => f (a * x * b)) β) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : C.Rec.M p (F.Idx N) →L[ℂ_[p]] ℂ_[p], ∀ v, F.pull a b v β = ℓ v := ⟨(C.Rec.Symb.ev β).comp (F.pull a b), fun _ => rfl⟩
  obtain ⟨h', c', H⟩ := exists_under_doms_translate s h a b
  replace H := fun g hg => (H g hg).mono (le_abs_self c')
  have base (g) (hg : g ∈ doms N K s h) : ∑' α, ℓ (.single α) • tt F s g α = tt F s (fun x => g (a * x * b)) β := by
    obtain ⟨Ψ, g, Q, hΨ, rfl⟩ := exists_eq_classicalFunction F s hg
    obtain ⟨Ψ', g', Q', hΨ', e, e'⟩ := classicalFunction_translate F s hΨ g Q a b
    rw [e, distribution_classicalFunction F s hΨ, distribution_classicalFunction F s hΨ', ← e', hℓ]
    simpa only [map_smul, smul_eq_mul, mul_comm] using (ℓ.hasSum (C.Rec.M.hasSum_single (polynomialClassVector F s Ψ g Q))).tsum_eq
  simp only [hℓ]
  refine (tt_summable F hf (norm_single F ℓ)).hasSum_iff.2 (eq_of_forall_dist_le fun ε hε => ?_)
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt hε (2 * c * (‖ℓ‖ + |c'|))
  obtain ⟨n, ⟨k1, k2⟩, k3, k4⟩ := (((tt_form_approx N h F s V ℓ δ0).and (tt_approx N h' F s V δ0)).and
    ((tt_form_approx N h F s ℂ_[p] ℓ δ0).and (tt_approx N h' F s ℂ_[p] δ0))).exists
  generalize dirac N F s n = d at k1 k2 k3 k4
  have := hf (d.mapRange ℓ ℓ.map_zero - (d.mapRange _ (C.Rec.Symb.ev β).map_zero).mapDomain (a * · * b)) (‖ℓ‖ * (1 * δ) + |c'| * δ) (by positivity)
  simp only [map_sub, Finsupp.linearCombination_mapDomain, lc_map, ev_apply, ← dist_eq_norm] at this k1 k2 k3 k4
  refine (dist_triangle4_right ..).trans ((add_le_add_three (k1 c f hf) (k2 _ _ (hf.comp (a * · * b) (abs_nonneg c') H) β)
    (this fun g hg => ?_)).trans (by linarith))
  exact (dist_triangle_left ..).trans (add_le_add (base g hg ▸ k3 1 g (.of_mem hg)) (k4 _ _ (H g hg) β))

namespace DistributionRules
open scoped Classical

variable (s) in
theorem movingMonomials_small (a : Matrix (Fin N) (Fin N) K) (u : MvPolynomial (F.Idx N) ℂ_[p]) : ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
    ∀ h, (∀ i j, ‖a i j‖ ≤ (p : ℝ) ^ h) →
      Under (movingMonomials N K s h) (c h) fun x => if x.1 ∈ box a h then u.eval (mv F s x) - u.eval (mv F s a) else 0 := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction u using MvPolynomial.induction_on with
  | C z => exact ⟨_, tendsto_const_nhds, fun h _ d r _ _ => by simp [Finsupp.linearCombination_apply]⟩
  | add u v hu hv =>
    obtain ⟨⟨c, c0, hc⟩, d, d0, hd⟩ := And.intro hu hv
    refine ⟨_, by simpa using c0.add d0, fun h k => ?_⟩
    convert under_add (hc h k) (hd h k) using 1
    ext x; simp only [Pi.add_apply, map_add]; split_ifs <;> ring
  | mul_X u e hu =>
    obtain ⟨c, c0, hc⟩ := hu
    have d0 := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (C.Rec.Disc.ReciprocityFractions.p_lt (p := p))).div_const (p : ℂ_[p])).norm.mul_const 1
    have t := ((c0.mul d0).add (c0.const_mul ‖mv F s a e‖)).add (d0.const_mul ‖u.eval (mv F s a)‖)
    refine ⟨_, t.mono_right (by simp), fun h k => ?_⟩
    have m : (fun x : GL (Fin N) K => if x.1 ∈ box a h then (mv F s x e - mv F s a e) * p / p ^ h else 0) ∈ movingMonomials N K s h :=
      ⟨a, fun σ i j => if j = e.2.2 then if i = e.2.1 then if σ = F.emb (!s, e.1) then 1 else 0 else 0 else 0, k, fun x =>
        if_congr .rfl (by simp [cmType, mv]) rfl⟩
    have hd := under_smul (.of_mem m) (p ^ h / p)
    convert under_add (under_add ((hc h k).movingMonomials_mul hd) (under_smul (hc h k) (mv F s a e))) (under_smul hd (u.eval (mv F s a))) using 1
    ext x; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, map_mul, MvPolynomial.eval_X]
    split_ifs
    · field_simp; ring
    · ring

variable (s) in
structure Good (ν : (F.Idx N → ℂ_[p]) → ℂ_[p]) (Q : MvPolynomial (F.Idx N) ℂ_[p]) (Ψ : Matrix (Fin N) (Fin N) K → ℂ_[p]) : Prop where
  ok : F.Ok s Ψ (ν ∘ mc F s)
  dom : ∃ h c, Under (doms N K s h) c fun x => ν (mv F s x) * cfn F s Ψ 1 Q x
  eq : (tt F s fun x => ν (mv F s x.1) * cfn F s Ψ 1 Q x) = F.cls s Ψ (ν ∘ mc F s) Q

variable {ν : (F.Idx N → ℂ_[p]) → ℂ_[p]} {D P Q : MvPolynomial (F.Idx N) ℂ_[p]} {Ψ Ψ' : Matrix (Fin N) (Fin N) K → ℂ_[p]}

theorem Good.add (a : Good F s ν Q Ψ) (b : Good F s ν Q Ψ') : Good F s ν Q (Ψ + Ψ') := by
  obtain ⟨h, c, k⟩ := a.dom
  obtain ⟨h', c', k'⟩ := b.dom
  have e (x) : cfn F s (Ψ + Ψ') 1 Q x = cfn F s Ψ 1 Q x + cfn F s Ψ' 1 Q x := by simp only [cfn, Pi.add_apply, add_mul, add_div]
  refine ⟨⟨a.ok.zeros, a.ok.smooth.add b.ok.smooth, a.ok.compact.add b.ok.compact,
    C.Rec.Disc.ratOn_mono (Set.image_mono (Function.support_add Ψ Ψ')) (C.Rec.Disc.RF.den_union a.ok b.ok)⟩, ?_, ?_⟩ <;> simp only [e, mul_add]
  · exact ⟨_, _, under_add (k.under_doms_mono (le_max_left h h')) (k'.under_doms_mono (le_max_right h h'))⟩
  · refine (tt_add F k k').trans ?_
    rw [a.eq, b.eq]
    simp only [Model.cls, a.ok.add_left b.ok, LinearMap.add_apply, ZeroAtInftyContinuousMap.coe_add]

theorem good_small {u : MvPolynomial (F.Idx N) ℂ_[p]} (hΨ : IsCc Ψ) (e : ∀ y, ν y * (1 - u.eval y) = P.eval y) {w : GL (Fin N) K → ℂ_[p]}
    (hw : Under (movingMonomials N K s h) 1 w) (ew : ∀ x : GL (Fin N) K, Ψ x ≠ 0 → w x = u.eval (mv F s x))
    (lt : ∀ x, Ψ x ≠ 0 → ‖u.eval (mv F s x)‖ < ‖(p : ℂ_[p])‖) : Good F s ν Q Ψ := by
  have lt' := fun x k => (lt x k).trans C.Rec.Disc.ReciprocityFractions.p_lt
  have ok : F.Ok s Ψ (ν ∘ mc F s) := ⟨F.isZeros s, hΨ.1, hΨ.2, _, mc_mem F s (1 - u), Set.forall_mem_image.2 fun x k z => (lt' x k).ne (by
      rw [mc_pt, map_sub, map_one, sub_eq_zero] at z; rw [← z, norm_one]),
    by simpa only [Pi.mul_def, Function.comp_apply, map_sub, map_one, e] using mc_mem F s P⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → MvPolynomial (F.Idx N) ℂ_[p], ∀ j y, (G j).eval y = (1 - u.eval y ^ j) * ν y :=
    ⟨fun j => (∑ i ∈ .range j, u ^ i) * P, fun j y => by simp only [map_mul, map_sum, map_pow, ← e, ← geom_sum_mul_neg]; ring⟩
  obtain ⟨h', c, k⟩ := exists_under_doms_cfn F s hΨ P Q
  have un (j) : Under (doms N K s (max h h')) c (cfn F s Ψ (G j) Q) := by
    induction j with
    | zero => intro d r r0 _; simpa [Finsupp.linearCombination_apply, cfn, hG] using mul_nonneg k.nonneg r0
    | succ j ih =>
      refine under_congr ((((hw.movingMonomials_mono (le_max_left h h')).under_doms_mul ih).mono (one_mul c).le).add (k.under_doms_mono (le_max_right h h'))) fun x => ?_
      simp only [Pi.add_apply, Pi.mul_apply, cfn, hG, ← e]
      by_cases z : Ψ x = 0
      · simp only [z, zero_mul, zero_div, mul_zero, add_zero]
      · rw [ew x z]; unfold mv; ring
  have lim (x) : Tendsto (fun j => cfn F s Ψ (G j) Q x) atTop (𝓝 (ν (mv F s x) * cfn F s Ψ 1 Q x)) := by
    by_cases z : Ψ x = 0
    · simp only [cfn, z, zero_mul, zero_div, mul_zero, tendsto_const_nhds]
    have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (lt' x z)).const_sub 1).mul_const (ν (mv F s x) * cfn F s Ψ 1 Q x)
    rw [sub_zero, one_mul] at this
    exact this.congr fun j => by simp only [cfn, hG, map_one]; unfold mv; ring
  have lim' : Tendsto (fun j => polynomialClassVector F s Ψ (G j) Q) atTop (𝓝 (F.cls s Ψ (ν ∘ mc F s) Q)) := by
    have := (tendsto_cls F s ok (mc_mem F s u) (by simpa only [mc_pt] using lt) Q).const_sub (F.cls s Ψ (ν ∘ mc F s) Q)
    rw [sub_zero] at this
    refine this.congr fun j => sub_eq_of_eq_add (.trans ?_ (LinearMap.congr_fun
      ((C.Rec.Disc.RF.to' ok (C.Rec.Disc.hol_le_ratOn (mc_mem F s (G j)))).add_right (C.Rec.Disc.RF.ratOk_hol_mul ok (pow_mem (mc_mem F s u) j))) Q))
    refine congrArg (F.cls s Ψ · Q) (funext fun x => ?_)
    simp only [hG, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]; ring
  refine ⟨ok, ⟨_, _, .of_tendsto (.of_forall un) lim⟩, funext fun α => tendsto_nhds_unique ((tt_tendsto F (.of_forall un) lim).tendsto_at α) ?_⟩
  simp only [distribution_classicalFunction F s hΨ]
  exact ((C.Rec.Symb.ev α).continuous.tendsto _).comp lim'

theorem good (hΨ : IsCc Ψ) (e : ∀ y, ν y * D.eval y = P.eval y) (ne : ∀ x, Ψ x ≠ 0 → D.eval (mv F s x) ≠ 0) (Q) : Good F s ν Q Ψ := by
  have cp : IsCompact (Function.support Ψ) := hΨ.2.of_isClosed_subset (hΨ.1.isOpen_fiber 0).isClosed_compl subset_closure
  suffices ∃ U, IsClopen U ∧ Function.support Ψ ⊆ U ∧ ∀ Ψ, IsCc Ψ → Function.support Ψ ⊆ U → Good F s ν Q Ψ from
    this.elim fun _ k => k.2.2 Ψ hΨ k.2.1
  refine cp.induction_on (p := fun T => ∃ U, IsClopen U ∧ T ⊆ U ∧ ∀ Ψ, IsCc Ψ → Function.support Ψ ⊆ U → Good F s ν Q Ψ)
    ⟨∅, isClopen_empty, le_rfl, fun Ψ hΨ z => ?_⟩ (fun _ _ k ⟨U, a, b, c⟩ => ⟨U, a, k.trans b, c⟩) ?_ fun a ha => ?_
  · obtain rfl : Ψ = 0 := Function.support_eq_empty_iff.1 (Set.subset_empty_iff.1 z)
    have ok : F.Ok s 0 (ν ∘ mc F s) := ⟨F.isZeros s, hΨ.1, hΨ.2, _, mc_mem F s D, by simp,
      by simpa only [Pi.mul_def, Function.comp_apply, e] using mc_mem F s P⟩
    have z := ok.smul_left 0
    rw [zero_smul, zero_smul] at z
    refine ⟨ok, ⟨0, 0, fun d r _ _ => ?_⟩, funext fun α => Tendsto.limUnder_eq ?_⟩
    · simp [cfn, Finsupp.linearCombination_apply]
    · simp [cfn, Model.cls, z]
  · rintro S T ⟨U, u1, u2, u3⟩ ⟨W, w1, w2, w3⟩
    refine ⟨U ∪ W, u1.union w1, Set.union_subset_union u2 w2, fun Ψ hΨ k => ?_⟩
    rw [← U.indicator_self_add_compl Ψ]
    exact (u3 _ (isCc_indicator u1 hΨ) Set.support_indicator_subset).add F (w3 _ (isCc_indicator u1.compl hΨ) (by
      rw [Set.support_indicator]; exact fun x m => (k m.2).resolve_left m.1))
  · have p0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨u, P', u0, e'⟩ : ∃ u P' : MvPolynomial (F.Idx N) ℂ_[p], u.eval (mv F s a) = 0 ∧ ∀ y, ν y * (1 - u.eval y) = P'.eval y :=
      ⟨1 - .C (D.eval (mv F s a))⁻¹ * D, .C (D.eval (mv F s a))⁻¹ * P, by simp [ne a ha], fun y => by simp [← e, mul_left_comm]⟩
    obtain ⟨c, c0, hc⟩ := movingMonomials_small F s a u
    obtain ⟨h, h1, h2⟩ := ((c0.eventually (eventually_le_nhds one_pos)).and (eventually_all.2 fun i => eventually_all.2 fun j =>
      (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).eventually_ge_atTop ‖a i j‖)).exists
    have cl := (isClopen_box a h).inter ((IsUltrametricDist.isClopen_ball 0 ‖(p : ℂ_[p])‖).preimage (continuous_mv F s u))
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (cl.2.mem_nhds ⟨mem_box a h, by rw [Set.mem_preimage, u0]; exact Metric.mem_ball_self p0⟩), _, cl, le_rfl,
      fun Ψ hΨ k => good_small F hΨ e' ((hc h h2).mono h1) (fun x m => by rw [if_pos (k m).1, u0, sub_zero]) fun x m => mem_ball_zero_iff.1 (k m).2⟩

end DistributionRules

theorem tt_pol {Φ φ : GL (Fin N) K → ℂ_[p]} (hΦ : IsCc Φ) (f : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) {k : Emb p K → ℤ} (hk : ∀ σ ∈ cmType K s, N ≤ k σ)
    (e : ∀ x, φ x = Φ x * (∏ σ, (f σ).eval fun i => embIn ℂ_[p] σ (x⁻¹ i.1 i.2)) / algHom k x.det) :
    (∃ h c, Under (doms N K s h) c φ) ∧ tt F s φ = F.pol s Φ f k := by
  obtain ⟨D, P, ne, eq⟩ := nu_mem F s f k
  have G := good (s := s) F (LocalModelProperties.isCc_extendByZeroFromUnits hΦ) eq (fun x m => ne _ fun i => by
    obtain ⟨x, rfl⟩ := not_imp_comm.1 (LocalModelProperties.extendByZeroFromUnits_of_not_isUnit Φ) m
    exact LocalModelProperties.det_at_ne (F.emb (!s, i)) x) (F.weightDetPolynomial s f k)
  rw [funext fun x => (e x).trans (eq_nu_mul_classicalFunction F s Φ f hk x)]
  exact ⟨G.dom, G.eq⟩

end ArtinAllFields.EF.An
