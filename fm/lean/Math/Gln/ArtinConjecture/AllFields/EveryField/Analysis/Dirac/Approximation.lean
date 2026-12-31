import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.FiniteDifferences
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.Trilinearity
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace ArtinAllFields.EF.An.Dir
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology Function Metric
variable {p N h n : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool)
  {a b : Matrix (Fin N) (Fin N) K} {ε : ℝ}

local instance ultraMat : IsUltrametricDist (Matrix (Fin N) (Fin N) K) := inferInstanceAs (IsUltrametricDist (Fin N → Fin N → K))
local instance properMat : ProperSpace (Matrix (Fin N) (Fin N) K) := FiniteDimensional.proper ℚ_[p] _

theorem r0 : 0 < (p : ℝ)⁻¹ := by simpa using hp.1.pos
theorem r1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.1.one_lt)

def bl (h : ℕ) (a : Matrix (Fin N) (Fin N) K) := closedBall a ((p : ℝ)⁻¹ ^ h)
def ind (h : ℕ) (a : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K → ℂ_[p] := (bl h a).indicator 1

theorem mem_entrywiseBall : b ∈ bl h a ↔ ∀ i j, ‖b i j - a i j‖ ≤ (p : ℝ)⁻¹ ^ h := mem_closedBall_iff_norm.trans (Matrix.norm_le_iff (by positivity))
theorem bl_mem_nhds (h) (a : Matrix (Fin N) (Fin N) K) : bl h a ∈ 𝓝 a := closedBall_mem_nhds a (pow_pos r0 h)
theorem entrywiseBall_comm (m : b ∈ bl h a) : a ∈ bl h b := mem_closedBall_comm.1 m
theorem cc_ind : IsCc (ind h a) :=
  ⟨(LocallyConstant.charFn ℂ_[p] (U := bl h a) (IsUltrametricDist.isClopen_closedBall a (pow_pos (r0 (p := p)) h).ne')).2,
    .intro (K := bl h a) (isCompact_closedBall a _) fun _ m => Set.indicator_of_notMem m _⟩

theorem cc_sum {Ψ : Matrix (Fin N) (Fin N) K → ℂ_[p]} (c : IsCc Ψ) : ∀ᶠ n in atTop, ∃ T : Finset _, ∑ a ∈ T, Ψ a • ind n a = Ψ :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (r0 (p := p)).le r1).eventually (cc_balls (X := Matrix (Fin N) (Fin N) K) c)).mono fun n k => k (pow_pos r0 n)

def yy (h : ℕ) (a : Matrix (Fin N) (Fin N) K) (i : F.Idx N) : MvPolynomial (F.Idx N) ℂ_[p] := (p / p ^ h : ℂ_[p]) • (.X i - co F (!s) i a • 1)

theorem norm_scaled_coord_sub_le (m : b ∈ bl h a) (i) : ‖(p / p ^ h : ℂ_[p]) * (co F (!s) i b - co F (!s) i a)‖ ≤ (p : ℝ)⁻¹ := by
  have e (σ : Emb p K) (z) : ‖embIn ℂ_[p] σ z‖ = ‖z‖ := C.Rec.norm_emb (cEmb σ) z
  grw [co, co, ← map_sub, norm_mul, e, mem_entrywiseBall.1 m, norm_div, norm_pow, LocalModelProperties.norm_p, div_mul_cancel₀ _ (pow_pos r0 h).ne']

def Good (d : GL (Fin N) K →₀ C.Rec.M p (F.Idx N)) (ε : ℝ) (h : ℕ) (a : Matrix (Fin N) (Fin N) K) : Prop :=
  ∀ m q : F.Idx N → ℕ, (∀ i, q i ≤ h) → ‖err F s d (ind h a) (∏ i, yy F s h a i ^ m i) (∏ i, .X i ^ q i)‖ ≤ ε

theorem cfn_prod_yy_pow_apply (Ψ) (m q : F.Idx N → ℕ) (x) : cfn F s Ψ (∏ i, yy F s h a i ^ m i) (∏ i, .X i ^ q i) x =
    Ψ x * mono F (!s) m ((p / p ^ h : K) • (x.val - a)) * mono F s q x⁻¹.val.transpose / ∏ σ ∈ cmType K s, embIn ℂ_[p] σ x.det ^ N := by
  simp [cfn, mono, co, yy]

theorem null_prod {I S V : Type} [Finite S] {c : I × S → V} {l} (t : ∀ q, Tendsto (fun i => c (i, q)) cofinite l) : Tendsto c cofinite l := fun _ hU =>
  ((eventually_cofinite.1 (eventually_all.2 fun q => (t q).eventually_mem hU)).prod Set.finite_univ).subset fun j hj => ⟨fun k => hj (k j.2), trivial⟩

theorem good_gl (hε : 0 < ε) (h) (a : GL (Fin N) K) : ∃ d, Good F s d ε h a.val := by
  let I := (F.Idx N → ℕ) × Set.Iic fun _ : F.Idx N => h
  let f (j : I) := cfn F s (ind h a.val) (∏ i, yy F s h a.val i ^ j.1 i) (∏ i, .X i ^ j.2.1 i)
  refine (null_mem f (c := fun j => polynomialClassVector F s (ind h a.val) (∏ i, yy F s h a.val i ^ j.1 i) (∏ i, .X i ^ j.2.1 i)) ?_ ?_ ε hε).imp
    fun d hd m q hq => hd (m, ⟨q, hq⟩)
  · have t := tendsto_cvec_prod_pow_zero F s (cc_ind (h := h) (a := a.val)) (yy F s h a.val) (r0 (p := p)).le r1 fun j x hx => by
      simpa [yy, co] using norm_scaled_coord_sub_le F s (Set.mem_of_indicator_ne_zero hx) j
    refine null_prod fun q => ?_
    dsimp only
    exact t _
  · refine inv_single F s _ (uCl_app _ f) a (t := p / p ^ h) (by simp [hp.1.ne_zero]) (bl_mem_nhds h a.val) fun x hx => ?_
    convert Submodule.smul_mem _ (∏ σ ∈ cmType K s, embIn ℂ_[p] σ x.det ^ N) (eval_mem f x) using 1
    funext j
    simp only [f, cfn_prod_yy_pow_apply, Pi.smul_apply, smul_eq_mul, ind, Set.indicator_of_mem hx, Pi.one_apply, one_mul]
    exact (mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ ((map_ne_zero _).2 x.det.ne_zero))).symm

section
variable {F s} {d d' : GL (Fin N) K →₀ C.Rec.M p (F.Idx N)}

theorem Good.transfer (G : Good F s d ε n b) (le : h ≤ n) (hb : b ∈ bl h a) (m q : F.Idx N → ℕ) (hq : ∀ i, q i ≤ h) :
    ‖err F s d (ind n b) (∏ i, yy F s h a i ^ m i) (∏ i, .X i ^ q i)‖ ≤ ε := by
  have : IsUltrametricDist (C.Rec.M p (F.Idx N)) := C.Rec.Disc.RF.ultra
  suffices ∀ g ∈ Submonoid.closure (.range (yy F s h a)), ∀ k ∈ Submonoid.closure (.range (yy F s n b)), ‖err F s d (ind n b) (g * k) (∏ i, .X i ^ q i)‖ ≤ ε by
    simpa using this _ (Submonoid.mem_closure_range_iff_of_fintype.2 ⟨m, rfl⟩) 1 (one_mem _)
  intro g hg
  induction hg using Submonoid.closure_induction_left with
  | one =>
    intro k hk
    obtain ⟨m, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hk
    simpa using G m q fun i => (hq i).trans le
  | mul_left _ hy g _ ih =>
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
    have p0 : (p : ℂ_[p]) ≠ 0 := mod_cast hp.1.ne_zero
    have e : yy F s h a i = (p : ℂ_[p]) ^ l • yy F s (h + l) b i + ((p / p ^ h : ℂ_[p]) * (co F (!s) i b - co F (!s) i a)) • 1 := by
      rw [yy, yy, smul_smul, show (p : ℂ_[p]) ^ l * (p / p ^ (h + l)) = p / p ^ h by rw [pow_add]; field_simp]
      module
    intro k hk
    rw [mul_assoc, e, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_left_comm, err_add cc_ind, err_smul cc_ind, err_smul cc_ind]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_smul, norm_smul, norm_pow, LocalModelProperties.norm_p]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r0.le r1.le)).trans (ih _ (mul_mem (Submonoid.subset_closure ⟨i, rfl⟩) hk)))
      ((mul_le_of_le_one_left (norm_nonneg _) ((norm_scaled_coord_sub_le F s hb i).trans r1.le)).trans (ih _ hk))

theorem Good.move (G : Good F s d ε h b) (hb : a ∈ bl h b) : Good F s d ε h a := by
  rw [Good, ind, bl, ← IsUltrametricDist.closedBall_eq_of_mem hb]
  exact G.transfer le_rfl (entrywiseBall_comm hb)

theorem Good.congr (G : Good F s d ε h a) (e : ∀ x : GL (Fin N) K, x.val ∈ bl h a → d' x = d x) : Good F s d' ε h a := fun m q hq => by
  refine le_of_eq_of_le (congrArg norm (sub_left_inj.2 ?_)) (G m q hq)
  rw [← sub_eq_zero, ← Finsupp.sum_sub_index (by simp [smul_sub])]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases k : x.val ∈ bl h a
  · simp [e x k]
  · simp [cfn, ind, k]
end

theorem good_compact (hε : 0 < ε) (h) {S : Set (Matrix (Fin N) (Fin N) K)} (c : IsCompact S) : ∃ d, ∀ a ∈ S, Good F s d ε h a := by
  classical
  refine c.induction_on (p := fun S => ∃ d, ∀ a ∈ S, Good F s d ε h a) ⟨0, by simp⟩ (fun _ _ l k => k.imp fun _ k a m => k a (l m)) ?_ fun a _ => ?_
  · rintro S T ⟨d, hd⟩ ⟨e, he⟩
    refine ⟨d.filter (fun x => Good F s d ε h x.val) + e.filter fun x => ¬ Good F s d ε h x.val, fun a m => ?_⟩
    by_cases G : Good F s d ε h a
    · exact G.congr fun x hx => by simp [G.move hx]
    · exact (he a (m.resolve_left fun m => G (hd a m))).congr fun x hx => by
        simp [show ¬ Good F s d ε h x.val from fun k => G (k.move (entrywiseBall_comm hx))]
  · obtain ⟨x, hx⟩ := dense_gl.mem_nhds (bl_mem_nhds h a)
    obtain ⟨d, G⟩ := good_gl F s hε h x
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (bl_mem_nhds h a), d, fun _ => (G.move (entrywiseBall_comm hx)).move⟩

variable (N)

theorem good_seq : ∃ d : ℕ → _, ∀ ε > 0, ∀ h (a : Matrix (Fin N) (Fin N) K), ∀ᶠ n in atTop, Good F s (d n) ε h a := by
  have : IsUltrametricDist (C.Rec.M p (F.Idx N)) := C.Rec.Disc.RF.ultra
  choose d G using fun n : ℕ => good_compact F s (pow_pos (r0 (p := p)) n) n (isCompact_closedBall (0 : Matrix (Fin N) (Fin N) K) n)
  refine ⟨d, fun ε hε h a => ?_⟩
  filter_upwards [cc_sum (cc_ind (h := h) (a := a)), eventually_ge_atTop h, tendsto_natCast_atTop_atTop.eventually_ge_atTop ((p : ℝ)⁻¹ ^ h + dist a 0),
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r0 (p := p)).le r1).eventually (eventually_le_nhds hε)] with n ⟨T, e⟩ le big sm m q hq
  rw [← e, err_sum _ _ fun _ => cc_ind]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun b _ => ?_
  by_cases hb : b ∈ bl h a
  · rw [show ind h a b = 1 from Set.indicator_of_mem hb _, one_smul]
    exact ((G n b (closedBall_subset_closedBall' big hb)).transfer le hb m q hq).trans sm
  · rw [show ind h a b = 0 from Set.indicator_of_notMem hb _]; simp [hε.le]

theorem prod_cm (f : Emb p K → ℂ_[p]) : ∏ σ ∈ cmType K s, f σ = ∏ i, f (F.emb (s, i)) := by
  rw [cmType, Finset.prod_filter, F.prod_sides s]; simp

theorem exists_eq_cfn_of_mem_doms {f} (hf : f ∈ doms N K s h) : ∃ a ∈ closedBall 0 ((p : ℝ) ^ h), ∃ m q : F.Idx N → ℕ, (∀ i, q i ≤ h) ∧
    f = cfn F s (ind h a) (∏ i, yy F s h a i ^ m i) (∏ i, .X i ^ q i) := by
  classical
  obtain ⟨f, ⟨a, m, ha, e⟩, g, ⟨q, hq, e'⟩, rfl⟩ := hf
  refine ⟨a, mem_closedBall_zero_iff.2 ((Matrix.norm_le_iff (by positivity)).2 ha), fun i => m (F.emb (!s, i.1)) i.2.1 i.2.2,
    fun i => q (F.emb (s, i.1)) i.2.2 i.2.1, fun _ => hq _ _ _, funext fun x => ?_⟩
  beta_reduce
  rw [cfn_prod_yy_pow_apply, Pi.mul_apply, e, e', mul_div_assoc, Finset.prod_div_distrib]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)
  · simp [ind, Set.indicator_apply, mem_entrywiseBall, prod_cm F, mono, co, Fintype.prod_prod_type, mul_div_assoc, mul_comm (p / p ^ h : ℂ_[p])]
  · simp only [prod_cm F, mono, co, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun _ _ => Finset.prod_comm

theorem exists_dirac : ∃ d, IsDirac (N := N) F s d := by
  obtain ⟨d, G⟩ := good_seq N F s
  refine ⟨d, fun h => Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_, fun Ψ g Q c => tendsto_sub_nhds_zero_iff.1 ?_⟩
  · obtain ⟨n, hn⟩ := eventually_atTop.1 <| show ∀ᶠ n in atTop, ∀ a ∈ closedBall 0 ((p : ℝ) ^ h), Good F s (d n) (ε / 3) h a from
      (isCompact_closedBall _ _).induction_on (p := fun S => ∀ᶠ n in atTop, ∀ a ∈ S, Good F s (d n) (ε / 3) h a) (by simp)
        (fun _ _ l k => k.mono fun _ k a m => k a (l m)) (fun _ _ k l => (k.and l).mono fun _ k a m => m.elim (k.1 a) (k.2 a))
        fun a _ => ⟨_, mem_nhdsWithin_of_mem_nhds (bl_mem_nhds h a), (G _ (by positivity) h a).mono fun _ k _ => k.move⟩
    refine ⟨n, fun k hk l hl f hf => ?_⟩
    obtain ⟨a, ha, m, q, hq, rfl⟩ := exists_eq_cfn_of_mem_doms N F s hf
    have := norm_sub_le_of_le (hn k hk a ha m q hq) (hn l hl a ha m q hq)
    rw [err, err, sub_sub_sub_cancel_right, ← dist_eq_norm] at this
    exact this.trans_lt (by linarith)
  change Tendsto (fun n => err F s (d n) Ψ g Q) atTop (𝓝 0)
  have sm {u : ℕ → C.Rec.M p (F.Idx N)} (z : ℂ_[p]) (t : Tendsto u atTop (𝓝 0)) : Tendsto (z • u ·) atTop (𝓝 0) := by simpa using t.const_smul z
  induction Q using MvPolynomial.induction_on' with
  | add _ _ a b => simpa [err_add'] using a.add b
  | monomial q z =>
    rw [MvPolynomial.monomial_eq, Finsupp.prod_pow, MvPolynomial.C_mul']
    obtain ⟨h, ⟨T, e⟩, hq⟩ := ((cc_sum c).and (eventually_all.2 fun i => eventually_ge_atTop (q i))).exists
    simp only [err_smul']
    rw [← e]
    simp only [err_sum (Ψ := ind h) T Ψ fun _ => cc_ind]
    refine sm z ?_
    rw [← Finset.sum_const_zero (s := T)]
    refine tendsto_finset_sum _ fun a _ => sm _ ?_
    have m : g ∈ Algebra.adjoin ℂ_[p] (.range (yy F s h a)) := by
      refine Algebra.adjoin_le (Set.range_subset_iff.2 fun i => ?_) (MvPolynomial.adjoin_range_X.ge (Algebra.mem_top (x := g)))
      have := add_mem (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := yy F s h a) i)) (p / p ^ h : ℂ_[p])⁻¹)
        (Subalgebra.smul_mem _ (one_mem _) (co F (!s) i a))
      rwa [yy, inv_smul_smul₀ (by simp [hp.1.ne_zero]), sub_add_cancel] at this
    replace m := (Algebra.adjoin_eq_span _ _).le m
    induction m using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨m, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hg
      exact nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => (G ε hε h a).mono fun n k => mem_closedBall_zero_iff.2 (k m q hq)
    | zero => exact tendsto_const_nhds.congr fun n => by rw [← zero_smul ℂ_[p] (1 : MvPolynomial (F.Idx N) ℂ_[p]), err_smul cc_ind, zero_smul]
    | add _ _ _ _ a b => simpa [err_add cc_ind] using a.add b
    | smul z _ _ a => simpa only [err_smul cc_ind] using sm z a

end ArtinAllFields.EF.An.Dir
