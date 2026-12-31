import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.LongChainStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.Laws
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.DistancesToSteps

open Fintype Finset MeasureTheory ProbabilityTheory
open scoped NNReal Pointwise
noncomputable section
namespace PeriodBoundGradedLattices.Ar
open AbcFoundations HCone Classical HeightLimitLattices HeightLimitLattices.Nm
variable {F : Type} [Field F] {ι : Type}

def wp (n : ι → ℕ) (V : ι → Var Name) (J : Finset ι) : LeveledPartitionParty Name := fun t =>
  if t ≤ 0 then ⊥ else (J.filter fun i => t ≤ n i).inf V
theorem wp_on (n : ι → ℕ) {V : ι → Var Name} {J : Finset ι} {I} (h : ∀ i ∈ J, (V i).IsVariableOn I) : (wp n V J).IsOn I where
  mono s t l := by
    unfold wp
    split_ifs with a b b
    exacts [le_rfl, bot_le, absurd (l.trans b) a, Finset.inf_mono (Finset.monotone_filter_right _ fun i _ x => l.trans x)]
  finite := ((J.powerset.finite_toSet.image fun s => s.inf V).insert ⊥).subset (by
    rintro _ ⟨t, rfl⟩
    unfold wp
    split_ifs
    exacts [.inl rfl, .inr ⟨_, Finset.mem_powerset.2 (filter_subset _ _), rfl⟩])
  left t := ⟨t - (⌈t⌉ - 1), by linarith [Int.ceil_lt_add_one t], fun s hs => by
    have e : ⌈s⌉ = ⌈t⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil t)⟩
    have k : ∀ m : ℕ, s ≤ m ↔ t ≤ m := fun m => by
      rw [← Int.cast_natCast, ← Int.ceil_le, ← Int.ceil_le, e]
    have k0 : s ≤ 0 ↔ t ≤ 0 := by simpa using k 0
    simp only [wp, k, k0]⟩
  low := ⟨0, if_pos le_rfl⟩
  high := ⟨(J.sup n : ℕ) + 1, by
    rw [wp, if_neg (not_le.2 (by positivity)), filter_false_of_mem, Finset.inf_empty]
    intro i hi
    have : (n i : ℝ) ≤ (J.sup n : ℕ) := by exact_mod_cast Finset.le_sup hi
    linarith⟩
  pos t ht := by
    rw [wp, if_neg ht.not_ge]
    exact Finset.le_inf fun i hi => h i (mem_filter.1 hi).1
  neg t ht := by
    rw [LeveledPartitionParty.read, wp, if_pos ht, bot_sup_eq]
    refine le_antisymm bot_le fun ω ω' x => (funext fun m => ?_ : ω = ω')
    by_cases a : m ∈ I
    exacts [congrFun x.1 ⟨m, a⟩, congrFun x.2 ⟨m, a⟩]

theorem F_scale (W : LeveledPartitionPartyModel F) {x : LeveledPartitionParty Name} {I} {c : ℝ≥0} (hc : 0 < c) (h : x.IsOn I) (h' : (x.scale c).IsOn I) :
    W.F (x.scale c) = c • W.F x := by
  have cm : ∀ s t, x.read I s ≤ x.read I t ∨ x.read I t ≤ x.read I s := fun s t =>
    (le_total s t).imp (fun a => sup_le_sup_right (h.mono a) _) fun a => sup_le_sup_right (h.mono a) _
  have lv : ∀ u, (x.scale c).level I u = c * x.level I u := fun u => by
    rw [LeveledPartitionParty.level, LeveledPartitionParty.level, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg c.coe_nonneg]
    congr 1
    ext t
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by exact_mod_cast hc.ne'), smul_eq_mul, ← div_eq_inv_mul]
    rfl
  have a := W.inner_eq_entropyInner_of_oneChain (show LeveledPartitionParty.OneChain I x x from ⟨h, h, cm⟩)
  have b := W.inner_eq_entropyInner_of_oneChain (show LeveledPartitionParty.OneChain I (x.scale c) x from ⟨h', h, fun s t => cm _ _⟩)
  have d := W.inner_eq_entropyInner_of_oneChain (show LeveledPartitionParty.OneChain I (x.scale c) (x.scale c) from ⟨h', h', fun s t => cm _ _⟩)
  simp only [LeveledPartitionParty.entropyInner, lv, mul_assoc, mul_left_comm _ (c : ℝ), intervalIntegral.integral_const_mul] at a b d
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_eq, nrm_smul, coneInner_smul_right, mul_pow, ← coneInner_self, ← coneInner_self, a, b, d]
  ring

theorem wp_one (W : LeveledPartitionPartyModel F) (n : ι → ℕ) {V : ι → Var Name} {i I} (h : (V i).IsVariableOn I) :
    W.F (wp n V {i}) = (n i : ℝ≥0) • W.F (LeveledPartitionParty.F (V i)) := by
  rcases Nat.eq_zero_or_pos (n i) with e | e
  · rw [e, Nat.cast_zero, HCone.zero_smul, ← W.F_zero]
    congr 1
    funext t
    by_cases a : t ≤ 0 <;> simp [wp, LeveledPartitionParty.zero, LeveledPartitionParty.F, filter_singleton, e, a]
  · have p : (0 : ℝ) < n i := by exact_mod_cast e
    have : wp n V {i} = (LeveledPartitionParty.F (V i)).scale (n i : ℝ≥0) := funext fun t => by
      simp only [wp, LeveledPartitionParty.scale, LeveledPartitionParty.F, filter_singleton, NNReal.coe_natCast, div_le_iff₀ p, zero_mul, one_mul]
      split_ifs <;> simp
    rw [this]
    exact F_scale W (by exact_mod_cast e) (LeveledPartitionParty.isOn_F h) (this ▸ wp_on n (by simpa using h))

theorem wp_sum (W : LeveledPartitionPartyModel F) (n : ι → ℕ) (K : ι → Finset Name) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (γ : GG Name)
    (Ψ : (ι → ℝ≥0) → W.M.F) (ad : ∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) (sm : ∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a)
    (h : ∀ i, Ψ (Pi.single i 1) = W.mv γ (W.F (LeveledPartitionParty.F (fine (K i))))) (J : Finset ι) :
    Ψ (∑ i ∈ J, (n i : ℝ≥0) • Pi.single i 1) = W.mv γ (W.F (wp n (fun i => fine (K i)) J)) := by
  induction J using Finset.induction_on with
  | empty =>
    have : wp n (fun i => fine (K i)) ∅ = .zero := funext fun t => by simp [wp, LeveledPartitionParty.zero, LeveledPartitionParty.F]
    rw [this, W.F_zero, W.mv_zero]
    simpa using sm 0 0
  | insert i J hi ih =>
    have : wp n (fun i => fine (K i)) (insert i J) = (wp n (fun i => fine (K i)) {i}).add (wp n (fun i => fine (K i)) J) :=
      funext fun t => by
        simp only [wp, LeveledPartitionParty.add, filter_insert, filter_singleton]
        split_ifs <;> simp
    rw [sum_insert hi, ad, sm, h, ih, this, W.add (K i) (J.biUnion K) _ _ (wp_on n (by simp [Var.IsVariableOn]))
      (wp_on n fun j hj => fine_anti' (Finset.subset_biUnion_of_mem K hj))
      ((Finset.disjoint_biUnion_right _ _ _).2 fun j hj => hd _ _ (by rintro rfl; exact hi hj)), W.mv_box,
      wp_one W n (I := K i) le_rfl, W.mv_smul]

variable {Ω : Type} [Fintype Ω] {I : Finset Name} (e : Wd I ≃ Ω)
theorem wp_flat (W : LeveledPartitionPartyModel F) [Fintype ι] {Γ : ι → Type} [∀ i, Fintype (Γ i)] (Y : ∀ i, Ω → Γ i)
    (hY : Unif fun ω i => Y i ω) (n : ι → ℕ) (Ψ : (ι → ℝ≥0) → W.M.F) (ad : ∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b)
    (sm : ∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a) (h : ∀ i, Ψ (Pi.single i 1) = W.F (LeveledPartitionParty.F (vr e (Setoid.ker (Y i))))) :
    Ψ (fun i => n i) = W.F (wp n (fun i => vr e (Setoid.ker (Y i))) univ) := by
  have ne : ∀ i, Nonempty (Γ i) := fun i => ⟨Y i (e 0)⟩
  choose K hK eK using fun i => exists_finset_word_equiv (Γ i) (Fintype.equivFin ι i)
  have eK := fun i => (eK i).some
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := fun i j h => Finset.disjoint_left.2 fun n hi hj =>
    h ((Fintype.equivFin ι).injective (Fin.ext ((hK i n hi).symm.trans (hK j n hj))))
  let T := I ∪ univ.biUnion K
  have hT : ∀ i, K i ⊆ T := fun i => (Finset.subset_biUnion_of_mem K (mem_univ i)).trans Finset.subset_union_right
  have u₁ : Unif fun (b : Wd T) i => eK i (rs (K i) (extend T b)) :=
    (uniform_partition_finite_set K hd T hT).compP (unif_equiv (Equiv.piCongrRight eK))
  have u₂ : Unif fun (b : Wd T) i => Y i (e (rs I (extend T b))) :=
    ((uniform_partition_finite_set (fun _ : Unit => I) (fun _ _ h => absurd rfl h) T fun _ => Finset.subset_union_left).compP
      (unif_equiv ((Equiv.funUnique Unit (Wd I)).trans e))).compP hY
  obtain ⟨g, hg, hf⟩ := exists_conj T (fun ω i => eK i (rs (K i) ω)) (fun ω i => Y i (e (rs I ω)))
    (fun ω ω' h => funext fun i => congrArg (eK i) (fine_anti' (hT i) h))
    (fun ω ω' h => funext fun i => congrArg (fun z => Y i (e z)) (fine_anti' Finset.subset_union_left h))
    fun a => by
      unfold fibCard
      convert u₁.fib_eq u₂ a
  let γ : GG Name := ⟨g, T, hg⟩
  have mv : ∀ i, Var.move g (fine (K i)) = vr e (Setoid.ker (Y i)) := fun i => Setoid.ext fun ω ω' => by
    have hf' : ∀ ω, eK i (rs (K i) (g.symm ω)) = Y i (e (rs I ω)) := fun ω => by
      simpa using (congrFun (hf (g.symm ω)) i).symm
    change rs _ _ = rs _ _ ↔ Y i _ = Y i _
    rw [← hf', ← hf', (eK i).apply_eq_iff_eq]
  have := wp_sum W n K hd γ Ψ ad sm (fun i => by
    rw [h, W.mv_F γ ⟨_, LeveledPartitionParty.isOn_F (I := K i) le_rfl⟩, LeveledPartitionParty.move_F, ← mv]) univ
  rw [W.mv_F γ ⟨T, wp_on n fun i _ => fine_anti' (hT i)⟩] at this
  refine ((congrArg Ψ (pi_eq_sum_univ' _)).trans this).trans (congrArg _ (funext fun t => ?_))
  simp only [LeveledPartitionParty.move, wp, ← mv]
  split_ifs
  · exact le_antisymm (fun _ _ x => g.symm.injective x) bot_le
  · exact Finset.comp_inf_eq_inf_comp (Var.move g) (fun _ _ => rfl) rfl

theorem dist_clip_le_norm_sq_div : ∃ m : ℝ, 0 ≤ m ∧ ∀ (F : Type) [Field F] (A : LeveledPartitionPartyModel F) y (a : ℝ≥0), IsP A y → 0 < a →
    dist y (y.clip a) ≤ nrm y ^ 2 / a * m := by
  have hi : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
    refine this.congr (.of_forall fun z => ?_)
    simp only [id, Real.norm_eq_abs]
    exact Even.pow_abs (by decide) z
  have hm : 0 ≤ ∫ z, z ^ 4 ∂gaussianReal 0 1 := integral_nonneg fun z => by positivity
  refine ⟨_, Real.sqrt_nonneg (∫ z, z ^ 4 ∂gaussianReal 0 1), fun F _ A y a hy ha => ?_⟩
  have ha : (0 : ℝ) < a := ha
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [Fil.dist_clip_sq, par_law hy, integral_map (by fun_prop) (by fun_prop), mul_pow, Real.sq_sqrt hm, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) (hi.const_mul _) (.of_forall fun z => ?_)
  have h1 : max (|nrm y * z| - a) 0 ≤ (nrm y * z) ^ 2 / a := by
    refine max_le ?_ (by positivity)
    rw [le_div_iff₀ ha, ← sq_abs]
    nlinarith [sq_nonneg (|nrm y * z| - a), abs_nonneg (nrm y * z)]
  exact (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans (le_of_eq (by ring))

theorem step_cont (W : LeveledPartitionPartyModel F) {x : LeveledPartitionParty Name} (hx : x.Plus) (h : 0 < nrm (W.F x)) :
    Continuous fun a => val ((W.F x).step a) := by
  have e : ∀ a, val ((W.F x).step a) = (gaussianReal 0 1).real {z | a ≤ nrm (W.F x) * z} := fun a => by
    rw [FiniteLengthSystem.val_eq_length, W.length_step_of_plus hx, (W.mean_F hx).2, normalTail]
  simp only [e]
  refine (LipschitzWith.of_le_add_mul (nrm (W.F x)).toNNReal⁻¹ fun a b => ?_).continuous
  refine (gauss_gap h (dist_nonneg (x := a) (y := b))).trans (add_le_add (measureReal_mono fun z l => ?_) ?_)
  · simp only [Set.mem_setOf_eq] at l ⊢
    have := (abs_le.1 (Real.dist_eq a b).ge).1
    linarith
  · rw [NNReal.coe_inv, Real.coe_toNNReal _ h.le, div_eq_inv_mul]

theorem couple₂ {Γ Z : Type} [Fintype Γ] [Fintype Z] {w : ℕ} (ν : UniformizingLabelling Ω w) {f : Ω → Γ} {ζ : Ω → Z} {ε : ℝ}
    (hw : card (Γ × Z) ≤ w) (h : IsNearUniform ε fun ω => (f ω, ζ ω)) (u : Unif ζ) :
    ∃ f' : Ω × Fin w.factorial → Γ, Unif (fun ω => (f' ω, ζ ω.1)) ∧ FiniteEntropy₂.pr (fun ω => f ω.1 ≠ f' ω) ≤ ε := by
  have : Nonempty (Γ × Z) := ⟨f (ν.e 0).1, ζ (ν.e 0).1⟩
  obtain ⟨g, hg, hp⟩ := couple' ν hw h
  have u₁ : Unif fun ω : Ω × Fin w.factorial => ζ ω.1 := (unif_fst _).compP u
  have u₂ : Unif fun ω => (g ω).2 := hg.compP (f := Prod.snd) fun a b =>
    Finset.card_bijective (Prod.map id (Equiv.swap a b)) (Function.bijective_id.prodMap (Equiv.swap a b).bijective)
      fun w => by simp [Equiv.swap_apply_eq_iff]
  let c : (Ω × Fin w.factorial → Z) → Ω × Fin w.factorial → (Ω × Fin w.factorial) ⊕ Z :=
    fun v ω => if ζ ω.1 = (g ω).2 then .inl ω else .inr (v ω)
  have fb : ∀ a, card {ω // c (fun ω => ζ ω.1) ω = a} = card {ω // c (fun ω => (g ω).2) ω = a} := by
    rintro (a | a) <;> rw [Fintype.card_subtype, Fintype.card_subtype]
    · congr 1
      ext ω
      simp only [c, mem_filter]
      split_ifs <;> simp
    · have k : ∀ v, (univ.filter fun ω => c v ω = .inr a) = (univ.filter fun ω => v ω = a).filter fun ω => ¬ζ ω.1 = (g ω).2 :=
        fun v => by
          ext ω
          simp only [c, mem_filter]
          split_ifs with x <;> simp [x]
      have k₁ := card_filter_add_card_filter_not (s := univ.filter fun ω : Ω × Fin w.factorial => ζ ω.1 = a) fun ω => ζ ω.1 = (g ω).2
      have k₂ := card_filter_add_card_filter_not (s := univ.filter fun ω => (g ω).2 = a) fun ω => ζ ω.1 = (g ω).2
      have k₃ : ((univ.filter fun ω : Ω × Fin w.factorial => ζ ω.1 = a).filter fun ω => ζ ω.1 = (g ω).2) =
          (univ.filter fun ω => (g ω).2 = a).filter fun ω => ζ ω.1 = (g ω).2 := by
        ext ω
        simp only [mem_filter]
        exact and_congr_left fun x => by rw [x]
      have k₄ := u₁.fib_eq u₂ a
      rw [k₃] at k₁
      convert (show ((univ.filter fun ω : Ω × Fin w.factorial => ζ ω.1 = a).filter fun ω => ¬ζ ω.1 = (g ω).2).card =
        ((univ.filter fun ω => (g ω).2 = a).filter fun ω => ¬ζ ω.1 = (g ω).2).card by omega) using 2
      · convert k _
      · convert k _
  let σ := Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (fb a)
  have hσ : ∀ ω, c (fun ω => (g ω).2) (σ ω) = c (fun ω => ζ ω.1) ω := Equiv.ofFiberEquiv_map _
  have s : ∀ ω, (g (σ ω)).2 = ζ ω.1 ∧ (ζ ω.1 = (g ω).2 → σ ω = ω) := fun ω => by
    have := hσ ω
    simp only [c] at this
    split_ifs at this with x y y
    · have := Sum.inl.inj this
      exact ⟨by rw [this, y], fun _ => this⟩
    · exact ⟨Sum.inr.inj this, fun z => absurd z y⟩
  refine ⟨fun ω => (g (σ ω)).1, ?_, (probability_mono_of_imp fun ω x y => x ?_).trans hp⟩
  · simp only [← fun ω => (s ω).1]
    exact (unif_equiv σ).compP hg
  · beta_reduce
    rw [(s ω).2 (congrArg Prod.snd y)]
    exact congrArg Prod.fst y

end PeriodBoundGradedLattices.Ar
