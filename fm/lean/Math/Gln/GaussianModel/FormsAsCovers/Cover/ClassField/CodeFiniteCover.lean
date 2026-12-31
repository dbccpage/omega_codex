import Gln.GaussianModel.AllRanks.AmbientModel.Codes.Main
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.Mertens
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Grand Filter Topology MeasureTheory Finset
open GaussianFoundations.Integers (Above fieldOf primesIn most)

variable {L : Lin} [World L] [Arith L] {ι : Type} [Finite ι] {P : Set Nat.Primes} {A : ℝ → L.Sub ι} {Z : GaussianFoundations.Flow} {d : ℕ}

theorem exists_finite (h : Precode (matrices L) P A) (p : HasPositivePrimeWeight P) (u : UniformContinuous A) :
    ∃ (Z : GaussianFoundations.Flow) (N : Integers.Cover (thetaCode L) Z), Finite Z.ker ∧ N.field (A 0) ∧ ∀ t, N.act (Z.real t) (A 0) = A t := by
  let Θ := thetaCode L
  have := h.isCode p u
  rw [← Arith.primes_eq] at this
  obtain ⟨θ, -, h⟩ := this
  obtain ⟨Z', i, ρ, θ', -, pos, -, act, -, -, -, code⟩ := Integers.CodeSymmetries.out θ (h.sum θ.isCode_theta)
  obtain ⟨lA, lΘ⟩ := sup_le_iff.1 (Integers.fieldOf_prod (fun z => A (Flow.line.pos z)) fun z => Θ.A (Flow.line.pos z)).ge
  generalize (fieldOf fun z => (A (Flow.line.pos z)).prod (Θ.A (Flow.line.pos z))) = M at ρ act code lA lΘ
  have a (s) : M (A s) := by simpa using lA (Integers.fieldOf_self _ (Flow.line.real s))
  have b (s) : M (Θ.A s) := by simpa using lΘ (Integers.fieldOf_self _ (Flow.line.real s))
  replace act (u s) : ρ u (A s) = A (s + Z'.pos u) ∧ ρ u (Θ.A s) = Θ.A (s + Z'.pos u) := by
    rw [← Integers.prod_eq_prod, ← PHom.map_prod _ (a _) (b _)]
    simpa [pos] using act u (Flow.line.real s)
  let U : Above Θ Z' := ⟨M, ρ, Integers.fieldOf_le.2 ⟨ρ.constants_le, b⟩, fun u s => (act u s).2⟩
  let F : Above Θ .line := ⟨ρ.fixed, ρ.flow, U.le_fixed, fun u s => (U.act_theta _ s).trans (by simp)⟩
  have m : F.field (A 0) := ρ.fixed_apply.2 ⟨a 0, fun g e => by simp [act, e]⟩
  obtain ⟨condA, condB⟩ := Integers.Interpolation.out F θ'.toLine fun _ _ B m =>
    (code _ B (ρ.fixed_le m)).of_pos (θ := θ') (θ' := θ'.toLine) rfl rfl fun z z' e => (ρ.apply_of_fixed z m).trans (e ▸ rfl)
  obtain ⟨Z, N, _, le⟩ := (Integers.FinitenessCriterion.out F.le (Integers.hasPackings Θ.constants_le) (Integers.rich F.act.constants_le).swaps condA condB).exists_cover
    (closedFlow L).isClosure
  exact ⟨Z, N, ‹_›, le m, fun t => (N.flow_eq F le m (Flow.line.real t)).symm.trans ((act _ 0).1.trans (by simp))⟩

theorem eq_real [Finite Z.ker] {ζ : ℝ → Z} (pos : ∀ t, Z.pos (ζ t) = t) (add : ∀ s t, ζ (s + t) = ζ s * ζ t) (t) : ζ t = Z.real t := by
  let f : ℝ →+ Additive Z.ker := .mk' (fun t => .ofMul ⟨_, Z.pos_phase (ζ t)⟩) fun s t => Subtype.ext (by simp only [add, map_mul]; rfl)
  have : f (Nat.card (Additive Z.ker) • (t / Nat.card (Additive Z.ker))) = 0 := by rw [map_nsmul, card_nsmul_eq_zero']
  rw [nsmul_eq_mul, mul_div_cancel₀ _ (mod_cast Nat.card_pos.ne')] at this
  rw [← Z.real_mul_phase (ζ t), show Z.phase (ζ t) = 1 from congrArg Subtype.val this, pos, mul_one]

open Classical in
def HasShare (P : Set Nat.Primes) (d : ℕ) : Prop := ∀ ℓ > 0, ∀ᶠ s in atTop, ℓ - 1 ≤ d * ∑ p ∈ primesIn ℓ s with p ∈ P, Real.log (p : ℕ) / (p : ℕ)

theorem hasShare_splits (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] : HasShare {p | SplitsIn F p} (Module.finrank ℚ F) := fun ℓ z => by
  filter_upwards [(FPrime.tendsto_sum F z.le).eventually_const_le (sub_one_lt ℓ),
    FPrime.eventually_window (F := F) (FPrime.tendsto_p.eventually (SplitPrimes.eventually_fermat F))] with s le split
  refine le_of_le_of_eq ?_ (congrArg (_ * ·) (sum_image (f := fun q : ℕ => Real.log q / q) Nat.Primes.coe_nat_injective.injOn))
  exact le.trans (FPrime.sum_le_rat (f := fun q : ℕ => Real.log q / q) (fun 𝔭 m => mem_image_of_mem _ (by
    simp only [mem_filter]
    exact ⟨Integers.mem_primesIn.2 (FPrime.mem_window.1 m), split ℓ 𝔭 m 𝔭.p.2 ⟨_, SplitPrimes.mem_ofNorm.2 𝔭.pnorm_place⟩⟩)) fun _ _ => by positivity)

theorem hasPositivePrimeWeight_splitsIn (F : Type) [Field F] [NumberField F] : HasPositivePrimeWeight {p | SplitsIn F p} := by
  obtain ⟨c, pos, h⟩ := FPrime.exists_le_sum_splits F
  exact ⟨1, c * 1, by positivity, (h 1 one_pos).mono fun _ h => ⟨_, by simp +contextual, h⟩⟩

def phase (Z : GaussianFoundations.Flow) : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase

@[simp] theorem val_phase (z : Z) : (phase Z z).1 = Z.real (-Z.pos z) * z := rfl

theorem continuous_phase [Finite Z.ker] (g : Z.ker → ℝ) : Continuous fun z => g (phase Z z) := (continuous_of_discreteTopology (f := g)).comp (Z.continuous_phase.subtype_mk _)

theorem compact_pos {χ : ℝ → ℝ} (s : HasCompactSupport χ) : HasCompactSupport fun z => χ (Z.pos z) :=
  .of_support_subset_isCompact (Z.isCompact_preimage_pos s) fun _ h => subset_tsupport χ h

theorem integral_phase [Fintype Z.ker] {χ : ℝ → ℝ} (c : Continuous χ) (s : HasCompactSupport χ) (g : Z.ker → ℝ) :
    Fintype.card Z.ker * ∫ z, χ (Z.pos z) * g (phase Z z) = (∫ t, χ t) * ∑ a, g a := by
  have e (a : Z.ker) : ∫ z, χ (Z.pos z) * g (a * phase Z z) = ∫ z, χ (Z.pos z) * g (phase Z z) := by
    have zero : Z.pos a = 0 := a.2
    rw [← integral_mul_left_eq_self (fun z => χ (Z.pos z) * g (phase Z z)) a.1]
    simp [zero, show phase Z a = a from Subtype.ext (by simp [zero])]
  rw [← nsmul_eq_mul, ← card_univ, ← sum_eq_card_nsmul fun a _ => e a, ← integral_finsetSum _ fun a _ => ?_, ← Z.measurePreserving_pos.map_eq,
    integral_map Z.continuous_pos.aemeasurable c.aestronglyMeasurable, ← integral_mul_const]
  · simp only [← mul_sum, fun b => show ∑ a, g (a * b) = _ from Equiv.sum_comp (.mulRight b) g]
  · exact Continuous.integrable_of_hasCompactSupport ((c.comp Z.continuous_pos).mul (continuous_phase (g <| a * ·))) (compact_pos s).mul_right

theorem card_le_of_share (N : Integers.Cover (thetaCode L) Z) [Finite Z.ker] (share : HasShare P d) {C : Set Z.ker} (conj : ∀ a b, a * b ∈ C → b * a ∈ C)
    (h : ∀ᶠ x in most (thetaCode L).primes, x.1 ∈ P → ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → phase Z u ∈ C) : Nat.card Z.ker ≤ d * C.ncard := by
  classical
  have := Fintype.ofFinite Z.ker
  obtain ⟨_, Fr, pos, period, -, cheb⟩ := Integers.HasFrobenius.out N (Integers.lie_iff.2 ⟨{1}, by simp, fun S s => S.eq_bot_iff_forall.2 s⟩)
  have bad : Integers.HoldsForMostPlaces (thetaCode L).primes fun x => x.1 ∈ P → phase Z (Fr x.1) ∈ C := Integers.most_iff.2 <| by
    filter_upwards [h, Integers.most_le_likely period] with x h ⟨u, m, c⟩ mem
    obtain ⟨w, rfl⟩ := isConj_iff.1 c
    rw [← inv_mul_cancel_left w (Fr _), map_mul]
    exact conj _ _ (map_mul (phase Z) .. ▸ h mem _ m (by simp [pos]))
  suffices ∀ ℓ > (0 : ℝ), Nat.card Z.ker * (2 * ℓ - 1) ≤ d * (2 * (ℓ + 1) * C.ncard) by
    by_contra! lt
    replace lt : (d * C.ncard + 1 : ℝ) ≤ Nat.card Z.ker := mod_cast lt
    have z : (0 : ℝ) ≤ d * C.ncard := by positivity
    nlinarith [this (2 * (d * C.ncard) + 1) (by positivity)]
  intro ℓ ℓ0
  let χ : ContDiffBump (0 : ℝ) := ⟨ℓ, ℓ + 1, ℓ0, lt_add_one ℓ⟩
  let g (a : Z.ker) : ℝ := if a ∈ C then 1 else 0
  have g0 (a) : 0 ≤ g a := by positivity
  have mass : ∫ t, χ t ≤ 2 * (ℓ + 1) := (χ.integral_le_measure_closedBall volume).trans_eq (Real.volume_real_closedBall χ.rOut_pos.le)
  grw [← mass, show (C.ncard : ℝ) = ∑ a, g a by simp [g, Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_subtype],
    ← integral_phase χ.continuous χ.hasCompactSupport, mul_left_comm, Nat.card_eq_fintype_card]
  gcongr
  have lim := cheb (fun z => χ (Z.pos z) * g (phase Z z)) ((χ.continuous.comp Z.continuous_pos).mul (continuous_phase g)) (compact_pos χ.hasCompactSupport).mul_right
    fun x y => by simp only [g, Z.pos_mul, add_comm, map_mul, Iff.intro (conj (phase Z x) (phase Z y)) (conj _ _)]
  have back := tendsto_atTop_add_const_right _ (-ℓ) tendsto_id
  refine le_of_le_of_eq (ge_of_tendsto ((lim.add (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (bad (2 * ℓ))).comp back)).const_mul (d : ℝ)) ?_) (by simp)
  filter_upwards [back.eventually (share (2 * ℓ) (by positivity))] with s le
  refine le.trans (mul_le_mul_of_nonneg_left ?_ d.cast_nonneg)
  have z (p : Nat.Primes) (u) : 0 ≤ Real.log p / p * (χ (Z.pos u) * g (phase Z u)) := mul_nonneg (Integers.weight_pos p).le (mul_nonneg χ.nonneg (g0 _))
  refine le_trans ?_ (add_le_add (Summable.sum_le_tsum (primesIn (2 * ℓ) (s + -ℓ)) (fun p _ => z p _) (summable_of_hasFiniteSupport
    (eventually_cofinite.1 ((Integers.tendsto_log_prime.eventually_ge_atTop (s + (ℓ + 1))).mono fun p le => ?_)))) le_rfl)
  · simp only [Function.comp, id]
    rw [Integers.window_apply, ENNReal.toReal_sum fun _ _ => by finiteness, ← sum_add_distrib, sum_filter]
    refine sum_le_sum fun p m => ?_
    have ⟨a, b⟩ := Integers.mem_primesIn.1 m
    have w := (Integers.weight_pos p).le
    rw [χ.one_of_mem_closedBall (by simp [pos, χ, abs_le]; constructor <;> linarith), map_mul, show phase Z (Z.real (-s)) = 1 from Subtype.ext (by simp [← Z.real_add])]
    by_cases x : p ∈ P <;> by_cases y : phase Z (Fr p) ∈ C <;> simp [g, x, y, w]
  · beta_reduce; rw [χ.zero_of_le_dist (by simp [pos, χ, le_abs]; left; linarith)]; simp

theorem exists_conj (h : Precode (matrices L) P A) (p : HasPositivePrimeWeight P) (u : UniformContinuous A) (M : Integers.Cover (thetaCode L) Z) (all : intClosure L ≤ M.field)
    {S : Subgroup Z.ker} [normal : S.Normal] (share : HasShare P S.index) (le : ∀ g : Z.ker, M.act g (A 0) = A 0 → g ∈ S) {g} (mem : g ∈ S) :
    ∃ x, M.act (x * g * x⁻¹ : Z.ker) (A 0) = A 0 := by
  obtain ⟨Y, N, _, m, flow⟩ := exists_finite h p u
  obtain ⟨f, -, onto, res⟩ := N.galExt.exists_onto M.galExt (.refl _) (by simp) (by simpa using (exists_act_frob N 0).1.trans all)
  replace res (g : Z.ker) : M.act g (A 0) = N.act (f g) (A 0) := res g m
  have ker : f.ker ≤ S := fun g e => le g (by rw [res, f.mem_ker.1 e]; exact N.act.one_apply m)
  have := h.isCode p u
  rw [← Arith.primes_eq] at this
  obtain ⟨θ, given, code⟩ := this
  have split (g : Y.ker) : ∀ᶠ x in most (thetaCode L).primes, x.1 ∈ P → ∀ u ∈ N.act.periods x.2, Y.pos u = Real.log x.1 → Y.phase u = g → N.act g (A 0) = A 0 := by
    by_cases k : N.act g (A 0) = A 0; · simp [k]
    have d := half_pos (dist_pos.2 (Ne.symm k))
    filter_upwards [Integers.most_le_likely (N.dist_period m d), eventually_inf_principal.1 ((code.tendsto_val 1).eventually_lt_const d)] with x h l mem u per pos e
    have := h u per _ (Y.pos_phase u)
    rw [← Y.phase_apply, e, pos, flow] at this
    replace l := l (given.ge mem)
    simp only [one_mul, GaussianFoundations.Flow.pos_one, GaussianFoundations.Flow.pos_inv, θ.pos_cls] at l; linarith
  let C := {g | ∃ x, N.act (x * g * x⁻¹ : Y.ker) (A 0) = A 0}
  have big := card_le_of_share N share (C := C) (fun a b ⟨x, e⟩ => ⟨x * a, by simpa [mul_assoc] using e⟩)
    ((eventually_all.2 split).mono fun x h mem u per pos => ⟨1, by simpa using h (phase Y u) mem u per pos rfl⟩)
  rw [← (S.map f).index_mul_card, S.index_map_eq onto ker] at big
  obtain ⟨x, e⟩ := (Set.eq_of_subset_of_ncard_le (s := C) (t := S.map f) (onto.forall.2 fun g m => by
    obtain ⟨x, e⟩ := onto.exists.1 m
    exact ⟨g, by simpa [mul_assoc] using normal.conj_mem _ (le (x * g * x⁻¹) (by rwa [res, map_mul, map_mul, map_inv])) x⁻¹, rfl⟩)
    (Nat.le_of_mul_le_mul_left big (S.index_map_eq onto ker ▸ Subgroup.index_ne_zero_of_finite.bot_lt))).ge ⟨g, mem, rfl⟩
  obtain ⟨x, rfl⟩ := onto x
  exact ⟨x, by rwa [res, map_mul, map_mul, map_inv]⟩

end FormsAsCovers.Cover.ClassField
