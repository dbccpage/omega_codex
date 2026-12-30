import Gln.GaussianModel.AllRanks.AmbientModel.Codes.Basic
import Gln.GaussianModel.AllRanks.AmbientModel.Codes.SplitPrimes
import Gln.GaussianModel.AllRanks.Heights.Embeddings
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.ExactCovers
import Gln.GaussianModel.MaassForms.TwoLegs.Square.InducedIdeleClasses
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Counting.ExtremeSlopes

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Real
open GaussianFoundations.Integers (Classes Cover Above fieldOf window primesIn)
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {ι : Type} [Finite ι] {P : Set Nat.Primes} {A : ℝ → L.Sub ι} {X : L.Sub ι}

theorem Precode.isCode {W : AllFields τ L} (h : Precode W P A) (p : HasPositivePrimeWeight P) (u : UniformContinuous A) :
    ∃ θ : Classes (primeDivisorsOfAllFields W) .line, θ.given = {x | x.1 ∈ P} ∧ θ.IsCode fun z => A (Flow.line.pos z) := by
  classical
  obtain ⟨ℓ, c, z, heavy⟩ := p
  have weight (B : Set Nat.Primes) (T) : window (primeDivisorsOfAllFields W) ℓ T {x | x.1 ∈ B} = .ofReal (∑ p ∈ primesIn ℓ T with p ∈ B, log (p : ℕ) / (p : ℕ)) := by
    rw [Integers.window_apply, ENNReal.ofReal_sum_of_nonneg fun p _ => (Integers.weight_pos p).le, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => by split_ifs with m <;> simp [m]
  refine ⟨⟨{x | x.1 ∈ P}, fun x => Flow.line.real (log (x.1 : ℕ)), measurable_fst .of_discrete,
    (Measurable.of_discrete (f := fun p : Nat.Primes => Flow.line.real (log (p : ℕ)))).comp measurable_fst, by simp, ℓ, .ofReal c, by simpa,
    heavy.mono fun T ⟨S, m, l⟩ => ?_⟩, rfl, u, h.cheap, fun ε e => ?_⟩
  · rw [weight]
    exact ENNReal.ofReal_le_ofReal (l.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p k => Finset.mem_filter.2 ⟨Integers.mem_primesIn.2 (m p k).2, (m p k).1⟩)
      fun p _ _ => (Integers.weight_pos p).le))
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) (log 4 * exp ℓ)
  obtain ⟨a, pos, k⟩ := h.crosses (δ * ε) (by positivity)
  refine ⟨a, pos, fun y => ?_⟩
  obtain ⟨B, ⟨C, le⟩, good⟩ := (k (Flow.line.pos y)).exists_mem
  obtain ⟨S, tail⟩ := (summable_of_sum_le (f := fun p => if p ∈ Bᶜ then log (p : ℕ) / (p : ℕ) else 0) (c := C) (fun p => ite_nonneg (Integers.weight_pos p).le le_rfl)
    fun S => by rw [← Finset.sum_filter]; exact le _ fun _ m => (Finset.mem_filter.1 m).2).vanishing (Iic_mem_nhds (half_pos e))
  filter_upwards [Integers.eventually_primesIn S.eventually_cofinite_notMem ℓ] with T far
  refine (MeasureTheory.measure_le_inter_add_sdiff _ _ {x | x.1 ∈ Bᶜ}).trans ((add_le_add ?_ ?_).trans_eq
    ((ENNReal.ofReal_add (half_pos e).le (half_pos e).le).symm.trans (by simp)))
  · grw [Set.inter_subset_right, weight, Finset.sum_filter]
    exact ENNReal.ofReal_le_ofReal (by convert Set.mem_Iic.1 (tail _ (Finset.disjoint_left.2 far)))
  refine (Integers.window_le (c := .ofReal δ) fun p _ => ?_).trans (by rw [← ENNReal.ofReal_mul' d.le]; exact ENNReal.ofReal_le_ofReal small.le)
  by_cases m : p ∈ P ∧ p ∈ B
  swap; exact (MeasureTheory.measure_mono (t := ∅) fun _ k => m ⟨k.1.1, not_not.1 k.2⟩).trans (by simp)
  let f (v) := Integers.thickDist (primeDivisorsOfAllFields W) (p, v) (a * Flow.line.exp y) (A (Flow.line.pos y)) (A (Flow.line.pos y - log (p : ℕ)))
  have f0 : 0 ≤ f := fun _ => Integers.locDist_nonneg ..
  refine (MeasureTheory.measure_mono (t := {v | ε ≤ f v}) fun v k => le_of_lt k.1.2).trans ((Integers.placesOver_lt_le (f := f)
    (.of_bound (Measurable.aestronglyMeasurable (Integers.measurable_locDist _ _ measurable_id (((Integers.measurable_depth (D := primeDivisorsOfAllFields W)).comp (measurable_prodMk_left (x := p))).const_mul _))) (Nat.card ι)
      (.of_forall fun v => (norm_of_nonneg (f0 v)).trans_le (Integers.locDist_le_card ..))) f0 e).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ e).2 ?_)))
  simp only [Integers.integral_placesOver, f, Integers.thickDist, ← mul_assoc]
  rw [Integers.integral_locDist_mul _ _ ((primeDivisorsOfAllFields W).div_nonneg p) (mul_pos (mul_pos pos (Flow.line.exp_pos y)) (Integers.weight_pos p)), (primeDivisorsOfAllFields W).divisorDegree_div, one_mul]
  exact good p m.2 m.1

theorem Precode.rk_eq {W : AllFields τ L} (h : Precode W P A) (p : HasPositivePrimeWeight P) (u : UniformContinuous fun ξ => rk (A ξ)) (ξ η) : rk (A ξ) = rk (A η) := by
  obtain ⟨F, -⟩ := Frame.exists_fresh (W := W) (Q := .N τ) Set.countable_empty
  let B (ξ) := F.polys ι (rk (A ξ))
  have r (ξ) : rk (B ξ) = rk (A ξ) := F.rk_polys (rk_nonneg _) (rk_le_card _)
  have d (ξ η) : dist (B ξ) (B η) = dist (rk (A ξ)) (rk (A η)) := by
    wlog l : rk (A ξ) ≤ rk (A η) generalizing ξ η
    · rw [dist_comm, this _ _ (le_of_not_ge l), dist_comm]
    rw [dist_of_le (F.polys_mono l), r, r, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 l)]
  have b : Precode W P B := ⟨fun _ e => ⟨0, fun ξ => ⟨B ξ, F.neutral_polys.1, by simp [B, F.neutral_polys.2, e.le]⟩⟩, fun ε e =>
    (h.crosses ε e).imp fun a ⟨z, k⟩ => ⟨z, fun ξ => (k ξ).mono fun p k m => le_trans (by
      rw [distAt_eq (posDiv_cross z ξ p), distAt_eq (posDiv_cross z ξ p)]
      refine (Spec.dist_le ..).trans (le_trans ?_ (abs_rk_sub_le ..))
      simp [d, Real.dist_eq]) (k m)⟩⟩
  obtain ⟨θ, -, code⟩ := b.isCode p (by simpa only [Metric.uniformContinuous_iff, d] using u)
  obtain ⟨Z, i, ρ, -, -, pos, -, act, -⟩ := Integers.CodeSymmetries.out θ code
  simpa [act, pos, r] using (ρ (Z.real (ξ - η))).rk_eq (Integers.fieldOf_self (fun z => B (Flow.line.pos z)) (Flow.line.real η)) |>.symm.trans
    (congrArg rk (act _ _)) |>.symm

variable (L) [Arith L]

structure ClosedFlow where
  field : SubField L
  isClosure : IsClosure (intField L) field
  flow : ℝ → PartialFieldEmb field L
  theta (s t) : flow s ((thetaCode L).A t) = (thetaCode L).A (t + s)
  zero {ι : Type} [Finite ι] {X : L.Sub ι} : field X → flow 0 X = X
  add {ι : Type} [Finite ι] {X : L.Sub ι} (s t) : field X → flow (s + t) X = flow s (flow t X)
  mem {ι : Type} [Finite ι] {X : L.Sub ι} (t) : field X → field (flow t X)
  continuous {ι : Type} [Finite ι] {X : L.Sub ι} : field X → Continuous fun t => flow t X
  neutral {ι : Type} [Finite ι] {X : L.Sub ι} (t) : Neutral X → flow t X = X
  central (σ : PartialFieldEmb field L) : (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → σ X = X) → σ.range ≤ field →
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι} (t), field X → flow t (σ X) = σ (flow t X)

instance : Nonempty (ClosedFlow L) := by
  obtain ⟨⟨⟨Ω, cl⟩, -, -⟩, -, four, -⟩ := Integers.fieldOfIntegers.2 L (thetaCode L)
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := cl.1
  obtain ⟨β, theta, h, all⟩ := four.automorphisms E cl
  choose zero cont mem neutral add comm using h
  refine ⟨Ω, cl, β, theta, zero _ _, fun s t m => by rw [add_comm, add _ _ m], fun t m => mem _ _ m t, cont _ _,
    fun t n => neutral _ _ (E.le ((thetaCode L).constants_le n)) t n, fun σ a b _ _ X t m => ?_⟩
  obtain ⟨u, e, -⟩ := all σ a b
  rw [e _ _ m, e _ _ (mem _ _ m t), ← comm _ _ m, ← add _ _ (E.mem _ m), ← add _ _ (E.mem _ m), add_comm]

def closedFlow : ClosedFlow L := Classical.arbitrary _
abbrev intClosure : SubField L := (closedFlow L).field
abbrev frob (t : ℝ) : PartialFieldEmb (intClosure L) L := (closedFlow L).flow t

theorem intField_le_closure : intField L ≤ intClosure L := let ⟨_, _, _, _, _, _, ⟨E⟩⟩ := (closedFlow L).isClosure.1; E.le

variable {L}

theorem exists_act_frob {Z : Flow} (N : Cover (thetaCode L) Z) (t) : N.field ≤ intClosure L ∧
    ∃ z, Z.pos z = t ∧ ∀ {κ : Type} [Finite κ] {X : L.Sub κ}, N.field X → N.act z X = frob L t X :=
  have le := Integers.le_closure_of_galois (closedFlow L).isClosure N.isGaloisExt
  ⟨le, Legs.Square.exists_act_eq N.le le_rfl ((frob L t).restrict le) (fun _ _ _ => (closedFlow L).neutral t) ((closedFlow L).theta t)⟩

theorem exists_cover_of_mem (h : intClosure L X) : ∃ (Z : Flow) (N : Cover (thetaCode L) Z), N.field X :=
  let ⟨_, _, _, _, _, _, ⟨E⟩⟩ := (closedFlow L).isClosure.1
  let ⟨Z, N, _, m⟩ := Integers.exists_cover_mem (thetaCode L).cover.toAbove E fun _ : Unit => h
  ⟨Z, N, m ()⟩

theorem intField_frob (h : intField L X) (t) : intField L (frob L t X) :=
  let ⟨z, _, e⟩ := (exists_act_frob (thetaCode L).cover t).2; e h ▸ (thetaCode L).cover.act.mem z h

theorem bdl_frob_and_ht_frob_eq (h : intClosure L X) (b : Bdl X) (t) : Bdl (frob L t X) ∧ ht (frob L t X) = exp t * ht X := by
  obtain ⟨Z, N, m⟩ := exists_cover_of_mem h
  obtain ⟨z, rfl, e⟩ := (exists_act_frob N t).2
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := Integers.CoversAreCurves.out N
  have := R.curve.bundle_translate_and_height (R.alg m) (R.ext.bdl_iff.2 b) z
  rw [R.tr_ext m, e m, R.ext.bdl_iff, R.ext.ht_eq b] at this
  exact ⟨this.1, (R.ext.ht_eq this.1).symm.trans this.2⟩

theorem frob_smoothing {X : L.Sub Unit} (h : intClosure L X) (b w t : ℝ) :
    intClosure L (Rules.smoothing b X w) ∧ frob L t (Rules.smoothing b X w) = Rules.smoothing (exp t * b) (frob L t X) (exp t * w) := by
  obtain ⟨Z, N, m⟩ := exists_cover_of_mem h
  obtain ⟨le, z, rfl, e⟩ := exists_act_frob N t
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := Integers.CoversAreCurves.out N
  obtain ⟨mem, k⟩ := Integers.Twist.exact_cover R R.curve.square rfl (fun _ _ => rfl) m b w
  exact ⟨le mem, by rw [← e mem, ← e m]; exact k z⟩

open Varieties Varieties.Printed.Counting in
theorem tiltHt_frob_unit {X : L.Sub Unit} (h : intClosure L X) {Λ : ℝ} (z : 0 ≤ Λ) (t) : tiltHt (exp t * Λ) (frob L t X) = exp t * tiltHt Λ X := by
  obtain ⟨m, e⟩ := frob_smoothing h (2 * Λ) Λ t
  rw [← move_eq z, ← move_eq (by positivity), move, mul_left_comm, ← e, (bdl_frob_and_ht_frob_eq m (bdl_move_slope ..) t).2, (frob L t).dist_eq m h, move]; ring

open Varieties in
theorem tiltHt_frob (h : intClosure L X) {Λ : ℝ} (z : 0 ≤ Λ) (t) : tiltHt (exp t * Λ) (frob L t X) = exp t * tiltHt Λ X := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · have (Y : L.Sub ι) {Λ} (z : 0 ≤ Λ) : tiltHt Λ Y = 0 := by
      have e (Y : L.Sub ι) : Y = ⊤ := top_unique fun y _ => Subsingleton.elim 0 y ▸ zero_mem Y
      rw [← Printed.Counting.move_eq z, e (Printed.Counting.move ..), e Y]; simp
    rw [this _ z, this _ (by positivity), mul_zero]
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨Φ, φ, n, o'⟩ := (Integers.ample (le_refl (Integers.constants L))).exists_packing ι c
  have m := intField_le_closure L ((thetaCode L).constants_le n)
  have := tiltHt_frob_unit ((intClosure L).toClass.pack m h) z t
  have e : frob L t (pack Φ X) = pack (frob L t Φ) (frob L t X) := by
    have b := (intClosure L).comap (f := (.fst : Mat (ι ⊕ Unit) ι)) h
    rw [pack, pack, PHom.map_map _ _ ((intClosure L).inf m b), PHom.map_inf _ m b, PHom.map_comap _ _ h]
  rwa [e, (closedFlow L).neutral t n, tiltHt_pack z φ n (On.indep_compl o o'),
    tiltHt_pack (by positivity) φ n (On.indep_compl ((frob L t).on h o) o'), ← mul_div_assoc, div_left_inj' (mod_cast Nat.card_pos.ne')] at this

theorem precode_frob (h : intField L X) : Precode (matrices L) P fun ξ => frob L ξ X := by
  let F : SubField L :=
    { Mem X := intClosure L X ∧ Precode (matrices L) P fun ξ => frob L ξ X
      top := ⟨by simp, by simpa using Precode.const Neutral.top⟩
      inf h k := ⟨(intClosure L).inf h.1 k.1, by simpa [h.1, k.1] using h.2.inf k.2⟩
      map h := ⟨(intClosure L).map h.1, by simpa [h.1] using h.2.map _⟩
      comap h := ⟨(intClosure L).comap h.1, by simpa [h.1] using h.2.comap _⟩
      perm_mem g _ h := ⟨(intClosure L).perm_mem g h.1, by simpa only [PartialFieldEmb.map_perm _ _ h.1] using h.2.perm g⟩
      closed ι _ := isClosed_of_closure_subset fun X h =>
        have m := closure_minimal (fun _ h => h.1) ((intClosure L).closed ι) h
        ⟨m, .of_near fun ε e => let ⟨_, y, d⟩ := Metric.mem_closure_iff.1 h ε e; ⟨_, y.2, fun ξ => ((frob L ξ).dist_eq m y.1).trans_le d.le⟩⟩ }
  refine ((Integers.fieldOf_le (F := F)).2 ⟨fun _ _ X n => ⟨intField_le_closure L ((thetaCode L).constants_le n), by
    simpa only [(closedFlow L).neutral _ n] using .const n⟩, fun t => ⟨intField_le_closure L (Integers.fieldOf_self _ t), ?_⟩⟩ h).2
  suffices Precode (matrices L) P (thetaCode L).A by simpa only [(closedFlow L).theta, add_comm t] using this.shift t
  refine ⟨fun _ e => (thetaCode L).ht_le.imp fun _ h ξ => ⟨_, (h ξ).1, (dist_self _).trans_le e.le, (h ξ).2⟩, fun ε e => ?_⟩
  obtain ⟨C, k⟩ := (thetaCode L).congruent
  obtain ⟨h, z, l⟩ := exists_pos_mul_lt e C
  refine ⟨h, z, fun ξ => ((k h z).filter_mono mostPrimes_le).mono fun p k _ => le_trans (le_of_eq ?_) ((k (ξ - log (p : ℕ)) 1 le_rfl).trans l.le)⟩
  rw [Arith.primes_eq, Nat.cast_one, one_mul, sub_add_cancel, exp_sub, exp_log (Integers.prime_pos p)]; congr 2; ring

namespace Precode

theorem eq_frob (h : Precode (matrices L) P A) (p : HasPositivePrimeWeight P) (u : UniformContinuous A) (ξ) :
    intClosure L (A ξ) ∧ ∀ t, frob L t (A ξ) = A (ξ + t) := by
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
  have m : F.field (A ξ) := ρ.fixed_apply.2 ⟨a ξ, fun g e => by simp [act, e]⟩
  obtain ⟨condA, condB⟩ := Integers.Interpolation.out F θ'.toLine fun _ _ B m =>
    (code _ B (ρ.fixed_le m)).of_pos (θ := θ') (θ' := θ'.toLine) rfl rfl fun z z' e => (ρ.apply_of_fixed z m).trans (e ▸ rfl)
  obtain ⟨Z, N, _, le⟩ := (Integers.FinitenessCriterion.out F.le (Integers.hasPackings Θ.constants_le) (Integers.rich F.act.constants_le).swaps condA condB).exists_cover
    (closedFlow L).isClosure
  have low := (exists_act_frob N 0).1
  let G : Above Θ .line := ⟨N.field, ⟨fun u => (frob L (Flow.line.pos u)).restrict low, N.act.constants_le,
    fun u _ m => let ⟨z, _, e⟩ := (exists_act_frob N (Flow.line.pos u)).2; Eq.subst (motive := (N.field ·)) (e m) (N.act.mem z m), fun m => (closedFlow L).zero (low m),
    fun _ _ _ m => .trans (congrArg (frob L · _) (add_comm ..)) ((closedFlow L).add _ _ (low m)), fun m => (closedFlow L).continuous (low m),
    fun _ _ => (closedFlow L).neutral _⟩, N.le, fun _ => (closedFlow L).theta _⟩
  exact ⟨low (le m), fun t => (N.flow_eq G le_rfl (le m) (Flow.line.real t)).trans ((N.flow_eq F le m _).symm.trans ((act _ ξ).1.trans (by simp)))⟩

theorem fieldOf_eq (h : Precode (matrices L) .univ A) (u : UniformContinuous A) (n : ∃ ξ, ¬Neutral (A ξ)) : Integers.fieldOf A = intField L := by
  have := h.isCode hasPositivePrimeWeight_univ u
  rw [← Arith.primes_eq] at this
  obtain ⟨θ, given, h⟩ := this
  obtain ⟨Z, i, M, e, -, pos, act, full⟩ := h.exists_above n (closedFlow L).isClosure
  refine le_antisymm (Integers.fieldOf_le.2 ⟨(thetaCode L).constants_le, fun ξ => ?_⟩) (M.le.trans e.le)
  exact (full (by simp [Classes.Full, Integers.most_iff, given])).le (M.act.fixed_apply.2 ⟨e.ge (Integers.fieldOf_self A ξ), fun g z => by
    simpa [pos, z] using act g (Flow.line.real ξ)⟩)

theorem mem_intField (h : Precode (matrices L) .univ A) (u : UniformContinuous A) (ξ) : intField L (A ξ) :=
  (em (Neutral (A ξ))).elim (fun n => (thetaCode L).constants_le n) fun n => (h.fieldOf_eq u ⟨ξ, n⟩).le (Integers.fieldOf_self A ξ)

end Precode
end Grand
