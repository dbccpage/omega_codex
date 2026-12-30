import Gln.GaussianModel.AllRanks.ShtukaField.ScaleShiftLattice
import Gln.GaussianModel.AllRanks.AmbientModel.Codes.Main

noncomputable section
namespace Grand.FarPoint
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Far
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} {ι : Type} [Finite ι] {Z : L.Sub ι} {P : Set Nat.Primes} (x : FarPoint n)

theorem on_model (w l) : On (levels W).sites (x.model W w l) := (levels W).on_model

theorem _root_.Grand.Far.countable_levels : (levels W).sites.Countable := (levels W).sites_frame 1 ▸ ((levels W).frame 1).finite.countable

theorem precode_input {Y : Layout Pos (Cond n)} (h : ∀ s, Precode W P fun ξ => Y.kernels ((x.model W).scale ξ) s) (g) :
    Precode W P fun ξ => Y.input ((x.model W).scale ξ) g := (Precode.pi fun s => (h s).perm _).comap _

theorem precode_model (w l) : Precode W (splitPrimes W (.range x.α)) fun ξ => (x.model W).scale ξ w l := by
  simp only [model_scale]
  refine (Precode.model (levels W) (mul_pos w.2 (density_pos _)) _ _ _ (Z := x.site '' vectors x.g l.1) fun t m => ⟨t, m, rfl⟩).mono ?_
  filter_upwards [(vectors x.g l.1).eventually_all.2 fun t _ => eventually_all.2 fun i =>
    Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop (t i).den)]
  rintro p large split _ ⟨t, m, rfl⟩
  have := fact_infty (W := W) (W.splitting.div_nonneg p) (one_smul ℝ (W.splitting.div p)).ge
  refine Finset.sum_induction _ _ (fun a b ⟨x, u, y, e⟩ ⟨x', v, y', e'⟩ => ?_) (by simpa using Fermat.int (R := W.Integral (W.splitting.div p)) p.2 0)
    fun i _ => (Fermat.of_den (W.splitting.div_nonneg p) (one_smul ℝ _).ge (Nat.not_dvd_of_pos_of_lt (t i).pos (large t m i))).mul (split _ ⟨i, rfl⟩)
  let S : Subsemiring Motives.Qbar := ⟨⟨⟨{c | Powers (W.Integral (W.splitting.div p)) c}, Powers.mul⟩, Nat.cast_one (R := Motives.Qbar) ▸ Powers.nat 1⟩,
    Powers.add, Nat.cast_zero (R := Motives.Qbar) ▸ Powers.nat 0⟩
  obtain ⟨c, k⟩ := exists_add_pow_prime_eq p.2 (⟨a, x⟩ : S) ⟨b, x'⟩
  refine ⟨x.add x', _, (y.add y').add ((x.mul x').mul c.2), ?_⟩
  replace k := congrArg Subtype.val k
  push_cast at k; linear_combination k + e + e'

theorem precode_model_rat (r : ∀ i, ∃ q : ℚ, x.α i = q) (w l) : Precode W P fun ξ => (x.model W).scale ξ w l := by
  choose q e using r
  simp only [model_scale, frame, show x.site = fun t => ((t ⬝ᵥ q : ℚ) : Motives.Qbar) by ext; simp [site, dotProduct, e]]
  exact .model_rat (levels W) (mul_pos w.2 (density_pos _)) ..

theorem _root_.Grand.Far.uniformContinuous_of_near {E : Type*} [PseudoMetricSpace E] {A : ℝ → E}
    (h : ∀ ε > 0, ∃ C, ∀ ξ η, dist (A ξ) (A η) ≤ ε + C * |ξ - η|) : UniformContinuous A := Metric.uniformContinuous_iff.2 fun ε p => by
  obtain ⟨C, h⟩ := h _ (half_pos p)
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (half_pos p) |C|
  exact ⟨δ, d, fun {ξ η} (o : |ξ - η| < δ) => by grw [h, le_abs_self C, o.le]; linarith⟩

theorem sameCounts_scale (ξ : ℝ) : SameCounts (constants L).incl (x.model W) (constants L).incl ((x.model W).scale ξ) := fun t => by
  obtain ⟨S, c, o⟩ := exists_on ((constants L).incl t.coeff)
  obtain ⟨g, f⟩ := (eventually_isFresh (A := t.Frames) (c.union (countable_levels W))).exists
  have e (ξ : ℝ) : t.value (constants L).incl ((x.model W).scale ξ) = rk (t.input ((x.model W).scale ξ) g ⊓ (constants L).incl t.coeff) := by
    rw [RankTest.value, ← solCount_perm _ _ _ g]; exact (f.placed _ fun _ => x.on_model ..).solCount_eq o
  have := ((x.precode_input W (fun _ => x.precode_model ..) g).inf (.const ((constants L).incl_mem t.coeff))).rk_eq
    (hasPositivePrimeWeight_splitPrimes W (Set.finite_range _)) (uniformContinuous_of_near fun ε p => ⟨2 * t.weight, fun ξ η => by
      rw [← e, ← e]; exact (t.abs_value_sub_le _ fun _ => (x.akin_model_scale W ξ η _).comp _).trans (by linarith)⟩) ξ 0
  rwa [← e, ← e, FarModel.scale_zero] at this

variable {W x}

theorem precode_emb (m : ∀ w l, Precode W P fun ξ => (x.model W).scale ξ w l) (h : invariants (constants L).incl (x.model W) Z) :
    Precode W P fun ξ => (x.sameCounts_scale W ξ).emb Z := .of_near fun ε p => by
  obtain ⟨e, a⟩ := h ε p
  obtain ⟨S, c, o, r⟩ := Site.exists_large ((eventually_on Z).and (eventually_on e.rel))
  obtain ⟨g, f⟩ := (eventually_isFresh (A := e.Frames) (c.union (countable_levels W))).exists
  refine ⟨_, .relImage (.const ((constants L).incl_mem e.rel)) (x.precode_input W (fun _ => m ..) g), fun ξ => ?_⟩
  rw [← (x.sameCounts_scale W ξ).gap_emb h, Formula.gap_eq_of_placed (T := (x.model W).scale ξ) (X := (x.sameCounts_scale W ξ).emb Z)
    (f.placed _ fun _ => x.on_model ..) c
    ((x.sameCounts_scale W ξ).emb.toPPoint.on h o) r] at a
  exact a.le

theorem uniformContinuous_emb (h : invariants (constants L).incl (x.model W) Z) : UniformContinuous fun ξ => (x.sameCounts_scale W ξ).emb Z :=
  uniformContinuous_of_near fun ε p => let ⟨e, a⟩ := h _ (half_pos p); ⟨12 * e.weight, fun ξ η => by
    linarith [e.dist_le_gap (constants L).incl ((x.model W).scale ξ) ((x.sameCounts_scale W ξ).emb Z) ((x.sameCounts_scale W η).emb Z),
      le_of_abs_le (e.abs_gap_sub_le (constants L).incl (T := (x.model W).scale ξ) (T' := (x.model W).scale η) (by positivity)
        (fun _ => (x.akin_model_scale W ξ η _).comp _) ((x.sameCounts_scale W η).emb Z)),
      (x.sameCounts_scale W ξ).gap_emb h e, (x.sameCounts_scale W η).gap_emb h e]⟩

theorem emb_scale_zero (h : invariants (constants L).incl (x.model W) Z) : (x.sameCounts_scale W 0).emb Z = Z := SameCounts.emb_eq_of_le _ h (by simp)

variable [Arith L] (h : invariants (constants L).incl (x.model (matrices L)) Z)
include h

theorem intClosure_and_frob : intClosure L Z ∧ ∀ ξ, frob L ξ Z = (x.sameCounts_scale (matrices L) ξ).emb Z := by
  have := (precode_emb (x.precode_model _) h).eq_frob (hasPositivePrimeWeight_splitPrimes _ (Set.finite_range _)) (uniformContinuous_emb h) 0
  rw [emb_scale_zero h] at this
  exact ⟨this.1, fun ξ => by rw [this.2, zero_add]⟩

theorem intClosure_invariant : intClosure L Z := (intClosure_and_frob h).1

theorem intField_invariant (r : ∀ i, ∃ q : ℚ, x.α i = q) : intField L Z :=
  emb_scale_zero h ▸ (precode_emb (x.precode_model_rat _ r) h).mem_intField (uniformContinuous_emb h) 0

theorem gap_frob (e : FarFormula L n ι) (ξ : ℝ) :
    e.gap (constants L).incl ((x.model (matrices L)).scale ξ) (frob L ξ Z) = e.gap (constants L).incl (x.model (matrices L)) Z := by
  rw [(intClosure_and_frob h).2, SameCounts.gap_emb _ h]

theorem intField_le_invariants (r : ∀ i, ∃ q : ℚ, x.α i = q) (z : ¬Neutral Z) : intField L ≤ invariants (constants L).incl (x.model (matrices L)) := by
  rw [← (precode_emb (x.precode_model_rat _ r) h).fieldOf_eq (uniformContinuous_emb h) ⟨0, by rwa [emb_scale_zero h]⟩]
  exact sup_le (fun _ _ _ c => let ⟨C, e⟩ := (constants L).exists_incl c; e ▸ invariants_const _ _ C) (iSup_le fun ξ => SubField.single_le.2
    (invariants_relabel_le (Pos.exp ξ * ·) (fun _ l => Real.exp ξ • l) ((x.sameCounts_scale _ ξ).emb_mem h)))

end Grand.FarPoint
