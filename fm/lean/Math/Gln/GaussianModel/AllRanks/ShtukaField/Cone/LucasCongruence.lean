import Gln.GaussianModel.AllRanks.ShtukaField.Cone.Cover
import Gln.GaussianModel.AllRanks.AmbientModel.ErrorTermRules
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.Kronecker

noncomputable section

namespace Grand.Conjugates
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology 𝔸 Far Finset NumberField
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Motives.Fields (layer IsFrob)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n k : ℕ} {B Λ ι : Type} [Finite ι] {δ : ℝ} {V : L.Div} {T T' : B → Λ → L.Sub Unit} {P : Layout B Λ}

structure Congruent (P : Layout B Λ) (δ : ℝ) (V : L.Div) (T T' : B → Λ → L.Sub Unit) : Prop where
  pos : PosDiv V
  near (s) : distAt V (P.kernels T s) (P.kernels T' s) ≤ δ
  low (s) : HasSize (P.kernels T s) (ddeg V * δ) 0

namespace Congruent

theorem dist_le (h : Congruent P δ V T T') (g) : dist (red V (P.input T g)) (red V (P.input T' g)) ≤ Fintype.card P.Slots * δ := by
  simpa only [Layout.input, spread, map_directSumSub, dist_directSum₂, ← distAt_eq h.pos, distAt_perm, sum_const, card_univ, nsmul_eq_mul] using sum_le_sum fun s (_ : s ∈ univ) => h.near s

theorem loss_le (h : Congruent P δ V T T') (g) {C} (c : Neutral C) : (red V).loss (P.input T g) C ≤ Fintype.card P.Slots * δ := by
  have ⟨b, l⟩ := (hasSize_zero (X := P.input T g)).1 (((HasSize.pi fun s => (hasSize_perm (g (P.frame s))).2 (h.low s)).reindex _).mono le_rfl (by simp))
  rw [sum_const, card_univ, nsmul_eq_mul] at l
  exact le_of_mul_le_mul_left (by linarith [mul_loss_le h.pos.nonneg b c.1, c.2]) h.pos.pos

theorem loss_le' (h : Congruent P δ V T T') (g) {C} (c : Neutral C) :
    rk (P.input T' g ⊓ C) + (red V).loss (P.input T' g) C ≤ rk (P.input T g ⊓ C) + 2 * Fintype.card P.Slots * δ := by
  have a := h.loss_le g c
  have b := abs_le.1 ((abs_rk_sub_le ..).trans ((dist_inf_inf _ (red V C) _ (red V C)).trans (add_le_add (h.dist_le g) (dist_self _).le)))
  unfold Spec.loss at a ⊢; linarith

theorem value_le {t : RankTest (Const L) B Λ} (h : Congruent t.toLayout δ V T T') :
    t.value (constants L).incl T' ≤ t.value (constants L).incl T + 2 * Fintype.card t.Slots * δ := by
  obtain ⟨g, a, b⟩ := ((t.eventually_value (constants L).incl T).and (t.eventually_value (constants L).incl T')).exists
  rw [← a, ← b]; exact (le_add_of_nonneg_right (Spec.loss_nonneg ..)).trans (h.loss_le' g ((constants L).incl_mem _))

theorem distAt_le {e : Formula (Const L) B Λ ι} (h : Congruent e.toLayout δ V T T') (same : SameCounts (constants L).incl T (constants L).incl T') (Z Z') :
    distAt V Z Z' ≤ e.gap (constants L).incl T Z + e.gap (constants L).incl T' Z' + 7 * Fintype.card e.Slots * δ := by
  have loss (C : (Const L).Sub e.Slots) : ∀ᶠ g in fresh e.Frames,
      (red V).loss (e.input T g) ((constants L).incl C) + (red V).loss (e.input T' g) ((constants L).incl C) ≤ 3 * Fintype.card e.Slots * δ := by
    filter_upwards [RankTest.eventually_value ⟨e.toLayout, C⟩ (constants L).incl T, RankTest.eventually_value ⟨e.toLayout, C⟩ (constants L).incl T'] with g a b
    linarith [h.loss_le g ((constants L).incl_mem C), h.loss_le' g ((constants L).incl_mem C), same ⟨e.toLayout, C⟩]
  obtain ⟨g, a, b, c, d⟩ := ((e.eventually_gap (constants L).incl T Z).and ((e.eventually_gap (constants L).incl T' Z').and
    ((loss (e.rel.map .fst)).and (loss (e.rel.comap .inl))))).exists
  rw [Hom.map_map] at c; rw [Hom.map_comap] at d; rw [dist_comm] at b
  have r := relLoss_red_le ((constants L).incl_mem e.rel) V
  grw [distAt_eq h.pos, dist_triangle4 _ (red V (e.eval (constants L).incl T g)) (red V (e.eval (constants L).incl T' g)), (red V).dist_le Z, (red V).dist_le _ Z', a, b]
  unfold Formula.eval
  linarith [(red V).dist_relImage_le ((constants L).incl e.rel) (e.input T g) (e.input T' g), h.dist_le g, r (e.input T g), r (e.input T' g)]

end Congruent

theorem exists_isFrob {p : ℕ} (prime : p.Prime) {𝔭 : Ideles.Place (layer k)} (m : (p : 𝓞 (layer k)) ∈ 𝔭.asIdeal) : ∃ f, IsFrob p 𝔭 f := by
  obtain ⟨𝔔, _, ⟨e⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 Qbar) 𝔭.asIdeal
  obtain ⟨σ, f⟩ := Motives.Arithmetic.exists_frobenius_at (𝔭 := 𝔔) prime (by simpa [e] using m)
  exact ⟨GalQ.res _ σ, m, fun x => by simpa [e, GalQ.res_smul] using f _⟩

theorem eventually_unramified (M : Type) [Field M] [NumberField M] : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 : Ideles.Place M, ∀ y ∈ 𝔭.asIdeal,
    𝔭.valuation M (algebraMap _ M y / p) ≤ 1 := by
  filter_upwards [eventually_gt_atTop (differentIdeal ℤ (𝓞 M)).absNorm] with p l prime 𝔭 y m
  have := Fact.mk prime
  have free : (p : 𝓞 M) ∉ 𝔭.asIdeal ^ 2 := fun d => by
    have e := pow_sub_one_dvd_differentIdeal ℤ (p := .span {(p : ℤ)}) 𝔭.asIdeal 2 (by simp [prime.ne_zero]) (by simpa [Ideal.map_span] using d)
    obtain ⟨a, b, c⟩ := (Nat.coprime_of_lt_prime (Ideal.absNorm_eq_zero_iff.not.2 differentIdeal_ne_bot) l prime).cast (R := 𝓞 M)
    exact 𝔭.isPrime.one_notMem (c ▸ add_mem (Ideal.mul_mem_left _ _ (Ideal.pow_le_self two_ne_zero d))
      (Ideal.mul_mem_left _ _ (Ideal.le_of_dvd (by simpa using e) (Ideal.absNorm_mem _))))
  rw [← 𝔭.intValuation_le_pow_iff_mem] at free
  rw [← pow_one 𝔭.asIdeal, ← 𝔭.intValuation_le_pow_iff_mem] at m
  rw [map_div₀, ← map_natCast (algebraMap (𝓞 M) M), 𝔭.valuation_of_algebraMap, 𝔭.valuation_of_algebraMap]
  refine div_le_one_of_le₀ (m.trans ?_) zero_le
  rw [𝔭.intValuation_if_neg (Nat.cast_ne_zero.2 prime.ne_zero), WithZero.exp_le_exp] at free ⊢; omega

theorem part_le {p : Nat.Primes} {𝔭 : Ideles.Place (layer k)} (m : ((p : ℕ) : 𝓞 (layer k)) ∈ 𝔭.asIdeal) : W.splitting.part k 𝔭 ≤ W.splitting.div p := by
  obtain ⟨s, h⟩ := (Ideal.finite_factors (I := .span {((p : ℕ) : 𝓞 (layer k))}) (by simpa using p.2.ne_zero)).exists_finset
  simp only [Set.mem_ofPred, Ideal.dvd_span_singleton] at h
  exact (single_le_sum (fun 𝔮 _ => W.splitting.part_nonneg k 𝔮) ((h _).2 m)).trans_eq (W.splitting.sum_part s h)

theorem eventually_frobenius (c : layer k) : ∀ᶠ p : Nat.Primes in cofinite, ∀ {𝔭 f}, IsFrob p 𝔭 f → ∀ r ≥ (0 : ℝ), letI R := W.Integral (r • W.splitting.part k 𝔭)
    Powers R c ∧ ∃ a, Powers R a ∧ (c : Qbar) ^ (p : ℕ) = f c + (p : ℕ) * a := by
  obtain ⟨u, y, rfl⟩ : ∃ (u : ℚ) (y : 𝓞 (layer k)), u * algebraMap _ (layer k) y = c := by
    obtain ⟨d, z, int⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
    exact ⟨(d : ℚ)⁻¹, ⟨_, int⟩, by simp [z]⟩
  filter_upwards [(Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually
    ((eventually_unramified (layer k)).and (eventually_gt_atTop u.den))] with p ⟨free, big⟩ 𝔭 f frob r z
  have pos := smul_nonneg z (W.splitting.part_nonneg k 𝔭)
  have le := smul_le_smul_of_nonneg_left (part_le W frob.mem) z
  have := fact_infty pos le
  have int (a : layer k) (h : 𝔭.valuation _ a ≤ 1) : Powers (W.Integral (r • W.splitting.part k 𝔭)) a :=
    .of_abs (algebraMap (layer k) Qbar) (𝔭 := 𝔭) pos (smul_smul ..).le (show HeightOneSpectrum.adicAbv _ 𝔭 a ≤ 1 by
      rwa [HeightOneSpectrum.adicAbv_def, NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭)])
  obtain ⟨a, b, c, e⟩ := Fermat.of_den pos le (Nat.not_dvd_of_pos_of_lt u.pos big)
  have o (y) := int _ (𝔭.valuation_le_one y)
  refine ⟨by simpa using a.mul (o y), _, (c.mul (o (f • y))).sub ((a.npow p).mul (int _ (free p.2 𝔭 _ (frob.sub_mem y)))), ?_⟩
  have := p.2.ne_zero
  rw [map_sub, show algebraMap _ (layer k) (f • y) = f (algebraMap _ _ y) from rfl, map_mul, map_ratCast, map_pow]
  push_cast [AlgEquiv.smul_def]; rw [mul_pow, e]; field_simp; ring

abbrev point (g : GL (Fin n) 𝔸) (α : Fin n → layer k) : FarPoint n := ⟨g, (α ·)⟩

theorem site_point (g) (α : Fin n → layer k) (t) : (point g α).site t = (∑ a, t a • α a : layer k) := by simp [FarPoint.site, Rat.smul_def]

theorem site_conj (g) (α : Fin n → layer k) (f : Gal(layer k/ℚ)) (t) : (point g (f • α)).site t = f (∑ a, t a • α a) := by
  simp only [site_point, map_sum, Rat.smul_def, map_mul, map_ratCast, Pi.smul_apply, AlgEquiv.smul_def]

theorem eventually_congruent (g) (α : Fin n → layer k) (f) (P : Layout Pos (Cond n)) (d : 0 < δ) : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ p : Nat.Primes in cofinite, ∀ {𝔭}, IsFrob p 𝔭 f →
    ∀ ξ, Congruent P δ ((h * Real.exp ξ * Real.log (p : ℕ)) • W.splitting.part k 𝔭) (((point g (f • α)).model W).scale ξ) (((point g α).model W).scale (ξ + Real.log (p : ℕ))) := by
  obtain ⟨w, e⟩ : ∃ w : P.Slots → Pos, ∀ s, P.kind (P.frame s) * density g = w s := ⟨fun s => ⟨_, mul_pos (P.kind (P.frame s)).2 (density_pos g)⟩, fun _ => rfl⟩
  filter_upwards [eventually_mem_nhdsWithin, eventually_all.2 fun s => eventually_nhdsWithin_of_eventually_nhds <| Tendsto.eventually_le_const d <|
    Continuous.tendsto' (f := fun h : ℝ => 2 * (h / w s) * #(vectors g (P.label s).1)) (by fun_prop) 0 0 (by simp)] with h (z : 0 < h) small
  filter_upwards [eventually_all.2 fun s => (vectors g (P.label s).1).eventually_all.2 fun t _ => eventually_frobenius W (∑ a, t a • α a),
    eventually_all.2 fun s => (Integers.tendsto_log_prime.const_mul_atTop (r := h * δ / Module.finrank ℚ (layer k))
      (div_pos (mul_pos z d) (mod_cast Module.finrank_pos))).eventually_ge_atTop
        (w s * ∑ t ∈ vectors g (P.label s).1, max ((P.label s).1 (address g t) / w s) 0 * ddeg (taylorSize W ((point g (f • α)).site t)))] with p int deep 𝔭 frob ξ
  have := Integers.log_prime_pos p
  have r : 0 < h * Real.exp ξ * Real.log (p : ℕ) := by positivity
  have pos := PosDiv.smul ⟨W.splitting.part_nonneg k 𝔭, W.splitting.divisorDegree_part_pos k 𝔭⟩ r
  refine ⟨pos, fun s => ?_, fun s => ?_⟩ <;> have w0 := (w s).2 <;> have l := mul_pos (Real.exp_pos ξ) w0 <;>
    simp only [Layout.kernels, FarPoint.model_scale, FarPoint.frame] <;> rw [e]
  · rw [show Real.exp (ξ + Real.log (p : ℕ)) * w s = ((p : ℕ) ^ 1 : ℕ) * (Real.exp ξ * w s) by rw [Real.exp_add, Real.exp_log (Integers.prime_pos p), pow_one]; ring]
    refine (Frame.lucas ((levels W).coarser l (pow_pos p.2.pos 1)) pos (div_pos z w0).le ((smul_le_smul_of_nonneg_left (part_le W frob.mem) r.le).trans_eq ?_)
      fun t m => ?_).trans (small s)
    · rw [Levels.scale_width _ l]; congr 1; field_simp
    · rw [site_conj, site_point, pow_one]; exact int s t m frob _ r.le
  · refine .of_height_le₂ (Frame.bdl_monomialModel _) ((Frame.bdl_model_and_ht_le_scale_mul ..).2.trans ?_)
    have : 1 / Module.finrank ℚ (layer k) ≤ ddeg (W.splitting.part k 𝔭) := by
      rw [W.splitting_part, W.divisorDegree_part_eq_weight_div_finrank]; gcongr; exact mod_cast Adic.weight_cast_pos (some 𝔭)
    grw [Levels.scale_width _ l, mul_assoc, deep s, map_smul, smul_eq_mul, ← this]; exact le_of_eq (by ring)

end Grand.Conjugates
