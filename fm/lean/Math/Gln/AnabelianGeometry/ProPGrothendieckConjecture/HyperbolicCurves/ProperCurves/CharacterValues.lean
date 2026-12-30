import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.AnalyticCharacterSums
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.AffineMaps

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} {I : Type} [Fintype I] [DecidableEq I] {x : I → Q}
variable (p O x) in
def charactersFreeOn : Prop := (∀ i, x i ∈ O) ∧ (∀ d : I → ℂ_[p], (∀ i, ‖d i - 1‖ < 1) → ∃ ψ : CharacterSpace₂ p O, ψ.1 ∘ x = d) ∧
  (∀ ψ : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → ∀ ψ', NodalCurveWithGroup.IsCharacterCocyclePair O ψ' 0 → ψ' ∘ x = ψ ∘ x → Set.EqOn ψ' ψ O) ∧
  ∀ (m : ℕ) (u : O), ∃ (b : I → Fin (p ^ m)) (v : O), ∀ ψ : CharacterSpace₂ p O, ψ.1 u = (∏ i, ψ.1 (x i) ^ (b i : ℕ)) * ψ.1 v ^ p ^ m
theorem norm_sub_one_lt_one_of_isExponentialOnLine (hp : p ≠ 2) (hb : IsBoundedHom O l) {n z} {ψ : CharacterSpace₂ p O} (o : IsExponentialOnLine l n z ψ) {u : Q} (hu : u ∈ O) : ‖ψ.1 u - 1‖ < 1 := rw_root (n + 2) (by
  have b := norm_prime_pow_mul_mul_le_inv o.1 (hb.2 u hu)
  rw [o.2 u hu, exp_norm ex_holds₂ hp norm_one.le b]; exact b.trans_lt (inv_lt_one_of_one_lt₀ rw_p1))
variable (hp : p ≠ 2) (K0 : charactersFreeOn p O x) (hb : IsBoundedHom O l) {n : ℕ}
include hp K0 hb
omit [DecidableEq I] in
theorem exists_isExponentialOnLine_with_values {z : ℂ_[p]} (hz : ‖z‖ ≤ p ^ n) (d : I → ℂ_[p]) (hd : ∀ i, d i ^ p ^ (n + 2) = exp (p ^ (n + 2) * z * l (x i))) :
    ∃ ψ : CharacterSpace₂ p O, ψ.1 ∘ x = d ∧ IsExponentialOnLine l n z ψ := by
  obtain ⟨xO, e1, E, -⟩ := K0
  have b := fun u hu => norm_prime_pow_mul_mul_le_inv hz (hb.2 u hu)
  have w := (ex_holds₂ p ℂ_[p] hp norm_one.le).1
  obtain ⟨ψ, e⟩ := e1 d fun i => rw_root (n + 2) (by
    rw [hd, exp_norm ex_holds₂ hp norm_one.le (b _ (xO i))]; exact (b _ (xO i)).trans_lt (inv_lt_one_of_one_lt₀ rw_p1))
  have c : ContinuousOn (exp : ℂ_[p] → ℂ_[p]) {y | ‖y‖ ≤ (p : ℝ)⁻¹} :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => by simp [dist_eq_norm, (w s t hs ht).2.1]).continuousOn
  refine ⟨ψ, e, hz, E (fun u => exp (p ^ (n + 2) * z * l u)) ⟨c.comp (continuousOn_const.mul hb.1.2.1) b, continuousOn_const, by simp [twistedCocycle_apply_one₂ hb.1],
    fun u hu v hv => ⟨?_, by simp⟩⟩ (fun u => ψ.1 u ^ p ^ (n + 2)) ⟨ψ.2.1.1.pow _, continuousOn_const, by simp [ψ.2.1.2.2.1],
    fun u hu v hv => ⟨by simp only [(ψ.2.1.2.2.2 u hu v hv).1, mul_pow], by simp⟩⟩ (funext fun i => ?_)⟩
  · dsimp only
    rw [(hb.1.2.2.2 u hu v hv).2, Pi.one_apply, one_mul, mul_add, (w _ _ (b u hu) (b v hv)).2.2 (Commute.all _ _)]
  · exact (congrArg (· ^ _) (congrFun e i)).trans (hd i)
omit hp in
theorem exists_monomial_series_normal_form {F : ℂ_[p] → CharacterSpace₂ p O → ℂ_[p]} (H : isAnalyticCharacterSum l n F) : ∃ g : (I → Fin (p ^ (n + 2))) → ℂ_[p]⟦X⟧, (∀ b, MpB (p ^ n) (g b)) ∧
    ∀ z ψ, IsExponentialOnLine l n z ψ → F z ψ = ∑ b, (∏ i, ψ.1 (x i) ^ (b i : ℕ)) * sv (g b) z := by
  classical
  obtain ⟨ι, _, a, f, bd, e⟩ := H
  choose b v hv using fun k => K0.2.2.2 (n + 2) (a k)
  have p1 := rw_p1 (p := p)
  have m : ∀ k, MpB (p ^ n) (ex ((p : ℂ_[p]) ^ (n + 2) * l (v k))) := fun k => boundedBeyondRadius_expSeries (R := p ^ (n + 1)) (by positivity) (pow_lt_pow_right₀ p1 n.lt_succ_self) (by
    rw [norm_mul, norm_pow, padicComplex_norm_prime₆]
    calc _ = ‖l (v k)‖ := by rw [inv_pow]; field_simp; ring
      _ ≤ 1 := hb.2 _ (v k).2)
  have m' := fun k => boundedBeyondRadius_mul (by positivity) (m k) (bd k)
  refine ⟨fun c => ∑ k with b k = c, ex ((p : ℂ_[p]) ^ (n + 2) * l (v k)) * f k, fun c => boundedBeyondRadius_sum (by positivity) _ fun k _ => m' k, fun z ψ o => ?_⟩
  rw [e z ψ o, ← Finset.sum_fiberwise Finset.univ b]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [seriesValue_sum o.1 _ fun k _ => m' k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [seriesValue_mul₂ o.1 (m k) (bd k), mp_ex, hv, o.2 _ (v k).2, (Finset.mem_filter.1 hk).2, mul_assoc, mul_left_comm z, mul_assoc _ z]
theorem norm_coeff_le_of_monomial_sum_le {z : ℂ_[p]} (hz : ‖z‖ ≤ p ^ n) (c : (I → Fin (p ^ (n + 2))) → ℂ_[p]) {M : ℝ}
    (H : ∀ ψ : CharacterSpace₂ p O, IsExponentialOnLine l n z ψ → ‖∑ b, (∏ i, ψ.1 (x i) ^ (b i : ℕ)) * c b‖ ≤ M) (a) : ‖c a‖ ≤ ((p : ℝ) ^ (n + 2)) ^ Fintype.card I * M := by
  have q0 : 0 < p ^ (n + 2) := pow_pos (Fact.out : p.Prime).pos _
  have p1 := rw_p1 (p := p)
  have : NeZero ((p ^ (n + 2) : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 q0.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (n + 2))
  choose d hd using fun i => IsAlgClosed.exists_pow_nat_eq (exp (p ^ (n + 2) * z * l (x i))) q0
  obtain ⟨ψ, e, o⟩ := exists_isExponentialOnLine_with_values hp K0 hb hz d hd
  have d1 : ∀ i, ‖d i‖ = 1 := fun i => by
    have : ‖d i - 1‖ < 1 := e ▸ norm_sub_one_lt_one_of_isExponentialOnLine hp hb o (K0.1 i)
    rw [← sub_add_cancel (d i) 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using this.ne), norm_one, max_eq_right this.le]
  have := norm_coeff_le_of_fourier_sum_le (M := M) q0 hω (fun b => (∏ i, d i ^ (b i : ℕ)) * c b) (fun j => by
    obtain ⟨χ, e, o⟩ := exists_isExponentialOnLine_with_values hp K0 hb hz (fun i => ω ^ (j i : ℕ) * d i) fun i => by
      rw [mul_pow, pow_right_comm, hω.pow_eq_one, one_pow, one_mul, hd]
    have e' : ∀ i, χ.1 (x i) = ω ^ (j i : ℕ) * d i := congrFun e
    simpa only [e', mul_pow, Finset.prod_mul_distrib, mul_assoc] using H χ o) a
  simp only [norm_mul, norm_prod, norm_pow, d1, one_pow, Finset.prod_const_one, one_mul, Nat.cast_pow, padicComplex_norm_prime₆, inv_pow] at this
  rwa [inv_mul_le_iff₀ (by positivity)] at this
theorem norm_le_div_of_norm_mul_le_on_line {F : ℂ_[p] → CharacterSpace₂ p O → ℂ_[p]} (H : isAnalyticCharacterSum l n F) {M : ℝ} (B : ∀ z ψ, IsExponentialOnLine l n z ψ → ‖z * F z ψ‖ ≤ M) {z ψ} (o : IsExponentialOnLine l n z ψ) : ‖F z ψ‖ ≤ M / p ^ n := by
  have p1 := rw_p1 (p := p)
  have M0 := (norm_nonneg _).trans (B z ψ o)
  have nr : ‖((p : ℂ_[p]) ^ n)⁻¹‖ = p ^ n := by rw [norm_inv, norm_pow, padicComplex_norm_prime₆, inv_pow, inv_inv]
  have d1 : ∀ i, ‖ψ.1 (x i)‖ ≤ 1 := fun i => by
    have := IsUltrametricDist.norm_add_le_max (ψ.1 (x i) - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (norm_sub_one_lt_one_of_isExponentialOnLine hp hb o (K0.1 i)).le le_rfl)
  have K : ∀ k : ℕ, ‖F z ψ‖ ^ k ≤ ((p : ℝ) ^ (n + 2)) ^ Fintype.card I * (M / p ^ n) ^ k := fun k => by
    obtain ⟨g, bd, e⟩ := exists_monomial_series_normal_form K0 hb (isAnalyticCharacterSum_pow H k)
    have mx := boundedBeyondRadius_pow (p := p) (ρ := p ^ n) (by positivity) (overconvergent_X (by positivity)) k
    rw [← norm_pow, show F z ψ ^ k = _ from e z ψ o]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => ?_
    obtain ⟨R, hR, N, h⟩ := boundedBeyondRadius_mul (by positivity) mx (bd b)
    have := mp_max h (nr.trans_lt hR) fun y hy => norm_coeff_le_of_monomial_sum_le hp K0 hb (hy.trans nr.le) (fun b => sv (X ^ k * g b) y) (M := M ^ k) (fun χ w => by
      have := pow_le_pow_left₀ (norm_nonneg _) (B y χ w) k
      rw [← norm_pow, mul_pow, show F y χ ^ k = _ from e y χ w, Finset.mul_sum] at this
      simpa only [seriesValue_mul₂ w.1 mx (bd _), mp_X_pow, mul_left_comm (y ^ k)] using this) b
    rw [nr] at this
    have := mp_le (series_bounded_of_X_pow_mul (by positivity) k this) o.1
    rw [norm_mul, div_pow, ← mul_div_assoc]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans this
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (d1 i)
  have := series_bounded_of_pow (f := PowerSeries.C (F z ψ)) (L := ((p : ℝ) ^ (n + 2)) ^ Fintype.card I) (M := M / p ^ n) one_pos (by positivity) (fun k j => by
    rw [← map_pow, coeff_C]
    split_ifs
    · simpa using K k
    · simp only [norm_zero, zero_mul]; positivity) 0
  simpa using this
theorem norm_le_norm_mul_div_pow_of_vanish_at_trivial {φ : CharacterSpace₂ p O → ℂ_[p]} (H : isAnalyticCharacterSum l n fun _ => φ) {M : ℝ} (B : ∀ z ψ, IsExponentialOnLine l n z ψ → ‖φ ψ‖ ≤ M) (h0 : ∀ ζ, Tr ζ → φ ζ = 0) {z ψ} (o : IsExponentialOnLine l n z ψ) :
    ‖φ ψ‖ ≤ ‖z‖ * (M / p ^ n) := by
  have p1 := rw_p1 (p := p)
  obtain ⟨g, bd, e⟩ := exists_monomial_series_normal_form K0 hb H
  have g0 : ∀ b, constantCoeff (g b) = 0 := fun b => by
    have := norm_coeff_le_of_monomial_sum_le hp K0 hb (z := 0) (by simp) (fun b => sv (g b) 0) (M := 0) (fun ζ w => by
      rw [← e 0 ζ w, h0 ζ ⟨n + 2, fun u hu => by simpa using w.2 u hu⟩, norm_zero]) b
    simpa [mp_at_zero] using this
  choose h hh using fun b => X_dvd_iff.2 (g0 b)
  have bh : ∀ b, MpB (p ^ n) (h b) := fun b => by
    obtain ⟨R, hR, N, t⟩ := bd b
    rw [hh, ← pow_one X] at t
    exact ⟨R, hR, _, series_bounded_of_X_pow_mul (lt_trans (by positivity) hR) 1 t⟩
  have A : ∀ b : I → Fin (p ^ (n + 2)), ∃ a : O, (fun ψ : CharacterSpace₂ p O => ψ.1 a) = ∏ i, (fun ψ : CharacterSpace₂ p O => ψ.1 (x i)) ^ (b i : ℕ) := fun b => by
    let t : O →* (CharacterSpace₂ p O → ℂ_[p]) := ⟨⟨fun a ψ => ψ.1 a, funext fun ψ => ψ.2.1.2.2.1⟩, fun a c => funext fun ψ => (ψ.2.1.2.2.2 _ a.2 _ c.2).1⟩
    exact prod_mem (S := MonoidHom.mrange t) fun i _ => pow_mem (MonoidHom.mem_mrange.2 ⟨(⟨_, K0.1 i⟩ : O), by rfl⟩) _
  choose a ha using A
  have E : ∀ z ψ, IsExponentialOnLine l n z ψ → φ ψ = z * ∑ b, ψ.1 (a b) * sv (h b) z := fun z ψ w => by
    rw [e z ψ w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hh, seriesValue_mul₂ w.1 (overconvergent_X (by positivity)) (bh b), mp_X, show ψ.1 (a b) = _ from congrFun (ha b) ψ, Finset.prod_apply, mul_left_comm]
    rfl
  rw [E z ψ o, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_div_of_norm_mul_le_on_line hp K0 hb ⟨_, _, a, h, bh, fun _ _ _ => rfl⟩ (fun z ψ w => E z ψ w ▸ B z ψ w) o) (norm_nonneg _)
end
theorem charactersFreeOn_of_sy {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (s : Y.IsSurfaceSystemOf O x) : charactersFreeOn p O x := by
  classical
  obtain ⟨o, z, hz, sf⟩ := s
  obtain rfl : x = fun i => (z i).1 := funext hz
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have pr : ∀ U : OpenSubgroup O, ∃ e, U.toSubgroup.index = p ^ e := fun U => by
    obtain ⟨e, he⟩ := Y.pro ⟨U.toSubgroup.map O.subtype, o.isOpenMap_subtype_val _ U.isOpen⟩
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 (Dvd.intro _ ((Subgroup.index_map_subtype U.toSubgroup).symm.trans he))
    exact ⟨j, hj⟩
  have ind : ∀ P : O → Prop, IsClosed {u | P u} → P 1 → (∀ i, P (z i) ∧ P (z i)⁻¹) → (∀ u v, P u → P v → P (u * v)) → ∀ u, P u := fun P c h1 h2 h3 u =>
    c.closure_subset_iff.2 (fun a ha => Subgroup.closure_induction'' (by rintro _ ⟨i, rfl⟩; exact (h2 i).1) (by rintro _ ⟨i, rfl⟩; exact (h2 i).2) h1 (fun u v _ _ => h3 u v) ha) (dense_closure_of_isProPSurfaceGroup z pr sf u)
  refine ⟨fun i => (z i).2, fun d hd => ?_, fun ψ a ψ' b e u hu => ?_, fun m => ?_⟩
  · obtain ⟨-, ψ, c₀, c, -, e, -, k⟩ := cocyclesWithGivenValues_holds p h O ℂ_[p] z (d - 1) 0 pr sf norm_one.le (by rw [padicComplex_norm_prime₆]; exact inv_lt_one_of_one_lt₀ rw_p1) ((pi_norm_lt_iff one_pos).2 hd) (by simp [sy])
    obtain ⟨χ, h1, h2⟩ : ∃ χ : Y.Q → ℂ_[p], (∀ u : O, χ u = ψ u) ∧ ∀ u ∉ O, χ u = 0 := ⟨fun u => if h : u ∈ O then ψ ⟨u, h⟩ else 0, fun u => dif_pos u.2, fun u h => dif_neg h⟩
    have one : ψ 1 = 1 := by
      have n : ψ 1 ≠ 0 := fun e => by simpa [e] using (k 1).1.trans_lt ((pi_norm_lt_iff one_pos).2 hd)
      exact mul_left_cancel₀ n (by rw [← ((k 1).2.2 1).1, mul_one, mul_one])
    refine ⟨⟨χ, ⟨continuousOn_iff_continuous_domRestrict.2 (c.congr fun u => (h1 u).symm), continuousOn_const, (h1 1).trans one, fun u hu v hv => ⟨?_, by simp⟩⟩, h2⟩, funext fun i => ?_⟩
    · rw [h1 ⟨u, hu⟩, h1 ⟨v, hv⟩, ← ((k _).2.2 _).1]; exact h1 (⟨u, hu⟩ * ⟨v, hv⟩)
    · exact (h1 _).trans (by simpa using congrFun e i)
  · have iv : ∀ {ψ : Y.Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → ∀ u : O, ψ u.1⁻¹ = (ψ u)⁻¹ := fun a u =>
      eq_inv_of_mul_eq_one_right (by rw [← (a.2.2.2 _ u.2 _ (inv_mem u.2)).1, mul_inv_cancel, a.2.2.1])
    refine ind (fun u => ψ' u = ψ u) (isClosed_eq (continuousOn_iff_continuous_domRestrict.1 b.1) (continuousOn_iff_continuous_domRestrict.1 a.1)) (b.2.2.1.trans a.2.2.1.symm)
      (fun i => ⟨congrFun e i, (iv b _).trans ((congrArg _ (congrFun e i)).trans (iv a _).symm)⟩) (fun u v f g => ?_) ⟨u, hu⟩
    rw [Subgroup.coe_mul, (a.2.2.2 _ u.2 _ v.2).1, (b.2.2.2 _ u.2 _ v.2).1, f, g]
  let t : O →* (CharacterSpace₂ p O → ℂ_[p]) := ⟨⟨fun a ψ => ψ.1 a, funext fun ψ => ψ.2.1.2.2.1⟩, fun a c => funext fun ψ => (ψ.2.1.2.2.2 _ a.2 _ c.2).1⟩
  have ct : Continuous t := continuous_pi fun ψ => continuousOn_iff_continuous_domRestrict.1 ψ.2.1.1
  have q0 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have red : ∀ u (b : Ix h → ℕ) v, t u = (∏ i, t (z i) ^ b i) * t v ^ p ^ m → ∃ (b : Ix h → Fin (p ^ m)) (v : O), t u = (∏ i, t (z i) ^ (b i : ℕ)) * t v ^ p ^ m := fun u b v e => by
    obtain ⟨a, ha⟩ : ∏ i, t (z i) ^ (b i / p ^ m) ∈ MonoidHom.mrange t := prod_mem fun i _ => pow_mem (MonoidHom.mem_mrange.2 ⟨_, rfl⟩) _
    refine ⟨fun i => ⟨_, Nat.mod_lt (b i) q0⟩, a * v, ?_⟩
    rw [e, map_mul, mul_pow, ha, ← mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    simp only [← pow_mul, ← pow_add, Nat.mod_add_div']
  have sg : ∀ i k, ∏ j, t (z j) ^ (Pi.single i k : Ix h → ℕ) j = t (z i) ^ k := fun i k => by
    rw [Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp), Pi.single_eq_same]
  have := ind (fun u => ∃ (b : Ix h → Fin (p ^ m)) (v : O), t u = (∏ i, t (z i) ^ (b i : ℕ)) * t v ^ p ^ m) (by
      simp only [Set.ofPred_exists (ι := Ix h → Fin (p ^ m))]
      refine isClosed_iUnion_of_finite fun b => ?_
      simp only [eq_comm (a := t _)]
      exact (isCompact_range (f := fun v : O => (∏ i, t (z i) ^ (b i : ℕ)) * t v ^ p ^ m) (continuous_const.mul (ct.pow _))).isClosed.preimage ct)
    (red _ 0 1 (by simp)) (fun i => ⟨red _ (Pi.single i 1) 1 (by simp [sg]), red _ (Pi.single i (p ^ m - 1)) (z i)⁻¹ (by
      rw [sg, ← map_pow, ← map_pow, ← map_mul]
      congr 1
      rw [inv_pow, _root_.eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← pow_succ', Nat.sub_add_cancel q0])⟩)
    fun u v ⟨b, c, f⟩ ⟨b', c', g⟩ => red _ (fun i => b i + b' i) (c * c') (by
      simp only [map_mul, f, g, pow_add, Finset.prod_mul_distrib, mul_pow]; ring)
  intro u
  obtain ⟨b, v, e⟩ := this u
  exact ⟨b, v, fun ψ => by simpa [t] using congrFun e ψ⟩
theorem properSmallGrowthVanishing_holds : ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing := by
  rintro p _ Y - O h x s - l θ φ hb hθ ⟨c, W⟩ h0 n z ψ o
  have t := (tendsto_rpow_div_rpow_zero (Fact.out : p.Prime).one_lt c hθ).const_mul ‖z‖
  simp only [mul_one, mul_zero] at t
  refine norm_le_zero_iff.1 (ge_of_tendsto t ?_)
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨s', a, f, R, M, hR, bd, w⟩ := W m
  exact norm_le_norm_mul_div_pow_of_vanish_at_trivial Y.odd (charactersFreeOn_of_sy s) hb ⟨_, _, a, f, fun k => overconvergent_of_bound (bd k) hR, fun z ψ o => (w z ψ o).1⟩ (fun z ψ o => (w z ψ o).2) h0 (isExponentialOnLine_mono Y.odd hb hm o)
end ProPGrothendieck.HyperbolicCurves
