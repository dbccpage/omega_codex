import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
theorem map_comap_eq_of_associated {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (h : ∀ b, ∃ a, Associated (φ a) b) (I : Ideal B) : (I.comap φ).map φ = I :=
  le_antisymm Ideal.map_comap_le fun b hb => by
    obtain ⟨a, e⟩ := h b
    exact Ideal.mem_of_dvd _ e.dvd (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 (Ideal.mem_of_dvd _ e.symm.dvd hb)))
section
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra ℤ_[p] R] {S : Set R} (H : ∀ f, ∃ a ∈ Algebra.adjoin ℤ_[p] S, Associated a f)
include H
theorem chartRing_isNoetherianRing (hS : S.Finite) : IsNoetherianRing R := by
  have := isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨S, hS, rfl⟩ : (Algebra.adjoin ℤ_[p] S).FG)
  refine (isNoetherianRing_iff_ideal_fg R).2 fun I => ?_
  rw [← map_comap_eq_of_associated (Algebra.adjoin ℤ_[p] S).val.toRingHom (fun b => (H b).elim fun a e => ⟨⟨a, e.1⟩, e.2⟩) I]
  exact Ideal.FG.map (IsNoetherian.noetherian _) _
theorem prime_and_isPrincipalIdealRing_quotient (u t : R) (hS : ∀ s ∈ S, s = t ∨ u ∣ s) (hp : u ∣ p) (u0 : u ≠ 0)
    (K : ∀ P : ℤ[X], ¬ C (p : ℤ) ∣ P → ∃ e : R →+* Qb p, (∀ r, ‖e r‖ ≤ 1) ∧ ‖e u‖ < 1 ∧ ‖aeval (e t) P‖ = 1) :
    Prime u ∧ IsPrincipalIdealRing (R ⧸ Ideal.span {u}) := by
  have pp : Prime (C (p : ℤ)) := prime_C_iff.2 (Nat.prime_iff_prime_int.1 Fact.out)
  have K' : ∀ P : ℤ[X], u ∣ aeval t P ↔ C (p : ℤ) ∣ P := fun P => ⟨fun ⟨r, h⟩ => by_contra fun n => by
    obtain ⟨e, a, b, d⟩ := K P n
    have : aeval (e t) P = e (aeval t P) := aeval_algHom_apply e.toIntAlgHom t P
    rw [this, h, map_mul, norm_mul] at d
    exact ((mul_le_of_le_one_right (norm_nonneg _) (a r)).trans_lt b).ne d, fun h => hp.trans (by simpa using map_dvd (aeval t) h)⟩
  have G : ∀ a ∈ Algebra.adjoin ℤ_[p] S, ∃ P : ℤ[X], u ∣ a - aeval t P := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem s hs => exact (hS s hs).elim (fun e => ⟨X, by simp [e]⟩) fun e => ⟨0, by simpa⟩
    | algebraMap x =>
      obtain ⟨n, -, h⟩ := PadicInt.exists_mem_range x
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
      exact ⟨n, hp.trans (by simpa using map_dvd (algebraMap ℤ_[p] R) h)⟩
    | add x y _ _ a b =>
      obtain ⟨P, a⟩ := a
      obtain ⟨Q, b⟩ := b
      exact ⟨P + Q, by rw [map_add, add_sub_add_comm]; exact a.add b⟩
    | mul x y _ _ a b =>
      obtain ⟨P, a⟩ := a
      obtain ⟨Q, b⟩ := b
      exact ⟨P * Q, by rw [map_mul, show ∀ a b : R, x * y - a * b = (x - a) * y + a * (y - b) from fun a b => by ring]; exact (a.mul_right _).add (b.mul_left _)⟩
  let m := Ideal.Quotient.mk (Ideal.span {u})
  have mz : ∀ x, m x = 0 ↔ u ∣ x := fun x => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have G' : ∀ f, ∃ P : ℤ[X], Associated (m (aeval t P)) (m f) := fun f => by
    obtain ⟨a, ha, e⟩ := H f
    obtain ⟨P, h⟩ := G a ha
    rw [← mz, map_sub, sub_eq_zero] at h
    exact ⟨P, h ▸ e.map m⟩
  have pu : Prime u := by
    refine ⟨u0, fun h => pp.not_dvd_one ((K' 1).1 h.dvd), fun f g h => ?_⟩
    obtain ⟨P, a⟩ := G' f
    obtain ⟨Q, b⟩ := G' g
    rw [← mz, map_mul, ← (a.mul_mul b).eq_zero_iff, ← map_mul, ← map_mul, mz, K', pp.dvd_mul] at h
    rwa [← mz, ← mz, ← a.eq_zero_iff, ← b.eq_zero_iff, mz, mz, K', K']
  have := (Ideal.span_singleton_prime u0).2 pu
  have : CharP (R ⧸ Ideal.span {u}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using (mz p).2 hp)
  refine ⟨pu, ⟨fun I => ?_⟩⟩
  rw [← map_comap_eq_of_associated (eval₂RingHom (ZMod.castHom dvd_rfl _ : ZMod p →+* _) (m t)) (fun b => ?_) I]
  · exact Submodule.IsPrincipal.map_ringHom _ (IsPrincipalIdealRing.principal _)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨P, a⟩ := G' f
  refine ⟨P.map (Int.castRingHom _), ?_⟩
  convert a
  rw [coe_eval₂RingHom, eval₂_map, aeval_def, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X)
theorem norm_intCast_le_one_and_eq_one (n : ℤ) : ‖(n : Qb p)‖ ≤ 1 ∧ (¬ (p : ℤ) ∣ n → ‖(n : Qb p)‖ = 1) := by
  have h2 : (n : Qb p) = algebraMap ℚ_[p] _ n := by simp
  rw [h2, norm_algebraMap']
  exact ⟨Padic.norm_int_le_one _, fun h => le_antisymm (Padic.norm_int_le_one _) (not_lt.1 (mt Padic.norm_intCast_lt_one_iff.1 h))⟩
theorem norm_aeval_int_le_one₂ (g : ℤ[X]) {z : Qb p} (h : ‖z‖ ≤ 1) : ‖aeval z g‖ ≤ 1 := by
  induction g using Polynomial.induction_on' with
  | add a b x y => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le x y)
  | monomial n a =>
    rw [aeval_monomial, norm_mul, norm_pow]
    exact mul_le_one₀ (norm_intCast_le_one_and_eq_one a).1 (by positivity) (pow_le_one₀ (norm_nonneg _) h)
theorem norm_add_eq_one_iff_of_norm_lt_one {x y : Qb p} (h : ‖x‖ < 1) : ‖x + y‖ = 1 ↔ ‖y‖ = 1 := by
  have k : ∀ {x y : Qb p}, ‖x‖ < 1 → ‖y‖ = 1 → ‖x + y‖ = 1 := fun a b => by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (a.trans_eq b.symm).ne, b, max_eq_right a.le]
  exact ⟨fun e => by simpa using k (x := -x) (by simpa) e, k h⟩
theorem norm_aeval_eq_one_iff_coeff_zero (g : ℤ[X]) {z : Qb p} (h : ‖z‖ < 1) : ‖aeval z g‖ = 1 ↔ ‖(g.coeff 0 : Qb p)‖ = 1 := by
  conv_lhs => rw [← X_mul_divX_add g, map_add, map_mul, aeval_X, aeval_C]
  refine norm_add_eq_one_iff_of_norm_lt_one ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_aeval_int_le_one₂ _ h.le)).trans_lt h
theorem norm_zeta_sub_one_bounds (cy : CyclotomicTowerNorms) (hp : p ≠ 2) : ‖X.ζ c.a - 1‖ < 1 ∧ X.ζ c.a - 1 ≠ 0 ∧ ‖(p : Qb p) / (X.ζ c.a - 1)‖ ≤ 1 ∧ ‖c.ϖ‖ < 1 := by
  have h := (cy p X hp c.a c.pos).1
  have p1 := (Fact.out : p.Prime).one_lt
  have n0 : p ^ (c.a - 1) * (p - 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)
  have p2 : (1 : ℝ) < p := by exact_mod_cast p1
  have a : ‖X.ζ c.a - 1‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (h ▸ inv_lt_one_of_one_lt₀ p2)
  refine ⟨a, fun e => ?_, ?_, ?_⟩
  · rw [e, norm_zero, zero_pow n0] at h
    exact (inv_pos.2 (one_pos.trans p2)).ne h
  · have h2 : (p : Qb p) = algebraMap ℚ_[p] _ p := by simp
    rw [norm_div, h2, norm_algebraMap', Padic.norm_p, ← h]
    exact div_le_one_of_le₀ (pow_le_of_le_one (norm_nonneg _) a.le n0) (norm_nonneg _)
  · rcases c.rad with e | e <;> rw [e]
    · simp
    · exact a
theorem const_mem_adjoin_chart_of_mem_cyclotomic {x : Qb p} (h : x ∈ ℚ_[p]⟮X.ζ c.a⟯) : X.c x ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ :=
  (adjoin_simple_le_iff (K := (ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯).comap (IsScalarTower.toAlgHom ℚ_[p] (Qb p) X.Ω))).2 (subset_adjoin ℚ_[p] _ (Set.mem_insert _ _)) h
theorem coordinate_mem_adjoin_chart : c.τ 0 ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ := subset_adjoin ℚ_[p] _ (by simp)
theorem uniformizer_mem_adjoin_rootOfUnity : c.ϖ ∈ ℚ_[p]⟮X.ζ c.a⟯ := by
  rcases c.rad with e | e <;> rw [e]
  · exact zero_mem _
  · exact sub_mem (mem_adjoin_simple_self _ _) (one_mem _)
theorem exists_place_value_tau_eq (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {z : Qb p} (h : z ∈ c.Z) : ∃ V ∈ c.Y, X.ev V (c.τ 0) = z := by
  obtain ⟨V, k⟩ := placesOver_point_nonempty (c := c) ev hp z
  exact ⟨V, ⟨k.1, k.2.1, k.2.2 ▸ h⟩, k.2.2⟩
theorem bounded_inv_of_norm_value_eq_one {f : X.Ω} (h : ∀ V ∈ c.Y, f ∈ V ∧ ‖X.ev V f‖ = 1) : c.Bd f⁻¹ 1 := fun V m => by
  have := inv_mem_and_ev_inv m.1 (h V m).1 fun e => by simpa [e] using (h V m).2
  exact ⟨this.1, by rw [this.2, norm_inv, (h V m).2, inv_one]⟩
theorem eval_uniformizer_div_coordinate {V : X.ValuationRings} (m : V ∈ c.Y) : X.c c.ϖ / c.τ 0 ∈ V ∧ X.ev V (X.c c.ϖ / c.τ 0) = c.ϖ / X.ev V (c.τ 0) := by
  by_cases h : c.ϖ = 0
  · simp [h, place_ev_zero m.1]
  · simpa only [placeValue_const m.1] using div_mem_and_ev_div m.1 (c_mem_valuationSubring m.1 c.ϖ) m.2.1 fun e => h (by simpa [e] using m.2.2.1)
theorem bounded_uniformizer_div_coordinate : c.Bd (X.c c.ϖ / c.τ 0) 1 := fun V m => ⟨(eval_uniformizer_div_coordinate c m).1, by
  rw [(eval_uniformizer_div_coordinate c m).2, norm_div]; exact div_le_one_of_le₀ m.2.2.1 (norm_nonneg _)⟩
theorem bounded_tau_inv_or_innerRadius_mem (cy : CyclotomicTowerNorms) (hp : p ≠ 2) : c.Bd (c.τ 0)⁻¹ 1 ∨ c.ϖ ∈ c.Z := by
  have w := (norm_zeta_sub_one_bounds c cy hp).2.2.2
  refine or_iff_not_imp_right.2 fun n => bounded_inv_of_norm_value_eq_one c fun V m => ⟨m.2.1, m.2.2.2.1.eq_of_not_lt fun l => n ⟨le_rfl, w.le, ?_⟩⟩
  exact (norm_aeval_eq_one_iff_coeff_zero _ w).2 ((norm_aeval_eq_one_iff_coeff_zero _ l).1 m.2.2.2.2)
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X) (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (A : Subring X.Ω) (hO : ∀ x ∈ ℚ_[p]⟮X.ζ c.a⟯, ‖x‖ ≤ 1 → X.c x ∈ A)
  (hT : c.τ 0 ∈ A) (hU : X.c c.ϖ / c.τ 0 ∈ A)
include ev hp hO hT hU
theorem exists_pow_mul_monomial_mem {s : X.Ω} (hs : s = c.τ 0 ∨ c.ϖ ∈ c.Z) {x : Qb p} (hx : x ∈ ℚ_[p]⟮X.ζ c.a⟯) (i : ℤ) (h : c.Bd (X.c x * c.τ 0 ^ i) 1) :
    ∃ n : ℕ, s ^ n * (X.c x * c.τ 0 ^ i) ∈ A := by
  have t0 := bas_τ_ne c 0
  have x1 : X.c x ∈ A := by
    obtain ⟨z, hz, z1⟩ := (chart_unitCircle_infinite c).nonempty
    obtain ⟨V, m, rfl⟩ := exists_place_value_tau_eq c ev hp hz
    have k := zpow_mem_and_ev_zpow m.1 m.2.1 (fun e => by simp [e] at z1) i
    have := (h V m).2
    rw [place_ev_c_mul m.1 _ k.1, k.2, norm_mul, norm_zpow, z1, one_zpow, mul_one] at this
    exact hO x hx this
  cases i with
  | ofNat n => exact ⟨0, by simpa using mul_mem x1 (pow_mem hT n)⟩
  | negSucc n =>
    rw [zpow_negSucc] at h ⊢
    rcases hs with rfl | hs
    · exact ⟨n + 1, by rwa [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ t0), mul_one]⟩
    obtain ⟨V, m, e⟩ := exists_place_value_tau_eq c ev hp hs
    have k := place_ev_mul m.1 (h V m).1 (pow_mem m.2.1 (n + 1))
    rw [inv_mul_cancel_right₀ (pow_ne_zero _ t0), placeValue_const m.1, place_ev_pow m.1 m.2.1, e] at k
    have l := (h V m).2
    generalize X.ev V (X.c x * (c.τ 0 ^ (n + 1))⁻¹) = y at k l
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul]
    by_cases w : c.ϖ = 0
    · simp [k, w]
    have : y ∈ ℚ_[p]⟮X.ζ c.a⟯ := by
      rw [eq_div_of_mul_eq (pow_ne_zero _ w) k.symm]
      exact div_mem hx (pow_mem (uniformizer_mem_adjoin_rootOfUnity c) _)
    rw [k, map_mul, map_pow, mul_assoc, ← div_eq_mul_inv, ← div_pow]
    exact mul_mem (hO y this l) (pow_mem hU _)
theorem exists_isUnit_mul_mem (cy : CyclotomicTowerNorms) (lp : LaurentPolynomialChartBound) (R : Subring X.Ω) (hR : ∀ f, f ∈ R ↔ f ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ ∧ c.Bd f 1) (f : R) :
    ∃ q : R, IsUnit q ∧ (f * q).1 ∈ A := by
  have un : ∀ q, q ≠ 0 → (h : q ∈ R) → c.Bd q⁻¹ 1 → IsUnit (⟨q, h⟩ : R) := fun q a h b =>
    .of_mul_eq_one ⟨q⁻¹, (hR _).2 ⟨inv_mem ((hR _).1 h).1, b⟩⟩ (Subtype.ext (mul_inv_cancel₀ a))
  obtain ⟨s, su, sA, hs⟩ : ∃ s : R, IsUnit s ∧ s.1 ∈ A ∧ (s.1 = c.τ 0 ∨ c.ϖ ∈ c.Z) := (bounded_tau_inv_or_innerRadius_mem c cy hp).elim
    (fun h => ⟨_, un _ (bas_τ_ne c 0) ((hR _).2 ⟨coordinate_mem_adjoin_chart c, chart_Bd_tau_zero_one⟩) h, hT, .inl rfl⟩) fun h => ⟨1, isUnit_one, one_mem _, .inr h⟩
  obtain ⟨f1, f2⟩ := (hR f).1 f.2
  obtain ⟨a, b, ab, h⟩ := (lp p X hp c).2 ℚ_[p]⟮X.ζ c.a⟯ f 1 (adjoin.mono _ _ _ (by
    rintro _ (rfl | rfl)
    · exact .inr ⟨_, mem_adjoin_simple_self _ _, rfl⟩
    · exact .inl rfl) f1) f2
  obtain ⟨e, q0, q1, q2⟩ := h _ rfl
  have qR := (hR _).2 ⟨sum_mem fun i _ => mul_mem (const_mem_adjoin_chart_of_mem_cyclotomic c (ab i).2) (zpow_mem (coordinate_mem_adjoin_chart c) i), q1⟩
  have ba := ((lp p X hp c).1 a 1 zero_le_one).1 (e ▸ by simpa using chart_Bd_mul f2 q1)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s.1 ^ n * (a.sum fun i x => X.c x * c.τ 0 ^ i) ∈ A :=
    Finset.sum_induction _ (fun y => ∃ n : ℕ, s.1 ^ n * y ∈ A) (fun x y ⟨n, u⟩ ⟨m, v⟩ => ⟨n + m, by
      rw [show s.1 ^ (n + m) * (x + y) = s.1 ^ m * (s.1 ^ n * x) + s.1 ^ n * (s.1 ^ m * y) by ring]
      exact add_mem (mul_mem (pow_mem sA _) u) (mul_mem (pow_mem sA _) v)⟩) ⟨0, by simp⟩
      fun i _ => exists_pow_mul_monomial_mem c ev hp A hO hT hU hs (ab i).1 i (ba i)
  refine ⟨s ^ n * ⟨_, qR⟩, (su.pow n).mul (un _ q0 qR q2), ?_⟩
  rw [← e, mul_left_comm] at hn
  exact hn
end
theorem rra_of_ev_cy_ku_lp_gm : PlaceValuesAndConjugacy → CyclotomicTowerNorms → KummerTowerGroup → LaurentPolynomialChartBound → MaximumPrinciple₂ → RRa := fun ev cy _ lp _ p _ X hp c R hR => by
  have cR : ∀ x ∈ ℚ_[p]⟮X.ζ c.a⟯, ‖x‖ ≤ 1 → X.c x ∈ R := fun x a b => (hR _).2 ⟨const_mem_adjoin_chart_of_mem_cyclotomic c a, chart_Bd_mono (chart_Bd_c_norm x) b⟩
  obtain ⟨a1, a0, ap, w1⟩ := norm_zeta_sub_one_bounds c cy hp
  have ak : X.ζ c.a - 1 ∈ ℚ_[p]⟮X.ζ c.a⟯ := sub_mem (mem_adjoin_simple_self _ _) (one_mem _)
  let ι : ℤ_[p] →+* Qb p := (algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom
  let : Algebra ℤ_[p] R := ((X.c.comp ι).codRestrict R fun x => cR _ (IntermediateField.algebraMap_mem _ _) ((norm_algebraMap' _ _).trans_le x.2)).toAlgebra
  let π : R := ⟨_, cR _ ak a1.le⟩
  let T : R := ⟨_, (hR _).2 ⟨coordinate_mem_adjoin_chart c, chart_Bd_tau_zero_one⟩⟩
  let U : R := ⟨_, (hR _).2 ⟨div_mem (const_mem_adjoin_chart_of_mem_cyclotomic c (uniformizer_mem_adjoin_rootOfUnity c)) (coordinate_mem_adjoin_chart c), bounded_uniformizer_div_coordinate c⟩⟩
  have H : ∀ f : R, ∃ a ∈ Algebra.adjoin ℤ_[p] {π, T, U}, Associated a f := fun f => by
    let A := (Algebra.adjoin ℤ_[p] {π, T, U}).toSubring.map R.subtype
    have g : ∀ s ∈ ({π, T, U} : Set R), s.1 ∈ A := fun s h => ⟨s, Algebra.subset_adjoin h, rfl⟩
    obtain ⟨q, u, a, ha, e⟩ := exists_isUnit_mul_mem c ev hp A (fun x a b => by
      obtain ⟨q, rfl⟩ := (((cy p X hp c.a c.pos).2.1 x a).2 b)
      rw [hom_eval₂, eval₂_eq_sum_range]
      refine sum_mem fun i _ => mul_mem ⟨_, Subalgebra.algebraMap_mem _ (q.coeff i), rfl⟩ (pow_mem ?_ _)
      simpa [π] using add_mem (g π (by simp)) (one_mem A)) (g T (by simp)) (g U (by simp)) cy lp R hR f
    exact ⟨a, ha, Subtype.ext e ▸ associated_mul_unit_left f q u⟩
  refine ⟨chartRing_isNoetherianRing H (Set.toFinite _), fun m hm => ?_⟩
  have E : ∀ V ∈ c.Y, ∃ e : R →+* Qb p, (∀ r, e r = X.ev V r ∧ r.1 ∈ V) ∧ ∀ r, ‖e r‖ ≤ 1 := fun V v =>
    ⟨(placeValueRingHom v.1).comp (R.subtype.codRestrict V fun r => (((hR _).1 r.2).2 V v).1), fun r => ⟨rfl, (((hR _).1 r.2).2 V v).1⟩, fun r => (((hR _).1 r.2).2 V v).2⟩
  have E' : ∀ z ∈ c.Z, ∃ e : R →+* Qb p, (∀ r, ‖e r‖ ≤ 1) ∧ ‖e π‖ < 1 ∧ e T = z ∧ e U = c.ϖ / z := fun z h => by
    obtain ⟨V, v, rfl⟩ := exists_place_value_tau_eq c ev hp h
    obtain ⟨e, a, b⟩ := E V v
    exact ⟨e, b, by rwa [(a π).1, placeValue_const v.1], (a T).1, (a U).1.trans (eval_uniformizer_div_coordinate c v).2⟩
  have πm : π ∈ m := by
    refine Ideal.mem_sInf.1 (Ideal.mem_jacobson_bot.2 fun r => ?_) ⟨bot_le, hm⟩
    have k : ∀ V ∈ c.Y, (π * r + 1).1 ∈ V ∧ ‖X.ev V (π * r + 1).1‖ = 1 := fun V v => by
      obtain ⟨e, a, b⟩ := E V v
      refine ⟨(a _).2, ?_⟩
      rw [← (a _).1, map_add, map_one, norm_add_eq_one_iff_of_norm_lt_one, norm_one]
      rw [map_mul, norm_mul, (a π).1, placeValue_const v.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (b r)).trans_lt a1
    obtain ⟨V, v⟩ := bas_Y_nonempty c ev hp
    refine .of_mul_eq_one ⟨_, (hR _).2 ⟨inv_mem ((hR _).1 (π * r + 1).2).1, bounded_inv_of_norm_value_eq_one c k⟩⟩ (Subtype.ext (mul_inv_cancel₀ fun e => ?_))
    have := (k V v).2
    rw [e, place_ev_zero v.1, norm_zero] at this
    exact zero_ne_one this
  have π0 : π ≠ 0 := fun e => a0 (by simpa only [π, ZeroMemClass.coe_zero, map_eq_zero] using congrArg Subtype.val e)
  have πp : π ∣ p := ⟨⟨_, cR _ (div_mem (_root_.natCast_mem _ p) ak) ap⟩, Subtype.ext (by
    change _ = X.c _ * X.c _
    rw [← map_mul, mul_div_cancel₀ _ a0]; simp)⟩
  have pp : Prime (C (p : ℤ)) := prime_C_iff.2 (Nat.prime_iff_prime_int.1 Fact.out)
  have Z1 : ∀ P : ℤ[X], ¬ C (p : ℤ) ∣ P → ∃ z ∈ c.Z, ‖z‖ = 1 ∧ ‖aeval z P‖ = 1 := fun P h => by
    obtain ⟨z, a, b⟩ := (bas_units_infinite (p := p) (c.g * P) (by
      rw [← not_forall, ← C_dvd_iff_dvd_coeff, pp.dvd_mul, not_or, C_dvd_iff_dvd_coeff, not_forall]; exact ⟨c.un.1, h⟩)).nonempty
    rw [map_mul, norm_mul] at b
    have x := norm_aeval_int_le_one₂ c.g a.le
    have y := norm_aeval_int_le_one₂ P a.le
    have x0 := norm_nonneg (aeval z c.g)
    have y0 := norm_nonneg (aeval z P)
    exact ⟨z, ⟨w1.le.trans a.ge, a.le, by nlinarith⟩, a, by nlinarith⟩
  rcases c.rad with w | w
  · refine ⟨π, πm, prime_and_isPrincipalIdealRing_quotient H π T ?_ πp π0 fun P h => ?_⟩
    · have : U = 0 := Subtype.ext (by simp [U, w])
      simp [this]
    obtain ⟨z, m, -, b⟩ := Z1 P h
    obtain ⟨e, x, y, rfl, -⟩ := E' z m
    exact ⟨e, x, y, b⟩
  have tu : π = T * U := Subtype.ext (by
    change X.c _ = c.τ 0 * (X.c _ / c.τ 0)
    rw [mul_div_cancel₀ _ (bas_τ_ne c 0), w])
  have w0 : c.ϖ ≠ 0 := w ▸ a0
  rw [tu] at πm π0 πp
  rcases hm.isPrime.mem_or_mem πm with k | k
  · refine ⟨T, k, prime_and_isPrincipalIdealRing_quotient H T U (by simp [tu]) (dvd_of_mul_right_dvd πp) (left_ne_zero_of_mul π0) fun P h => ?_⟩
    obtain ⟨z, -, a, b⟩ := Z1 P h
    have n : ‖c.ϖ / z‖ = ‖c.ϖ‖ := by rw [norm_div, a, div_one]
    obtain ⟨e, x, -, y, y'⟩ := E' (c.ϖ / z) ⟨n.ge, n.trans_le w1.le, (norm_aeval_eq_one_iff_coeff_zero _ (n.trans_lt w1)).2 ((norm_intCast_le_one_and_eq_one _).2 (c.un.2 w0))⟩
    exact ⟨e, x, by rwa [y, n], by rwa [y', div_div_cancel₀ w0]⟩
  · refine ⟨U, k, prime_and_isPrincipalIdealRing_quotient H U T (by simp [tu]) (dvd_of_mul_left_dvd πp) (right_ne_zero_of_mul π0) fun P h => ?_⟩
    obtain ⟨z, m, a, b⟩ := Z1 P h
    obtain ⟨e, x, -, rfl, y⟩ := E' z m
    exact ⟨e, x, by rwa [y, norm_div, a, div_one], b⟩
end ProPGrothendieck.SenTheoryCharts
