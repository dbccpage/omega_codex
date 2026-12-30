import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.CauchyArtinReesTrace
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.GaussNorms
noncomputable section
namespace ArtinSoluble.L.Multivectors.Germ.ArtinReesTrace
open Function Filter D.BoundaryPointRing IsUltrametricDist
variable {p r : ℕ} [Fact p.Prime] {W Λ U κ : Type} [CommRing W] [IsDomain W] [IsPrincipalIdealRing W] [CommRing Λ] [IsDomain Λ]
  [NormedField U] [IsAlgClosed U] [IsUltrametricDist U] [CharZero U] [CompleteSpace U] [NormedAlgebra (PadicAlgCl p) U]
  {i : W →+* U} (inj : Injective i) (le : ∀ w, ‖i w‖ ≤ 1)
include inj le

open P P.Disc in
theorem coeff_le [Fintype κ] (c : κ → U) (f : κ → MvPowerSeries (Fin r) W) {s : MvPowerSeries (Fin r) W} (s0 : s ≠ 0) {M : ℝ}
    (h : ∀ y : MvPowerSeries (Fin r) W →+* U, (∀ a, ‖y a‖ ≤ 1) → (∀ w, y (.C w) = i w) → (∀ j, ∃ n : ℕ, y (1 + .X j) ^ p ^ n = 1) → y s ≠ 0 →
      ‖∑ k, c k * y (f k)‖ ≤ M) (m) : ‖∑ k, c k * i ((f k).coeff m)‖ ≤ M := by
  obtain ⟨z⟩ := Disc.nonempty_roots (p := p)
  have st := isSteep_xi z (Fin.val_injective (n := r))
  obtain ⟨t, c, lc, rfl⟩ : ∃ (t : U) (c' : κ → U), (∀ k, ‖c' k‖ ≤ 1) ∧ c = fun k => t * c' k := by
    obtain ⟨k, h⟩ := Finite.exists_max fun k => ‖Option.elim' 1 c k‖
    exact ⟨_, (c · / Option.elim' 1 c k), fun j => by rw [norm_div]; exact div_le_one_of_le₀ (h (some j)) (norm_nonneg _),
      funext fun j => (mul_div_cancel₀ _ (norm_pos_iff.1 (lt_of_lt_of_le (by simp) (h none)))).symm⟩
  simp only [mul_assoc, ← Finset.mul_sum, norm_mul] at h ⊢
  let O := (NormedField.valuation (K := U)).integer
  obtain ⟨o, mx, lim⟩ := st.tendsto_ev (MvPolynomial.eval₂Hom i c) (fun a => MvPolynomial.eval₂_mem (s := O) (fun _ _ => le _) lc)
    (a := ∑ k, c k • (f k).map i) fun m => ⟨∑ k, .X k * .C ((f k).coeff m), by simp⟩
  obtain ⟨o', mx', lim'⟩ := st.tendsto_map i le s
  obtain ⟨n, n0⟩ := (s.ne_zero_iff_exists_coeff_ne_zero).1 s0
  refine (mul_le_mul_of_nonneg_left (le_trans (by simp) (mx m)) (norm_nonneg t)).trans (le_of_tendsto (lim.const_mul _) ?_)
  filter_upwards [lim'.eventually_const_lt ((norm_pos_iff.2 ((map_ne_zero_iff i inj).2 n0)).trans_le (mx' n))] with N pos
  have root := coord_xi z (Fin.val (n := r)) N
  generalize xi z (Fin.val (n := r)) N = ξ at *
  have bd : ∀ a : MvPowerSeries (Fin r) W, Bdd (a.map i) := fun a => ⟨1, fun _ => le _⟩
  have cs : ∀ u : U, ev (.C u) ξ = u := fun u => (ev_monomial 0 u ξ).trans (by simp [mon])
  obtain ⟨y, e⟩ : ∃ y : MvPowerSeries (Fin r) W →+* U, ∀ a, y a = ev (a.map i) ξ :=
    ⟨.mk' ⟨⟨fun a => ev (a.map i) ξ, by simpa using cs 1⟩, fun a b => by simpa using mul_ev (bd a) (bd b) ξ⟩ fun a b => by simpa using add_ev (bd a) (bd b) ξ, fun _ => rfl⟩
  rw [ev_sum _ (a := fun k => c k • (f k).map i) fun k => ⟨1 * 1, fun m => norm_mul_le_of_le (lc k) (le _)⟩]
  simp only [ev_smul, ← e] at pos ⊢
  refine h y (fun a => e a ▸ norm_ev_le (fun _ => le _) ξ) (by simp [e, cs]) (fun j => ⟨N * (j + 1) + 1, ?_⟩) (norm_pos_iff.1 pos)
  rw [map_add, map_one, e, MvPowerSeries.map_X, MvPowerSeries.X_def, ev_monomial]
  simp [mon, Finsupp.single_apply, root, ← map_pow (algebraMap _ U) _ (p ^ _), (isPrimitiveRoot_ζ z _).pow_eq_one]

variable {wt : MvPowerSeries (Fin r) W →+* Λ} {P : Set (Λ →+* U)} (fin : wt.Finite) (wi : Injective wt)
  (fib : ∃ h : Λ, h ≠ 0 ∧ ∀ x : Λ →+* U, (∀ w, x (wt (.C w)) = i w) → (∀ i, ∃ n : ℕ, x (wt (1 + .X i)) ^ p ^ n = 1) → x h ≠ 0 → x ∈ P)
include fin wi fib

theorem exists_forms (I : Ideal (MvPowerSeries (Fin r) W)) : ∃ (n c : ℕ) (τ : Fin n → Λ →+ MvPowerSeries (Fin r) W), (∀ j s a, τ j (wt s * a) = s * τ j a) ∧
    (∀ k a, (∀ j, τ j a ∈ I ^ (k + c)) → a ∈ (I ^ k).map wt) ∧
    ∀ (g : Λ →₀ U) (M : ℝ), (∀ x ∈ P, ‖g.sum fun a c => c * x a‖ ≤ M) → ∀ j m, ‖g.sum fun a c => c * i ((τ j a).coeff m)‖ ≤ M := by
  algebraize [wt]
  have := (faithfulSMul_iff_algebraMap_injective _ Λ).2 wi
  have : IsDomain (MvPowerSeries (Fin r) W) := wi.isDomain
  have := (i.comp (MvPowerSeries.constantCoeff (σ := Fin r))).charZero
  obtain ⟨τ, d, ι, _, τ1, H⟩ := exists_trace (MvPowerSeries (Fin r) W) Λ U
  obtain ⟨n, c, b, test⟩ := exists_test τ τ1 I
  obtain ⟨h, h0, fib⟩ := fib
  obtain ⟨s, s0, dv⟩ := (IsIntegral.of_finite (MvPowerSeries (Fin r) W) h).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h0)
  refine ⟨n, c, fun j => (τ ∘ₗ .mulRight _ (b j)).toAddMonoidHom, fun j => (τ ∘ₗ .mulRight _ (b j)).map_smul, test, fun g M bd j m => ?_⟩
  simp only [Finsupp.sum, ← g.support.sum_coe_sort] at bd ⊢
  refine coeff_le (p := p) inj le _ (fun a : g.support => τ (a * b j)) (mul_ne_zero s0 τ1) (fun y ly cs rt ne => ?_) m
  obtain ⟨x, ex, tr⟩ := H y
  rw [map_mul, mul_ne_zero_iff, tr] at ne
  have lx : ∀ k a, ‖x k a‖ ≤ 1 := fun k a => (Valuation.integer.integers (NormedField.valuation (K := U))).mem_of_integral (x := x k a)
    (IsIntegral.map_of_comp_eq (y.codRestrict (NormedField.valuation (K := U)).integer ly) (x k) (RingHom.ext fun a => (ex k a).symm) (.of_finite _ a))
  rw [show ∑ a : g.support, g a * y (τ (a * b j)) = ∑ k, y d * x k (b j) * ∑ a : g.support, g a * x k a by
    simp only [tr, Finset.mul_sum, map_mul]; rw [Finset.sum_comm]; congr! 2; ring]
  obtain ⟨k, -, l⟩ := exists_norm_finsetSum_le_of_nonempty (Finset.nonempty_of_sum_ne_zero (right_ne_zero_of_mul ne.2)) fun k => y d * x k (b j) * ∑ a : g.support, g a * x k a
  refine l.trans ((norm_mul_le_of_le (norm_mul_le_of_le (ly d) (lx k _)) (bd _ (fib (x k) (fun w => (ex k _).trans (cs w)) (fun j => ?_) ?_))).trans (by simp))
  · rw [show x k (wt _) = _ from ex k _]; exact rt j
  · exact ne_zero_of_dvd_ne_zero (by rw [ex]; exact ne.1) (map_dvd (x k) dv)

theorem sharp (dv : ∀ a b, ‖i b‖ ≤ ‖i a‖ → a ∣ b) : ∃ c : ℕ, ∀ (k : ℕ) (a : Λ), (∀ x ∈ P, ‖x a‖ ≤ ‖(p : U)‖ ^ (k + c)) → (p : Λ) ^ k ∣ a := by
  obtain ⟨n, c, τ, -, test, bd⟩ := exists_forms inj le fin wi fib (.span {↑p})
  simp only [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, map_pow, map_natCast] at test
  refine ⟨c, fun k a h => test k a fun j => ?_⟩
  obtain ⟨f, e⟩ : ∃ f : MvPowerSeries (Fin r) W, ∀ m, (τ j a).coeff m = p ^ (k + c) * f.coeff m :=
    Classical.skolem.1 fun m => dv (p ^ (k + c)) ((τ j a).coeff m) (by simpa using bd (.single a 1) _ (by simpa using h) j m)
  exact ⟨f, MvPowerSeries.ext fun m => by rw [e, ← MvPowerSeries.coeff_C_mul, map_pow, map_natCast]⟩

theorem cauchy {A : Type} [NormedCommRing A] [NormedAlgebra U A] (ι : Λ →+* A) (lin : ∀ w, ι (wt (.C w)) = algebraMap _ A (i w)) (nil : ∀ i, IsNilpotent (ι (wt (.X i)))) :
    ∃ K : ℝ, ∀ (g : Λ →₀ U) (M : ℝ), (∀ x ∈ P, ‖g.sum fun a c => c * x a‖ ≤ M) → ‖g.sum fun a c => c • ι a‖ ≤ K * M := by
  obtain ⟨n, c, τ, sm, test, bd⟩ := exists_forms inj le fin wi fib (RingHom.ker (ι.comp wt))
  obtain ⟨s, hs⟩ := exists_jet (RingHom.ker (ι.comp wt) ^ (1 + c)) fun j => by
    rw [Ideal.radical_pow _ (by omega)]; exact (nil j).imp fun _ h => by simpa
  let _ := Module.compHom Λ (wt.comp MvPowerSeries.C)
  obtain ⟨α, e⟩ : ∃ α : Fin n × s → A, ∀ a, ι a = ∑ j : Fin n × s, i ((τ j.1 a).coeff j.2.1) • α j :=
    exists_comb (M := Λ) inj (fun j : Fin n × s => ⟨⟨fun a => (τ j.1 a).coeff j.2.1, by simp⟩, fun w a => (congrArg _ (sm j.1 _ a)).trans (MvPowerSeries.coeff_C_mul ..)⟩)
      ⟨⟨ι, ι.map_add⟩, fun w a => (ι.map_mul (wt (.C w)) a).trans (by rw [lin, ← Algebra.smul_def])⟩
      fun a z => (Ideal.map_le_iff_le_comap (K := RingHom.ker ι)).2 (pow_one _).le (test 1 a fun j => hs _ fun m k => z (j, ⟨m, k⟩))
  refine ⟨∑ j, ‖α j‖, fun g M h => ?_⟩
  simp only [e, Finsupp.sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [← Finset.sum_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (bd g M h _ _) (norm_nonneg _)

end ArtinSoluble.L.Multivectors.Germ.ArtinReesTrace
