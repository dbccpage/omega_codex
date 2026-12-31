import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.TateAlgebra.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CriticalValue.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.Values

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries Topology
variable {p : ℕ} [Fact p.Prime] {φ ψ : ℕ → ℂ_[p]} {z : ℂ_[p]} {r : ℝ} {F : ℂ_[p]⟦X⟧}
theorem t3_rc (ρ c : ℂ_[p]) : rescale ρ (C c) = C c := PowerSeries.ext fun n => by rw [coeff_rescale, coeff_C]; split_ifs with q <;> simp [q]
theorem rescale_C_mem_tateAlgebra (ρ c : ℂ_[p]) : rescale ρ (C c) ∈ TateSubalgebra p := by rw [t3_rc, ← algebraMap_eq]; exact (TateSubalgebra p).algebraMap_mem c
def convergentSeries₂ (p : ℕ) [Fact p.Prime] : Subalgebra ℚ_[p] ℂ_[p]⟦X⟧ where
  carrier := {F | ∀ᶠ ρ in 𝓝 0, rescale ρ F ∈ TateSubalgebra p}
  add_mem' a b := (a.and b).mono fun ρ h => by rw [map_add]; exact add_mem h.1 h.2
  mul_mem' a b := (a.and b).mono fun ρ h => by rw [map_mul]; exact mul_mem h.1 h.2
  algebraMap_mem' _ := .of_forall fun _ => by rw [PowerSeries.algebraMap_apply]; exact rescale_C_mem_tateAlgebra _ _
theorem eventually_rescale_mem_tateAlgebra_of_coeffNormBound {x : ℂ_[p]} {M ε : ℝ} (x0 : x ≠ 0) (h : HasCoeffNormBound (rescale x F) M) (e : 0 < ε) : ∀ᶠ ρ in 𝓝 0, rescale ρ F ∈ TateSubalgebra p ∧ ∀ j ≠ 0, ‖coeff j (rescale ρ F)‖ < ε := by
  have T : Tendsto (fun ρ : ℂ_[p] => ‖ρ / x‖) (𝓝 0) (𝓝 0) := by simpa using tendsto_norm_zero.div_const ‖x‖
  filter_upwards [T.eventually_lt_const one_pos, (T.mul_const M).eventually_lt_const (by simpa using e)] with ρ a b
  have k j : ‖coeff j (rescale ρ F)‖ ≤ ‖ρ / x‖ ^ j * M := by
    rw [← mul_div_cancel₀ ρ x0, ← rescale_rescale, coeff_rescale, norm_mul, norm_pow, mul_div_cancel₀ ρ x0]; exact mul_le_mul_of_nonneg_left (h j) (by positivity)
  exact ⟨squeeze_zero_norm k (zero_mul M ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) a).mul_const M), fun j n => (k j).trans_lt ((mul_le_mul_of_nonneg_right (pow_le_of_le_one (norm_nonneg _) a.le n) h.z).trans_lt b)⟩
theorem eventually_rescale_mem_tateAlgebra_of_convergent (h : F ∈ convergentSeries₂ p) {ε : ℝ} (e : 0 < ε) : ∀ᶠ ρ in 𝓝 0, rescale ρ F ∈ TateSubalgebra p ∧ ∀ j ≠ 0, ‖coeff j (rescale ρ F)‖ < ε := by
  obtain ⟨x, t, x0⟩ := ((Eventually.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ)) h).and self_mem_nhdsWithin).exists
  exact (exists_Nb_of_mem_Ta t).elim fun M m => eventually_rescale_mem_tateAlgebra_of_coeffNormBound x0 m.2 e
theorem t3_inv (h : F ∈ convergentSeries₂ p) (n : coeff 0 F ≠ 0) : F⁻¹ ∈ convergentSeries₂ p := (eventually_rescale_mem_tateAlgebra_of_convergent h (norm_pos_iff.2 n)).mono fun ρ ⟨t, k⟩ => by
  obtain ⟨n', δ, d, b⟩ := exists_Nb_lt_one_of_dominant_constant_coeff t (by simpa using k)
  have := mul_mem ((TateSubalgebra p).algebraMap_mem (coeff 0 (rescale ρ F))⁻¹) (mem_tateAlgebra_of_mul_eq_one (h := C (coeff 0 (rescale ρ F)) * rescale ρ F⁻¹) (mul_mem ((TateSubalgebra p).algebraMap_mem _) t) b d (by
    rw [algebraMap_eq, mul_mul_mul_comm, ← map_mul, ← map_mul, PowerSeries.inv_mul_cancel _ (by simpa using n), mul_inv_cancel₀ n']; simp))
  rwa [algebraMap_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ n', map_one, one_mul] at this
theorem derivCoeff_shift_mem_convergentSeries (h : CurvesOverTowers.Bd φ r) (hz : ‖z‖ ≤ r) (z0 : z ≠ 0) (i : ℕ) : (mk fun j => dv φ z (j + i)) ∈ convergentSeries₂ p := (eventually_rescale_mem_tateAlgebra_of_coeffNormBound z0 (F := mk fun j => dv φ z (j + i)) (M := ‖z ^ (i + 1)‖⁻¹) (fun j => by
  rw [coeff_rescale, coeff_mk, ← one_div, le_div_iff₀ (norm_pos_iff.2 (pow_ne_zero _ z0)), ← norm_mul, dv_eq_raK_mul_succ, show ∀ a b : ℂ_[p], z ^ j * (a * b) * z ^ (i + 1) = a * z ^ (j + i + 1) * b from fun _ _ => by ring, norm_mul, ← Nat.cast_add_one]
  exact mul_le_one₀ ((hasSum_taylorCoeff_mul_pow h hz hz).2 _) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)) one_pos).mono fun _ => And.left
theorem t3_ho {R : Type} [CommRing R] [Algebra ℚ_[p] R] {k n : ℕ} {P : MvPolynomial (Fin k) ℚ_[p]} (h : P.IsHomogeneous n) (c : R) (y : Fin k → R) : MvPolynomial.aeval (fun i => c * y i) P = c ^ n * MvPolynomial.aeval y P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d k => by simp only [MvPolynomial.aeval_monomial, h.degree_eq_sum_deg_support k, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
theorem t3_no (ne : ExponentNonzeroOnLine) (p2 : p ≠ 2) {ζ ζ'} (hζ : IsCompatibleRootsOfUnity₃ p ζ) (hζ' : IsCompatibleRootsOfUnity₃ p ζ') {k n : ℕ} {G G' : Fin k → ℂ_[p]⟦X⟧} (hG : ∀ i, G i ∈ convergentSeries₂ p) (hG' : ∀ i, G' i ∈ convergentSeries₂ p) {P : MvPolynomial (Fin k) ℚ_[p]} (ho : P.IsHomogeneous n)
    (lt : ‖MvPolynomial.aeval (coeff 0 ∘ G') P‖ < ‖MvPolynomial.aeval (coeff 0 ∘ G) P‖) {b} (b0 : coeff 0 (G b) ≠ 0) {B : Subgroup (padicAbsGaloisGroup p)} (wl : ∀ σ ∈ B, IsWildElement σ)
    (io : ∀ H : Subgroup (padicAbsGaloisGroup p), (∀ σ ∈ H, ∀ i, σ • (coeff 0 (G i) / coeff 0 (G b)) = coeff 0 (G i) / coeff 0 (G b)) → H.relIndex B = 0) {ρ ρ' : ℕ → ℂ_[p]} (T : Tendsto ρ atTop (𝓝 0)) (T' : Tendsto ρ' atTop (𝓝 0)) :
    ∀ᶠ m in atTop, ∀ (c π : ℂ_[p]) W W' N, c ≠ 0 → π ^ (p - 1) = -p → IsSumOfExpSquareSeries π W → IsSumOfExpSquareSeries π W' → W ≠ 0 → HasFewCyclicDegreePExtensions N →
      ¬ ∀ σ ∈ N, ∃ σ', ∀ j (ι : Fin (j + 1) → Fin k), KummerExponentsMatch ζ ζ' (σ, σ') (coeff j ((∏ t, C c * rescale (ρ m) (G (ι t))) * W)) (coeff j ((∏ t, C c * rescale (ρ' m) (G' (ι t))) * W')) := by
  classical
  obtain ⟨θ, l1, l2⟩ := exists_between lt
  have pm {G : Fin k → _} (h : ∀ i, G i ∈ convergentSeries₂ p) : MvPolynomial.aeval G P ∈ convergentSeries₂ p := Algebra.adjoin_le (Set.range_subset_iff.2 h) ((Algebra.adjoin_range_eq_range_aeval ℚ_[p] G).ge ⟨P, rfl⟩)
  have ev (c ρ : ℂ_[p]) (G : Fin k → ℂ_[p]⟦X⟧) j : ‖coeff j (MvPolynomial.aeval (fun i => C c * rescale ρ (G i)) P)‖ = ‖c‖ ^ n * ‖coeff j (rescale ρ (MvPolynomial.aeval G P))‖ := by
    rw [t3_ho ho, ← map_pow, coeff_C_mul, norm_mul, norm_pow]; congr 3
    exact (MvPolynomial.comp_aeval_apply G (⟨rescale ρ, fun _ => by rw [PowerSeries.algebraMap_apply]; exact t3_rc _ _⟩ : _ →ₐ[ℚ_[p]] _) P).symm
  have e0 (ρ : ℂ_[p]) (G : Fin k → ℂ_[p]⟦X⟧) : coeff 0 (rescale ρ (MvPolynomial.aeval G P)) = MvPolynomial.aeval (coeff 0 ∘ G) P := by
    rw [coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff]; exact MvPolynomial.comp_aeval_apply G (⟨constantCoeff, fun _ => by rw [PowerSeries.algebraMap_apply]; exact constantCoeff_C _⟩ : _ →ₐ[ℚ_[p]] ℂ_[p]) P
  filter_upwards [T.eventually (eventually_rescale_mem_tateAlgebra_of_convergent (pm hG) ((norm_nonneg _).trans_lt lt)), T.eventually (eventually_rescale_mem_tateAlgebra_of_convergent (hG b) (norm_pos_iff.2 b0)), T'.eventually (eventually_rescale_mem_tateAlgebra_of_convergent (pm hG') ((norm_nonneg _).trans_lt l1)), T.eventually (eventually_all.2 hG), T'.eventually (eventually_all.2 hG')]
    with m a1 a2 a3 a4 a5 c π W W' N c0 hπ w w' W0 sm H
  have ex : ∃ ν, coeff ν W ≠ 0 := not_forall.1 fun q => W0 (PowerSeries.ext q)
  have cp : 0 < ‖c‖ ^ n := by positivity
  obtain ⟨σ, s, v, hv, q⟩ := ne p p2 ζ N B k _ _ hζ sm wl io (mul_ne_zero (Nat.find_spec ex) (pow_ne_zero (Nat.find ex + 1) (show coeff 0 (C c * rescale (ρ m) (G b)) ≠ 0 by simpa [c0] using b0)))
  obtain ⟨σ', H⟩ := H σ s
  refine q (smallTowerLimit_holds p p2 ζ ζ' (σ, σ') k (fun i => C c * rescale (ρ m) (G i)) (fun i => C c * rescale (ρ' m) (G' i)) π W W' n P b _ (‖c‖ ^ n * θ) hζ hζ' hπ w w' (fun i => ⟨mul_mem ((TateSubalgebra p).algebraMap_mem c) (a4 i), mul_mem ((TateSubalgebra p).algebraMap_mem c) (a5 i)⟩) H ho
    (fun j n => ⟨by rw [ev, ev, e0]; exact mul_lt_mul_of_pos_left (a1.2 j n) cp, by simpa [c0, -coeff_zero_eq_constantCoeff] using a2.2 j n⟩) (by rw [ev, e0]; exact mul_lt_mul_of_pos_left l2 cp)
    (fun j => by rw [ev]; exact mul_le_mul_of_nonneg_left ((eq_or_ne j 0).elim (fun e => by rw [e, e0]; exact l1.le) fun e => (a3.2 j e).le) cp.le) (fun j l => not_not.1 (Nat.find_min ex l)) v ?_)
  simpa [mul_div_mul_left _ _ c0, -coeff_zero_eq_constantCoeff] using hv
theorem coeff_eq_coeff_prod_rescale_mul {ψ₁ ε : ℕ → ℂ_[p]} {z₁ c w ρ : ℂ_[p]} (n0 : c * w * ρ ≠ 0) (e : ∀ j, dv ψ z j = c * w * ρ * dv ψ₁ z₁ j) {j : ℕ} {φ φ₁ : Fin (j + 1) → ℕ → ℂ_[p]} (h : ∀ t, dv (φ₁ t) z₁ = dv (φ t) z) :
    rs ψ₁ z₁ (Fin.cons ε φ₁) = coeff j ((∏ t, C c * rescale ρ (C w * mk (dv (φ t) z) * (mk fun i => dv ψ z (i + 1))⁻¹)) * (C ρ * rescale ρ (mk (dv ε z₁)))) := by
  rw [rs, Fin.prod_univ_succ, show (mk fun i => dv ψ₁ z₁ (i + 1)) = (c * w * ρ)⁻¹ • mk fun i => dv ψ z (i + 1) from PowerSeries.ext fun i => by rw [map_smul, coeff_mk, coeff_mk, e, smul_eq_mul, inv_mul_cancel_left₀ n0], PowerSeries.smul_inv, inv_inv, smul_pow, mul_smul_comm, map_smul,
    show _ * (C ρ * _) = C ((c * w) ^ (j + 1) * ρ) * rescale ρ (mk (dv ε z₁) * (∏ t, mk (dv (φ t) z)) * (mk fun i => dv ψ z (i + 1))⁻¹ ^ (j + 1)) by simp only [map_mul, map_pow, map_prod, t3_rc, Finset.prod_mul_distrib, Fin.prod_const]; ring, coeff_C_mul, coeff_rescale]
  simp only [Fin.cons_zero, Fin.cons_succ, h, smul_eq_mul]; ring
theorem isSumOfExpSquareSeries_C_mul {π : ℂ_[p]} (h : IsSumOfExpSquareSeries π F) (c : ℂ_[p]) : IsSumOfExpSquareSeries π (C c * F) := by
  obtain ⟨g, t, rfl⟩ := h
  exact ⟨fun i j => c * g i j, fun i => mul_zero c ▸ (t i).const_mul c, Finset.mul_sum .. |>.trans (Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]; congr 1; ext; simp)⟩
variable {X : ClosedCurveField p} {A : CurveWithCusps X} {d : SheetWithZero 2 X} {e b : X.Au → ℤ_[p]}
theorem t3_k (h : A.IsPadicClass p b) : ∀ k ∈ A.K, b k = 0 := fun k m => PadicInt.ext_of_toZModPow.1 fun n => (l1_op h n).elim fun H o => (o.2 k (Subgroup.mem_sInf.1 m H o.1)).trans (map_zero _).symm
theorem t3_z (p2 : p ≠ 2) (h : IsSimpleZeroOffCusps A e d) : IsFormSeriesOnSheet A e d d.φ ∧ ‖d.z‖ ≤ ‖d.ρ‖ ∧ d.z ≠ 0 ∧ dv d.φ d.z 1 ≠ 0 ∧ ∀ b, A.IsPadicClass p b → ∃ φ, IsFormSeriesOnSheet A b d φ := by
  obtain ⟨η, z⟩ := (kummerExponentsExist_holds p p2 2).1
  obtain ⟨-, -, a, -, n, s⟩ := h.1 η z
  rw [h.2.1] at a s
  refine ⟨a, n, s.1, fun e => s.2.2 (by simpa [show ser (th d.φ) d.z = 0 by simpa using s.2.1, e] using series_theta_theta_sub_eq_sq_mul_derivCoeff a.1 n), fun b k => ?_⟩
  obtain ⟨c, φ, l⟩ := h.2.2.2.2.2 b k
  obtain rfl := (l1_z X.ep l.2).1.2 (fun s j q => t3_k k s (Subgroup.mem_sInf.2 fun H o => o.2.2 _ a.2.1.2.2.2.1.2.1.1.1 h.2.2.2.1 s j q))
  exact ⟨φ, l⟩
theorem derivCoeff_formSeries_sum_smul (p2 : p ≠ 2) (h : IsSimpleZeroOffCusps A e d) {k : ℕ} {b : Fin k → X.Au → ℤ_[p]} {φ : Fin k → ℕ → ℂ_[p]} (l : ∀ i, IsFormSeriesOnSheet A (b i) d (φ i)) (a : Fin k → ℤ_[p]) (m : IsFormSeriesOnSheet A (∑ i, a i • b i) d ψ) (j : ℕ) : dv ψ d.z j = ∑ i, zC p (a i) * dv (φ i) d.z j := by
  obtain ⟨o, n, z0, -⟩ := t3_z p2 h
  have : IsFormSeriesOnSheet A (∑ i, a i • b i) d (∑ i, zC p (a i) • φ i) := Finset.cons_induction (by simpa [IsFormSeriesOnSheet] using l2_add p2 o o (-1)) (fun i s _ k => by simpa [IsFormSeriesOnSheet, add_comm, -Finset.cons_eq_insert] using l2_add p2 k (l i) (a i)) Finset.univ
  simpa [(localForm_unique p2 m this).2, coe_padicInt_smul_eq_mul] using congrArg (coeff j) (coeffBound_sum_and_derivCoeff_sum (fun i => (l i).1) n ((norm_pos_iff.2 z0).trans_le n) a).2
end ProPGrothendieck.CurvesOverTowers
