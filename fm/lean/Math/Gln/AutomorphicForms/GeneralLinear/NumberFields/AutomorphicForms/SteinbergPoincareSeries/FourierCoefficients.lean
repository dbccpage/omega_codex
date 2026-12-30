import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.CosetsAndBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}
namespace PoincareSeriesCoefficients


variable {p l : ℕ} {Ω C : Set (G k m)} {A : G k m → ℂ} {γ δ : GL (Fin m) k}

theorem commute_rational_scalarMatrix (c : kˣ) (g : G k m) : Commute (rat (blockScalarDiagonal m c)) g := by
  have : (rat (blockScalarDiagonal m c) : G k m) = blockScalarDiagonal m (Units.map (algebraMap k (Ad k)).toMonoidHom c) := by
    ext a b : 2; simp [rat, Base.scalarMatrix_val₃, one_apply, apply_ite (algebraMap k (Ad k))]
  exact this ▸ Base.scalarMatrix_commute₃ _ g

theorem scalar_unique_of_partialMirabolic {c d : kˣ} (hp : p < m) (hl : l < m) (h : IsUnipotentFromRow p (blockScalarDiagonal m c * γ)) (h' : IsUnipotentFromRow l (blockScalarDiagonal m d * γ)) : c = d := by
  let i : Fin m := ⟨m - 1, by omega⟩
  have e := h i i (by simp [i]; omega) le_rfl
  have e' := h' i i (by simp [i]; omega) le_rfl
  simp only [Units.val_mul, Base.scalarMatrix_val₃, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul, ite_true] at e e'
  exact Units.ext (by linear_combination (-c.val) * e' + d.val * e)

theorem avg_term (h : Depth p Ω A) (hp : p ≤ l) (hl : l + 1 < m) (γ) (g) :
    avg (fun x : Fin (l + 1) → Ad k => term (l + 1) A γ (RankinSelbergDefinitions.col (l + 1) x * g) * conj (psi (algebraMap k _ 1 * lastEntry x))) = term l A γ g := by
  by_cases hγ : MemScalarMulPartialMirabolic (l + 1) γ
  swap
  · simp [term, hγ, mt (memScalarMulPartialMirabolic_mono l.le_succ) hγ, avg]
  obtain ⟨c, hc⟩ := id hγ
  have M := reductionTheory_matrix_holds k m
  have N := reductionTheory_matrix_holds (Ad k) m
  have T := M.map _ (algebraMap k (Ad k))
  obtain ⟨y, a, hy, e⟩ := (M.qz _ hl.le _).1 hc
  have e1 : rat γ = (rat (blockScalarDiagonal m c))⁻¹ * (rat y * up hl.le (rat a)) := by
    rw [eq_inv_mul_iff_mul_eq, ← map_mul, e, map_mul]; congr 1; exact T.2.1 _ _ _
  have qy : IsUnipotentFromRow l y := partialMirabolic_mono l.zero_le ((M.z0 y).1.1 hy.1)
  have e2 (x) : A (rat γ * (RankinSelbergDefinitions.col (l + 1) x * g)) * conj (psi (algebraMap k _ 1 * lastEntry x)) =
      Proofs₂.AdelicFourierSeries.ch (lastRow₄ a + -lastRow₄ 1) x * A (rat γ * g) := by
    have Z := N.nor p (l + 1) (rat y)⁻¹ _ (by omega) ((N.qs p).2.2 _ ((T.2.2.2 y).2.2.1 p (partialMirabolic_mono p.zero_le ((M.z0 y).1.1 hy.1))))
      (N.col (l + 1) ((rat a).val *ᵥ x) 0).1
    have : rat γ * (RankinSelbergDefinitions.col (l + 1) x * g) = (rat y)⁻¹⁻¹ * RankinSelbergDefinitions.col (l + 1) ((rat a).val *ᵥ x) * (rat y)⁻¹ * (rat γ * g) := by
      rw [← mul_assoc (rat γ), ← mul_assoc _ (rat γ), e1, ← mul_assoc _ (rat (blockScalarDiagonal m c))⁻¹, ← (commute_rational_scalarMatrix c _).inv_left.eq]
      refine congrArg (· * g) ?_
      simp only [mul_assoc, inv_inv, inv_mul_cancel_left, (N.cj _ hl.le (rat a) x).1]
    have X := Proofs₂.AdelicFourierSeries.chr (k := k) (ι := Fin (l + 1)) adelic_analysis_additive_character
    have L (b : GL (Fin (l + 1)) k) : psi (lastEntry ((rat b).val *ᵥ x)) = Proofs₂.AdelicFourierSeries.ch (lastRow₄ b) x := by
      rw [(N.cj _ hl.le (rat b) x).2, rat, (((reductionTheory_matrix_holds k (l + 1)).map _ (algebraMap k (Ad k))).2.2.2 b).1]; rfl
    rw [this, h.2.2.2.1 _ _ (partialUnipotent_anti (by omega) Z.1), Z.2 (by omega), (N.col (l + 1) _ 0).2.2, ite_eq_left ⟨by omega, hl⟩, L, X.add, ← X.cj, ← L 1]
    simp [mul_right_comm]
  have e3 : MemScalarMulPartialMirabolic l γ ↔ lastRow₄ a + -lastRow₄ 1 = 0 := by
    rw [add_neg_eq_zero, ← ((reductionTheory_matrix_holds k (l + 1)).z0 a).2.2.2.2.2.1 l.succ_pos, ← (M.up _ hl.le a).2.1 _ (by omega)]
    refine ⟨fun ⟨d, hd⟩ => ?_, fun q => ⟨c, e ▸ (M.qs l).2.1 _ _ qy q⟩⟩
    obtain rfl := scalar_unique_of_partialMirabolic hl (by omega) hc hd
    simpa [e] using (M.qs l).2.1 _ _ ((M.qs l).2.2 _ qy) hd
  simp only [term, hγ, ite_true, e2, e3]
  rw [avg, integral_mul_const]
  split_ifs with z
  · rw [z]; exact (congrArg (· * _) (Proofs₂.AdelicFourierSeries.avg_one adelic_analysis_additive_character (adelicAnalysis_average_holds k _))).trans (one_mul _)
  · exact (congrArg (· * _) (Proofs₂.AdelicFourierSeries.average_rationalCharacter_eq_zero adelic_analysis_basis_statement adelic_analysis_additive_character (adelicAnalysis_average_holds k _) _ z)).trans (zero_mul _)

theorem step_ser (h : Depth p Ω A) (hp : p ≤ l) (hl : l + 1 < m) : step 1 (l + 1) (ser p (l + 1) A) = ser p l A := by
  funext g
  obtain ⟨-, mD, ⟨R, hR⟩, -⟩ := adelic_analysis_strong_approximation k
  have hC := (((isCompact_univ_pi fun _ : Fin (l + 1) => adelic_analysis_box_statement k R).image ((reduction_theory_aux_five k m (l + 1)).1.mul_const g)).insert g)
  obtain ⟨T, e⟩ := ser_eq h hC
  rw [e T subset_rfl l g (.inl rfl), ← Finset.sum_congr rfl fun c _ => avg_term h hp hl c.out g]
  unfold step avg
  rw [← integral_finsetSum _ fun c _ => Proofs₂.FourierCoefficientOneStep.int_x adelic_analysis_additive_character adelicAnalysis_average_holds 1 _ _ (term_cont h.1) g]
  refine setIntegral_congr_fun (.univ_pi fun _ => mD) fun x hx => ?_
  rw [e T subset_rfl _ _ (.inr ⟨x, fun i _ => hR (hx i trivial), rfl⟩), Finset.sum_mul]

theorem co_ser (h : Depth p Ω A) (hp : p ≤ l) (hl : l < m) : co 1 l (ser p (m - 1) A) = ser p l A := by
  have (j : ℕ) (hj : j + p < m) : coF 1 (ser p (m - 1) A) j = ser p (m - 1 - j) A := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [coF, ih (by omega), show m - 1 - j = m - 1 - (j + 1) + 1 by omega]
      exact step_ser h (by omega) (by omega)
  rw [co, this _ (by omega)]; congr 1; omega

theorem depth_cv_and_ser_cv_comm {X : Type} [MeasurableSpace X] {ν : Measure X} {κ : X → ℂ} {j : X → G k m} (h : Depth p Ω A) (hκ : Integrable κ ν) (hj : Measurable j)
    (hC : IsCompact C) (hs : ∀ x, κ x ≠ 0 → j x ∈ C) : Depth p (Ω * C⁻¹) (cv ν κ j A) ∧ ∀ l, ser p l (cv ν κ j A) = cv ν κ j (ser p l A) := by
  have D : Depth p (Ω * C⁻¹) (cv ν κ j A) := by
    refine ⟨(Cv.bc hκ hj (bc h)).1, fun γ g e => by simp only [cv, mul_assoc, h.2.1 _ _ e], h.2.2.1.mul hC.inv, fun y g e => ?_, fun g e => ?_⟩
    · simp only [cv, mul_assoc, h.2.2.2.1 _ _ e, ← integral_const_mul, mul_left_comm]
    · obtain ⟨x, hx⟩ := exists_ne_zero_of_integral_ne_zero e
      obtain ⟨γ, hγ, e⟩ := h.2.2.2.2 _ (right_ne_zero_of_mul hx)
      exact ⟨γ, hγ, _, e, _, Set.inv_mem_inv.2 (hs x (left_ne_zero_of_mul hx)), by simp [mul_assoc]⟩
  refine ⟨D, fun l => funext fun g => ?_⟩
  obtain ⟨T, e⟩ := ser_eq h (hC.image (continuous_const_mul g))
  obtain ⟨T', e'⟩ := ser_eq D (isCompact_singleton (x := g))
  have t (γ) : term l (cv ν κ j A) γ g = ∫ x, κ x * term l A γ (g * j x) ∂ν := by unfold term; split_ifs <;> simp [cv, mul_assoc]
  rw [e' (T ∪ T') Finset.subset_union_right l g rfl, cv]
  simp only [t]
  rw [← integral_finsetSum _ fun c _ => ?_]
  · congr 1; funext x
    by_cases z : κ x = 0
    · simp [z]
    · rw [e (T ∪ T') Finset.subset_union_left l _ ⟨_, hs x z, rfl⟩, Finset.mul_sum]
  · unfold term; split_ifs
    · simpa only [mul_assoc] using Cv.int_mul hκ hj (bc h) (rat c.out * g)
    · simp

end PoincareSeriesCoefficients
open PoincareSeriesCoefficients in
theorem s_ser (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_ser k where
  fin _ _ _ _ _ h hC := fin h hC
  bound _ := bound
  inv m p _ A h := ⟨bc h, ⟨boundedContinuous_poincareSeries h, fun γ g => by
      have : ser p m A = ser p (max p m) A := by
        funext g; simp only [ser, memScalarMulPartialMirabolic_top, memScalarMulPartialMirabolic_mono (le_max_right p m) memScalarMulPartialMirabolic_top]
      rw [this]; exact ser_inv h.2.1 (le_max_left _ _) (memScalarMulPartialMirabolic_mono (le_max_right p m) memScalarMulPartialMirabolic_top) g⟩,
    fun _ hl => ⟨boundedContinuous_poincareSeries h, fun _ g e => ser_inv h.2.1 hl e g, step_ser h hl, co_ser h hl⟩⟩
  cv _ _ _ _ _ _ _ _ _ _ := depth_cv_and_ser_cv_comm
  act _ _ _ _ μ h := by
    simp only [Cv.act_eq]
    exact depth_cv_and_ser_cv_comm h .of_finite measurable_subtype_coe μ.support.finite_toSet.isCompact fun x _ => x.2

end GeneralLinearForms.Steinberg
