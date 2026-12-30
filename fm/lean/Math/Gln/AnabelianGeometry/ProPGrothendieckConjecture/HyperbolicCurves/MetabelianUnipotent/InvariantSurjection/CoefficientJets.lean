import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.CornerJets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.RowCoefficients

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {Z : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {l : Y.Q → ℂ_[p]} {d : Y.Q → ℂ_[p]⟦X⟧}
theorem firstOrderCocycle_of_isFormalCocycle (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (fd : IsFormalCocycle l d) : IsFirstOrderDeformation₂ 1 l (fun y => coeff 0 (d y)) fun y => coeff 1 (d y) := ⟨cocycle_lowest_coeff_of_mem_formalCocycleModule fd 0 fun _ o => (Nat.not_lt_zero _ o).elim, hl, fd.1 1, fun u v => by
      simp [fd.2, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_expSeries₂, -coeff_zero_eq_constantCoeff]; ring⟩
variable (S : NodalCurveWithGroup p Y.Q Y.g) {h r : ℕ} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf ⊤ x) {A : Cu Z Y.Q} (i : Ix h) (e : Fin r → Ix h) (hl : IsBoundedHom ⊤ l) {V : A.P}
include S hx hl
theorem row_coeff_zero_and_coeff_one {g v a b} (rw : A.IsRowAtPoint x i e l V g) (fd : IsFormalCocycle l d) (hb : a • d ∘ x = ∑ k, v k • kv i (e k) (ex ∘ l ∘ x - 1) + b • (ex ∘ l ∘ x - 1)) :
    ∃ E, g ⬝ᵥ v + b * A.bz 1 l V • X = a * E ∧ coeff 0 E = A.bz 1 (fun y => coeff 0 (d y)) V ∧ coeff 1 E = A.co 1 l (fun y => coeff 0 (d y)) (fun y => coeff 1 (d y)) V := by
  have ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q) := characteristic_top_surfaceGroup
  have p1 := rw_p1 (p := p)
  have p0 := zero_lt_one.trans p1
  have q1 : ((p : ℝ) ^ 12)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ p1.le)
  obtain ⟨w, w0, hw⟩ := NormedField.exists_norm_lt ℂ_[p] (r := ((p : ℝ) ^ 12)⁻¹ / p) (by positivity)
  replace w0 := norm_pos_iff.1 w0
  have w1 : ‖w‖ < (p : ℝ)⁻¹ := hw.trans_le (by rw [← one_div (p : ℝ)]; gcongr)
  obtain ⟨μ, eμ⟩ : ∃ μ : Y.Q → ℂ_[p], ∀ u, μ u = l u * w := ⟨_, fun _ => rfl⟩
  have hm : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 μ := by convert twistedCocycle_smul_add hl.1 (twistedCocycle_zero hl.1) w using 1; funext u; simp [eμ, mul_comm]
  have nm : ∀ u, ‖μ u‖ * p ≤ ((p : ℝ) ^ 12)⁻¹ := fun u => (le_div_iff₀ p0).1 (by rw [eμ, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hl.2 u trivial)).trans hw.le)
  have re : ∀ u, rescale w (ex (l u)) = ex (μ u) := fun u => by rw [ex, rescale_rescale, eμ, ex]
  let ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨1, dp_z0 hl.1, fun u o => (o trivial).elim⟩
  have pt : ∀ y : ℂ_[p], ‖y‖ < 1 → ‖w * y‖ < (p : ℝ)⁻¹ ∧ ∃ ψ : CharacterSpace₂ p ⊤, (∀ u ∈ (⊤ : Subgroup Y.Q), ψ.1 u = ζ.1 u * exp (w * y * l u)) ∧ (fun u => exp (y * μ u)) = ψ.1 := fun y o => by
    have : ‖w * y‖ < (p : ℝ)⁻¹ := ((norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) o.le)).trans_lt w1
    exact ⟨this, (k2_pt Y.odd hl ζ this).imp fun ψ k => ⟨k, funext fun u => ((k u trivial).trans ((one_mul _).trans (congrArg exp (by rw [eμ]; ring)))).symm⟩⟩
  choose c F cb c1 cv using fun j => exists_koszul_cocycle_family characterDiscOfFreeGroup_holds S hx ch i j hm (fun u => (nm u).trans q1) ζ
  simp only [ζ, Pi.one_apply, one_smul, one_mul] at F cv
  have be : ∀ u, Bd 1 1 (ex (μ u)) := fun u => series_bounded_expSeries Fact.out mp_norm_p zero_le_one (by simpa using (nm u).trans q1)
  have bd : ∀ u, Bd 1 1 (ex (μ u) - 1) := fun u => series_bounded_sub zero_le_one (be u) series_bounded_one
  have sb : ∀ u y, ‖y‖ < 1 → sv (ex (μ u) - 1) y = exp (y * μ u) - 1 := fun u y o => by rw [seriesValue_sub le_rfl (overconvergent_of_bound (be _) o) overconvergent_one, mp_one, mp_ex]
  have cz : ∀ j, c j ∈ formalCocycleModule μ := fun j => ⟨(F j).2.1.1, fun u v => ((F j).2.2.2.2 u v).2⟩
  have cx : ∀ j k, c j (x k) = rescale w (kv i j (ex ∘ l ∘ x - 1) k) := fun j k => by
    rw [show rescale w _ = (standardSymplecticMatrix₃ j k : ℂ_[p]) • (ex (μ (x i)) - 1) - (standardSymplecticMatrix₃ i k : ℂ_[p]) • (ex (μ (x j)) - 1) by
      simp only [(kv_eq_jv_smul_sub_and_norm_le_one i j k _).1, map_sub, ← re]; congr 1 <;> ext n <;> simp [coeff_rescale, coeff_one] <;> split_ifs <;> simp [*, mul_left_comm]]
    refine mp_ident (cb j _) (series_bounded_sub zero_le_one (bd_smul_le (kv_eq_jv_smul_sub_and_norm_le_one i j k 0).2 (bd _)) (bd_smul_le (kv_eq_jv_smul_sub_and_norm_le_one i i k 0).2 (bd _))) one_pos one_pos fun y o => ?_
    obtain ⟨-, ψ, -, t⟩ := pt y o
    rw [seriesValue_sub le_rfl (boundedBeyondRadius_smul _ (overconvergent_of_bound (bd _) o)) (boundedBeyondRadius_smul _ (overconvergent_of_bound (bd _) o)), mp_smul, mp_smul, sb _ _ o, sb _ _ o, show sv (c j (x k)) y = _ from congrFun (cv j y o) (x k),
      show kc _ x i _ j (x k) = _ from congrFun (kc_cocycle_and_comp_eq_kv characterDiscOfFreeGroup_holds S hx ch (t ▸ ψ.2.1) i j).2 k]
    simp [kv, mul_comm]
  have t1 : ∀ k, cornerJetSeries₂ A V μ (c (e k)) = rescale w (g k) := fun k => by
    obtain ⟨⟨M, m⟩, s⟩ := rw ζ k rfl
    refine cornerJetSeries_eq_of_bounded_family₂ A V nm (F _) (cb _) (N := M) (fun n => le_trans (by rw [coeff_rescale, norm_mul, norm_pow, one_pow, mul_one, mul_comm]; gcongr) (m n)) fun y o => ?_
    obtain ⟨o', ψ, s', t⟩ := pt y o
    rw [cv _ y o, t, mp_rescale, ← s _ ψ o' s']
  have t2 : cornerJetSeries₂ A V μ (ex ∘ μ - 1) = (w * A.bz 1 l V) • X ^ 1 := cornerJetSeries_eq_of_bounded_family₂ A V nm ⟨(F i).1, ⟨(exp_sub_one_mem_formalCocycleModule hm).1, 1, bd⟩, (F i).2.2.1, sub_eq_zero.2 (F i).2.2.1, fun u v => ⟨((F i).2.2.2.2 u v).1, (exp_sub_one_mem_formalCocycleModule hm).2 u v⟩⟩ bd (series_bounded_smul _ (coeff_bound_X_pow 1)) fun y o => by
    obtain ⟨o', ψ, s', t⟩ := pt y o
    rw [show (fun u => sv ((ex ∘ μ - 1) u) y) = ψ.1 - 1 from t ▸ funext fun u => sb u y o, t, ((koszulCocycleRows_holds p Y S ⊤ h x hx ch Z A i i).2.2.2 l hl).1 _ _ _ (isExponentialOnLine_and_eq_one Y.odd hl ζ o' (fun u _ => one_pow (p ^ 0)) ψ s').1,
      Pi.smul_apply, mp_smul, pow_one, mp_X, smul_eq_mul, mul_right_comm]
  replace t2 := t2.trans (show _ = rescale w (A.bz 1 l V • X) from PowerSeries.ext fun n => by rw [coeff_rescale]; simp [coeff_X]; split_ifs <;> simp [*])
  have dz : rescale w ∘ d ∈ formalCocycleModule μ := ⟨fun k => by simp only [Function.comp, coeff_rescale]; exact continuous_const.mul (fd.1 k), fun u v => by simp only [Function.comp, fd.2, map_add, map_mul, re]⟩
  let T : formalCocycleModule μ →ₗ[ℂ_[p]⟦X⟧] ℂ_[p]⟦X⟧ := ⟨⟨fun f => cornerJetSeries₂ A V μ f, fun f f' => o1_sum A V hm f.2 f'.2⟩, fun β f => o1_smul A V hm f.2 β⟩
  have U : ∀ f : formalCocycleModule μ, (∀ k, f.1 (x k) = 0) → f = 0 := fun f z => by
    have : ∀ n u, coeff n (f.1 u) = 0 := fun n => n.strong_induction_on fun n k u => twisted_cocycle_eqOn_of_comp_eq hx (cocycle_lowest_coeff_of_mem_formalCocycleModule f.2 n k) (dp_z0 hm) (funext fun j => by simp [z]) trivial
    exact Subtype.ext (funext fun u => PowerSeries.ext fun n => this n u)
  have k := congrArg T (sub_eq_zero.1 (U (rescale w a • ⟨_, dz⟩ - (∑ k, rescale w (v k) • ⟨_, cz (e k)⟩ + rescale w b • ⟨_, exp_sub_one_mem_formalCocycleModule hm⟩)) fun k => by
    simpa [cx, re, sub_eq_zero] using congrArg (rescale w) (congrFun hb k)))
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at k
  replace k : rescale w a * cornerJetSeries₂ A V μ (rescale w ∘ d) = ∑ k, rescale w (v k) * cornerJetSeries₂ A V μ (c (e k)) + rescale w b * cornerJetSeries₂ A V μ (ex ∘ μ - 1) := k
  refine ⟨rescale w⁻¹ (cornerJetSeries₂ A V μ (rescale w ∘ d)), ?_, ?_, ?_⟩
  · generalize A.bz 1 l V • (X : ℂ_[p]⟦X⟧) = γ at t2
    simpa [t1, t2, rescale_rescale, w0, dotProduct, mul_comm] using congrArg (rescale w⁻¹) k.symm
  · rw [coeff_rescale, cornerJetSeries₂, coeff_mk, jetField_zero_eq_form]
    simp only [mp_ex, zero_mul, exp_zero, pow_zero, one_mul]
    simp only [mp_at_zero, Function.comp, coeff_rescale, pow_zero, one_mul]
    rfl
  · have := congrFun (congrFun (representationField_intertwine A Y.odd V (o1_R hm dz 1) (isRep_upperTriangular_three (firstOrderCocycle_of_isFormalCocycle hl.1 fd)) !![0, w⁻¹, 0; 1, 0, 0; 0, 0, 1] fun u => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, affineMultiplicationMatrix, series_rd_at_zero_eq_coeff, coeff_expSeries₂, coeff_succ_mul_X, coeff_zero_mul_X, coeff_rescale, eμ, -coeff_zero_eq_constantCoeff] <;> field_simp) 0) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Cu.co, daT, cornerJetSeries₂, coeff_rescale, Cu.representationField] using this
variable (V) in
def valueRowAt (k : Fin r) : identityComponentFunctions₂ l := ⟨_, mem_identityComponentFunctions_of_isValueSeriesSum fun _ => isValueSeriesSum_bz_kc characterDiscOfFreeGroup_holds S hx characteristic_top_surfaceGroup hl A i (e k) V⟩
theorem valueRowAt_dotProduct_apply (v : Fin r → identityComponentFunctions₂ l) (q : identityComponentPoints₂ l) : (valueRowAt S hx i e hl V ⬝ᵥ v).1 q = A.bz q.1.2.1 (j3c x i e q.1.2 fun k => (v k).1 q) V := by
  rw [(coordinate_cocycle_spec S hx i e _ _).2.2, dotProduct, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm (G := ℂ_[p]) _ _
variable {pt : ℂ_[p] → identityComponentPoints₂ l} {γ : identityComponentFunctions₂ l →+* ℂ_[p]⟦X⟧} (hpt : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (pt z).1.1 = z ∧ ∀ u, (pt z).1.2.1 u = exp (z * l u)) (g2 : ∀ F, (γ F, F.1 ∘ pt) ∈ k2T p)
include hpt g2
theorem isRow_valueRowAt : A.IsRowAtPoint x i e l V fun k => γ (valueRowAt S hx i e hl V k) := fun o k o1 => ⟨(g2 _).1, fun z ψ y w => by
  obtain rfl : ψ = (pt z).1.2 := Subtype.ext (funext fun u => by rw [w u trivial, o1, (hpt z y).2, Pi.one_apply, one_mul])
  exact ((g2 (valueRowAt S hx i e hl V k)).2 z y).symm⟩
theorem coeff_valueRowAt_sub_jet_isLittleO (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises) {j : ℕ} (t : ∀ n ≤ j, isJetCoefficient V 1 l n 0) {v μ} (m : (v, μ) ∈ jetCoeffGraphOverRing S hx i e V j l) (n : ℕ) :
    (fun W => coeff n (γ (valueRowAt S hx i e hl W ⬝ᵥ v)) - coeff n (γ μ) * localParameterAt₂ V W ^ j) =o[j3F V] fun W => localParameterAt₂ V W ^ j := by
  have p1 := rw_p1 (p := p)
  obtain ⟨M, hM⟩ := (formValue_hom_isBigO_localParameterAt_pow (j := j + 1) hl jm fun n y => t n (by omega)).bound
  have o : ∀ z : {z : ℂ_[p] // ‖z‖ < (p : ℝ)⁻¹}, isIdentityComponentPoint 0 l (pt z).1.1 (pt z).1.2 := fun z =>
    ⟨by rw [(hpt z z.2).1, pow_zero]; exact z.2.le.trans (inv_le_one_of_one_le₀ p1.le), fun u _ => by rw [(hpt z z.2).1, (hpt z z.2).2]⟩
  choose K hK using fun k => bounded_of_mem_identityComponentFunctions hl (v k).2 0
  obtain ⟨L, U⟩ := exists_uniform_jetCoefficient (V := V) (j := j) (K := ∑ k, K k) (M := p ^ 0 * M) jl jm (fun z : {z : ℂ_[p] // ‖z‖ < (p : ℝ)⁻¹} => (coordinate_cocycle_spec (A := A) S hx i e (pt z).1.2 fun k => (v k).1 (pt z)).1) (fun z u => by
    rw [j3c, Fintype.linearCombination_apply, Finset.sum_apply]
    exact norm_sum_le_of_le _ fun k _ => (norm_mul_le_mul_of_le_of_le (hK k _ (o z)) (norm_kc_le_one characterDiscOfFreeGroup_holds S hx characteristic_top_surfaceGroup _ i _ trivial)).trans_eq (mul_one _)) (fun ε ε0 => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_lt (cocycle_continuous_and_map_mul hl.1).2.1.norm (continuous_const (y := ε))) (by simpa [dp_one hl.1] using ε0)
    refine ⟨N.toOpenSubgroup, fun z u m => ?_⟩
    rw [(hpt z z.2).2, (norm_exp_sub_one_and_norm_exp_le Y.odd (norm_mul_line_le_inv hl z.2 trivial)).1]
    exact norm_mul_le_of_le_one_of_le₃ (z.2.le.trans (inv_le_one_of_one_le₀ p1.le)) (le_of_lt (hN m))) (fun z => (m (pt z)).1) (hM.mono fun W w z => by
    rw [formValue_sub_one_eq_mul_on_identityComponent S hx i hl, mul_assoc, ← norm_pow]
    exact norm_mul_le_mul_of_le_of_le (o z).1 w)
  have L1 : ∀ z, L z = μ.1 (pt z) := fun z => isJetCoefficient_unique (isJetCoefficient_iff_eventually_norm_le.2 fun ε a => (U ε a).mono fun W w => w z) (m (pt z)).2
  obtain ⟨ρ, r0, r1⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  refine isLittleO_iff.2 fun ε a => (U (ε * ‖ρ‖ ^ n) (by positivity)).mono fun W w => ?_
  obtain ⟨⟨_, b⟩, c⟩ := sub_mem (g2 (valueRowAt S hx i e hl W ⬝ᵥ v)) (mul_mem (g2 μ) (C_mem_seriesOnDisc (localParameterAt₂ V W ^ j)))
  have := mp_max b r1 (fun z y => by
    have := w ⟨z, y.trans_lt r1⟩
    rw [L1, ← valueRowAt_dotProduct_apply S hx i e hl] at this
    exact (congrArg norm (c z (y.trans_lt r1))).trans_le this) n
  rw [mul_right_comm, mul_le_mul_iff_left₀ (by positivity)] at this
  simpa only [Prod.fst_sub, Prod.fst_mul, map_sub, coeff_mul_C] using this
end ProPGrothendieck.HyperbolicCurves
