import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.PeriodFunctional
set_option autoImplicit false
set_option linter.all false
open MeasureTheory Matrix Filter NumberField Metric
open scoped Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitInversionFormula
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G) {m n : ℕ}
local instance : BorelSpace Q.x.K := ⟨rfl⟩
local instance : BorelSpace Q.y.K := ⟨rfl⟩
def restrictedAddChar (ψ : AddChar Q.x.K Circle) : AddChar Q.y.K Circle := ψ.compAddMonoidHom Q.e.f.toAddMonoidHom
def wy (W : Q.x.G n → ℂ) (M : Matrix (Fin n) (Fin n) Q.y.K) : ℂ := LocalCorrespondence.ev W (M.map Q.e.f)
theorem superdiagonalSum_map (A : Matrix (Fin n) (Fin n) Q.y.K) :
    (∑ i, ∑ j, if i.val + 1 = j.val then (A.map Q.e.f) i j else 0) = Q.e.f (su A) := by
  simp only [su, map_sum, apply_ite Q.e.f, map_zero, Matrix.map_apply]
theorem Wk_wy_of_mem_whittakerModel {σ : LocalCorrespondence.Irr Q.x n} {ψ : AddChar Q.x.K Circle} {W : Q.x.G n → ℂ} (h : W ∈ σ.Wh ψ) :
    IsSmoothWhittakerOnMatrices (restrictedAddChar Q ψ) (wy Q W) := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := h
  have hdet : ∀ M : Matrix (Fin n) (Fin n) Q.y.K, (M.map Q.e.f).det = Q.e.f M.det := fun M => (RingHom.map_det _ M).symm
  refine ⟨fun A M hA => ?_, ?_⟩
  · have hu : (A.map Q.e.f).BlockTriangular id := fun i j hij => by
      rw [Matrix.map_apply, hA i j (le_of_lt hij), one_apply_ne (show i ≠ j from (ne_of_gt hij)), map_zero]
    have hu1 : ∀ i, (A.map Q.e.f) i i = 1 := fun i => by rw [Matrix.map_apply, hA i i le_rfl, one_apply_eq, map_one]
    have hdA : (A.map Q.e.f).det = 1 := by
      rw [det_of_isUpperTriangular hu, Finset.prod_eq_one fun i _ => hu1 i]
    have gA : (A.map Q.e.f).det ≠ 0 := by rw [hdA]; exact one_ne_zero
    show LocalCorrespondence.ev _ _ = _
    rw [Matrix.map_mul]
    simp only [wy, LocalCorrespondence.ev]
    by_cases hM : (M.map Q.e.f).det = 0
    · rw [dif_neg (by rw [det_mul, hM, mul_zero]; simp), dif_neg (by simp [hM]), mul_zero]
    · rw [dif_pos (by rw [det_mul, hdA, one_mul]; exact hM), dif_pos hM]
      have e : GeneralLinearGroup.mkOfDetNeZero (A.map Q.e.f * M.map Q.e.f) (by rw [det_mul, hdA, one_mul]; exact hM) =
          GeneralLinearGroup.mkOfDetNeZero _ gA * GeneralLinearGroup.mkOfDetNeZero _ hM := Units.ext rfl
      rw [e, map_mul, Module.End.mul_apply, hΛ _ hu hu1]
      show (ψ _ : ℂ) * _ = _
      rw [show (∑ i, ∑ j, if i.val + 1 = j.val then (GeneralLinearGroup.mkOfDetNeZero _ gA).val i j else 0) = Q.e.f (su A)
        from superdiagonalSum_map Q A]
      rfl
  · obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (σ.smooth a)
    have h1 : (1 : Q.x.G n) ∈ Units.embedProduct _ ⁻¹' O := by rw [hOe]; simp
    have hc1 : ContinuousAt (fun M : Matrix (Fin n) (Fin n) Q.y.K => M.map Q.e.f) 1 :=
      (continuous_id.matrix_map Q.e.cont).continuousAt
    have hone : (1 : Matrix (Fin n) (Fin n) Q.y.K).map Q.e.f = 1 := Matrix.map_one _ (map_zero _) (map_one _)
    have hc2 : ContinuousAt (fun M : Matrix (Fin n) (Fin n) Q.y.K => (M.map Q.e.f, MulOpposite.op (M.map Q.e.f)⁻¹)) 1 := by
      refine hc1.prodMk (MulOpposite.continuous_op.continuousAt.comp (ContinuousAt.comp ?_ hc1))
      rw [hone]
      refine continuousAt_matrix_inv _ ?_
      rw [det_one, Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero
    have hd : {M : Matrix (Fin n) (Fin n) Q.y.K | (M.map Q.e.f).det ≠ 0} ∈ 𝓝 1 := by
      refine (isOpen_ne_fun (Continuous.matrix_det (continuous_id.matrix_map Q.e.cont)) continuous_const).mem_nhds ?_
      show ((1 : Matrix (Fin n) (Fin n) Q.y.K).map Q.e.f).det ≠ 0
      rw [hone, det_one]; exact one_ne_zero
    have hO1 : O ∈ 𝓝 ((1 : Matrix (Fin n) (Fin n) Q.y.K).map Q.e.f, MulOpposite.op ((1 : Matrix (Fin n) (Fin n) Q.y.K).map Q.e.f)⁻¹) := by
      rw [hone, inv_one]; exact hO.mem_nhds h1
    refine ⟨_, inter_mem (hc2 hO1) hd, fun M k ⟨hk, hk'⟩ => ?_⟩
    set gk := GeneralLinearGroup.mkOfDetNeZero (k.map Q.e.f) hk'
    have hst : σ.π gk a = a := by
      have : gk ∈ Units.embedProduct _ ⁻¹' O := by
        show (gk.val, MulOpposite.op (gk⁻¹).val) ∈ O
        rw [Matrix.coe_units_inv]; exact hk
      rwa [hOe] at this
    show LocalCorrespondence.ev _ _ = _
    rw [Matrix.map_mul]
    simp only [wy, LocalCorrespondence.ev]
    by_cases hM : (M.map Q.e.f).det = 0
    · rw [dif_neg (by rw [det_mul, hM, zero_mul]; simp), dif_neg (by simp [hM])]
    · rw [dif_pos (by rw [det_mul]; exact mul_ne_zero hM hk'), dif_pos hM]
      rw [show GeneralLinearGroup.mkOfDetNeZero (M.map Q.e.f * k.map Q.e.f) (by rw [det_mul]; exact mul_ne_zero hM hk') =
        GeneralLinearGroup.mkOfDetNeZero _ hM * gk from Units.ext rfl, map_mul, Module.End.mul_apply, hst]
theorem ball_in {V : Set (Matrix (Fin n) (Fin n) Q.y.K)} (hV : V ∈ 𝓝 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M, (∀ i j, ‖M i j - (1 : Matrix (Fin n) (Fin n) Q.y.K) i j‖ < ε) → M ∈ V := by
  let one₀ : Fin n → Fin n → Q.y.K := fun i j => (1 : Matrix (Fin n) (Fin n) Q.y.K) i j
  obtain ⟨ε, ε0, h⟩ := (Metric.mem_nhds_iff (α := Fin n → Fin n → Q.y.K) (x := one₀)).1 hV
  refine ⟨ε, ε0, fun M hM => h ?_⟩
  show dist (fun i j => M i j : Fin n → Fin n → Q.y.K) one₀ < ε
  rw [dist_pi_lt_iff ε0]
  intro i; rw [dist_pi_lt_iff ε0]
  intro j; rw [dist_eq_norm]; exact hM i j
theorem vol_eq {x : LocalCorrespondence.LF} (ν : Measure x.K) (t : ℕ → x.K) : ∀ n, vol ν t n = ∏ i : Fin n, (ν.real (closedBall (0 : x.K) ‖t i‖) : ℂ) ^ i.val
  | 0 => by
    have : IsEmpty (QL.Tri 0) := ⟨fun p => p.1.1.elim0⟩
    simp [vol]
  | n + 1 => by rw [vol_succ, vol_eq ν t n, Fin.prod_univ_castSucc]; simp
theorem superdiagonalSum_unipotentChart {x : LocalCorrespondence.LF} (b : QL.Tri n → x.K) : su (U b) = ∑ p : QL.Tri n, if p.1.1.val + 1 = p.1.2.val then b p else 0 := by
  classical
  rw [su, ← Finset.sum_product', Finset.univ_product_univ]
  refine Eq.symm ?_
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.1) (fun p _ _ => Finset.mem_univ _) (fun p _ _ q _ _ e => Subtype.ext e) ?_ ?_
  · rintro ⟨i, j⟩ _ hne
    have hij : i < j := by
      simp only [ne_eq, ite_eq_right_iff, not_forall] at hne
      obtain ⟨e, -⟩ := hne; exact Fin.lt_def.2 (by omega)
    refine ⟨⟨(i, j), hij⟩, Finset.mem_univ _, ?_, rfl⟩
    simpa [U, hij, hij.ne] using hne
  · intro p _ _
    simp [U, p.2, (ne_of_lt p.2)]

theorem at_one (hSC : SupercuspidalWhittakerMirabolicSupport) (hN : IsCompactMeasureNormalized Q.Dy) {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} (hs : σ₁.SC) (hD : Q.Dist σ₁ σ₂)
    {W₁ W₂ : Q.x.G (m + 1) → ℂ} (h1 : W₁ ∈ σ₁.Wh Q.D.ψ) (h2 : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹) :
    ∫ b, Q.SplitTestFunctionOfWhittaker W₁ W₂ (Q.uT b)⁻¹ * conj (Q.splitUnipotentCharacter b) ∂Measure.pi (fun _ : QL.Tri (m + 1) => Q.splitQuotientMeasure) = W₁ 1 * W₂ 1 := by
  classical
  have := Q.D.haar
  have := Q.Dy.haar
  obtain ⟨ν, hνh, hint, hPl⟩ := plancherel Q.e.f Q.e.cont (phi_bij Q) Q.D Q.Dy (2 * Q.dv) Q.psiF
  set χ := restrictedAddChar Q Q.D.ψ with hχdef
  have hχ : Continuous χ := Q.D.cont.comp Q.e.cont
  have hne : χ ≠ 1 := fun e => Q.D.ne (DFunLike.ext _ _ fun a => by
    obtain ⟨c, rfl⟩ := (phi_bij Q).2 a
    exact DFunLike.congr_fun e c)
  have hw1 := Wk_wy_of_mem_whittakerModel Q h1
  have hw2 := Wk_wy_of_mem_whittakerModel Q h2
  obtain ⟨V1, hV1, hV1'⟩ := hw1.sm
  obtain ⟨V2, hV2, hV2'⟩ := hw2.sm
  obtain ⟨ε, ε0, hε⟩ := ball_in Q (inter_mem hV1 hV2)
  obtain ⟨Λ, a₁, hΛ, hW1⟩ := h1
  have hΛW : ∀ a, (fun g => Λ (σ₁.π g a)) ∈ σ₁.Wh Q.D.ψ := fun a => ⟨Λ, a, hΛ, rfl⟩
  obtain ⟨ℓ, hℓ⟩ := perLin Q hSC hs Λ hΛW h2
  have hDist : ∀ (g : Q.x.G (m + 1)) a, Q.per (fun z => Λ (σ₁.π z a)) (fun z => W₂ (z * g⁻¹)) = ℓ (σ₁.π g a) := fun g a => by
    obtain ⟨h, rfl⟩ := up_surj Q g
    rw [hℓ, ← hD _ (hΛW a) _ (by
      obtain ⟨Λ₂, a₂, hΛ₂, rfl⟩ := h2
      exact ⟨Λ₂, σ₂.π (Q.up h)⁻¹ a₂, hΛ₂, funext fun z => by simp [map_mul]⟩) h]
    simp only [mul_assoc, mul_inv_cancel, mul_one, map_mul, Module.End.mul_apply]
  have hsm : ∀ᶠ g in 𝓝 (1 : Q.x.G (m + 1)), ∀ b, ℓ (σ₁.π g b) = ℓ b := by
    obtain ⟨Λ₂, a₂, hΛ₂, e2⟩ := h2
    filter_upwards [(σ₂.smooth a₂).mem_nhds (by simp : (1 : Q.x.G (m + 1)) ∈ _)] with g hg b
    rw [← hDist, hℓ]
    congr 1; funext z
    have : σ₂.π g⁻¹ a₂ = a₂ := by
      conv_lhs => rw [← (show σ₂.π g a₂ = a₂ from hg), ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [e2]; simp only [map_mul, Module.End.mul_apply, this]
  obtain ⟨C, hC, hCs⟩ := coef_supp hs ℓ hsm a₁
  obtain ⟨Rb, hRb⟩ := hC.exists_bound_of_continuousOn
    (f := fun g : Q.x.G (m + 1) => fun p : QL.Tri (m + 1) => g.val p.1.1 p.1.2) (Continuous.continuousOn (by fun_prop))
  obtain ⟨Ra, hRa⟩ := Ann_small hne (Metric.ball_mem_nhds (0 : Q.y.K) (lt_min ε0 one_pos))
  obtain ⟨t, ht, hmono, hJ⟩ := main hχ hne ν m (wy Q W₁) hw1 (max 1 (max Rb Ra))
  have hsmall : ∀ j a, a ∈ Ann χ (t j) → ‖a‖ < min ε 1 := fun j a ha =>
    mem_ball_zero_iff.1 (hRa (t j) (((le_max_right _ _).trans (le_max_right _ _)).trans (ht j)) ha)
  let gU : (QL.Tri (m + 1) → Q.y.K) → Q.x.G (m + 1) := fun b =>
    Q.up (GeneralLinearGroup.mkOfDetNeZero (U b) (by rw [U_det]; exact one_ne_zero))
  have gUv : ∀ b, (gU b).val = Q.uT fun p => Q.e.f (b p) := fun b => Matrix.ext fun i j => by
    show Q.e.f (U b i j) = _
    simp only [U, QS.uT, of_apply]; split_ifs <;> simp
  have gUc : Continuous gU := (up_cont Q).comp (Units.continuous_iff.2 ⟨U_cont, by
    simp only [Function.comp_def, Matrix.coe_units_inv]
    refine continuous_iff_continuousAt.2 fun b => ?_
    refine ContinuousAt.comp (g := fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.y.K => M⁻¹) ?_ U_cont.continuousAt
    refine continuousAt_matrix_inv _ ?_
    show ContinuousAt _ (U b).det
    rw [U_det, Ring.inverse_eq_inv']; exact continuousAt_inv₀ one_ne_zero⟩)
  let c : (QL.Tri (m + 1) → Q.y.K) → ℂ := fun b => conj (χ (su (U b)) : ℂ)
  have hcc : Continuous c := Complex.continuous_conj.comp
    (continuous_subtype_val.comp (hχ.comp (by simp only [superdiagonalSum_unipotentChart]; exact continuous_finsetSum _ fun p _ => (by split_ifs <;> fun_prop))))
  obtain ⟨A, hA⟩ := avg (Measure.pi fun _ : QL.Tri (m + 1) => ν) (Box_cpt t (m + 1))
    ((lc_act σ₁ a₁).comp_continuous gUc) (c := c) (hcc.continuousOn.integrableOn_compact (Box_cpt t (m + 1)))
  rw [QS.splitQuotientMeasure, hint]
  have hF : ∀ b : QL.Tri (m + 1) → Q.y.K,
      Q.SplitTestFunctionOfWhittaker W₁ W₂ (Q.uT fun i => Q.e.f (b i))⁻¹ * conj (Q.splitUnipotentCharacter fun i => Q.e.f (b i)) = c b * ℓ (σ₁.π (gU b) a₁) := fun b => by
    rw [← gUv, mul_comm]
    congr 1
    · simp only [c, superdiagonalSum_unipotentChart, hχdef, restrictedAddChar, QS.splitUnipotentCharacter, AddChar.compAddMonoidHom_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_coe, map_sum, apply_ite Q.e.f, map_zero]
    · rw [← hDist, QS.SplitTestFunctionOfWhittaker, hW1]
      congr 1; funext z
      rw [← Matrix.coe_units_inv, ← Units.val_mul]
      exact LocalCorrespondence.LocalFunctionalEquation.ev_val W₂ _
  simp only [hF]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Box t (m + 1)) fun b hb => ?_]
  swap
  · by_contra hne'
    refine hb (Set.mem_univ_pi.2 fun p => mem_closedBall_zero_iff.2 ?_)
    have hd : (gU b).val.det = 1 := by
      rw [show (gU b).val.det = Q.e.f (U b).det from (RingHom.map_det _ _).symm, U_det, map_one]
    have := (norm_le_pi_norm _ p).trans (hRb _ (hCs _ hd (right_ne_zero_of_mul hne')))
    have e : (gU b).val p.1.1 p.1.2 = Q.e.f (b p) := by
      show Q.e.f (U b p.1.1 p.1.2) = _; simp [U, p.2, (ne_of_lt p.2)]
    rw [← phi_norm Q, ← e]
    exact this.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (ht _))
  refine (hA ℓ).trans ?_
  rw [hℓ, QS.per]
  have hB : ∀ g : Q.y.G m, QL.d1 (Q.up g).val = (B4 g.val 0 0 1).map Q.e.f := fun g => by
    rw [d1_eq]
    refine Matrix.ext fun i j => ?_
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [B4, QS.up]
  have hval : ∀ g : Q.y.G m, LocalCorrespondence.ev (fun z => Λ (σ₁.π z A)) (QL.d1 (Q.up g).val) = J χ ν t (wy Q W₁) (B4 g.val 0 0 1) := fun g => by
    rw [ev_D1]
    show (Λ.comp (σ₁.π (D1 Q (Q.up g)))) A = _
    rw [← hA, J]
    congr 1; funext b
    show c b * Λ (σ₁.π (D1 Q (Q.up g)) (σ₁.π (gU b) a₁)) = _
    congr 1
    rw [wy, Matrix.map_mul, ← hB, hW1, show QL.d1 (Q.up g).val * (U b).map Q.e.f = (D1 Q (Q.up g) * gU b).val from rfl,
      LocalCorrespondence.LocalFunctionalEquation.ev_val, map_mul, Module.End.mul_apply]
  simp only [hval]
  rw [unipotentQuotientIntegral_indicator_box Q.Dy hχ (fun j a ha => (hsmall j a ha).trans_le (min_le_right _ _)) hmono (by
      rw [hN m, ← Fin.prod_univ_eq_prod_range (fun i => 1 - ((Q.y.q : ℕ) : ℝ) ^ (-((i : ℤ) + 1)))]
      congr 2; refine Finset.prod_congr rfl fun i _ => ?_
      rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
      rfl) _
    (vol ν t (m + 1) * (W₁ 1 * W₂ 1)) (fun g hg => ?_) (fun g hg => by rw [hJ, if_neg hg, zero_mul])]
  swap
  · rw [hJ, if_pos hg, mul_assoc]
    congr 1
    obtain ⟨u, q, hu, hq, e⟩ := hg
    have hqV : B4 q 0 0 1 ∈ V1 ∩ V2 := hε _ fun i j => by
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simpa using ε0
      · simpa [B4, one_apply_ne (Fin.castSucc_lt_last j').ne'] using ε0
      · simpa [B4, one_apply_ne (Fin.castSucc_lt_last i').ne] using ε0
      · have h := hq i' j'
        have e1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.y.K) i'.castSucc j'.castSucc = (1 : Matrix (Fin m) (Fin m) Q.y.K) i' j' := by
          simp [one_apply]
        rw [e1, show B4 q 0 0 1 i'.castSucc j'.castSucc = q i' j' by simp [B4]]
        split_ifs at h with hij
        · rw [h, one_apply_ne hij.ne, sub_zero, norm_zero]; exact ε0
        · exact (hsmall _ _ h).trans_le (min_le_left _ _)
    have hone : ∀ W : Q.x.G (m + 1) → ℂ, wy Q W 1 = W 1 := fun W => by
      rw [wy, Matrix.map_one _ (map_zero _) (map_one _)]; exact LocalCorrespondence.LocalFunctionalEquation.ev_val W 1
    have eB : B4 g.val 0 0 1 = B4 u 0 0 1 * B4 q 0 0 1 := by rw [d1_mul, mulVec_zero, ← e]
    have hUT : IsUpperUnitriangularMatrix₄ (B4 u 0 0 1) := UT_B4_iff.2 ⟨hu, rfl, rfl⟩
    have k1 := hV1' 1 _ hqV.1
    have k2 := hV2' 1 _ hqV.2
    rw [Matrix.one_mul, hone] at k1 k2
    show wy Q W₁ (B4 g.val 0 0 1) * LocalCorrespondence.ev W₂ (QL.d1 (Q.up g).val) = _
    rw [hB, eB, hw1.wl _ _ hUT, k1]
    show _ * wy Q W₂ (B4 u 0 0 1 * B4 q 0 0 1) = _
    rw [hw2.wl _ _ hUT, k2]
    have : (restrictedAddChar Q Q.D.ψ (su (B4 u 0 0 1)) : ℂ) * (restrictedAddChar Q Q.D.ψ⁻¹ (su (B4 u 0 0 1)) : ℂ) = 1 := by
      rw [← Circle.coe_mul]
      simp [restrictedAddChar, ← AddChar.map_add_eq_mul]
    linear_combination (W₁ 1 * W₂ 1) * this
  rw [vol_eq, Fin.prod_univ_succ, Fin.val_zero, pow_zero, one_mul, mul_comm (Finset.prod _ _) (W₁ 1 * W₂ 1), mul_assoc,
    ← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ => ?_, mul_one]
  rw [Fin.val_succ, ← mul_pow, ← Complex.ofReal_mul, show ν.real (closedBall 0 ‖t (i.val + 1)‖) * Q.Dy.dx.real (Ann χ (t (i.val + 1))) = 1 from hPl _ ?_, Complex.ofReal_one, one_pow]
  exact norm_pos_iff.1 (lt_of_lt_of_le one_pos ((le_max_left _ _).trans (ht _)))
end ArtinGaloisProofs.SplitInversionFormula
