import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.IndicatorSupport
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.all false
open MeasureTheory Matrix Metric SymplecticTransfer Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitInversionFormula
variable {x : LocalCorrespondence.LF} {m : ℕ}
local instance instBorelSpaceK_artinConjecture_4 : BorelSpace x.K := ⟨rfl⟩
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO_artinConjecture_1 : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩
local instance (priority := high) instMeasurableSpaceForallKernelFinitenessDatum_jT_1 : MeasurableSpace (Fin m → x.K) := MeasurableSpace.pi
local instance (priority := high) : MeasurableSpace (Mx x m) := MeasurableSpace.pi
variable {χ : AddChar x.K Circle} {t : ℕ → x.K}
theorem det_near {f g : Mx x m} (hf : f ∈ Lat x m 1) (hfg : g - f ∈ Lat x m (qv x.v)⁻¹) (hd : ‖(of f).det‖ = 1) :
    ‖(of g).det‖ = 1 := by
  have hle : (qv x.v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_lt_residueCard₇ x.v).le
  have hg : g ∈ Lat x m 1 := fun i j => by
    simpa using norm_add_le_of_le_local ((hfg i j).trans hle) (hf i j)
  have f0 : (of f).det ≠ 0 := norm_pos_iff.1 (by rw [hd]; exact one_pos)
  have hk : GeneralLinearGroup.mkOfDetNeZero (of f) f0 ∈ IntegralGLSubgroup x.v (Fin m) := mem_integralGL_iff_norm_det.2 ⟨hf, hd⟩
  set k := GeneralLinearGroup.mkOfDetNeZero (of f) f0
  have hE := Lat_mul (mem_integralGLSubgroup.1 hk).2 hfg (inv_nonneg.2 (residueCard_pos₃ x.v).le)
  set E : Matrix (Fin m) (Fin m) x.K := (k⁻¹).val * of (g - f)
  have e : of g = k.val * (1 + E) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    exact (add_sub_cancel (of f) (of g)).symm
  have hE1 : ∀ i j, ‖E i j‖ < 1 := fun i j => (norm_lt_iff _).2 (hE i j)
  suffices h1 : ‖(1 + E).det‖ = 1 by
    rw [e, det_mul, norm_mul, show ‖k.val.det‖ = 1 from hd, one_mul, h1]
  have hlt : ‖(1 + E).det - 1‖ < 1 := by
    classical
    rw [det_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ 1), add_sub_assoc]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · obtain ⟨σ, hσ, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.univ.erase (1 : Equiv.Perm (Fin m)))
        (fun σ => Equiv.Perm.sign σ • ∏ i, (1 + E) (σ i) i)
      by_cases hne : (Finset.univ.erase (1 : Equiv.Perm (Fin m))).Nonempty
      · refine hle.trans_lt ?_
        have hs := Finset.ne_of_mem_erase (hσ hne)
        obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
          by_contra h; push Not at h; exact hs (Equiv.ext h)
        rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hsg : ‖((Equiv.Perm.sign σ : ℤ) : x.K)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
        rw [hsg, one_mul]
        refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ?_ (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_)
        · simpa [one_apply_ne hi] using hE1 (σ i) i
        · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsIntegralMatrix₃.one _ _) (hE1 _ _).le)
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply, Matrix.add_apply, one_apply_eq]
      have : ∀ s : Finset (Fin m), ‖∏ i ∈ s, (1 + E i i) - 1‖ < 1 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, show (1 + E i i) * (∏ j ∈ s, (1 + E j j)) - 1 =
            (1 + E i i) * (∏ j ∈ s, (1 + E j j) - 1) + E i i by ring]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (hE1 i i))
          rw [norm_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
            ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le (hE1 i i).le))) ih
      exact this Finset.univ
  rw [show (1 + E).det = 1 + ((1 + E).det - 1) by ring, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (by rw [norm_one]; exact hlt.ne'), norm_one, max_eq_left hlt.le]

theorem vol_P0 (D : LocalCorrespondence.Ms x) (hχ : Continuous χ) (hs : ∀ j a, a ∈ Ann χ (t j) → ‖a‖ < 1)
    (hmono : Monotone fun j => ‖t j‖)
    (hN : D.dk m Set.univ = ENNReal.ofReal ((D.dx {a : x.K | ‖a‖ ≤ 1}).toReal ^ (m * (m + 1) / 2) *
      ∏ i : Fin m, (1 - (qv x.v)⁻¹ ^ (i.val + 1)))) :
    (D.dk m).real (vf ⁻¹' {h | P0 χ t (of h)}) = ∏ i : Fin m, D.dx.real (Ann χ (t (i + 1))) ^ (i.val + 1) := by
  classical
  have := D.haar
  have := D.haarK m
  choose δ δ0 hδ using fun i : Fin m => Ann_ball hχ (t (i + 1))
  set r : ℝ := (Finset.univ : Finset (Fin m)).fold min (qv x.v)⁻¹ δ
  have hr1 : r ≤ (qv x.v)⁻¹ := (Finset.fold_min_le _).2 (Or.inl le_rfl)
  have hrδ : ∀ i, r ≤ δ i := fun i => (Finset.fold_min_le _).2 (Or.inr ⟨i, Finset.mem_univ _, le_rfl⟩)
  have hr : 0 < r := (Finset.lt_fold_min _).2 ⟨inv_pos.2 (residueCard_pos₃ x.v), fun i _ => δ0 i⟩
  have hle : (qv x.v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_lt_residueCard₇ x.v).le
  set S : Set (Mx x m) := {h | P0 χ t (of h)}
  have hSK : S ⊆ Kim x m := fun h hh => ⟨fun i j => (hh i j).1, norm_det_eq_one_of_UQ hs (UQ_of_P0_of_monotone_norm hs hmono hh)⟩
  have hSadd : ∀ s ∈ S, ∀ f ∈ Lat x m r, s + f ∈ S := fun s hsS f hf i j => by
    refine ⟨norm_add_le_of_le_local (hsS i j).1 ((hf i j).trans (hr1.trans hle)), fun hij => ?_⟩
    have := Ann_add ((hsS i j).2 hij) (hδ i (mem_closedBall_zero_iff.2 ((hf i j).trans (hrδ i))))
    show s i j + f i j - _ ∈ _
    rwa [sub_add_eq_add_sub] at this
  have hKadd : ∀ s ∈ Kim x m, ∀ f ∈ Lat x m r, s + f ∈ Kim x m := fun s hsS f hf =>
    ⟨fun i j => norm_add_le_of_le_local (hsS.1 i j) ((hf i j).trans (hr1.trans hle)),
      det_near hsS.1 (fun i j => by simpa using (hf i j).trans hr1) hsS.2⟩
  have p1 := prop D hr hSK hSadd
  have p2 := prop D hr subset_rfl hKadd
  rw [show vf ⁻¹' Kim x m = (Set.univ : Set (RamanujanSelberg.KO x.v m)) from
    Set.eq_univ_of_forall fun k => mem_integralGL_iff_val_mem_image.1 k.2, mu_Kim, hN] at p2
  have hball : {a : x.K | ‖a‖ ≤ 1} = closedBall 0 1 := by ext a; simp
  rw [hball] at p2
  set V := D.dx.real (closedBall (0 : x.K) 1)
  set A := fun i : Fin m => D.dx.real (Ann χ (t (i + 1)))
  set Pi := ∏ i : Fin m, (1 - (qv x.v)⁻¹ ^ (i.val + 1))
  have hPi : 0 < Pi := Finset.prod_pos fun i _ => sub_pos.2 <|
    pow_lt_one₀ (inv_nonneg.2 (residueCard_pos₃ x.v).le) (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ x.v)) (Nat.succ_ne_zero _)
  have hV : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne
  have hL : 0 < (mu D m (Lat x m r)).toReal := by
    rw [mu_Lat, ENNReal.toReal_pow]
    exact pow_pos (ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' measure_closedBall_lt_top.ne) _
  have hmu : (mu D m S).toReal = ∏ i : Fin m, A i ^ (i.val + 1) * V ^ (m - (i.val + 1)) := by
    have : S = Set.univ.pi fun i : Fin m => Set.univ.pi fun j : Fin m =>
        if j ≤ i then {a | a - (1 : Matrix (Fin m) (Fin m) x.K) i j ∈ Ann χ (t (i + 1))} else closedBall (0 : x.K) 1 := by
      ext h
      simp only [Set.mem_univ_pi]
      refine forall_congr' fun i => forall_congr' fun j => ?_
      split_ifs with hij
      · refine ⟨fun h' => h'.2 hij, fun h' => ⟨?_, fun _ => h'⟩⟩
        simpa using norm_add_le_of_le_local (hs _ _ h').le (IsIntegralMatrix₃.one (v := x.v) i j)
      · simp only [mem_closedBall_zero_iff]; exact ⟨fun h' => h'.1, fun h' => ⟨h', fun k => absurd k hij⟩⟩
    rw [this, mu, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    have e : ∀ j, (D.dx (if j ≤ i then {a | a - (1 : Matrix (Fin m) (Fin m) x.K) i j ∈ Ann χ (t (i + 1))}
        else closedBall (0 : x.K) 1)).toReal = if j ≤ i then A i else V := fun j => by
      split_ifs
      · simp only [sub_eq_neg_add]; exact congrArg ENNReal.toReal (measure_preimage_add _ _ _)
      · rfl
    have hF : (Finset.univ : Finset (Fin m)).filter (fun j => j ≤ i) = Finset.Iic i := by ext j; simp
    simp only [e, Finset.prod_ite, Finset.prod_const, hF, Fin.card_Iic]
    congr 2
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun j => j ≤ i)
    rw [hF, Fin.card_Iic, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have q1 := congrArg ENNReal.toReal p1
  have q2 := congrArg ENNReal.toReal p2
  simp only [ENNReal.toReal_mul, hmu, ENNReal.toReal_pow] at q1 q2
  rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg ENNReal.toReal_nonneg _) hPi.le), ENNReal.toReal_ofReal hPi.le] at q2
  show (D.dk m (vf ⁻¹' S)).toReal = ∏ i, A i ^ (i.val + 1)
  refine mul_right_cancel₀ hL.ne' (q1.trans ?_)
  rw [Finset.prod_mul_distrib, mul_assoc]
  congr 1
  rw [Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ i : Fin m, (i.val + 1)) = m * (m + 1) / 2 := by
    have := Finset.sum_range_id (m + 1)
    rw [Finset.sum_range_succ', add_zero, ← Fin.sum_univ_eq_sum_range (fun i => i + 1) m] at this
    simpa [mul_comm] using this
  have hsum2 : (∑ i : Fin m, (m - (i.val + 1))) + (∑ i : Fin m, (i.val + 1)) = m * m := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (Nat.succ_le_of_lt i.isLt)]
    simp
  set M := ∑ i : Fin m, (m - (i.val + 1))
  rw [← hsum] at q2
  refine mul_left_cancel₀ (mul_pos (pow_pos hV (∑ i : Fin m, (i.val + 1))) hPi).ne' ?_
  simp only [V, measureReal_def] at q2 ⊢
  rw [q2, ← hsum2, pow_add]; ring

theorem one_of_prod (f : Fin m → ℝ) (h : ∀ i, 1 ≤ f i) (hp : ∏ i, f i = 1) (i : Fin m) : f i = 1 := by
  refine le_antisymm ?_ (h i)
  rw [← hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine le_mul_of_one_le_right (zero_le_one.trans (h i)) ?_
  rw [← Finset.prod_const_one (s := Finset.univ.erase i)]
  exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ => h j
theorem unipotentQuotientIntegral_indicator_box (D : LocalCorrespondence.Ms x) (hχ : Continuous χ) (hs : ∀ j a, a ∈ Ann χ (t j) → ‖a‖ < 1)
    (hmono : Monotone fun j => ‖t j‖)
    (hN : D.dk m Set.univ = ENNReal.ofReal ((D.dx {a : x.K | ‖a‖ ≤ 1}).toReal ^ (m * (m + 1) / 2) *
      ∏ i : Fin m, (1 - (qv x.v)⁻¹ ^ (i.val + 1))))
    (f : x.G m → ℂ) (c : ℂ) (h1 : ∀ g : x.G m, MemUnipotentMulBox χ t g.val → f g = c) (h0 : ∀ g : x.G m, ¬ MemUnipotentMulBox χ t g.val → f g = 0) :
    LocalCorrespondence.iwasawaIntegral₂ D f = c * ∏ i : Fin m, (D.dx.real (Ann χ (t (i + 1))) : ℂ) ^ (i.val + 1) := by
  classical
  have := D.haarK m
  rw [LocalCorrespondence.iwasawaIntegral₂, tsum_eq_single 0]
  · simp only [Pi.zero_apply, mul_zero, zpow_zero, Finset.prod_const_one, one_mul, Units.val_one, diagonal_one]
    have hmeas : MeasurableSet (vf ⁻¹' {h : Mx x m | P0 χ t (of h)} : Set (RamanujanSelberg.KO x.v m)) := by
      refine IsClosed.measurableSet (IsClosed.preimage vf_cont ?_)
      simp only [P0, Set.setOf_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      rw [show {h : Mx x m | ‖of h i j‖ ≤ 1 ∧ (j ≤ i → of h i j - (1 : Matrix (Fin m) (Fin m) x.K) i j ∈ Ann χ (t (i + 1)))} =
        {h | ‖h i j‖ ≤ 1} ∩ {h | j ≤ i → h i j - (1 : Matrix (Fin m) (Fin m) x.K) i j ∈ Ann χ (t (i + 1))} from rfl]
      refine (isClosed_le (by fun_prop) continuous_const).inter ?_
      by_cases hij : j ≤ i
      · simp only [hij, forall_const]; exact (Ann_closed hχ _).preimage (by fun_prop)
      · simp only [hij, false_implies, Set.setOf_true]; exact isClosed_univ
    rw [integral_congr_ae (g := (vf ⁻¹' {h : Mx x m | P0 χ t (of h)}).indicator fun _ => c) (.of_forall fun k => ?_),
      integral_indicator_const _ hmeas, vol_P0 D hχ hs hmono hN, Complex.real_smul]
    · push_cast; ring
    · rw [LocalCorrespondence.LocalFunctionalEquation.ev_val]
      have hi : IsIntegralMatrix₃ x.v k.1.val := (mem_integralGL_iff_val_mem_image.1 k.2).1
      by_cases hk : MemUnipotentMulBox χ t k.1.val
      · rw [h1 _ hk, Set.indicator_of_mem]; exact (P0_iff hs hmono hi).1 hk
      · rw [h0 _ hk, Set.indicator_of_notMem]; exact fun h => hk ((P0_iff hs hmono hi).2 h)
  · intro a ha
    rw [integral_eq_zero_of_ae, mul_zero]
    refine .of_forall fun k => ?_
    show LocalCorrespondence.ev f _ = 0
    rw [LocalCorrespondence.ev]; split_ifs with hdet
    · refine h0 _ fun hu => ha ?_
      obtain ⟨u, q, hu, hq, e⟩ := hu
      obtain ⟨qi, qd⟩ := integral_and_norm_det_eq_one_of_box hs hq
      have q0 : q.det ≠ 0 := norm_pos_iff.1 (by rw [qd]; exact one_pos)
      set g := GeneralLinearGroup.mkOfDetNeZero q q0
      have hi : IsIntegralMatrix₃ x.v (k.1.val * (g⁻¹).val) :=
        IsIntegralMatrix₃.mul (mem_integralGL_iff_val_mem_image.1 k.2).1 (mem_integralGLSubgroup.1 (mem_integralGL_iff_norm_det.2 ⟨qi, qd⟩ : g ∈ IntegralGLSubgroup x.v (Fin m))).2
      have e2 : diagonal (fun i => (D.ϖ ^ a i).val) * (k.1.val * (g⁻¹).val) = u := by
        rw [← Matrix.mul_assoc, show diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val = u * q from e, Matrix.mul_assoc,
          show q * (g⁻¹).val = 1 from g.mul_inv, Matrix.mul_one]
      have hge : ∀ i, 1 ≤ ‖(D.ϖ ^ a i).val‖ := fun i => by
        have e3 := congrFun (congrFun e2 i) i
        rw [diagonal_mul, hu i i le_rfl, one_apply_eq] at e3
        have := congrArg norm e3; rw [norm_mul, norm_one] at this
        nlinarith [hi i i, norm_nonneg (D.ϖ ^ a i).val]
      have hprod : ∏ i, ‖(D.ϖ ^ a i).val‖ = 1 := by
        have := congrArg (fun M : Matrix (Fin m) (Fin m) x.K => ‖M.det‖) (e : diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val = u * q)
        simp only [GeneralLinearGroup.val_mkOfDetNeZero, det_mul, det_diagonal, norm_mul, norm_prod, qd, mul_one] at this
        rw [show ‖k.1.val.det‖ = 1 from (mem_integralGL_iff_val_mem_image.1 k.2).2, mul_one] at this
        rw [this, det_of_isUpperTriangular fun i j hij => (hu i j (le_of_lt hij)).trans (one_apply_ne (ne_of_gt hij)),
          Finset.prod_eq_one fun i _ => (hu i i le_rfl).trans (one_apply_eq i), norm_one]
      funext i
      have h := one_of_prod (fun i => ‖(D.ϖ ^ a i).val‖) hge hprod i
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, LocalCorrespondence.LocalFunctionalEquation.norm_pi] at h
      exact (zpow_eq_one_iff_right₀ (inv_nonneg.2 (residueCard_pos₃ x.v).le) (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ x.v)).ne).1 h
    · rfl
end ArtinGaloisProofs.SplitInversionFormula
