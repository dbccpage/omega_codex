import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GaloisActionOnPeriods.Representation
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GaloisActionOnPeriods.FixedIdempotents
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GaloisActionOnPeriods.Determinant
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GaloisActionOnPeriods.MatrixIdentities
set_option autoImplicit false
open scoped Matrix Polynomial
noncomputable section
namespace ArtinAllFieldsProofs.PeriodGaloisAction
open ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem nActionH : NAction p := by
  intro n h w k 𝒦₁ u' hn hh hK hK0 hu E a e₀ e₁ P P' Xl Xm W W₁ ι hE hpar he hι hφP hPP' hlat hXl hmain
  classical
  have : FiniteDimensional ℚ_[p] E := hE.1
  have : FiniteDimensional ℚ_[p] 𝒦₁ := hK
  have hC := (PadicHodge.nat.fin E hE.1).1
  have hc := PadicHodge.coord (PadicHodge.OE E) hC
  have hMx := PadicHodge.max (PadicHodge.OE E) hC
  have hD := PadicHodge.drs (PadicHodge.OE E) hC
  have hF := PadicHodge.fs (PadicHodge.OE E) hC
  have hι' : ∀ y, PadicHodge.iota p (PadicHodge.OE E) y = ι y := fun y => by rw [hι]
  have hιinj : Function.Injective ι := by rw [hι]; exact hD.iota_inj
  rw [← hι] at hlat hmain
  obtain ⟨ut, hut⟩ := hD.iota_t
  rw [hι' ] at hut
  have hTnzd : ι (PadicHodge.tB p (PadicHodge.OE E)) ∈ nonZeroDivisors (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) := mem_nonZeroDivisors_of_mul_eq_zero_imp fun z hz =>
    eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero hD.nzd (by rw [← hut]; linear_combination (ut : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) * hz)
  have htnzd := hMx.t_nzd
  have hMTb : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) _),
      (M * N).map ι = M.map ι * N.map ι := fun M N => Matrix.map_mul
  have hP'P := hPP'
  have hPP'c : P * P' = PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w • 1 := comm_of_mul (pow_mem htnzd _) hPP'
  have hlat' : P.map ι * Xm⁻¹.val.map ι =
      W.val * IdempotentDiagonalPowerMatrix (PadicHodge.coeffAinfToBdRPlus p _ e₀) (PadicHodge.coeffAinfToBdRPlus p _ e₁) (PadicHodge.xiD p (PadicHodge.OE E)) (shiftedWeightDifference h w) (shiftedWeightGap h w) := by
    rw [← Matrix.map_mul]; exact hlat
  have h1ι : P'.map ι * P.map ι = ι (PadicHodge.tB p (PadicHodge.OE E)) ^ mTop h w • 1 := by
    rw [← Matrix.map_mul, hPP', PadicHodge.map_smul_one, map_pow, Matrix.map_one _ (map_zero _) (map_one _)]
  have hΞ : Xm⁻¹.val.map ι * Xm.val.map ι = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨v, hv⟩ := gen_det (mTop h w) _ hTnzd (P.map ι) (P'.map ι) (Xm⁻¹.val.map ι) (Xm.val.map ι) _ _ _ W W₁
    h1ι hlat' hΞ hmain

  set m := mTop h w with hm
  set T := ι (PadicHodge.tB p (PadicHodge.OE E)) with hT
  set Nm : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) :=
    PadicHodge.tB p (PadicHodge.OE E) ^ m • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) + Xl with hNm
  set δ := Nm.det with hδ
  have hdι : (Nm.map ι).det = ι δ := by rw [hδ, RingHom.map_det, RingHom.mapMatrix_apply]
  rw [hdι] at hv
  clear_value δ Nm T m
  by_cases hsub : Subsingleton (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))
  · refine ⟨fun _ => 1, ⟨IntermediateField.fixingSubgroup_isOpen 𝒦₁, fun _ _ _ _ => (mul_one 1).symm,
      continuousOn_const⟩, ?_, ?_⟩
    · intro g _ i j
      by_cases e : i = j
      · subst e; simp only [Units.val_one, Matrix.one_apply_eq]; exact one_mem E
      · simp only [Units.val_one, Matrix.one_apply_ne e]; exact zero_mem E
    · intro g _
      refine ⟨1, 0, ?_, ?_⟩
      swap; · ext i j; exact @Subsingleton.elim _ hsub _ _
      ext i j; by_cases e : i = j <;> simp [e]
  have hBnt : Nontrivial (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) := not_subsingleton_iff_nontrivial.1 hsub
  have hDnt : Nontrivial (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) := nontrivial_of_ne (ι 1) (ι 0) (fun e => one_ne_zero (hιinj e))
  have hTm : T ^ (m * (n + 1)) ∈ nonZeroDivisors (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) := pow_mem hTnzd _
  have hGu : IsUnit ((XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι (PadicHodge.jD p _ (PadicHodge.G.fD p u')))).det := by
    rcases det_isUnit_or_eq_zero h w hn hh hE a hpar he ι hι k u' with hu0 | hu0
    · exact hu0
    · exfalso
      rw [hu0, zero_mul] at hv
      exact v.ne_zero (eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero hTm hv.symm)
  obtain ⟨wu, hwu⟩ : ∃ wu : (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E))ˣ, ι δ = T ^ (m * (n + 1)) * wu := by
    refine ⟨hGu.unit⁻¹ * v, ?_⟩
    have e := congrArg (fun x => (↑hGu.unit⁻¹ : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) * x) hv
    simp only [← mul_assoc, IsUnit.val_inv_mul, one_mul] at e
    rw [e, Units.val_mul]; ring
  have hιδ : ι δ ∈ nonZeroDivisors (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) := mem_nonZeroDivisors_of_mul_eq_zero_imp fun z hz => by
    rw [hwu] at hz
    have e : (wu : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) * z = 0 := eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero hTm (by linear_combination hz)
    simpa using congrArg (fun x => (↑wu⁻¹ : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) * x) e
  have hδnzd : δ ∈ nonZeroDivisors (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) := mem_nonZeroDivisors_of_mul_eq_zero_imp fun z hz =>
    hιinj (by rw [map_zero]; exact eq_zero_of_mem_nonZeroDivisors_of_mul_eq_zero hιδ (by rw [← map_mul, hz, map_zero]))
  have hTξ : PadicHodge.xiD p (PadicHodge.OE E) ^ (m + m * (n + 1)) * (↑ut⁻¹ : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ (m + m * (n + 1)) =
      T ^ (m + m * (n + 1)) := by
    rw [← hut, mul_pow, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  have hφN : Nm.map (PadicHodge.mφ p (PadicHodge.OE E)).B = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ m • Nm := by
    rw [hNm, Matrix.map_add _ (map_add _), PadicHodge.map_smul_one, map_pow, hMx.t_phi,
      Matrix.map_one _ (map_zero _) (map_one _), hXl, smul_add, smul_smul, mul_pow]
  have hφδ : (PadicHodge.mφ p (PadicHodge.OE E)).B δ = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ (m * (n + 1)) * δ := by
    rw [hδ, RingHom.map_det, RingHom.mapMatrix_apply, hφN, Matrix.det_smul, Fintype.card_fin, pow_mul]
  have hdvd : PadicHodge.xiD p (PadicHodge.OE E) ^ (m * (n + 1)) ∣ PadicHodge.iota p (PadicHodge.OE E) δ := by
    refine ⟨(↑ut⁻¹ : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ (m * (n + 1)) * wu, ?_⟩
    rw [hι', hwu]
    have : (↑ut : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ (m * (n + 1)) * (↑ut⁻¹ : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ (m * (n + 1)) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have hξp : PadicHodge.xiD p (PadicHodge.OE E) ^ (m * (n + 1)) = T ^ (m * (n + 1)) * (↑ut : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ (m * (n + 1)) := by
      rw [← hut, mul_pow]
    linear_combination (-((↑ut⁻¹ : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ (m * (n + 1)) * (wu : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)))) * hξp -
      (T ^ (m * (n + 1)) * (wu : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E))) * this

  obtain ⟨a₀, c₀, ha₀⟩ := hF.fs2 (m * (n + 1)) δ hφδ hdvd
  have ha₀0 : a₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, mul_zero] at ha₀
    have hpu := (PadicHodge.isUnit_p_bmaxPlus (A := PadicHodge.OE E) (p := p)).pow c₀
    exact (nonZeroDivisors.ne_zero hδnzd) ((hpu.mul_right_eq_zero).1 ha₀)
  obtain ⟨k₁, b₀, hb₀⟩ : ∃ (k₁ : ℕ) (b₀ : PadicHodge.OE E), b₀ * a₀ = (p : PadicHodge.OE E) ^ k₁ := by
    obtain ⟨k₁, b, e⟩ := PadicHodge.G.exists_OE_coe_eq_pow_mul (p := p) (E := E) (⟨(a₀ : PadicAlgCl p), a₀.2.1⟩ : E)⁻¹
    refine ⟨k₁, b, Subtype.ext ?_⟩
    have hx' : (a₀ : PadicAlgCl p) ≠ 0 := fun h0 => ha₀0 (Subtype.ext h0)
    simp only [MulMemClass.coe_mul, e, SubmonoidClass.coe_pow, IntermediateField.coe_inv]
    simp [hx']
  have hfb : integersToPeriodRing E b₀ * PadicHodge.rB p (PadicHodge.OE E) (PadicHodge.aR p (PadicHodge.OE E) a₀) = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k₁ := by
    rw [show PadicHodge.rB p (PadicHodge.OE E) (PadicHodge.aR p (PadicHodge.OE E) a₀) = integersToPeriodRing E a₀ from rfl, ← map_mul, hb₀, map_pow, map_natCast]
  have hscal : PadicHodge.tB p (PadicHodge.OE E) ^ m * δ * integersToPeriodRing E ((p : PadicHodge.OE E) ^ c₀ * b₀) =
      PadicHodge.tB p (PadicHodge.OE E) ^ (m + m * (n + 1)) * (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k₁ := by
    rw [map_mul, map_pow, map_natCast, pow_add, ← hfb]
    linear_combination (PadicHodge.tB p (PadicHodge.OE E) ^ m * integersToPeriodRing E b₀) * ha₀
  have hLM : Nm.adjugate * P * (P' * Nm) = (PadicHodge.tB p (PadicHodge.OE E) ^ m * δ) • 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hPP'c, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.adjugate_mul, smul_smul, ← hδ]
  have hLogAbsDet : (Nm.adjugate * P).det ∈ nonZeroDivisors (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) := by
    rw [Matrix.det_mul, Matrix.det_adjugate, ← hδ]
    exact mul_mem (pow_mem hδnzd _) (det_mem_nonZeroDivisors_of_mul_eq_smul_one (pow_mem htnzd _) hPP').1
  have hMMdet : (P' * Nm).det ∈ nonZeroDivisors (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) := by
    rw [Matrix.det_mul, ← hδ]
    exact mul_mem (det_mem_nonZeroDivisors_of_mul_eq_smul_one (pow_mem htnzd _) hPP').2 hδnzd
  have hAφP' : CompanionDiagonalPeriodMatrix E e₀ e₁ h w a * P'.map (PadicHodge.mφ p (PadicHodge.OE E)).B = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ m • P' := by
    have e1 : P'.map (PadicHodge.mφ p (PadicHodge.OE E)).B * (P * CompanionDiagonalPeriodMatrix E e₀ e₁ h w a) =
        ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) * PadicHodge.tB p (PadicHodge.OE E)) ^ m • 1 := by
      rw [← hφP, ← Matrix.map_mul, hPP', PadicHodge.map_smul_one, map_pow, hMx.t_phi,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have hpt : ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) * PadicHodge.tB p (PadicHodge.OE E)) ^ m ∈ nonZeroDivisors (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) :=
      pow_mem (mul_mem (PadicHodge.isUnit_p_bmaxPlus (A := PadicHodge.OE E) (p := p)).mem_nonZeroDivisors htnzd) m
    have e2 := comm_of_mul hpt e1
    have e3 := congrArg (fun X => P' * X) e2
    simp only [← Matrix.mul_assoc] at e3
    rw [hPP', Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at e3
    apply PadicHodge.smul_cancel (pow_mem htnzd m)
    rw [e3, smul_smul, mul_pow, mul_comm]

  have hK := gen_K m T (P.map ι) (P'.map ι) (Xm⁻¹.val.map ι)
    ((XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι (PadicHodge.jD p _ (PadicHodge.G.fD p u'))))
    (IdempotentDiagonalPowerMatrix (PadicHodge.coeffAinfToBdRPlus p _ e₀) (PadicHodge.coeffAinfToBdRPlus p _ e₁) (PadicHodge.xiD p (PadicHodge.OE E)) (shiftedWeightDifference h w) (shiftedWeightGap h w)) (Nm.map ι) W W₁ hlat' hmain
  have hKM := hK
  rw [← Matrix.map_mul] at hKM
  have hPι : P.map ι * (P' * Nm).map ι = T ^ m • Nm.map ι := by
    rw [← Matrix.map_mul, ← Matrix.mul_assoc, hPP'c, Matrix.smul_mul, Matrix.one_mul, PadicHodge.map_smul_one, map_pow, ← hT]
  have hadjι : Nm.adjugate.map ι * Nm.map ι = ι δ • 1 := by
    rw [← Matrix.map_mul, Matrix.adjugate_mul, ← hδ, PadicHodge.map_smul_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hadjφ : Nm.adjugate.map (PadicHodge.mφ p (PadicHodge.OE E)).B = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ (m * n) • Nm.adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hφN, Matrix.adjugate_smul,
      Fintype.card_fin, Nat.add_sub_cancel, ← pow_mul]
  have hex : ∀ g ∈ 𝒦₁.fixingSubgroup, ∃ (kk : ℕ) (r : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.OE E)),
      (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ kk • (P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B = (P' * Nm) * r.map (integersToPeriodRing E) := by
    intro g hg
    have hgx : ∀ x ∈ 𝒦₁, g x = x := (IntermediateField.mem_fixingSubgroup_iff 𝒦₁ g).1 hg
    have he0 := e0_fix hE he g (fun x hx => hgx x (hK0 hx))
    have he1 : (PadicHodge.mσ (PadicHodge.OE E) g).R e₁ = e₁ := by
      have : e₁ = 1 - e₀ := by rw [← he.2.1]; ring
      rw [this, map_sub, map_one, he0]
    have hAB := AB_fix h w a g he0 he1
    have hGf := eval_frobeniusProductMatrix_galois_fixed hE h w a k u' ι hι g he0 he1 (hgx u' hu)
    obtain ⟨V, hV⟩ := Del_g hE he (shiftedWeightDifference h w) (shiftedWeightGap h w) g he0 he1
    have hZφ0 := gen_Zφ (PadicHodge.mφ p (PadicHodge.OE E)).B (PadicHodge.mσ (PadicHodge.OE E) g).B (fun y => (PadicHodge.σB_φB g y).symm)
      Nm.adjugate P P' Nm (CompanionDiagonalPeriodMatrix E e₀ e₁ h w a) _ _ hadjφ hφP hφN hAφP' hAB (by rw [map_pow, map_natCast])
    have hZφ : (Nm.adjugate * P * (P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B).map (PadicHodge.mφ p (PadicHodge.OE E)).B =
        (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ (m + m * (n + 1)) • (Nm.adjugate * P * (P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B) := by
      rw [hZφ0, ← pow_add, ← pow_add]; congr 2; ring
    have hMg : ((P' * Nm).map ι).map (PadicHodge.gD _ g) = ((P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B).map ι := by
      ext i j; simp only [Matrix.map_apply]; rw [← hι', ← hι', hD.iota_σ]
    have hσK := gen_σK (PadicHodge.gD _ g) _ _ _ _ _ V _ hKM hGf hV hMg

    have hZ0 := gen_Z m T (PadicHodge.gD _ g (T ^ (2 * m))) (ι δ) hTnzd _ _ _ (P.map ι) (Nm.map ι) (Nm.adjugate.map ι)
      V.val _ (W⁻¹ * W₁) hKM hσK hPι hadjι
    have hgT : PadicHodge.gD _ g T = ι (integersToPeriodRing E (PadicHodge.cyclotomicCharacterUnits₃ (PadicHodge.OE E) g : PadicHodge.OE E)) * T := by
      have e := hD.iota_σ g (PadicHodge.tB p (PadicHodge.OE E))
      rw [PadicHodge.σ_t hc hMx] at e
      simp only [hι'] at e
      rw [hT, ← e, map_mul]; rfl
    have hZι : (Nm.adjugate * P * (P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B).map (PadicHodge.iota p (PadicHodge.OE E)) =
        PadicHodge.xiD p (PadicHodge.OE E) ^ (m + m * (n + 1)) •
          (((↑ut⁻¹ : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ (m + m * (n + 1)) * (wu : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) *
            ι (integersToPeriodRing E (PadicHodge.cyclotomicCharacterUnits₃ (PadicHodge.OE E) g : PadicHodge.OE E)) ^ (2 * m)) •
            ((W⁻¹ * W₁)⁻¹.val * (V.val * (W⁻¹ * W₁).val.map (PadicHodge.gD _ g)))) := by
      rw [← hι]
      apply PadicHodge.smul_cancel (pow_mem hTnzd (2 * m))
      have key : ∀ (TT wv cc uu xx : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)), xx ^ (m + m * (n + 1)) * uu ^ (m + m * (n + 1)) =
          TT ^ (m + m * (n + 1)) → TT ^ m * (TT ^ (m * (n + 1)) * wv) * (cc * TT) ^ (2 * m) =
            TT ^ (2 * m) * xx ^ (m + m * (n + 1)) * (uu ^ (m + m * (n + 1)) * wv * cc ^ (2 * m)) := by
        intro TT wv cc uu xx hx; linear_combination (-(TT ^ (2 * m) * wv * cc ^ (2 * m))) * hx
      have hs : T ^ m * ι δ * PadicHodge.gD _ g (T ^ (2 * m)) = T ^ (2 * m) * PadicHodge.xiD p (PadicHodge.OE E) ^ (m + m * (n + 1)) *
          ((↑ut⁻¹ : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) ^ (m + m * (n + 1)) * (wu : PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) *
            ι (integersToPeriodRing E (PadicHodge.cyclotomicCharacterUnits₃ (PadicHodge.OE E) g : PadicHodge.OE E)) ^ (2 * m)) := by
        rw [map_pow, hgT, hwu]; exact key _ _ _ _ _ hTξ
      have e1 : (Nm.adjugate * P * (P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B).map ι =
          Nm.adjugate.map ι * P.map ι * ((P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B).map ι := by
        rw [Matrix.map_mul, Matrix.map_mul]
      calc T ^ (2 * m) • (Nm.adjugate * P * (P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B).map ι
          = T ^ (2 * m) • (Nm.adjugate.map ι * P.map ι * ((P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B).map ι) := by rw [e1]
        _ = _ := hZ0
        _ = _ := congrArg (fun c => c • ((W⁻¹ * W₁)⁻¹.val * (V.val * (W⁻¹ * W₁).val.map (PadicHodge.gD _ g)))) hs
        _ = _ := by rw [smul_smul, smul_smul]
    obtain ⟨k₀, hk₀⟩ := PadicHodge.exists_p_pow_smul_eq_t_pow_smul_matrix hF (m + m * (n + 1)) _ hZφ _ hZι
    obtain ⟨aa, haa⟩ := hk₀ k₀ (le_refl k₀)
    refine ⟨k₀ + k₁, ((p : PadicHodge.OE E) ^ c₀ * b₀) • aa, ?_⟩
    apply left_cancel hLogAbsDet
    rw [Matrix.mul_smul, show (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ (k₀ + k₁) = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k₁ * (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k₀ by ring,
      ← smul_smul, haa, ← Matrix.mul_assoc, hLM, PadicHodge.map_smul_one (integersToPeriodRing E),
      Matrix.smul_mul, Matrix.one_mul, smul_smul, smul_smul, hscal, mul_comm]

  have hcont : ∀ s : ℕ, ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧ ∀ g ∈ U, g ∈ 𝒦₁.fixingSubgroup →
      ∀ (kk : ℕ) (r : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.OE E)),
      (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ kk • (P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B = (P' * Nm) * r.map (integersToPeriodRing E) →
      ∀ i j, (p : PadicHodge.OE E) ^ (kk + s) ∣ (r - (p : PadicHodge.OE E) ^ kk • 1) i j := by
    intro s
    obtain ⟨cN, hcN⟩ := PadicHodge.coef_near hMx (m + m * (n + 1))
    choose bb hbb using fun x : Fin (n + 1) × Fin (n + 1) => PadicHodge.exists_mem_FB ((Nm.adjugate * P) x.1 x.2)
    obtain ⟨b0, hb0⟩ := (Set.finite_range bb).bddBelow
    obtain ⟨U, hUo, hU⟩ := PadicHodge.exists_open_fin (fun (x : Fin (n + 1) × Fin (n + 1)) g =>
        (PadicHodge.mσ (PadicHodge.OE E) g).B ((P' * Nm) x.1 x.2) - (P' * Nm) x.1 x.2 ∈
          PadicHodge.FB p (PadicHodge.OE E) (((k₁ + s + cN : ℕ) : ℤ) - c₀ - b0))
      fun x => PadicHodge.exists_open_subgroup_sub_mem_scaledAmaxLattice hMx _ _
    refine ⟨U, hUo, fun g hgU _ kk r hr i j => ?_⟩
    have eD : (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ kk • ((Nm.adjugate * P) * ((P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B - P' * Nm)) =
        (PadicHodge.tB p (PadicHodge.OE E) ^ m * δ) • (r - (p : PadicHodge.OE E) ^ kk • 1).map (integersToPeriodRing E) := by
      calc (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ kk • ((Nm.adjugate * P) * ((P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B - P' * Nm))
          = (Nm.adjugate * P) * ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ kk • (P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B) -
              (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ kk • ((Nm.adjugate * P) * (P' * Nm)) := by
            rw [Matrix.mul_sub, smul_sub, Matrix.mul_smul]
        _ = ((Nm.adjugate * P) * (P' * Nm)) * r.map (integersToPeriodRing E) - (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ kk • ((Nm.adjugate * P) * (P' * Nm)) := by
            rw [hr]; simp only [Matrix.mul_assoc]
        _ = (PadicHodge.tB p (PadicHodge.OE E) ^ m * δ) • r.map (integersToPeriodRing E) - (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ kk • ((PadicHodge.tB p (PadicHodge.OE E) ^ m * δ) • 1) := by
            rw [hLM, Matrix.smul_mul, Matrix.one_mul]
        _ = _ := by
            rw [Matrix.map_sub _ (map_sub _), map_psmul, Matrix.map_one _ (map_zero _) (map_one _), smul_sub, smul_comm]
    set y := (r - (p : PadicHodge.OE E) ^ kk • 1) i j with hy
    set X := ((Nm.adjugate * P) * ((P' * Nm).map (PadicHodge.mσ (PadicHodge.OE E) g).B - P' * Nm)) i j with hX
    have eE := congrFun (congrFun eD i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at eE
    have hfy : integersToPeriodRing E ((p : PadicHodge.OE E) ^ k₁ * y) = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k₁ * integersToPeriodRing E y := by
      rw [map_mul, map_pow, map_natCast]
    have eF : PadicHodge.tB p (PadicHodge.OE E) ^ (m + m * (n + 1)) * integersToPeriodRing E ((p : PadicHodge.OE E) ^ k₁ * y) =
        (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ kk * (integersToPeriodRing E ((p : PadicHodge.OE E) ^ c₀ * b₀) * X) := by
      rw [hfy]
      linear_combination (-(integersToPeriodRing E ((p : PadicHodge.OE E) ^ c₀ * b₀))) * eE - (integersToPeriodRing E y) * hscal
    have hXm : X ∈ PadicHodge.FB p (PadicHodge.OE E) (b0 + (((k₁ + s + cN : ℕ) : ℤ) - c₀ - b0)) := by
      rw [hX, Matrix.mul_apply]
      refine sum_mem fun l _ => PadicHodge.mul_mem_scaledAmaxLattice (PadicHodge.FB_le_FB_of_le (hb0 ⟨(i, l), rfl⟩) (hbb (i, l))) ?_
      have := hU g hgU (l, j)
      simpa only [Matrix.sub_apply, Matrix.map_apply] using this
    have hb₀m : integersToPeriodRing E b₀ ∈ PadicHodge.FB p (PadicHodge.OE E) 0 :=
      ⟨algebraMap (PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) (PadicHodge.AmaxWithCoefficients p (PadicHodge.OE E)) (PadicHodge.aR p (PadicHodge.OE E) b₀), by
        rw [zpow_zero, Units.val_one, one_mul]; rfl⟩
    have hpz : ∀ c : ℕ, (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ c = ↑(PadicHodge.primeUnitBmaxPlus p (PadicHodge.OE E) ^ (c : ℤ)) := fun c => by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, PadicHodge.unit_p_val_bmaxPlus]
    have hm1 : integersToPeriodRing E ((p : PadicHodge.OE E) ^ c₀ * b₀) * X ∈ PadicHodge.FB p (PadicHodge.OE E) ((c₀ : ℤ) + (0 + (b0 + (((k₁ + s + cN : ℕ) : ℤ) - c₀ - b0)))) := by
      rw [map_mul, map_pow, map_natCast, mul_assoc, hpz]
      exact (PadicHodge.pU_zpow_mul_mem_FB_add_iff _ _ _).2 (PadicHodge.mul_mem_scaledAmaxLattice hb₀m hXm)
    have hm2 : (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ kk * (integersToPeriodRing E ((p : PadicHodge.OE E) ^ c₀ * b₀) * X) ∈
        PadicHodge.FB p (PadicHodge.OE E) ((kk : ℤ) + ((c₀ : ℤ) + (0 + (b0 + (((k₁ + s + cN : ℕ) : ℤ) - c₀ - b0))))) := by
      rw [hpz]; exact (PadicHodge.pU_zpow_mul_mem_FB_add_iff _ _ _).2 hm1
    have hm3 : PadicHodge.tB p (PadicHodge.OE E) ^ (m + m * (n + 1)) * PadicHodge.rB p (PadicHodge.OE E) (PadicHodge.aR p (PadicHodge.OE E) ((p : PadicHodge.OE E) ^ k₁ * y)) ∈
        PadicHodge.FB p (PadicHodge.OE E) (((kk + k₁) + s + cN : ℕ) : ℤ) := by
      have e := eF
      simp only [integersToPeriodRing, RingHom.comp_apply] at e
      rw [e]
      exact PadicHodge.FB_le_FB_of_le (le_of_eq (by push_cast; ring)) hm2
    have hd := hcN (kk + k₁) s _ hm3
    have hp0 : (p : PadicHodge.OE E) ^ k₁ ≠ 0 := pow_ne_zero _ (fun h0 => (Fact.out : p.Prime).ne_zero (by
      have := congrArg (fun x : PadicHodge.OE E => (x : PadicAlgCl p)) h0
      simpa using this))
    rw [show kk + k₁ + s = k₁ + (kk + s) by ring, pow_add] at hd
    exact (mul_dvd_mul_iff_left hp0).1 hd
  exact rep_of E hE.1 𝒦₁.fixingSubgroup (IntermediateField.fixingSubgroup_isOpen 𝒦₁) (2 * m) (P' * Nm) hMMdet hex hcont

end ArtinAllFieldsProofs.PeriodGaloisAction
