import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.InfinitesimalCharacters
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_comp
open ArtinGalois.Par ArtinGaloisProofs.InducedSatakeParameters

def RealUnitsCharacter (p : ℤ × ℂ) (x : ℝ) : ℂ := (if x < 0 then (p.1 : ℂ) else 1) * ((|x| : ℝ) : ℂ) ^ p.2

theorem CR_mul_add_eq_mul (p q : ℤ × ℂ) {x : ℝ} (hx : x ≠ 0) : RealUnitsCharacter (p.1 * q.1, p.2 + q.2) x = RealUnitsCharacter p x * RealUnitsCharacter q x := by
  have h : ((|x| : ℝ) : ℂ) ≠ 0 := by simpa using hx
  unfold RealUnitsCharacter
  rw [Complex.cpow_add _ _ h]
  split_ifs <;> push_cast <;> ring

theorem realCharacter_eq_CR (e : ℕ) (u : ℂ) {x : ℝ} (hx : x ≠ 0) : ArchimedeanLanglandsParameter.realQuasiCharacter e u x = RealUnitsCharacter ((-1) ^ e, u) x := by
  unfold ArchimedeanLanglandsParameter.realQuasiCharacter RealUnitsCharacter
  rcases lt_or_gt_of_ne hx with h | h
  · simp [h]
  · simp [h, h.not_gt]

theorem exp_inj {s t : ℂ} (h : ∀ r : ℝ, Complex.exp (r * s) = Complex.exp (r * t)) : s = t := by
  have d : ∀ c : ℂ, HasDerivAt (fun r : ℝ => Complex.exp (r * c)) c 0 := fun c => by
    simpa using ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c)).cexp)
  have e : (fun r : ℝ => Complex.exp (r * s)) = fun r : ℝ => Complex.exp (r * t) := funext h
  exact ((e ▸ d s).unique (d t))

theorem CR_injective_of_forall_ne_zero {p q : ℤ × ℂ} (h : ∀ x : ℝ, x ≠ 0 → RealUnitsCharacter p x = RealUnitsCharacter q x) : p = q := by
  refine Prod.ext ?_ (exp_inj fun r => ?_)
  · simpa [RealUnitsCharacter] using h (-1) (by norm_num)
  · have := h (Real.exp r) (Real.exp_pos r).ne'
    simp only [RealUnitsCharacter, (Real.exp_pos r).not_gt, if_false, one_mul, abs_of_pos (Real.exp_pos r)] at this
    rw [Complex.ofReal_exp] at this
    rwa [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])] at this

theorem complexCharacter_add_parameter (p q : ℤ × ℂ) {z : ℂ} (hz : z ≠ 0) :
    ArchimedeanLanglandsParameter.complexQuasiCharacter (p + q).1 (p + q).2 z = ArchimedeanLanglandsParameter.complexQuasiCharacter p.1 p.2 z * ArchimedeanLanglandsParameter.complexQuasiCharacter q.1 q.2 z := by
  have h : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by simpa using hz
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, Prod.fst_add, Prod.snd_add, zpow_add₀ (div_ne_zero hz h), mul_add, Complex.cpow_add _ _ h]
  ring

theorem complexCharacter_parameter_injective {p q : ℤ × ℂ} (h : ∀ z : ℂ, z ≠ 0 → ArchimedeanLanglandsParameter.complexQuasiCharacter p.1 p.2 z = ArchimedeanLanglandsParameter.complexQuasiCharacter q.1 q.2 z) : p = q := by
  have a : ∀ (p : ℤ × ℂ) (r : ℝ), ArchimedeanLanglandsParameter.complexQuasiCharacter p.1 p.2 (Real.exp r) = Complex.exp (r * (2 * p.2)) := fun p r => by
    have n : (Real.exp r : ℂ) ≠ 0 := by simp
    simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos r), div_self n, _root_.one_zpow, one_mul]
    rw [Complex.cpow_def_of_ne_zero n, Complex.ofReal_exp, Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
  have b : ∀ (p : ℤ × ℂ) (r : ℝ), ArchimedeanLanglandsParameter.complexQuasiCharacter p.1 p.2 (Complex.exp (r * Complex.I)) = Complex.exp (r * ((p.1 : ℂ) * Complex.I)) :=
    fun p r => by
      simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one]
      rw [← Complex.exp_int_mul]
      ring_nf
  refine Prod.ext ?_ ?_
  · have e := exp_inj fun r => (b p r).symm.trans ((h _ (Complex.exp_ne_zero _)).trans (b q r))
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero e
  · have e := exp_inj fun r => (a p r).symm.trans ((h _ (by simp)).trans (a q r))
    exact mul_left_cancel₀ two_ne_zero e

theorem prod_complexCharacter₃ {ι : Type} (s : Finset ι) (p : ι → ℤ × ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∏ i ∈ s, ArchimedeanLanglandsParameter.complexQuasiCharacter (p i).1 (p i).2 z = ArchimedeanLanglandsParameter.complexQuasiCharacter (∑ i ∈ s, p i).1 (∑ i ∈ s, p i).2 z := by
  induction s using Finset.induction_on with
  | empty => simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, complexCharacter_add_parameter _ _ hz]

theorem prod_realUnitsCharacter {ι : Type} (s : Finset ι) (p : ι → ℤ × ℂ) {x : ℝ} (hx : x ≠ 0) :
    ∏ i ∈ s, RealUnitsCharacter (p i) x = RealUnitsCharacter (∏ i ∈ s, (p i).1, ∑ i ∈ s, (p i).2) x := by
  induction s using Finset.induction_on with
  | empty => simp [RealUnitsCharacter]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih, ← CR_mul_add_eq_mul _ _ hx]

theorem detR_zero : detReal 0 = (1, 0) := by simp [detReal]

theorem detR_add (P Q : RealParameter₄) : detReal (P + Q) = ((detReal P).1 * (detReal Q).1, (detReal P).2 + (detReal Q).2) := by
  simp [detReal]

theorem detR_sum {ι : Type} (s : Finset ι) (P : ι → RealParameter₄) :
    detReal (∑ i ∈ s, P i) = (∏ i ∈ s, (detReal (P i)).1, ∑ i ∈ s, (detReal (P i)).2) := by
  induction s using Finset.induction_on with
  | empty => simp [detR_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, detR_add, ih, Finset.prod_insert ha, Finset.sum_insert ha]

theorem detR_shift (P : RealParameter₄) (t : ℝ) :
    detReal (P.map fun c => (c.1, c.2 + t)) =
      ((detReal P).1, (detReal P).2 + (((P.map fun c => SymmetricPowerDeduction.RI.dim c.1).sum : ℕ) : ℂ) * t) := by
  induction P using Multiset.induction_on with
  | empty => simp [detReal]
  | cons a P ih =>
    obtain ⟨a1, a2⟩ := a
    simp only [detReal, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Prod.mk.injEq] at ih ⊢
    refine ⟨by rw [ih.1], ?_⟩
    rw [ih.2]
    rcases a1 with b | b <;> simp [SymmetricPowerDeduction.RI.dim] <;> push_cast <;> ring

theorem detC_shift (P : ComplexParameter₅) (t : ℂ) :
    detComplex (P.map fun c => (c.1, c.2 + t)) = ((detComplex P).1, (detComplex P).2 + (P.card : ℂ) * t) := by
  induction P using Multiset.induction_on with
  | empty => simp [detComplex, Prod.ext_iff]
  | cons a P ih =>
    simp only [detComplex] at ih ⊢
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, Multiset.card_cons]
    ext <;> simp <;> push_cast <;> ring

variable {F : Type} [Field F] {n : ℕ} {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)}
  {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {l : Fin n → ℤ} {u : Fin n → ℂ} {e : Fin n → ℕ} {x : ArchimedeanLanglandsParameter.W τ}

theorem conj_x (hx : x.1.val = ⟨0, 0, 1, 0⟩) (z : ℂˣ) :
    ∃ y y' : ArchimedeanLanglandsParameter.W τ, y.1.val = (z : ℂ) ∧ y'.1.val = (starRingEnd ℂ (z : ℂ)) ∧ y * x = x * y' := by
  refine ⟨⟨ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat z, ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup τ _⟩, ⟨ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star z), ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup τ _⟩, rfl, rfl,
    Subtype.ext ?_⟩
  have ex : x.1 = ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit := Units.ext (hx.trans (by rfl))
  show ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat z * x.1 = x.1 * ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star z)
  rw [ex, ArchimedeanWeilGroup.WeilGroupStructure.j_mul, star_star]

theorem has_neg (hx : x.1.val = ⟨0, 0, 1, 0⟩) (hW : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u) :
    Has a (Finset.univ.val.map fun i => (-l i, u i)) := by
  let E : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    { a x with
      invFun := a x⁻¹
      left_inv := fun v => by
        show a x⁻¹ (a x v) = v
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      right_inv := fun v => by
        show a x (a x⁻¹ v) = v
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] }
  refine ⟨Fin n, inferInstance, b.map E, fun i => -l i, u, fun y z i hy => ?_, rfl⟩
  have hz : z ≠ 0 := by
    rintro rfl
    exact y.1.ne_zero (hy.trans (by ext <;> rfl))
  obtain ⟨y1, y', h1, h2, h3⟩ := conj_x hx (Units.mk0 z hz)
  obtain rfl : y1 = y := Subtype.ext (Units.ext (h1.trans hy.symm))
  show a y1 (a x (b i)) = _ • a x (b i)
  rw [← Module.End.mul_apply, ← map_mul, h3, map_mul, Module.End.mul_apply, hW.1 y' _ i h2, map_smul]
  simp [complexCharacter_conj₄ _ _ hz]

end ArtinGaloisProofs.e_comp
