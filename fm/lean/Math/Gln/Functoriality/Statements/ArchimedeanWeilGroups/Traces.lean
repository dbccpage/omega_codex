import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ParameterAlgebra
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
section
open NumberField Matrix Complex
open scoped Quaternion Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.ParameterTraces₂
open AutomorphicRepresentationsGL (restrictRealParameterToComplex weilInductionComplexReal)
open SymmetricPowerDeduction (RI)
open ArchimedeanWeilGroup.ParameterAlgebra ArchimedeanWeilGroup.WeilGroupStructure
def zq (x : ℍˣ) : ℂ := ⟨x.val.re, x.val.imI⟩
theorem zq_ne_zero_of_inC {x : ℍˣ} (h : InC x) : zq x ≠ 0 := by
  obtain ⟨z, -, e⟩ := exists_eq_complexUnitToQuat_of_inC h
  rw [zq, ← e]; exact z.ne_zero
theorem norm_complexPart_of_inC {x : ℍˣ} (h : InC x) : ‖zq x‖ = ‖x.val‖ := by
  obtain ⟨z, rfl, e⟩ := exists_eq_complexUnitToQuat_of_inC h
  rw [zq, ← e, norm_complexUnitToQuat]
theorem norm_pos (x : ℍˣ) : 0 < ‖x.val‖ := norm_pos_iff.2 x.ne_zero
theorem cpow_sum {r : ℝ} (hr : 0 < r) (u v : ℂ) : (r : ℂ) ^ (2 * (u + v)) = (r : ℂ) ^ (2 * u) * (r : ℂ) ^ (2 * v) := by
  rw [← cpow_add _ _ (ofReal_ne_zero.2 hr.ne'), mul_add]
theorem complexChar_add_eq_mul {z : ℂ} (hz : z ≠ 0) (l l' : ℤ) (u u' : ℂ) :
    ArchimedeanLanglandsParameter.complexQuasiCharacter (l + l') (u + u') z = ArchimedeanLanglandsParameter.complexQuasiCharacter l u z * ArchimedeanLanglandsParameter.complexQuasiCharacter l' u' z := by
  have h : 0 < ‖z‖ := norm_pos_iff.2 hz
  have w : z / ‖z‖ ≠ 0 := div_ne_zero hz (ofReal_ne_zero.2 h.ne')
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  rw [zpow_add₀ w, cpow_sum h]
  ring
theorem complexChar_add_real_eq_norm_mul {z : ℂ} (hz : z ≠ 0) (l : ℤ) (u : ℂ) (s : ℝ) :
    ArchimedeanLanglandsParameter.complexQuasiCharacter l (u + s) z = ((‖z‖ ^ (2 * s) : ℝ) : ℂ) * ArchimedeanLanglandsParameter.complexQuasiCharacter l u z := by
  have h : 0 < ‖z‖ := norm_pos_iff.2 hz
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  rw [cpow_sum h, ofReal_cpow h.le]
  push_cast
  ring
theorem complexTrace_add₂ (φ ψ : ComplexParameter₄) : trC (φ + ψ) = trC φ + trC ψ := by
  funext x; simp [trC]
theorem complexTrace_zero₂ : trC 0 = 0 := by funext x; simp [trC]
theorem complexTrace_singleton (a : ℤ × ℂ) (x : ℍˣ) : trC {a} x = ArchimedeanLanglandsParameter.complexQuasiCharacter a.1 a.2 (zq x) := by simp [trC, zq]
theorem complexTrace_tensor_singleton {x : ℍˣ} (h : InC x) (a b : ℤ × ℂ) : trC (tensorComplexParameter₂ {a} {b}) x = trC {a} x * trC {b} x := by
  rw [tensorComplexParameter_singleton_singleton, complexTrace_singleton, complexTrace_singleton, complexTrace_singleton]
  exact complexChar_add_eq_mul (zq_ne_zero_of_inC h) _ _ _ _
theorem trC_tenC_eq_mul (φ ψ : ComplexParameter₄) (x : ℍˣ) (h : InC x) : trC (tensorComplexParameter₂ φ ψ) x = trC φ x * trC ψ x := by
  induction φ using Multiset.induction_on with
  | empty => simp [tenC_zero_left, complexTrace_zero₂]
  | cons a φ ih =>
    rw [← Multiset.singleton_add, tenC_add_left, complexTrace_add₂, complexTrace_add₂, Pi.add_apply, Pi.add_apply, ih, add_mul]
    congr 1
    clear ih
    induction ψ using Multiset.induction_on with
    | empty => simp [tensorComplexParameter_zero_right₂, complexTrace_zero₂]
    | cons b ψ ih =>
      rw [← Multiset.singleton_add, tensorComplexParameter_add_right₂, complexTrace_add₂, complexTrace_add₂, Pi.add_apply, Pi.add_apply, ih, mul_add, complexTrace_tensor_singleton h]
theorem complexTrace_shift (s : ℝ) (φ : ComplexParameter₄) (x : ℍˣ) (h : InC x) :
    trC (shC s φ) x = ((‖x.val‖ ^ (2 * s) : ℝ) : ℂ) * trC φ x := by
  induction φ using Multiset.induction_on with
  | empty => simp [shC, trC]
  | cons a φ ih =>
    have e : shC s (a ::ₘ φ) = {(a.1, a.2 + s)} + shC s φ := by simp [shC]
    rw [e, ← Multiset.singleton_add, complexTrace_add₂, complexTrace_add₂, Pi.add_apply, Pi.add_apply, ih, mul_add, complexTrace_singleton, complexTrace_singleton,
      complexChar_add_real_eq_norm_mul (zq_ne_zero_of_inC h), norm_complexPart_of_inC h]
theorem complexTrace_one_eq_card (φ : ComplexParameter₄) : trC φ 1 = φ.card := by
  have e : zq 1 = 1 := by apply Complex.ext <;> simp [zq]
  induction φ using Multiset.induction_on with
  | empty => simp [trC]
  | cons a φ ih =>
    rw [← Multiset.singleton_add, complexTrace_add₂, Pi.add_apply, ih, complexTrace_singleton, e]
    simp [ArchimedeanLanglandsParameter.complexQuasiCharacter, add_comm]
def traceOnJCoset (r : ℝ) (a : RI × ℝ) : ℂ := Sum.elim (fun c : Bool × ℝ => (-1 : ℂ) ^ c.1.toNat * (r : ℂ) ^ (2 * (a.2 + c.2 * I))) (fun _ => 0) a.1
theorem gJ_inl_eq (r : ℝ) (e : Bool) (s x : ℝ) : traceOnJCoset r (.inl (e, s), x) = (-1 : ℂ) ^ e.toNat * (r : ℂ) ^ (2 * ((x : ℂ) + s * I)) := rfl
theorem realTrace_eq_complexTrace_of_inC {x : ℍˣ} (h : InC x) (φ : RealParameter₃) : trR φ x = trC (restrictRealParameterToComplex φ) x := if_pos h
theorem realTrace_of_not_inC {x : ℍˣ} (h : ¬ InC x) (φ : RealParameter₃) : trR φ x = (φ.map (traceOnJCoset ‖x.val‖)).sum := if_neg h
theorem realTrace_add (φ ψ : RealParameter₃) : trR (φ + ψ) = trR φ + trR ψ := by
  funext x
  by_cases h : InC x
  · simp only [Pi.add_apply, realTrace_eq_complexTrace_of_inC h, res_add, complexTrace_add₂]
  · simp only [Pi.add_apply, realTrace_of_not_inC h, Multiset.map_add, Multiset.sum_add]
theorem realTrace_zero : trR 0 = 0 := by
  funext x
  by_cases h : InC x
  · simp [realTrace_eq_complexTrace_of_inC h, res_zero, complexTrace_zero₂]
  · simp [realTrace_of_not_inC h]
theorem sum_gJ_D_eq_zero {r : ℝ} (k : ℕ) (t y : ℝ) : (((RI.D k t).map fun c => (c, y)).map (traceOnJCoset r)).sum = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [D_zero]; simp [traceOnJCoset]
  · rw [D_pos h]; simp [traceOnJCoset]
theorem sum_gJ_tenR_singleton {r : ℝ} (hr : 0 < r) (a b : RI × ℝ) : ((tensorRealParameter₂ {a} {b}).map (traceOnJCoset r)).sum = traceOnJCoset r a * traceOnJCoset r b := by
  rw [tensorRealParameter_singleton_singleton]
  obtain ⟨c | c, x⟩ := a <;> obtain ⟨d | d, y⟩ := b
  · obtain ⟨e, s⟩ := c
    obtain ⟨f, t⟩ := d
    show ((({.inl (xor e f, s + t)} : Multiset RI).map _).map (traceOnJCoset r)).sum = _
    have : ((x + y : ℝ) : ℂ) + ((s + t : ℝ) : ℂ) * I = ((x : ℂ) + s * I) + ((y : ℂ) + t * I) := by push_cast; ring
    rw [Multiset.map_singleton, Multiset.map_singleton, Multiset.sum_singleton, gJ_inl_eq, gJ_inl_eq, gJ_inl_eq, this, cpow_sum hr]
    generalize (r : ℂ) ^ (2 * ((x : ℂ) + s * I)) = A
    generalize (r : ℂ) ^ (2 * ((y : ℂ) + t * I)) = B
    cases e <;> cases f <;> simp
  · show ((({.inr (d.1, c.2 + d.2)} : Multiset RI).map _).map (traceOnJCoset r)).sum = _
    simp [traceOnJCoset]
  · show ((({.inr (c.1, c.2 + d.2)} : Multiset RI).map _).map (traceOnJCoset r)).sum = _
    simp [traceOnJCoset]
  · show (((RI.D _ _ + RI.D _ _).map _).map (traceOnJCoset r)).sum = _
    rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, sum_gJ_D_eq_zero, sum_gJ_D_eq_zero]
    simp [traceOnJCoset]
theorem sum_gJ_tenR_eq_mul {r : ℝ} (hr : 0 < r) (φ ψ : RealParameter₃) :
    ((tensorRealParameter₂ φ ψ).map (traceOnJCoset r)).sum = (φ.map (traceOnJCoset r)).sum * (ψ.map (traceOnJCoset r)).sum := by
  induction φ using Multiset.induction_on with
  | empty => simp [tR_zero_l]
  | cons a φ ih =>
    rw [← Multiset.singleton_add, tR_add_l, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, ih, add_mul]
    congr 1
    clear ih
    induction ψ using Multiset.induction_on with
    | empty => simp [tR_zero_r]
    | cons b ψ ih =>
      rw [← Multiset.singleton_add, tR_add_r, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, ih, mul_add, sum_gJ_tenR_singleton hr]
      simp
theorem trR_tenR_eq_mul (φ ψ : RealParameter₃) (x : ℍˣ) : trR (tensorRealParameter₂ φ ψ) x = trR φ x * trR ψ x := by
  by_cases h : InC x
  · rw [realTrace_eq_complexTrace_of_inC h, realTrace_eq_complexTrace_of_inC h, realTrace_eq_complexTrace_of_inC h, resRC_tenR, trC_tenC_eq_mul _ _ _ h]
  · rw [realTrace_of_not_inC h, realTrace_of_not_inC h, realTrace_of_not_inC h, sum_gJ_tenR_eq_mul (norm_pos x)]
theorem realTrace_weilInduction_of_not_inC (φ : ComplexParameter₄) (x : ℍˣ) (h : ¬ InC x) : trR (weilInductionComplexReal φ) x = 0 := by
  rw [realTrace_of_not_inC h]
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ ih =>
    rw [← Multiset.singleton_add, ind_add, Multiset.map_add, Multiset.sum_add, ih, ind_single, sum_gJ_D_eq_zero, add_zero]
theorem res_sh (s : ℝ) (φ : RealParameter₃) : restrictRealParameterToComplex (shR s φ) = shC s (restrictRealParameterToComplex φ) := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ ih =>
    have e : shR s (a ::ₘ φ) = {(a.1, a.2 + s)} + shR s φ := by simp [shR]
    have f : shC s (restrictRealParameterToComplex {a} + restrictRealParameterToComplex φ) = shC s (restrictRealParameterToComplex {a}) + shC s (restrictRealParameterToComplex φ) := Multiset.map_add ..
    rw [e, res_add, ih, ← Multiset.singleton_add, res_add, f]
    congr 1
    obtain ⟨c | c, x⟩ := a
    · simp only [res_inl, shC, Multiset.map_singleton]
      exact pr rfl (by push_cast; ring)
    · simp only [res_inr, shC, pair, Multiset.map_add, Multiset.map_singleton]
      exact congrArg₂ (· + ·) (pr rfl (by push_cast; ring)) (pr rfl (by push_cast; ring))
theorem realTrace_shift (s : ℝ) (φ : RealParameter₃) (x : ℍˣ) : trR (shR s φ) x = ((‖x.val‖ ^ (2 * s) : ℝ) : ℂ) * trR φ x := by
  by_cases h : InC x
  · rw [realTrace_eq_complexTrace_of_inC h, realTrace_eq_complexTrace_of_inC h, res_sh, complexTrace_shift _ _ _ h]
  · rw [realTrace_of_not_inC h, realTrace_of_not_inC h, shR, Multiset.map_map, ← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    have r := norm_pos x
    obtain ⟨⟨e, t⟩ | c, y⟩ := a
    · have : ((y + s : ℝ) : ℂ) + t * I = (s : ℂ) + ((y : ℂ) + t * I) := by push_cast; ring
      have f : ((2 * s : ℝ) : ℂ) = 2 * (s : ℂ) := by push_cast; rfl
      show traceOnJCoset _ (.inl (e, t), y + s) = _ * traceOnJCoset _ (.inl (e, t), y)
      rw [gJ_inl_eq, gJ_inl_eq, this, cpow_sum r, ofReal_cpow r.le, f]
      ring
    · simp [traceOnJCoset]
theorem realTrace_one_eq_dim (φ : RealParameter₃) : trR φ 1 = dimR φ := by
  have h : InC 1 := by simp [InC]
  rw [realTrace_eq_complexTrace_of_inC h, complexTrace_one_eq_card, card_res]
theorem realTrace_replicate (n : ℕ) (p : RI × ℝ) (x : ℍˣ) : trR (Multiset.replicate n p) x = n * trR {p} x := by
  induction n with
  | zero => simp [realTrace_zero]
  | succ n ih =>
    rw [Multiset.replicate_succ, ← Multiset.singleton_add, realTrace_add, Pi.add_apply, ih]
    push_cast
    ring
theorem trR_artR (a b : ℕ) (x : ℍˣ) : trR (artinRealParameter₂ a b) x = if InC x then ((a : ℂ) + b) else (a : ℂ) - b := by
  rw [artinRealParameter₂, realTrace_add, Pi.add_apply, realTrace_replicate, realTrace_replicate]
  by_cases h : InC x
  · rw [if_pos h, realTrace_eq_complexTrace_of_inC h, realTrace_eq_complexTrace_of_inC h, res_inl, res_inl, complexTrace_singleton]
    simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  · rw [if_neg h, realTrace_of_not_inC h, realTrace_of_not_inC h]
    simp [traceOnJCoset, sub_eq_add_neg]
end ArchimedeanWeilGroup.ParameterTraces₂
end
end
section
open NumberField Matrix Complex
open scoped Quaternion Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.ParameterTraces
open AutomorphicRepresentationsGL (restrictRealParameterToComplex weilInductionComplexReal)
open SymmetricPowerDeduction (RI)
open ArchimedeanWeilGroup.ParameterAlgebra ArchimedeanWeilGroup.ParameterTraces₂ ArchimedeanWeilGroup.WeilGroupStructure
theorem sum_count {α : Type} (S : Finset α) (φ : Multiset α) (hS : ∀ a ∈ φ, a ∈ S) (g : α → ℂ) :
    (φ.map g).sum = ∑ a ∈ S, (φ.count a : ℂ) * g a := by
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (fun a ha => hS a (Multiset.mem_toFinset.1 ha)) fun a _ ha => ?_
  rw [Multiset.count_eq_zero_of_notMem fun h => ha (Multiset.mem_toFinset.2 h)]
  simp
theorem indep {α : Type} (f : α → (ℂˣ →* ℂ)) (hf : Function.Injective f) (φ ψ : Multiset α)
    (h : ∀ z, (φ.map fun a => f a z).sum = (ψ.map fun a => f a z).sum) : φ = ψ := by
  have li := (linearIndependent_monoidHom ℂˣ ℂ).comp f hf
  have m1 : ∀ a ∈ φ, a ∈ (φ + ψ).toFinset := fun a ha => Multiset.mem_toFinset.2 (Multiset.mem_add.2 (.inl ha))
  have m2 : ∀ a ∈ ψ, a ∈ (φ + ψ).toFinset := fun a ha => Multiset.mem_toFinset.2 (Multiset.mem_add.2 (.inr ha))
  have key := linearIndependent_iff'.1 li (φ + ψ).toFinset (fun a => (φ.count a : ℂ) - ψ.count a) (by
    funext z
    have e := h z
    rw [sum_count _ φ m1, sum_count _ ψ m2] at e
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.2 e)
  ext a
  by_cases ha : a ∈ (φ + ψ).toFinset
  · exact_mod_cast sub_eq_zero.1 (key a ha)
  · rw [Multiset.count_eq_zero_of_notMem fun c => ha (m1 a c), Multiset.count_eq_zero_of_notMem fun c => ha (m2 a c)]
theorem complexChar_mul_arg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (l : ℤ) (u : ℂ) :
    ArchimedeanLanglandsParameter.complexQuasiCharacter l u (z * w) = ArchimedeanLanglandsParameter.complexQuasiCharacter l u z * ArchimedeanLanglandsParameter.complexQuasiCharacter l u w := by
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, norm_mul, ofReal_mul]
  rw [mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), mul_div_mul_comm, mul_zpow]
  ring
def chH (a : ℤ × ℂ) : ℂˣ →* ℂ where
  toFun z := ArchimedeanLanglandsParameter.complexQuasiCharacter a.1 a.2 z
  map_one' := by simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  map_mul' z w := by simpa using complexChar_mul_arg z.ne_zero w.ne_zero a.1 a.2
theorem complexCharHom_apply (a : ℤ × ℂ) (z : ℂˣ) : chH a z = ArchimedeanLanglandsParameter.complexQuasiCharacter a.1 a.2 z := rfl
theorem complexCharHom_injective : Function.Injective chH := fun a b h => by
  obtain ⟨e, f⟩ := AutomorphicRepresentationsGL.complexCharacter_injective (k := a.1) (u := a.2) (k' := b.1) (u' := b.2) fun z => DFunLike.congr_fun h z
  exact Prod.ext e f
theorem zq_unitC_eq (z : ℂˣ) : zq (complexUnitToQuat z) = z := by apply Complex.ext <;> simp [zq]
theorem complexTrace_complexUnitToQuat (φ : ComplexParameter₄) (z : ℂˣ) : trC φ (complexUnitToQuat z) = (φ.map fun a => chH a z).sum := by
  show (φ.map fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter a.1 a.2 (zq (complexUnitToQuat z))).sum = _
  rw [zq_unitC_eq]; rfl
theorem eq_of_complexTrace_eq (φ ψ : ComplexParameter₄) (h : ∀ x, InC x → trC φ x = trC ψ x) : φ = ψ :=
  indep chH complexCharHom_injective φ ψ fun z => by rw [← complexTrace_complexUnitToQuat, ← complexTrace_complexUnitToQuat]; exact h _ (inC_complexUnitToQuat z)
def pa (e : Bool) (a : RI × ℝ) : Multiset ℂ :=
  Sum.elim (fun c : Bool × ℝ => if c.1 = e then {(a.2 : ℂ) + c.2 * I} else 0) (fun _ => 0) a.1
def qa (a : RI × ℝ) : Multiset (ℕ+ × ℂ) := Sum.elim (fun _ => 0) (fun c : ℕ+ × ℝ => {(c.1, (a.2 : ℂ) + c.2 * I)}) a.1
def OneDimensionalParts (e : Bool) (φ : RealParameter₃) : Multiset ℂ := φ.bind (pa e)
def TwoDimensionalParts (φ : RealParameter₃) : Multiset (ℕ+ × ℂ) := φ.bind qa
def ba (e : Bool) (u : ℂ) : RI × ℝ := (.inl (e, u.im), u.re)
def bq (p : ℕ+ × ℂ) : RI × ℝ := (.inr (p.1, p.2.im), p.2.re)
theorem rebuild1 (a : RI × ℝ) : {a} = (pa false a).map (ba false) + (pa true a).map (ba true) + (qa a).map bq := by
  obtain ⟨⟨e, t⟩ | ⟨k, t⟩, x⟩ := a
  · cases e <;> simp [pa, qa, ba, bq]
  · simp [pa, qa, bq]
theorem rebuild (φ : RealParameter₃) : φ = (OneDimensionalParts false φ).map (ba false) + (OneDimensionalParts true φ).map (ba true) + (TwoDimensionalParts φ).map bq := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ ih =>
    calc a ::ₘ φ = {a} + φ := (Multiset.singleton_add ..).symm
      _ = _ + _ := congrArg₂ (· + ·) (rebuild1 a) ih
      _ = _ := by
        simp only [OneDimensionalParts, TwoDimensionalParts, Multiset.cons_bind, Multiset.map_add]
        abel
theorem res_pos (φ : RealParameter₃) : (restrictRealParameterToComplex φ).filter (fun p => 0 < p.1) = (TwoDimensionalParts φ).map fun p => (((p.1 : ℕ) : ℤ), p.2) := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ ih =>
    rw [← Multiset.singleton_add, res_add, Multiset.filter_add, ih]
    simp only [TwoDimensionalParts, Multiset.add_bind, Multiset.singleton_bind, Multiset.map_add]
    congr 1
    obtain ⟨c | ⟨k, t⟩, x⟩ := a
    · rw [res_inl]; simp [qa]
    · have hk : ¬ (((k : ℕ) : ℤ) < 0) := by omega
      rw [res_inr, pair, Multiset.filter_add]
      simp [qa, Multiset.filter_singleton, hk]
theorem filter_restrict_weight_zero_eq_parts (φ : RealParameter₃) : ((restrictRealParameterToComplex φ).filter (fun p => p.1 = 0)).map Prod.snd = OneDimensionalParts false φ + OneDimensionalParts true φ := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ ih =>
    rw [← Multiset.singleton_add, res_add, Multiset.filter_add, Multiset.map_add, ih]
    simp only [OneDimensionalParts, Multiset.add_bind, Multiset.singleton_bind]
    rw [add_add_add_comm]
    congr 1
    obtain ⟨⟨e, t⟩ | ⟨k, t⟩, x⟩ := a
    · rw [res_inl]; cases e <;> simp [pa, Multiset.filter_singleton]
    · rw [res_inr, pair, Multiset.filter_add]
      simp [pa, Multiset.filter_singleton]
theorem sum_traceOnJCoset (r : ℝ) (φ : RealParameter₃) : (φ.map (traceOnJCoset r)).sum =
    ((OneDimensionalParts false φ).map fun u => (r : ℂ) ^ (2 * u)).sum - ((OneDimensionalParts true φ).map fun u => (r : ℂ) ^ (2 * u)).sum := by
  induction φ using Multiset.induction_on with
  | empty => simp [OneDimensionalParts]
  | cons a φ ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    simp only [OneDimensionalParts, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add]
    have : traceOnJCoset r a = ((pa false a).map fun u => (r : ℂ) ^ (2 * u)).sum - ((pa true a).map fun u => (r : ℂ) ^ (2 * u)).sum := by
      obtain ⟨⟨e, t⟩ | ⟨k, t⟩, x⟩ := a
      · rw [gJ_inl_eq]; cases e <;> simp [pa]
      · simp [traceOnJCoset, pa]
    rw [this]
    ring
theorem complexCharHom_zero_apply (u : ℂ) (z : ℂˣ) : chH (0, u) z = (‖(z : ℂ)‖ : ℂ) ^ (2 * u) := by simp [complexCharHom_apply, ArchimedeanLanglandsParameter.complexQuasiCharacter]
theorem eq_of_realTrace_eq (φ ψ : RealParameter₃) (h : ∀ x, InC x ∨ InJ x → trR φ x = trR ψ x) : φ = ψ := by
  have hr : restrictRealParameterToComplex φ = restrictRealParameterToComplex ψ := eq_of_complexTrace_eq _ _ fun x hx => by
    rw [← realTrace_eq_complexTrace_of_inC hx, ← realTrace_eq_complexTrace_of_inC hx]; exact h x (.inl hx)
  have hq : TwoDimensionalParts φ = TwoDimensionalParts ψ := by
    refine Multiset.map_injective (f := fun p : ℕ+ × ℂ => (((p.1 : ℕ) : ℤ), p.2)) (fun p q e => ?_) ?_
    · have e1 : ((p.1 : ℕ) : ℤ) = (q.1 : ℕ) := congrArg Prod.fst e
      have e2 : p.2 = q.2 := congrArg (fun w : ℤ × ℂ => w.2) e
      exact Prod.ext (PNat.coe_injective (by exact_mod_cast e1)) e2
    · rw [← res_pos, ← res_pos, hr]
  have h2 : OneDimensionalParts false φ + OneDimensionalParts true φ = OneDimensionalParts false ψ + OneDimensionalParts true ψ := by rw [← filter_restrict_weight_zero_eq_parts, ← filter_restrict_weight_zero_eq_parts, hr]
  have h1 : OneDimensionalParts false φ + OneDimensionalParts true ψ = OneDimensionalParts false ψ + OneDimensionalParts true φ := by
    refine indep (fun u => chH (0, u)) (fun u v e => congrArg Prod.snd (complexCharHom_injective e)) _ _ fun z => ?_
    have hx : InJ (complexUnitToQuat z * quatJUnit) := inJ_complexUnitToQuat_mul_quatJUnit z
    have hn : ¬ InC (complexUnitToQuat z * quatJUnit) := fun c => not_both c hx
    have e := h _ (.inr hx)
    have hz : ‖(complexUnitToQuat z * quatJUnit).val‖ = ‖(z : ℂ)‖ := by rw [Units.val_mul, norm_mul, norm_complexUnitToQuat, norm_j, mul_one]
    rw [realTrace_of_not_inC hn, realTrace_of_not_inC hn, sum_traceOnJCoset, sum_traceOnJCoset, hz] at e
    simp only [Multiset.map_add, Multiset.sum_add, complexCharHom_zero_apply]
    linear_combination e
  have hf : OneDimensionalParts false φ = OneDimensionalParts false ψ := by
    ext u
    have a1 := congrArg (Multiset.count u) h1
    have a2 := congrArg (Multiset.count u) h2
    simp only [Multiset.count_add] at a1 a2
    omega
  have ht : OneDimensionalParts true φ = OneDimensionalParts true ψ := by
    ext u
    have a1 := congrArg (Multiset.count u) h1
    have a2 := congrArg (Multiset.count u) h2
    simp only [Multiset.count_add] at a1 a2
    omega
  exact (rebuild φ).trans (by rw [hf, ht, hq]; exact (rebuild ψ).symm)
end ArchimedeanWeilGroup.ParameterTraces
end
end
