import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ModelDefs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.In
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
variable {k : Type} [Field k] [NumberField k]
def heckeInfinitePlaceComponent (Ω : Hecke k) (c : kˣ) (w : InfinitePlace k) : ℂ :=
  if h : w.IsReal then (Ω.re ⟨w, h⟩ (Units.map (reE ⟨w, h⟩).toMonoidHom c) : ℂˣ)
  else (Ω.co ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩
    (Units.map (coE ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩).toMonoidHom c) : ℂˣ)
def iV (Ω : Hecke k) (c : kˣ) (v : AdelicSymplecticBasics.Pl k) : ℂ := (Ω.loc v (Units.map (AdelicSymplecticBasics.toV v).toMonoidHom c) : ℂˣ)
theorem localComponent_principalIdele₂ (c : kˣ) (v : AdelicSymplecticBasics.Pl k) : RankinSelbergTheory.EisensteinWhittakerGL2.evU v (principalIdele₂ k c).2 = Units.map (AdelicSymplecticBasics.toV v).toMonoidHom c := by
  apply Units.ext
  rfl
theorem re_prod (Ω : Hecke k) (x : RP k → ℝˣ) : Ω.χ ((x, 1), 1) = ∏ w, Ω.re w (x w) := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle x]
  exact map_prod (Ω.χ.comp ((MonoidHom.inl _ _).comp (MonoidHom.inl _ _))) _ _
theorem co_prod (Ω : Hecke k) (x : CP k → ℂˣ) : Ω.χ ((1, x), 1) = ∏ w, Ω.co w (x w) := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle x]
  exact map_prod (Ω.χ.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _))) _ _
theorem inf_split (Ω : Hecke k) (c : kˣ) : (Ω.χ ((principalIdele₂ k c).1, 1) : ℂ) = ∏ w, heckeInfinitePlaceComponent Ω c w := by
  have e : ((principalIdele₂ k c).1, (1 : (FiniteAdeles₄ k)ˣ)) = ((((principalIdele₂ k c).1.1, 1), 1) : IdeleGroup₃ k) * (((1, (principalIdele₂ k c).1.2), 1) : IdeleGroup₃ k) :=
    Prod.ext (Prod.ext (mul_one _).symm (one_mul _).symm) (one_mul _).symm
  rw [e, map_mul, re_prod, co_prod, AutomorphicRepresentationsGL.prod_inf (heckeInfinitePlaceComponent Ω c), Units.val_mul, Units.coe_prod, Units.coe_prod]
  refine congrArg₂ _ (Finset.prod_congr rfl fun w _ => ?_) (Finset.prod_congr rfl fun w _ => ?_)
  · rw [heckeInfinitePlaceComponent, dif_pos w.2]; rfl
  · rw [heckeInfinitePlaceComponent, dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 w.2)]; rfl
theorem prodF (Ω : Hecke k) (c : kˣ) : (Function.mulSupport (iV Ω c)).Finite ∧ (∏ᶠ v, iV Ω c v) * ∏ w, heckeInfinitePlaceComponent Ω c w = 1 := by
  obtain ⟨h1, h2⟩ := RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.finChar1 Ω (principalIdele₂ k c).2
  simp only [localComponent_principalIdele₂] at h1 h2
  refine ⟨h1, ?_⟩
  show (∏ᶠ v, ((Ω.loc v (Units.map (AdelicSymplecticBasics.toV v).toMonoidHom c) : ℂˣ) : ℂ)) * _ = 1
  rw [← h2, ← inf_split, ← Units.val_mul, ← map_mul, show ((1, (principalIdele₂ k c).2) * ((principalIdele₂ k c).1, 1) : IdeleGroup₃ k) = principalIdele₂ k c from
    Prod.ext (one_mul _) (mul_one _), Ω.triv]
  rfl
end CompletedLFunctionTheory.In
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.In
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open SymmetricPowerDeduction (RI)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ dimR tensorRealParameter₂)
open AdmissibleField.In (tenC)
def fR (ε : ℂ) (l : ℝ) (a : RI × ℝ) : ℂ := Sum.elim
  (fun p : Bool × ℝ => ε ^ p.1.toNat * Complex.exp (l * (a.2 + p.2 * I)))
  (fun p : ℕ+ × ℝ => ε ^ ((p.1 : ℕ) + 1) * Complex.exp (l * (2 * (a.2 + p.2 * I)))) a.1
theorem dim_inl (p) : RI.dim (Sum.inl p) = 1 := rfl
theorem dim_inr (p) : RI.dim (Sum.inr p) = 2 := rfl
theorem prod_map_bind_single {A : Type} (T : A → A → Multiset A) (d : A → ℕ) (f : A → ℂ)
    (h : ∀ a b, ((T a b).map f).prod = f a ^ d b * f b ^ d a) (a : A) (ψ : Multiset A) :
    ((ψ.bind fun b => T a b).map f).prod = f a ^ (ψ.map d).sum * (ψ.map f).prod ^ d a := by
  induction ψ using Multiset.induction_on with
  | empty => simp
  | cons b ψ ih =>
    simp only [Multiset.cons_bind, Multiset.map_add, Multiset.prod_add, ih, h, Multiset.map_cons, Multiset.sum_cons,
      Multiset.prod_cons, pow_add, mul_pow]
    ring
theorem prod_map_bind_bind {A : Type} (T : A → A → Multiset A) (d : A → ℕ) (f : A → ℂ)
    (h : ∀ a b, ((T a b).map f).prod = f a ^ d b * f b ^ d a) (φ ψ : Multiset A) :
    ((φ.bind fun a => ψ.bind fun b => T a b).map f).prod = (φ.map f).prod ^ (ψ.map d).sum * (ψ.map f).prod ^ (φ.map d).sum := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a φ ih =>
    simp only [Multiset.cons_bind, Multiset.map_add, Multiset.prod_add, ih, prod_map_bind_single T d f h, Multiset.map_cons, Multiset.sum_cons,
      Multiset.prod_cons, pow_add, mul_pow]
    ring
theorem fR_D {ε : ℂ} (l : ℝ) (k : ℕ) (y t : ℝ) :
    (((RI.D k y).map fun c => (c, t)).map (fR ε l)).prod = ε ^ (k + 1) * Complex.exp (l * (2 * (t + y * I))) := by
  by_cases h : 0 < k
  · simp [RI.D, h, fR]
  · obtain rfl : k = 0 := by omega
    simp only [RI.D, lt_irrefl, dite_false, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, fR, Sum.elim_inl]
    rw [show Complex.exp (l * (2 * (t + y * I))) = Complex.exp (l * (t + y * I)) * Complex.exp (l * (t + y * I)) by
      rw [← Complex.exp_add]; congr 1; ring]
    simp only [Bool.toNat_false, Bool.toNat_true, pow_zero, pow_one, zero_add]
    ring
theorem prod_realScalingFactor_tensor {ε : ℂ} (e : ε ^ 2 = 1) (l : ℝ) (a b : RI × ℝ) :
    (((RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)).map (fR ε l)).prod = fR ε l a ^ b.1.dim * fR ε l b ^ a.1.dim := by
  have ev : ∀ j : ℕ, ε ^ (2 * j) = 1 := fun j => by rw [pow_mul, e, one_pow]
  have ex : ∀ t p t' q : ℝ, Complex.exp (l * (((t + t' : ℝ) : ℂ) + ((p + q : ℝ) : ℂ) * I)) =
      Complex.exp (l * (t + p * I)) * Complex.exp (l * (t' + q * I)) := fun t p t' q => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have s2 : ∀ u : ℂ, Complex.exp (l * (2 * u)) = Complex.exp (l * u) ^ 2 := fun u => by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have ev2 : ∀ j : ℕ, (ε ^ j) ^ 2 = 1 := fun j => by rw [← pow_mul, mul_comm, ev]
  obtain ⟨a | a, t⟩ := a <;> obtain ⟨b | b, t'⟩ := b
  · obtain ⟨x, p⟩ := a; obtain ⟨y, q⟩ := b
    simp only [RI.realWeilTensorDecomposition, dim_inl, Multiset.map_singleton, Multiset.prod_singleton, fR, Sum.elim_inl, pow_one, ex]
    have key : ε ^ (xor x y).toNat = ε ^ x.toNat * ε ^ y.toNat := by
      cases x <;> cases y <;> simp <;> rw [← pow_two, e]
    rw [key]; ring
  · obtain ⟨x, p⟩ := a; obtain ⟨m, q⟩ := b
    simp only [RI.realWeilTensorDecomposition, dim_inl, dim_inr, Multiset.map_singleton, Multiset.prod_singleton, fR, Sum.elim_inl, Sum.elim_inr,
      pow_one, s2, ex]
    linear_combination (-(ε ^ ((m : ℕ) + 1) * Complex.exp (l * (t + p * I)) ^ 2 * Complex.exp (l * (t' + q * I)) ^ 2)) * ev2 x.toNat
  · obtain ⟨m, p⟩ := a; obtain ⟨x, q⟩ := b
    simp only [RI.realWeilTensorDecomposition, dim_inl, dim_inr, Multiset.map_singleton, Multiset.prod_singleton, fR, Sum.elim_inl, Sum.elim_inr,
      pow_one, s2, ex]
    linear_combination (-(ε ^ ((m : ℕ) + 1) * Complex.exp (l * (t + p * I)) ^ 2 * Complex.exp (l * (t' + q * I)) ^ 2)) * ev2 x.toNat
  · obtain ⟨m, p⟩ := a; obtain ⟨n, q⟩ := b
    simp only [RI.realWeilTensorDecomposition, dim_inr, Multiset.map_add, Multiset.prod_add, fR_D]
    simp only [fR, Sum.elim_inr, s2, ex]
    obtain ⟨j, hj⟩ : ∃ j, ((m : ℕ) + (n : ℕ) + 1) + ((((m : ℕ) : ℤ) - (n : ℕ)).natAbs + 1) = 2 * j :=
      ⟨max (m : ℕ) (n : ℕ) + 1, by omega⟩
    have h1 : ε ^ ((m : ℕ) + (n : ℕ) + 1) * ε ^ ((((m : ℕ) : ℤ) - (n : ℕ)).natAbs + 1) = 1 := by
      rw [← pow_add, hj, ev]
    linear_combination ((Complex.exp (l * (t + p * I)) * Complex.exp (l * (t' + q * I))) ^ 2) ^ 2 * h1 -
      ((Complex.exp (l * (t + p * I)) * Complex.exp (l * (t' + q * I))) ^ 2) ^ 2 * (ε ^ ((n : ℕ) + 1)) ^ 2 * ev2 ((m : ℕ) + 1) -
      ((Complex.exp (l * (t + p * I)) * Complex.exp (l * (t' + q * I))) ^ 2) ^ 2 * ev2 ((n : ℕ) + 1)
theorem prod_map_fR_tenR {ε : ℂ} (e : ε ^ 2 = 1) (l : ℝ) (φ ψ : RealParameter₃) :
    ((tensorRealParameter₂ φ ψ).map (fR ε l)).prod = (φ.map (fR ε l)).prod ^ dimR ψ * (ψ.map (fR ε l)).prod ^ dimR φ :=
  prod_map_bind_bind (fun a b => (RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)) (fun a => a.1.dim) (fR ε l) (prod_realScalingFactor_tensor e l) φ ψ
theorem dim_D (k : ℕ) (t : ℝ) : ((RI.D k t).map RI.dim).sum = 2 := by
  unfold RI.D; split_ifs <;> simp [RI.dim]
theorem sum_dim_tensor (a b : RI) : ((RI.realWeilTensorDecomposition a b).map RI.dim).sum = a.dim * b.dim := by
  obtain a | a := a <;> obtain b | b := b
  · rfl
  · rfl
  · rfl
  · show ((RI.D _ _ + RI.D _ _).map RI.dim).sum = 2 * 2
    rw [Multiset.map_add, Multiset.sum_add, dim_D, dim_D]
theorem dim_tensor_real_parameter (φ ψ : RealParameter₃) : dimR (tensorRealParameter₂ φ ψ) = dimR φ * dimR ψ := by
  have one : ∀ a : RI × ℝ, ((ψ.bind fun b => (RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)).map fun x => x.1.dim).sum =
      a.1.dim * (ψ.map fun x => x.1.dim).sum := fun a => by
    induction ψ using Multiset.induction_on with
    | empty => simp
    | cons b ψ ih =>
      simp only [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons, Multiset.sum_cons, mul_add,
        Multiset.map_map, Function.comp_def]
      rw [← sum_dim_tensor]
  show (((φ.bind fun a => ψ.bind fun b => (RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2))).map fun x => x.1.dim).sum =
    (φ.map fun x => x.1.dim).sum * (ψ.map fun x => x.1.dim).sum
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a φ ih =>
    simp only [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, ih, one, Multiset.map_cons, Multiset.sum_cons, add_mul]
theorem realCharacter_eq_sign_pow_mul_exp (e : ℕ) (u : ℂ) {x : ℝ} (h : x ≠ 0) :
    chR e u x = ((SignType.sign x : ℝ) : ℂ) ^ e * Complex.exp ((Real.log |x| : ℝ) * u) := by
  rw [chR, Complex.cpow_def_of_ne_zero (by simpa using h), ← Complex.ofReal_log (abs_nonneg x)]
theorem realCharacter_one₃ (e : ℕ) (u : ℂ) : chR e u 1 = 1 := by
  rw [realCharacter_eq_sign_pow_mul_exp e u one_ne_zero]; simp
theorem eR_cons_eq_mul (x : ℝ) (a : RI × ℝ) (φ : RealParameter₃) (s : ℂ) : eR x (a ::ₘ φ) s = eR x {a} s * eR x φ s := by
  simp [eR]
theorem realEpsilon_singleton_scaling {x : ℝ} (h : x ≠ 0) (a : RI × ℝ) (s : ℂ) : eR x {a} s = eR 1 {a} s *
    fR ((SignType.sign x : ℝ) : ℂ) (Real.log |x|) a * Complex.exp ((Real.log |x| : ℝ) * (a.1.dim * (s - 1 / 2))) := by
  obtain ⟨⟨b, p⟩ | ⟨m, p⟩, t⟩ := a
  · simp only [eR, Multiset.map_singleton, Multiset.prod_singleton, Sum.elim_inl, fR, dim_inl, realCharacter_one₃, realCharacter_eq_sign_pow_mul_exp _ _ h]
    rw [show (t + p * I + s - 1 / 2 : ℂ) = (t + p * I) + (((1 : ℕ) : ℂ) * (s - 1 / 2)) by push_cast; ring, mul_add, Complex.exp_add]
    ring
  · simp only [eR, Multiset.map_singleton, Multiset.prod_singleton, Sum.elim_inr, fR, dim_inr, realCharacter_one₃, realCharacter_eq_sign_pow_mul_exp _ _ h]
    rw [show (2 * (t + p * I + s - 1 / 2) : ℂ) = 2 * (t + p * I) + (((2 : ℕ) : ℂ) * (s - 1 / 2)) by push_cast; ring, mul_add, Complex.exp_add]
    ring
theorem realEpsilon_scaling {x : ℝ} (h : x ≠ 0) (φ : RealParameter₃) (s : ℂ) : eR x φ s = eR 1 φ s *
    (φ.map (fR ((SignType.sign x : ℝ) : ℂ) (Real.log |x|))).prod * Complex.exp ((Real.log |x| : ℝ) * (dimR φ * (s - 1 / 2))) := by
  induction φ using Multiset.induction_on with
  | empty => simp [eR, dimR]
  | cons a φ ih =>
    rw [eR_cons_eq_mul, ih, realEpsilon_singleton_scaling h, eR_cons_eq_mul 1]
    simp only [dimR, Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Nat.cast_add, add_mul, mul_add, Complex.exp_add]
    ring
def fC (z : ℂ) (a : ℤ × ℂ) : ℂ := chC a.1 a.2 z
theorem prod_map_fC_tenC {z : ℂ} (h : z ≠ 0) (φ ψ : ComplexParameter₄) :
    ((tenC φ ψ).map (fC z)).prod = (φ.map (fC z)).prod ^ Multiset.card ψ * (ψ.map (fC z)).prod ^ Multiset.card φ := by
  have := prod_map_bind_bind (fun a b : ℤ × ℂ => {a + b}) (fun _ => 1) (fC z) (fun a b => by
    simp [fC, AutomorphicRepresentationsGL.Loc.chC_mul _ _ _ _ h]) φ ψ
  simpa [tenC, Multiset.bind_singleton] using this
theorem complexCharacter_one₃ (k : ℤ) (u : ℂ) : chC k u 1 = 1 := by simp [chC]
theorem complexEpsilon_scaling {z : ℂ} (h : z ≠ 0) (φ : ComplexParameter₄) (s : ℂ) : eC z φ s = eC 1 φ s * (φ.map (fC z)).prod *
    chC 0 (s - 1 / 2) z ^ Multiset.card φ := by
  induction φ using Multiset.induction_on with
  | empty => simp [eC]
  | cons a φ ih =>
    have e1 : chC a.1 (a.2 + s - 1 / 2) z = chC a.1 a.2 z * chC 0 (s - 1 / 2) z := by
      rw [AutomorphicRepresentationsGL.Loc.chC_mul _ _ _ _ h, add_zero, add_sub_assoc]
    have e2 : eC z (a ::ₘ φ) s = I ^ a.1.natAbs * chC a.1 (a.2 + s - 1 / 2) z * eC z φ s := by simp [eC]
    have e3 : eC 1 (a ::ₘ φ) s = I ^ a.1.natAbs * eC 1 φ s := by simp [eC, complexCharacter_one₃]
    rw [e2, e3, ih, e1]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, fC]
    ring
end CompletedLFunctionTheory.In
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.In
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open SymmetricPowerDeduction (RI)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ dimR tensorRealParameter₂)
theorem spl (ε : ℂ) (l : ℝ) (φ : RealParameter₃) : (φ.map (fR ε l)).prod = (φ.map (fR ε 0)).prod * (φ.map (fR 1 l)).prod := by
  rw [← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  obtain ⟨⟨b, p⟩ | ⟨m, p⟩, t⟩ := a <;> simp [fR]
theorem pzS (l : ℝ) (φ : RealParameter₃) : (φ.map (fR 1 l)).prod = Complex.exp (l * (pz (restrictRealParameterToComplex φ)).sum) := by
  induction φ using Multiset.induction_on with
  | empty => simp [pz, restrictRealParameterToComplex]
  | cons a φ ih =>
    have e : restrictRealParameterToComplex (a ::ₘ φ) = restrictRealParameterToComplex {a} + restrictRealParameterToComplex φ := by simp [restrictRealParameterToComplex]
    rw [e, Multiset.map_cons, Multiset.prod_cons, ih]
    simp only [pz, Multiset.map_add, Multiset.sum_add, mul_add, Complex.exp_add]
    congr 1
    obtain ⟨⟨b, p⟩ | ⟨m, p⟩, t⟩ := a
    · simp [fR, restrictRealParameterToComplex]
    · simp [fR, restrictRealParameterToComplex]
      congr 1
      ring
theorem sgS (φ : RealParameter₃) : (φ.map (fR (-1) 0)).prod = (-1) ^ (SymmetricPowerDeduction.detSign φ).val := by
  induction φ using Multiset.induction_on with
  | empty => simp [SymmetricPowerDeduction.detSign]
  | cons a φ ih =>
    have h : ∀ N : ℕ, (-1 : ℂ) ^ ((N : ZMod 2).val) = (-1) ^ N := fun N => by
      rw [ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]
    have key : ∀ x y : ZMod 2, (-1 : ℂ) ^ (x + y).val = (-1) ^ x.val * (-1) ^ y.val := fun x y => by
      have hx : x = 0 ∨ x = 1 := by revert x; decide
      have hy : y = 0 ∨ y = 1 := by revert y; decide
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [ZMod.val_one, show (1 + 1 : ZMod 2) = 0 from rfl]
    simp only [SymmetricPowerDeduction.detSign, Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons] at ih ⊢
    rw [key, ih]
    congr 1
    obtain ⟨⟨b, p⟩ | ⟨m, p⟩, t⟩ := a
    · simp only [fR, Sum.elim_inl, h]; simp
    · simp only [fR, Sum.elim_inr]
      rw [show (((m : ℕ) : ZMod 2) + 1) = (((m : ℕ) + 1 : ℕ) : ZMod 2) by push_cast; rfl, h]; simp
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
theorem dim_realParameter_cusp (π : Cusp k (Fin n)) (w) : dimR (π.parR w) = n :=
  AutomorphicRepresentationsGL.parR_dim (((LocalCoefficients.locInf k n π).1 w).1 _ |>.2 rfl)
theorem card_par (π : Cusp k (Fin n)) (w) : Multiset.card (π.parC w) = n := by
  obtain ⟨a, -, e, -⟩ := (((LocalCoefficients.locInf k n π).2 w).1 _).2 rfl
  rw [e]; simp
theorem re_pos (π : Cusp k (Fin n)) {ω : Hecke k} (c : π.IsCC ω) (w : RP k) (t : ℝ) :
    (ω.re w (Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) : ℂ) = ((π.parR w).map (fR 1 t)).prod := by
  rw [pzS]
  exact LocalCoefficients.Det.parR_pos ((Units.coeHom ℂ).comp (ω.re w)) (fun φ h z g => by
    rw [AutomorphicRepresentationsGL.Loc.jR_scalar_eq_scA_detA, AutomorphicRepresentationsGL.Loc.mul_adelicScalar_comm, c φ h]
    rw [LocalCoefficients.Det.dR1]; rfl) ((((LocalCoefficients.locInf k n π).1 w).1 _).2 rfl) t
theorem re_neg (π : Cusp k (Fin n)) {ω : Hecke k} (c : π.IsCC ω) (w : RP k) :
    (ω.re w (-1) : ℂ) = ((π.parR w).map (fR (-1) 0)).prod := by
  rw [sgS, ← ((LocalCoefficients.locInf k n π).1 w).2.2.2.2 ω c, LocalCoefficients.Det.dR1]; rfl
theorem ccR (π : Cusp k (Fin n)) {ω : Hecke k} (c : π.IsCC ω) (w : RP k) (x : ℝˣ) :
    (ω.re w x : ℂ) = ((π.parR w).map (fR ((SignType.sign (x : ℝ) : ℝ) : ℂ) (Real.log |(x : ℝ)|))).prod := by
  rcases lt_or_gt_of_ne x.ne_zero with h | h
  · have xe : x = -1 * Units.mk0 (Real.exp (Real.log |(x : ℝ)|)) (Real.exp_ne_zero _) := Units.ext (by
      rw [Units.val_mul, Units.val_mk0, Real.exp_log (abs_pos.2 x.ne_zero), abs_of_neg h]; simp)
    have s : (((SignType.sign (x : ℝ) : ℝ)) : ℂ) = -1 := by simp [sign_neg h]
    rw [s, spl, ← re_neg π c, ← re_pos π c, ← Units.val_mul, ← map_mul, ← xe]
  · have xe : x = Units.mk0 (Real.exp (Real.log |(x : ℝ)|)) (Real.exp_ne_zero _) := Units.ext (by
      rw [Units.val_mk0, Real.exp_log (abs_pos.2 x.ne_zero), abs_of_pos h])
    have s : (((SignType.sign (x : ℝ) : ℝ)) : ℂ) = 1 := by simp [sign_pos h]
    rw [s, ← re_pos π c, ← xe]
theorem complexCharacter_sum_eq_prod {z : ℂ} (hz : z ≠ 0) (φ : ComplexParameter₄) : chC (φ.map (·.1)).sum (φ.map (·.2)).sum z = (φ.map (fC z)).prod := by
  induction φ using Multiset.induction_on with
  | empty => simp [chC]
  | cons a φ ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, ← ih, fC]
    exact (AutomorphicRepresentationsGL.Loc.chC_mul _ _ _ _ hz).symm
theorem ccC (π : Cusp k (Fin n)) {ω : Hecke k} (c : π.IsCC ω) (w : CP k) (z : ℂˣ) :
    (ω.co w z : ℂ) = ((π.parC w).map (fC z)).prod := by
  have h := ((LocalCoefficients.locInf k n π).2 w).2.2.2 ω c z
  rw [LocalCoefficients.Det.dC1] at h
  exact h.trans (complexCharacter_sum_eq_prod z.ne_zero _)
end CompletedLFunctionTheory.In
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.In
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ dimR tensorRealParameter₂)
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
theorem abs_val (Z : ℂ) (x : IdeleGroup₃ k) : ((Hecke.abs k Z).χ x : ℂ) = (abI x : ℂ) ^ Z := rfl
theorem ideleNorm_realPlace (w : RP k) (y : ℝˣ) : abI (iR w y) = |(y : ℝ)| := by
  rw [ideleNorm_eq_prod]
  have : ∀ v : RP k, |(((iR w y).1.1 v : ℝˣ) : ℝ)| = if v = w then |(y : ℝ)| else 1 := fun v => by
    by_cases h : v = w
    · subst h; simp [iR]
    · simp [iR, h]
  rw [Finset.prod_congr rfl fun v _ => this v]
  simp [iR, finiteIdelicNorm_one]
theorem ideleNorm_complexPlace₂ (w : CP k) (y : ℂˣ) : abI (iC w y) = ‖(y : ℂ)‖ ^ 2 := by
  rw [ideleNorm_eq_prod]
  have : ∀ v : CP k, ‖(((iC w y).1.2 v : ℂˣ) : ℂ)‖ ^ 2 = if v = w then ‖(y : ℂ)‖ ^ 2 else 1 := fun v => by
    by_cases h : v = w
    · subst h; simp [iC]
    · simp [iC, h]
  rw [Finset.prod_congr rfl fun v _ => this v]
  simp [iC, finiteIdelicNorm_one]
theorem iV_abs_eq_norm_cpow (Z : ℂ) (c : kˣ) (v : AdelicSymplecticBasics.Pl k) : iV (Hecke.abs k Z) c v = (‖AdelicSymplecticBasics.toV v c.val‖ : ℂ) ^ Z := by
  rw [iV, Hecke.loc_apply, abs_val, ideleNorm_localIdeleInclusion]; rfl
theorem re_abs (Z : ℂ) (w : RP k) (y : ℝˣ) : ((Hecke.abs k Z).re w y : ℂ) = Complex.exp ((Real.log |(y : ℝ)| : ℝ) * Z) := by
  show (((Hecke.abs k Z).χ (iR w y) : ℂˣ) : ℂ) = _
  rw [abs_val, ideleNorm_realPlace, Complex.cpow_def_of_ne_zero (by simpa using y.ne_zero), ← Complex.ofReal_log (abs_nonneg _)]
theorem co_abs (Z : ℂ) (w : CP k) (y : ℂˣ) : ((Hecke.abs k Z).co w y : ℂ) = Complex.exp ((Real.log ‖(y : ℂ)‖ : ℝ) * (2 * Z)) := by
  show (((Hecke.abs k Z).χ (iC w y) : ℂˣ) : ℂ) = _
  rw [abs_val, ideleNorm_complexPlace₂, Complex.cpow_def_of_ne_zero (by simpa using y.ne_zero), ← Complex.ofReal_log (by positivity), Real.log_pow]
  push_cast; ring
theorem chC_zero_eq_exp {z : ℂ} (h : z ≠ 0) (u : ℂ) : chC 0 u z = Complex.exp ((Real.log ‖z‖ : ℝ) * (2 * u)) := by
  rw [AutomorphicRepresentationsGL.Loc.complexChar_eq_zpow_mul_exp _ _ h]; simp
theorem card_complexTensor (φ ψ : ComplexParameter₄) : Multiset.card (AdmissibleField.In.tenC φ ψ) = Multiset.card φ * Multiset.card ψ := by
  simp [AdmissibleField.In.tenC, Multiset.card_bind]
theorem sign_sq {x : ℝ} (h : x ≠ 0) : (((SignType.sign x : ℝ)) : ℂ) ^ 2 = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]
end CompletedLFunctionTheory.In
namespace CompletedLFunctionTheory.In
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ dimR tensorRealParameter₂)
open AutomorphicRepComparison (famC)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {n m : ℕ}
theorem eW_tenF_eq_iW_mul_eW_one (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) {ω ω' : Hecke k} (h : π.IsCC ω) (h' : π'.IsCC ω') (c : kˣ) (s : ℂ)
    (w : InfinitePlace k) : eW c (tenF (famC π) (famC π')) w s = heckeInfinitePlaceComponent ω c w ^ m * heckeInfinitePlaceComponent ω' c w ^ n *
      heckeInfinitePlaceComponent (Hecke.abs k ((n * m : ℂ) * (s - 1 / 2))) c w * eW 1 (tenF (famC π) (famC π')) w s := by
  by_cases hw : w.IsReal
  · simp only [eW, heckeInfinitePlaceComponent, dif_pos hw]
    set xu : ℝˣ := Units.map (reE ⟨w, hw⟩).toMonoidHom c with hxu
    have hx : (w.embedding c).re = (xu : ℝ) := by
      rw [← InfinitePlace.embedding_of_isReal_apply hw]; rfl
    have h1 : (w.embedding ((1 : kˣ) : k)).re = 1 := by simp
    rw [hx, h1, realEpsilon_scaling xu.ne_zero]
    show _ * (Multiset.map _ (tensorRealParameter₂ (π.parR ⟨w, hw⟩) (π'.parR ⟨w, hw⟩))).prod *
      Complex.exp (_ * ((dimR (tensorRealParameter₂ (π.parR ⟨w, hw⟩) (π'.parR ⟨w, hw⟩)) : ℂ) * _)) = _
    rw [prod_map_fR_tenR (sign_sq xu.ne_zero), dim_tensor_real_parameter, dim_realParameter_cusp, dim_realParameter_cusp, ccR π h, ccR π' h', re_abs]
    push_cast
    ring
  · have hc := InfinitePlace.not_isReal_iff_isComplex.1 hw
    simp only [eW, heckeInfinitePlaceComponent, dif_neg hw]
    set z : ℂˣ := Units.map (coE ⟨w, hc⟩).toMonoidHom c with hz
    have hx : w.embedding (c : k) = (z : ℂ) := rfl
    have h1 : w.embedding ((1 : kˣ) : k) = 1 := by simp
    rw [hx, h1, complexEpsilon_scaling z.ne_zero]
    show _ * (Multiset.map _ (AdmissibleField.In.tenC (π.parC ⟨w, hc⟩) (π'.parC ⟨w, hc⟩))).prod *
      _ ^ Multiset.card (AdmissibleField.In.tenC (π.parC ⟨w, hc⟩) (π'.parC ⟨w, hc⟩)) = _
    rw [prod_map_fC_tenC z.ne_zero, card_complexTensor, card_par, card_par, ccC π h, ccC π' h', co_abs, chC_zero_eq_exp z.ne_zero, ← Complex.exp_nat_mul]
    have : ((n * m : ℕ) : ℂ) * (((Real.log ‖(z : ℂ)‖ : ℝ) : ℂ) * (2 * (s - 1 / 2))) =
        ((Real.log ‖(z : ℂ)‖ : ℝ) : ℂ) * (2 * ((n * m : ℂ) * (s - 1 / 2))) := by push_cast; ring
    rw [this]
    ring
end CompletedLFunctionTheory.In
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.In
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]
theorem norm_fin (c : kˣ) : (Function.mulSupport fun v : AdelicSymplecticBasics.Pl k => ‖AdelicSymplecticBasics.toV v c.val‖).Finite :=
  finite_mulSupport_norm_ev (principalIdele₂ k c).2
end CompletedLFunctionTheory.In
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open CompletedLFunctionTheory.In
open AutomorphicRepComparison (famC)
theorem indep : Indep := by
  intro hF S k _ n m π π' hn hm u u' hev c
  obtain ⟨ω, hω⟩ := π.exists_cc
  obtain ⟨ω', hω'⟩ := π'.exists_cc
  have key : ∀ v s, eF c (tenF (famC π) (famC π')) v s = iV ω c v ^ m * iV ω' c v ^ n *
      (‖AdelicSymplecticBasics.toV v c.val‖ : ℂ) ^ ((n * m : ℂ) * (s - 1 / 2)) * eF 1 (tenF (famC π) (famC π')) v s :=
    fun v s => hF S k n m π π' hn hm u u' c ω ω' v s hω hω'
  have f1 := (prodF ω c).1
  have f2 := (prodF ω' c).1
  have f3 := norm_fin c
  constructor
  · have e1 : ∀ᶠ v in cofinite, iV ω c v = 1 := by
      rw [eventually_cofinite]; exact f1
    have e2 : ∀ᶠ v in cofinite, iV ω' c v = 1 := by
      rw [eventually_cofinite]; exact f2
    have e3 : ∀ᶠ v in cofinite, ‖AdelicSymplecticBasics.toV v c.val‖ = 1 := by
      rw [eventually_cofinite]; exact f3
    filter_upwards [e1, e2, e3, hev] with v a1 a2 a3 a4
    funext s
    rw [key, a1, a2, a3, a4]
    simp
  · funext s
    set Z : ℂ := (n * m : ℂ) * (s - 1 / 2) with hZ
    have f4 := (prodF (Hecke.abs k Z) c).1
    have f5 : (Function.mulSupport fun v => eF 1 (tenF (famC π) (famC π')) v s).Finite := by
      refine (eventually_cofinite.1 hev).subset fun v hv h => hv ?_
      show eF 1 (tenF (famC π) (famC π')) v s = 1
      rw [h]; rfl
    have p1 : (Function.mulSupport fun v => iV ω c v ^ m).Finite := f1.subset (Function.mulSupport_pow _ _)
    have p2 : (Function.mulSupport fun v => iV ω' c v ^ n).Finite := f2.subset (Function.mulSupport_pow _ _)
    have e : (∏ᶠ v, eF c (tenF (famC π) (famC π')) v s) = (∏ᶠ v, iV ω c v) ^ m * (∏ᶠ v, iV ω' c v) ^ n *
        (∏ᶠ v, iV (Hecke.abs k Z) c v) * ∏ᶠ v, eF 1 (tenF (famC π) (famC π')) v s := by
      rw [finprod_congr fun v => (key v s).trans (by rw [← iV_abs_eq_norm_cpow]),
        finprod_mul_distrib ((p1.union p2).subset (Function.mulSupport_mul _ _) |>.union f4 |>.subset (Function.mulSupport_mul _ _)) f5,
        finprod_mul_distrib ((p1.union p2).subset (Function.mulSupport_mul _ _)) f4, finprod_mul_distrib p1 p2,
        finprod_pow f1, finprod_pow f2]
    have e' : eI c (tenF (famC π) (famC π')) s = (∏ w, heckeInfinitePlaceComponent ω c w) ^ m * (∏ w, heckeInfinitePlaceComponent ω' c w) ^ n *
        (∏ w, heckeInfinitePlaceComponent (Hecke.abs k Z) c w) * eI 1 (tenF (famC π) (famC π')) s := by
      rw [eI, eI, Finset.prod_congr rfl fun w _ => eW_tenF_eq_iW_mul_eW_one π π' hω hω' c s w]
      simp only [Finset.prod_mul_distrib, Finset.prod_pow]
      rw [hZ]
    have h1 := (prodF ω c).2
    have h2 := (prodF ω' c).2
    have h3 := (prodF (Hecke.abs k Z) c).2
    show (∏ᶠ v, eF c (tenF (famC π) (famC π')) v s) * eI c (tenF (famC π) (famC π')) s =
      (∏ᶠ v, eF 1 (tenF (famC π) (famC π')) v s) * eI 1 (tenF (famC π) (famC π')) s
    rw [e, e']
    calc _ = ((∏ᶠ v, iV ω c v) * ∏ w, heckeInfinitePlaceComponent ω c w) ^ m * ((∏ᶠ v, iV ω' c v) * ∏ w, heckeInfinitePlaceComponent ω' c w) ^ n *
        ((∏ᶠ v, iV (Hecke.abs k Z) c v) * ∏ w, heckeInfinitePlaceComponent (Hecke.abs k Z) c w) *
        ((∏ᶠ v, eF 1 (tenF (famC π) (famC π')) v s) * eI 1 (tenF (famC π) (famC π')) s) := by ring
      _ = _ := by rw [h1, h2, h3]; simp
end CompletedLFunctionTheory
end
end
