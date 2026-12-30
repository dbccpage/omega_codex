import Gln.ForMathlib.Polynomial.Homogeneous.Direction

open Polynomial OnePoint Matrix

theorem Polynomial.pow_sub_dvd_coeff {A : Type*} [CommRing A] {π : A} {c : A[X]}
    (hc : π ∣ c.coeff 0) (g : A[X]) (m l : ℕ) : π ^ (m - l) ∣ (c ^ m * g).coeff l := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, coeff_mul]
    refine Finset.dvd_sum fun (i, j) mem => ?_
    obtain rfl : i + j = l := by simpa using mem
    have factor : π ^ (1 - i) ∣ c.coeff i := by cases i <;> simp [hc]
    calc π ^ (m + 1 - (i + j)) ∣ π ^ (1 - i) * π ^ (m - j) :=
          pow_add π .. ▸ pow_dvd_pow π (by omega)
      _ ∣ _ := mul_dvd_mul factor (ih j)

namespace MvPolynomial

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {P Q : MvPolynomial ι R}
  {v : ι → R} {k : ℕ}

variable (v k) in
noncomputable def polar : MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  (Polynomial.lcoeff _ k).restrictScalars R ∘ₗ (onLine X v).toLinearMap

theorem aeval_polar (y : ι → A) : aeval y (polar v k P) = (onLine y v P).coeff k := by
  have eq : (Polynomial.mapAlgHom (aeval y)).comp (onLine X v) = onLine y v :=
    algHom_ext (by simp [Algebra.smul_def])
  simp [← eq, polar]

theorem IsHomogeneous.polar [Finite ι] {d : ℕ} (hP : P.IsHomogeneous (k + d)) :
    (polar v k P).IsHomogeneous d := by
  have eq : (optionEquivLeft R ι).symm (onLine X v P) =
      P.aeval fun i => X (.some i) + C (v i) * X none := by
    rw [onLine, ← AlgEquiv.coe_toAlgHom, comp_aeval_apply]
    simp [optionEquivLeft, C_mul']
  refine .coeff_isHomogeneous_of_optionEquivLeft_symm ?_ k d (one_mul _).symm
  exact eq ▸ hP.aeval _ fun i => (isHomogeneous_X ..).add (isHomogeneous_C_mul_X ..)

theorem pow_sub_dvd_polar (j : ℕ) : Q ^ (j - k) ∣ polar v k (Q ^ j * P) := by
  have constant : (onLine X v Q).coeff 0 = Q := by
    induction Q using MvPolynomial.induction_on <;> simp [*]
  simpa [polar] using Polynomial.pow_sub_dvd_coeff constant.symm.dvd ..

end MvPolynomial

open MvPolynomial (IsHomogeneous bind₁ onLine polar isHomogeneous_X isHomogeneous_X_pow)

namespace ParabolicBundle

scoped notation:max A "[X,Y]" => MvPolynomial (Fin 2) A

variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S]

def IsSection (e : ℕ) (F : A[X,Y]) : Prop := ∃ n, n + 1 = e ∧ F.IsHomogeneous n

noncomputable def monomials (e : ℕ) (j : Fin e) : A[X,Y] := .X 0 ^ (j : ℕ) * .X 1 ^ (e - 1 - j)

noncomputable def expansion {ι : Type} (γ : Matrix ι (Fin 2) A) : MvPolynomial ι A →ₐ[A] A[X] :=
  onLine (γ · 1) (γ · 0)

theorem expansion_bind₁ {ι : Type} (γ : Matrix ι (Fin 2) A) (δ : Matrix (Fin 2) (Fin 2) A) (F) :
    expansion δ (bind₁ γ.toMvPolynomial F) = expansion (γ * δ) F := by
  have eq {ι : Type} (γ : Matrix ι (Fin 2) A) :
      expansion γ = (MvPolynomial.aeval ![X, 1]).comp (bind₁ γ.toMvPolynomial) :=
    MvPolynomial.algHom_ext <| by
      simp [expansion, Matrix.toMvPolynomial, ← MvPolynomial.C_mul_X_eq_monomial, smul_eq_C_mul,
        add_comm]
  simp only [eq, AlgHom.comp_apply, MvPolynomial.bind₁_bind₁, ← toMvPolynomial_mul]

def evalLocalParameter {S : Type*} [AddCommGroup S] [Module A S] (s : OnePoint A) (x y : S) : S :=
  s.elim y (x - · • y)

variable (s : OnePoint A)

@[simps -isSimp] def frame : GL (Fin 2) A where
  val := s.elim !![0, 1; 1, 0] (!![1, ·; 0, 1])
  inv := s.elim !![0, 1; 1, 0] (!![1, -·; 0, 1])
  val_inv := by cases s <;> simp [one_fin_two]
  inv_val := by cases s <;> simp [one_fin_two]

noncomputable def localParameter : A[X,Y] := evalLocalParameter s (.X 0) (.X 1)

noncomputable def localUnit : A[X,Y] := s.elim (.X 0) fun _ => .X 1

noncomputable def localExpansion : A[X,Y] →ₐ[A] A[X] := expansion (frame s).1

noncomputable def valueAt : A[X,Y] →ₐ[A] A :=
  .comp ⟨constantCoeff, fun _ => coeff_C_zero⟩ (localExpansion s)

variable {e k : ℕ} {F Q : A[X,Y]}

theorem valueAt_apply : valueAt s F = (localExpansion s F).coeff 0 := rfl

omit [Algebra A S] in
theorem map_frame (f : A →+* S) : (frame s).1.map f = frame (s.map f) := by
  cases s <;> simp [val_frame, ← Matrix.ext_iff]

theorem frame_smul_zero {K : Type} [Field K] [DecidableEq K] (s : OnePoint K) :
    frame s • ((0 : K) : OnePoint K) = s := by
  cases s <;> simp [smul_some_eq_ite, val_frame]

@[simp] theorem expansion_one : expansion 1 = MvPolynomial.aeval ![(X : A[X]), 1] :=
  MvPolynomial.algHom_ext (by simp [expansion])

@[simp] theorem localExpansion_coe (c : A) :
    localExpansion (c : OnePoint A) = MvPolynomial.aeval ![X + C c, 1] :=
  MvPolynomial.algHom_ext (by simp [localExpansion, expansion, val_frame, add_comm])

@[simp] theorem localExpansion_infty :
    localExpansion (∞ : OnePoint A) = MvPolynomial.aeval ![1, X] :=
  MvPolynomial.algHom_ext (by simp [localExpansion, expansion, val_frame])

theorem toMvPolynomial_inv_frame :
    (frame s)⁻¹.1.toMvPolynomial = ![localParameter s, localUnit s] := by
  cases s <;> simp [val_inv_frame, funext_iff, Matrix.toMvPolynomial, localParameter, localUnit,
    evalLocalParameter, ← MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.C_mul', sub_eq_add_neg,
    -coe_units_inv]

@[simp] theorem aeval_localParameter (v : Fin 2 → S) :
    (localParameter s).aeval v = evalLocalParameter s (v 0) (v 1) := by
  cases s <;> simp [localParameter, evalLocalParameter]

@[simp] theorem localExpansion_localParameter : localExpansion s (localParameter s) = X := by
  cases s <;> simp [evalLocalParameter, smul_eq_C_mul]

@[simp] theorem localExpansion_localUnit : localExpansion s (localUnit s) = 1 := by
  cases s <;> simp [localUnit]

@[simp] theorem valueAt_localUnit : valueAt s (localUnit s) = 1 := by simp [valueAt_apply]

@[simp] theorem valueAt_X (i) : valueAt s (.X i) = s.elim ![1, 0] (![·, 1]) i := by
  cases s <;> fin_cases i <;> simp [valueAt_apply]

@[simp] theorem valueAt_localParameter_eq_zero [Nontrivial A] {s t : OnePoint A} :
    valueAt s (localParameter t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [localParameter, evalLocalParameter, sub_eq_zero]

theorem isHomogeneous_localParameter : (localParameter s).IsHomogeneous 1 := by
  cases s <;> simp [localParameter, evalLocalParameter, isHomogeneous_X, IsHomogeneous.sub,
    MvPolynomial.smul_eq_C_mul, IsHomogeneous.C_mul]

theorem isHomogeneous_localUnit : (localUnit s).IsHomogeneous 1 :=
  s.rec (isHomogeneous_X ..) fun _ => isHomogeneous_X ..

theorem isHomogeneous_prod_localParameter {ι : Type*} (ν : ι → OnePoint A)
    (m : ι → ℕ) (I : Finset ι) :
    (∏ v ∈ I, localParameter (ν v) ^ m v).IsHomogeneous (∑ v ∈ I, m v) :=
  .prod _ _ _ fun v _ => by simpa using (isHomogeneous_localParameter (ν v)).pow (m v)

variable {s}

theorem isSection_monomials (j : Fin e) : IsSection e (monomials e j : A[X,Y]) :=
  ⟨_, by omega, (isHomogeneous_X_pow ..).mul (isHomogeneous_X_pow ..)⟩

theorem IsSection.mul {e' : ℕ} (hF : IsSection e F) (hQ : Q.IsHomogeneous k)
    (degree : e + k = e' := by rfl) : IsSection e' (Q * F) :=
  let ⟨_, eq, hF⟩ := hF
  ⟨_, by omega, hQ.mul hF⟩

theorem IsSection.bind₁ (hF : IsSection e F) (γ : Matrix (Fin 2) (Fin 2) A) :
    IsSection e (bind₁ γ.toMvPolynomial F) :=
  hF.imp fun _ => .imp_right fun hF => by simpa using hF.aeval _ γ.toMvPolynomial_isHomogeneous

theorem IsSection.eq_sum_monomials (hF : IsSection e F) :
    F = ∑ j : Fin e, (expansion 1 F).coeff j • monomials e j := by
  obtain ⟨n, rfl, hF⟩ := hF
  calc F = (expansion 1 F).homogenize n := (homogenize_eq_of_isHomogeneous hF (by simp)).symm
    _ = _ := by
        rw [homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
        simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, Algebra.smul_def, monomials]

theorem valueAt_polar : valueAt s (polar (frame s · 0) k F) = (localExpansion s F).coeff k := by
  have value : valueAt s = MvPolynomial.aeval (frame s · 1) :=
    MvPolynomial.algHom_ext (by cases s <;> simp [val_frame])
  exact value ▸ MvPolynomial.aeval_polar _

theorem IsSection.polar {v} (hF : IsSection (e + k + 1) F) : IsSection (e + 1) (polar v k F) := by
  obtain ⟨n, degree, hF⟩ := hF
  obtain rfl : n = k + e := by omega
  exact ⟨e, rfl, hF.polar⟩

theorem polar_localParameter_infty_pow_mul (finite : s ≠ ∞) (j : ℕ) :
    polar (frame s · 0) k (localParameter ∞ ^ j * F) =
      localParameter ∞ ^ j * polar (frame s · 0) k F := by
  cases s <;> simp_all [polar, localParameter, evalLocalParameter, val_frame, ← coeff_C_mul]

end ParabolicBundle
