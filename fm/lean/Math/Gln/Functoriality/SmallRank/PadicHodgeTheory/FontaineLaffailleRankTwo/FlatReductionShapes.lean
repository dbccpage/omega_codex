import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.KummerClasses
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LevelTwoTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open TotallyRealModularity.FontaineLaffaille.h (ce rootOfUnityPow IsInertialKummerGenerator)
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.w
section
variable {A : Type} [CommRing A]
def ContragredientGLTwo : GL (Fin 2) A →* GL (Fin 2) A where
  toFun x := ⟨(x⁻¹.val)ᵀ, x.valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by simp [Matrix.transpose_mul])

theorem contragredientGLTwo_val (x : GL (Fin 2) A) : (ContragredientGLTwo x).val = (x⁻¹.val)ᵀ := rfl
theorem Dl_inv_val_eq_transpose (x : GL (Fin 2) A) : (ContragredientGLTwo x)⁻¹.val = x.valᵀ := rfl
theorem Dl_Dl_eq_self (x : GL (Fin 2) A) : ContragredientGLTwo (ContragredientGLTwo x) = x := Units.ext (by
  rw [contragredientGLTwo_val, Dl_inv_val_eq_transpose]; simp)
theorem contragredientGLTwo_map {B : Type} [CommRing B] (f : A →+* B) (x : GL (Fin 2) A) :
    ContragredientGLTwo (GeneralLinearGroup.map f x) = GeneralLinearGroup.map f (ContragredientGLTwo x) := Units.ext (by
  rw [contragredientGLTwo_val, ← map_inv]
  rfl)

def SwapMatrix : GL (Fin 2) A := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
theorem Sw_conj_val_eq (M : GL (Fin 2) A) : (SwapMatrix * M * SwapMatrix⁻¹).val = !![M.val 1 1, M.val 1 0; M.val 0 1, M.val 0 0] := by
  have e : (SwapMatrix⁻¹ : GL (Fin 2) A).val = !![0, 1; 1, 0] := rfl
  have e2 : (SwapMatrix : GL (Fin 2) A).val = !![0, 1; 1, 0] := rfl
  rw [Units.val_mul, Units.val_mul, e, e2, Matrix.eta_fin_two M.val]
  simp
end
section
variable {K : Type} [Field K]
theorem tri0 {W A B : Matrix (Fin 2) (Fin 2) K} (e : B * W = W * A) (a : A 1 0 = 0) (b : B 1 0 = 0)
    (n : B 1 1 ≠ A 0 0) : W 1 0 = 0 := by
  have := congrFun (congrFun e 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, a, b, zero_mul, mul_zero, zero_add, add_zero] at this
  have e2 : (B 1 1 - A 0 0) * W 1 0 = 0 := by linear_combination this
  exact (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 n)

theorem upperTriangular_entries_of_intertwining {W A B : Matrix (Fin 2) (Fin 2) K} (e : B * W = W * A) (w : W 1 0 = 0) (w0 : W 0 0 ≠ 0) (w1 : W 1 1 ≠ 0)
    (a : A 1 0 = 0) : B 0 0 = A 0 0 ∧ B 1 0 = 0 ∧ B 1 1 = A 1 1 ∧ B 0 1 * W 1 1 = W 0 0 * A 0 1 + W 0 1 * (A 1 1 - A 0 0) := by
  have e00 := congrFun (congrFun e 0) 0
  have e10 := congrFun (congrFun e 1) 0
  have e11 := congrFun (congrFun e 1) 1
  have e01 := congrFun (congrFun e 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, a, w, zero_mul, mul_zero, zero_add, add_zero] at e00 e10 e11 e01
  have h0 : B 0 0 = A 0 0 := mul_right_cancel₀ w0 (by rw [e00]; ring)
  have h1 : B 1 0 = 0 := by simpa [w0] using e10
  have h2 : B 1 1 = A 1 1 := mul_right_cancel₀ w1 (by simpa [h1, mul_comm] using e11)
  refine ⟨h0, h1, h2, ?_⟩
  rw [h0] at e01
  linear_combination e01

theorem Sw_conj_Dl_val_of_upperTriangular {T : GL (Fin 2) K} (b : T.val 1 0 = 0) :
    (SwapMatrix * ContragredientGLTwo T * SwapMatrix⁻¹).val = !![(T.val 1 1)⁻¹, -(T.val 0 1 / (T.val 0 0 * T.val 1 1)); 0, (T.val 0 0)⁻¹] := by
  have d : T.val 0 0 * T.val 1 1 ≠ 0 := fun c => T.det_ne_zero (by simp [Matrix.det_fin_two, b, c])
  have d0 := left_ne_zero_of_mul d
  have d1 := right_ne_zero_of_mul d
  have e : T⁻¹.val = !![(T.val 0 0)⁻¹, -(T.val 0 1 / (T.val 0 0 * T.val 1 1)); 0, (T.val 1 1)⁻¹] := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    ext x y
    fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_two, b, d0, d1]
    field_simp
    ring
  rw [Sw_conj_val_eq, contragredientGLTwo_val, e]
  simp
end
variable {l : ℕ} [hl : Fact l.Prime]
theorem descent {K : Type} [Field K] (i : ZMod l →+* K) (s : PadicHodge.Γ l → GL (Fin 2) (ZMod l)) (Z : GL (Fin 2) K)
    (c : PadicHodge.Γ l → K) (hZ : ∀ γ, Deg γ 0 0 → (Z * GeneralLinearGroup.map i (s γ) * Z⁻¹).val = !![i (ce γ), c γ; 0, 1])
    {g₀ : PadicHodge.Γ l} (d₀ : Deg g₀ 0 0) (n₀ : ce g₀ ≠ 1) : ∃ (X : GL (Fin 2) (ZMod l)) (κ : PadicHodge.Γ l → ZMod l) (a b : K),
      a ≠ 0 ∧ ∀ γ, Deg γ 0 0 → (X * s γ * X⁻¹).val = !![ce γ, κ γ; 0, 1] ∧ i (κ γ) = a * c γ + (1 - i (ce γ)) * b := by
  have z1 : ((s g₀).val - 1).det = 0 := by
    refine i.injective ?_
    rw [map_zero, RingHom.map_det]
    have e := Matrix.det_units_conj Z ((s g₀).val.map i - 1)
    have e2 : Z.val * ((s g₀).val.map i - 1) * Z⁻¹.val = !![i (ce g₀), c g₀; 0, 1] - 1 := by
      rw [← hZ g₀ d₀, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Units.val_mul Z Z⁻¹, mul_inv_cancel]
      rfl
    rw [e2] at e
    have e3 : (i.mapMatrix ((s g₀).val - 1)) = (s g₀).val.map i - 1 := by
      ext a b
      simp [Matrix.sub_apply, Matrix.one_apply]
    rw [e3, ← e, Matrix.one_fin_two]
    simp [Matrix.det_fin_two]
  obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (show ((s g₀).val - 1)ᵀ.det = 0 by rw [Matrix.det_transpose, z1])
  obtain ⟨X, hX⟩ := TotallyRealModularity.EqualTracesConjugate.row_ex u0
  have ev : ((s g₀).val)ᵀ *ᵥ (fun j => X.val 1 j) = (1 : ZMod l) • (fun j => X.val 1 j) := by
    have e : (fun j => X.val 1 j) = u := funext hX
    rw [e, one_smul]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu
    exact hu
  obtain ⟨b0, b1⟩ := TotallyRealModularity.EqualTracesConjugate.row_tri X (s g₀) ev
  set W : GL (Fin 2) K := GeneralLinearGroup.map i X * Z⁻¹ with hW
  have key : ∀ γ, (GeneralLinearGroup.map i (X * s γ * X⁻¹)).val * W.val = W.val * (Z * GeneralLinearGroup.map i (s γ) * Z⁻¹).val := fun γ => by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    simp only [hW, map_mul, map_inv]
    group
  have mv : ∀ (M : GL (Fin 2) (ZMod l)) a b, (GeneralLinearGroup.map i M).val a b = i (M.val a b) := fun _ _ _ => rfl
  have w10 : W.val 1 0 = 0 := tri0 (key g₀) (by simp [hZ g₀ d₀]) (by rw [mv, b0, map_zero]) (by
    rw [mv, b1, hZ g₀ d₀, map_one]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    intro c
    exact n₀ (i.injective (by rw [← c, map_one])))
  have wd : W.val 0 0 * W.val 1 1 ≠ 0 := fun c => W.det_ne_zero (by simp [Matrix.det_fin_two, w10, c])
  have w0 : W.val 0 0 ≠ 0 := left_ne_zero_of_mul wd
  have w1 : W.val 1 1 ≠ 0 := right_ne_zero_of_mul wd
  refine ⟨X, fun γ => (X * s γ * X⁻¹).val 0 1, W.val 0 0 / W.val 1 1, W.val 0 1 / W.val 1 1, div_ne_zero w0 w1, fun γ d => ?_⟩
  obtain ⟨t0, t1, t2, t3⟩ := upperTriangular_entries_of_intertwining (key γ) w10 w0 w1 (by simp [hZ γ d])
  simp only [hZ γ d, mv] at t0 t1 t2 t3
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at t0 t1 t2 t3
  have i0 : (X * s γ * X⁻¹).val 0 0 = ce γ := i.injective t0
  have i1 : (X * s γ * X⁻¹).val 1 0 = 0 := i.injective (by rw [t1, map_zero])
  have i2 : (X * s γ * X⁻¹).val 1 1 = 1 := i.injective (by rw [t2, map_one])
  refine ⟨?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [i0, i1, i2]
  · field_simp
    linear_combination t3

theorem flat_core (hl11 : 11 ≤ l) (hT : TriangularUnitClassStatement l) (hS : AntidiagonalLevelTwoStatement l) {k : Type} [Field k] [Finite k] [Algebra ℤ_[l] k]
    [Algebra (ZMod l) k] {K : Type} [Field K] (ι : k →+* K) (i : ZMod l →+* K) (hcy : ∀ γ, ι (cy l k γ) = i (ce γ))
    (hz : ∀ a : ZMod l, ι (algebraMap (ZMod l) k a) = i a) {X : GL (Fin 2) k} {ρ : PadicHodge.Γ l → GL (Fin 2) k}
    {Y : Matrix (Fin 2) (Fin 2) (AinfWithCoefficients l k)} (F : IsFontaineLaffaille (p := l) 1 X ![0, 1] ρ Y) (s : PadicHodge.Γ l → GL (Fin 2) (ZMod l))
    (A : GL (Fin 2) K) (ha : ∀ γ, GeneralLinearGroup.map ι (ρ γ) = A * GeneralLinearGroup.map i (ContragredientGLTwo (s γ)) * A⁻¹) :
    (∃ (X₁ : GL (Fin 2) (ZMod l)) (κ : PadicHodge.Γ l → ZMod l),
      (∀ γ, Deg γ 0 0 → (X₁ * s γ * X₁⁻¹).val = !![ce γ, κ γ; 0, 1]) ∧ IsUnitKummerClass l κ) ∨ L2 l ρ := by
  by_cases h0 : X.val 0 0 = 0
  · exact .inr (hS k X ρ Y hl11 F h0)
  left
  obtain ⟨c₀, c1, c2, c3⟩ := hT k X ρ Y hl11 F h0
  obtain ⟨g₀, d₀, n₀⟩ := h.ram (p := l) (by omega)
  set T : PadicHodge.Γ l → GL (Fin 2) K := fun γ => GeneralLinearGroup.map ι (c₀ * ρ γ * c₀⁻¹) with hTd
  set u : PadicHodge.Γ l → k := fun g => (c₀ * ρ g * c₀⁻¹).val 0 1 / (c₀ * ρ g * c₀⁻¹).val 1 1 with hu
  set B := GeneralLinearGroup.map ι c₀ * A with hB
  have hZ : ∀ γ, Deg γ 0 0 → ((SwapMatrix * ContragredientGLTwo B) * GeneralLinearGroup.map i (s γ) * (SwapMatrix * ContragredientGLTwo B)⁻¹).val =
      !![i (ce γ), -ι (u γ); 0, 1] := fun γ d => by
    have e1 : T γ = B * GeneralLinearGroup.map i (ContragredientGLTwo (s γ)) * B⁻¹ := by
      simp only [hTd, hB, map_mul, map_inv, ha γ]; group
    have e2 : (SwapMatrix * ContragredientGLTwo B) * GeneralLinearGroup.map i (s γ) * (SwapMatrix * ContragredientGLTwo B)⁻¹ = SwapMatrix * ContragredientGLTwo (T γ) * SwapMatrix⁻¹ := by
      rw [e1]; simp only [map_mul, map_inv, contragredientGLTwo_map, Dl_Dl_eq_self]; group
    have t00 : (T γ).val 0 0 = 1 := by
      change ι _ = 1; rw [(c2 γ d).1, map_one]
    have t10 : (T γ).val 1 0 = 0 := by
      change ι _ = 0; rw [c1 γ, map_zero]
    have t11 : ((T γ).val 1 1)⁻¹ = i (ce γ) := by
      have := congrArg ι (c2 γ d).2
      rw [map_mul, hcy, map_one] at this
      exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact this) |>.trans rfl
    have t01 : (T γ).val 0 1 / (T γ).val 1 1 = ι (u γ) := (map_div₀ ι _ _).symm
    rw [e2, Sw_conj_Dl_val_of_upperTriangular t10, t00, t11, one_mul, inv_one, t01]
  obtain ⟨X₁, κ, a, b, a0, hκ⟩ := descent i s _ (fun γ => -ι (u γ)) hZ d₀ n₀
  refine ⟨X₁, κ, fun γ d => (hκ γ d).1, ?_⟩
  let _ := i.toAlgebra
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod l) K, f 1 ≠ 0 := by
    by_contra c
    push Not at c
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod l) (1 : K)).1 c)
  have sm : ∀ (z : ZMod l) (w : K), f (i z * w) = z * f w := fun z w => by
    have := f.map_smul z w
    rwa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, smul_eq_mul] at this
  let t : Module.Dual (ZMod l) k :=
    { toFun := fun x => (f 1)⁻¹ * f (-a * ι x)
      map_add' := fun x y => by simp only [map_add, mul_add]
      map_smul' := fun z x => by
        have e0 : ι (z • x) = i z * ι x := by rw [Algebra.smul_def, ι.map_mul, hz]
        rw [e0, mul_left_comm (-a), sm, RingHom.id_apply, smul_eq_mul]
        ring }
  refine isUnitKummerClass_mul_add_coboundary (c3 t) 1 ((f 1)⁻¹ * f b) fun γ d => ?_
  have e : f (i (κ γ)) = κ γ * f 1 := by simpa using sm (κ γ) 1
  have e' : f ((1 - i (ce γ)) * b) = (1 - ce γ) * f b := by
    have := sm (1 - ce γ) b
    rwa [map_sub, map_one] at this
  rw [(hκ γ d).2, map_add, e'] at e
  change κ γ = 1 * ((f 1)⁻¹ * f (-a * ι (u γ))) + (1 - ce γ) * ((f 1)⁻¹ * f b)
  rw [show -a * ι (u γ) = a * -ι (u γ) by ring]
  generalize f (a * -ι (u γ)) = w at e ⊢
  field_simp
  linear_combination -e

theorem sum_one (hl11 : 11 ≤ l) {k : Type} [Field k] [Finite k] [Algebra ℤ_[l] k] {K : Type} [Field K] (ι : k →+* K)
    (i : ZMod l →+* K) (hcy : ∀ γ, ι (cy l k γ) = i (ce γ)) {X : GL (Fin 2) k} {μ : Fin 2 → ℕ} {ρ : PadicHodge.Γ l → GL (Fin 2) k}
    {Y : Matrix (Fin 2) (Fin 2) (AinfWithCoefficients l k)} (F : IsFontaineLaffaille (p := l) 1 X μ ρ Y)
    (hd : ∀ γ, Deg γ 0 0 → ι (ρ γ).val.det * i (ce γ) = 1) : ∑ j, μ j = 1 := by
  obtain ⟨g₀, d₀, n₀⟩ := h.ram (p := l) (by omega)
  have e1 := congrArg ι (Fr.det_of_isFontaineLaffaille F d₀)
  rw [map_mul, map_pow, map_one] at e1
  have e2 : ι (algebraMap ℤ_[l] k (chi g₀)) = i (ce g₀) := hcy g₀
  rw [e2] at e1
  have e3 := hd g₀ d₀
  have n0 : i (ce g₀) ≠ 0 := fun c => by rw [c, mul_zero] at e3; exact zero_ne_one e3
  have c0 : ce g₀ ≠ 0 := fun c => n0 (by rw [c, map_zero])
  have e4 : i (ce g₀ ^ ∑ j, μ j) = i (ce g₀) := by
    rw [map_pow]
    linear_combination (i (ce g₀)) * e1 - (i (ce g₀) ^ ∑ j, μ j) * e3
  have e5 := i.injective e4
  have hs : ∑ j, μ j ≤ 2 := by
    have a := F.le 0
    have b := F.le 1
    rw [Fin.sum_univ_two]; omega
  interval_cases hh : ∑ j, μ j
  · exact absurd (by simpa using e5.symm) n₀
  · rfl
  · exact absurd (mul_left_cancel₀ c0 (by rw [← sq, e5, mul_one])) n₀

theorem norm01 {A : Type} [CommRing A] [Algebra ℤ_[l] A] {X : GL (Fin 2) A} {μ : Fin 2 → ℕ} {ρ : PadicHodge.Γ l → GL (Fin 2) A}
    {Y : Matrix (Fin 2) (Fin 2) (AinfWithCoefficients l A)} (F : IsFontaineLaffaille (p := l) 1 X μ ρ Y) (hs : ∑ j, μ j = 1) :
    ∃ X' Y', IsFontaineLaffaille (p := l) 1 X' ![0, 1] ρ Y' := by
  rw [Fin.sum_univ_two] at hs
  have a : μ 0 = 0 ∧ μ 1 = 1 ∨ μ 0 = 1 ∧ μ 1 = 0 := by omega
  rcases a with ⟨a, b⟩ | ⟨a, b⟩
  · obtain rfl : μ = ![0, 1] := funext fun j => by fin_cases j <;> simp [a, b]
    exact ⟨_, _, F⟩
  · have e : μ ∘ Equiv.swap 0 1 = ![0, 1] := funext fun j => by fin_cases j <;> simp [a, b]
    exact ⟨_, _, e ▸ FontaineLaffailleLifts.IsFontaineLaffaille.perm F (Equiv.swap 0 1)⟩
end TotallyRealModularity.FontaineLaffaille.w
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open TotallyRealModularity.FontaineLaffaille.h (ce rootOfUnityPow IsInertialKummerGenerator)
open TotallyRealModularity.FontaineLaffaille.o (r1 cyclotomicCharacterUnits coe_cyclotomicCharacterUnits_eq_epsL rankOneRep_val_apply)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.w
variable {l : ℕ} [hl : Fact l.Prime] {P : Ideal Zb} {j : Qb →+* Ql l} {F : Fld}

section
variable {k K : Type} [Field k] [Field K] {ι : k →+* K} {i : ZMod l →+* K} {r₀ : GL (Fin 2) k} {s₀ : GL (Fin 2) (ZMod l)}
  {A : GL (Fin 2) K}

theorem det_of (ha : GeneralLinearGroup.map ι r₀ = A * GeneralLinearGroup.map i (ContragredientGLTwo s₀) * A⁻¹) :
    ι r₀.val.det * i s₀.val.det = 1 := by
  have e0 := congrArg (fun x : GL (Fin 2) K => x.val.det) ha
  simp only [Units.val_mul] at e0
  rw [Matrix.det_units_conj] at e0
  have e1 : (GeneralLinearGroup.map ι r₀).val.det = ι r₀.val.det := (RingHom.map_det ι r₀.val).symm
  have e3 : (GeneralLinearGroup.map i (ContragredientGLTwo s₀)).val.det = i (ContragredientGLTwo s₀).val.det := (RingHom.map_det i _).symm
  have e4 : (ContragredientGLTwo s₀).val.det * s₀.val.det = 1 := by
    rw [contragredientGLTwo_val, Matrix.det_transpose, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]
    simp
  rw [e1, e3] at e0
  rw [e0, ← map_mul, e4, map_one]

theorem tr_of (ha : GeneralLinearGroup.map ι r₀ = A * GeneralLinearGroup.map i (ContragredientGLTwo s₀) * A⁻¹) :
    ι r₀⁻¹.val.trace = i s₀.val.trace := by
  have e0 : GeneralLinearGroup.map ι r₀⁻¹ = A * GeneralLinearGroup.map i (ContragredientGLTwo s₀)⁻¹ * A⁻¹ := by
    rw [map_inv, ha, map_inv]; group
  have e1 := congrArg (fun x : GL (Fin 2) K => x.val.trace) e0
  simp only [Units.val_mul] at e1
  rw [Matrix.trace_units_conj] at e1
  have e2 : ∀ {A' B' : Type} [CommRing A'] [CommRing B'] (f : A' →+* B') (x : GL (Fin 2) A'),
      (GeneralLinearGroup.map f x).val.trace = f x.val.trace := fun f x => by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; rfl
  rw [e2, e2, Dl_inv_val_eq_transpose, Matrix.trace_transpose] at e1
  exact e1
end

theorem red_eq {E : PadicHodge.PadicCoeffField l} {ρ : PadicHodge.Γ l → GL (Fin 2) (OE E)} {σ : Rep 2 (Ol l)} (e : ∀ g, toL ρ g = localPullbackRep j σ g)
    (γ : PadicHodge.Γ l) : GeneralLinearGroup.map (Fr.iota E) (BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E)).toRingHom ρ γ) = red σ (res j γ) :=
  Units.ext (Matrix.ext fun a b => by
    change Fr.iota E (AinfFrobeniusEquations.res l _ ((ρ γ).val a b)) = residue (Ol l) ((σ (res j γ)).val a b)
    rw [Fr.iota_res]
    change residue (Ol l) _ = _
    congr 1
    exact Subtype.ext (FontaineLaffailleLifts.entry_eq_of_eq_pullback e γ a b))

theorem res_z (i : ZMod l →+* kl l) (z : ℤ_[l]) : residue (Ol l) (Fr.zO z) = i (PadicInt.toZMod z) :=
  have : CharP (kl l) l := charP_of_injective_ringHom i.injective l
  DFunLike.congr_fun (LarsenPink.TameInertiaTriangularForm.padicInt_ringHom_ext_of_charP ((residue (Ol l)).comp Fr.zO) (i.comp PadicInt.toZMod)) z

theorem residueEmbedding_cyclotomic_eq (E : PadicHodge.PadicCoeffField l) [FiniteDimensional ℚ_[l] E] (i : ZMod l →+* kl l) (γ : PadicHodge.Γ l) :
    Fr.iota E (cy l (ResidueField (OE E)) γ) = i (ce γ) :=
  (Fr.residueEmbedding_algebraMap_padicInt E _).trans (res_z i _)

theorem boxFl (hT : ∀ (p : ℕ) [Fact p.Prime], TriangularUnitClassStatement p) (hS : ∀ (p : ℕ) [Fact p.Prime], AntidiagonalLevelTwoStatement p) : CrystallineReductionFlat := by
  refine ⟨10, fun l _ F P R r hC fd hP hlP hD hR hFz hdet hdual hbox => ?_⟩
  have hl11 : 11 ≤ l := hC
  obtain ⟨j, hj⟩ := (trans l).ex P hP hlP
  obtain ⟨E, ρ, X, μ, Y, fE, e, hf, -⟩ := Fr.exists_isFontaineLaffaille (fLess' l) (fontaineLaffailleCrystalline_holds l) (by omega) ⟨fd, hP, hlP⟩ hD hj hbox
  obtain ⟨i, A, hA⟩ := hdual
  have := fE
  have := Fr.fin_res E
  have : CharP (kl l) l := charP_of_injective_ringHom i.injective l
  have : CharP (ResidueField (OE E)) l := (RingHom.charP_iff (Fr.iota E) (Fr.iota E).injective l).2 inferInstance
  let _ : Algebra (ZMod l) (ResidueField (OE E)) := ZMod.algebra _ l
  set ρb := BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E)).toRingHom ρ with hρb
  have F1 := AinfFrobeniusEquations.IsFontaineLaffaille.map (AinfFrobeniusEquations.res l (OE E)) hf
  set s : PadicHodge.Γ l → GL (Fin 2) (ZMod l) := fun γ => r (res j γ) with hs
  have mem : ∀ γ, res j γ ∈ loc F P := fun γ => ⟨LarsenPink.res_dec hj γ, hD (LarsenPink.res_dec hj γ)⟩
  have ha : ∀ γ, GeneralLinearGroup.map (Fr.iota E) (ρb γ) = A * GeneralLinearGroup.map i (ContragredientGLTwo (s γ)) * A⁻¹ := fun γ => by
    rw [hρb, red_eq e γ]
    exact Units.ext (hA _ (mem γ))
  have hd : ∀ γ, Deg γ 0 0 → Fr.iota E (ρb γ).val.det * i (ce γ) = 1 := fun γ _ => by
    have := det_of (ha γ)
    rwa [hs, hdet _ (mem γ), modCyclotomic_res_eq_localModCyclotomic] at this
  obtain ⟨X', Y', F2⟩ := norm01 F1 (sum_one hl11 (Fr.iota E) i (residueEmbedding_cyclotomic_eq E i) F1 hd)
  obtain ⟨hom, N, fN, hN⟩ := hFz
  have il : ∀ {g}, g ∈ Ine P → g ∈ loc F P := fun h => ⟨Ine_le_Dec P h, hD (Ine_le_Dec P h)⟩
  rcases flat_core hl11 (hT l) (hS l) (Fr.iota E) i (residueEmbedding_cyclotomic_eq E i)
    (fun a => DFunLike.congr_fun (RingHom.ext_zmod ((Fr.iota E).comp (algebraMap _ _)) i) a) F2 s A ha with ⟨X₁, κ, h1, h2⟩ | h2
  · exact .inl (isPeuRamifieeOnInertia_of_unitKummerClass hP hj (fun a ha b hb => hom a (il ha) b (il hb)) fN (fun g hg => hN g ⟨il hg.1, hg.2⟩) X₁ κ h1 h2)
  · refine .inr (hasLevelTwoFundamentalTrace_of_trace_eq hP hj h2 fun γ _ n hn => i.injective ?_)
    have := tr_of (ha γ)
    rw [hn, map_natCast] at this
    rw [map_natCast, ← this]

theorem det_contragredientGLTwo_mul_det {A : Type} [CommRing A] (x : GL (Fin 2) A) : (ContragredientGLTwo x).val.det * x.val.det = 1 := by
  rw [contragredientGLTwo_val, Matrix.det_transpose, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]
  simp

theorem det_part (hl11 : 11 ≤ l) (fd : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) (hD : Dec P ≤ Gal F)
    {i : ZMod l →+* kl l} {r : Rep 2 (ZMod l)} (hdet : ∀ g ∈ loc F P, (r g).val.det = eb l g) {σ : Rep 2 (Ol l)}
    (hσ : σ ∈ LocalLiftingRing.Lifts (loc F P) (KhareWintenbergerLifts.dl i r)) (hb : Box 2 1 F P σ) : ∀ g ∈ Ine P, AutomorphyLiftingStatement.eps l g * (gen σ g).val.det = 1 := by
  obtain ⟨j, hj⟩ := (trans l).ex P hP hlP
  obtain ⟨E, ρ, X, μ, Y, fE, e, hf, -⟩ := Fr.exists_isFontaineLaffaille (fLess' l) (fontaineLaffailleCrystalline_holds l) (by omega) ⟨fd, hP, hlP⟩ hD hj hb
  have := fE
  have := Fr.fin_res E
  have F1 := AinfFrobeniusEquations.IsFontaineLaffaille.map (AinfFrobeniusEquations.res l (OE E)) hf
  have mem : ∀ γ, res j γ ∈ loc F P := fun γ => ⟨LarsenPink.res_dec hj γ, hD (LarsenPink.res_dec hj γ)⟩
  have ha : ∀ γ, GeneralLinearGroup.map (Fr.iota E) (BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E)).toRingHom ρ γ) =
      1 * GeneralLinearGroup.map i (ContragredientGLTwo (r (res j γ))) * 1⁻¹ := fun γ => by
    rw [red_eq e γ, hσ.2 _ (mem γ)]
    simp
    rfl
  have hs := sum_one hl11 (Fr.iota E) i (residueEmbedding_cyclotomic_eq E i) F1 fun γ _ => by
    have := det_of (ha γ)
    rwa [hdet _ (mem γ), modCyclotomic_res_eq_localModCyclotomic] at this
  have D := o.isFontaineLaffaille_det hf
  obtain ⟨c1, -, w1⟩ := fontaineLaffailleCrystalline_holds l 1 (2 * 1) E _ _ _ _ fE (by omega) D
  set d : PadicHodge.Γ l → (OE E)ˣ := fun g => GeneralLinearGroup.det (ρ g) with hd
  set τ : LRep l 1 := toL (r1 fun g => cyclotomicCharacterUnits (OE E) g * d g) with hτ
  obtain ⟨c2, -, -, sh⟩ := (local_admissibility_laws l).twist 1 ⊤ (toL (r1 d)) τ 1 fun g _ => Matrix.ext fun a b => by
    fin_cases a; fin_cases b
    simp [hτ, rankOneRep_val_apply, coe_cyclotomicCharacterUnits_eq_epsL]
  have hT : ∀ γ, HasHT ⊤ τ γ {0} := fun γ n => by
    have w := Fr.ht_all w1 γ (n + 1)
    rw [sh, ← w, hs]
    simp [Multiset.count_singleton]
  intro g hg
  obtain ⟨γ, rfl, dg⟩ := exists_res_eq_of_mem_inertia hP hj hg
  have u := o.unr_of (c2 c1) hT dg
  rw [hτ, rankOneRep_val_apply] at u
  have e1 : (gen σ (res j γ)).val.det = ((d γ : (OE E)ˣ) : OE E) := by
    have := congrArg (fun x : GL (Fin 2) (Ql l) => x.val.det) (e γ)
    change _ = (gen σ (res j γ)).val.det at this
    rw [← this]
    exact (RingHom.map_det (OE E).val.toRingHom _).symm
  rw [e1, (trans l).eps j γ]
  simpa [coe_cyclotomicCharacterUnits_eq_epsL] using u

theorem lift_gl (c : GL (Fin 2) (kl l)) : ∃ C : GL (Fin 2) (Ol l), GeneralLinearGroup.map (residue (Ol l)) C = c := by
  obtain ⟨m, hm⟩ : ∃ m : Matrix (Fin 2) (Fin 2) (Ol l), ∀ a b, residue (Ol l) (m a b) = c.val a b :=
    ⟨fun a b => Function.surjInv residue_surjective (c.val a b), fun _ _ => Function.surjInv_eq _ _⟩
  have e : (residue (Ol l)).mapMatrix m = c.val := Matrix.ext fun a b => hm a b
  have u : IsUnit m.det := by
    refine (residue_ne_zero_iff_isUnit _).1 ?_
    rw [RingHom.map_det, e]
    exact c.det_ne_zero
  exact ⟨GeneralLinearGroup.mk'' m u, Units.ext e⟩

theorem fin_lift (a : LocalLiftingRing.At l F P) (hd : Dec P ≤ Gal F) (hj : Ind j P) (hl3 : 3 ≤ l) {E : PadicHodge.PadicCoeffField l}
    (fd : FiniteDimensional ℚ_[l] E) {ρ : PadicHodge.Γ l → GL (Fin 2) (OE E)} {X : GL (Fin 2) (OE E)}
    {Y : Matrix (Fin 2) (Fin 2) (AinfWithCoefficients l (OE E))} (hf : IsFontaineLaffaille (p := l) 1 X ![0, 1] ρ Y) (t₀ : PadicHodge.Γ l → GL (Fin 2) (Ol l))
    (Q₀ : GL (Fin 2) (Ql l)) (e : ∀ γ, GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (t₀ γ) = Q₀ * toL ρ γ * Q₀⁻¹)
    (ρb : Rep 2 (kl l)) (c : GL (Fin 2) (kl l))
    (hc : ∀ γ, ρb (res j γ) = c * GeneralLinearGroup.map (residue (Ol l)) (t₀ γ) * c⁻¹) :
    ∃ σ ∈ LocalLiftingRing.Lifts (loc F P) ρb, D.cris 2 l F P σ ∧ D.dR 2 l F P σ (PolarisedDeformation.eta l 2) := by
  obtain ⟨C, rfl⟩ := lift_gl c
  set σ : Rep 2 (Ol l) := fun g => C * t₀ (Function.invFun (res j) g) * C⁻¹ with hσ
  have inj := ((trans l).inj j).1
  have ev : ∀ γ, σ (res j γ) = C * t₀ γ * C⁻¹ := fun γ => by
    simp only [hσ, Function.leftInverse_invFun inj γ]
  set Q := GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) C * Q₀ with hQ
  have hp : ∀ g ∈ (⊤ : Subgroup (PadicHodge.Γ l)), localPullbackRep j σ g = Q * toL ρ g * Q⁻¹ := fun g _ => by
    change GeneralLinearGroup.map _ (σ (res j g)) = _
    rw [ev, map_mul, map_mul, map_inv, e, hQ]
    group
  have top := Fr.localSubgroup_eq_top hd hj
  obtain ⟨c₁, d₁, w₁⟩ := fontaineLaffailleCrystalline_holds l 2 1 E X ![0, 1] ρ Y fd (by omega) hf
  have r := local_properties_restrict_iso (local_admissibility_laws l) isOpen_univ le_rfl hp
  have cT := r.1 c₁
  have dT := r.2.2.1 d₁
  have hT := ((r.2.2.2.1 ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ d₁)).2 _ _).1 w₁
  have hdr : D.dR 2 l F P σ (fun _ => Finset.univ.val.map fun i => ((![0, 1] i : ℕ) : ℤ)) :=
    deRham_of_one_embedding (local_admissibility_laws l) hj a.1 (by rw [top]; exact dT) fun γ => by rw [top]; exact Fr.ht_all hT γ
  have ee : (PolarisedDeformation.eta l 2) = fun _ => Finset.univ.val.map fun i => ((![0, 1] i : ℕ) : ℤ) := by
    funext x
    simp only [PolarisedDeformation.eta]
    congr 1
    funext i
    fin_cases i <;> simp
  refine ⟨σ, ⟨((trans l).rep 2 P j F σ hj a.1).2 (by rw [top]; exact cT.1), fun g hg => ?_⟩,
    cris_one (local_admissibility_laws l) hj a.1 (by rw [top]; exact cT), ee ▸ hdr⟩
  obtain ⟨γ, rfl⟩ := LarsenPink.res_surj a.2.1 hj hg.1
  rw [hc]
  change GeneralLinearGroup.map _ (σ (res j γ)) = _
  rw [ev, map_mul, map_mul, map_inv]
end TotallyRealModularity.FontaineLaffaille.w
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open TotallyRealModularity.FontaineLaffaille.h (ce rootOfUnityPow IsInertialKummerGenerator)
open TotallyRealModularity.FontaineLaffaille.o (r1 cyclotomicCharacterUnits coe_cyclotomicCharacterUnits_eq_epsL rankOneRep_val_apply coe_cyclotomicCharacterUnits_eq_algebraMap)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.w
variable {l : ℕ} [hl : Fact l.Prime] {P : Ideal Zb} {j : Qb →+* Ql l} {F : Fld}

def algebraPadicIntZMod : Algebra ℤ_[l] (ZMod l) := (PadicInt.toZMod (p := l)).toAlgebra
attribute [local instance] algebraPadicIntZMod

theorem cy_zmod_eq_ce (γ : PadicHodge.Γ l) : cy l (ZMod l) γ = ce γ := rfl

abbrev BasePadicIntegers (l : ℕ) [Fact l.Prime] : Subalgebra ℤ_[l] (Qp l) := OE (⊥ : PadicHodge.PadicCoeffField l)

theorem coe_algebraMap_basePadicIntegers (a : ℤ_[l]) : ((algebraMap ℤ_[l] (BasePadicIntegers l) a : BasePadicIntegers l) : Qp l) = algebraMap ℚ_[l] (Qp l) (a : ℚ_[l]) :=
  IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (Qp l) a

theorem bijective_algebraMap_basePadicIntegers : Function.Bijective (algebraMap ℤ_[l] (BasePadicIntegers l)) := by
  refine ⟨fun a b e => Subtype.ext ((algebraMap ℚ_[l] (Qp l)).injective ?_), fun x => ?_⟩
  · rw [← coe_algebraMap_basePadicIntegers, ← coe_algebraMap_basePadicIntegers, e]
  · obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 x.2.1
    have n : ‖q‖ ≤ 1 := by
      have := x.2.2
      rwa [← hq, PadicAlgCl.norm_extends] at this
    exact ⟨⟨q, n⟩, Subtype.ext ((coe_algebraMap_basePadicIntegers _).trans hq)⟩

def eO : ℤ_[l] ≃+* BasePadicIntegers l := RingEquiv.ofBijective (algebraMap ℤ_[l] (BasePadicIntegers l)) bijective_algebraMap_basePadicIntegers

def reductionToZMod : BasePadicIntegers l →ₐ[ℤ_[l]] ZMod l :=
  { (PadicInt.toZMod (p := l)).comp ((eO (l := l)).symm : BasePadicIntegers l ≃+* ℤ_[l]).toRingHom with
    commutes' := fun a => by
      change PadicInt.toZMod (eO.symm (eO a)) = _
      rw [RingEquiv.symm_apply_apply]
      rfl }

theorem fO_algebraMap_eq_toZMod (a : ℤ_[l]) : reductionToZMod (algebraMap ℤ_[l] (BasePadicIntegers l) a) = PadicInt.toZMod a := reductionToZMod.commutes a

theorem mem_maximalIdeal_of_fO_eq_zero {x : BasePadicIntegers l} (e : reductionToZMod x = 0) : x ∈ maximalIdeal (BasePadicIntegers l) := by
  obtain ⟨a, rfl⟩ := bijective_algebraMap_basePadicIntegers.2 x
  rw [fO_algebraMap_eq_toZMod] at e
  have h1 : a ∈ maximalIdeal ℤ_[l] := (PadicInt.ker_toZMod (p := l)) ▸ RingHom.mem_ker.2 e
  have h2 : ‖a‖ < 1 := PadicInt.mem_nonunits.1 ((mem_maximalIdeal _).1 h1)
  refine FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.2 ?_
  rw [coe_algebraMap_basePadicIntegers, PadicAlgCl.norm_extends]
  exact h2

def oI (E : PadicHodge.PadicCoeffField l) : OE E →+* Ol l := (OE E).val.toRingHom.codRestrict (Ol l) fun a => mem_padicClosureIntegers_iff_norm_le_one₂.2 a.2.2

theorem residue_inclusion_basePadicIntegers (i : ZMod l →+* kl l) (x : BasePadicIntegers l) : residue (Ol l) (oI ⊥ x) = i (reductionToZMod x) := by
  obtain ⟨a, rfl⟩ := bijective_algebraMap_basePadicIntegers.2 x
  rw [fO_algebraMap_eq_toZMod, ← res_z i]
  rfl

theorem res_map (i : ZMod l →+* kl l) (x : GL (Fin 2) (BasePadicIntegers l)) :
    GeneralLinearGroup.map (residue (Ol l)) (GeneralLinearGroup.map (oI ⊥) x) =
      GeneralLinearGroup.map i (GeneralLinearGroup.map reductionToZMod.toRingHom x) :=
  Units.ext (Matrix.ext fun a b => residue_inclusion_basePadicIntegers i (x.val a b))

theorem L2_map (i : ZMod l →+* kl l) {ρ : PadicHodge.Γ l → GL (Fin 2) (ZMod l)} (h2 : L2 l ρ) :
    L2 l fun γ => GeneralLinearGroup.map i (ρ γ) := fun π hπ g d => by
  obtain ⟨n, a, b⟩ := h2 π hπ g d
  refine ⟨n, a, ?_⟩
  rw [← map_inv, Matrix.trace_fin_two]
  change i _ + i _ = _
  rw [← map_add, ← Matrix.trace_fin_two, b, map_natCast]

theorem trace_inv_map_contragredientGLTwo (i : ZMod l →+* kl l) (x : GL (Fin 2) (ZMod l)) :
    (GeneralLinearGroup.map i (ContragredientGLTwo x))⁻¹.val.trace = i x.val.trace := by
  rw [← map_inv, Matrix.trace_fin_two]
  change i _ + i _ = _
  rw [← map_add, ← Matrix.trace_fin_two, Dl_inv_val_eq_transpose, Matrix.trace_transpose]

theorem no_l2 {ρ : PadicHodge.Γ l → GL (Fin 2) (ZMod l)} (h2 : L2 l ρ) (ht : ∀ γ, Deg γ 0 0 → (ρ γ)⁻¹.val.trace = 1 + ce γ) :
    False := by
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (l : Qp l) (n := l ^ 2 - 1) (by
    have := hl.out.two_le
    have : 2 ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left this 2
    omega)
  have N2 : 1 < l ^ 2 - 1 := by
    have := hl.out.two_le
    have : 2 ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left this 2
    omega
  have key : ∀ γ : PadicHodge.Γ l, Deg γ 0 0 → γ π = π := fun γ d => by
    obtain ⟨n, n1, n2⟩ := h2 π hπ γ d
    have m1 := v.det_res hπ d (n := (ce γ).val) fun ζ hζ => by
      obtain ⟨a, rfl⟩ := h.exists_rootOfUnityPow_eq_of_pow_eq_one hζ
      rw [h.galois_zz_eq_zz_ce_mul, rootOfUnityPow_pow, ZMod.natCast_zmod_val]
    have tw := v.Tm_om hπ γ
    have e : (n : ZMod l) = ((1 + (ce γ).val : ℕ) : ZMod l) := by
      rw [← n2, ht γ d]; simp
    have c1 := nat_close (p := l) e
    have n1' : ‖(n : Qp l) - (v.om π γ + v.om π γ ^ l)‖ < 1 := n1
    have hm : ‖(v.om π γ - 1) * (v.om π γ ^ l - 1)‖ < 1 := by
      have c2 := h.norm_sub_lt_of_lt₃ (h.norm_sub_lt_of_lt₃ n1' c1) m1
      rwa [show (n : Qp l) - (v.om π γ + v.om π γ ^ l) - ((n : Qp l) - ((1 + (ce γ).val : ℕ) : Qp l)) -
        (((ce γ).val : ℕ) - v.om π γ ^ (l + 1)) = (v.om π γ - 1) * (v.om π γ ^ l - 1) by push_cast; ring] at c2
    rw [norm_mul] at hm
    have a1 : ‖v.om π γ - 1‖ < 1 := by
      by_contra c
      have c := not_lt.1 c
      exact c.not_gt (h.one_of tw.n.le ((le_mul_of_one_le_left (norm_nonneg _) c).trans_lt hm))
    have e1 := h.sep tw ⟨1, Nat.coprime_one_left _, one_pow _⟩ a1
    exact (div_eq_one_iff_eq (v.pi0 hπ)).1 e1
  have rN : ‖π‖ ^ (l ^ 2 - 1) = ‖(l : Qp l)‖ := by rw [← norm_pow, hπ]
  have a1 : ‖π‖ < 1 := by
    by_contra c
    exact (h.np1 (p := l)).not_ge (rN ▸ one_le_pow₀ (not_lt.1 c))
  have a2 := h.disc key a1
  have a3 : ‖(l : Qp l)‖ ^ (l ^ 2 - 1) < ‖(l : Qp l)‖ := pow_lt_self_of_lt_one₀ h.np0 h.np1 N2
  have a4 := pow_le_pow_left₀ (norm_nonneg _) a2 (l ^ 2 - 1)
  rw [rN] at a4
  exact a3.not_ge a4

theorem fontaineLaffaille_aux {A : Type} [CommRing A] [Algebra ℤ_[l] A] {n h : ℕ} {X : GL (Fin n) A} {μ : Fin n → ℕ}
    {ρ : PadicHodge.Γ l → GL (Fin n) A} {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients l A)} (H : IsFontaineLaffaille (p := l) h X μ ρ Y) :
    IsFontaineLaffaille (p := l) (h + 1) X μ ρ Y := by
  obtain ⟨Y', e⟩ := H.inv
  exact ⟨fun a => (H.le a).trans (by omega), H.phi, ⟨iR l A (mu l) • Y', by rw [Matrix.mul_smul, e, smul_smul, pow_succ']⟩, H.gal⟩

theorem det_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : GL (Fin 2) A) :
    (GeneralLinearGroup.map f x).val.det = f x.val.det := (RingHom.map_det f _).symm

theorem fO_cyclotomicCharacterUnits_eq_ce (γ : PadicHodge.Γ l) : reductionToZMod ((cyclotomicCharacterUnits (BasePadicIntegers l) γ : (BasePadicIntegers l)ˣ) : BasePadicIntegers l) = ce γ := by
  rw [coe_cyclotomicCharacterUnits_eq_algebraMap, fO_algebraMap_eq_toZMod]; rfl

theorem map_algebraMap_map_integerInclusion (E : PadicHodge.PadicCoeffField l) (x : GL (Fin 2) (OE E)) : GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))
    (GeneralLinearGroup.map (oI E) x) = GeneralLinearGroup.map (OE E).val.toRingHom x :=
  Units.ext (Matrix.ext fun _ _ => rfl)

theorem exists_isFontaineLaffaille_levelTwo (hl11 : 11 ≤ l) : ∃ (ρ : PadicHodge.Γ l → GL (Fin 2) (BasePadicIntegers l)) (X : GL (Fin 2) (BasePadicIntegers l)) (Y : _),
    IsFontaineLaffaille (p := l) 1 X ![0, 1] ρ Y ∧ X.val 0 0 = 0 ∧ ∀ γ, reductionToZMod (ρ γ).val.det * ce γ = 1 := by
  have fd : FiniteDimensional ℚ_[l] (⊥ : PadicHodge.PadicCoeffField l) := inferInstance
  set β : PadicHodge.Γ l →* (BasePadicIntegers l)ˣ := (cyclotomicCharacterUnits (BasePadicIntegers l))⁻¹ with hβ
  obtain ⟨X₁, Y₁, F₁⟩ := o.flU hl11 fd β (o.cont_inv _ o.continuous_cyclotomicCharacterUnits) 1 le_rfl fun g _ => by simp [hβ]
  set x : (BasePadicIntegers l)ˣ := GeneralLinearGroup.det X₁ with hx
  let Xm : GL (Fin 2) (BasePadicIntegers l) := ⟨!![0, -(x : BasePadicIntegers l); 1, 0], !![0, 1; -((x⁻¹ : (BasePadicIntegers l)ˣ) : BasePadicIntegers l), 0],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  have hA : IsFiniteLocalPadicAlgebra l (BasePadicIntegers l) := ⟨inferInstance, inferInstance⟩
  obtain ⟨⟨ρ, Y, Fm⟩, -, -⟩ := fLex l 2 1 (BasePadicIntegers l) Xm ![0, 1] hA (by omega) (by intro j; fin_cases j <;> simp)
  have e1 : X₁ = GeneralLinearGroup.scalar (Fin 1) (GeneralLinearGroup.det Xm) := by
    have : GeneralLinearGroup.det Xm = x := Units.ext (by
      change (Xm.val).det = _
      simp [Xm, Matrix.det_fin_two])
    rw [this]
    refine Units.ext (Matrix.ext fun a b => ?_)
    fin_cases a; fin_cases b
    simp [hx, o.coe_det_generalLinearGroup_fin_one]
  have D := o.isFontaineLaffaille_det Fm
  have e2 : (fun _ : Fin 1 => ∑ i, (![0, 1] : Fin 2 → ℕ) i) = fun _ => 1 := by simp
  rw [← e1, e2] at D
  obtain ⟨-, -, uq⟩ := (fLex l 1 2 (BasePadicIntegers l) X₁ (fun _ => 1) hA (by omega) (fun _ => by omega)).2.1 (r1 β) Y₁ (fontaineLaffaille_aux F₁)
  obtain ⟨c, -, hc⟩ := uq _ _ D
  refine ⟨ρ, Xm, Y, Fm, by simp [Xm], fun γ => ?_⟩
  have e3 := congrArg (fun M : GL (Fin 1) (BasePadicIntegers l) => M.val 0 0) (hc γ)
  simp only [o.cj1, o.r1_val] at e3
  change ((GeneralLinearGroup.det (ρ γ) : (BasePadicIntegers l)ˣ) : BasePadicIntegers l) = _ at e3
  have e4 : (ρ γ).val.det = ((GeneralLinearGroup.det (ρ γ) : (BasePadicIntegers l)ˣ) : BasePadicIntegers l) := rfl
  rw [e4, e3, ← fO_cyclotomicCharacterUnits_eq_ce, ← map_mul, ← Units.val_mul, hβ]
  simp

theorem u2_app (hU : U2 l) (hl11 : 11 ≤ l) (a : LocalLiftingRing.At l F P) (hd : Dec P ≤ Gal F) (hj : Ind j P) (i : ZMod l →+* kl l)
    {r : Rep 2 (ZMod l)} (hfz : IsOpenKernelHom (loc F P) r) (hdet : ∀ g ∈ loc F P, (r g).val.det = eb l g) (hv : HasLevelTwoFundamentalTrace (Ine P) P r)
    {ρb : PadicHodge.Γ l → GL (Fin 2) (ZMod l)} (hρ : ∀ a b, ρb (a * b) = ρb a * ρb b) {U₁ : Subgroup (PadicHodge.Γ l)}
    (o₁ : IsOpen (U₁ : Set (PadicHodge.Γ l))) (h₁ : ∀ g ∈ U₁, ρb g = 1) (hd1 : ∀ γ, (ρb γ).val.det * ce γ = 1) (L0 : L2 l ρb) :
    ∃ c : GL (Fin 2) (kl l), ∀ γ, KhareWintenbergerLifts.dl i r (res j γ) = c * GeneralLinearGroup.map i (ρb γ) * c⁻¹ := by
  have hP := a.2.1
  obtain ⟨hom, N, fN, hN⟩ := hfz
  have mem : ∀ γ, res j γ ∈ loc F P := fun γ => ⟨LarsenPink.res_dec hj γ, hd (LarsenPink.res_dec hj γ)⟩
  have hd2 : ∀ γ, (ContragredientGLTwo (r (res j γ))).val.det * ce γ = 1 := fun γ => by
    have := det_contragredientGLTwo_mul_det (r (res j γ))
    rwa [hdet _ (mem γ), modCyclotomic_res_eq_localModCyclotomic] at this
  have c0 : ∀ γ, ce γ ≠ 0 := fun γ c => by
    have := hd1 γ
    rw [c, mul_zero] at this
    exact zero_ne_one this
  have o₂ := ((trans l).op P j N hj fN).1
  refine hU (fun γ => GeneralLinearGroup.map i (ρb γ)) (fun γ => KhareWintenbergerLifts.dl i r (res j γ)) (U₁ ⊓ localGaloisComap j N P) (by omega)
    (fun a _ b _ => by
      simp only [hρ, map_mul])
    (fun a _ b _ => by
      change GeneralLinearGroup.map i (ContragredientGLTwo (r (res j (a * b)))) = GeneralLinearGroup.map i (ContragredientGLTwo (r (res j a))) * GeneralLinearGroup.map i (ContragredientGLTwo (r (res j b)))
      rw [map_mul, hom _ (mem a) _ (mem b), map_mul, map_mul])
    (o₁.inter o₂) (fun g hg => by
      have e4 : r (res j g) = 1 := hN _ ⟨mem g, (LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg.2⟩
      refine ⟨by simp [h₁ g hg.1], ?_⟩
      change GeneralLinearGroup.map i (ContragredientGLTwo (r (res j g))) = 1
      simp [e4])
    (fun γ => (det_map i _).trans ((congrArg i (mul_right_cancel₀ (c0 γ) ((hd1 γ).trans (hd2 γ).symm))).trans (det_map i _).symm))
    (fun g dg n hn => by
      have e3 : (GeneralLinearGroup.map i (ρb g))⁻¹.val.det * i (ρb g).val.det = 1 := by
        rw [← det_map, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]
        simp
      have e4 : i (ρb g).val.det * i (ce g) = 1 := by rw [← map_mul, hd1, map_one]
      have e5 : ce g = n := by
        have := h.galois_zz_eq_zz_ce_mul g (1 : ZMod l)
        rw [hn _ (h.rootOfUnityPow_pow_eq_one _), rootOfUnityPow_pow] at this
        have := h.rootOfUnityPow_inj₂ this
        simpa using this.symm
      rw [← map_natCast i, ← e5]
      linear_combination (i (ce g)) * e3 - (GeneralLinearGroup.map i (ρb g))⁻¹.val.det * e4)
    (L2_map i L0)
    (l2_of hP hj hv fun γ _ => trace_inv_map_contragredientGLTwo i _)

theorem exists_crystalline_lift_of_levelTwo (hl11 : 11 ≤ l) (hS : AntidiagonalLevelTwoStatement l) (hU : U2 l) (a : LocalLiftingRing.At l F P) (hd : Dec P ≤ Gal F) (hj : Ind j P)
    (i : ZMod l →+* kl l) {r : Rep 2 (ZMod l)} (hfz : IsOpenKernelHom (loc F P) r) (hdet : ∀ g ∈ loc F P, (r g).val.det = eb l g)
    (hv : HasLevelTwoFundamentalTrace (Ine P) P r) : ∃ σ ∈ LocalLiftingRing.Lifts (loc F P) (KhareWintenbergerLifts.dl i r), D.cris 2 l F P σ ∧ D.dR 2 l F P σ (PolarisedDeformation.eta l 2) := by
  obtain ⟨ρ, X, Y, Fm, x0, hd0⟩ := exists_isFontaineLaffaille_levelTwo hl11
  have F1 := AinfFrobeniusEquations.IsFontaineLaffaille.map reductionToZMod Fm
  have hρ := AinfFrobeniusEquations.IsFontaineLaffaille.hom (by omega) F1
  have L0 : L2 l (BreuilKisin.psh reductionToZMod.toRingHom ρ) := hS (ZMod l) _ _ _ hl11 F1 (by
    change reductionToZMod (X.val 0 0) = 0
    rw [x0, map_zero])
  obtain ⟨U₁, o₁, h₁⟩ := AinfFrobeniusEquations.IsFontaineLaffaille.cts (by omega) F1 1
  obtain ⟨c₁, hc₁⟩ := u2_app hU hl11 a hd hj i hfz hdet hv hρ o₁ (fun g hg => Units.ext (Matrix.ext fun a b => by
      have := h₁ g hg trivial a b
      rw [pow_one, CharP.cast_eq_zero, zero_dvd_iff, Matrix.sub_apply, sub_eq_zero] at this
      exact this))
    (fun γ => by rw [show (BreuilKisin.psh reductionToZMod.toRingHom ρ γ).val.det = reductionToZMod (ρ γ).val.det from det_map reductionToZMod.toRingHom (ρ γ)]; exact hd0 γ) L0
  exact fin_lift a hd hj (by omega) inferInstance Fm (fun γ => GeneralLinearGroup.map (oI ⊥) (ρ γ)) 1
    (fun γ => by rw [one_mul, inv_one, mul_one]; exact map_algebraMap_map_integerInclusion ⊥ (ρ γ)) (KhareWintenbergerLifts.dl i r) c₁ fun γ => by
      rw [res_map i]
      exact hc₁ γ
end TotallyRealModularity.FontaineLaffaille.w
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open TotallyRealModularity.FontaineLaffaille.h (ce rootOfUnityPow IsInertialKummerGenerator)
open TotallyRealModularity.FontaineLaffaille.o (r1 cyclotomicCharacterUnits coe_cyclotomicCharacterUnits_eq_epsL rankOneRep_val_apply coe_cyclotomicCharacterUnits_eq_algebraMap tz toZMod_lift_eq_self)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.w
variable {l : ℕ} [hl : Fact l.Prime]
attribute [local instance] algebraPadicIntZMod

theorem d_ne {K : Type} [Field K] {T : GL (Fin 2) K} (b : T.val 1 0 = 0) : T.val 0 0 ≠ 0 ∧ T.val 1 1 ≠ 0 := by
  have d : T.val 0 0 * T.val 1 1 ≠ 0 := fun c => T.det_ne_zero (by simp [Matrix.det_fin_two, b, c])
  exact ⟨left_ne_zero_of_mul d, right_ne_zero_of_mul d⟩

theorem inv_tr {K : Type} [Field K] {T : GL (Fin 2) K} (b : T.val 1 0 = 0) :
    T⁻¹.val.trace = (T.val 0 0)⁻¹ + (T.val 1 1)⁻¹ := by
  have e := Sw_conj_Dl_val_of_upperTriangular b
  have e1 := congrArg Matrix.trace e
  rw [Units.val_mul, Units.val_mul, Matrix.trace_units_conj, contragredientGLTwo_val, Matrix.trace_transpose, Matrix.trace_fin_two_of] at e1
  rw [e1, add_comm]

theorem ent {k : Type} [Field k] {τ : PadicHodge.Γ l → GL (Fin 2) k} (hom : ∀ a b, τ (a * b) = τ a * τ b)
    (h10 : ∀ γ, (τ γ).val 1 0 = 0) (a b : PadicHodge.Γ l) : (τ (a * b)).val 0 0 = (τ a).val 0 0 * (τ b).val 0 0 ∧
      (τ (a * b)).val 1 1 = (τ a).val 1 1 * (τ b).val 1 1 ∧
      (τ (a * b)).val 0 1 = (τ a).val 0 0 * (τ b).val 0 1 + (τ a).val 0 1 * (τ b).val 1 1 := by
  rw [hom, Units.val_mul]
  simp [Matrix.mul_apply, Fin.sum_univ_two, h10]

theorem upperTriangular_ratio_cocycle {k : Type} [Field k] {τ : PadicHodge.Γ l → GL (Fin 2) k} (hom : ∀ a b, τ (a * b) = τ a * τ b)
    (h10 : ∀ γ, (τ γ).val 1 0 = 0) (a b : PadicHodge.Γ l) : (τ (a * b)).val 0 1 / (τ (a * b)).val 1 1 =
      (τ a).val 0 1 / (τ a).val 1 1 + ((τ a).val 0 0 / (τ a).val 1 1) * ((τ b).val 0 1 / (τ b).val 1 1) := by
  obtain ⟨-, e1, e2⟩ := ent hom h10 a b
  have := (d_ne (h10 a)).2
  have := (d_ne (h10 b)).2
  rw [e1, e2]
  field_simp
  ring

def tw {A : Type} [CommRing A] (u : A) (x : GL (Fin 2) A) (hx : x.val 1 0 = 0) : GL (Fin 2) A :=
  GeneralLinearGroup.mk'' !![x.val 0 0, u * x.val 0 1; 0, x.val 1 1] (by
    have : IsUnit x.val.det := (Matrix.isUnit_iff_isUnit_det _).1 x.isUnit
    rw [Matrix.det_fin_two] at this
    simpa [Matrix.det_fin_two_of, hx] using this)

theorem ex_v {D : PadicHodge.Γ l → GL (Fin 2) (ZMod l)} (hD : ∀ a b, D (a * b) = D a * D b) (h10 : ∀ γ, (D γ).val 1 0 = 0) :
    ∃ v : PadicHodge.Γ l →* (ZMod l)ˣ, ∀ g, (v g : ZMod l) = (D g).val 0 0 := by
  have h1 : D 1 = 1 := by
    have := hD 1 1
    rw [mul_one] at this
    exact left_eq_mul.1 this
  exact ⟨{ toFun := fun g => Units.mk0 _ (d_ne (h10 g)).1
           map_one' := Units.ext (by simp [h1])
           map_mul' := fun a b => Units.ext (by simpa using (ent hD h10 a b).1) }, fun _ => rfl⟩

def TeichmullerLiftBaseIntegers : (ZMod l)ˣ →* (BasePadicIntegers l)ˣ := (Units.map (algebraMap ℤ_[l] (BasePadicIntegers l)).toMonoidHom).comp (Units.map (tz (p := l)))

theorem fO_Tl_eq_self (x : (ZMod l)ˣ) : reductionToZMod ((TeichmullerLiftBaseIntegers x : (BasePadicIntegers l)ˣ) : BasePadicIntegers l) = x := by
  change reductionToZMod (algebraMap ℤ_[l] (BasePadicIntegers l) (tz (x : ZMod l))) = _
  rw [fO_algebraMap_eq_toZMod, toZMod_lift_eq_self]

theorem exists_fontaineLaffaille_lift_peuRamifiee (hl11 : 11 ≤ l) (hR : NonsplitCrystallineExtension l) {D : PadicHodge.Γ l → GL (Fin 2) (ZMod l)} (hD : ∀ a b, D (a * b) = D a * D b)
    {U₀ : Subgroup (PadicHodge.Γ l)} (oU : IsOpen (U₀ : Set (PadicHodge.Γ l))) (h1 : ∀ g ∈ U₀, D g = 1) (h10 : ∀ γ, (D γ).val 1 0 = 0)
    (hdt : ∀ γ, (D γ).val 0 0 * (D γ).val 1 1 * ce γ = 1) (hI : ∀ γ, Deg γ 0 0 → (D γ).val 0 0 = 1) :
    ∃ (ρ : PadicHodge.Γ l → GL (Fin 2) (BasePadicIntegers l)) (X : GL (Fin 2) (BasePadicIntegers l)) (Y : _), IsFontaineLaffaille (p := l) 1 X ![0, 1] ρ Y ∧
      (∀ γ, (ρ γ).val 1 0 = 0) ∧ (∀ γ, reductionToZMod ((ρ γ).val 0 0) = (D γ).val 0 0 ∧ reductionToZMod ((ρ γ).val 1 1) = (D γ).val 1 1) ∧
      ¬ ∃ b : BasePadicIntegers l, ∀ g, (ρ g).val 0 1 - ((ρ g).val 0 0 - (ρ g).val 1 1) * b ∈ maximalIdeal (BasePadicIntegers l) := by
  obtain ⟨v, hv⟩ := ex_v hD h10
  have v1 : ∀ g ∈ U₀, v g = 1 := fun g hg => Units.ext (by simp [hv, h1 g hg])
  set α : PadicHodge.Γ l →* (BasePadicIntegers l)ˣ := TeichmullerLiftBaseIntegers.comp v with hα
  set β : PadicHodge.Γ l →* (BasePadicIntegers l)ˣ := (cyclotomicCharacterUnits (BasePadicIntegers l))⁻¹ * α⁻¹ with hβ
  have cα : Continuous fun g => ((α g : BasePadicIntegers l) : Qp l) := o.cont_of_open U₀ oU fun g u hu => by
    have a1 : α u = 1 := by rw [hα, MonoidHom.comp_apply, v1 u hu, map_one]
    rw [map_mul, a1, mul_one]
  have cβ : Continuous fun g => ((β g : BasePadicIntegers l) : Qp l) := by
    have : (fun g => ((β g : BasePadicIntegers l) : Qp l)) = fun g => (((cyclotomicCharacterUnits (BasePadicIntegers l))⁻¹ g : BasePadicIntegers l) : Qp l) * ((α⁻¹ g : BasePadicIntegers l) : Qp l) := by
      funext g; simp [hβ]
    rw [this]
    exact (o.cont_inv _ o.continuous_cyclotomicCharacterUnits).mul (o.cont_inv _ cα)
  have aI : ∀ g, Deg g 0 0 → α g = 1 := fun g d => by
    have : v g = 1 := Units.ext (by rw [hv, hI g d]; rfl)
    rw [hα, MonoidHom.comp_apply, this, map_one]
  obtain ⟨ρ, X, Y, F, ht, ns⟩ := hR ⊥ α β inferInstance hl11 cα cβ fun g d => ⟨aI g d, by
    have e : cy l (BasePadicIntegers l) g = (cyclotomicCharacterUnits (BasePadicIntegers l) g : BasePadicIntegers l) := rfl
    rw [e, ← Units.val_mul, hβ]
    simp [aI g d]⟩
  have fa : ∀ g, reductionToZMod ((α g : (BasePadicIntegers l)ˣ) : BasePadicIntegers l) = (D g).val 0 0 := fun g => by
    rw [← hv, hα, MonoidHom.comp_apply, fO_Tl_eq_self]
  have fb : ∀ g, reductionToZMod ((β g : (BasePadicIntegers l)ˣ) : BasePadicIntegers l) = (D g).val 1 1 := fun g => by
    have e1 : (β g * α g * cyclotomicCharacterUnits (BasePadicIntegers l) g : (BasePadicIntegers l)ˣ) = 1 := by simp [hβ, mul_comm]
    have e2 := congrArg (fun x : (BasePadicIntegers l)ˣ => reductionToZMod (x : BasePadicIntegers l)) e1
    simp only [Units.val_mul, map_mul, fa, fO_cyclotomicCharacterUnits_eq_ce, Units.val_one, map_one] at e2
    have c0 : (D g).val 0 0 * ce g ≠ 0 := fun c => by
      have := hdt g
      rw [mul_right_comm, c, zero_mul] at this
      exact zero_ne_one this
    refine mul_right_cancel₀ c0 ?_
    linear_combination e2 - hdt g
  refine ⟨ρ, X, Y, F, fun g => (ht g).2.1, fun g => ?_, fun ⟨b, hb⟩ => ns ⟨b, fun g => ?_⟩⟩
  · rw [(ht g).1, (ht g).2.2]
    exact ⟨fa g, fb g⟩
  · have := hb g
    rwa [(ht g).1, (ht g).2.2] at this
end TotallyRealModularity.FontaineLaffaille.w
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open TotallyRealModularity.FontaineLaffaille.h (ce rootOfUnityPow IsInertialKummerGenerator)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.w
variable {l : ℕ} [hl : Fact l.Prime]
attribute [local instance] algebraPadicIntZMod

theorem unitClass_of_isUnitKummerClass {c : PadicHodge.Γ l → ZMod l} (e : IsUnitKummerClass l c) : IsUnitKummerClassOver l c := fun t => isUnitKummerClass_mul_add_coboundary e (t 1) 0 fun g _ => by
  have := t.map_smul (c g) 1
  rw [smul_eq_mul, mul_one, smul_eq_mul] at this
  rw [this]
  ring

theorem fontaineLaffaille_reduction_peuRamifiee (hl11 : 11 ≤ l) (hT : TriangularUnitClassStatement l) (hS : AntidiagonalLevelTwoStatement l) {X : GL (Fin 2) (ZMod l)} {ρ : PadicHodge.Γ l → GL (Fin 2) (ZMod l)}
    {Y : Matrix (Fin 2) (Fin 2) (AinfWithCoefficients l (ZMod l))} (F : IsFontaineLaffaille (p := l) 1 X ![0, 1] ρ Y) (h10 : ∀ γ, (ρ γ).val 1 0 = 0)
    (hI : ∀ γ, Deg γ 0 0 → (ρ γ).val 0 0 = 1 ∧ ce γ * (ρ γ).val 1 1 = 1) :
    IsUnitKummerClass l fun γ => (ρ γ).val 0 1 / (ρ γ).val 1 1 := by
  by_cases h0 : X.val 0 0 = 0
  · refine (no_l2 (hS (ZMod l) X ρ Y hl11 F h0) fun γ d => ?_).elim
    rw [inv_tr (h10 γ), (hI γ d).1, inv_one]
    congr 1
    exact inv_eq_of_mul_eq_one_left (hI γ d).2
  obtain ⟨c₀, c1, c2, c3⟩ := hT (ZMod l) X ρ Y hl11 F h0
  obtain ⟨g₀, d₀, n₀⟩ := h.ram (p := l) (by omega)
  have key : ∀ γ, (c₀ * ρ γ * c₀⁻¹).val * c₀.val = c₀.val * (ρ γ).val := fun γ => by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have w10 : c₀.val 1 0 = 0 := tri0 (key g₀) (h10 g₀) (c1 g₀) (by
    rw [(hI g₀ d₀).1]
    intro c
    have e := (c2 g₀ d₀).2
    rw [c, mul_one] at e
    exact n₀ e)
  obtain ⟨w0, w1⟩ := d_ne w10
  refine isUnitKummerClass_mul_add_coboundary (c3 LinearMap.id) (c₀.val 1 1 / c₀.val 0 0) (-(c₀.val 0 1) / c₀.val 0 0) fun γ d => ?_
  obtain ⟨-, -, t2, t3⟩ := upperTriangular_entries_of_intertwining (key γ) w10 w0 w1 (h10 γ)
  obtain ⟨a0, a1⟩ := hI γ d
  have n1 := (d_ne (h10 γ)).2
  rw [a0] at t3
  change (ρ γ).val 0 1 / (ρ γ).val 1 1 = _ * ((c₀ * ρ γ * c₀⁻¹).val 0 1 / (c₀ * ρ γ * c₀⁻¹).val 1 1) + _
  rw [t2]
  generalize (c₀ * ρ γ * c₀⁻¹).val 0 1 = y at t3 ⊢
  field_simp
  linear_combination -t3 - c₀.val 0 1 * a1

theorem exists_triangular_fontaineLaffaille_lift (hl11 : 11 ≤ l) (hH : H1u l) (hR : NonsplitCrystallineExtension l) (hT : TriangularUnitClassStatement l) (hS : AntidiagonalLevelTwoStatement l) {D : PadicHodge.Γ l → GL (Fin 2) (ZMod l)}
    (hD : ∀ a b, D (a * b) = D a * D b) {U₀ : Subgroup (PadicHodge.Γ l)} (oU : IsOpen (U₀ : Set (PadicHodge.Γ l))) (h1 : ∀ g ∈ U₀, D g = 1)
    (h10 : ∀ γ, (D γ).val 1 0 = 0) (hdt : ∀ γ, (D γ).val 0 0 * (D γ).val 1 1 * ce γ = 1)
    (hI : ∀ γ, Deg γ 0 0 → (D γ).val 0 0 = 1) (hU : IsUnitKummerClass l fun γ => (D γ).val 0 1 / (D γ).val 1 1) :
    ∃ (ρ : PadicHodge.Γ l → GL (Fin 2) (BasePadicIntegers l)) (X : GL (Fin 2) (BasePadicIntegers l)) (Y : _) (u : BasePadicIntegers l) (m : ∀ γ, (ρ γ).val 1 0 = 0)
      (N : GL (Fin 2) (ZMod l)), IsFontaineLaffaille (p := l) 1 X ![0, 1] ρ Y ∧ u ≠ 0 ∧
      ∀ γ, D γ = N * GeneralLinearGroup.map reductionToZMod.toRingHom (tw u (ρ γ) (m γ)) * N⁻¹ := by
  obtain ⟨ρ, X, Y, F, m10, fab, ns⟩ := exists_fontaineLaffaille_lift_peuRamifiee hl11 hR hD oU h1 h10 hdt hI
  have F1 := AinfFrobeniusEquations.IsFontaineLaffaille.map reductionToZMod F
  set ρb := BreuilKisin.psh reductionToZMod.toRingHom ρ with hρb
  have hρ : ∀ a b, ρb (a * b) = ρb a * ρb b := AinfFrobeniusEquations.IsFontaineLaffaille.hom (by omega) F1
  have ev : ∀ γ a b, (ρb γ).val a b = reductionToZMod ((ρ γ).val a b) := fun _ _ _ => rfl
  have b10 : ∀ γ, (ρb γ).val 1 0 = 0 := fun γ => by rw [ev, m10, map_zero]
  have b00 : ∀ γ, (ρb γ).val 0 0 = (D γ).val 0 0 := fun γ => by rw [ev, (fab γ).1]
  have b11 : ∀ γ, (ρb γ).val 1 1 = (D γ).val 1 1 := fun γ => by rw [ev, (fab γ).2]
  obtain ⟨U₁, o₁, h₁⟩ := AinfFrobeniusEquations.IsFontaineLaffaille.cts (by omega) F1 1
  have r1 : ∀ g ∈ U₁, ρb g = 1 := fun g hg => Units.ext (Matrix.ext fun a b => by
    have := h₁ g hg trivial a b
    rw [pow_one, CharP.cast_eq_zero, zero_dvd_iff, Matrix.sub_apply, sub_eq_zero] at this
    exact this)
  obtain ⟨v, hv⟩ := ex_v hD h10
  have w0 : ∀ γ, (D γ).val 1 1 ≠ 0 := fun γ => (d_ne (h10 γ)).2
  have v0 : ∀ γ, (D γ).val 0 0 ≠ 0 := fun γ => (d_ne (h10 γ)).1
  have ph : ∀ a, (D a).val 0 0 / (D a).val 1 1 = cy l (ZMod l) a * ((v ^ 2) a : (ZMod l)ˣ) := fun a => by
    have := w0 a
    rw [cy_zmod_eq_ce, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, hv, div_eq_iff this]
    linear_combination -(D a).val 0 0 * hdt a
  obtain ⟨A1, -, A3⟩ := hH (ZMod l) (v ^ 2) (fun γ => (ρb γ).val 0 1 / (ρb γ).val 1 1) (fun γ => (D γ).val 0 1 / (D γ).val 1 1)
    (U₀ ⊓ U₁) (by omega) (oU.inter o₁) (fun g hg => ⟨Units.ext (by simp [hv, h1 g hg.1]), by simp [r1 g hg.2], by simp [h1 g hg.1]⟩)
    (fun g d => Units.ext (by simp [hv, hI g d]))
    (fun a b => by
      rw [upperTriangular_ratio_cocycle hρ b10, b00, b11, ph])
    (fun a b => by
      rw [upperTriangular_ratio_cocycle hD h10, ph])
  have u1 : IsUnitKummerClassOver l fun γ => (ρb γ).val 0 1 / (ρb γ).val 1 1 := by
    by_cases hχ : v ^ 2 = 1
    · refine unitClass_of_isUnitKummerClass (fontaineLaffaille_reduction_peuRamifiee hl11 hT hS F1 b10 fun γ d => ?_)
      rw [b00, b11]
      refine ⟨hI γ d, ?_⟩
      have := hdt γ
      rw [hI γ d] at this
      linear_combination this
    · exact A1 hχ
  obtain ⟨a₁, a₂, b₀, hne, hab⟩ := A3 u1 (unitClass_of_isUnitKummerClass hU)
  simp only [← ph, b11] at hab
  have a2 : a₂ ≠ 0 := fun c => by
    have a1 : a₁ ≠ 0 := hne.resolve_right (not_not.2 c)
    refine ns ⟨(((b₀ / a₁).val : ℕ) : BasePadicIntegers l), fun g => mem_maximalIdeal_of_fO_eq_zero ?_⟩
    have e := hab g
    rw [c, zero_mul, add_zero] at e
    have wg := w0 g
    rw [map_sub, map_mul, map_sub, ← ev, (fab g).1, (fab g).2, map_natCast, ZMod.natCast_zmod_val]
    field_simp at e ⊢
    linear_combination e
  set u : ZMod l := -a₁ / a₂ with hu
  set e₀ : ZMod l := b₀ / a₂ with he
  have nz : ((u.val + l : ℕ) : BasePadicIntegers l) ≠ 0 := fun c => by
    have e : ((u.val + l : ℕ) : Qp l) = 0 := congrArg Subtype.val c
    have : u.val + l = 0 := by exact_mod_cast e
    have := hl.out.pos
    omega
  have fu : reductionToZMod ((u.val + l : ℕ) : BasePadicIntegers l) = u := by
    rw [map_natCast]; simp
  refine ⟨ρ, X, Y, _, m10, ⟨!![1, -e₀; 0, 1], !![1, e₀; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩,
    F, nz, fun γ => eq_mul_inv_of_mul_eq (Units.ext ?_)⟩
  have e := hab γ
  have wg := w0 γ
  have ee : (D γ).val 0 1 = u * (ρb γ).val 0 1 + ((D γ).val 0 0 - (D γ).val 1 1) * e₀ := by
    rw [hu, he]
    field_simp at e ⊢
    linear_combination e
  have t : (GeneralLinearGroup.map reductionToZMod.toRingHom (tw ((u.val + l : ℕ) : BasePadicIntegers l) (ρ γ) (m10 γ))).val =
      !![(D γ).val 0 0, u * (ρb γ).val 0 1; 0, (D γ).val 1 1] := by
    ext a b
    fin_cases a <;> fin_cases b
    · exact (fab γ).1
    · exact (map_mul reductionToZMod _ _).trans (by rw [fu]; rfl)
    · exact map_zero reductionToZMod
    · exact (fab γ).2
  rw [Units.val_mul, Units.val_mul, t]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
  rw [ee]
  ring
end TotallyRealModularity.FontaineLaffaille.w
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open TotallyRealModularity.FontaineLaffaille.h (ce rootOfUnityPow IsInertialKummerGenerator)
open TotallyRealModularity.FontaineLaffaille.o (cyclotomicCharacterUnits)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.w
variable {l : ℕ} [hl : Fact l.Prime] {P : Ideal Zb} {j : Qb →+* Ql l} {F : Fld}
attribute [local instance] algebraPadicIntZMod

theorem localModCyclotomic_conj (f g : PadicHodge.Γ l) : ce (f⁻¹ * g * f) = ce g := by
  have e : cyclotomicCharacterUnits (ZMod l) (f⁻¹ * g * f) = cyclotomicCharacterUnits (ZMod l) g := by
    rw [map_mul, map_mul, map_inv, mul_comm _ (cyclotomicCharacterUnits (ZMod l) f), mul_inv_cancel_left]
  exact congrArg Units.val e

theorem tri_all {s : PadicHodge.Γ l → GL (Fin 2) (ZMod l)} (hs : ∀ a b, s (a * b) = s a * s b) {κ : PadicHodge.Γ l → ZMod l}
    (hI : ∀ γ, Deg γ 0 0 → (s γ).val = !![ce γ, κ γ; 0, 1]) {g₀ : PadicHodge.Γ l} (d₀ : Deg g₀ 0 0) (n₀ : ce g₀ ≠ 1) (γ : PadicHodge.Γ l) :
    (s γ).val 1 0 = 0 := by
  have e : s g₀ * s γ = s γ * s (γ⁻¹ * g₀ * γ) := by
    rw [← hs, ← hs]
    congr 1
    group
  have e2 : ((s g₀).val * (s γ).val) 1 0 = ((s γ).val * (s (γ⁻¹ * g₀ * γ)).val) 1 0 := by
    rw [← Units.val_mul, ← Units.val_mul, e]
  rw [hI _ d₀, hI _ (deg_conj d₀), localModCyclotomic_conj] at e2
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e2
  have e3 : (s γ).val 1 0 * (1 - ce g₀) = 0 := by linear_combination e2
  exact (mul_eq_zero.1 e3).resolve_right (sub_ne_zero.2 n₀.symm)

theorem tw_conj {u : BasePadicIntegers l} (u0 : u ≠ 0) (x : GL (Fin 2) (BasePadicIntegers l)) (hx : x.val 1 0 = 0) :
    ∃ Q : GL (Fin 2) (Ql l), Q = GeneralLinearGroup.mkOfDetNeZero !![(u : Qp l), 0; 0, 1]
        (by simpa [Matrix.det_fin_two_of] using fun c => u0 (Subtype.ext c)) ∧
      GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (GeneralLinearGroup.map (oI ⊥) (tw u x hx)) =
      Q * GeneralLinearGroup.map (OE (⊥ : PadicHodge.PadicCoeffField l)).val.toRingHom x * Q⁻¹ := by
  refine ⟨_, rfl, eq_mul_inv_of_mul_eq (Units.ext ?_)⟩
  have t : (GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (GeneralLinearGroup.map (oI ⊥) (tw u x hx))).val =
      !![((x.val 0 0 : BasePadicIntegers l) : Qp l), (u : Qp l) * (x.val 0 1 : BasePadicIntegers l); 0, ((x.val 1 1 : BasePadicIntegers l) : Qp l)] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have t2 : (GeneralLinearGroup.map (OE (⊥ : PadicHodge.PadicCoeffField l)).val.toRingHom x).val =
      !![((x.val 0 0 : BasePadicIntegers l) : Qp l), ((x.val 0 1 : BasePadicIntegers l) : Qp l); 0, ((x.val 1 1 : BasePadicIntegers l) : Qp l)] := by
    ext a b
    fin_cases a <;> fin_cases b
    · rfl
    · rfl
    · exact (congrArg Subtype.val hx)
    · rfl
  rw [Units.val_mul, Units.val_mul, t, t2]
  change _ * !![(u : Qp l), 0; 0, 1] = !![(u : Qp l), 0; 0, 1] * _
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem exists_crystalline_lift_of_isPeuRamifieeOnInertia (hl11 : 11 ≤ l) (hH : H1u l) (hR : NonsplitCrystallineExtension l) (hT : TriangularUnitClassStatement l) (hS : AntidiagonalLevelTwoStatement l) (a : LocalLiftingRing.At l F P) (hd : Dec P ≤ Gal F)
    (hj : Ind j P) (i : ZMod l →+* kl l) {r : Rep 2 (ZMod l)} (hfz : IsOpenKernelHom (loc F P) r)
    (hdet : ∀ g ∈ loc F P, (r g).val.det = eb l g) (hp : IsPeuRamifieeOnInertia₂ P r) :
    ∃ σ ∈ LocalLiftingRing.Lifts (loc F P) (KhareWintenbergerLifts.dl i r), D.cris 2 l F P σ ∧ D.dR 2 l F P σ (PolarisedDeformation.eta l 2) := by
  have hP := a.2.1
  obtain ⟨X₀, κ, hκ, un⟩ := exists_triangular_unit_class_of_peuRamifiee hP hj hp
  obtain ⟨hom, N, fN, hN⟩ := hfz
  have mem : ∀ γ, res j γ ∈ loc F P := fun γ => ⟨LarsenPink.res_dec hj γ, hd (LarsenPink.res_dec hj γ)⟩
  set s : PadicHodge.Γ l → GL (Fin 2) (ZMod l) := fun γ => X₀ * r (res j γ) * X₀⁻¹ with hsd
  have hs : ∀ a b, s (a * b) = s a * s b := fun a b => by
    simp only [hsd, map_mul, hom _ (mem a) _ (mem b)]
    group
  obtain ⟨g₀, d₀, n₀⟩ := h.ram (p := l) (by omega)
  have t10 := tri_all hs hκ d₀ n₀
  set Dd : PadicHodge.Γ l → GL (Fin 2) (ZMod l) := fun γ => SwapMatrix * ContragredientGLTwo (s γ) * SwapMatrix⁻¹ with hDd
  have hD : ∀ a b, Dd (a * b) = Dd a * Dd b := fun a b => by
    simp only [hDd, hs, map_mul]
    group
  have hv : ∀ γ, (Dd γ).val = _ := fun γ => Sw_conj_Dl_val_of_upperTriangular (t10 γ)
  have o₂ := ((trans l).op P j N hj fN).1
  have dt : ∀ γ, (s γ).val 0 0 * (s γ).val 1 1 = ce γ := fun γ => by
    have e : (s γ).val.det = (r (res j γ)).val.det := by
      simp only [hsd, Units.val_mul]
      exact Matrix.det_units_conj X₀ _
    rw [Matrix.det_fin_two, t10, hdet _ (mem γ), modCyclotomic_res_eq_localModCyclotomic] at e
    simpa using e
  have n0 := fun γ => d_ne (t10 γ)
  have hU : IsUnitKummerClass l fun γ => (Dd γ).val 0 1 / (Dd γ).val 1 1 := isUnitKummerClass_mul_add_coboundary un (-1) 0 fun γ d => by
    have e := hκ γ d
    have e0 : (s γ).val 0 0 = ce γ := by simp [hsd, e]
    have e1 : (s γ).val 1 1 = 1 := by simp [hsd, e]
    have e2 : (s γ).val 0 1 = κ γ := by simp [hsd, e]
    have c0 := (n0 γ).1
    rw [e0] at c0
    rw [hv]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e0, e1, e2]
    field_simp
    ring
  obtain ⟨ρ, X, Y, u, m, Nm, Fm, u0, hDN⟩ := exists_triangular_fontaineLaffaille_lift hl11 hH hR hT hS hD o₂ (fun g hg => by
      have e4 : r (res j g) = 1 := hN _ ⟨mem g, (LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg⟩
      simp [hDd, hsd, e4])
    (fun γ => by rw [hv]; simp) (fun γ => by
      have := (n0 γ).1
      have := (n0 γ).2
      rw [hv]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← dt γ]
      field_simp)
    (fun γ d => by
      rw [hv]
      have e := hκ γ d
      have e1 : (s γ).val 1 1 = 1 := by simp [hsd, e]
      simp [e1]) hU
  set Y₁ := (ContragredientGLTwo X₀)⁻¹ * SwapMatrix⁻¹ * Nm with hY
  refine fin_lift a hd hj (by omega) inferInstance Fm (fun γ => GeneralLinearGroup.map (oI ⊥) (tw u (ρ γ) (m γ)))
    (GeneralLinearGroup.mkOfDetNeZero !![(u : Qp l), 0; 0, 1] (by simpa [Matrix.det_fin_two_of] using fun c => u0 (Subtype.ext c)))
    (fun γ => ?_) (KhareWintenbergerLifts.dl i r) (GeneralLinearGroup.map i Y₁) fun γ => ?_
  · obtain ⟨Q, rfl, e⟩ := tw_conj u0 (ρ γ) (m γ)
    exact e
  · rw [res_map i]
    have e : ContragredientGLTwo (r (res j γ)) = Y₁ * GeneralLinearGroup.map reductionToZMod.toRingHom (tw u (ρ γ) (m γ)) * Y₁⁻¹ := by
      have e1 : Dd γ = SwapMatrix * (ContragredientGLTwo X₀ * ContragredientGLTwo (r (res j γ)) * (ContragredientGLTwo X₀)⁻¹) * SwapMatrix⁻¹ := by
        simp only [hDd, hsd, map_mul, map_inv]
      have e2 := e1.symm.trans (hDN γ)
      calc ContragredientGLTwo (r (res j γ)) = (ContragredientGLTwo X₀)⁻¹ * SwapMatrix⁻¹ * (SwapMatrix * (ContragredientGLTwo X₀ * ContragredientGLTwo (r (res j γ)) * (ContragredientGLTwo X₀)⁻¹) * SwapMatrix⁻¹) * SwapMatrix * ContragredientGLTwo X₀ := by group
        _ = _ := by
          rw [e2, hY]
          group
    change GeneralLinearGroup.map i (ContragredientGLTwo (r (res j γ))) = _
    rw [e, map_mul, map_mul, map_inv]

theorem localCrystallineLiftSplit_of_local_inputs (H : ∀ (p : ℕ) [Fact p.Prime], H1u p ∧ NonsplitCrystallineExtension p ∧ TriangularUnitClassStatement p ∧ AntidiagonalLevelTwoStatement p ∧ U2 p) : LocalCrystallineLiftSplit := by
  refine ⟨10, fun l _ F P i r hC fd hP hlP hD hfz hdet hfl => ?_⟩
  obtain ⟨j, hj⟩ := (trans l).ex P hP hlP
  obtain ⟨h1, h2, h3, h4, h5⟩ := H l
  refine ⟨?_, fun σ hσ hb => det_part hC fd hP hlP hD hdet hσ hb⟩
  rcases hfl with hp | hv
  · exact exists_crystalline_lift_of_isPeuRamifieeOnInertia hC h1 h2 h3 h4 ⟨fd, hP, hlP⟩ hD hj i hfz hdet hp
  · exact exists_crystalline_lift_of_levelTwo hC h4 h5 ⟨fd, hP, hlP⟩ hD hj i hfz hdet hv
end TotallyRealModularity.FontaineLaffaille.w
end
end
section
namespace TotallyRealModularity.FontaineLaffaille
theorem flatOf : FlatOf := fun H =>
  ⟨w.localCrystallineLiftSplit_of_local_inputs H, w.boxFl (fun p _ => (H p).2.2.1) (fun p _ => (H p).2.2.2.1)⟩
end TotallyRealModularity.FontaineLaffaille
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.w
open TotallyRealModularity.FontaineLaffaille.h (ce rootOfUnityPow IsInertialKummerGenerator)
open TotallyRealModularity.FontaineLaffaille.o (r1 cyclotomicCharacterUnits coe_cyclotomicCharacterUnits_eq_epsL rankOneRep_val_apply coe_cyclotomicCharacterUnits_eq_algebraMap tz toZMod_lift_eq_self)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.NebentypusFlatReduction
variable {l : ℕ} [hl : Fact l.Prime] {P : Ideal Zb} {j : Qb →+* Ql l} {F : Fld}
attribute [local instance] w.algebraPadicIntZMod

theorem crystallineReductionFlat_of_triangular_supersingular (hT : ∀ (p : ℕ) [Fact p.Prime], TriangularUnitClassStatement p) (hS : ∀ (p : ℕ) [Fact p.Prime], AntidiagonalLevelTwoStatement p) : SerreNebentypus.T.CrystallineReductionFlat := by
  refine ⟨10, fun l _ F P R r hC fd hP hlP hD hR hFz hdet hdual hbox => ?_⟩
  have hl11 : 11 ≤ l := hC
  obtain ⟨j, hj⟩ := (trans l).ex P hP hlP
  obtain ⟨E, ρ, X, μ, Y, fE, e, hf, -⟩ := Fr.exists_isFontaineLaffaille (fLess' l) (fontaineLaffailleCrystalline_holds l) (by omega) ⟨fd, hP, hlP⟩ hD hj hbox
  obtain ⟨i, A, hA⟩ := hdual
  have := fE
  have := Fr.fin_res E
  have : CharP (kl l) l := charP_of_injective_ringHom i.injective l
  have : CharP (ResidueField (OE E)) l := (RingHom.charP_iff (Fr.iota E) (Fr.iota E).injective l).2 inferInstance
  let _ : Algebra (ZMod l) (ResidueField (OE E)) := ZMod.algebra _ l
  set ρb := BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E)).toRingHom ρ with hρb
  have F1 := AinfFrobeniusEquations.IsFontaineLaffaille.map (AinfFrobeniusEquations.res l (OE E)) hf
  set s : PadicHodge.Γ l → GL (Fin 2) (ZMod l) := fun γ => r (res j γ) with hs
  have mem : ∀ γ, res j γ ∈ loc F P := fun γ => ⟨LarsenPink.res_dec hj γ, hD (LarsenPink.res_dec hj γ)⟩
  have ha : ∀ γ, GeneralLinearGroup.map (Fr.iota E) (ρb γ) = A * GeneralLinearGroup.map i (ContragredientGLTwo (s γ)) * A⁻¹ := fun γ => by
    rw [hρb, red_eq e γ]
    exact Units.ext (hA _ (mem γ))
  have hd : ∀ γ, Deg γ 0 0 → Fr.iota E (ρb γ).val.det * i (ce γ) = 1 := fun γ d => by
    have := det_of (ha γ)
    rwa [hs, hdet _ (((trans l).ine P j γ hj).2 d), modCyclotomic_res_eq_localModCyclotomic] at this
  obtain ⟨X', Y', F2⟩ := norm01 F1 (sum_one hl11 (Fr.iota E) i (residueEmbedding_cyclotomic_eq E i) F1 hd)
  obtain ⟨hom, N, fN, hN⟩ := hFz
  have il : ∀ {g}, g ∈ Ine P → g ∈ loc F P := fun h => ⟨Ine_le_Dec P h, hD (Ine_le_Dec P h)⟩
  rcases flat_core hl11 (hT l) (hS l) (Fr.iota E) i (residueEmbedding_cyclotomic_eq E i)
    (fun a => DFunLike.congr_fun (RingHom.ext_zmod ((Fr.iota E).comp (algebraMap _ _)) i) a) F2 s A ha with ⟨X₁, κ, h1, h2⟩ | h2
  · exact .inl (isPeuRamifieeOnInertia_of_unitKummerClass hP hj (fun a ha b hb => hom a (il ha) b (il hb)) fN (fun g hg => hN g ⟨il hg.1, hg.2⟩) X₁ κ h1 h2)
  · refine .inr (hasLevelTwoFundamentalTrace_of_trace_eq hP hj h2 fun γ _ n hn => i.injective ?_)
    have := tr_of (ha γ)
    rw [hn, map_natCast] at this
    rw [map_natCast, ← this]

theorem det_part1 (hl11 : 11 ≤ l) (fd : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) (hD : Dec P ≤ Gal F)
    {i : ZMod l →+* kl l} {r : Rep 2 (ZMod l)} (hdet : ∀ g ∈ Ine P, (r g).val.det = eb l g) {σ : Rep 2 (Ol l)}
    (hσ : σ ∈ LocalLiftingRing.Lifts (loc F P) (KhareWintenbergerLifts.dl i r)) (hb : Box 2 1 F P σ) : ∀ g ∈ Ine P, AutomorphyLiftingStatement.eps l g * (gen σ g).val.det = 1 := by
  obtain ⟨j, hj⟩ := (trans l).ex P hP hlP
  obtain ⟨E, ρ, X, μ, Y, fE, e, hf, -⟩ := Fr.exists_isFontaineLaffaille (fLess' l) (fontaineLaffailleCrystalline_holds l) (by omega) ⟨fd, hP, hlP⟩ hD hj hb
  have := fE
  have := Fr.fin_res E
  have F1 := AinfFrobeniusEquations.IsFontaineLaffaille.map (AinfFrobeniusEquations.res l (OE E)) hf
  have mem : ∀ γ, res j γ ∈ loc F P := fun γ => ⟨LarsenPink.res_dec hj γ, hD (LarsenPink.res_dec hj γ)⟩
  have ha : ∀ γ, GeneralLinearGroup.map (Fr.iota E) (BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E)).toRingHom ρ γ) =
      1 * GeneralLinearGroup.map i (ContragredientGLTwo (r (res j γ))) * 1⁻¹ := fun γ => by
    rw [red_eq e γ, hσ.2 _ (mem γ)]
    simp
    rfl
  have hs := sum_one hl11 (Fr.iota E) i (residueEmbedding_cyclotomic_eq E i) F1 fun γ d => by
    have := det_of (ha γ)
    rwa [hdet _ (((trans l).ine P j γ hj).2 d), modCyclotomic_res_eq_localModCyclotomic] at this
  have D := o.isFontaineLaffaille_det hf
  obtain ⟨c1, -, w1⟩ := fontaineLaffailleCrystalline_holds l 1 (2 * 1) E _ _ _ _ fE (by omega) D
  set d : PadicHodge.Γ l → (OE E)ˣ := fun g => GeneralLinearGroup.det (ρ g) with hd
  set τ : LRep l 1 := toL (r1 fun g => cyclotomicCharacterUnits (OE E) g * d g) with hτ
  obtain ⟨c2, -, -, sh⟩ := (local_admissibility_laws l).twist 1 ⊤ (toL (r1 d)) τ 1 fun g _ => Matrix.ext fun a b => by
    fin_cases a; fin_cases b
    simp [hτ, rankOneRep_val_apply, coe_cyclotomicCharacterUnits_eq_epsL]
  have hT : ∀ γ, HasHT ⊤ τ γ {0} := fun γ n => by
    have w := Fr.ht_all w1 γ (n + 1)
    rw [sh, ← w, hs]
    simp [Multiset.count_singleton]
  intro g hg
  obtain ⟨γ, rfl, dg⟩ := exists_res_eq_of_mem_inertia hP hj hg
  have u := o.unr_of (c2 c1) hT dg
  rw [hτ, rankOneRep_val_apply] at u
  have e1 : (gen σ (res j γ)).val.det = ((d γ : (OE E)ˣ) : OE E) := by
    have := congrArg (fun x : GL (Fin 2) (Ql l) => x.val.det) (e γ)
    change _ = (gen σ (res j γ)).val.det at this
    rw [← this]
    exact (RingHom.map_det (OE E).val.toRingHom _).symm
  rw [e1, (trans l).eps j γ]
  simpa [coe_cyclotomicCharacterUnits_eq_epsL] using u

theorem exists_isOpen_localModCyclotomic_eq_one : ∃ U : Subgroup (PadicHodge.Γ l), IsOpen (U : Set (PadicHodge.Γ l)) ∧ ∀ g ∈ U, ce g = 1 :=
  ⟨MulAction.stabilizer (PadicHodge.Γ l) (rootOfUnityPow (1 : ZMod l)), stabilizer_isOpen_of_isIntegral _, fun g hg => by
    have e : g (rootOfUnityPow (1 : ZMod l)) = rootOfUnityPow 1 := hg
    rw [h.galois_zz_eq_zz_ce_mul, mul_one] at e
    exact h.rootOfUnityPow_inj₂ e⟩

theorem ex_beta (v : PadicHodge.Γ l →* (ZMod l)ˣ) {U : Subgroup (PadicHodge.Γ l)} (oU : IsOpen (U : Set (PadicHodge.Γ l))) (h1 : ∀ g ∈ U, v g = 1)
    (hI : ∀ g, Deg g 0 0 → ce g * v g = 1) : ∃ β : PadicHodge.Γ l →* (BasePadicIntegers l)ˣ, (Continuous fun g => ((β g : BasePadicIntegers l) : Qp l)) ∧
      (∀ g, Deg g 0 0 → cyclotomicCharacterUnits (BasePadicIntegers l) g * β g = 1) ∧ ∀ g, reductionToZMod (β g : BasePadicIntegers l) = v g := by
  obtain ⟨V, oV, hV⟩ := exists_isOpen_localModCyclotomic_eq_one (l := l)
  set t : PadicHodge.Γ l →* (ZMod l)ˣ := cyclotomicCharacterUnits (ZMod l) * v with ht
  have tv : ∀ g, (t g : ZMod l) = ce g * v g := fun g => rfl
  set α : PadicHodge.Γ l →* (BasePadicIntegers l)ˣ := TeichmullerLiftBaseIntegers.comp t with hα
  have a1 : ∀ g, ce g * v g = 1 → α g = 1 := fun g e => by
    have : t g = 1 := Units.ext (by rw [tv, e]; rfl)
    rw [hα, MonoidHom.comp_apply, this, map_one]
  have cα : Continuous fun g => ((α g : BasePadicIntegers l) : Qp l) := o.cont_of_open (U ⊓ V) (oU.inter oV) fun g u hu => by
    rw [map_mul, a1 u (by rw [hV u hu.2, h1 u hu.1]; simp), mul_one]
  refine ⟨(cyclotomicCharacterUnits (BasePadicIntegers l))⁻¹ * α, (o.cont_inv _ o.continuous_cyclotomicCharacterUnits).mul cα, fun g d => by simp [a1 g (hI g d)], fun g => ?_⟩
  have e1 : (((cyclotomicCharacterUnits (BasePadicIntegers l))⁻¹ * α : PadicHodge.Γ l →* (BasePadicIntegers l)ˣ) g * cyclotomicCharacterUnits (BasePadicIntegers l) g : (BasePadicIntegers l)ˣ) = α g := by simp [mul_comm]
  have e2 := congrArg (fun x : (BasePadicIntegers l)ˣ => reductionToZMod (x : BasePadicIntegers l)) e1
  simp only [Units.val_mul, map_mul, fO_cyclotomicCharacterUnits_eq_ce] at e2
  rw [hα, MonoidHom.comp_apply, fO_Tl_eq_self, tv] at e2
  exact mul_right_cancel₀ (cyclotomicCharacterUnits (ZMod l) g).ne_zero (e2.trans (mul_comm _ _))

theorem exists_isFontaineLaffaille_levelTwo_of_character (hl11 : 11 ≤ l) (β : PadicHodge.Γ l →* (BasePadicIntegers l)ˣ) (cβ : Continuous fun g => ((β g : BasePadicIntegers l) : Qp l))
    (hβ : ∀ g, Deg g 0 0 → cyclotomicCharacterUnits (BasePadicIntegers l) g * β g = 1) : ∃ (ρ : PadicHodge.Γ l → GL (Fin 2) (BasePadicIntegers l)) (X : GL (Fin 2) (BasePadicIntegers l)) (Y : _),
    IsFontaineLaffaille (p := l) 1 X ![0, 1] ρ Y ∧ X.val 0 0 = 0 ∧ ∀ γ, (ρ γ).val.det = β γ := by
  have fd : FiniteDimensional ℚ_[l] (⊥ : PadicHodge.PadicCoeffField l) := inferInstance
  obtain ⟨X₁, Y₁, F₁⟩ := o.flU hl11 fd β cβ 1 le_rfl fun g d => by simpa using hβ g d
  set x : (BasePadicIntegers l)ˣ := GeneralLinearGroup.det X₁ with hx
  let Xm : GL (Fin 2) (BasePadicIntegers l) := ⟨!![0, -(x : BasePadicIntegers l); 1, 0], !![0, 1; -((x⁻¹ : (BasePadicIntegers l)ˣ) : BasePadicIntegers l), 0],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  have hA : IsFiniteLocalPadicAlgebra l (BasePadicIntegers l) := ⟨inferInstance, inferInstance⟩
  obtain ⟨⟨ρ, Y, Fm⟩, -, -⟩ := fLex l 2 1 (BasePadicIntegers l) Xm ![0, 1] hA (by omega) (by intro j; fin_cases j <;> simp)
  have e1 : X₁ = GeneralLinearGroup.scalar (Fin 1) (GeneralLinearGroup.det Xm) := by
    have : GeneralLinearGroup.det Xm = x := Units.ext (by
      change (Xm.val).det = _
      simp [Xm, Matrix.det_fin_two])
    rw [this]
    refine Units.ext (Matrix.ext fun a b => ?_)
    fin_cases a; fin_cases b
    simp [hx, o.coe_det_generalLinearGroup_fin_one]
  have D := o.isFontaineLaffaille_det Fm
  have e2 : (fun _ : Fin 1 => ∑ i, (![0, 1] : Fin 2 → ℕ) i) = fun _ => 1 := by simp
  rw [← e1, e2] at D
  obtain ⟨-, -, uq⟩ := (fLex l 1 2 (BasePadicIntegers l) X₁ (fun _ => 1) hA (by omega) (fun _ => by omega)).2.1 (r1 β) Y₁ (fontaineLaffaille_aux F₁)
  obtain ⟨c, -, hc⟩ := uq _ _ D
  refine ⟨ρ, Xm, Y, Fm, by simp [Xm], fun γ => ?_⟩
  have e3 := congrArg (fun M : GL (Fin 1) (BasePadicIntegers l) => M.val 0 0) (hc γ)
  simp only [o.cj1, o.r1_val] at e3
  change ((GeneralLinearGroup.det (ρ γ) : (BasePadicIntegers l)ˣ) : BasePadicIntegers l) = _ at e3
  exact e3

theorem exists_conj_of_levelTwo_of_det_eq (hU : U2 l) (hl11 : 11 ≤ l) (a : LocalLiftingRing.At l F P) (hd : Dec P ≤ Gal F) (hj : Ind j P) (i : ZMod l →+* kl l)
    {r : Rep 2 (ZMod l)} (hfz : IsOpenKernelHom (loc F P) r) (hdet : ∀ g ∈ Ine P, (r g).val.det = eb l g) (hv : HasLevelTwoFundamentalTrace (Ine P) P r)
    {ρb : PadicHodge.Γ l → GL (Fin 2) (ZMod l)} (hρ : ∀ a b, ρb (a * b) = ρb a * ρb b) {U₁ : Subgroup (PadicHodge.Γ l)}
    (o₁ : IsOpen (U₁ : Set (PadicHodge.Γ l))) (h₁ : ∀ g ∈ U₁, ρb g = 1) 
    (hd1 : ∀ γ, (ρb γ).val.det = (ContragredientGLTwo (r (res j γ))).val.det) (L0 : L2 l ρb) :
    ∃ c : GL (Fin 2) (kl l), ∀ γ, KhareWintenbergerLifts.dl i r (res j γ) = c * GeneralLinearGroup.map i (ρb γ) * c⁻¹ := by
  have hP := a.2.1
  obtain ⟨hom, N, fN, hN⟩ := hfz
  have mem : ∀ γ, res j γ ∈ loc F P := fun γ => ⟨LarsenPink.res_dec hj γ, hd (LarsenPink.res_dec hj γ)⟩
  have hd2 : ∀ γ, Deg γ 0 0 → (ContragredientGLTwo (r (res j γ))).val.det * ce γ = 1 := fun γ d => by
    have := det_contragredientGLTwo_mul_det (r (res j γ))
    rwa [hdet _ (((trans l).ine P j γ hj).2 d), modCyclotomic_res_eq_localModCyclotomic] at this
  have o₂ := ((trans l).op P j N hj fN).1
  refine hU (fun γ => GeneralLinearGroup.map i (ρb γ)) (fun γ => KhareWintenbergerLifts.dl i r (res j γ)) (U₁ ⊓ localGaloisComap j N P) (by omega)
    (fun a _ b _ => by
      simp only [hρ, map_mul])
    (fun a _ b _ => by
      change GeneralLinearGroup.map i (ContragredientGLTwo (r (res j (a * b)))) = GeneralLinearGroup.map i (ContragredientGLTwo (r (res j a))) * GeneralLinearGroup.map i (ContragredientGLTwo (r (res j b)))
      rw [map_mul, hom _ (mem a) _ (mem b), map_mul, map_mul])
    (o₁.inter o₂) (fun g hg => by
      have e4 : r (res j g) = 1 := hN _ ⟨mem g, (LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg.2⟩
      refine ⟨by simp [h₁ g hg.1], ?_⟩
      change GeneralLinearGroup.map i (ContragredientGLTwo (r (res j g))) = 1
      simp [e4])
    (fun γ => (w.det_map i _).trans ((congrArg i (hd1 γ)).trans (w.det_map i _).symm))
    (fun g dg n hn => by
      have e3 : (GeneralLinearGroup.map i (ρb g))⁻¹.val.det * i (ρb g).val.det = 1 := by
        rw [← w.det_map, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]
        simp
      have e4 : i (ρb g).val.det * i (ce g) = 1 := by rw [← map_mul, hd1, hd2 g dg, map_one]
      have e5 : ce g = n := by
        have := h.galois_zz_eq_zz_ce_mul g (1 : ZMod l)
        rw [hn _ (h.rootOfUnityPow_pow_eq_one _), rootOfUnityPow_pow] at this
        have := h.rootOfUnityPow_inj₂ this
        simpa using this.symm
      rw [← map_natCast i, ← e5]
      linear_combination (i (ce g)) * e3 - (GeneralLinearGroup.map i (ρb g))⁻¹.val.det * e4)
    (L2_map i L0)
    (l2_of hP hj hv fun γ _ => trace_inv_map_contragredientGLTwo i _)

theorem exists_crystalline_deRham_lift_of_levelTwo (hl11 : 11 ≤ l) (hS : AntidiagonalLevelTwoStatement l) (hU : U2 l) (a : LocalLiftingRing.At l F P) (hd : Dec P ≤ Gal F) (hj : Ind j P)
    (i : ZMod l →+* kl l) {r : Rep 2 (ZMod l)} (hfz : IsOpenKernelHom (loc F P) r) (hdet : ∀ g ∈ Ine P, (r g).val.det = eb l g)
    (hv : HasLevelTwoFundamentalTrace (Ine P) P r) : ∃ σ ∈ LocalLiftingRing.Lifts (loc F P) (KhareWintenbergerLifts.dl i r), D.cris 2 l F P σ ∧ D.dR 2 l F P σ (PolarisedDeformation.eta l 2) := by
  obtain ⟨hom, N, fN, hN⟩ := id hfz
  have mem : ∀ γ, res j γ ∈ loc F P := fun γ => ⟨LarsenPink.res_dec hj γ, hd (LarsenPink.res_dec hj γ)⟩
  let v : PadicHodge.Γ l →* (ZMod l)ˣ := MonoidHom.mk' (fun γ => GeneralLinearGroup.det (ContragredientGLTwo (r (res j γ)))) fun a b => by
    rw [map_mul, hom _ (mem a) _ (mem b), map_mul, map_mul]
  have hv' : ∀ γ, (v γ : ZMod l) = (ContragredientGLTwo (r (res j γ))).val.det := fun _ => rfl
  obtain ⟨β, cβ, hβ, fβ⟩ := ex_beta v ((trans l).op P j N hj fN).1 (fun g hg => Units.ext (by
      rw [hv', hN _ ⟨mem g, (LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg⟩]; simp)) fun γ d => by
    have := det_contragredientGLTwo_mul_det (r (res j γ))
    rwa [hdet _ (((trans l).ine P j γ hj).2 d), modCyclotomic_res_eq_localModCyclotomic, mul_comm] at this
  obtain ⟨ρ, X, Y, Fm, x0, hd0⟩ := exists_isFontaineLaffaille_levelTwo_of_character hl11 β cβ hβ
  have F1 := AinfFrobeniusEquations.IsFontaineLaffaille.map reductionToZMod Fm
  have hρ := AinfFrobeniusEquations.IsFontaineLaffaille.hom (by omega) F1
  have L0 : L2 l (BreuilKisin.psh reductionToZMod.toRingHom ρ) := hS (ZMod l) _ _ _ hl11 F1 (by
    change reductionToZMod (X.val 0 0) = 0
    rw [x0, map_zero])
  obtain ⟨U₁, o₁, h₁⟩ := AinfFrobeniusEquations.IsFontaineLaffaille.cts (by omega) F1 1
  obtain ⟨c₁, hc₁⟩ := exists_conj_of_levelTwo_of_det_eq hU hl11 a hd hj i hfz hdet hv hρ o₁ (fun g hg => Units.ext (Matrix.ext fun a b => by
      have := h₁ g hg trivial a b
      rw [pow_one, CharP.cast_eq_zero, zero_dvd_iff, Matrix.sub_apply, sub_eq_zero] at this
      exact this))
    (fun γ => by rw [show (BreuilKisin.psh reductionToZMod.toRingHom ρ γ).val.det = reductionToZMod (ρ γ).val.det from w.det_map reductionToZMod.toRingHom (ρ γ), hd0, fβ, hv']) L0
  exact fin_lift a hd hj (by omega) inferInstance Fm (fun γ => GeneralLinearGroup.map (oI ⊥) (ρ γ)) 1
    (fun γ => by rw [one_mul, inv_one, mul_one]; exact map_algebraMap_map_integerInclusion ⊥ (ρ γ)) (KhareWintenbergerLifts.dl i r) c₁ fun γ => by
      rw [res_map i]
      exact hc₁ γ
end TotallyRealModularity.NebentypusFlatReduction
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.w
open TotallyRealModularity.FontaineLaffaille.h (ce rootOfUnityPow IsInertialKummerGenerator)
open TotallyRealModularity.FontaineLaffaille.o (r1 cyclotomicCharacterUnits coe_cyclotomicCharacterUnits_eq_epsL rankOneRep_val_apply coe_cyclotomicCharacterUnits_eq_algebraMap tz toZMod_lift_eq_self)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.NebentypusFlatReduction
variable {l : ℕ} [hl : Fact l.Prime] {P : Ideal Zb} {j : Qb →+* Ql l} {F : Fld}
attribute [local instance] w.algebraPadicIntZMod

theorem ex_w {D : PadicHodge.Γ l → GL (Fin 2) (ZMod l)} (hD : ∀ a b, D (a * b) = D a * D b) (h10 : ∀ γ, (D γ).val 1 0 = 0) :
    ∃ v : PadicHodge.Γ l →* (ZMod l)ˣ, ∀ g, (v g : ZMod l) = (D g).val 1 1 := by
  have h1 : D 1 = 1 := by
    have := hD 1 1
    rw [mul_one] at this
    exact left_eq_mul.1 this
  exact ⟨{ toFun := fun g => Units.mk0 _ (d_ne (h10 g)).2
           map_one' := Units.ext (by simp [h1])
           map_mul' := fun a b => Units.ext (by simpa using (ent hD h10 a b).2.1) }, fun _ => rfl⟩

theorem exists_fontaineLaffaille_lift_peuRamifiee_inertialDet (hl11 : 11 ≤ l) (hR : NonsplitCrystallineExtension l) {D : PadicHodge.Γ l → GL (Fin 2) (ZMod l)} (hD : ∀ a b, D (a * b) = D a * D b)
    {U₀ : Subgroup (PadicHodge.Γ l)} (oU : IsOpen (U₀ : Set (PadicHodge.Γ l))) (h1 : ∀ g ∈ U₀, D g = 1) (h10 : ∀ γ, (D γ).val 1 0 = 0)
    (hdt : ∀ γ, Deg γ 0 0 → ce γ * (D γ).val 1 1 = 1) (hI : ∀ γ, Deg γ 0 0 → (D γ).val 0 0 = 1) :
    ∃ (ρ : PadicHodge.Γ l → GL (Fin 2) (BasePadicIntegers l)) (X : GL (Fin 2) (BasePadicIntegers l)) (Y : _), IsFontaineLaffaille (p := l) 1 X ![0, 1] ρ Y ∧
      (∀ γ, (ρ γ).val 1 0 = 0) ∧ (∀ γ, reductionToZMod ((ρ γ).val 0 0) = (D γ).val 0 0 ∧ reductionToZMod ((ρ γ).val 1 1) = (D γ).val 1 1) ∧
      ¬ ∃ b : BasePadicIntegers l, ∀ g, (ρ g).val 0 1 - ((ρ g).val 0 0 - (ρ g).val 1 1) * b ∈ maximalIdeal (BasePadicIntegers l) := by
  obtain ⟨v, hv⟩ := ex_v hD h10
  have v1 : ∀ g ∈ U₀, v g = 1 := fun g hg => Units.ext (by simp [hv, h1 g hg])
  set α : PadicHodge.Γ l →* (BasePadicIntegers l)ˣ := TeichmullerLiftBaseIntegers.comp v with hα
  obtain ⟨v', hv'⟩ := ex_w hD h10
  obtain ⟨β, cβ, hβ, fβ⟩ := ex_beta v' oU (fun g hg => Units.ext (by simp [hv', h1 g hg])) fun g d => by rw [hv', hdt g d]
  have cα : Continuous fun g => ((α g : BasePadicIntegers l) : Qp l) := o.cont_of_open U₀ oU fun g u hu => by
    have a1 : α u = 1 := by rw [hα, MonoidHom.comp_apply, v1 u hu, map_one]
    rw [map_mul, a1, mul_one]
  have aI : ∀ g, Deg g 0 0 → α g = 1 := fun g d => by
    have : v g = 1 := Units.ext (by rw [hv, hI g d]; rfl)
    rw [hα, MonoidHom.comp_apply, this, map_one]
  obtain ⟨ρ, X, Y, F, ht, ns⟩ := hR ⊥ α β inferInstance hl11 cα cβ fun g d => ⟨aI g d, congrArg Units.val (hβ g d)⟩
  have fa : ∀ g, reductionToZMod ((α g : (BasePadicIntegers l)ˣ) : BasePadicIntegers l) = (D g).val 0 0 := fun g => by
    rw [← hv, hα, MonoidHom.comp_apply, fO_Tl_eq_self]
  have fb : ∀ g, reductionToZMod ((β g : (BasePadicIntegers l)ˣ) : BasePadicIntegers l) = (D g).val 1 1 := fun g => (fβ g).trans (hv' g)
  refine ⟨ρ, X, Y, F, fun g => (ht g).2.1, fun g => ?_, fun ⟨b, hb⟩ => ns ⟨b, fun g => ?_⟩⟩
  · rw [(ht g).1, (ht g).2.2]
    exact ⟨fa g, fb g⟩
  · have := hb g
    rwa [(ht g).1, (ht g).2.2] at this

theorem exists_triangular_fontaineLaffaille_lift_inertialDet (hl11 : 11 ≤ l) (hH : H1u l) (hR : NonsplitCrystallineExtension l) (hT : TriangularUnitClassStatement l) (hS : AntidiagonalLevelTwoStatement l) {D : PadicHodge.Γ l → GL (Fin 2) (ZMod l)}
    (hD : ∀ a b, D (a * b) = D a * D b) {U₀ : Subgroup (PadicHodge.Γ l)} (oU : IsOpen (U₀ : Set (PadicHodge.Γ l))) (h1 : ∀ g ∈ U₀, D g = 1)
    (h10 : ∀ γ, (D γ).val 1 0 = 0) (hdt : ∀ γ, Deg γ 0 0 → ce γ * (D γ).val 1 1 = 1)
    (hI : ∀ γ, Deg γ 0 0 → (D γ).val 0 0 = 1) (hU : IsUnitKummerClass l fun γ => (D γ).val 0 1 / (D γ).val 1 1) :
    ∃ (ρ : PadicHodge.Γ l → GL (Fin 2) (BasePadicIntegers l)) (X : GL (Fin 2) (BasePadicIntegers l)) (Y : _) (u : BasePadicIntegers l) (m : ∀ γ, (ρ γ).val 1 0 = 0)
      (N : GL (Fin 2) (ZMod l)), IsFontaineLaffaille (p := l) 1 X ![0, 1] ρ Y ∧ u ≠ 0 ∧
      ∀ γ, D γ = N * GeneralLinearGroup.map reductionToZMod.toRingHom (tw u (ρ γ) (m γ)) * N⁻¹ := by
  obtain ⟨ρ, X, Y, F, m10, fab, ns⟩ := exists_fontaineLaffaille_lift_peuRamifiee_inertialDet hl11 hR hD oU h1 h10 hdt hI
  have F1 := AinfFrobeniusEquations.IsFontaineLaffaille.map reductionToZMod F
  set ρb := BreuilKisin.psh reductionToZMod.toRingHom ρ with hρb
  have hρ : ∀ a b, ρb (a * b) = ρb a * ρb b := AinfFrobeniusEquations.IsFontaineLaffaille.hom (by omega) F1
  have ev : ∀ γ a b, (ρb γ).val a b = reductionToZMod ((ρ γ).val a b) := fun _ _ _ => rfl
  have b10 : ∀ γ, (ρb γ).val 1 0 = 0 := fun γ => by rw [ev, m10, map_zero]
  have b00 : ∀ γ, (ρb γ).val 0 0 = (D γ).val 0 0 := fun γ => by rw [ev, (fab γ).1]
  have b11 : ∀ γ, (ρb γ).val 1 1 = (D γ).val 1 1 := fun γ => by rw [ev, (fab γ).2]
  obtain ⟨U₁, o₁, h₁⟩ := AinfFrobeniusEquations.IsFontaineLaffaille.cts (by omega) F1 1
  have r1 : ∀ g ∈ U₁, ρb g = 1 := fun g hg => Units.ext (Matrix.ext fun a b => by
    have := h₁ g hg trivial a b
    rw [pow_one, CharP.cast_eq_zero, zero_dvd_iff, Matrix.sub_apply, sub_eq_zero] at this
    exact this)
  obtain ⟨v, hv⟩ := ex_v hD h10
  have w0 : ∀ γ, (D γ).val 1 1 ≠ 0 := fun γ => (d_ne (h10 γ)).2
  have v0 : ∀ γ, (D γ).val 0 0 ≠ 0 := fun γ => (d_ne (h10 γ)).1
  obtain ⟨v', hv'⟩ := ex_w hD h10
  obtain ⟨V, oV, hV⟩ := exists_isOpen_localModCyclotomic_eq_one (l := l)
  let γc : PadicHodge.Γ l →* (ZMod l)ˣ := cyclotomicCharacterUnits (ZMod l) * v'
  let χ : PadicHodge.Γ l →* (ZMod l)ˣ := v * γc⁻¹
  have hχ : ∀ a, (χ a : ZMod l) = (D a).val 0 0 / (ce a * (D a).val 1 1) := fun a => by
    rw [← hv, ← hv']
    change ((v a * (γc a)⁻¹ : (ZMod l)ˣ) : ZMod l) = _
    rw [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
    rfl
  have ph : ∀ a, (D a).val 0 0 / (D a).val 1 1 = cy l (ZMod l) a * (χ a : (ZMod l)ˣ) := fun a => by
    have := w0 a
    have c0 : ce a ≠ 0 := (cyclotomicCharacterUnits (ZMod l) a).ne_zero
    rw [cy_zmod_eq_ce, hχ]
    field_simp
  obtain ⟨A1, -, A3⟩ := hH (ZMod l) χ (fun γ => (ρb γ).val 0 1 / (ρb γ).val 1 1) (fun γ => (D γ).val 0 1 / (D γ).val 1 1)
    ((U₀ ⊓ U₁) ⊓ V) (by omega) ((oU.inter o₁).inter oV) (fun g hg => ⟨Units.ext (by simp [hχ, h1 g hg.1.1, hV g hg.2]),
      by simp [r1 g hg.1.2], by simp [h1 g hg.1.1]⟩)
    (fun g d => Units.ext (by simp [hχ, hI g d, hdt g d]))
    (fun a b => by
      rw [w.upperTriangular_ratio_cocycle hρ b10, b00, b11, ph])
    (fun a b => by
      rw [w.upperTriangular_ratio_cocycle hD h10, ph])
  have u1 : IsUnitKummerClassOver l fun γ => (ρb γ).val 0 1 / (ρb γ).val 1 1 := by
    by_cases hχ1 : χ = 1
    · refine unitClass_of_isUnitKummerClass (fontaineLaffaille_reduction_peuRamifiee hl11 hT hS F1 b10 fun γ d => ?_)
      rw [b00, b11]
      exact ⟨hI γ d, hdt γ d⟩
    · exact A1 hχ1
  obtain ⟨a₁, a₂, b₀, hne, hab⟩ := A3 u1 (unitClass_of_isUnitKummerClass hU)
  simp only [← ph, b11] at hab
  have a2 : a₂ ≠ 0 := fun c => by
    have a1 : a₁ ≠ 0 := hne.resolve_right (not_not.2 c)
    refine ns ⟨(((b₀ / a₁).val : ℕ) : BasePadicIntegers l), fun g => mem_maximalIdeal_of_fO_eq_zero ?_⟩
    have e := hab g
    rw [c, zero_mul, add_zero] at e
    have wg := w0 g
    rw [map_sub, map_mul, map_sub, ← ev, (fab g).1, (fab g).2, map_natCast, ZMod.natCast_zmod_val]
    field_simp at e ⊢
    linear_combination e
  set u : ZMod l := -a₁ / a₂ with hu
  set e₀ : ZMod l := b₀ / a₂ with he
  have nz : ((u.val + l : ℕ) : BasePadicIntegers l) ≠ 0 := fun c => by
    have e : ((u.val + l : ℕ) : Qp l) = 0 := congrArg Subtype.val c
    have : u.val + l = 0 := by exact_mod_cast e
    have := hl.out.pos
    omega
  have fu : reductionToZMod ((u.val + l : ℕ) : BasePadicIntegers l) = u := by
    rw [map_natCast]; simp
  refine ⟨ρ, X, Y, _, m10, ⟨!![1, -e₀; 0, 1], !![1, e₀; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩,
    F, nz, fun γ => eq_mul_inv_of_mul_eq (Units.ext ?_)⟩
  have e := hab γ
  have wg := w0 γ
  have ee : (D γ).val 0 1 = u * (ρb γ).val 0 1 + ((D γ).val 0 0 - (D γ).val 1 1) * e₀ := by
    rw [hu, he]
    field_simp at e ⊢
    linear_combination e
  have t : (GeneralLinearGroup.map reductionToZMod.toRingHom (tw ((u.val + l : ℕ) : BasePadicIntegers l) (ρ γ) (m10 γ))).val =
      !![(D γ).val 0 0, u * (ρb γ).val 0 1; 0, (D γ).val 1 1] := by
    ext a b
    fin_cases a <;> fin_cases b
    · exact (fab γ).1
    · exact (map_mul reductionToZMod _ _).trans (by rw [fu]; rfl)
    · exact map_zero reductionToZMod
    · exact (fab γ).2
  rw [Units.val_mul, Units.val_mul, t]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
  rw [ee]
  ring

theorem exists_crystalline_lift_of_isPeuRamifiee (hl11 : 11 ≤ l) (hH : H1u l) (hR : NonsplitCrystallineExtension l) (hT : TriangularUnitClassStatement l) (hS : AntidiagonalLevelTwoStatement l) (a : LocalLiftingRing.At l F P) (hd : Dec P ≤ Gal F)
    (hj : Ind j P) (i : ZMod l →+* kl l) {r : Rep 2 (ZMod l)} (hfz : IsOpenKernelHom (loc F P) r)
    (hp : IsPeuRamifieeOnInertia₂ P r) :
    ∃ σ ∈ LocalLiftingRing.Lifts (loc F P) (KhareWintenbergerLifts.dl i r), D.cris 2 l F P σ ∧ D.dR 2 l F P σ (PolarisedDeformation.eta l 2) := by
  have hP := a.2.1
  obtain ⟨X₀, κ, hκ, un⟩ := exists_triangular_unit_class_of_peuRamifiee hP hj hp
  obtain ⟨hom, N, fN, hN⟩ := hfz
  have mem : ∀ γ, res j γ ∈ loc F P := fun γ => ⟨LarsenPink.res_dec hj γ, hd (LarsenPink.res_dec hj γ)⟩
  set s : PadicHodge.Γ l → GL (Fin 2) (ZMod l) := fun γ => X₀ * r (res j γ) * X₀⁻¹ with hsd
  have hs : ∀ a b, s (a * b) = s a * s b := fun a b => by
    simp only [hsd, map_mul, hom _ (mem a) _ (mem b)]
    group
  obtain ⟨g₀, d₀, n₀⟩ := h.ram (p := l) (by omega)
  have t10 := tri_all hs hκ d₀ n₀
  set Dd : PadicHodge.Γ l → GL (Fin 2) (ZMod l) := fun γ => SwapMatrix * ContragredientGLTwo (s γ) * SwapMatrix⁻¹ with hDd
  have hD : ∀ a b, Dd (a * b) = Dd a * Dd b := fun a b => by
    simp only [hDd, hs, map_mul]
    group
  have hv : ∀ γ, (Dd γ).val = _ := fun γ => Sw_conj_Dl_val_of_upperTriangular (t10 γ)
  have o₂ := ((trans l).op P j N hj fN).1
  have n0 := fun γ => d_ne (t10 γ)
  have hU : IsUnitKummerClass l fun γ => (Dd γ).val 0 1 / (Dd γ).val 1 1 := isUnitKummerClass_mul_add_coboundary un (-1) 0 fun γ d => by
    have e := hκ γ d
    have e0 : (s γ).val 0 0 = ce γ := by simp [hsd, e]
    have e1 : (s γ).val 1 1 = 1 := by simp [hsd, e]
    have e2 : (s γ).val 0 1 = κ γ := by simp [hsd, e]
    have c0 := (n0 γ).1
    rw [e0] at c0
    rw [hv]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e0, e1, e2]
    field_simp
    ring
  obtain ⟨ρ, X, Y, u, m, Nm, Fm, u0, hDN⟩ := exists_triangular_fontaineLaffaille_lift_inertialDet hl11 hH hR hT hS hD o₂ (fun g hg => by
      have e4 : r (res j g) = 1 := hN _ ⟨mem g, (LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg⟩
      simp [hDd, hsd, e4])
    (fun γ => by rw [hv]; simp) (fun γ d => by
      have c0 := (n0 γ).1
      have e := hκ γ d
      have e0 : (s γ).val 0 0 = ce γ := by simp [hsd, e]
      rw [e0] at c0
      rw [hv]
      simp [e0, c0])
    (fun γ d => by
      rw [hv]
      have e := hκ γ d
      have e1 : (s γ).val 1 1 = 1 := by simp [hsd, e]
      simp [e1]) hU
  set Y₁ := (ContragredientGLTwo X₀)⁻¹ * SwapMatrix⁻¹ * Nm with hY
  refine fin_lift a hd hj (by omega) inferInstance Fm (fun γ => GeneralLinearGroup.map (oI ⊥) (tw u (ρ γ) (m γ)))
    (GeneralLinearGroup.mkOfDetNeZero !![(u : Qp l), 0; 0, 1] (by simpa [Matrix.det_fin_two_of] using fun c => u0 (Subtype.ext c)))
    (fun γ => ?_) (KhareWintenbergerLifts.dl i r) (GeneralLinearGroup.map i Y₁) fun γ => ?_
  · obtain ⟨Q, rfl, e⟩ := tw_conj u0 (ρ γ) (m γ)
    exact e
  · rw [res_map i]
    have e : ContragredientGLTwo (r (res j γ)) = Y₁ * GeneralLinearGroup.map reductionToZMod.toRingHom (tw u (ρ γ) (m γ)) * Y₁⁻¹ := by
      have e1 : Dd γ = SwapMatrix * (ContragredientGLTwo X₀ * ContragredientGLTwo (r (res j γ)) * (ContragredientGLTwo X₀)⁻¹) * SwapMatrix⁻¹ := by
        simp only [hDd, hsd, map_mul, map_inv]
      have e2 := e1.symm.trans (hDN γ)
      calc ContragredientGLTwo (r (res j γ)) = (ContragredientGLTwo X₀)⁻¹ * SwapMatrix⁻¹ * (SwapMatrix * (ContragredientGLTwo X₀ * ContragredientGLTwo (r (res j γ)) * (ContragredientGLTwo X₀)⁻¹) * SwapMatrix⁻¹) * SwapMatrix * ContragredientGLTwo X₀ := by group
        _ = _ := by
          rw [e2, hY]
          group
    change GeneralLinearGroup.map i (ContragredientGLTwo (r (res j γ))) = _
    rw [e, map_mul, map_mul, map_inv]

theorem localCrystallineLift_of_flat (H : ∀ (p : ℕ) [Fact p.Prime], H1u p ∧ NonsplitCrystallineExtension p ∧ TriangularUnitClassStatement p ∧ AntidiagonalLevelTwoStatement p ∧ U2 p) : SerreNebentypus.T.LocalCrystallineLift := by
  refine ⟨10, fun l _ F P i r hC fd hP hlP hD hfz hdet hfl => ?_⟩
  obtain ⟨j, hj⟩ := (trans l).ex P hP hlP
  obtain ⟨h1, h2, h3, h4, h5⟩ := H l
  refine ⟨?_, fun σ hσ hb => det_part1 hC fd hP hlP hD hdet hσ hb⟩
  rcases hfl with hp | hv
  · exact exists_crystalline_lift_of_isPeuRamifiee hC h1 h2 h3 h4 ⟨fd, hP, hlP⟩ hD hj i hfz hp
  · exact exists_crystalline_deRham_lift_of_levelTwo hC h4 h5 ⟨fd, hP, hlP⟩ hD hj i hfz hdet hv
end TotallyRealModularity.NebentypusFlatReduction
end
end
section
namespace TotallyRealModularity.SerreNebentypus
theorem flatOf : T.FlatOf := fun H =>
  ⟨NebentypusFlatReduction.localCrystallineLift_of_flat H, NebentypusFlatReduction.crystallineReductionFlat_of_triangular_supersingular (fun p _ => (H p).2.2.1) (fun p _ => (H p).2.2.2.1)⟩
theorem ordOf : T.OrdOf := fun H => NebentypusFlatReduction.ordBox1 H
end TotallyRealModularity.SerreNebentypus
end
