import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
section
open Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def Br {A : Type} [Ring A] [Algebra ℂ A] (L : Matrix ι ι ℂ →ₗ[ℂ] A) : Prop :=
  ∀ X Y, L (X * Y - Y * X) = L X * L Y - L Y * L X
def GelfandInvariantsActBy {V : Type} [AddCommGroup V] [Module ℂ V] (L : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ V) (lam : ι → ℂ) (v : V) : Prop :=
  ∀ m, (UnitaryWhittaker.ElementaryImageMatrix L ^ m).trace v = UnitaryWhittaker.pp lam m • v
def CharacteristicIdentity : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : Type) [AddCommGroup V] [Module ℂ V]
  (L : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ V), Br L → ∀ (lam : ι → ℂ) (v : V), GelfandInvariantsActBy L lam v → ∀ a b,
  (Polynomial.aeval (UnitaryWhittaker.ElementaryImageMatrix L) (∏ i, (Polynomial.X - Polynomial.C (lam i + ((Fintype.card ι : ℂ) - 1) / 2)))) a b v = 0
structure UnitaryGKModule (sg : ι → Bool) (V : Type) [AddCommGroup V] [Module ℂ V] where
  ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  pd : LocalHarmonicAnalysis.PD ip
  L : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ V
  br : Br L
  adj : ∀ a b v w, ip (L (single a b 1) v) w = (if sg a = sg b then 1 else -1) * ip v (L (single b a 1) w)
  fin : ∀ v, ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ v ∈ U ∧
    ∀ a b, sg a = sg b → ∀ u ∈ U, L (single a b 1) u ∈ U
  int : ∀ a v (z : ℂ), v ≠ 0 → L (single a a 1) v = z • v → ∃ n : ℤ, z = n
structure PB (sg : ι → Bool) (ν κ : Type) [Fintype ν] [LinearOrder ν] [Fintype κ] where
  X : κ → Matrix ι ι ℂ
  Y : ν → Matrix ι ι ℂ
  c : κ → Matrix ν ν ℝ
  c_anti : ∀ a, (c a)ᵀ = -c a
  brXY : ∀ a j, X a * Y j - Y j * X a = ∑ i, (c a i j : ℂ) • Y i
  X_k : ∀ x a b, sg a ≠ sg b → X x a b = 0
  X_skew : ∀ x, (X x)ᴴ = -X x
  Y_p : ∀ i a b, sg a = sg b → Y i a b = 0
  spanX : ∀ a b, sg a = sg b → ∃ x : κ → ℂ, single a b 1 = ∑ t, x t • X t
  spanY : ∀ a b, sg a ≠ sg b → ∃ y : ν → ℂ, single a b 1 = ∑ i, y i • Y i
  card : Fintype.card ν = Fintype.card {p : ι × ι // sg p.1 ≠ sg p.2}
  indep : LinearIndependent ℂ Y
structure Coef (δ : Type) [Fintype δ] [DecidableEq δ] (lam : ι → ℂ) where
  ξ : Matrix ι ι ℂ →ₗ[ℂ] Matrix δ δ ℂ
  br : Br ξ
  adj : ∀ a b, (ξ (single a b 1))ᴴ = ξ (single b a 1)
  int : ∀ a (v : δ → ℂ) (z : ℂ), v ≠ 0 → ξ (single a a 1) *ᵥ v = z • v → ∃ n : ℤ, z = n
  inf : ∀ m, ((Matrix.of fun a b => -(ξ (single a b 1))ᵀ) ^ m).trace = UnitaryWhittaker.pp lam m • (1 : Matrix δ δ ℂ)
  ne : Nonempty δ
variable {sg : ι → Bool} {V ν κ δ : Type} [AddCommGroup V] [Module ℂ V] [Fintype ν] [LinearOrder ν] [Fintype κ]
  [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
def IsCompactInvariantCochain (M : UnitaryGKModule sg V) (B : PB sg ν κ) (w : Coef δ lam) (c : Finset ν × δ → V) : Prop := ∀ t,
  matrixTensorOperator (1 : Matrix (Finset ν × δ) (Finset ν × δ) ℂ) (M.L (B.X t)) c +
    matrixTensorOperator ((1 : Matrix (Finset ν) (Finset ν) ℂ) ⊗ₖ w.ξ (B.X t) +
      dLam ((B.c t).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) 1 c = 0
def IsArithmeticProgressionArrangement (k : ℕ) (lam : ι → ℂ) : Prop := ∃ (a : ℝ) (e : ι ≃ Fin (Fintype.card ι)), ∀ i, lam i = a + k * (e i : ℕ)
def StV : Prop := ∀ N : ℕ, ∃ k0 : ℕ, ∀ k ≥ k0, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (sg : ι → Bool)
  (V ν κ δ : Type) [AddCommGroup V] [Module ℂ V] [Fintype ν] [LinearOrder ν] [Fintype κ] [Fintype δ] [DecidableEq δ]
  (lam : ι → ℂ), Fintype.card ι = N → IsArithmeticProgressionArrangement k lam → ∀ (M : UnitaryGKModule sg V) (B : PB sg ν κ) (w : Coef δ lam),
  (∀ v, ∀ m ∈ ({1, 2} : Set ℕ), (UnitaryWhittaker.ElementaryImageMatrix M.L ^ m).trace v = UnitaryWhittaker.pp lam m • v) →
  ∀ c, IsCompactInvariantCochain M B w c → ∀ p, 2 * p.1.card ≠ Fintype.card ν → c p = 0
def ExistsInvariantCochain : Prop := ∀ N : ℕ, ∃ k0 : ℕ, ∀ k ≥ k0, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (sg : ι → Bool)
  (V ν κ δ : Type) [AddCommGroup V] [Module ℂ V] [Fintype ν] [LinearOrder ν] [Fintype κ] [Fintype δ] [DecidableEq δ]
  (lam : ι → ℂ), Fintype.card ι = N → IsArithmeticProgressionArrangement k lam → ∀ (M : UnitaryGKModule sg V) (B : PB sg ν κ) (w : Coef δ lam),
  Nontrivial V → (∀ v, GelfandInvariantsActBy M.L lam v) → ∃ c, IsCompactInvariantCochain M B w c ∧ c ≠ 0
end UnitaryBaseChange
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def GlRelations {A : Type} [Ring A] (E : ι → ι → A) : Prop := ∀ a b c d,
  E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - (if d = a then E c b else 0)
structure IsMatrixUnitFamily {A : Type} [Ring A] (u : ι → ι → A) : Prop where
  mul : ∀ a b c d, u a b * u c d = if b = c then u a d else 0
  one : ∑ a, u a a = 1
section ps
open PowerSeries
def gs (l : ℂ) : PowerSeries ℂ := PowerSeries.mk fun j => l ^ j
theorem one_sub_mul_geometricSeries (l : ℂ) : (1 - C l * X) * gs l = 1 := by
  ext n
  rcases n with _ | n
  · simp [gs, sub_mul, mul_assoc]
  · simp [gs, sub_mul, mul_assoc, coeff_succ_X_mul, pow_succ', coeff_one]
def ll (lam : ι → ℂ) (i : ι) : ℂ := lam i + ((Fintype.card ι : ℂ) - 1) / 2
def gf (lam : ι → ℂ) : PowerSeries ℂ := ∏ i, (1 - C (ll lam i + 1) * X) * gs (ll lam i)
theorem pp_eq_neg_coeff_gf (lam : ι → ℂ) (k) : UnitaryWhittaker.pp lam k = -coeff (k + 1) (gf lam) := by
  unfold UnitaryWhittaker.pp gf gs ll
  congr 3; ext i : 1; congr 4; ring
theorem coeff_zero_gf (lam : ι → ℂ) : coeff 0 (gf lam) = 1 := by
  simp [gf, gs, map_prod, constantCoeff_mk]
theorem gf_sub_single_sub_gf (lam : ι → ℂ) (i : ι) : gf (lam - Pi.single i 1) - gf lam =
    X ^ 2 * (gf (lam - Pi.single i 1) * gs (ll lam i) * gs (ll lam i)) := by
  unfold gf
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h : ∏ x ∈ Finset.univ.erase i, (1 - C (ll (lam - Pi.single i 1) x + 1) * X) * gs (ll (lam - Pi.single i 1) x) =
      ∏ x ∈ Finset.univ.erase i, (1 - C (ll lam x + 1) * X) * gs (ll lam x) :=
    Finset.prod_congr rfl fun x hx => by simp [ll, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hx)]
  have e : ll (lam - Pi.single i 1) i = ll lam i - 1 := by simp [ll]; ring
  rw [h, e]
  generalize ∏ x ∈ Finset.univ.erase i, (1 - C (ll lam x + 1) * X) * gs (ll lam x) = R
  have h1 := one_sub_mul_geometricSeries (ll lam i); have h2 := one_sub_mul_geometricSeries (ll lam i - 1)
  simp only [map_add, map_sub, map_one, sub_add_cancel] at *
  generalize gs (ll lam i) = g at *; generalize gs (ll lam i - 1) = g' at *
  generalize C (ll lam i) = c at *
  linear_combination (R * (1 - (c + 1) * X) * g) * h2 - (R * g' * (1 - c * X) + X ^ 2 * R * g' * g) * h1
theorem coeff_succ_mul_geometricSeries (f : PowerSeries ℂ) (l : ℂ) (n) : coeff (n + 1) (f * gs l) = l * coeff n (f * gs l) + coeff (n + 1) f := by
  have : f * gs l = C l * (X * (f * gs l)) + f := by linear_combination f * one_sub_mul_geometricSeries l
  conv_lhs => rw [this]
  simp [coeff_succ_X_mul]
end ps
variable {W : Type} [AddCommGroup W] [Module ℂ W]
def Inf (E : ι → ι → Module.End ℂ W) (lam : ι → ℂ) : Submodule ℂ W :=
  ⨅ m, Module.End.eigenspace ((of E ^ m).trace) (UnitaryWhittaker.pp lam m)
theorem mem_Inf {E : ι → ι → Module.End ℂ W} {lam v} : v ∈ Inf E lam ↔ ∀ m, (of E ^ m).trace v = UnitaryWhittaker.pp lam m • v := by
  simp [Inf, Module.End.mem_eigenspace_iff]
section tr
variable {A : Type} [Ring A] {E u : ι → ι → A}
def hat (E u : ι → ι → A) : A := ∑ a, ∑ b, E a b * u a b
theorem IsMatrixUnitFamily.gl (hu : IsMatrixUnitFamily u) : GlRelations fun a b => -u b a := fun a b c d => by
  simp only [neg_mul_neg, hu.mul]
  by_cases h : a = d <;> by_cases h' : b = c <;> simp [h, h', eq_comm, sub_eq_add_neg, add_comm]
theorem GlRelations.add {E E' : ι → ι → A} (h : GlRelations E) (h' : GlRelations E') (hc : ∀ a b c d, E a b * E' c d = E' c d * E a b) :
    GlRelations fun a b => E a b + E' a b := fun a b c d => by
  have := h a b c d; have := h' a b c d; have := hc a b c d; have := hc c d a b
  split_ifs at * <;> simp only [add_mul, mul_add] <;> grind
theorem hat_comm (hE : GlRelations E) (hu : IsMatrixUnitFamily u) (hc : ∀ a b c d, E a b * u c d = u c d * E a b) (c d) :
    hat E u * (E c d - u d c) = (E c d - u d c) * hat E u := by
  have h1 : ∀ a b, E a b * u a b * E c d - E c d * (E a b * u a b) =
      (if b = c then E a d * u a b else 0) - (if d = a then E c b * u a b else 0) := fun a b => by
    rw [mul_assoc, ← hc, ← mul_assoc, ← mul_assoc, ← sub_mul, hE]; split_ifs <;> simp [sub_mul]
  have h2 : ∀ a b, E a b * u a b * u d c - u d c * (E a b * u a b) =
      (if b = d then E a b * u a c else 0) - (if c = a then E a b * u d b else 0) := fun a b => by
    rw [← mul_assoc (u d c), ← hc, mul_assoc, mul_assoc, hu.mul, hu.mul]; split_ifs <;> simp
  have : hat E u * (E c d - u d c) - (E c d - u d c) * hat E u = ∑ a, ∑ b,
      ((E a b * u a b * E c d - E c d * (E a b * u a b)) - (E a b * u a b * u d c - u d c * (E a b * u a b))) := by
    simp only [hat, mul_sub, sub_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]; abel
  rw [← sub_eq_zero, this]
  simp only [h1, h2, Finset.sum_sub_distrib]
  simp [Finset.sum_comm (f := fun a b => if d = a then E c b * u a b else 0),
    Finset.sum_comm (f := fun a b => if c = a then E a b * u d b else 0)]
end tr
theorem tr_inf {E u : ι → ι → Module.End ℂ W} (hE : GlRelations E) (hu : IsMatrixUnitFamily u)
    (hc : ∀ a b c d, E a b * u c d = u c d * E a b) {lam : ι → ℂ} {w : W} (hw : w ∈ Inf E lam) {i : ι}
    (he : hat E u w = ll lam i • w) : w ∈ Inf (fun a b => E a b - u b a) (lam - Pi.single i 1) := by
  set H : Matrix ι ι (Module.End ℂ W) := diagonal fun _ => hat E u with hH
  set s : Matrix ι ι (Module.End ℂ W) := of fun a b => u b a with hs
  set F : Matrix ι ι (Module.End ℂ W) := of fun a b => E a b - u b a with hF
  have hF' : F = of E - s := by ext1; simp [hF, hs]
  have e1 : s * of E = H * s := by
    ext1 a c
    simp only [hs, hH, mul_apply (M := of _), diagonal_mul, of_apply, hat, Finset.sum_mul, mul_assoc, hu.mul]
    simp [hc]
  have e2 : of E * s = s * H := by
    ext1 a c
    simp only [hs, hH, mul_apply (N := of _), mul_diagonal, of_apply, hat, Finset.mul_sum, ← mul_assoc, ← hc]
    simp only [mul_assoc, hu.mul]
    rw [Finset.sum_comm]; simp
  have e3 : s * s = 1 := by
    ext1 a c
    simp only [hs, mul_apply, of_apply, hu.mul, one_apply]
    split_ifs <;> simp [hu.one]
  have e4 : Commute H F := by
    ext1 a c; simp only [hH, hF, diagonal_mul, mul_diagonal, of_apply]; exact hat_comm hE hu hc a c
  have t1 : ∀ M, (H * M).trace = hat E u * M.trace := fun M => by simp [trace, hH, Finset.mul_sum]
  have t2 : ∀ M, (M * H).trace = M.trace * hat E u := fun M => by simp [trace, hH, Finset.sum_mul]
  let Q : ℕ → Matrix ι ι (Module.End ℂ W) := fun n => Nat.rec 1 (fun n q => q * H + F ^ (n + 1)) n
  have Qs : ∀ n, Q (n + 1) = Q n * H + F ^ (n + 1) := fun _ => rfl
  have Qc : ∀ n, Commute H (Q n) := fun n => by
    induction n with
    | zero => exact Commute.one_right _
    | succ n ih => rw [Qs]; exact (ih.mul_right (Commute.refl _)).add_right (e4.pow_right _)
  have QR : ∀ n, F ^ (n + 1) = of E ^ (n + 1) - s * Q n := fun n => by
    induction n with
    | zero => simp [Q, hF']
    | succ n ih =>
      rw [Qs, pow_succ' (of E), mul_add, ← (Qc n).eq, ← mul_assoc, ← e2, pow_succ' F, mul_assoc, ← sub_sub, ← mul_sub,
        ← ih, ← sub_mul, ← hF']
  set A := gf (lam - Pi.single i 1); set l := ll lam i
  have hw' := mem_Inf.1 hw
  have hA := gf_sub_single_sub_gf lam i
  have key : ∀ n, (s * F ^ n).trace w = PowerSeries.coeff n (A * gs l) • w ∧
      (s * Q n).trace w = PowerSeries.coeff n (A * gs l * gs l) • w ∧
      (F ^ n).trace w = UnitaryWhittaker.pp (lam - Pi.single i 1) n • w := fun n => by
    induction n with
    | zero =>
      have h0 : s.trace = 1 := by simp [trace, hs, hu.one]
      have a0 : PowerSeries.constantCoeff A = 1 := by simpa using coeff_zero_gf _
      have g0 : PowerSeries.constantCoeff (gs l) = 1 := by simp [gs, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      refine ⟨by simp [h0, a0, g0], by simp [Q, h0, a0, g0], ?_⟩
      have := congrArg (PowerSeries.coeff 1) hA
      rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_sub, sub_eq_zero] at this
      have h := hw' 0
      rw [pp_eq_neg_coeff_gf] at h ⊢; rw [zero_add, this]; simpa using h
    | succ n ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have b : (s * F ^ (n + 1)).trace w = PowerSeries.coeff (n + 1) (A * gs l) • w := by
        have : s * F ^ (n + 1) = H * (s * F ^ n) - F ^ n := by
          rw [pow_succ', ← mul_assoc, hF', mul_sub, e1, e3, sub_mul, one_mul, mul_assoc]
        rw [this, trace_sub, t1, LinearMap.sub_apply, Module.End.mul_apply, i1, i3, map_smul, he, coeff_succ_mul_geometricSeries, pp_eq_neg_coeff_gf]
        module
      refine ⟨b, ?_, ?_⟩
      · rw [Qs, mul_add, ← mul_assoc, trace_add, t2, LinearMap.add_apply, Module.End.mul_apply, he, map_smul, i2, b,
          coeff_succ_mul_geometricSeries (A * gs l)]
        module
      · have := congrArg (PowerSeries.coeff (n + 2)) hA
        rw [PowerSeries.coeff_X_pow_mul, map_sub] at this
        rw [QR, trace_sub, LinearMap.sub_apply, hw', i2, pp_eq_neg_coeff_gf, pp_eq_neg_coeff_gf, ← this]
        module
  exact mem_Inf.2 fun m => (key m).2.2
theorem cayleyHamilton_of_glRelations (h : CharacteristicIdentity) {E : ι → ι → Module.End ℂ W} (hE : GlRelations E) {lam : ι → ℂ} {v : W} (hv : v ∈ Inf E lam) (a b) :
    (Polynomial.aeval (of E) (∏ i, (Polynomial.X - Polynomial.C (ll lam i)))) a b v = 0 := by
  let L : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ W :=
    { toFun := fun X => ∑ a, ∑ b, X a b • E a b
      map_add' := fun X Y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c X => by simp [Finset.smul_sum, mul_smul] }
  have hL : ∀ a b, L (single a b 1) = E a b := fun a b => by
    show ∑ c, ∑ d, single a b (1 : ℂ) c d • E c d = _
    simp [single, ite_and]
  have hM : UnitaryWhittaker.ElementaryImageMatrix L = of E := by ext1; simp [UnitaryWhittaker.ElementaryImageMatrix, hL]
  have hb : Br L := fun X Y => by
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add X X' h1 h2 => simp only [add_mul, mul_add, map_add, map_sub] at *; grind
    | h_std_basis a b x =>
      induction Y using Matrix.induction_on' with
      | h_zero => simp
      | h_add X X' h1 h2 => simp only [add_mul, mul_add, map_add, map_sub] at *; grind
      | h_std_basis c d y =>
        have e : ∀ (a b : ι) (x : ℂ), single a b x = x • single a b 1 := fun a b x => by simp
        rw [e a b x, e c d y]
        simp only [smul_mul_assoc, mul_smul_comm, map_smul, map_sub, hL, smul_comm y x, ← smul_sub, hE a b c d]
        congr 2
        by_cases h1 : b = c <;> by_cases h2 : d = a <;> simp [h1, h2, hL, single_mul_single_of_ne]
  have := h ι W L hb lam v (fun m => by rw [hM]; exact mem_Inf.1 hv m) a b
  rwa [hM] at this
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem pow_tw {E : ι → ι → End ℂ V} {E' : ι → ι → End ℂ W} (φ : V →ₗ[ℂ] W) (h : ∀ a b v, φ (E a b v) = E' a b (φ v))
    (m : ℕ) : ∀ a b v, φ ((of E ^ m) a b v) = (of E' ^ m) a b (φ v) := by
  induction m with
  | zero => intro a b v; by_cases h : a = b <;> simp [one_apply, h]
  | succ m ih => intro a b v; simp [pow_succ', mul_apply, LinearMap.sum_apply, h, ih]
theorem tr_tw {E : ι → ι → End ℂ V} {E' : ι → ι → End ℂ W} (φ : V →ₗ[ℂ] W) (h : ∀ a b v, φ (E a b v) = E' a b (φ v))
    (m : ℕ) (v) : φ ((of E ^ m).trace v) = (of E' ^ m).trace (φ v) := by
  simp [trace, LinearMap.sum_apply, pow_tw φ h]
theorem Inf.map {E : ι → ι → End ℂ V} {E' : ι → ι → End ℂ W} (φ : V →ₗ[ℂ] W) (h : ∀ a b v, φ (E a b v) = E' a b (φ v))
    {lam v} (hv : v ∈ Inf E lam) : φ v ∈ Inf E' lam :=
  mem_Inf.2 fun m => by rw [← tr_tw φ h, mem_Inf.1 hv, map_smul]
def un (a b : ι) : End ℂ (ι → V) := LinearMap.single ℂ _ a ∘ₗ LinearMap.proj b
theorem un_apply₂ (a b : ι) (f : ι → V) (c) : un a b f c = if c = a then f b else 0 := by simp [un, Pi.single_apply]
theorem MU_un : IsMatrixUnitFamily (un : ι → ι → End ℂ (ι → V)) :=
  ⟨fun a b c d => by ext1 f; ext e; split_ifs <;> simp [un_apply₂, *], by ext1 f; ext e; simp [un_apply₂, LinearMap.sum_apply]⟩
def cw (E : ι → ι → End ℂ V) (a b : ι) : End ℂ (ι → V) := (E a b).compLeft ι
@[simp] theorem cw_apply_coordinatewise (E : ι → ι → End ℂ V) (a b f c) : cw E a b f c = E a b (f c) := rfl
theorem gl_cw {E : ι → ι → End ℂ V} (h : GlRelations E) : GlRelations (cw E) := fun a b c d => by
  refine LinearMap.ext fun f => funext fun e => ?_
  have := LinearMap.congr_fun (h a b c d) (f e)
  split_ifs at * <;> simpa using this
theorem cw_mul_un_comm (E : ι → ι → End ℂ V) (a b c d) : cw E a b * un c d = un c d * cw E a b := by
  refine LinearMap.ext fun f => funext fun e => ?_
  simp only [End.mul_apply, cw_apply_coordinatewise, un_apply₂]; split_ifs <;> simp
def tn (E : ι → ι → End ℂ V) (a b : ι) : End ℂ (ι → V) := cw E a b - un b a
theorem tn_apply₂ (E : ι → ι → End ℂ V) (a b f c) : tn E a b f c = E a b (f c) - if c = b then f a else 0 := by
  simp [tn, un_apply₂]
theorem gl_tn {E : ι → ι → End ℂ V} (h : GlRelations E) : GlRelations (tn E) := by
  have := (gl_cw h).add MU_un.gl (fun a b c d => LinearMap.ext fun f => by
    simpa using LinearMap.congr_fun (cw_mul_un_comm E a b d c) f)
  simp only [← sub_eq_add_neg] at this; exact this
def Z (E : ι → ι → End ℂ V) : End ℂ (ι → V) := hat (cw E) un
theorem Z_ap (E : ι → ι → End ℂ V) (f a) : Z E f a = ∑ b, E a b (f b) := by
  simp [Z, hat, LinearMap.sum_apply, un_apply₂, apply_ite]
theorem Z_pow (E : ι → ι → End ℂ V) (m : ℕ) : ∀ f a, (Z E ^ m) f a = ∑ b, (of E ^ m) a b (f b) := by
  induction m with
  | zero => intro f a; rw [Finset.sum_eq_single a] <;> simp +contextual [one_apply, eq_comm]
  | succ m ih =>
    intro f a
    simp only [pow_succ', End.mul_apply, Z_ap, ih, mul_apply, LinearMap.sum_apply, map_sum, of_apply]
    exact Finset.sum_comm
theorem Z_aeval (E : ι → ι → End ℂ V) (p : ℂ[X]) (f a) : aeval (Z E) p f a = ∑ b, (aeval (of E) p) a b (f b) := by
  induction p using Polynomial.induction_on' with
  | add p q h1 h2 => simp [h1, h2, Finset.sum_add_distrib]
  | monomial n c => simp [aeval_monomial, ← Algebra.smul_def, Z_pow, Finset.smul_sum]
theorem aeval_Z_eq_zero_of_cayleyHamilton (h : CharacteristicIdentity) {E : ι → ι → End ℂ V} (hE : GlRelations E) {lam} {f : ι → V} (hf : ∀ a, f a ∈ Inf E lam) :
    aeval (Z E) (∏ i, (X - C (ll lam i))) f = 0 := by
  ext a; rw [Z_aeval]; simp [cayleyHamilton_of_glRelations h hE (hf _)]
theorem Z_tr {E : ι → ι → End ℂ V} (hE : GlRelations E) {lam} {f : ι → V} (hf : ∀ a, f a ∈ Inf E lam) {i}
    (he : Z E f = ll lam i • f) : f ∈ Inf (tn E) (lam - Pi.single i 1) :=
  tr_inf (gl_cw hE) MU_un (cw_mul_un_comm E) (mem_Inf.2 fun m => funext fun c =>
    (tr_tw (E := cw E) (E' := E) (LinearMap.proj c : (ι → V) →ₗ[ℂ] V) (fun _ _ _ => rfl) m f).trans (mem_Inf.1 (hf c) m)) he
theorem aeval_mem {T : End ℂ V} {S : Submodule ℂ V} (hS : ∀ v ∈ S, T v ∈ S) (p : ℂ[X]) {v} (hv : v ∈ S) :
    aeval T p v ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p q h1 h2 => simpa using S.add_mem h1 h2
  | monomial n c =>
    rw [aeval_monomial, ← Algebra.smul_def]
    refine S.smul_mem _ ?_
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ']; exact hS _ ih
theorem aeval_tw {T : End ℂ V} {T' : End ℂ W} (φ : V →ₗ[ℂ] W) (h : ∀ v, φ (T v) = T' (φ v)) (p : ℂ[X]) (v) :
    φ (aeval T p v) = aeval T' p (φ v) := by
  induction p using Polynomial.induction_on' with
  | add p q h1 h2 => simp [h1, h2]
  | monomial n c =>
    simp only [aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, map_smul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ', h, ih]
theorem dec {J : Type} [DecidableEq J] {T : End ℂ V} {S : Submodule ℂ V} (hS : ∀ v ∈ S, T v ∈ S) (x : J → ℂ)
    (s : Finset J) (hx : Set.InjOn x s) : ∀ v ∈ S, aeval T (∏ i ∈ s, (X - C (x i))) v = 0 →
      v ∈ ⨆ i ∈ s, S ⊓ T.eigenspace (x i) := by
  induction s using Finset.induction_on with
  | empty => intro v _ h; have : v = 0 := by simpa using h
             simp [this]
  | insert j s hj ih =>
    intro v hv h
    rw [Finset.prod_insert hj] at h
    set Q : ℂ[X] := ∏ i ∈ s, (X - C (x i)) with hQ
    obtain ⟨R, hR⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := x j)
    have h0 : Q.eval (x j) ≠ 0 := by
      rw [hQ, eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
      simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact fun e => hj (hx (by simp) (by simp [hi]) e ▸ hi)
    have h1 : aeval T Q v ∈ S ⊓ T.eigenspace (x j) := ⟨aeval_mem hS _ hv, End.mem_eigenspace_iff.2 (by
      simpa [sub_eq_zero] using h)⟩
    have h2 := ih (hx.mono (by simp)) _ (aeval_mem hS ((X - C (x j)) * R) hv) (by
      rw [← End.mul_apply, ← map_mul, show Q * ((X - C (x j)) * R) = R * ((X - C (x j)) * Q) by ring, map_mul,
        End.mul_apply, h, map_zero])
    have e : v = (Q.eval (x j))⁻¹ • (aeval T Q v - aeval T ((X - C (x j)) * R) v) := by
      rw [← hR]; simp [smul_smul, h0]
    rw [Finset.iSup_insert, e]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2))
def Sep (n : ℕ) (lam : ι → ℂ) : Prop := ∀ i j, i ≠ j → ∀ m : ℤ, |m| ≤ n → lam i - lam j ≠ m
def lσ (lam : ι → ℂ) (σ : List ι) : ι → ℂ := fun i => lam i - σ.count i
theorem lσ_cons (lam : ι → ℂ) (σ : List ι) (i) : lσ lam (i :: σ) = lσ lam σ - Pi.single i 1 := by
  ext j; by_cases h : j = i
  · simp [lσ, h]; ring
  · simp [lσ, h, Ne.symm h]
theorem Sep.ne {n} {lam : ι → ℂ} (h : Sep n lam) {σ : List ι} (hσ : σ.length + 1 ≤ n) {i j} (hij : i ≠ j) (m : ℤ)
    (hm : |m| ≤ 1) : ll (lσ lam σ) i - ll (lσ lam σ) j ≠ m := fun e => by
  have h1 := List.count_le_length (a := i) (l := σ); have h2 := List.count_le_length (a := j) (l := σ)
  refine h i j hij (m + σ.count i - σ.count j) (by rw [abs_le] at *; omega) ?_
  simp only [ll, lσ] at e; push_cast; linear_combination e
theorem Sep.inj {n} {lam : ι → ℂ} (h : Sep n lam) {σ : List ι} (hσ : σ.length + 1 ≤ n) :
    Function.Injective (ll (lσ lam σ)) := fun i j e => by
  by_contra hij; exact h.ne hσ hij 0 (by simp) (by simp [e])
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
structure FockData (E : ι → ι → End ℂ V) (p : ι → End ℂ V) : Prop where
  gl : GlRelations E
  anti : ∀ a b v, p a (p b v) = -p b (p a v)
  br : ∀ a b c v, E a b (p c v) = p c (E a b v) - if a = c then p b v else 0
def mu (p : ι → End ℂ V) : (ι → V) →ₗ[ℂ] V := ∑ a, p a ∘ₗ LinearMap.proj a
theorem mu_ap (p : ι → End ℂ V) (f) : mu p f = ∑ a, p a (f a) := by simp [mu, LinearMap.sum_apply]
variable {E : ι → ι → End ℂ V} {p : ι → End ℂ V}
theorem FockData.tw (h : FockData E p) (a b f) : mu p (tn E a b f) = E a b (mu p f) := by
  simp [mu_ap, tn_apply₂, h.br, apply_ite (p _), Finset.sum_sub_distrib]
def piS (S : Submodule ℂ V) : Submodule ℂ (ι → V) := Submodule.pi Set.univ fun _ => S
theorem mem_piS_iff_forall_mem {S : Submodule ℂ V} {f : ι → V} : f ∈ piS S ↔ ∀ a, f a ∈ S := by simp [piS, Submodule.mem_pi]
def IsStableUnderMatrixAction (E : ι → ι → End ℂ V) (S : Submodule ℂ V) : Prop := ∀ a b, ∀ v ∈ S, E a b v ∈ S
theorem IsStableUnderMatrixAction.Z {S} (h : IsStableUnderMatrixAction E S) : ∀ f ∈ piS S, Z E f ∈ piS S := fun f hf => mem_piS_iff_forall_mem.2 fun a => by
  rw [Z_ap]; exact S.sum_mem fun b _ => h _ _ _ (mem_piS_iff_forall_mem.1 hf b)
theorem IsStableUnderMatrixAction.up {S} (h : IsStableUnderMatrixAction E S) (hE : GlRelations E) (x : ℂ) : IsStableUnderMatrixAction (tn E) (piS S ⊓ (UnitaryModuleCohomology.Z E).eigenspace x) := fun a b f hf => by
  refine ⟨mem_piS_iff_forall_mem.2 fun c => ?_, End.mem_eigenspace_iff.2 ?_⟩
  · rw [tn_apply₂]; refine S.sub_mem (h _ _ _ (mem_piS_iff_forall_mem.1 hf.1 c)) ?_
    split_ifs
    · exact mem_piS_iff_forall_mem.1 hf.1 a
    · exact S.zero_mem
  · have := LinearMap.congr_fun (hat_comm (gl_cw hE) MU_un (cw_mul_un_comm E) a b) f
    have h2 := End.mem_eigenspace_iff.1 hf.2
    simp only [End.mul_apply] at this
    exact this.trans (by rw [show hat (cw E) un f = _ from h2, map_smul]; rfl)
variable (E p) (lam : ι → ℂ) (S0 : Submodule ℂ V)
def IteratedTranslateSubspace : List ι → Submodule ℂ V
  | [] => S0
  | i :: σ => (piS (IteratedTranslateSubspace σ) ⊓ (Z E).eigenspace (ll (lσ lam σ) i)).map (mu p)
def DegreeSubspace : ℕ → Submodule ℂ V
  | 0 => S0
  | j + 1 => (piS (DegreeSubspace j)).map (mu p)
variable {E p lam S0}
theorem Fs_st (h : FockData E p) (h0 : IsStableUnderMatrixAction E S0) : ∀ σ, IsStableUnderMatrixAction E (IteratedTranslateSubspace E p lam S0 σ)
  | [] => h0
  | i :: σ => by
    rintro a b _ ⟨f, hf, rfl⟩
    exact ⟨_, (Fs_st h h0 σ).up h.gl _ a b f hf, h.tw a b f⟩
theorem Fs_inf (h : FockData E p) (h1 : S0 ≤ Inf E lam) : ∀ σ, IteratedTranslateSubspace E p lam S0 σ ≤ Inf E (lσ lam σ)
  | [] => by rw [show lσ lam [] = lam by ext; simp [lσ]]; exact h1
  | i :: σ => by
    rintro _ ⟨f, hf, rfl⟩
    rw [lσ_cons]
    exact Inf.map (mu p) h.tw (Z_tr h.gl (fun a => Fs_inf h h1 σ (mem_piS_iff_forall_mem.1 hf.1 a)) (End.mem_eigenspace_iff.1 hf.2))
theorem two (hch : CharacteristicIdentity) (h : FockData E p) (h0 : IsStableUnderMatrixAction E S0) (h1 : S0 ≤ Inf E lam) {n} (hs : Sep n lam) {σ : List ι}
    (hσ : σ.length + 2 ≤ n) (i j : ι) {v} (hv : v ∈ IteratedTranslateSubspace E p lam S0 (j :: i :: σ)) :
    ∃ (κ : ℂ) (w : ι → ι → V), κ ≠ 0 ∧ (∀ a b, w a b ∈ IteratedTranslateSubspace E p lam S0 σ) ∧
      (∀ a, Z E (w a) = ll (lσ lam (i :: σ)) j • w a) ∧ Z (tn E) w = ll (lσ lam σ) i • w ∧
      mu p (fun a => mu p (w a)) = (κ * (ll (lσ lam σ) i - ll (lσ lam (i :: σ)) j + 1)) • v := by
  obtain ⟨f, ⟨hf, hf'⟩, rfl⟩ := hv
  choose g hg hg' using fun a => Submodule.mem_map.1 (mem_piS_iff_forall_mem.1 hf a)
  set x := ll (lσ lam σ) i; set l' := ll (lσ lam (i :: σ)) with hl'
  set S1 := piS (ι := ι) (IteratedTranslateSubspace E p lam S0 σ) ⊓ (Z E).eigenspace x
  have st1 : IsStableUnderMatrixAction (tn E) S1 := (Fs_st h h0 σ).up h.gl x
  let M : (ι → ι → V) →ₗ[ℂ] (ι → V) := (mu p).compLeft ι
  have hM : ∀ w, M (Z (tn E) w) = Z E (M w) := fun w => funext fun a => by
    show mu p (Z (tn E) w a) = _
    rw [Z_ap, Z_ap, map_sum]; exact Finset.sum_congr rfl fun b _ => h.tw a b _
  set Q : ℂ[X] := ∏ c ∈ Finset.univ.erase j, (X - C (l' c)) with hQ
  set t := aeval (Z (tn E)) Q g with ht
  have t1 : t ∈ piS S1 := aeval_mem st1.Z Q (mem_piS_iff_forall_mem.2 hg)
  have t2 : Z (tn E) t = l' j • t := by
    have := aeval_Z_eq_zero_of_cayleyHamilton hch (gl_tn h.gl) (lam := lσ lam (i :: σ)) (f := g) fun a => by
      rw [lσ_cons]
      exact Z_tr h.gl (fun b => Fs_inf h h1 σ (mem_piS_iff_forall_mem.1 (hg a).1 b)) (End.mem_eigenspace_iff.1 (hg a).2)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at this
    simpa [sub_eq_zero] using this
  have t3 : M t = Q.eval (l' j) • f := by
    rw [ht, aeval_tw M hM, show M g = f from funext hg']
    by_cases f0 : f = 0
    · simp [f0]
    · exact End.aeval_apply_of_hasEigenvector ⟨hf', f0⟩
  have q0 : Q.eval (l' j) ≠ 0 := by
    rw [hQ, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun c hc => ?_
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun e => Finset.ne_of_mem_erase hc (hs.inj (σ := i :: σ) (by simp; omega) e).symm
  have u1 : ∀ a c, ∑ d, E c d (t a d) = x • t a c := fun a c => by
    rw [← Z_ap, End.mem_eigenspace_iff.1 (mem_piS_iff_forall_mem.1 t1 a).2]; rfl
  have u2 : ∀ a c, ∑ b, E a b (t b c) = l' j • t a c + t c a := fun a c => by
    have := congrFun (congrFun t2 a) c
    simp only [Z_ap, Finset.sum_apply, tn_apply₂, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Pi.smul_apply] at this
    rw [← this]; abel
  have hm : ∀ a b, t a b ∈ IteratedTranslateSubspace E p lam S0 σ := fun a b => mem_piS_iff_forall_mem.1 (mem_piS_iff_forall_mem.1 t1 a).1 b
  refine ⟨-Q.eval (l' j), fun a b => (x - l' j) • t b a - t a b, neg_ne_zero.2 q0, fun a b =>
    sub_mem (Submodule.smul_mem _ _ (hm _ _)) (hm _ _), fun a => funext fun c => ?_, funext fun a => funext fun c => ?_, ?_⟩
  · simp only [Z_ap, map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, u1, u2, Pi.smul_apply]; module
  · simp only [Z_ap, Finset.sum_apply, tn_apply₂, map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, u1, u2,
      Pi.smul_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    module
  · have e1 : ∑ a, ∑ b, p a (p b (t a b)) = Q.eval (l' j) • mu p f := by
      rw [← map_smul, ← t3, mu_ap]; exact Finset.sum_congr rfl fun a _ => by
        show _ = p a (mu p (t a)); rw [mu_ap, map_sum]
    have e2 : ∑ a, ∑ b, p a (p b (t b a)) = -∑ a, ∑ b, p a (p b (t a b)) := by
      rw [Finset.sum_comm]; simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h.anti _ _ _
    simp only [mu_ap p (fun _ => _), map_sum, map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, e1, e2]
    module
theorem Fs_perm (hch : CharacteristicIdentity) (h : FockData E p) (h0 : IsStableUnderMatrixAction E S0) (h1 : S0 ≤ Inf E lam) {n} (hs : Sep n lam) {σ τ : List ι}
    (hp : σ.Perm τ) : σ.length ≤ n → IteratedTranslateSubspace E p lam S0 σ ≤ IteratedTranslateSubspace E p lam S0 τ := by
  induction hp with
  | nil => exact fun _ => le_rfl
  | @cons i σ τ hp ih =>
    rintro hn _ ⟨f, hf, rfl⟩
    have e : lσ lam σ = lσ lam τ := by ext; simp [lσ, hp.count_eq]
    exact ⟨f, ⟨mem_piS_iff_forall_mem.2 fun a => ih (by simp at hn; omega) (mem_piS_iff_forall_mem.1 hf.1 a), e ▸ hf.2⟩, rfl⟩
  | swap i j σ =>
    intro hn v hv
    by_cases hij : i = j
    · subst hij; exact hv
    have hn' : σ.length + 2 ≤ n := by simp at hn; omega
    obtain ⟨κ, w, k0, w1, w2, w3, w4⟩ := two hch h h0 h1 hs hn' i j hv
    have e : ∀ i j, i ≠ j → ll (lσ lam (i :: σ)) j = ll (lσ lam σ) j := fun i j hij => by
      simp [ll, lσ_cons, Pi.single_eq_of_ne hij.symm]
    rw [e i j hij] at w2 w4
    have c0 : κ * (ll (lσ lam σ) i - ll (lσ lam σ) j + 1) ≠ 0 := mul_ne_zero k0 fun e =>
      hs.ne (σ := σ) (by omega) hij (-1) (by simp) (by push_cast; linear_combination e)
    rw [← Submodule.smul_mem_iff _ c0, ← w4]
    refine ⟨_, ⟨mem_piS_iff_forall_mem.2 fun a => ⟨w a, ⟨mem_piS_iff_forall_mem.2 (w1 a), End.mem_eigenspace_iff.2 (w2 a)⟩, rfl⟩,
      End.mem_eigenspace_iff.2 (funext fun a => ?_)⟩, rfl⟩
    rw [e j i (Ne.symm hij), Z_ap]
    simp only [← h.tw, ← map_sum, ← Z_ap, w3, Pi.smul_apply, map_smul]
  | trans hp _ ih1 ih2 => exact fun hn => (ih1 hn).trans (ih2 (hp.length_eq ▸ hn))
theorem eq_zero_of_mem_Fs_cons_cons (hch : CharacteristicIdentity) (h : FockData E p) (h0 : IsStableUnderMatrixAction E S0) (h1 : S0 ≤ Inf E lam) {n} (hs : Sep n lam) {σ : List ι}
    (hn : σ.length + 2 ≤ n) (i) {v} (hv : v ∈ IteratedTranslateSubspace E p lam S0 (i :: i :: σ)) : v = 0 := by
  obtain ⟨κ, w, k0, w1, w2, w3, w4⟩ := two hch h h0 h1 hs hn i i hv
  have e : ll (lσ lam (i :: σ)) i = ll (lσ lam σ) i - 1 := by simp [ll, lσ_cons]; ring
  have : ∀ a, w a = 0 := fun a => by
    by_contra w0
    have h2 := aeval_Z_eq_zero_of_cayleyHamilton hch h.gl (f := w a) fun b => Fs_inf h h1 σ (w1 a b)
    rw [End.aeval_apply_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (w2 a), w0⟩, smul_eq_zero, or_iff_left w0,
      eval_prod, Finset.prod_eq_zero_iff] at h2
    obtain ⟨c, -, hc⟩ := h2
    simp only [eval_sub, eval_X, eval_C, e] at hc
    by_cases hic : i = c
    · subst hic; simp at hc
    · exact hs.ne (σ := σ) (by omega) hic 1 (by simp) (by push_cast; linear_combination hc)
  simp only [this, map_zero, e] at w4
  rw [show (fun _ : ι => (0 : V)) = 0 from rfl, map_zero, eq_comm, smul_eq_zero] at w4
  exact w4.resolve_left (mul_ne_zero k0 (by ring_nf; simp))
def ind (I : Finset ι) : ι → ℂ := fun i => if i ∈ I then 1 else 0
theorem spec (hch : CharacteristicIdentity) (h : FockData E p) (h0 : IsStableUnderMatrixAction E S0) (h1 : S0 ≤ Inf E lam) {n} (hs : Sep n lam) (j) (hj : j ≤ n) :
    DegreeSubspace p S0 j ≤ ⨆ I : {I : Finset ι // I.card = j}, Inf E (lam - ind I.1) := by
  have key : ∀ j ≤ n, DegreeSubspace p S0 j ≤ ⨆ σ : {σ : List ι // σ.Nodup ∧ σ.length = j}, IteratedTranslateSubspace E p lam S0 σ.1 := fun j => by
    induction j with
    | zero => exact fun _ => le_iSup_of_le ⟨[], by simp⟩ le_rfl
    | succ j ih =>
      rintro hj _ ⟨f, hf, rfl⟩
      rw [← Finset.univ_sum_single f, map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      refine Submodule.iSup_induction _ (motive := fun v => mu p (Pi.single a v) ∈ _) (ih (by omega) (mem_piS_iff_forall_mem.1 hf a))
        ?_ (by simp) (fun x y hx hy => by rw [Pi.single_add, map_add]; exact add_mem hx hy)
      rintro ⟨σ, σ1, σ2⟩ v hv
      have hm : (Pi.single a v : ι → V) ∈ piS (IteratedTranslateSubspace E p lam S0 σ) := mem_piS_iff_forall_mem.2 fun b => by
        rw [Pi.single_apply]; split_ifs <;> simp [hv]
      have := dec (Fs_st (lam := lam) h h0 σ).Z (ll (lσ lam σ)) Finset.univ (hs.inj (by omega)).injOn _ hm
        (aeval_Z_eq_zero_of_cayleyHamilton hch h.gl fun b => Fs_inf h h1 σ (mem_piS_iff_forall_mem.1 hm b))
      simp only [Finset.mem_univ, iSup_true] at this
      refine (show Submodule.map (mu p) (⨆ i, piS (IteratedTranslateSubspace E p lam S0 σ) ⊓ (Z E).eigenspace (ll (lσ lam σ) i)) ≤ _ from ?_)
        ⟨_, this, rfl⟩
      rw [Submodule.map_iSup]
      refine iSup_le fun i => ?_
      by_cases hi : i ∈ σ
      · intro v hv
        have hp : (i :: σ).Perm (i :: i :: σ.erase i) := (List.perm_cons_erase hi).cons i
        have hl := hp.length_eq
        rw [eq_zero_of_mem_Fs_cons_cons hch h h0 h1 hs (by simp at hl ⊢; omega) i (Fs_perm hch h h0 h1 hs hp (by simp; omega) hv)]
        exact zero_mem _
      · exact le_iSup_of_le ⟨i :: σ, by simp [hi, σ1, σ2]⟩ le_rfl
  refine (key j hj).trans (iSup_le ?_)
  rintro ⟨σ, σ1, σ2⟩
  refine le_iSup_of_le ⟨σ.toFinset, by rw [List.toFinset_card_of_nodup σ1, σ2]⟩ ((Fs_inf h h1 σ).trans (le_of_eq ?_))
  congr 1; ext i
  by_cases hi : i ∈ σ
  · simp [lσ, ind, hi, List.count_eq_one_of_mem σ1 hi]
  · simp [lσ, ind, hi, List.count_eq_zero_of_not_mem hi]
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V]
abbrev FockSpace (ι V : Type) := Finset ι → V
def tB (B : Matrix (Finset ι) (Finset ι) ℂ) : End ℂ (FockSpace ι V) := matrixTensorOperator B LinearMap.id
theorem tB_apply (B : Matrix (Finset ι) (Finset ι) ℂ) (f : FockSpace ι V) (S) : tB B f S = ∑ T, B S T • f T := rfl
theorem tB_mul_tB (B B' : Matrix (Finset ι) (Finset ι) ℂ) : (tB B : End ℂ (FockSpace ι V)) * tB B' = tB (B * B') := by
  refine LinearMap.ext fun f => funext fun S => ?_
  simp only [End.mul_apply, tB_apply, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
theorem tB_map_add (B B' : Matrix (Finset ι) (Finset ι) ℂ) : (tB (B + B') : End ℂ (FockSpace ι V)) = tB B + tB B' := by
  refine LinearMap.ext fun f => funext fun S => ?_; simp [tB_apply, add_smul, Finset.sum_add_distrib]
theorem tB_map_neg (B : Matrix (Finset ι) (Finset ι) ℂ) : (tB (-B) : End ℂ (FockSpace ι V)) = -tB B := by
  refine LinearMap.ext fun f => funext fun S => ?_; simp [tB_apply]
theorem tB_map_one : (tB 1 : End ℂ (FockSpace ι V)) = 1 := by
  refine LinearMap.ext fun f => funext fun S => ?_; simp [tB_apply, Matrix.one_apply]
theorem tB_map_zero : (tB 0 : End ℂ (FockSpace ι V)) = 0 := by
  refine LinearMap.ext fun f => funext fun S => ?_; simp [tB_apply]
def tX (M : End ℂ V) : End ℂ (FockSpace ι V) := M.compLeft (Finset ι)
@[simp] theorem tX_apply₂ (M : End ℂ V) (f : FockSpace ι V) (S) : tX M f S = M (f S) := rfl
theorem tX_mul_tB_comm (M : End ℂ V) (B : Matrix (Finset ι) (Finset ι) ℂ) : tX M * tB B = tB B * (tX M : End ℂ (FockSpace ι V)) := by
  refine LinearMap.ext fun f => funext fun S => ?_; simp [tB_apply]
def pc (a : ι) : End ℂ (FockSpace ι V) := tB (eps ℂ a)
def pa (a : ι) : End ℂ (FockSpace ι V) := tB (eps ℂ a)ᵀ
theorem pc_mul_pc_anticomm (a b : ι) : (pc a : End ℂ (FockSpace ι V)) * pc b = -(pc b * pc a) := by
  rw [pc, pc, tB_mul_tB, tB_mul_tB, ← tB_map_neg]; congr 1; exact eq_neg_of_add_eq_zero_left (eps_eps a b)
theorem pa_mul_pa_anticomm (a b : ι) : (pa a : End ℂ (FockSpace ι V)) * pa b = -(pa b * pa a) := by
  have := congrArg Matrix.transpose (eps_eps (R := ℂ) b a)
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_zero] at this
  rw [pa, pa, tB_mul_tB, tB_mul_tB, ← tB_map_neg]; congr 1; exact eq_neg_of_add_eq_zero_left this
theorem pa_mul_pc_eq_ite_sub (a b : ι) : (pa a : End ℂ (FockSpace ι V)) * pc b = (if b = a then 1 else 0) - pc b * pa a := by
  have := eps_iota (R := ℂ) b a
  rw [pa, pc, tB_mul_tB, tB_mul_tB, eq_sub_iff_add_eq, ← tB_map_add, add_comm, this]
  split_ifs <;> simp [tB_map_one, tB_map_zero]
def Ep (E : ι → ι → End ℂ V) (a b : ι) : End ℂ (FockSpace ι V) := tX (E a b) - pc b * pa a
theorem anticommutation_relations_gl {A : Type} [Ring A] (p q : ι → A) (hq : ∀ a b, q a * p b = (if b = a then 1 else 0) - p b * q a)
    (hp : ∀ a b, p a * p b = -(p b * p a)) (hqq : ∀ a b, q a * q b = -(q b * q a)) :
    GlRelations fun a b => -(p b * q a) := fun a b c d => by
  have e1 : p b * q a * (p d * q c) = p b * (q a * p d) * q c := by noncomm_ring
  have e2 : p d * q c * (p b * q a) = p d * (q c * p b) * q a := by noncomm_ring
  have key : p b * p d * q a * q c = p d * p b * q c * q a := by
    rw [hp b d, mul_assoc, hqq a c, neg_mul, mul_neg, neg_neg]; noncomm_ring
  simp only [neg_mul_neg]
  rw [e1, e2, hq, hq]
  split_ifs <;> simp only [mul_sub, sub_mul, mul_one, one_mul, mul_zero, zero_mul, ← mul_assoc, key] <;> abel
theorem FK_Ep_of_gl {E : ι → ι → End ℂ V} (hE : GlRelations E) : FockData (Ep E) (pc (V := V)) := by
  have hq : ∀ a b, (pa a : End ℂ (FockSpace ι V)) * pc b = (if b = a then 1 else 0) - pc b * pa a := pa_mul_pc_eq_ite_sub
  refine ⟨?_, fun a b v => ?_, fun a b c v => ?_⟩
  · have h1 : GlRelations fun a b => (tX (E a b) : End ℂ (FockSpace ι V)) := fun a b c d => by
      refine LinearMap.ext fun f => funext fun S => ?_
      have := LinearMap.congr_fun (hE a b c d) (f S)
      split_ifs at this ⊢ <;> first | simpa using this | simp_all
    have h2 := anticommutation_relations_gl (A := End ℂ (FockSpace ι V)) pc pa hq pc_mul_pc_anticomm pa_mul_pa_anticomm
    have hc : ∀ a b c d, (tX (E a b) : End ℂ (FockSpace ι V)) * (pc d * pa c) = pc d * pa c * tX (E a b) :=
      fun a b c d => by rw [← mul_assoc, pc, tX_mul_tB_comm, mul_assoc, pa, tX_mul_tB_comm, ← mul_assoc]
    have := h1.add h2 (fun a b c d => LinearMap.ext fun f => by
      have := LinearMap.congr_fun (hc a b c d) f
      simp only [End.mul_apply, LinearMap.neg_apply, map_neg] at this ⊢; rw [this])
    have e : Ep E = fun a b => tX (E a b) + -(pc b * pa a) := by funext a b; exact sub_eq_add_neg _ _
    rw [e]; exact this
  · have := LinearMap.congr_fun (pc_mul_pc_anticomm (V := V) a b) v; simpa using this
  · simp only [Ep, LinearMap.sub_apply, End.mul_apply]
    have h1 : tX (E a b) (pc c v) = pc c (tX (E a b) v) := by
      rw [← End.mul_apply, pc, tX_mul_tB_comm]; rfl
    have h2 := LinearMap.congr_fun (hq a c) v
    simp only [End.mul_apply, LinearMap.sub_apply] at h2
    rw [h1, h2]
    have h3 := LinearMap.congr_fun (pc_mul_pc_anticomm (V := V) b c) (pa a v)
    simp only [End.mul_apply, LinearMap.neg_apply] at h3
    by_cases h : a = c
    · subst h; simp [map_sub, h3]; abel
    · simp [map_sub, h3, Ne.symm h, h]
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V]
theorem eps_ap (a : ι) (S T : Finset ι) : eps ℂ a S T = if a ∉ T ∧ S = insert a T then (-1) ^ (T.filter (· < a)).card else 0 := rfl
theorem eps_sq' (a : ι) (S T : Finset ι) : eps ℂ a S T * eps ℂ a S T = if a ∉ T ∧ S = insert a T then 1 else 0 := by
  rw [eps_ap]; split_ifs <;> simp [← pow_add, ← two_mul, pow_mul]
theorem eps_star (a : ι) : (eps ℂ a)ᴴ = (eps ℂ a)ᵀ := by
  rw [Matrix.conjTranspose, Matrix.transpose_map]; exact congrArg _ (eps_map (starRingEnd ℂ) a)
theorem eps_mul_transpose_apply (a : ι) (S T : Finset ι) : (eps ℂ a * (eps ℂ a)ᵀ) S T = if S = T ∧ a ∈ S then 1 else 0 := by
  rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]
  split_ifs with h
  · obtain ⟨rfl, ha⟩ := h
    rw [Finset.sum_eq_single (S.erase a)]
    · rw [eps_sq']; simp [ha, Finset.insert_erase ha]
    · intro U _ hU; rw [eps_ap a S]; split_ifs with h'
      · exact absurd (by rw [h'.2, Finset.erase_insert h'.1]) hU
      · simp
    · simp
  · refine Finset.sum_eq_zero fun U _ => ?_
    rw [eps_ap a S, eps_ap a T]
    split_ifs with h1 h2 <;> try simp
    exact absurd ⟨h1.2.trans h2.2.symm, h1.2 ▸ Finset.mem_insert_self a U⟩ h
theorem F_supp {a b : ι} (hab : a ≠ b) {I K : Finset ι} (h : (eps ℂ b * (eps ℂ a)ᵀ) I K ≠ 0) :
    b ∈ I ∧ a ∉ I ∧ K = insert a (I.erase b) := by
  rw [Matrix.mul_apply] at h
  obtain ⟨M, -, hM⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [Matrix.transpose_apply, eps_ap] at hM
  split_ifs at hM with h1 h2 <;> simp at hM
  obtain ⟨h1a, rfl⟩ := h1; obtain ⟨h2a, rfl⟩ := h2
  refine ⟨Finset.mem_insert_self _ _, fun h => ?_, by rw [Finset.erase_insert h1a]⟩
  rcases Finset.mem_insert.1 h with h | h
  · exact hab h
  · exact h2a h
theorem F_val {a b : ι} (hab : a ≠ b) (I K : Finset ι) : (eps ℂ b * (eps ℂ a)ᵀ) I K * (eps ℂ b * (eps ℂ a)ᵀ) I K =
    if b ∈ I ∧ a ∉ I ∧ K = insert a (I.erase b) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨hb, ha, rfl⟩ := h
    rw [Matrix.mul_apply, Finset.sum_eq_single (I.erase b)]
    · simp only [Matrix.transpose_apply]
      rw [mul_mul_mul_comm, eps_sq', eps_sq']
      simp [hb, Finset.insert_erase hb, ha, Finset.mem_erase]
    · intro M _ hM; simp only [Matrix.transpose_apply, eps_ap b I]; split_ifs with h'
      · exact absurd (by rw [h'.2, Finset.erase_insert h'.1]) hM
      · simp
    · simp
  · by_contra h'
    have := F_supp hab (left_ne_zero_of_mul h')
    exact h this
def ipF (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : FockSpace ι V →ₗ⋆[ℂ] FockSpace ι V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun f g => ∑ S, ip (f S) (g S))
    (fun _ _ _ => by simp [Finset.sum_add_distrib]) (fun _ _ _ => by simp [Finset.mul_sum])
    (fun _ _ _ => by simp [Finset.sum_add_distrib]) (fun _ _ _ => by simp [Finset.mul_sum])
theorem fockInner_apply (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (f g : FockSpace ι V) : ipF ip f g = ∑ S, ip (f S) (g S) := rfl
theorem fockInner_posDef {ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (h : LocalHarmonicAnalysis.PD ip) : LocalHarmonicAnalysis.PD (ipF (ι := ι) ip) := by
  refine ⟨fun f hf => ?_, fun f g => by simp [fockInner_apply, h.2 (f _)]⟩
  obtain ⟨S, hS⟩ := Function.ne_iff.1 hf
  rw [fockInner_apply, Complex.re_sum]
  refine Finset.sum_pos' (fun T _ => ?_) ⟨S, Finset.mem_univ _, h.1 _ hS⟩
  by_cases hT : f T = 0
  · simp [hT]
  · exact (h.1 _ hT).le
theorem ipF_tB_eq_conjTranspose (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (B : Matrix (Finset ι) (Finset ι) ℂ) (f g : FockSpace ι V) :
    ipF ip (tB B f) g = ipF ip f (tB Bᴴ g) := by
  simp only [fockInner_apply, tB_apply, map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    Matrix.conjTranspose_apply, RCLike.star_def, RingHom.id_apply]
  rw [Finset.sum_comm]
theorem ipF_tX_of_adjoint {ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {M M' : End ℂ V} (h : ∀ x y, ip (M x) y = ip x (M' y)) (f g : FockSpace ι V) :
    ipF ip (tX M f) g = ipF ip f (tX M' g) := by simp [fockInner_apply, h]
theorem fockInner_creation_adjoint (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (a : ι) (f g : FockSpace ι V) : ipF ip (pc a f) g = ipF ip f (pa a g) := by
  rw [pc, ipF_tB_eq_conjTranspose, eps_star]; rfl
theorem ipF_pa_eq_ipF_pc (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (a : ι) (f g : FockSpace ι V) : ipF ip (pa a f) g = ipF ip f (pc a g) := by
  have : (eps ℂ a)ᵀᴴ = eps ℂ a := by rw [← eps_star, Matrix.conjTranspose_conjTranspose]
  rw [pa, ipF_tB_eq_conjTranspose, this]; rfl
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open PowerSeries
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem coeff_fac (l : ℂ) (n : ℕ) : coeff (n + 1) ((1 - C (l + 1) * X) * gs l) = -l ^ n := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
  simp [gs, pow_succ]; ring
theorem coeff_zero_factor_mul_geometricSeries (l : ℂ) : coeff 0 ((1 - C (l + 1) * X) * gs l) = 1 := by
  simp [gs, sub_mul, mul_assoc, constantCoeff_mk]
theorem coeffs (l : ι → ℂ) (s : Finset ι) :
    coeff 0 (∏ i ∈ s, (1 - C (l i + 1) * X) * gs (l i)) = 1 ∧
    coeff 1 (∏ i ∈ s, (1 - C (l i + 1) * X) * gs (l i)) = -(s.card : ℂ) ∧
    coeff 2 (∏ i ∈ s, (1 - C (l i + 1) * X) * gs (l i)) = (s.card : ℂ) * ((s.card : ℂ) - 1) / 2 - ∑ i ∈ s, l i ∧
    coeff 3 (∏ i ∈ s, (1 - C (l i + 1) * X) * gs (l i)) =
      -((s.card : ℂ) * ((s.card : ℂ) - 1) * ((s.card : ℂ) - 2) / 6) + ((s.card : ℂ) - 1) * ∑ i ∈ s, l i - ∑ i ∈ s, l i ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert j s hj ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    rw [Finset.prod_insert hj]
    set Q := ∏ i ∈ s, (1 - C (l i + 1) * X) * gs (l i)
    have f0 := coeff_zero_factor_mul_geometricSeries (l j); have f1 := coeff_fac (l j) 0; have f2 := coeff_fac (l j) 1
    have f3 := coeff_fac (l j) 2
    simp only [zero_add, Nat.reduceAdd] at f1 f2 f3
    have f0' : constantCoeff ((1 - C (l j + 1) * X) * gs (l j)) = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact f0
    have h0' : constantCoeff Q = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0
    generalize (1 - C (l j + 1) * X) * gs (l j) = F at f0 f1 f2 f3 f0' ⊢
    clear_value Q
    simp only [coeff_mul, Finset.card_insert_of_notMem hj, Finset.sum_insert hj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Finset.Nat.antidiagonal_succ, f0, f1, f2, f3, ← coeff_mul, h0, h1, h2, h3, f0', h0'] <;> push_cast <;> ring
theorem pp1 (lam : ι → ℂ) : UnitaryWhittaker.pp lam 1 = ∑ i, lam i := by
  rw [pp_eq_neg_coeff_gf, gf, show (1 : ℕ) + 1 = 2 from rfl, (coeffs _ _).2.2.1]; simp [ll, Finset.sum_add_distrib]; ring
theorem pp2 (lam : ι → ℂ) : UnitaryWhittaker.pp lam 2 = ∑ i, lam i ^ 2 -
    (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1) / 12 := by
  rw [pp_eq_neg_coeff_gf, gf, show (2 : ℕ) + 1 = 3 from rfl, (coeffs _ _).2.2.2]; simp [ll, Finset.sum_add_distrib, add_sq, ← Finset.sum_mul, ← Finset.mul_sum]
  ring
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module Polynomial
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V]
def Deg (ι V : Type) [AddCommGroup V] [Module ℂ V] (j : ℕ) : Submodule ℂ (FockSpace ι V) where
  carrier := {f | ∀ S : Finset ι, S.card ≠ j → f S = 0}
  add_mem' ha hb S h := by simp [ha S h, hb S h]
  zero_mem' S _ := rfl
  smul_mem' c f hf S h := by simp [hf S h]
theorem creation_annihilation_apply (a b : ι) (f : FockSpace ι V) (S) : pc b (pa a f) S = ∑ T, (eps ℂ b * (eps ℂ a)ᵀ) S T • f T := by
  rw [← End.mul_apply, pc, pa, tB_mul_tB]; rfl
theorem eps_card {a : ι} {S T : Finset ι} (h : eps ℂ a S T ≠ 0) : S.card = T.card + 1 := by
  rw [eps_ap] at h; split_ifs at h with h'
  · rw [h'.2, Finset.card_insert_of_notMem h'.1]
  · exact absurd rfl h
theorem pa_mem_deg_of_mem_succ {j} (a : ι) {f : FockSpace ι V} (hf : f ∈ Deg ι V (j + 1)) : pa a f ∈ Deg ι V j := fun T hT => by
  show ∑ S, (eps ℂ a)ᵀ T S • f S = 0
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases h : eps ℂ a S T = 0
  · simp [h]
  · rw [hf S (by rw [eps_card h]; omega), smul_zero]
theorem pc_mem_deg_succ {j} (a : ι) {f : FockSpace ι V} (hf : f ∈ Deg ι V j) : pc a f ∈ Deg ι V (j + 1) := fun S hS => by
  show ∑ T, eps ℂ a S T • f T = 0
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases h : eps ℂ a S T = 0
  · simp [h]
  · rw [hf T (by rw [eps_card h] at hS; omega), smul_zero]
theorem creation_annihilation_mem_degree {j} (a b : ι) {f : FockSpace ι V} (hf : f ∈ Deg ι V j) : pc b (pa a f) ∈ Deg ι V j := by
  rcases j with _ | j
  · have : pa a f = 0 := funext fun T => by
      show ∑ S, (eps ℂ a)ᵀ T S • f S = 0
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases h : eps ℂ a S T = 0
      · simp [h]
      · rw [hf S (by rw [eps_card h]; omega), smul_zero]
    rw [this, map_zero]; exact zero_mem _
  · exact pc_mem_deg_succ b (pa_mem_deg_of_mem_succ a hf)
theorem Ep_mem_deg (E : ι → ι → End ℂ V) {j} (a b : ι) {f : FockSpace ι V} (hf : f ∈ Deg ι V j) : Ep E a b f ∈ Deg ι V j := by
  refine sub_mem (fun S hS => by simp [hf S hS]) (creation_annihilation_mem_degree a b hf)
theorem num (f : FockSpace ι V) (S) : ∑ a, pc a (pa a f) S = (S.card : ℂ) • f S := by
  simp only [creation_annihilation_apply, eps_mul_transpose_apply]
  have : ∀ a, ∑ T, (if S = T ∧ a ∈ S then (1 : ℂ) else 0) • f T = if a ∈ S then f S else 0 := fun a => by
    rw [Finset.sum_eq_single S]
    · by_cases h : a ∈ S <;> simp [h]
    · intro T _ hT; simp [Ne.symm hT]
    · simp
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Nat.cast_smul_eq_nsmul ℂ]
def degreeZeroInclusion (ι V : Type) [Fintype ι] [LinearOrder ι] [AddCommGroup V] [Module ℂ V] : V →ₗ[ℂ] FockSpace ι V :=
  LinearMap.single ℂ (fun _ : Finset ι => V) ∅
theorem degreeZeroInclusion_mem_degree_zero (v : V) : degreeZeroInclusion ι V v ∈ Deg ι V 0 := fun S hS => by
  simp [degreeZeroInclusion, Pi.single_apply, Finset.card_eq_zero.not.1 hS]
theorem pa_vac_eq_zero (a : ι) (v : V) : pa a (degreeZeroInclusion ι V v) = 0 := by
  funext T
  show ∑ S, (eps ℂ a)ᵀ T S • degreeZeroInclusion ι V v S = 0
  rw [Finset.sum_eq_single ∅]
  · simp only [Matrix.transpose_apply, eps_ap]
    rw [if_neg (fun h => Finset.insert_ne_empty a T h.2.symm), zero_smul]
  · intro S _ hS; simp [degreeZeroInclusion, Pi.single_apply, hS]
  · simp
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
def CompactGlRelations (sg : ι → Bool) (E : ι → ι → End ℂ V) : Prop := ∀ a b c d, sg a = sg b → sg c = sg d →
  E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - (if d = a then E c b else 0)
def IsCompactAdjoint (sg : ι → Bool) (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (E : ι → ι → End ℂ V) : Prop :=
  ∀ a b, sg a = sg b → ∀ v w, ip (E a b v) w = ip v (E b a w)
def Wt (E : ι → ι → End ℂ V) (ν : ι → ℝ) (v : V) : Prop := ∀ a, E a a v = (ν a : ℂ) • v
def IsCompactHighestWeight (sg : ι → Bool) (r : ι → ℝ) (E : ι → ι → End ℂ V) (v : V) : Prop := ∀ a b, sg a = sg b → r b < r a → E a b v = 0
def Om (sg : ι → Bool) (E : ι → ι → End ℂ V) : End ℂ V := ∑ a, ∑ b, if sg a = sg b then E a b * E b a else 0
def fk (sg : ι → Bool) (r : ι → ℝ) (ν : ι → ℝ) : ℝ :=
  ∑ a, ν a ^ 2 + ∑ a, ∑ b, if sg a = sg b ∧ r b < r a then ν a - ν b else 0
theorem sum_pair {E : ι → ι → End ℂ V} (S : ι → ι → Prop) [DecidableRel S] (hS : ∀ a b, S a b → S b a) {r : ι → ℝ}
    (hr : Function.Injective r) (hb : ∀ a b, S a b → a ≠ b → E a b * E b a - E b a * E a b = E a a - E b b)
    {ν : ι → ℝ} {v : V} (hv : Wt E ν v) :
    (∑ a, ∑ b, if S a b ∧ a ≠ b then E a b (E b a v) else 0) =
      ∑ a, ∑ b, if S a b ∧ r b < r a then ((ν a - ν b : ℝ) : ℂ) • v + (2 : ℂ) • E b a (E a b v) else 0 := by
  have e1 : ∀ a b, (if S a b ∧ a ≠ b then E a b (E b a v) else 0) =
      (if S a b ∧ r b < r a then E a b (E b a v) else 0) + (if S b a ∧ r a < r b then E a b (E b a v) else 0) :=
    fun a b => by
      by_cases h : a = b
      · subst h; simp
      · rcases lt_or_gt_of_ne (hr.ne h) with h' | h'
        · simp [h, h', h'.not_gt, show S a b ↔ S b a from ⟨hS a b, hS b a⟩]
        · simp [h, h', h'.not_gt, show S a b ↔ S b a from ⟨hS a b, hS b a⟩]
  simp only [e1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if S b a ∧ r a < r b then E a b (E b a v) else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · have := LinearMap.congr_fun (hb a b h.1 (fun e => by subst e; exact lt_irrefl _ h.2)) v
    simp only [LinearMap.sub_apply, End.mul_apply] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this, hv a, hv b]; push_cast; module
  · simp
theorem Om_eq_smul_of_highestWeight {sg : ι → Bool} {E : ι → ι → End ℂ V} (hK : CompactGlRelations sg E) {r : ι → ℝ} (hr : Function.Injective r)
    {ν : ι → ℝ} {v : V} (hv : Wt E ν v) (hh : IsCompactHighestWeight sg r E v) : Om sg E v = (fk sg r ν : ℂ) • v := by
  have hp := sum_pair (E := E) (fun a b => sg a = sg b) (fun a b h => h.symm) hr (fun a b h _ => by
    simpa using hK a b b a h h.symm) hv
  have e : Om sg E v = (∑ a, E a a (E a a v)) + ∑ a, ∑ b, if sg a = sg b ∧ a ≠ b then E a b (E b a v) else 0 := by
    simp only [Om, LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp only [if_true, End.mul_apply, ne_eq, not_true, and_false, if_false, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have := Finset.ne_of_mem_erase hb
    split_ifs <;> simp_all [eq_comm]
  rw [e, hp]
  have e2 : ∀ a b, (if sg a = sg b ∧ r b < r a then ((ν a - ν b : ℝ) : ℂ) • v + (2 : ℂ) • E b a (E a b v) else 0) =
      ((if sg a = sg b ∧ r b < r a then ν a - ν b else 0 : ℝ) : ℂ) • v := fun a b => by
    split_ifs with h
    · rw [hh a b h.1 h.2]; simp
    · simp
  have hv' : ∀ a, E a a v = (ν a : ℂ) • v := hv
  simp only [e2, hv', map_smul, smul_smul, ← Finset.sum_smul, fk, ← Finset.sum_add_distrib, ← add_smul]
  push_cast; congr 1; simp [sq]
theorem joint {S : Submodule ℂ V} [FiniteDimensional ℂ S] (hS : S ≠ ⊥) (T : ι → End ℂ V)
    (hc : ∀ a b, T a * T b = T b * T a) (hst : ∀ a, ∀ v ∈ S, T a v ∈ S) :
    ∃ v ∈ S, v ≠ 0 ∧ ∀ a, ∃ z : ℂ, T a v = z • v := by
  suffices h : ∀ s : Finset ι, ∃ S' : Submodule ℂ V, S' ≤ S ∧ S' ≠ ⊥ ∧ (∀ a, ∀ v ∈ S', T a v ∈ S') ∧
      ∀ a ∈ s, ∃ z : ℂ, ∀ v ∈ S', T a v = z • v by
    obtain ⟨S', h1, h2, -, h4⟩ := h Finset.univ
    obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
    exact ⟨v, h1 hv, v0, fun a => (h4 a (Finset.mem_univ a)).imp fun z hz => hz v hv⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨S, le_rfl, hS, hst, by simp⟩
  | insert j s _ ih =>
    obtain ⟨S', h1, h2, h3, h4⟩ := ih
    have : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le h1
    have : Nontrivial S' := Submodule.nontrivial_iff_ne_bot.2 h2
    obtain ⟨z, hz⟩ := End.exists_eigenvalue ((T j).restrict (h3 j))
    obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
    refine ⟨S' ⊓ (T j).eigenspace z, inf_le_left.trans h1, ?_, fun a v hv => ⟨h3 a v hv.1, ?_⟩, ?_⟩
    · refine Submodule.ne_bot_iff _ |>.2 ⟨x.1, ⟨x.2, End.mem_eigenspace_iff.2 ?_⟩, fun e => hx.2 (Subtype.ext e)⟩
      have := End.mem_eigenspace_iff.1 hx.1
      exact congrArg Subtype.val this
    · have := End.mem_eigenspace_iff.1 hv.2
      refine End.mem_eigenspace_iff.2 ?_
      rw [← End.mul_apply, hc, End.mul_apply, this, map_smul]
    · intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact ⟨z, fun v hv => End.mem_eigenspace_iff.1 hv.2⟩
      · exact (h4 a ha).imp fun w hw v hv => hw v hv.1
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
variable {sg : ι → Bool} {ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {E : ι → ι → End ℂ V}
@[instance_reducible] def coreS (hpd : LocalHarmonicAnalysis.PD ip) (S : Submodule ℂ V) : InnerProductSpace.Core ℂ S where
  inner x y := ip x y
  conj_inner_symm x y := by rw [hpd.2 x.1 y.1, RCLike.conj_conj]
  re_inner_nonneg x := by
    by_cases h : x.1 = 0
    · simp [h]
    · exact (hpd.1 _ h).le
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x h := by
    by_contra h'
    have := hpd.1 x.1 (fun e => h' (Subtype.ext e))
    simp [h] at this
theorem re_pos (hpd : LocalHarmonicAnalysis.PD ip) {v : V} (h : v ≠ 0) : 0 < (ip v v).re := hpd.1 v h
theorem ray (hpd : LocalHarmonicAnalysis.PD ip) (T : End ℂ V) (hT : ∀ v w, ip (T v) w = ip v (T w)) {S : Submodule ℂ V}
    [FiniteDimensional ℂ S] (hS : ∀ v ∈ S, T v ∈ S) {w : V} (hw : w ∈ S) (w0 : w ≠ 0) :
    ∃ u ∈ S, u ≠ 0 ∧ ∃ t : ℝ, T u = (t : ℂ) • u ∧ t * (ip w w).re ≤ (ip w (T w)).re := by
  letI := (coreS hpd S).toNormedAddCommGroup
  letI := InnerProductSpace.ofCore (coreS hpd S).toCore
  have : Nontrivial S := ⟨⟨⟨w, hw⟩, 0, fun e => w0 (congrArg Subtype.val e)⟩⟩
  set T' := T.restrict hS
  have hi : ∀ x y : S, inner ℂ x y = ip x y := fun _ _ => rfl
  have hT' : T'.IsSymmetric := fun x y => by simp only [hi]; exact hT _ _
  obtain ⟨x, hx⟩ := (hT'.hasEigenvalue_iInf_of_finiteDimensional).exists_hasEigenvector
  refine ⟨x.1, x.2, fun e => hx.2 (Subtype.ext e), _, congrArg Subtype.val (End.mem_eigenspace_iff.1 hx.1), ?_⟩
  set Tc := LinearMap.toContinuousLinearMap T'
  have bdd : BddBelow (Set.range fun x : {x : S // x ≠ 0} => RCLike.re (inner ℂ (T' x) x) / ‖(x : S)‖ ^ 2) := by
    refine ⟨-‖Tc‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy : 0 < ‖(y : S)‖ := norm_pos_iff.2 y.2
    rw [le_div_iff₀ (by positivity)]
    have h1 := RCLike.abs_re_le_norm (inner ℂ (T' y) (y : S))
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (T' y) (y : S)
    have h3 := Tc.le_opNorm (y : S)
    have : ‖T' y‖ = ‖Tc y‖ := rfl
    have h4 := neg_abs_le (RCLike.re (inner ℂ (T' y) (y : S)))
    nlinarith [norm_nonneg (Tc (y : S))]
  have := ciInf_le bdd ⟨⟨w, hw⟩, fun e => w0 (congrArg Subtype.val e)⟩
  have hn : ‖(⟨w, hw⟩ : S)‖ ^ 2 = (ip w w).re := by
    rw [@norm_sq_eq_re_inner ℂ]; rfl
  have hp : 0 < ‖(⟨w, hw⟩ : S)‖ ^ 2 := by rw [hn]; exact re_pos hpd w0
  rw [le_div_iff₀ hp, hn] at this
  refine this.trans (le_of_eq ?_)
  exact congrArg Complex.re (hT w w)
theorem commute_compactCasimir (hK : CompactGlRelations sg E) (c d) (hcd : sg c = sg d) : E c d * Om sg E = Om sg E * E c d := by
  rw [← sub_eq_zero]
  have e : ∀ a b, E c d * (if sg a = sg b then E a b * E b a else 0) - (if sg a = sg b then E a b * E b a else 0) * E c d
      = (if d = a then (if sg a = sg b then E c b * E b a else 0) else 0) - (if b = c then (if sg a = sg b then E a d * E b a else 0) else 0)
        + ((if d = b then (if sg a = sg b then E a b * E c a else 0) else 0) - (if a = c then (if sg a = sg b then E a b * E b d else 0) else 0)) := by
    intro a b
    by_cases h : sg a = sg b
    · have e1 : E c d * (E a b * E b a) - E a b * E b a * E c d =
          (E c d * E a b - E a b * E c d) * E b a + E a b * (E c d * E b a - E b a * E c d) := by noncomm_ring
      simp only [if_pos h, e1, hK c d a b hcd h, hK c d b a hcd h.symm, sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero]
    · simp [h]
  simp only [Om, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, e, Finset.sum_add_distrib]
  have s1 : ∀ f : ι → ι → End ℂ V, (∑ x, ∑ y, if d = x then f x y else 0) = ∑ y, f d y := fun f => by
    rw [Finset.sum_comm]; simp
  have s2 : ∀ f : ι → ι → End ℂ V, (∑ x, ∑ y, if y = c then f x y else 0) = ∑ x, f x c := fun f => by simp
  have s3 : ∀ f : ι → ι → End ℂ V, (∑ x, ∑ y, if d = y then f x y else 0) = ∑ x, f x d := fun f => by simp
  have s4 : ∀ f : ι → ι → End ℂ V, (∑ x, ∑ y, if x = c then f x y else 0) = ∑ y, f c y := fun f => by
    rw [Finset.sum_comm]; simp
  simp only [Finset.sum_sub_distrib, s1, s2, s3, s4, hcd]
  abel
theorem ex_hi (hpd : LocalHarmonicAnalysis.PD ip) (hK : CompactGlRelations sg E) (hA : IsCompactAdjoint sg ip E) {r : ι → ℝ} (hr : Function.Injective r)
    {S : Submodule ℂ V} [FiniteDimensional ℂ S] (hS : ∀ a b, sg a = sg b → ∀ v ∈ S, E a b v ∈ S) (h0 : S ≠ ⊥) :
    ∃ v ∈ S, v ≠ 0 ∧ ∃ ν, Wt E ν v ∧ IsCompactHighestWeight sg r E v := by
  set H : End ℂ V := ∑ a, (r a : ℂ) • E a a with hH
  have hHS : ∀ v ∈ S, H v ∈ S := fun v hv => by
    rw [hH, LinearMap.sum_apply]; exact S.sum_mem fun a _ => S.smul_mem _ (hS a a rfl v hv)
  have hc : ∀ a b, sg a = sg b → H * E a b - E a b * H = ((r a - r b : ℝ) : ℂ) • E a b := fun a b h => by
    simp only [hH, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    simp only [fun c => hK c c a b rfl h, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast; rw [sub_smul]
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 h0
  set Ev := {z : ℂ | End.HasEigenvalue (H.restrict hHS) z}
  have fin : Ev.Finite := End.finite_hasEigenvalue (H.restrict hHS)
  obtain ⟨z0, hz0⟩ := End.exists_eigenvalue (H.restrict hHS)
  obtain ⟨z, hz, hmax⟩ := Set.exists_max_image Ev Complex.re fin ⟨z0, hz0⟩
  set S' := S ⊓ H.eigenspace z
  have mem' : ∀ v ∈ S, v ≠ 0 → ∀ y : ℂ, H v = y • v → y ∈ Ev := fun v hv v0 y hy =>
    End.hasEigenvalue_of_hasEigenvector (x := ⟨v, hv⟩) ⟨End.mem_eigenspace_iff.2 (Subtype.ext hy),
      fun e => v0 (congrArg Subtype.val e)⟩
  have raise : ∀ v ∈ S', IsCompactHighestWeight sg r E v := fun v hv a b h hab => by
    by_contra h0
    have e1 := LinearMap.congr_fun (hc a b h) v
    simp only [LinearMap.sub_apply, End.mul_apply, LinearMap.smul_apply, End.mem_eigenspace_iff.1 hv.2,
      map_smul, sub_eq_iff_eq_add] at e1
    have := hmax _ (mem' _ (hS a b h v hv.1) h0 (z + ((r a - r b : ℝ) : ℂ)) (by rw [e1, add_smul]; abel))
    simp at this; linarith
  have hS'0 : S' ≠ ⊥ := by
    obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
    refine Submodule.ne_bot_iff _ |>.2 ⟨x.1, ⟨x.2, End.mem_eigenspace_iff.2 ?_⟩, fun e => hx.2 (Subtype.ext e)⟩
    exact congrArg Subtype.val (End.mem_eigenspace_iff.1 hx.1)
  have : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨v, hv, v0, hj⟩ := joint hS'0 (fun a => E a a) (fun a b => by
      by_cases h : a = b
      · subst h; rfl
      · have := hK a a b b rfl rfl
        simp only [h, Ne.symm h, if_false, sub_zero, sub_eq_zero] at this; exact this)
    (fun a v hv => ⟨hS a a rfl v hv.1, End.mem_eigenspace_iff.2 (by
      have := LinearMap.congr_fun (hc a a rfl) v
      simp only [sub_self, Complex.ofReal_zero, zero_smul, LinearMap.sub_apply, End.mul_apply, LinearMap.zero_apply,
        sub_eq_zero, End.mem_eigenspace_iff.1 hv.2, map_smul] at this
      exact this)⟩)
  choose μ hμ using hj
  refine ⟨v, hv.1, v0, fun a => (μ a).re, fun a => ?_, raise v hv⟩
  have h1 := hA a a rfl v v
  rw [hμ a] at h1
  simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply] at h1
  have hp := re_pos hpd v0
  have : μ a = starRingEnd ℂ (μ a) := by
    have hne : ip v v ≠ 0 := fun e => by simp [e] at hp
    exact (mul_right_cancel₀ hne h1).symm
  rw [hμ a]; congr 1
  exact Complex.ext (by simp) (by have := congrArg Complex.im this; simp at this ⊢; linarith)
theorem low (hpd : LocalHarmonicAnalysis.PD ip) (hK : CompactGlRelations sg E) (hA : IsCompactAdjoint sg ip E) {r : ι → ℝ} (hr : Function.Injective r)
    {S : Submodule ℂ V} [FiniteDimensional ℂ S] (hS : ∀ a b, sg a = sg b → ∀ v ∈ S, E a b v ∈ S) {w : V} (hw : w ∈ S)
    (w0 : w ≠ 0) : ∃ u ∈ S, u ≠ 0 ∧ ∃ ν, Wt E ν u ∧ IsCompactHighestWeight sg r E u ∧ fk sg r ν * (ip w w).re ≤ (ip w (Om sg E w)).re := by
  have hOS : ∀ v ∈ S, Om sg E v ∈ S := fun v hv => by
    simp only [Om, LinearMap.sum_apply]
    exact S.sum_mem fun a _ => S.sum_mem fun b _ => by
      split_ifs with h
      · exact hS a b h _ (hS b a h.symm v hv)
      · exact S.zero_mem
  have hOT : ∀ v w, ip (Om sg E v) w = ip v (Om sg E w) := fun v w => by
    simp only [Om, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · simp only [End.mul_apply]; rw [hA a b h, hA b a h.symm]
    · simp
  obtain ⟨u0, hu0, u00, t, ht, hle⟩ := ray hpd _ hOT hOS hw w0
  set S' := S ⊓ (Om sg E).eigenspace t
  have : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨u, hu, u0, ν, hν, hh⟩ := ex_hi hpd hK hA hr (S := S') (fun a b h v hv => ⟨hS a b h v hv.1,
    End.mem_eigenspace_iff.2 (by rw [← End.mul_apply, ← commute_compactCasimir hK a b h, End.mul_apply,
      End.mem_eigenspace_iff.1 hv.2, map_smul])⟩)
    (Submodule.ne_bot_iff _ |>.2 ⟨u0, ⟨hu0, End.mem_eigenspace_iff.2 ht⟩, u00⟩)
  refine ⟨u, hu.1, u0, ν, hν, hh, ?_⟩
  have e := (Om_eq_smul_of_highestWeight hK hr hν hh).symm.trans (End.mem_eigenspace_iff.1 hu.2)
  have : (fk sg r ν : ℂ) = t := smul_left_injective ℂ u0 e
  rw [Complex.ofReal_inj] at this; rwa [this]
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℂ W]
variable {sg : ι → Bool} {E : ι → ι → End ℂ W} {r : ι → ℝ}
def GeneratedFiltrationStep (sg : ι → Bool) (E : ι → ι → End ℂ W) (g : W) : ℕ → Submodule ℂ W
  | 0 => Submodule.span ℂ {g}
  | n + 1 => GeneratedFiltrationStep sg E g n ⊔ ⨆ p : {p : ι × ι // sg p.1 = sg p.2}, (GeneratedFiltrationStep sg E g n).map (E p.1.1 p.1.2)
def Gen (sg : ι → Bool) (E : ι → ι → End ℂ W) (g : W) : Submodule ℂ W := ⨆ n, GeneratedFiltrationStep sg E g n
theorem Gn_monotone (g : W) {m n : ℕ} (h : m ≤ n) : GeneratedFiltrationStep sg E g m ≤ GeneratedFiltrationStep sg E g n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans le_sup_left
theorem apply_mem_Gn_succ (g : W) {n a b} (h : sg a = sg b) {x} (hx : x ∈ GeneratedFiltrationStep sg E g n) : E a b x ∈ GeneratedFiltrationStep sg E g (n + 1) :=
  Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (⟨(a, b), h⟩ : {p : ι × ι // sg p.1 = sg p.2}) ⟨x, hx, rfl⟩)
theorem Gen_st (g : W) {a b} (h : sg a = sg b) {x} (hx : x ∈ Gen sg E g) : E a b x ∈ Gen sg E g := by
  refine Submodule.iSup_induction _ (motive := fun x => E a b x ∈ Gen sg E g) hx (fun n x hx => ?_) (by simp)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  exact Submodule.mem_iSup_of_mem (n + 1) (apply_mem_Gn_succ g h hx)
theorem mem_Gen (g : W) {n x} (h : x ∈ GeneratedFiltrationStep sg E g n) : x ∈ Gen sg E g := Submodule.mem_iSup_of_mem n h
theorem Gn_succ_induction (g : W) (n : ℕ) (P : W → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (h1 : ∀ x ∈ GeneratedFiltrationStep sg E g n, P x) (h2 : ∀ a b, sg a = sg b → ∀ x ∈ GeneratedFiltrationStep sg E g n, P (E a b x)) :
    ∀ x ∈ GeneratedFiltrationStep sg E g (n + 1), P x := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  refine hadd _ _ (h1 y hy) ?_
  refine Submodule.iSup_induction _ (motive := P) hz (fun p x hx => ?_) h0 hadd
  obtain ⟨x, hx, rfl⟩ := hx
  exact h2 _ _ p.2 x hx
theorem up (hK : CompactGlRelations sg E) (hr : Function.Injective r) {g : W} {ν} (hw : Wt E ν g) (hh : IsCompactHighestWeight sg r E g) :
    ∀ n c d, sg c = sg d → r d ≤ r c → ∀ x ∈ GeneratedFiltrationStep sg E g n, E c d x ∈ GeneratedFiltrationStep sg E g n := by
  intro n
  induction n with
  | zero =>
    intro c d h hrr x hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    rcases hrr.lt_or_eq with hrr | hrr
    · rw [hh c d h hrr]; exact zero_mem _
    · rw [hr hrr, hw c]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g)
  | succ n ih =>
    intro c d h hrr
    refine Gn_succ_induction g n (fun x => E c d x ∈ GeneratedFiltrationStep sg E g (n + 1)) (by simp) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun x hx => Gn_monotone g (Nat.le_succ n) (ih c d h hrr x hx)) (fun a b hab x hx => ?_)
    have e := LinearMap.congr_fun (hK c d a b h hab) x
    simp only [LinearMap.sub_apply, End.mul_apply, sub_eq_iff_eq_add] at e
    show E c d (E a b x) ∈ _
    rw [e]
    refine add_mem (sub_mem ?_ ?_) (apply_mem_Gn_succ g hab (ih c d h hrr x hx))
    · split_ifs with h1
      · subst h1; exact apply_mem_Gn_succ g (h.trans hab) hx
      · simp
    · split_ifs with h1
      · subst h1; exact apply_mem_Gn_succ g (hab.trans h) hx
      · simp
theorem Gen_low (hK : CompactGlRelations sg E) (hr : Function.Injective r) {g : W} {ν} (hw : Wt E ν g) (hh : IsCompactHighestWeight sg r E g) :
    ∀ n, ∀ x ∈ GeneratedFiltrationStep sg E g n, ∃ t : ℂ, x - t • g ∈ ⨆ p : {p : ι × ι // sg p.1 = sg p.2 ∧ r p.1 < r p.2},
      (Gen sg E g).map (E p.1.1 p.1.2) := by
  intro n
  induction n with
  | zero =>
    intro x hx; obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx; exact ⟨t, by simp⟩
  | succ n ih =>
    refine Gn_succ_induction g n _ ⟨0, by simp⟩ (fun x y ⟨t, ht⟩ ⟨t', ht'⟩ => ⟨t + t', by
      rw [add_smul, add_sub_add_comm]; exact add_mem ht ht'⟩) ih (fun a b hab x hx => ?_)
    rcases lt_or_ge (r a) (r b) with h | h
    · refine ⟨0, ?_⟩
      rw [zero_smul, sub_zero]
      exact Submodule.mem_iSup_of_mem (⟨(a, b), hab, h⟩ : {p : ι × ι // sg p.1 = sg p.2 ∧ r p.1 < r p.2})
        (Submodule.mem_map_of_mem (mem_Gen g hx))
    · exact ih _ (up hK hr hw hh n a b hab h x hx)
theorem Gen_zero (hK : CompactGlRelations sg E) (hr : Function.Injective r) {g : W} {ν} (hw : Wt E ν g) (hh : IsCompactHighestWeight sg r E g)
    (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hB : ∀ a b, sg a = sg b → ∀ x y, B (E a b x) y = B x (E b a y)) (h0 : B g g = 0) :
    ∀ x ∈ Gen sg E g, ∀ y ∈ Gen sg E g, B x y = 0 := by
  have s1 : ∀ x ∈ Gen sg E g, B x g = 0 := fun x hx => by
    refine Submodule.iSup_induction _ (motive := fun x => B x g = 0) hx (fun n x hx => ?_) (by simp)
      (fun x y hx hy => by simp [hx, hy])
    obtain ⟨t, ht⟩ := Gen_low hK hr hw hh n x hx
    have : B (x - t • g) g = 0 := by
      refine Submodule.iSup_induction _ (motive := fun x => B x g = 0) ht (fun p x hx => ?_) (by simp)
        (fun x y hx hy => by simp [hx, hy])
      obtain ⟨z, -, rfl⟩ := hx
      rw [hB _ _ p.2.1, hh _ _ p.2.1.symm p.2.2, map_zero]
    simpa [h0] using this
  intro x hx y hy
  refine Submodule.iSup_induction _ (motive := fun y => ∀ x ∈ Gen sg E g, B x y = 0) hy (fun n y hy => ?_) (by simp)
    (fun y y' h h' x hx => by simp [h x hx, h' x hx]) x hx
  induction n generalizing y with
  | zero =>
    intro x hx; obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy; simp [s1 x hx]
  | succ n ih =>
    refine Gn_succ_induction g n (fun y => ∀ x ∈ Gen sg E g, B x y = 0) (by simp) (fun y y' h h' x hx => by simp [h x hx, h' x hx])
      ih (fun a b hab z hz x hx => ?_) y hy
    rw [← hB _ _ hab.symm]; exact ih z hz _ (Gen_st g hab.symm hx)
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [DecidableEq ι]
@[instance_reducible] def innerProductCoreOfPosDef {U : Type} [AddCommGroup U] [Module ℂ U] {ip : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ} (hpd : LocalHarmonicAnalysis.PD ip) :
    InnerProductSpace.Core ℂ U where
  inner x y := ip x y
  conj_inner_symm x y := by rw [hpd.2 x y, RCLike.conj_conj]
  re_inner_nonneg x := by
    by_cases h : x = 0
    · simp [h]
    · exact (hpd.1 _ h).le
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x h := by
    by_contra h'
    have := hpd.1 x h'
    simp [h] at this
theorem graph {U V : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [AddCommGroup V] [Module ℂ V]
    {sg : ι → Bool} {r : ι → ℝ} {ipU : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ} {ipV : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hU : LocalHarmonicAnalysis.PD ipU) (hV : LocalHarmonicAnalysis.PD ipV)
    {EU : ι → ι → End ℂ U} {EV : ι → ι → End ℂ V} (hKU : CompactGlRelations sg EU) (hKV : CompactGlRelations sg EV) (hAU : IsCompactAdjoint sg ipU EU)
    (hAV : IsCompactAdjoint sg ipV EV) (hr : Function.Injective r) {ν : ι → ℝ} {y : U} {v : V} (hy : Wt EU ν y) (hyh : IsCompactHighestWeight sg r EU y)
    (hv : Wt EV ν v) (hvh : IsCompactHighestWeight sg r EV v) (y0 : y ≠ 0) :
    ∃ φ : U →ₗ[ℂ] V, (∀ a b, sg a = sg b → ∀ x, φ (EU a b x) = EV a b (φ x)) ∧ φ y = v := by
  set EW : ι → ι → End ℂ (U × V) := fun a b => (EU a b).prodMap (EV a b)
  have hKW : CompactGlRelations sg EW := fun a b c d h h' => by
    refine LinearMap.ext fun ⟨x, z⟩ => ?_
    have e1 := LinearMap.congr_fun (hKU a b c d h h') x; have e2 := LinearMap.congr_fun (hKV a b c d h h') z
    simp only [LinearMap.sub_apply, End.mul_apply] at e1 e2
    simp only [EW, LinearMap.sub_apply, End.mul_apply, LinearMap.prodMap_apply, e1, e2]
    split_ifs at e1 e2 ⊢ <;> simp_all
  let B : (U × V) →ₗ⋆[ℂ] (U × V) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun z z' => ipV v v * ipU z.1 z'.1 - ipU y y * ipV z.2 z'.2)
      (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
  have hBa : ∀ z z' : U × V, B z z' = ipV v v * ipU z.1 z'.1 - ipU y y * ipV z.2 z'.2 := fun _ _ => rfl
  have hB : ∀ a b, sg a = sg b → ∀ z z', B (EW a b z) z' = B z (EW b a z') := fun a b h z z' => by
    simp only [hBa, EW, LinearMap.prodMap_apply, hAU a b h, hAV a b h]
  have hw : Wt EW ν (y, v) := fun a => by simp [EW, hy a, hv a]
  have hh : IsCompactHighestWeight sg r EW (y, v) := fun a b h h' => by simp [EW, hyh a b h h', hvh a b h h']
  set N := Gen sg EW (y, v)
  have hz := Gen_zero hKW hr hw hh B hB (by rw [hBa]; ring)
  have yy : ipU y y ≠ 0 := fun e => by have := hU.1 y y0; simp [e] at this
  have g0 : ∀ z : V, ((0 : U), z) ∈ N → z = 0 := fun z hzN => by
    have := hz _ hzN _ hzN
    rw [hBa] at this; simp only [map_zero, LinearMap.zero_apply, mul_zero, zero_sub, neg_eq_zero,
      mul_eq_zero, yy, false_or] at this
    by_contra h; have := hV.1 z h; simp_all
  let _ := (innerProductCoreOfPosDef hU).toNormedAddCommGroup
  let _ := InnerProductSpace.ofCore (innerProductCoreOfPosDef hU).toCore
  have hi : ∀ x x' : U, inner ℂ x x' = ipU x x' := fun _ _ => rfl
  set K := N.map (LinearMap.fst ℂ U V)
  set P := Kᗮ
  have stN : ∀ a b, sg a = sg b → ∀ n ∈ N, EW a b n ∈ N := fun a b h n hn => Gen_st _ h hn
  have stP : ∀ a b, sg a = sg b → ∀ p ∈ P, EU a b p ∈ P := fun a b h p hp => by
    rw [Submodule.mem_orthogonal] at hp ⊢
    rintro _ ⟨n, hn, rfl⟩
    rw [hi, ← hAU b a h.symm]
    exact hp _ ⟨_, stN b a h.symm n hn, rfl⟩
  have KP : ∀ u ∈ K, u ∈ P → u = 0 := fun u hu hp => by
    have := (Submodule.mem_orthogonal _ _).1 hp u hu
    exact inner_self_eq_zero.1 this
  let R : U → V → Prop := fun x z => ∃ n ∈ N, ∃ p ∈ P, x = n.1 + p ∧ z = n.2
  have ex : ∀ x, ∃ z, R x z := fun x => by
    obtain ⟨k, ⟨n, hn, rfl⟩, p, hp, e⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) x
    exact ⟨n.2, n, hn, p, hp, e, rfl⟩
  have un : ∀ x z z', R x z → R x z' → z = z' := by
    intro x z z' h h'
    obtain ⟨n, hn, p, hp, e, hz⟩ := h
    obtain ⟨n', hn', p', hp', e', hz'⟩ := h'
    have h1 : (n - n').1 = p' - p := by
      simp only [Prod.fst_sub]; rw [e] at e'; rw [sub_eq_sub_iff_add_eq_add, e', add_comm]
    have h2 : (n - n').1 = 0 := KP _ ⟨_, sub_mem hn hn', rfl⟩ (by rw [h1]; exact sub_mem hp' hp)
    have h3 := g0 (n - n').2 (by
      have : n - n' = ((0 : U), (n - n').2) := Prod.ext h2 rfl
      rw [← this]; exact sub_mem hn hn')
    rw [hz, hz']; simpa [sub_eq_zero] using h3
  choose f hf using ex
  have radd : ∀ x x' z z', R x z → R x' z' → R (x + x') (z + z') := by
    intro x x' z z' h h'
    obtain ⟨n, hn, p, hp, e, hz⟩ := h
    obtain ⟨n', hn', p', hp', e', hz'⟩ := h'
    exact ⟨n + n', add_mem hn hn', p + p', add_mem hp hp', by simp [e, e']; abel, by simp [hz, hz']⟩
  have rsmul : ∀ (c : ℂ) x z, R x z → R (c • x) (c • z) := by
    intro c x z h
    obtain ⟨n, hn, p, hp, e, hz⟩ := h
    exact ⟨c • n, Submodule.smul_mem _ _ hn, c • p, Submodule.smul_mem _ _ hp, by simp [e], by simp [hz]⟩
  let φ : U →ₗ[ℂ] V :=
    { toFun := f
      map_add' := fun x x' => un _ _ _ (hf _) (radd _ _ _ _ (hf x) (hf x'))
      map_smul' := fun c x => un _ _ _ (hf _) (rsmul c _ _ (hf x)) }
  refine ⟨φ, fun a b h x => ?_, un _ _ _ (hf y) ⟨(y, v), Submodule.mem_iSup_of_mem 0
    (Submodule.mem_span_singleton_self _), 0, zero_mem _, by simp, rfl⟩⟩
  obtain ⟨n, hn, p, hp, e, hz⟩ := hf x
  refine un _ _ _ (hf _) ⟨EW a b n, stN a b h n hn, EU a b p, stP a b h p hp, ?_, ?_⟩
  · simp [EW, e]
  · show EV a b (f x) = _; simp [EW, ← hz]
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module Polynomial
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V]
theorem deg_le_degreeSubspace : ∀ j, Deg ι V j ≤ DegreeSubspace (pc (V := V)) (LinearMap.range (degreeZeroInclusion ι V)) j
  | 0 => fun f hf => ⟨f ∅, funext fun S => by
      by_cases h : S = ∅
      · subst h; simp [degreeZeroInclusion]
      · simp [degreeZeroInclusion, Pi.single_apply, h, hf S (fun e => h (Finset.card_eq_zero.1 e))]⟩
  | j + 1 => fun f hf => by
    refine ⟨fun a => ((j + 1 : ℕ) : ℂ)⁻¹ • pa a f, mem_piS_iff_forall_mem.2 fun a => deg_le_degreeSubspace j (Submodule.smul_mem _ _ (pa_mem_deg_of_mem_succ a hf)), ?_⟩
    funext S
    rw [mu_ap, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply]
    rw [← Finset.smul_sum, num]
    by_cases h : S.card = j + 1
    · rw [h, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero j), one_smul]
    · simp [hf S h]
theorem Ep_vac_eq_vac (E : ι → ι → End ℂ V) (a b) (v : V) : Ep E a b (degreeZeroInclusion ι V v) = degreeZeroInclusion ι V (E a b v) := by
  simp only [Ep, LinearMap.sub_apply, End.mul_apply, pa_vac_eq_zero, map_zero, sub_zero]
  funext S; by_cases h : S = ∅ <;> simp [degreeZeroInclusion, Pi.single_apply, h]
theorem deg_spec (hch : CharacteristicIdentity) {E : ι → ι → End ℂ V} (hE : GlRelations E) {lam : ι → ℂ} (hinf : ∀ v, v ∈ Inf E lam) {n}
    (hs : Sep n lam) {j} (hj : j ≤ n) :
    Deg ι V j ≤ ⨆ I : {I : Finset ι // I.card = j}, Inf (Ep E) (lam - ind I.1) := by
  refine (deg_le_degreeSubspace j).trans (spec hch (FK_Ep_of_gl hE) ?_ ?_ hs j hj)
  · rintro a b _ ⟨v, rfl⟩; exact ⟨E a b v, (Ep_vac_eq_vac E a b v).symm⟩
  · rintro _ ⟨v, rfl⟩; exact Inf.map (degreeZeroInclusion ι V) (fun a b v => (Ep_vac_eq_vac E a b v).symm) (hinf v)
def CasimirOperator₂ {W : Type} [AddCommGroup W] [Module ℂ W] (E : ι → ι → End ℂ W) : End ℂ W := Om (fun _ => true) E
theorem Cas_eq {W : Type} [AddCommGroup W] [Module ℂ W] (E : ι → ι → End ℂ W) :
    CasimirOperator₂ E = (Matrix.of E ^ 2).trace := by
  simp [CasimirOperator₂, Om, pow_two, Matrix.trace, Matrix.mul_apply]
theorem Cas_inf {W : Type} [AddCommGroup W] [Module ℂ W] {E : ι → ι → End ℂ W} {μ : ι → ℂ} {w} (h : w ∈ Inf E μ) :
    CasimirOperator₂ E w = UnitaryWhittaker.pp μ 2 • w := by rw [Cas_eq]; exact mem_Inf.1 h 2
theorem pp2_ind (lam : ι → ℂ) (I : Finset ι) : UnitaryWhittaker.pp (lam - ind I) 2 = UnitaryWhittaker.pp lam 2 - 2 * ∑ i ∈ I, lam i + I.card := by
  rw [pp2, pp2]
  have : ∀ i, (lam i - ind I i) ^ 2 = lam i ^ 2 - 2 * (lam i * ind I i) + ind I i := fun i => by
    simp only [ind]; split_ifs <;> ring
  have h1 : ∑ i, lam i * ind I i = ∑ i ∈ I, lam i := by simp [ind, mul_ite, Finset.sum_ite_mem]
  have h2 : ∑ i, ind I i = (I.card : ℂ) := by simp [ind, Finset.sum_ite_mem]
  simp only [Pi.sub_apply, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]; ring
theorem exists_casimir_eigenvector_fock (hch : CharacteristicIdentity) {E : ι → ι → End ℂ V} (hE : GlRelations E) {lam : ι → ℂ} (hinf : ∀ v, v ∈ Inf E lam) {n}
    (hs : Sep n lam) {j} (hj : j ≤ n) {H : Submodule ℂ (FockSpace ι V)} (hH : H ≤ Deg ι V j)
    (hst : ∀ f ∈ H, CasimirOperator₂ (Ep E) f ∈ H) (h0 : H ≠ ⊥) :
    ∃ y ∈ H, y ≠ 0 ∧ ∃ I : Finset ι, I.card = j ∧ CasimirOperator₂ (Ep E) y = UnitaryWhittaker.pp (lam - ind I) 2 • y := by
  set s := (Finset.univ.filter fun I : Finset ι => I.card = j).image fun I => UnitaryWhittaker.pp (lam - ind I) 2
  have kill : ∀ f ∈ Deg ι V j, aeval (CasimirOperator₂ (Ep E)) (∏ z ∈ s, (X - C z)) f = 0 := fun f hf => by
    refine Submodule.iSup_induction _ (motive := fun f => aeval (CasimirOperator₂ (Ep E)) (∏ z ∈ s, (X - C z)) f = 0)
      (deg_spec hch hE hinf hs hj hf) (fun I f hf => ?_) (by simp) (fun x y hx hy => by simp [hx, hy])
    have hz : UnitaryWhittaker.pp (lam - ind I.1) 2 ∈ s := Finset.mem_image.2 ⟨I.1, by simp [I.2], rfl⟩
    rw [← Finset.prod_erase_mul _ _ hz, map_mul, End.mul_apply]
    simp [Cas_inf hf]
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hd := dec hst id s (Set.injOn_id _) v hv (kill v (hH hv))
  by_contra hno
  push Not at hno
  have hbot : ∀ z ∈ s, H ⊓ (CasimirOperator₂ (Ep E)).eigenspace (id z) = ⊥ := fun z hz => by
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hz
    refine (Submodule.eq_bot_iff _).2 fun y hy => by_contra fun y0 => hno y hy.1 y0 I (by simpa using hI)
      (End.mem_eigenspace_iff.1 hy.2)
  have hb : (⨆ z ∈ s, H ⊓ (CasimirOperator₂ (Ep E)).eigenspace (id z)) = ⊥ := by
    simp only [iSup_eq_bot]; exact hbot
  rw [hb] at hd; exact v0 ((Submodule.mem_bot ℂ).1 hd)
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V]
structure Dat (sg : ι → Bool) (V : Type) [AddCommGroup V] [Module ℂ V] where
  ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  pd : LocalHarmonicAnalysis.PD ip
  E : ι → ι → End ℂ V
  gl : GlRelations E
  adj : ∀ a b v w, ip (E a b v) w = (if sg a = sg b then 1 else -1) * ip v (E b a w)
  fin : ∀ v, ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ v ∈ U ∧ ∀ a b, sg a = sg b → ∀ u ∈ U, E a b u ∈ U
variable {sg : ι → Bool}
theorem Dat.kg (D : Dat sg V) : CompactGlRelations sg D.E := fun a b c d _ _ => D.gl a b c d
theorem Dat.ad (D : Dat sg V) : IsCompactAdjoint sg D.ip D.E := fun a b h v w => by rw [D.adj, if_pos h, one_mul]
theorem Dat.adj' (D : Dat sg V) (a b v w) : D.ip v (D.E a b w) = (if sg a = sg b then 1 else -1) * D.ip (D.E b a v) w := by
  rw [D.adj b a]; by_cases h : sg a = sg b
  · rw [if_pos h, if_pos h.symm, one_mul, one_mul]
  · rw [if_neg h, if_neg (Ne.symm h)]; ring
def nrm {W : Type} [AddCommGroup W] [Module ℂ W] (ip : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (x : W) : ℝ := (ip x x).re
theorem nrm_nonneg {W : Type} [AddCommGroup W] [Module ℂ W] {ip : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (h : LocalHarmonicAnalysis.PD ip) (x : W) :
    0 ≤ nrm ip x := by
  by_cases hx : x = 0
  · simp [nrm, hx]
  · exact (h.1 x hx).le
variable {ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
theorem nrm_pc_add_nrm_pa (h : LocalHarmonicAnalysis.PD ip) (a : ι) (x : FockSpace ι V) :
    nrm (ipF ip) (pc a x) + nrm (ipF ip) (pa a x) = nrm (ipF ip) x := by
  have e := LinearMap.congr_fun (pa_mul_pc_eq_ite_sub (V := V) a a) x
  simp only [if_true, End.mul_apply, LinearMap.sub_apply, Module.End.one_apply] at e
  have : ipF ip x (pa a (pc a x)) + ipF ip x (pc a (pa a x)) = ipF ip x x := by rw [e]; simp
  have t1 := fockInner_creation_adjoint ip a x (pc a x); have t2 := ipF_pa_eq_ipF_pc ip a x (pa a x)
  rw [← t1, ← t2] at this
  simp only [nrm, ← this, Complex.add_re]
theorem nrm_pc_le (h : LocalHarmonicAnalysis.PD ip) (a : ι) (x : FockSpace ι V) : nrm (ipF ip) (pc a x) ≤ nrm (ipF ip) x := by
  have := nrm_pc_add_nrm_pa h a x; have := nrm_nonneg (fockInner_posDef (ι := ι) h) (pa a x); linarith
theorem nrm_pa_le (h : LocalHarmonicAnalysis.PD ip) (a : ι) (x : FockSpace ι V) : nrm (ipF ip) (pa a x) ≤ nrm (ipF ip) x := by
  have := nrm_pc_add_nrm_pa h a x; have := nrm_nonneg (fockInner_posDef (ι := ι) h) (pc a x); linarith
theorem f_nrm (h : LocalHarmonicAnalysis.PD ip) (a b : ι) (x : FockSpace ι V) : nrm (ipF ip) (pc a (pa b x)) ≤ nrm (ipF ip) x :=
  (nrm_pc_le h a _).trans (nrm_pa_le h b x)
theorem exp_pair (D : Dat sg V) (a b : ι) (y : FockSpace ι V) :
    (ipF D.ip y (Ep D.E a b (Ep D.E b a y))).re = (ipF D.ip y (tX (D.E a b * D.E b a) y)).re -
      ((if sg a = sg b then 1 else -1) + 1) * (ipF D.ip (tX (D.E b a) y) (pc a (pa b y))).re +
      nrm (ipF D.ip) (pc a (pa b y)) := by
  set s : ℂ := if sg a = sg b then 1 else -1 with hs
  set X := fun a b => (tX (D.E a b) : End ℂ (FockSpace ι V))
  have hX : ∀ z, ipF D.ip y (X a b z) = s * ipF D.ip (X b a y) z := fun z => by
    simp only [X, fockInner_apply, tX_apply₂, Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => D.adj' a b _ _
  have hf : ∀ z, ipF D.ip y (pc b (pa a z)) = ipF D.ip (pc a (pa b y)) z := fun z => by
    rw [← ipF_pa_eq_ipF_pc, ← fockInner_creation_adjoint]
  have sym : (ipF D.ip (pc a (pa b y)) (X b a y)).re = (ipF D.ip (X b a y) (pc a (pa b y))).re := by
    rw [(fockInner_posDef (ι := ι) D.pd).2 (X b a y), Complex.conj_re]
  have e : Ep D.E a b (Ep D.E b a y) = X a b (X b a y) - X a b (pc a (pa b y)) - pc b (pa a (X b a y)) +
      pc b (pa a (pc a (pa b y))) := by
    simp only [Ep, X, LinearMap.sub_apply, End.mul_apply, map_sub]; abel
  have e2 : X a b (X b a y) = tX (D.E a b * D.E b a) y := rfl
  rw [e, map_add, map_sub, map_sub, e2, hX, hf, hf]
  simp only [Complex.add_re, Complex.sub_re, nrm]
  rw [sym]
  have : (s * ipF D.ip (X b a y) (pc a (pa b y))).re = s.re * (ipF D.ip (X b a y) (pc a (pa b y))).re := by
    rw [hs]; split_ifs <;> simp
  rw [this, hs]; split_ifs <;> simp <;> ring
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V] {sg : ι → Bool}
theorem Dat.isCompactAdjoint_fockAction (D : Dat sg V) : IsCompactAdjoint sg (ipF D.ip) (Ep D.E) := fun a b h x y => by
  simp only [Ep, LinearMap.sub_apply, End.mul_apply, map_sub, LinearMap.sub_apply]
  congr 1
  · exact ipF_tX_of_adjoint (fun u w => by rw [D.adj, if_pos h, one_mul]) x y
  · rw [fockInner_creation_adjoint, ipF_pa_eq_ipF_pc]
theorem ip_Om_symm {W : Type} [AddCommGroup W] [Module ℂ W] {ip : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {E : ι → ι → End ℂ W}
    (hA : IsCompactAdjoint sg ip E) (v w : W) : ip (Om sg E v) w = ip v (Om sg E w) := by
  simp only [Om, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · simp only [End.mul_apply]; rw [hA a b h, hA b a h.symm]
  · simp
theorem re_inner_compactCasimir {W : Type} [AddCommGroup W] [Module ℂ W] (ip : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (sg : ι → Bool)
    (E : ι → ι → End ℂ W) (y : W) :
    (ip y (Om sg E y)).re = ∑ a, ∑ b, if sg a = sg b then (ip y (E a b (E b a y))).re else 0 := by
  simp only [Om, LinearMap.sum_apply, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp
theorem pi_fd (U : Submodule ℂ V) [FiniteDimensional ℂ U] : FiniteDimensional ℂ (piS (ι := Finset ι) U) := by
  let g : (Finset ι → U) →ₗ[ℂ] FockSpace ι V := LinearMap.pi fun S => U.subtype ∘ₗ LinearMap.proj S
  have : piS (ι := Finset ι) U ≤ LinearMap.range g := fun f hf =>
    ⟨fun S => ⟨f S, mem_piS_iff_forall_mem.1 hf S⟩, funext fun S => rfl⟩
  exact Submodule.finiteDimensional_of_le this
theorem re_fockInner_tX (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (M : End ℂ V) (y : FockSpace ι V) :
    (ipF ip y (tX M y)).re = ∑ S, (ip (y S) (M (y S))).re := by simp [fockInner_apply, Complex.re_sum]
theorem nrm_F (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (y : FockSpace ι V) : nrm (ipF ip) y = ∑ S, nrm ip (y S) := by
  simp [nrm, fockInner_apply, Complex.re_sum]
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V] {sg : ι → Bool}
theorem re_ip_self_smul {W : Type} [AddCommGroup W] [Module ℂ W] {ip : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (h : LocalHarmonicAnalysis.PD ip) (y : W) (c : ℂ) :
    (ip y (c • y)).re = c.re * nrm ip y := by
  have : (ip y y).im = 0 := by
    have := congrArg Complex.im (h.2 y y); simp at this; linarith
  simp [nrm, Complex.mul_re, this]
theorem Cas_split {W : Type} [AddCommGroup W] [Module ℂ W] (ip : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (E : ι → ι → End ℂ W) (y : W) :
    (ip y (CasimirOperator₂ E y)).re = (ip y (Om sg E y)).re +
      ∑ a, ∑ b, if sg a = sg b then 0 else (ip y (E a b (E b a y))).re := by
  rw [CasimirOperator₂, re_inner_compactCasimir, re_inner_compactCasimir, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp_all
theorem Cas_deg (E : ι → ι → End ℂ V) {j} {f : FockSpace ι V} (hf : f ∈ Deg ι V j) : CasimirOperator₂ (Ep E) f ∈ Deg ι V j := by
  simp only [CasimirOperator₂, Om, if_true, LinearMap.sum_apply, End.mul_apply]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Ep_mem_deg E a b (Ep_mem_deg E b a hf)
theorem sum_le_sq {f : ι → ι → ℝ} {c : ℝ} (h : ∀ a b, f a b ≤ c) :
    ∑ a, ∑ b, f a b ≤ (Fintype.card ι : ℝ) ^ 2 * c := by
  calc ∑ a, ∑ b, f a b ≤ ∑ _a : ι, ∑ _b : ι, c := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
    _ = _ := by simp [sq, mul_assoc]
theorem exists_subset_weight_sum_le (hch : CharacteristicIdentity) (D : Dat sg V) {lam : ι → ℂ} (hinf : ∀ v, v ∈ Inf D.E lam) {n} (hs : Sep n lam)
    (hn : Fintype.card ι ≤ n) {ω : ℝ} (hmin : ∀ w, ω * nrm D.ip w ≤ (D.ip w (Om sg D.E w)).re)
    {v : V} (v0 : v ≠ 0) {ν : ι → ℝ} (hν : Wt D.E ν v) (hω : Om sg D.E v = (ω : ℂ) • v) (J : Finset ι) :
    ∃ I : Finset ι, I.card = J.card ∧ ∑ a ∈ J, ν a ≤ (∑ i ∈ I, lam i).re + (Fintype.card ι : ℝ) ^ 2 := by
  have hj : J.card ≤ n := (Finset.card_le_univ J).trans hn
  have pdW : LocalHarmonicAnalysis.PD (ipF (ι := ι) D.ip) := fockInner_posDef D.pd
  have glE' : GlRelations (Ep D.E) := (FK_Ep_of_gl D.gl).gl
  set w0 : FockSpace ι V := Pi.single J v with hw0
  obtain ⟨U, hUf, hvU, hUst⟩ := D.fin v
  have := pi_fd (ι := ι) U
  set SF := piS (ι := Finset ι) U ⊓ Deg ι V J.card
  have : FiniteDimensional ℂ SF := Submodule.finiteDimensional_of_le inf_le_left
  have stSF : ∀ a b, sg a = sg b → ∀ f ∈ SF, Ep D.E a b f ∈ SF := fun a b h f hf => ⟨mem_piS_iff_forall_mem.2 fun S => by
      simp only [Ep, LinearMap.sub_apply, End.mul_apply, Pi.sub_apply, tX_apply₂]
      rw [creation_annihilation_apply]
      exact U.sub_mem (hUst a b h _ (mem_piS_iff_forall_mem.1 hf.1 S)) (U.sum_mem fun T _ => U.smul_mem _ (mem_piS_iff_forall_mem.1 hf.1 T)),
    Ep_mem_deg D.E a b hf.2⟩
  have TSF : ∀ f ∈ SF, Om sg (Ep D.E) f ∈ SF := fun f hf => by
    simp only [Om, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    split_ifs with h
    · exact stSF a b h _ (stSF b a h.symm f hf)
    · exact zero_mem _
  have hwZeroMem : w0 ∈ SF := ⟨mem_piS_iff_forall_mem.2 fun S => by
      by_cases h : S = J
      · subst h; simpa [hw0] using hvU
      · simp [hw0, h], fun S hS => by
        have : S ≠ J := fun e => hS (e ▸ rfl)
        simp [hw0, Pi.single_apply, this]⟩
  have w00 : w0 ≠ 0 := fun e => v0 (by simpa [hw0] using congrFun e J)
  obtain ⟨u0, hu0, u00, t, ht, hle⟩ := ray pdW _ (ip_Om_symm D.isCompactAdjoint_fockAction) TSF hwZeroMem w00
  have hc : ∀ a b, Commute (CasimirOperator₂ (Ep D.E)) (Ep D.E a b) := fun a b =>
    (commute_compactCasimir (sg := fun _ => true) (fun a b c d _ _ => glE' a b c d) a b rfl).symm
  have cT : Commute (CasimirOperator₂ (Ep D.E)) (Om sg (Ep D.E)) := by
    refine Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_
    split_ifs
    · exact (hc a b).mul_right (hc b a)
    · exact Commute.zero_right _
  set H := Deg ι V J.card ⊓ (Om sg (Ep D.E)).eigenspace (t : ℂ)
  have Hst : ∀ f ∈ H, CasimirOperator₂ (Ep D.E) f ∈ H := fun f hf => ⟨Cas_deg D.E hf.1, End.mem_eigenspace_iff.2 (by
    rw [← End.mul_apply, ← cT.eq, End.mul_apply, End.mem_eigenspace_iff.1 hf.2, map_smul])⟩
  have H0 : H ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨u0, ⟨hu0.2, End.mem_eigenspace_iff.2 ht⟩, u00⟩
  obtain ⟨y, hyH, y0, I, hI, hcas⟩ := exists_casimir_eigenvector_fock hch D.gl hinf hs hj inf_le_left Hst H0
  refine ⟨I, hI, ?_⟩
  set N := (Fintype.card ι : ℝ)
  have ny : 0 < nrm (ipF (ι := ι) D.ip) y := pdW.1 y y0
  have nv : 0 < nrm D.ip v := D.pd.1 v v0
  have e1 : ((ipF (ι := ι) D.ip) y (CasimirOperator₂ (Ep D.E) y)).re = (UnitaryWhittaker.pp (lam - ind I) 2).re * nrm (ipF (ι := ι) D.ip) y := by
    rw [hcas]; exact re_ip_self_smul pdW y _
  have e3 : ((ipF (ι := ι) D.ip) y (Om sg (Ep D.E) y)).re = t * nrm (ipF (ι := ι) D.ip) y := by
    rw [End.mem_eigenspace_iff.1 hyH.2]; simpa using re_ip_self_smul pdW y (t : ℂ)
  have e4 : ∀ a b, (if sg a = sg b then 0 else ((ipF (ι := ι) D.ip) y (Ep D.E a b (Ep D.E b a y))).re) =
      (if sg a = sg b then 0 else ((ipF (ι := ι) D.ip) y (tX (D.E a b * D.E b a) y)).re) +
      (if sg a = sg b then 0 else nrm (ipF (ι := ι) D.ip) (pc a (pa b y))) := fun a b => by
    split_ifs with h
    · simp
    · rw [exp_pair]; simp [h]
  have e5 : (∑ a, ∑ b, if sg a = sg b then 0 else ((ipF (ι := ι) D.ip) y (tX (D.E a b * D.E b a) y)).re) =
      ((ipF (ι := ι) D.ip) y (tX (CasimirOperator₂ D.E) y)).re - ((ipF (ι := ι) D.ip) y (tX (Om sg D.E) y)).re := by
    rw [re_fockInner_tX, re_fockInner_tX, ← Finset.sum_sub_distrib]
    have h1 : ∀ S, (D.ip (y S) (CasimirOperator₂ D.E (y S))).re - (D.ip (y S) (Om sg D.E (y S))).re =
        ∑ a, ∑ b, if sg a = sg b then 0 else (D.ip (y S) (D.E a b (D.E b a (y S)))).re := fun S => by
      rw [Cas_split (sg := sg)]; ring
    simp only [h1, re_fockInner_tX]
    have h2 : ∀ a b, (if sg a = sg b then 0 else ∑ S, (D.ip (y S) ((D.E a b * D.E b a) (y S))).re) =
        ∑ S, (if sg a = sg b then 0 else (D.ip (y S) (D.E a b (D.E b a (y S)))).re) := fun a b => by
      split_ifs <;> simp
    simp only [h2]
    exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
  have e6 : ((ipF (ι := ι) D.ip) y (tX (CasimirOperator₂ D.E) y)).re = (UnitaryWhittaker.pp lam 2).re * nrm (ipF (ι := ι) D.ip) y := by
    rw [re_fockInner_tX, nrm_F, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [Cas_inf (hinf (y S))]; exact re_ip_self_smul D.pd _ _
  have e7 : ω * nrm (ipF (ι := ι) D.ip) y ≤ ((ipF (ι := ι) D.ip) y (tX (Om sg D.E) y)).re := by
    rw [re_fockInner_tX, nrm_F, Finset.mul_sum]; exact Finset.sum_le_sum fun S _ => hmin (y S)
  have e8 : (∑ a, ∑ b, if sg a = sg b then (0 : ℝ) else nrm (ipF (ι := ι) D.ip) (pc a (pa b y))) ≤ N ^ 2 * nrm (ipF (ι := ι) D.ip) y :=
    sum_le_sq fun a b => by split_ifs; exact ny.le; exact f_nrm D.pd a b y
  have ys := Cas_split (sg := sg) (ipF (ι := ι) D.ip) (Ep D.E) y
  simp only [e4, Finset.sum_add_distrib, e5, e6, e1, e3] at ys
  have f2 : ∀ M : End ℂ V, ((ipF (ι := ι) D.ip) w0 (tX M w0)).re = (D.ip v (M v)).re := fun M => by
    rw [re_fockInner_tX, Finset.sum_eq_single J (fun S _ h => by simp [hw0, h]) (by simp)]; simp [hw0]
  have f3 : ∀ a b, ((ipF (ι := ι) D.ip) (tX (D.E b a) w0) (pc a (pa b w0))).re = if a = b ∧ a ∈ J then ν a * nrm D.ip v else 0 := by
    intro a b
    rw [fockInner_apply, Finset.sum_eq_single J (fun S _ h => by simp [hw0, h]) (by simp)]
    have hJ : pc a (pa b w0) J = (eps ℂ a * (eps ℂ b)ᵀ) J J • v := by
      rw [creation_annihilation_apply, Finset.sum_eq_single J (fun S _ h => by simp [hw0, h]) (by simp)]; simp [hw0]
    rw [hJ]
    by_cases hab : a = b
    · subst hab
      rw [eps_mul_transpose_apply, tX_apply₂, show w0 J = v by simp [hw0], hν a]
      by_cases ha : a ∈ J
      · simp only [ha, and_self, if_true, one_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
          Complex.conj_ofReal, Complex.re_ofReal_mul, nrm, true_and]
      · simp [ha]
    · have : (eps ℂ a * (eps ℂ b)ᵀ) J J = 0 := by
        by_contra h0
        obtain ⟨h1, h2, h3⟩ := F_supp (Ne.symm hab) h0
        exact h2 (h3 ▸ Finset.mem_insert_self b _)
      simp [this, hab]
  have f5 : (∑ a, ∑ b, if sg a = sg b then nrm (ipF (ι := ι) D.ip) (pc a (pa b w0)) else 0) ≤ N ^ 2 * nrm D.ip v := by
    have : nrm (ipF (ι := ι) D.ip) w0 = nrm D.ip v := by
      rw [nrm_F, Finset.sum_eq_single J (fun S _ h => by simp [hw0, h, nrm]) (by simp)]; simp [hw0]
    rw [← this]
    exact sum_le_sq fun a b => by split_ifs; exact f_nrm D.pd a b w0; exact nrm_nonneg pdW _
  have f4 : (∑ a, ∑ b, if sg a = sg b then (if a = b ∧ a ∈ J then ν a * nrm D.ip v else 0) else 0) =
      (∑ a ∈ J, ν a) * nrm D.ip v := by
    rw [Finset.sum_mul]
    have : ∀ a, (∑ b, if sg a = sg b then (if a = b ∧ a ∈ J then ν a * nrm D.ip v else 0) else 0) =
        if a ∈ J then ν a * nrm D.ip v else 0 := fun a => by
      rw [Finset.sum_eq_single a (fun b _ h => by simp [Ne.symm h]) (by simp)]; simp
    simp only [this, Finset.sum_ite_mem, Finset.univ_inter]
  have hw := re_inner_compactCasimir (ipF (ι := ι) D.ip) sg (Ep D.E) w0
  have g0 : ∀ a b, (if sg a = sg b then ((ipF (ι := ι) D.ip) w0 (Ep D.E a b (Ep D.E b a w0))).re else 0) =
      (if sg a = sg b then ((ipF (ι := ι) D.ip) w0 (tX (D.E a b * D.E b a) w0)).re else 0) -
      2 * (if sg a = sg b then (if a = b ∧ a ∈ J then ν a * nrm D.ip v else 0) else 0) +
      (if sg a = sg b then nrm (ipF (ι := ι) D.ip) (pc a (pa b w0)) else 0) := fun a b => by
    by_cases h : sg a = sg b
    · rw [if_pos h, if_pos h, if_pos h, if_pos h, exp_pair, f3, if_pos h]; ring
    · simp [h]
  simp only [g0, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, f4] at hw
  have f6 : (∑ a, ∑ b, if sg a = sg b then ((ipF (ι := ι) D.ip) w0 (tX (D.E a b * D.E b a) w0)).re else 0) = ω * nrm D.ip v := by
    simp only [f2, End.mul_apply]
    rw [← re_inner_compactCasimir, hω, re_ip_self_smul D.pd]; simp
  rw [f6] at hw
  have nw : nrm (ipF (ι := ι) D.ip) w0 = nrm D.ip v := by
    rw [nrm_F, Finset.sum_eq_single J (fun S _ h => by simp [hw0, h, nrm]) (by simp)]; simp [hw0]
  have ht' : t ≤ ω - 2 * ∑ a ∈ J, ν a + N ^ 2 := by
    have h1 : t * nrm D.ip v ≤ (ω - 2 * ∑ a ∈ J, ν a + N ^ 2) * nrm D.ip v := by
      have := hle; rw [show ((ipF (ι := ι) D.ip) w0 w0).re = nrm (ipF (ι := ι) D.ip) w0 from rfl] at this
      rw [nw] at this
      have e : (ω - 2 * ∑ a ∈ J, ν a + N ^ 2) * nrm D.ip v =
          ω * nrm D.ip v - 2 * ((∑ a ∈ J, ν a) * nrm D.ip v) + N ^ 2 * nrm D.ip v := by ring
      linarith [hw, f5]
    exact le_of_mul_le_mul_right h1 nv
  have hc' : (UnitaryWhittaker.pp (lam - ind I) 2).re ≤ t + (UnitaryWhittaker.pp lam 2).re - ω + N ^ 2 := by
    have h1 : (UnitaryWhittaker.pp (lam - ind I) 2).re * nrm (ipF (ι := ι) D.ip) y ≤ (t + (UnitaryWhittaker.pp lam 2).re - ω + N ^ 2) * nrm (ipF (ι := ι) D.ip) y := by
      have e : (t + (UnitaryWhittaker.pp lam 2).re - ω + N ^ 2) * nrm (ipF (ι := ι) D.ip) y = t * nrm (ipF (ι := ι) D.ip) y +
          ((UnitaryWhittaker.pp lam 2).re * nrm (ipF (ι := ι) D.ip) y - ω * nrm (ipF (ι := ι) D.ip) y) + N ^ 2 * nrm (ipF (ι := ι) D.ip) y := by ring
      linarith [ys, e7, e8]
    exact le_of_mul_le_mul_right h1 ny
  rw [pp2_ind] at hc'
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.mul_re] at hc'
  norm_num at hc'
  have : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  rw [Complex.re_sum]
  linarith
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
open Module
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V] {sg : ι → Bool}
theorem exp_w0 (D : Dat sg V) {ω : ℝ} {v : V} {ν : ι → ℝ} (hν : Wt D.E ν v) (hω : Om sg D.E v = (ω : ℂ) • v)
    (J : Finset ι) : ((ipF (ι := ι) D.ip) (Pi.single J v) (Om sg (Ep D.E) (Pi.single J v))).re ≤
      (ω - 2 * ∑ a ∈ J, ν a + (Fintype.card ι : ℝ) ^ 2) * nrm D.ip v := by
  set N := (Fintype.card ι : ℝ)
  have pdW : LocalHarmonicAnalysis.PD (ipF (ι := ι) D.ip) := fockInner_posDef D.pd
  set w0 : FockSpace ι V := Pi.single J v with hw0
  have f2 : ∀ M : End ℂ V, ((ipF (ι := ι) D.ip) w0 (tX M w0)).re = (D.ip v (M v)).re := fun M => by
    rw [re_fockInner_tX, Finset.sum_eq_single J (fun S _ h => by simp [hw0, h]) (by simp)]; simp [hw0]
  have f3 : ∀ a b, ((ipF (ι := ι) D.ip) (tX (D.E b a) w0) (pc a (pa b w0))).re = if a = b ∧ a ∈ J then ν a * nrm D.ip v else 0 := by
    intro a b
    rw [fockInner_apply, Finset.sum_eq_single J (fun S _ h => by simp [hw0, h]) (by simp)]
    have hJ : pc a (pa b w0) J = (eps ℂ a * (eps ℂ b)ᵀ) J J • v := by
      rw [creation_annihilation_apply, Finset.sum_eq_single J (fun S _ h => by simp [hw0, h]) (by simp)]; simp [hw0]
    rw [hJ]
    by_cases hab : a = b
    · subst hab
      rw [eps_mul_transpose_apply, tX_apply₂, show w0 J = v by simp [hw0], hν a]
      by_cases ha : a ∈ J
      · simp only [ha, and_self, if_true, one_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
          Complex.conj_ofReal, Complex.re_ofReal_mul, nrm, true_and]
      · simp [ha]
    · have : (eps ℂ a * (eps ℂ b)ᵀ) J J = 0 := by
        by_contra h0
        obtain ⟨h1, h2, h3⟩ := F_supp (Ne.symm hab) h0
        exact h2 (h3 ▸ Finset.mem_insert_self b _)
      simp [this, hab]
  have f5 : (∑ a, ∑ b, if sg a = sg b then nrm (ipF (ι := ι) D.ip) (pc a (pa b w0)) else 0) ≤ N ^ 2 * nrm D.ip v := by
    have : nrm (ipF (ι := ι) D.ip) w0 = nrm D.ip v := by
      rw [nrm_F, Finset.sum_eq_single J (fun S _ h => by simp [hw0, h, nrm]) (by simp)]; simp [hw0]
    rw [← this]
    exact sum_le_sq fun a b => by split_ifs; exact f_nrm D.pd a b w0; exact nrm_nonneg pdW _
  have f4 : (∑ a, ∑ b, if sg a = sg b then (if a = b ∧ a ∈ J then ν a * nrm D.ip v else 0) else 0) =
      (∑ a ∈ J, ν a) * nrm D.ip v := by
    rw [Finset.sum_mul]
    have : ∀ a, (∑ b, if sg a = sg b then (if a = b ∧ a ∈ J then ν a * nrm D.ip v else 0) else 0) =
        if a ∈ J then ν a * nrm D.ip v else 0 := fun a => by
      rw [Finset.sum_eq_single a (fun b _ h => by simp [Ne.symm h]) (by simp)]; simp
    simp only [this, Finset.sum_ite_mem, Finset.univ_inter]
  have hw := re_inner_compactCasimir (ipF (ι := ι) D.ip) sg (Ep D.E) w0
  have g0 : ∀ a b, (if sg a = sg b then ((ipF (ι := ι) D.ip) w0 (Ep D.E a b (Ep D.E b a w0))).re else 0) =
      (if sg a = sg b then ((ipF (ι := ι) D.ip) w0 (tX (D.E a b * D.E b a) w0)).re else 0) -
      2 * (if sg a = sg b then (if a = b ∧ a ∈ J then ν a * nrm D.ip v else 0) else 0) +
      (if sg a = sg b then nrm (ipF (ι := ι) D.ip) (pc a (pa b w0)) else 0) := fun a b => by
    by_cases h : sg a = sg b
    · rw [if_pos h, if_pos h, if_pos h, if_pos h, exp_pair, f3, if_pos h]; ring
    · simp [h]
  simp only [g0, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, f4] at hw
  have f6 : (∑ a, ∑ b, if sg a = sg b then ((ipF (ι := ι) D.ip) w0 (tX (D.E a b * D.E b a) w0)).re else 0) = ω * nrm D.ip v := by
    simp only [f2, End.mul_apply]
    rw [← re_inner_compactCasimir, hω, re_ip_self_smul D.pd]; simp
  rw [f6] at hw
  have nw : nrm (ipF (ι := ι) D.ip) w0 = nrm D.ip v := by
    rw [nrm_F, Finset.sum_eq_single J (fun S _ h => by simp [hw0, h, nrm]) (by simp)]; simp [hw0]
  have e : (ω - 2 * ∑ a ∈ J, ν a + N ^ 2) * nrm D.ip v =
      ω * nrm D.ip v - 2 * ((∑ a ∈ J, ν a) * nrm D.ip v) + N ^ 2 * nrm D.ip v := by ring
  linarith [hw, f5]
end UnitaryBaseChange.UnitaryModuleCohomology
end
end
