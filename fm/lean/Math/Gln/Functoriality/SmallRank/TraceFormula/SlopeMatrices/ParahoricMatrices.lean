import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.UltrametricLinearAlgebra
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
section
open scoped NumberField Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

def Par (g : GLw w (n + 1)) : Prop := IsIntegralLocalMatrix₂ g.val ∧ IsIntegralLocalMatrix₂ (g⁻¹).val ∧ ∀ i, i ≠ 0 → Valued.v (g.val i 0) < 1

theorem par_00 {g : GLw w (n + 1)} (h : Par g) : Valued.v (g.val 0 0) = 1 := by
  have e : ((g⁻¹).val * g.val) 0 0 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq]
  rw [mul_apply, Fin.sum_univ_succ] at e
  have hs : Valued.v (∑ i : Fin n, (g⁻¹).val 0 i.succ * g.val i.succ 0) < 1 :=
    Valuation.map_sum_lt _ one_ne_zero fun i _ => by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (h.2.1 _ _)) (h.2.2 _ (Fin.succ_ne_zero i))
  have h1 : Valued.v ((g⁻¹).val 0 0 * g.val 0 0) = 1 := by
    rw [eq_sub_of_add_eq e, Valuation.map_sub_eq_of_lt_left _ (by rw [map_one]; exact hs), map_one]
  rw [map_mul] at h1
  exact le_antisymm (h.1 0 0) (by
    by_contra hc; rw [not_le] at hc
    have := mul_lt_one_of_nonneg_of_lt_one_right (h.2.1 0 0) zero_le hc
    rw [h1] at this; exact lt_irrefl _ this)

theorem par_one : Par (1 : GLw w (n + 1)) :=
  ⟨by simpa using UnitarySimilitudeShimura.B1.isIntegralLocalMatrix_one, by simpa using UnitarySimilitudeShimura.B1.isIntegralLocalMatrix_one, fun i hi => by simp [one_apply_ne hi]⟩

theorem par_mul {a b : GLw w (n + 1)} (ha : Par a) (hb : Par b) : Par (a * b) := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [Units.val_mul]; exact UnitarySimilitudeShimura.B1.isIntegralLocalMatrix_mul ha.1 hb.1
  · rw [_root_.mul_inv_rev, Units.val_mul]; exact UnitarySimilitudeShimura.B1.isIntegralLocalMatrix_mul hb.2.1 ha.2.1
  rw [Units.val_mul, mul_apply, Fin.sum_univ_succ]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hb.1 _ _)) (ha.2.2 i hi)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (ha.1 _ _)) (hb.2.2 _ (Fin.succ_ne_zero j))

theorem par_inv {a : GLw w (n + 1)} (ha : Par a) : Par a⁻¹ := by
  refine ⟨ha.2.1, by rw [inv_inv]; exact ha.1, fun i hi => ?_⟩
  have e : ((a⁻¹).val * a.val) i 0 = 0 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_ne hi]
  rw [mul_apply, Fin.sum_univ_succ, add_eq_zero_iff_eq_neg] at e
  have h00 := par_00 ha
  have hs : Valued.v (-∑ j : Fin n, (a⁻¹).val i j.succ * a.val j.succ 0) < 1 := by
    rw [Valuation.map_neg]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (ha.2.1 _ _)) (ha.2.2 _ (Fin.succ_ne_zero j))
  rw [← e, map_mul, h00, mul_one] at hs
  exact hs
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
end
end
section
open scoped Classical TensorProduct
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {X : Type} [AddCommGroup X] [Module ℂ X] {N : ℕ}
def KroneckerMap₂ (B : Matrix (Fin N) (Fin N) ℂ) (A : X →ₗ[ℂ] X) : (Fin N → X) →ₗ[ℂ] (Fin N → X) :=
  LinearMap.pi fun a => A ∘ₗ ∑ i, B a i • LinearMap.proj i
theorem kroneckerMap_apply₂ (B : Matrix (Fin N) (Fin N) ℂ) (A : X →ₗ[ℂ] X) (y : Fin N → X) (a : Fin N) :
    KroneckerMap₂ B A y a = A (∑ i, B a i • y i) := by
  simp [KroneckerMap₂]
theorem Tk_Tk_eq_Tk_mul_comp (B B' : Matrix (Fin N) (Fin N) ℂ) (A A' : X →ₗ[ℂ] X) (y : Fin N → X) :
    KroneckerMap₂ B A (KroneckerMap₂ B' A' y) = KroneckerMap₂ (B * B') (A ∘ₗ A') y := by
  funext a
  simp only [kroneckerMap_apply₂, LinearMap.comp_apply, map_sum, map_smul, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
theorem Tk_one_id (y : Fin N → X) : KroneckerMap₂ 1 (LinearMap.id) y = y := by
  funext a
  simp [kroneckerMap_apply₂, Matrix.one_apply]
theorem Tk_one_apply (A : X →ₗ[ℂ] X) (y : Fin N → X) (i : Fin N) : KroneckerMap₂ 1 A y i = A (y i) := by
  rw [kroneckerMap_apply₂]; simp [Matrix.one_apply]
theorem trace_kroneckerMap [FiniteDimensional ℂ X] (B : Matrix (Fin N) (Fin N) ℂ) (A : X →ₗ[ℂ] X) :
    LinearMap.trace ℂ (Fin N → X) (KroneckerMap₂ B A) = B.trace * LinearMap.trace ℂ X A := by
  let e : X ⊗[ℂ] (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → X) := TensorProduct.piScalarRight ℂ ℂ X (Fin N)
  have he : ∀ (x : X) (c : Fin N → ℂ) (i : Fin N), e (x ⊗ₜ c) i = c i • x := fun x c i => by
    simp [e, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  have h : KroneckerMap₂ B A = e.conj (TensorProduct.map A (Matrix.toLin' B)) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨t, rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x c =>
      funext a
      rw [TensorProduct.map_tmul, he, kroneckerMap_apply₂]
      simp only [he, smul_smul, map_sum, map_smul, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [h, LinearMap.trace_conj', LinearMap.trace_tensorProduct', Matrix.trace_toLin'_eq, mul_comm]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem LA (Xs W : Submodule ℂ V) [FiniteDimensional ℂ Xs] (U a s : Module.End ℂ V) (f : Fin N → Module.End ℂ V)
    (M : Matrix (Fin N) (Fin N) ℂ) (σ : Fin N → ℂ) (hW : W = ⨆ i, Xs.map (f i))
    (hU : ∀ i, ∀ x ∈ Xs, U (f i x) = ∑ b, M b i • f b x)
    (hs : ∀ i, ∀ x ∈ Xs, s (f i x) = σ i • x)
    (haX : ∀ x ∈ Xs, a x ∈ Xs) (haf : ∀ i, ∀ x ∈ Xs, a (f i x) = f i (a x))
    (hc : ∀ v : Fin N → ℂ, (∀ k : ℕ, ∑ l, σ l * ((M ^ k) *ᵥ v) l = 0) → v = 0)
    (hM : IsUnit M) (r : ℕ) :
    trOn (⨅ k : ℕ, W.map (U ^ k)) (a * U ^ r) = (M ^ r).trace * trOn Xs a := by
  let Φ : (Fin N → Xs) →ₗ[ℂ] V := ∑ i, (f i) ∘ₗ Xs.subtype ∘ₗ LinearMap.proj i
  have hΦ : ∀ y, Φ y = ∑ i, f i (y i) := fun y => by
    simp [Φ, LinearMap.sum_apply]
  let aX : Xs →ₗ[ℂ] Xs := a.restrict haX
  have hUΦ : ∀ y, U (Φ y) = Φ (KroneckerMap₂ M LinearMap.id y) := fun y => by
    rw [hΦ, hΦ, map_sum]
    calc ∑ i, U (f i (y i)) = ∑ i, ∑ b, M b i • f b (y i) := Finset.sum_congr rfl fun i _ => hU i _ (y i).2
      _ = ∑ b, ∑ i, M b i • f b (y i) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ => by
        rw [kroneckerMap_apply₂, LinearMap.id_apply, AddSubmonoidClass.coe_finsetSum, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul, map_smul]
  have hUk : ∀ (k : ℕ) y, (U ^ k) (Φ y) = Φ (KroneckerMap₂ (M ^ k) LinearMap.id y) := fun k => by
    induction k with
    | zero => intro y; rw [pow_zero, pow_zero, Tk_one_id]; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, hUΦ, Tk_Tk_eq_Tk_mul_comp, pow_succ']
      rfl
  have haΦ : ∀ y, a (Φ y) = Φ (KroneckerMap₂ 1 aX y) := fun y => by
    rw [hΦ, hΦ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [haf i _ (y i).2, Tk_one_apply]
    rfl
  have hsΦ : ∀ y, s (Φ y) = ∑ i, σ i • (y i : V) := fun y => by
    rw [hΦ, map_sum]
    exact Finset.sum_congr rfl fun i _ => hs i _ (y i).2
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun y hy => ?_
    have h1 : ∀ k : ℕ, ∑ b, σ b • (KroneckerMap₂ (M ^ k) LinearMap.id y b) = (0 : Xs) := fun k => by
      have e1 := hsΦ (KroneckerMap₂ (M ^ k) LinearMap.id y)
      rw [← hUk, hy, map_zero, map_zero] at e1
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      exact e1.symm
    have h2 : ∀ ξ : Module.Dual ℂ Xs, ∀ i, ξ (y i) = 0 := fun ξ => by
      have := hc (fun i => ξ (y i)) fun k => by
        have e2 := congrArg ξ (h1 k)
        rw [map_sum, map_zero] at e2
        rw [← e2]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, kroneckerMap_apply₂, LinearMap.id_apply, map_sum, smul_eq_mul]
        congr 1
        simp [Matrix.mulVec, dotProduct]
      exact fun i => congrFun this i
    funext i
    exact (Module.forall_dual_apply_eq_zero_iff ℂ (y i)).1 fun ξ => h2 ξ i
  have hWr : W = LinearMap.range Φ := by
    rw [hW]
    refine le_antisymm (iSup_le fun i => ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨Pi.single i ⟨x, hx⟩, ?_⟩
      rw [hΦ, Finset.sum_eq_single i (fun b _ e => by simp [e]) (by simp)]
      simp
    · rintro _ ⟨y, rfl⟩
      rw [hΦ]
      exact Submodule.sum_mem _ fun i _ =>
        (le_iSup (fun i => Xs.map (f i)) i) (Submodule.mem_map_of_mem (y i).2)
  subst hWr
  obtain ⟨u, rfl⟩ := hM
  have hY : (⨅ k : ℕ, (LinearMap.range Φ).map (U ^ k)) = LinearMap.range Φ := by
    have : ∀ k : ℕ, (LinearMap.range Φ).map (U ^ k) = LinearMap.range Φ := fun k => by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨_, (hUk k y).symm⟩
      · rintro _ ⟨y, rfl⟩
        refine ⟨_, ⟨KroneckerMap₂ ((u⁻¹).val ^ k) LinearMap.id y, rfl⟩, ?_⟩
        show (U ^ k) (Φ _) = _
        rw [hUk, Tk_Tk_eq_Tk_mul_comp]
        have : (u.val ^ k * (u⁻¹).val ^ k) = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
        rw [this]
        exact congrArg Φ (Tk_one_id y)
    simp_rw [this]
    exact iInf_const
  rw [hY]
  have hT : ∀ y, (a * U ^ r) (Φ y) = Φ (KroneckerMap₂ (u.val ^ r) aX y) := fun y => by
    rw [Module.End.mul_apply, hUk, haΦ, Tk_Tk_eq_Tk_mul_comp, one_mul]
    rfl
  have hst : ∀ x ∈ LinearMap.range Φ, (a * U ^ r) x ∈ LinearMap.range Φ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, (hT y).symm⟩
  let e := LinearEquiv.ofInjective Φ hinj
  have hconj : (a * U ^ r).restrict hst = e.conj (KroneckerMap₂ (u.val ^ r) aX) := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨y, rfl⟩ := e.surjective z
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact Subtype.ext (hT y)
  have h2 : trOn Xs a = LinearMap.trace ℂ Xs aX := dif_pos haX
  rw [h2, trOn, dif_pos hst, hconj, LinearMap.trace_conj', trace_kroneckerMap]
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
abbrev tri (n : ℕ) : ℕ := n * (n - 1) / 2
theorem tri_succ (n : ℕ) : tri (n + 1) = tri n + n := by
  simp only [tri]; exact Nat.triangle_succ n
theorem tri_add (m i : ℕ) : tri (m + i) = tri m + tri i + m * i := by
  induction i with
  | zero => simp [tri]
  | succ i ih => rw [← add_assoc, tri_succ, ih, tri_succ]; ring
theorem tri_id {N i : ℕ} (hi : i ≤ N) (h1 : 1 ≤ N) : tri (N - i) + (N - 1) * i = tri N + tri i := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + i := ⟨N - i, by omega⟩
  have h2 : 2 * tri i = i * (i - 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self i)
  rw [Nat.add_sub_cancel, tri_add]
  have h3 : (m + i - 1) * i = m * i + i * (i - 1) := by
    cases i with
    | zero => simp
    | succ j =>
      rw [show m + (j + 1) - 1 = m + j by omega, show j + 1 - 1 = j by omega]; ring
  rw [h3, ← h2]; ring
variable {N : ℕ} [NeZero N] {q : ℂ} {t : ℕ → ℂ} {α : Fin N → ℂ}
def HeckePolynomialSum (N : ℕ) (q : ℂ) (t : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1), (-1) ^ j * q ^ (j * (j - 1) / 2) * t j * z ^ (N - j)
theorem hpoly_eval (Q : ℕ) (z : ℂ) : (hpoly N Q t).eval z = HeckePolynomialSum N Q t z := by
  simp [hpoly, HeckePolynomialSum, eval_finsetSum, eval_monomial]
def ta (N : ℕ) (t : ℕ → ℂ) (i : ℕ) : ℂ := t (N - i) / t N
def ReversedHeckePolynomialSum (N : ℕ) (q : ℂ) (t : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (N + 1), (-1) ^ i * q ^ tri i * ta N t i * z ^ i
theorem Ea_eq_mul_Xi (ht : t N ≠ 0) (z : ℂ) :
    HeckePolynomialSum N q t (q ^ (N - 1) * z) = (-1) ^ N * q ^ tri N * t N * ReversedHeckePolynomialSum N q t z := by
  have h1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  rw [HeckePolynomialSum, ← Finset.sum_range_reflect, ReversedHeckePolynomialSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := by have := Finset.mem_range.1 hi; omega
  have e1 : N + 1 - 1 - i = N - i := by omega
  rw [e1, show N - (N - i) = i by omega, mul_pow, ← pow_mul]
  have e2 : (-1 : ℂ) ^ (N - i) = (-1) ^ N * (-1) ^ i := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + i := ⟨N - i, by omega⟩
    rw [Nat.add_sub_cancel, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  have e3 : q ^ tri (N - i) * q ^ ((N - 1) * i) = q ^ tri N * q ^ tri i := by
    rw [← pow_add, ← pow_add, tri_id hi' h1]
  have e4 : t (N - i) = t N * ta N t i := by
    rw [ta, mul_div_cancel₀ _ ht]
  rw [e2, e4]
  have e5 : q ^ ((N - i) * (N - i - 1) / 2) = q ^ tri (N - i) := rfl
  rw [e5]
  linear_combination ((-1) ^ N * (-1) ^ i * (t N * ta N t i) * z ^ i) * e3
def Mx (N : ℕ) (q : ℂ) (t : ℕ → ℂ) : Matrix (Fin N) (Fin N) ℂ := fun a b =>
  (if a.val = 0 then q ^ b.val * ta N t (b.val + 1) else 0) - if a.val = b.val + 1 then q ^ b.val else 0
def sg (N : ℕ) (q : ℂ) (t : ℕ → ℂ) (b : Fin N) : ℂ := (∑ j ∈ Finset.range (b.val + 1), q ^ j) * ta N t (b.val + 1)
theorem Mx_mulVec_apply_succ (u : Fin N → ℂ) {i : ℕ} (hi : i + 1 < N) :
    (Mx N q t *ᵥ u) ⟨i + 1, hi⟩ = - q ^ i * u ⟨i, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, Mx]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin N)]
  · simp
  · intro b _ hb
    have : ¬ i = b.val := fun e => hb (Fin.ext (by simp; omega))
    simp [this]
  · simp
theorem mulVec_apply_zero_eq_sum (u : Fin N → ℂ) : (Mx N q t *ᵥ u) 0 = ∑ b : Fin N, q ^ b.val * ta N t (b.val + 1) * u b := by
  simp only [Matrix.mulVec, dotProduct, Mx]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [if_pos (Fin.val_eq_zero_iff.2 rfl), if_neg (by rw [Fin.val_eq_zero_iff.2 rfl]; omega), sub_zero]
theorem eig_u {β : ℂ} (hβ : β ≠ 0) {u : Fin N → ℂ} (hu : Mx N q t *ᵥ u = β • u) (i : ℕ) (hi : i < N) :
    u ⟨i, hi⟩ = (-1) ^ i * q ^ tri i * β⁻¹ ^ i * u 0 := by
  induction i with
  | zero =>
    simp [tri]
  | succ i ih =>
    have h1 := congrFun hu ⟨i + 1, hi⟩
    rw [Mx_mulVec_apply_succ u hi, ih (by omega), Pi.smul_apply, smul_eq_mul] at h1
    rw [tri_succ]
    calc u ⟨i + 1, hi⟩ = β⁻¹ * (β * u ⟨i + 1, hi⟩) := by field_simp
      _ = _ := by rw [← h1]; ring
theorem eig_zero (hq : q ≠ 0) (hτ : ta N t N ≠ 0) {u : Fin N → ℂ} (hu : Mx N q t *ᵥ u = 0) : u = 0 := by
  have h1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h2 : ∀ i (hi : i + 1 < N), u ⟨i, by omega⟩ = 0 := fun i hi => by
    have := congrFun hu ⟨i + 1, hi⟩
    rw [Mx_mulVec_apply_succ u hi, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 (pow_ne_zero _ hq))
  have h3 := congrFun hu 0
  rw [mulVec_apply_zero_eq_sum, Pi.zero_apply, Finset.sum_eq_single (⟨N - 1, by omega⟩ : Fin N)] at h3
  · have h4 : u ⟨N - 1, by omega⟩ = 0 := by
      have e : N - 1 + 1 = N := by omega
      simp only [e] at h3
      exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (pow_ne_zero _ hq) hτ)
    funext b
    by_cases e : b.val + 1 < N
    · exact h2 _ e
    · have : b = ⟨N - 1, by omega⟩ := Fin.ext (by have := b.2; simp; omega)
      rw [this]; exact h4
  · intro b _ hb
    have : b.val + 1 < N := by
      have := b.2
      by_contra c
      exact hb (Fin.ext (by simp; omega))
    rw [h2 _ this]; simp
  · simp
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {N : ℕ} [NeZero N] {Q : ℕ} {t : ℕ → ℂ} {α : Fin N → ℂ}
structure SlopeParameterHypotheses (N Q : ℕ) (t : ℕ → ℂ) (α : Fin N → ℂ) : Prop where
  q1 : 1 < Q
  hp : hpoly N Q t = ∏ i, (X - Polynomial.C (α i))
  ha : ∀ i j, α j ≠ (Q : ℂ) * α i
variable (d : SlopeParameterHypotheses N Q t α)
include d
theorem SlopeParameterHypotheses.q0 : (Q : ℂ) ≠ 0 := by have := d.q1; exact_mod_cast (by omega : Q ≠ 0)
theorem SlopeParameterHypotheses.qm : (Q : ℂ) - 1 ≠ 0 := by
  have := d.q1
  rw [sub_ne_zero]; exact_mod_cast (by omega : Q ≠ 1)
theorem SlopeParameterHypotheses.a0 (i : Fin N) : α i ≠ 0 := fun e => d.ha i i (by simp [e])
theorem SlopeParameterHypotheses.Eap (z : ℂ) : L2.HeckePolynomialSum N Q t z = ∏ i, (z - α i) := by
  rw [← hpoly_eval, d.hp, eval_prod]; simp
theorem SlopeParameterHypotheses.tN : t N ≠ 0 := by
  intro e
  have h := d.Eap 0
  rw [L2.HeckePolynomialSum, Finset.sum_eq_single N (fun j hj hn => by
    have : j < N := by have := Finset.mem_range.1 hj; omega
    rw [zero_pow (by omega), mul_zero]) (by simp)] at h
  rw [e] at h
  simp only [mul_zero, zero_mul] at h
  exact (Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (d.a0 i).symm) h.symm
theorem SlopeParameterHypotheses.t0 : t 0 = 1 := by
  have h : (hpoly N Q t).coeff N = (∏ i, (X - Polynomial.C (α i))).coeff N := by rw [d.hp]
  have h1 : (hpoly N Q t).coeff N = t 0 := by
    simp only [hpoly, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hn
      have := Finset.mem_range.1 hj
      have hN := NeZero.pos N
      rw [if_neg (by omega)]
    · simp
  have hm : (∏ i, (X - Polynomial.C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hd : (∏ i, (X - Polynomial.C (α i))).natDegree = N := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have h2 := hm.coeff_natDegree
  rw [hd] at h2
  rw [h1, h2] at h
  exact h
theorem SlopeParameterHypotheses.ta0 : ta N t 0 = 1 := by simp [ta, div_self d.tN]
theorem SlopeParameterHypotheses.taN : ta N t N ≠ 0 := by
  simp [ta, d.t0, d.tN]
def ShiftedHeckePolynomialSum (N : ℕ) (q : ℂ) (t : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ b : Fin N, (-1) ^ b.val * q ^ tri (b.val + 1) * ta N t (b.val + 1) * z ^ (b.val + 1)
theorem SlopeParameterHypotheses.Xi_D (z : ℂ) : ReversedHeckePolynomialSum N Q t z = 1 - ShiftedHeckePolynomialSum N Q t z := by
  rw [ReversedHeckePolynomialSum, Finset.sum_range_succ', ShiftedHeckePolynomialSum, Fin.sum_univ_eq_sum_range (fun b => (-1) ^ b * (Q : ℂ) ^ tri (b + 1) * ta N t (b + 1) * z ^ (b + 1)) N]
  simp only [d.ta0, pow_zero, tri, Nat.zero_mul, Nat.zero_div, mul_one]
  rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pow_succ (-1 : ℂ) b]; ring
theorem SlopeParameterHypotheses.eig {β : ℂ} {u : Fin N → ℂ} (hu0 : u ≠ 0) (hu : Mx N Q t *ᵥ u = β • u)
    (hs : ∑ b, sg N Q t b * u b = 0) : False := by
  have hq := d.q0
  have hβ : β ≠ 0 := fun e => hu0 (eig_zero hq d.taN (by rw [hu, e, zero_smul]))
  have hf : ∀ b : Fin N, u b = (-1) ^ b.val * (Q : ℂ) ^ tri b.val * β⁻¹ ^ b.val * u 0 := fun b => eig_u hβ hu _ b.2
  have h00 : u 0 ≠ 0 := fun e => hu0 (funext fun b => by rw [hf b, e, mul_zero]; rfl)
  set w := β⁻¹ with hw
  have hw0 : w ≠ 0 := inv_ne_zero hβ
  have D1 : ShiftedHeckePolynomialSum N Q t w = 1 := by
    have h := congrFun hu 0
    rw [mulVec_apply_zero_eq_sum, Pi.smul_apply, smul_eq_mul] at h
    have e : ShiftedHeckePolynomialSum N Q t w * u 0 = w * ∑ b : Fin N, (Q : ℂ) ^ b.val * ta N t (b.val + 1) * u b := by
      rw [ShiftedHeckePolynomialSum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hf b, tri_succ]; ring
    rw [h, hw, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul] at e
    exact mul_right_cancel₀ h00 (by rw [e, one_mul])
  have D2 : ShiftedHeckePolynomialSum N Q t (w / Q) = 1 := by
    have e : ((Q : ℂ) - 1) * w * ∑ b, sg N Q t b * u b = u 0 * Q * (ShiftedHeckePolynomialSum N Q t w - ShiftedHeckePolynomialSum N Q t (w / Q)) := by
      rw [ShiftedHeckePolynomialSum, ShiftedHeckePolynomialSum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have g := geom_sum_mul (Q : ℂ) (b.val + 1)
      have hP : (Q : ℂ) ^ (b.val + 1) ≠ 0 := pow_ne_zero _ hq
      have e2 : w ^ (b.val + 1) / (Q : ℂ) ^ (b.val + 1) * (Q : ℂ) ^ (b.val + 1) = w ^ (b.val + 1) := div_mul_cancel₀ _ hP
      rw [sg, hf b, tri_succ, div_pow]
      linear_combination ((-1) ^ b.val * (Q : ℂ) ^ tri b.val * ta N t (b.val + 1) * u 0 * w ^ (b.val + 1)) * g +
        ((-1) ^ b.val * (Q : ℂ) ^ tri b.val * ta N t (b.val + 1) * u 0) * e2
    rw [hs, mul_zero] at e
    have := (mul_eq_zero.1 e.symm).resolve_left (mul_ne_zero h00 hq)
    rw [sub_eq_zero.1 this] at D1
    exact D1
  have r1 : L2.HeckePolynomialSum N Q t ((Q : ℂ) ^ (N - 1) * w) = 0 := by
    rw [Ea_eq_mul_Xi d.tN, d.Xi_D, D1]; simp
  have r2 : L2.HeckePolynomialSum N Q t ((Q : ℂ) ^ (N - 1) * (w / Q)) = 0 := by
    rw [Ea_eq_mul_Xi d.tN, d.Xi_D, D2]; simp
  rw [d.Eap] at r1 r2
  obtain ⟨p, -, hp⟩ := Finset.prod_eq_zero_iff.1 r1
  obtain ⟨p', -, hp'⟩ := Finset.prod_eq_zero_iff.1 r2
  have e1 := sub_eq_zero.1 hp
  have e2 := sub_eq_zero.1 hp'
  refine d.ha p' p ?_
  rw [← e1, ← e2]
  field_simp
theorem SlopeParameterHypotheses.unit : IsUnit (Mx N Q t) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (Mx N Q t))).2 fun u hu => ?_
  exact eig_zero d.q0 d.taN hu
theorem SlopeParameterHypotheses.cyc (v : Fin N → ℂ) (h : ∀ k : ℕ, ∑ l, sg N Q t l * (((Mx N Q t) ^ k) *ᵥ v) l = 0) : v = 0 := by
  by_contra hv
  let Z : Submodule ℂ (Fin N → ℂ) :=
    { carrier := {u | ∀ k : ℕ, ∑ l, sg N Q t l * (((Mx N Q t) ^ k) *ᵥ u) l = 0}
      add_mem' := fun {a b} ha hb k => by
        simp only [Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, ha k, hb k, add_zero]
      zero_mem' := fun k => by simp
      smul_mem' := fun c u hu k => by
        have := hu k
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc _ = c * ∑ l, sg N Q t l * (((Mx N Q t) ^ k) *ᵥ u) l := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          _ = 0 := by rw [this, mul_zero] }
  have hst : ∀ u ∈ Z, Matrix.toLin' (Mx N Q t) u ∈ Z := fun u hu k => by
    have := hu (k + 1)
    rwa [pow_succ, ← Matrix.mulVec_mulVec] at this
  have : Nontrivial Z := ⟨⟨⟨v, h⟩, 0, fun e => hv (congrArg Subtype.val e)⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' (Mx N Q t)).restrict hst)
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  have h1 := hu.apply_eq_smul
  have h2 : Mx N Q t *ᵥ u.1 = μ • u.1 := congrArg Subtype.val h1
  refine d.eig (fun e => hu.2 (Subtype.ext e)) h2 ?_
  have := u.2 0
  simpa using this
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {N : ℕ} [NeZero N] {Q : ℕ} {t : ℕ → ℂ} {α : Fin N → ℂ}
def AlternatingPartialPolynomial (N : ℕ) (q : ℂ) (t : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.C ((-1) ^ i * q ^ tri i * ta N t i) * X ^ (n - i)
theorem Gp_succ_eq_X_mul_add_C (q : ℂ) (n : ℕ) : AlternatingPartialPolynomial N q t (n + 1) =
    X * AlternatingPartialPolynomial N q t n + Polynomial.C ((-1) ^ (n + 1) * q ^ tri (n + 1) * ta N t (n + 1)) := by
  rw [AlternatingPartialPolynomial, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, AlternatingPartialPolynomial, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have : n + 1 - i = (n - i) + 1 := by have := Finset.mem_range.1 hi; omega
  rw [this, pow_succ]; ring
theorem G_eval (q : ℂ) {z : ℂ} (hz : z ≠ 0) : (AlternatingPartialPolynomial N q t N).eval z = z ^ N * ReversedHeckePolynomialSum N q t z⁻¹ := by
  rw [AlternatingPartialPolynomial, eval_finsetSum, ReversedHeckePolynomialSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := by have := Finset.mem_range.1 hi; omega
  obtain ⟨m, rfl⟩ : ∃ m, N = m + i := ⟨N - i, by omega⟩
  rw [Nat.add_sub_cancel, eval_mul, eval_C, eval_pow, eval_X, pow_add, inv_pow]
  field_simp
def ee (q : ℂ) (n : ℕ) : ℂ := (-1) ^ n * (q ^ tri n)⁻¹
def pv (N : ℕ) (q : ℂ) (t : ℕ → ℂ) (n : ℕ) : ℂ[X] := Polynomial.C (ee q n) * AlternatingPartialPolynomial N q t n
theorem pv_succ_eq_C_sub_mul {q : ℂ} (hq : q ≠ 0) (n : ℕ) : pv N q t (n + 1) =
    Polynomial.C (ta N t (n + 1)) - Polynomial.C ((q ^ n)⁻¹) * X * pv N q t n := by
  have h1 : ee q (n + 1) * ((-1) ^ (n + 1) * q ^ tri (n + 1) * ta N t (n + 1)) = ta N t (n + 1) := by
    have : ((-1 : ℂ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
    have h3 : q ^ tri (n + 1) ≠ 0 := pow_ne_zero _ hq
    rw [ee]; field_simp
    linear_combination (ta N t (n + 1)) * this
  have h2 : ee q (n + 1) = -(q ^ n)⁻¹ * ee q n := by
    have e0 : q ^ (tri n + n) = q ^ tri n * q ^ n := pow_add _ _ _
    rw [ee, ee, tri_succ, e0, mul_inv, pow_succ (-1 : ℂ)]; ring
  rw [pv, Gp_succ_eq_X_mul_add_C, mul_add, ← Polynomial.C_mul, h1, pv, h2, Polynomial.C_mul, Polynomial.C_neg]
  ring
variable (d : SlopeParameterHypotheses N Q t α)
include d
theorem coeffValue_zero : pv N Q t 0 = 1 := by
  simp [pv, AlternatingPartialPolynomial, ee, tri, d.ta0]
theorem row (b : Fin N) : ((fun a : Fin N => pv N Q t a.val) ᵥ* charmatrix (Mx N Q t)) b =
    if b.val + 1 = N then - Polynomial.C ((Q : ℂ) ^ b.val) * pv N Q t N else 0 := by
  have hq := d.q0
  simp only [Matrix.vecMul, dotProduct, charmatrix_apply, mul_sub, Finset.sum_sub_distrib]
  have e1 : ∑ a : Fin N, pv N Q t a.val * (Matrix.diagonal (fun _ : Fin N => (X : ℂ[X]))) a b = pv N Q t b.val * X := by
    rw [Finset.sum_eq_single b (fun a _ e => by rw [Matrix.diagonal_apply_ne _ e, mul_zero]) (by simp)]
    rw [Matrix.diagonal_apply_eq]
  have e2 : ∑ a : Fin N, pv N Q t a.val * Polynomial.C (Mx N Q t a b) =
      Polynomial.C ((Q : ℂ) ^ b.val * ta N t (b.val + 1)) -
        if b.val + 1 < N then pv N Q t (b.val + 1) * Polynomial.C ((Q : ℂ) ^ b.val) else 0 := by
    have s1 : ∀ a : Fin N, pv N Q t a.val * Polynomial.C (Mx N Q t a b) =
        pv N Q t a.val * Polynomial.C (if a.val = 0 then (Q : ℂ) ^ b.val * ta N t (b.val + 1) else 0) -
          pv N Q t a.val * Polynomial.C (if a.val = b.val + 1 then (Q : ℂ) ^ b.val else 0) := fun a => by
      rw [Mx, Polynomial.C_sub, mul_sub]
    simp_rw [s1]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single 0 (fun a _ e => by
        rw [if_neg (fun h => e (Fin.val_eq_zero_iff.1 h)), Polynomial.C_0, mul_zero]) (by simp)]
      rw [if_pos (Fin.val_eq_zero_iff.2 rfl), Fin.val_eq_zero_iff.2 rfl, coeffValue_zero d, one_mul]
    · by_cases h : b.val + 1 < N
      · rw [if_pos h, Finset.sum_eq_single (⟨b.val + 1, h⟩ : Fin N) (fun a _ e => by
          rw [if_neg (fun h' => e (Fin.ext h')), Polynomial.C_0, mul_zero]) (by simp)]
        simp
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun a _ => ?_
        have : a.val ≠ b.val + 1 := fun e => h (by rw [← e]; exact a.2)
        rw [if_neg this, Polynomial.C_0, mul_zero]
  rw [e1, e2]
  have hb := b.2
  have e3 := pv_succ_eq_C_sub_mul (t := t) (N := N) hq b.val
  have e4 : Polynomial.C ((Q : ℂ) ^ b.val) * Polynomial.C (((Q : ℂ) ^ b.val)⁻¹) = 1 := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero _ hq), Polynomial.C_1]
  by_cases h : b.val + 1 < N
  · rw [if_pos h, if_neg (by omega), e3, Polynomial.C_mul]
    linear_combination (-(pv N Q t b.val) * X) * e4
  · have hN : b.val + 1 = N := by omega
    have e5 : pv N Q t N = pv N Q t (b.val + 1) := by rw [hN]
    rw [if_neg h, if_pos hN, e5, e3, Polynomial.C_mul]
    linear_combination (-(pv N Q t b.val) * X) * e4
theorem G_prod : AlternatingPartialPolynomial N Q t N = ∏ i, (X - Polynomial.C ((Q : ℂ) ^ (N - 1) / α i)) := by
  refine eq_of_infinite_eval_eq _ _ (((Set.finite_singleton (0 : ℂ)).infinite_compl).mono fun z hz => ?_)
  have hz0 : z ≠ 0 := hz
  show eval z _ = eval z _
  rw [G_eval _ hz0, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  have r := Ea_eq_mul_Xi (N := N) (q := Q) (t := t) d.tN z⁻¹
  rw [d.Eap] at r
  have c0 : (-1) ^ N * (Q : ℂ) ^ tri N * t N = ∏ i, (0 - α i) := by
    rw [← d.Eap, L2.HeckePolynomialSum, Finset.sum_eq_single N (fun j hj hn => by
      have : j < N := by have := Finset.mem_range.1 hj; omega
      rw [zero_pow (by omega), mul_zero]) (by simp)]
    simp
  have hc : ∏ i, (0 - α i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (d.a0 i).symm
  rw [c0] at r
  have f : ∀ i, (Q : ℂ) ^ (N - 1) * z⁻¹ - α i = (z - (Q : ℂ) ^ (N - 1) / α i) * (0 - α i) * z⁻¹ := fun i => by
    have := d.a0 i
    field_simp
    ring
  simp_rw [f] at r
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at r
  have r2 := mul_left_cancel₀ hc (show (∏ i, (0 - α i)) * ((∏ i, (z - (Q : ℂ) ^ (N - 1) / α i)) * z⁻¹ ^ N) =
    (∏ i, (0 - α i)) * ReversedHeckePolynomialSum N Q t z⁻¹ by rw [← r]; ring)
  rw [← r2, inv_pow]
  field_simp
theorem charpoly_eq_prod_pow_div : (Mx N Q t).charpoly = ∏ i, (X - Polynomial.C ((Q : ℂ) ^ (N - 1) / α i)) := by
  have hq := d.q0
  set cm := charmatrix (Mx N Q t) with hcm
  set p : Fin N → ℂ[X] := fun a => pv N Q t a.val with hp
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  set la : Fin N := ⟨N - 1, by omega⟩ with hla
  set L := - Polynomial.C ((Q : ℂ) ^ (N - 1)) * pv N Q t N with hL
  have h1 : p ᵥ* cm = Pi.single la L := by
    funext b
    rw [row d b, Pi.single_apply]
    by_cases e : b = la
    · subst e; simp [hla, hL]; omega
    · rw [if_neg e, if_neg fun c => e (Fin.ext (by simp [hla]; omega))]
  have h2 : (p ᵥ* cm) ᵥ* cm.adjugate = cm.det • p := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have h3 := congrFun h2 0
  rw [h1, Pi.smul_apply, smul_eq_mul] at h3
  have h4 : p 0 = 1 := by simp only [hp, Fin.val_eq_zero_iff.2 rfl]; exact coeffValue_zero d
  have h5 : (Pi.single la L ᵥ* cm.adjugate) 0 = L * cm.adjugate la 0 := by
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [h4, mul_one, h5] at h3
  have hdiv : (∏ i, (X - Polynomial.C ((Q : ℂ) ^ (N - 1) / α i))) ∣ (Mx N Q t).charpoly := by
    refine ⟨- Polynomial.C ((Q : ℂ) ^ (N - 1)) * Polynomial.C (ee Q N) * cm.adjugate la 0, ?_⟩
    rw [Matrix.charpoly, ← hcm, ← h3, hL, pv, G_prod d]; ring
  have hm : (∏ i, (X - Polynomial.C ((Q : ℂ) ^ (N - 1) / α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  refine eq_of_monic_of_dvd_of_natDegree_le hm (Matrix.charpoly_monic _) hdiv ?_
  rw [Matrix.charpoly_natDegree_eq_dim, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp
theorem tr_pow (r : ℕ) : ((Mx N Q t) ^ r).trace = ∑ i, ((Q : ℂ) ^ (N - 1) / α i) ^ r := by
  have h : (Mx N Q t).charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Finset.univ.val.map fun i => (Q : ℂ) ^ (N - 1) / α i) := by
    rw [charpoly_eq_prod_pow_div d, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]; rfl
  rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ h, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C,
    Multiset.map_map]
  rfl
end L2
end UnitarySimilitudeShimura
end
end
