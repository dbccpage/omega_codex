import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.SectionGrowth
import Gln.ForMathlib.Compatibility.Lemmas

noncomputable section
open Filter Topology Set Metric

namespace ArtinSoluble.Z.K.DolbeaultComparison

open Matrix

variable {J : Type} [Fintype J] [DecidableEq J] {Q : (J → ℂ) → ℂ} {f : SmoothFunctionRing (J → ℂ)}

inductive Poly : ((J → ℂ) → ℂ) → Prop
  | one : Poly 1
  | add {Q Q'} : Poly Q → Poly Q' → Poly (Q + Q')
  | smul (c : ℂ) {Q} : Poly Q → Poly (c • Q)
  | mul (v) {Q} : Poly Q → Poly fun u => u ⬝ᵥ v * Q u

theorem Poly.zero : Poly (0 : (J → ℂ) → ℂ) := by simpa using (Poly.one (J := J)).smul 0

def holomorphicDerivLinearMap : (J → ℂ) →ₗ[ℂ] Module.End ℂ (SmoothFunctionRing (J → ℂ)) where
  toFun := dz
  map_add' _ _ := by ext; simp [wd_apply, partialDeriv_apply₂]; ring
  map_smul' c v := by
    ext f z
    change _ = c * dz v f z
    rw [← c.re_add_im]
    generalize c.re = a; generalize c.im = b
    simp [wd_apply, partialDeriv_apply₂, add_smul, mul_smul, smul_comm Complex.I (_ : ℝ), smul_smul Complex.I]
    linear_combination 2⁻¹ * b * fderiv ℝ f z (Complex.I • v) * Complex.I_sq

open scoped IsMulCommutative in
variable (J) in
theorem exists_op : ∃ op : ((J → ℂ) → ℂ) →ₗ[ℂ] Module.End ℂ (SmoothFunctionRing (J → ℂ)), op 1 = 1 ∧
    ∀ v Q, Poly Q → op (fun u => u ⬝ᵥ v * Q u) = dz v * op Q := by
  obtain ⟨T, hT⟩ : ∃ T : MvPolynomial J ℂ →ₐ[ℂ] Module.End ℂ (SmoothFunctionRing (J → ℂ)), ∀ j, T (.X j) = holomorphicDerivLinearMap (Pi.single j 1) := by
    have := CompatibilityTheory.Algebra.isMulCommutative_adjoin ℂ (s := range (dz (V := J → ℂ))) (by
      rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩; exact LinearMap.ext (wd_comm v w))
    exact ⟨(Algebra.adjoin ℂ (range (dz (V := J → ℂ)))).val.comp (MvPolynomial.aeval fun j => ⟨_, Algebra.subset_adjoin ⟨Pi.single j 1, rfl⟩⟩),
      fun j => by simp [holomorphicDerivLinearMap]⟩
  let E : MvPolynomial J ℂ →ₐ[ℂ] (J → ℂ) → ℂ := AlgHom.pi MvPolynomial.aeval
  obtain ⟨G, hG⟩ := E.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun _ _ h => MvPolynomial.funext (congrFun h))
  replace hG : ∀ q, G (E q) = q := LinearMap.congr_fun hG
  have m : ∀ v q, (fun u => u ⬝ᵥ v * E q u) = E ((∑ j, v j • .X j) * q) := fun v q => by ext; simp [E, dotProduct, mul_comm]
  refine ⟨T.toLinearMap ∘ₗ G, by simpa using congrArg T (hG 1), fun v Q h => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, E q = Q := by
    induction h with
    | one => exact E.range.one_mem
    | add _ _ a b => exact E.range.add_mem a b
    | smul c _ a => exact E.range.smul_mem a c
    | mul v _ a => obtain ⟨q, rfl⟩ := a; exact ⟨_, (m v q).symm⟩
  rw [m, LinearMap.comp_apply, hG, show dz v = holomorphicDerivLinearMap v from rfl]
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp [hG, hT]

def op : ((J → ℂ) → ℂ) →ₗ[ℂ] Module.End ℂ (SmoothFunctionRing (J → ℂ)) := (exists_op J).choose

@[simp] theorem op_one : op (J := J) 1 = 1 := (exists_op J).choose_spec.1
theorem Poly.op_mul (h : Poly Q) (v) : op (fun u => u ⬝ᵥ v * Q u) = dz v * op Q := (exists_op J).choose_spec.2 v Q h

theorem Poly.ops (h : Poly Q) : op Q ∈ ops _ := by
  induction h with
  | one => simp
  | add _ _ a b => simpa using add_mem a b
  | smul c _ a => simpa using Subalgebra.smul_mem _ a c
  | mul v h a => rw [h.op_mul]; exact mul_mem (wd_ops _ _) a

theorem Poly.mem (h : Poly Q) {T : Type} {S : Submodule ℂ (T → SmoothFunctionRing (J → ℂ))} (hS : ∀ v, ∀ f ∈ S, (fun t => dz v (f t)) ∈ S) {f} (hf : f ∈ S) :
    (fun t => op Q (f t)) ∈ S := by
  induction h with
  | one => simpa
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | smul c _ a => rw [_root_.map_smul]; exact S.smul_mem c a
  | mul v h a => rw [h.op_mul]; exact hS v _ a

theorem Poly.van (h : Poly Q) {O} (hO : IsOpen O) (hf : f ∈ van O) : op Q f ∈ van O :=
  h.mem (S := (DolbeaultComparison.van O).comap (LinearMap.proj ())) (f := fun _ => f) (fun v _ => wd_van hO v _) hf

theorem Poly.lin (h : Poly Q) (A : Matrix J J ℂ) (B : (J → ℂ) →L[ℂ] J → ℂ) (e : ∀ v, B (A *ᵥ v) = v) :
    Poly (fun u => Q (u ᵥ* A)) ∧ op (fun u => Q (u ᵥ* A)) (lin B f) = lin B (op Q f) := by
  induction h with
  | one => exact ⟨.one, by simp [← Pi.one_def]⟩
  | add _ _ a b => exact ⟨a.1.add b.1, by simp only [Pi.add_apply]; rw [← Pi.add_def]; simp [a.2, b.2]⟩
  | smul c _ a => exact ⟨a.1.smul c, by simp only [Pi.smul_apply]; rw [← Pi.smul_def]; simp [a.2]⟩
  | mul v h a =>
    simp only [← dotProduct_mulVec]
    exact ⟨a.1.mul _, by simp [a.1.op_mul, h.op_mul, a.2, wd_lin, e]⟩

@[elab_as_elim] theorem multi_ind {P : (J → ℕ) → Prop} (zero : P 0) (succ : ∀ m j, P m → P (m + Pi.single j 1)) (m) : P m := by
  induction m using WellFoundedLT.induction with | _ m ih
  obtain rfl | ⟨j, hj⟩ := (eq_or_ne m 0).imp_right Function.ne_iff.1
  · exact zero
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one_of_ne_zero hj
  convert succ _ j (ih (Function.update m j n) (by simp [e]))
  ext i; by_cases h : i = j <;> simp [h, e]

def mon (m : J → ℕ) (u : J → ℂ) : ℂ := ∏ j, u j ^ m j

@[simp] theorem mon_zero : mon (J := J) 0 = 1 := by ext; simp [mon]

theorem mon_succ (m) (j : J) : mon (m + Pi.single j 1) = fun u => u ⬝ᵥ Pi.single j 1 * mon m u := by
  ext; simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]; simp [Pi.single_apply, mul_comm]

theorem poly_mon (m : J → ℕ) : Poly (mon m) := by
  induction m using multi_ind with
  | zero => rw [mon_zero]; exact .one
  | succ m j h => rw [mon_succ]; exact h.mul _

end ArtinSoluble.Z.K.DolbeaultComparison
