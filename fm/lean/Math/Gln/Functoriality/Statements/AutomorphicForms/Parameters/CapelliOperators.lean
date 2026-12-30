import Gln.Functoriality.SmallRank.RealGroups.Capelli.Transport
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.WhittakerBounds
import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.EquivariantMaps
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.Main
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Eigenfunctional
section
open Matrix
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.CapelliOperators
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (lD hasDerivAt_lD_of_smoothG lD_eq_of_hasDerivAt smoothG_lieDerivative SmS lL lX)
open RamanujanSelberg (GLFin SquareMatrix₇ capelli elementaryLieDerivative capelliColumnDet SmoothAt)
open RamanujanSelberg.CapelliOperatorCalculus (SmoothFunctionEnd ElementaryMatrixOperator Q Q_ap Q_0 Q_th RightLieDerivative Rt_commutator Rt_real_smul th dd fr1 elementaryMatrixOperator_gl_relations capelliColumnDet_elementaryMatrixOperator_val)
open RamanujanSelberg.CapelliAlongHomomorphism (op op_eq elementaryLieDerivative_eq_lie_single cap_eq cap_one cap_R smooth_translate_of_smoothAt)
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem commute_cdet {A : Type} [Ring A] [Algebra ℂ A] (E : Fin n → Fin n → A) (B : A) (h : ∀ a b, B * E a b = E a b * B) (u : ℂ) :
    B * capelliColumnDet E u = capelliColumnDet E u * B := by
  simp only [capelliColumnDet, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
  refine Commute.add_right (h _ _) ?_
  split_ifs
  · exact (Algebra.commutes _ _).symm
  · exact Commute.zero_right _
theorem Q_comm (X : SquareMatrix₇ n 𝕜) (u : ℂ) : Q X * capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) u = capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) u * Q X := by
  have e : X = ∑ a, ∑ b, X a b • single a b (1 : 𝕜) := by
    simpa [smul_single] using matrix_eq_sum_single X
  rw [e]
  simp only [map_sum, Q_th, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  exact DedekindConjecture.WhittakerBoundedFamilies.central elementaryMatrixOperator_gl_relations u a b
theorem commutator_holomorphic_antiholomorphic_eq_zero {A : Type} [Ring A] [Algebra ℂ A] (a a' b b' c c' : A) (h1 : a * b - b * a = c)
    (h2 : a' * b - b * a' = c') (h3 : a * b' - b' * a = c') (h4 : a' * b' - b' * a' = -c) :
    ((2⁻¹ : ℂ) • (a + Complex.I • a')) * ((2⁻¹ : ℂ) • (b - Complex.I • b')) -
      ((2⁻¹ : ℂ) • (b - Complex.I • b')) * ((2⁻¹ : ℂ) • (a + Complex.I • a')) = 0 := by
  have k2 : (Complex.I • a') * b - b * (Complex.I • a') = Complex.I • c' := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h2]
  have k3 : a * (Complex.I • b') - (Complex.I • b') * a = Complex.I • c' := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h3]
  have k4 : (Complex.I • a') * (Complex.I • b') - (Complex.I • b') * (Complex.I • a') = c := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, ← smul_sub, h4]
    module
  generalize Complex.I • a' = p at *
  generalize Complex.I • b' = q at *
  generalize Complex.I • c' = r at *
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add]
  linear_combination (norm := module) (4⁻¹ : ℂ) • h1 + (4⁻¹ : ℂ) • k2 - (4⁻¹ : ℂ) • k3 - (4⁻¹ : ℂ) • k4
theorem Rt_mul_cdet_comm (X : SquareMatrix₇ n 𝕜) (u : ℂ) : RightLieDerivative X * capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) u = capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) u * RightLieDerivative X := by
  rcases eq_or_ne (RCLike.I : 𝕜) 0 with h | h
  · rw [← Q_0 h]; exact Q_comm X u
  · have hd : dd 𝕜 = 2⁻¹ := by rw [dd, fr1 h]; norm_num
    have hi := RCLike.I_mul_I_of_nonzero h
    have hB : ∀ Y : SquareMatrix₇ n 𝕜, (RightLieDerivative X - Q X) * Q Y = Q Y * (RightLieDerivative X - Q X) := fun Y => by
      have e : RightLieDerivative X - Q X = (2⁻¹ : ℂ) • (RightLieDerivative X + Complex.I • RightLieDerivative ((RCLike.I : 𝕜) • X)) := by
        rw [Q_ap, hd]; module
      rw [e, Q_ap Y, hd]
      refine sub_eq_zero.1 (commutator_holomorphic_antiholomorphic_eq_zero (A := SmoothFunctionEnd 𝕜 n) _ _ _ _ (RightLieDerivative (X * Y - Y * X)) (RightLieDerivative ((RCLike.I : 𝕜) • (X * Y - Y * X))) (Rt_commutator _ _) ?_ ?_ ?_)
      · rw [Rt_commutator, smul_mul_assoc, mul_smul_comm, ← smul_sub]
      · rw [Rt_commutator, smul_mul_assoc, mul_smul_comm, ← smul_sub]
      · have e : ((RCLike.I : 𝕜) • X) * ((RCLike.I : 𝕜) • Y) - ((RCLike.I : 𝕜) • Y) * ((RCLike.I : 𝕜) • X) =
            (-1 : ℝ) • (X * Y - Y * X) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hi, ← smul_sub]; simp
        rw [Rt_commutator, e, Rt_real_smul]
        simp only [Complex.ofReal_neg, Complex.ofReal_one]
        exact neg_one_smul ℂ (RightLieDerivative (X * Y - Y * X))
    have k := commute_cdet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) (RightLieDerivative X - Q X) (fun a b => hB _) u
    have e : RightLieDerivative X = (RightLieDerivative X - Q X) + Q X := by abel
    rw [e, add_mul, mul_add, k, Q_comm]
theorem cap_lie {f : GLFin n 𝕜 → ℂ} (hf : SmoothG f) (X : SquareMatrix₇ n 𝕜) (u : ℂ) :
    capelli (.id _) u (lD X f) = lD X (capelli (.id _) u f) := by
  let F : RamanujanSelberg.CapelliOperatorCalculus.Sm 𝕜 n := ⟨f, hf⟩
  have k := congrArg (fun P : SmoothFunctionEnd 𝕜 n => (P F).1) (Rt_mul_cdet_comm X u)
  simp only [Module.End.mul_apply] at k
  have a : (capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) u (RightLieDerivative X F)).1 = capelli (.id _) u (lD X f) := capelliColumnDet_elementaryMatrixOperator_val u (RightLieDerivative X F)
  have b : (RightLieDerivative X (capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) u F)).1 = lD X (capelli (.id _) u f) := by
    show lD X (capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) u F).1 = _
    rw [capelliColumnDet_elementaryMatrixOperator_val]
  rw [← a, ← b, k]
theorem capelli_id_rt {f : GLFin n 𝕜 → ℂ} (hf : SmoothG f) (κ : GLFin n 𝕜) (u : ℂ) :
    capelli (.id _) u (rt κ f) = rt κ (capelli (.id _) u f) := by
  obtain ⟨W, E, θ, hW, hE, elementaryMatrixOperator_gl_relations, hc, hrt, hcomm⟩ := RamanujanSelberg.capCalc 𝕜 n
  let R : W →ₗ[ℂ] W := { toFun := fun v => ⟨rt κ v.1, hrt κ v.1 v.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let E' : Fin n → Fin n → Module.End ℂ W := fun a b => ∑ c, ∑ d, (θ (κ.val c a) * θ (κ⁻¹.val b d)) • E c d
  have hR : ∀ a b v, R (E a b v) = E' a b (R v) := fun a b v => Subtype.ext (by
    show rt κ (E a b v).1 = _
    rw [hE, hcomm κ a b v.1 v.2]
    have e0 : E' a b (R v) = ∑ c, ∑ d, (θ (κ.val c a) * θ (κ⁻¹.val b d)) • E c d (R v) := by
      simp only [E', LinearMap.sum_apply, LinearMap.smul_apply]
    rw [e0]
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, hE]
    rfl)
  let fW : W := ⟨f, (hW f).2 hf⟩
  have e1 := DedekindConjecture.WhittakerBoundedFamilies.columnDet_map R E E' hR u fW
  have e2 := (RamanujanSelberg.capAlg n (Module.End ℂ W) E u elementaryMatrixOperator_gl_relations).2 (GeneralLinearGroup.map θ κ)
  have e3 : (fun a b => ∑ c, ∑ d, ((GeneralLinearGroup.map θ κ).val c a * (GeneralLinearGroup.map θ κ)⁻¹.val b d) • E c d) = E' := by
    funext a b; simp [E', ← map_inv]
  rw [e3] at e2
  rw [e2] at e1
  have h1 : (R (capelliColumnDet E u fW)).1 = rt κ (capelli (.id _) u f) := by
    show rt κ (capelliColumnDet E u fW).1 = _
    rw [hc]
  have h2 : (capelliColumnDet E u (R fW)).1 = capelli (.id _) u (rt κ f) := hc u (R fW)
  rw [← h1, ← h2, e1]
variable {H : Type} [Group H]
theorem capelli_rt {j : GLFin n 𝕜 →* H} {φ : H → ℂ} (s : SmoothAt j φ) (x : GLFin n 𝕜) (u : ℂ) :
    capelli j u (rt (j x) φ) = rt (j x) (capelli j u φ) := funext fun g => by
  rw [cap_one j g _ u]
  have e : (fun h => rt (j x) φ (g * j h)) = rt x (fun h => φ (g * j h)) := funext fun h => by
    simp only [rt, map_mul, mul_assoc]
  rw [e, capelli_id_rt (smooth_translate_of_smoothAt s g)]
  show capelli (.id _) u (fun h => φ (g * j h)) (1 * x) = capelli j u φ (g * j x)
  rw [one_mul]
  exact cap_R j g φ u x
theorem capelli_lieD {j : GLFin n 𝕜 →* H} {φ : H → ℂ} (s : SmoothAt j φ) (X : SquareMatrix₇ n 𝕜) (u : ℂ) :
    capelli j u (lieDerivativeAlong j X φ) = lieDerivativeAlong j X (capelli j u φ) := funext fun g => by
  rw [cap_one j g _ u]
  have e : (fun h => lieDerivativeAlong j X φ (g * j h)) = lD X (fun h => φ (g * j h)) := funext fun h => by
    show deriv _ 0 = deriv _ 0
    simp only [MonoidHom.id_apply, map_mul, mul_assoc]
  rw [e, cap_lie (smooth_translate_of_smoothAt s g)]
  show deriv (fun t : ℝ => capelli (.id _) u (fun h => φ (g * j h)) (1 * MonoidHom.id _ (matrixExpGL X t))) 0 =
    deriv (fun t : ℝ => capelli j u φ (g * j (matrixExpGL X t))) 0
  congr 1
  funext t
  rw [one_mul]
  exact cap_R j g φ u _
theorem capelli_add_of_smoothAt {j : GLFin n 𝕜 →* H} {φ ψ : H → ℂ} (s : SmoothAt j φ) (s' : SmoothAt j ψ) (u : ℂ) :
    capelli j u (φ + ψ) = capelli j u φ + capelli j u ψ := funext fun g => by
  have e : (fun x => (φ + ψ) (g * j x)) = (fun x => φ (g * j x)) + fun x => ψ (g * j x) := rfl
  rw [cap_one, e, RamanujanSelberg.CapelliAlongHomomorphism.cap_add RamanujanSelberg.capCalc (smooth_translate_of_smoothAt s g) (smooth_translate_of_smoothAt s' g), Pi.add_apply, ← cap_one, ← cap_one, Pi.add_apply]
theorem capelli_smul_of_smoothAt {j : GLFin n 𝕜 →* H} {φ : H → ℂ} (s : SmoothAt j φ) (c : ℂ) (u : ℂ) :
    capelli j u (c • φ) = c • capelli j u φ := funext fun g => by
  have e : (fun x => (c • φ) (g * j x)) = c • fun x => φ (g * j x) := rfl
  rw [cap_one, e, RamanujanSelberg.CapelliAlongHomomorphism.cap_smul RamanujanSelberg.capCalc (smooth_translate_of_smoothAt s g), Pi.smul_apply, ← cap_one, Pi.smul_apply]
theorem cap_sum (j : GLFin n 𝕜 →* H) (u : ℂ) (φ : H → ℂ) : capelli j u φ =
    ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) • (List.finRange n).foldr (op j σ u) φ :=
  funext fun g => by simp only [cap_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
theorem op_lie (j : GLFin n 𝕜 →* H) (σ : Equiv.Perm (Fin n)) (u : ℂ) (b : Fin n) (φ : H → ℂ) : op j σ u b φ =
    (1 / (Module.finrank ℝ 𝕜 : ℂ)) • lieDerivativeAlong j (single (σ b) b 1) φ + (-Complex.I / (Module.finrank ℝ 𝕜 : ℂ)) • lieDerivativeAlong j (single (σ b) b RCLike.I) φ +
      (if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) else 0) • φ := by
  rw [op_eq, elementaryLieDerivative_eq_lie_single]; rfl
theorem op_mem {j : GLFin n 𝕜 →* H} (S : Submodule ℂ (H → ℂ)) (hS : ∀ X, ∀ φ ∈ S, lieDerivativeAlong j X φ ∈ S) {φ : H → ℂ} (h : φ ∈ S)
    (σ : Equiv.Perm (Fin n)) (u : ℂ) (b : Fin n) : op j σ u b φ ∈ S := by
  rw [op_lie]
  exact S.add_mem (S.add_mem (S.smul_mem _ (hS _ _ h)) (S.smul_mem _ (hS _ _ h))) (S.smul_mem _ h)
theorem fold_mem {j : GLFin n 𝕜 →* H} (S : Submodule ℂ (H → ℂ)) (hS : ∀ X, ∀ φ ∈ S, lieDerivativeAlong j X φ ∈ S) {φ : H → ℂ} (h : φ ∈ S)
    (σ : Equiv.Perm (Fin n)) (u : ℂ) (l : List (Fin n)) : l.foldr (op j σ u) φ ∈ S := by
  induction l with
  | nil => exact h
  | cons b l ih => exact op_mem S hS ih σ u b
theorem cap_mem {j : GLFin n 𝕜 →* H} (S : Submodule ℂ (H → ℂ)) (hS : ∀ X, ∀ φ ∈ S, lieDerivativeAlong j X φ ∈ S) {φ : H → ℂ} (h : φ ∈ S)
    (u : ℂ) : capelli j u φ ∈ S := by
  rw [cap_sum]
  exact S.sum_mem fun σ _ => S.smul_mem _ (fold_mem S hS h σ u _)
theorem cap_comm {j : GLFin n 𝕜 →* H} (S : Submodule ℂ (H → ℂ)) (L : (H → ℂ) → H → ℂ) (hL : ∀ φ ∈ S, L φ ∈ S)
    (la : ∀ φ ∈ S, ∀ ψ ∈ S, L (φ + ψ) = L φ + L ψ) (ls : ∀ c : ℂ, ∀ φ ∈ S, L (c • φ) = c • L φ)
    (hS : ∀ X, ∀ φ ∈ S, lieDerivativeAlong j X φ ∈ S) (hc : ∀ X, ∀ φ ∈ S, L (lieDerivativeAlong j X φ) = lieDerivativeAlong j X (L φ)) (u : ℂ) {φ : H → ℂ} (hφ : φ ∈ S) :
    capelli j u (L φ) = L (capelli j u φ) := by
  have hop : ∀ ψ ∈ S, ∀ σ b, L (op j σ u b ψ) = op j σ u b (L ψ) := fun ψ hψ σ b => by
    rw [op_lie, op_lie, la _ (S.add_mem (S.smul_mem _ (hS _ _ hψ)) (S.smul_mem _ (hS _ _ hψ))) _ (S.smul_mem _ hψ),
      la _ (S.smul_mem _ (hS _ _ hψ)) _ (S.smul_mem _ (hS _ _ hψ)), ls _ _ (hS _ _ hψ), ls _ _ (hS _ _ hψ), ls _ _ hψ]
    rw [hc _ _ hψ, hc _ _ hψ]
  have hf : ∀ σ (l : List (Fin n)), L (l.foldr (op j σ u) φ) = l.foldr (op j σ u) (L φ) := fun σ l => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [List.foldr_cons]
      rw [hop _ (fold_mem S hS hφ σ u l), ih]
  have hsum : ∀ (s : Finset (Equiv.Perm (Fin n))) (F : Equiv.Perm (Fin n) → H → ℂ), (∀ σ, F σ ∈ S) →
      L (∑ σ ∈ s, F σ) = ∑ σ ∈ s, L (F σ) := fun s F hF => by
    classical
    induction s using Finset.induction_on with
    | empty =>
      have := ls 0 0 S.zero_mem
      simpa using this
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, la _ (hF a) _ (S.sum_mem fun σ _ => hF σ), ih]
  rw [cap_sum, cap_sum, hsum _ _ fun σ => S.smul_mem _ (fold_mem S hS hφ σ u _)]
  exact Finset.sum_congr rfl fun σ _ => by rw [ls _ _ (fold_mem S hS hφ σ u _), hf]
theorem map_capelli_sub_capelli_map_mem {j : GLFin n 𝕜 →* H} {P : Submodule ℂ (GLFin n 𝕜 → ℂ)} (hP : ∀ f ∈ P, ∀ X, lD X f ∈ P) {V W : Submodule ℂ (H → ℂ)}
    (T : (GLFin n 𝕜 → ℂ) →ₗ[ℂ] (H → ℂ)) (hV : ∀ X, ∀ φ ∈ V, lieDerivativeAlong j X φ ∈ V) (hW : ∀ X, ∀ φ ∈ W, lieDerivativeAlong j X φ ∈ W)
    (ls : ∀ X, ∀ φ ∈ V, ∀ ψ ∈ V, lieDerivativeAlong j X (φ - ψ) = lieDerivativeAlong j X φ - lieDerivativeAlong j X ψ)
    (hT : ∀ f ∈ P, T f ∈ V ∧ ∀ X, T (lD X f) - lieDerivativeAlong j X (T f) ∈ W) {f : GLFin n 𝕜 → ℂ} (hf : f ∈ P) (u : ℂ) :
    T (capelli (.id _) u f) - capelli j u (T f) ∈ W := by
  have hP' : ∀ X, ∀ f ∈ P, lieDerivativeAlong (MonoidHom.id (GLFin n 𝕜)) X f ∈ P := fun X f h => hP f h X
  have hd : ∀ (σ : Equiv.Perm (Fin n)) (b : Fin n), ∀ g ∈ P, ∀ g' ∈ V, T g - g' ∈ W →
      T (op (.id _) σ u b g) - op j σ u b g' ∈ W := fun σ b g hg g' hg' hm => by
    have hTg := (hT g hg).1
    have k : ∀ X, T (lD X g) - lieDerivativeAlong j X g' ∈ W := fun X => by
      have e : T (lD X g) - lieDerivativeAlong j X g' = (T (lD X g) - lieDerivativeAlong j X (T g)) + lieDerivativeAlong j X (T g - g') := by
        rw [ls X _ hTg _ hg']; abel
      rw [e]
      exact W.add_mem ((hT g hg).2 X) (hW X _ hm)
    rw [op_lie, op_lie, map_add, map_add, map_smul, map_smul, map_smul]
    have e : ∀ (a b c : ℂ) (X Y : SquareMatrix₇ n 𝕜), a • T (lD X g) + b • T (lD Y g) + c • T g - (a • lieDerivativeAlong j X g' + b • lieDerivativeAlong j Y g' + c • g') =
        a • (T (lD X g) - lieDerivativeAlong j X g') + b • (T (lD Y g) - lieDerivativeAlong j Y g') + c • (T g - g') := fun a b c X Y => by module
    exact (e _ _ _ _ _).symm ▸ W.add_mem (W.add_mem (W.smul_mem _ (k _)) (W.smul_mem _ (k _))) (W.smul_mem _ hm)
  have hf' : ∀ σ (l : List (Fin n)), T (l.foldr (op (.id _) σ u) f) - l.foldr (op j σ u) (T f) ∈ W := fun σ l => by
    induction l with
    | nil => simp
    | cons b l ih =>
      exact hd σ b _ (fold_mem P hP' hf σ u l) _ (fold_mem V hV (hT f hf).1 σ u l) ih
  rw [cap_sum, cap_sum, map_sum, ← Finset.sum_sub_distrib]
  refine W.sum_mem fun σ _ => ?_
  rw [map_smul, ← smul_sub]
  exact W.smul_mem _ (hf' σ _)
end AutomorphicRepComparison.CapelliOperators
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison
namespace CapelliOperators
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj capelli SmoothAt)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI lc Sm)
open RankinSelbergTheory.A1 (localChart_matrixRealisation isOpen_range_rI one_mem_range_matrixRealisation)
open RankinSelbergTheory.S1 (dX eX lieDerivative_mul_arch smooth_lieDerivative hasDerivAt_lieDerivative)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem dX_dX_eq_fderiv_fderiv_add {φ : Fa K n} (hs : Sm φ) (A B : ArchimedeanMatrixAlgebra₂ K n) (g : GK K n) :
    dX A (dX B φ) g = (fderiv ℝ (fderiv ℝ (lc φ g)) 1 A) B + fderiv ℝ (lc φ g) 1 (A * B) := by
  have c0 : ContDiffAt ℝ ∞ (lc φ g) 1 := by simpa using RankinSelbergTheory.A1.Sm.at hs g 1
  have e : lc (dX B φ) g =ᶠ[𝓝 1] fun M => fderiv ℝ (lc φ g) M (M * B) :=
    mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) fun M hM => by
      obtain ⟨h, rfl⟩ := hM
      show lc (dX B φ) g (rI h) = _
      rw [localChart_matrixRealisation, lieDerivative_mul_arch hs]
  have d1 : DifferentiableAt ℝ (fderiv ℝ (lc φ g)) 1 :=
    (c0.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have d2 : HasFDerivAt (fun M : ArchimedeanMatrixAlgebra₂ K n => M * B) ((ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n)).flip B) 1 :=
    ((ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n)).flip B).hasFDerivAt
  have d3 := (d1.hasFDerivAt.clm_apply d2).congr_of_eventuallyEq e
  unfold dX at *
  refine (congrArg (fun L : ArchimedeanMatrixAlgebra₂ K n →L[ℝ] ℂ => L A) d3.fderiv).trans ?_
  simp only [one_mul]
  exact add_comm _ _
theorem archimedeanDeriv_comm_of_commute {φ : Fa K n} (hs : Sm φ) {A B : ArchimedeanMatrixAlgebra₂ K n} (h : A * B = B * A) : dX A (dX B φ) = dX B (dX A φ) := funext fun g => by
  have c0 : ContDiffAt ℝ ∞ (lc φ g) 1 := by simpa using RankinSelbergTheory.A1.Sm.at hs g 1
  have sy : IsSymmSndFDerivAt ℝ (lc φ g) 1 := c0.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [dX_dX_eq_fderiv_fderiv_add hs, dX_dX_eq_fderiv_fderiv_add hs, h]
  exact congrArg (· + _) (sy.eq A B)
def smS (K : Type) [Field K] [NumberField K] (n : ℕ) : Submodule ℂ (Fa K n) where
  carrier := {φ | Sm φ}
  add_mem' a b := fun g => (a g).add (b g)
  zero_mem' := fun g => contDiffOn_const
  smul_mem' c _ a := fun g => (a g).const_smul c
variable {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜']
def Inc (j : GLFin n 𝕜 →* GK K n) (ι : SquareMatrix₇ n 𝕜 → ArchimedeanMatrixAlgebra₂ K n) : Prop := ∀ X t, j (matrixExpGL X t) = ((eX (ι X) t, 1) : GK K n)
theorem lieDeriv_eq_archimedeanDeriv {j : GLFin n 𝕜 →* GK K n} {ι} (h : Inc j ι) {φ : Fa K n} (hs : Sm φ) (X : SquareMatrix₇ n 𝕜) : lieDerivativeAlong j X φ = dX (ι X) φ := funext fun g => by
  have := (hasDerivAt_lieDerivative hs (ι X) g 0).deriv
  rw [RankinSelbergTheory.S1.eX_zero] at this
  have e : (g * ((1 : ArchimedeanGL₃ K n), (1 : GF K n))) = g := mul_one g
  rw [e] at this
  rw [← this]
  show deriv (fun t : ℝ => φ (g * j (matrixExpGL X t))) 0 = _
  simp only [h X]
def Cmt (j : GLFin n 𝕜 →* GK K n) (j' : GLFin n 𝕜' →* GK K n) : Prop :=
  ∀ X, ∀ φ : Fa K n, Sm φ → ∀ u, capelli j u (lieDerivativeAlong j' X φ) = lieDerivativeAlong j' X (capelli j u φ)
theorem capelli_commutes_of_inclusions_commute {j : GLFin n 𝕜 →* GK K n} {j' : GLFin n 𝕜' →* GK K n} {ι ι'} (h : Inc j ι) (h' : Inc j' ι')
    (c : ∀ X Y, ι X * ι' Y = ι' Y * ι X) : Cmt j j' := fun X φ hs u => by
  have sL : ∀ Y, ∀ ψ ∈ smS K n, lieDerivativeAlong j Y ψ ∈ smS K n := fun Y ψ hψ => by
    rw [lieDeriv_eq_archimedeanDeriv h hψ]; exact smooth_lieDerivative hψ _
  refine cap_comm (smS K n) (lieDerivativeAlong j' X) (fun ψ hψ => ?_) (fun a ha b hb => ?_) (fun z a ha => ?_) sL (fun Y ψ hψ => ?_) u hs
  · rw [lieDeriv_eq_archimedeanDeriv h' hψ]; exact smooth_lieDerivative hψ _
  · rw [lieDeriv_eq_archimedeanDeriv h' ha, lieDeriv_eq_archimedeanDeriv h' hb, lieDeriv_eq_archimedeanDeriv h' ((smS K n).add_mem ha hb)]
    funext g
    have k := fun ψ (hψ : Sm ψ) => (hasDerivAt_lieDerivative hψ (ι' X) g 0)
    have e := ((k a ha).add (k b hb)).deriv
    have e' := (k (a + b) ((smS K n).add_mem ha hb)).deriv
    rw [RankinSelbergTheory.S1.eX_zero] at e e'
    have e0 : (g * ((1 : ArchimedeanGL₃ K n), (1 : GF K n))) = g := mul_one g
    rw [e0] at e e'
    exact e'.symm.trans e
  · rw [lieDeriv_eq_archimedeanDeriv h' ha, lieDeriv_eq_archimedeanDeriv h' ((smS K n).smul_mem z ha)]
    funext g
    have k := hasDerivAt_lieDerivative ha (ι' X) g 0
    have e := (k.const_mul z).deriv
    have e' := (hasDerivAt_lieDerivative ((smS K n).smul_mem z ha) (ι' X) g 0).deriv
    rw [RankinSelbergTheory.S1.eX_zero] at e e'
    have e0 : (g * ((1 : ArchimedeanGL₃ K n), (1 : GF K n))) = g := mul_one g
    rw [e0] at e e'
    exact e'.symm.trans e
  · have s1 : Sm (lieDerivativeAlong j' X ψ) := by rw [lieDeriv_eq_archimedeanDeriv h' hψ]; exact smooth_lieDerivative hψ _
    rw [lieDeriv_eq_archimedeanDeriv h hψ, lieDeriv_eq_archimedeanDeriv h' hψ, lieDeriv_eq_archimedeanDeriv h' (smooth_lieDerivative hψ _), lieDeriv_eq_archimedeanDeriv h (smooth_lieDerivative hψ _)]
    exact archimedeanDeriv_comm_of_commute hψ (c Y X).symm
theorem capelli_commutes_of_exp_eq {j : GLFin n 𝕜 →* GK K n} {j' : GLFin n 𝕜' →* GK K n} (sa : ∀ φ : Fa K n, Sm φ → SmoothAt j φ)
    (h : ∀ X, ∃ Y, ∀ t, j' (matrixExpGL X t) = j (matrixExpGL Y t)) : Cmt j j' := fun X φ hs u => by
  obtain ⟨Y, hY⟩ := h X
  have e : ∀ ψ : Fa K n, lieDerivativeAlong j' X ψ = lieDerivativeAlong j Y ψ := fun ψ => funext fun g => by
    show deriv (fun t : ℝ => ψ (g * j' (matrixExpGL X t))) 0 = deriv (fun t : ℝ => ψ (g * j (matrixExpGL Y t))) 0
    simp only [hY]
  rw [e, e]
  exact capelli_lieD (sa φ hs) Y u
variable {H : Type} [Group H]
theorem capelli_rt_of_commute {j : GLFin n 𝕜 →* H} {h : H} (c : ∀ y, h * j y = j y * h) (φ : H → ℂ) (u : ℂ) :
    capelli j u (rt h φ) = rt h (capelli j u φ) := by
  refine cap_comm ⊤ (rt h) (fun _ _ => trivial) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => trivial)
    (fun X ψ _ => funext fun g => ?_) u trivial
  show deriv (fun t : ℝ => ψ (g * h * j (matrixExpGL X t))) 0 = deriv (fun t : ℝ => ψ (g * j (matrixExpGL X t) * h)) 0
  simp only [mul_assoc, c]
theorem smoothAt_rt_of_commute {j : GLFin n 𝕜 →* H} {h : H} (c : ∀ y, h * j y = j y * h) {φ : H → ℂ} (s : SmoothAt j φ) : SmoothAt j (rt h φ) := fun g => by
  obtain ⟨Φ, a, b⟩ := s (g * h)
  refine ⟨Φ, a, fun x => ?_⟩
  show φ (g * j x * h) = _
  rw [← b x, mul_assoc, mul_assoc, c]
theorem rightTranslate_mul₇ (a b : H) (φ : H → ℂ) : rt (a * b) φ = rt a (rt b φ) := funext fun g => by simp only [rt, mul_assoc]
theorem cap_dec {j : GLFin n 𝕜 →* H} {h : H} (c : ∀ y, h * j y = j y * h) {φ : H → ℂ} (s : SmoothAt j φ) (x : GLFin n 𝕜) (u : ℂ) :
    capelli j u (rt (j x * h) φ) = rt (j x * h) (capelli j u φ) := by
  rw [rightTranslate_mul₇, capelli_rt (smoothAt_rt_of_commute c s), capelli_rt_of_commute c, rightTranslate_mul₇]
end CapelliOperators
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison
namespace CapelliOperators
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj capelli SmoothAt)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI lc Sm)
open RankinSelbergTheory.S1 (dX eX)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicRepresentationsGL.Loc (lD)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜']
structure Good (j : GLFin n 𝕜 →* GK K n) : Prop where
  sa : ∀ φ : Fa K n, Sm φ → SmoothAt j φ
  lieDerivativeStable : ∀ U : Submodule ℂ (Fa K n), IsAdelicLieCompactSubmodule U → ∀ X, ∀ φ ∈ U, lieDerivativeAlong j X φ ∈ U
  dif : ∀ φ : Fa K n, Sm φ → ∀ X g, DifferentiableAt ℝ (fun t : ℝ => φ (g * j (matrixExpGL X t))) 0
  cl : AtI fun _ _ j' => Cmt j j'
  dec : ∀ k, ∃ x h, ((k, 1) : GK K n) = j x * h ∧ ∀ y, h * j y = j y * h
  ctr : ∀ y, (j y).2 = 1
def iC (w : CP K) (X : SquareMatrix₇ n ℂ) : ArchimedeanMatrixAlgebra₂ K n := (0, Pi.single w X)
theorem inc_R (w : RP K) : Inc (K := K) (jR (ι := Fin n) w) (DedekindConjecture.WhittakerGaugeGlobal.iX w) := fun X t => by
  rw [← DedekindConjecture.WhittakerGaugeGlobal.realEmbed_exp]
  congr 1
theorem inc_C (w : CP K) : Inc (K := K) (jC (ι := Fin n) w) (iC w) := fun X t => End.exp_complexPlace_inclusion w X t
theorem single_ne {α M : Type} [DecidableEq α] [MulZeroClass M] {w w' : α} (h : w ≠ w') (x y : M) :
    (Pi.single w x : α → M) * Pi.single w' y = 0 := funext fun v => by
  by_cases e : v = w
  · subst e; simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne e]
theorem realPlace_inclusion_commute_of_ne {w w' : RP K} (h : w ≠ w') (X Y : SquareMatrix₇ n ℝ) : DedekindConjecture.WhittakerGaugeGlobal.iX (K := K) w X * DedekindConjecture.WhittakerGaugeGlobal.iX w' Y = DedekindConjecture.WhittakerGaugeGlobal.iX w' Y * DedekindConjecture.WhittakerGaugeGlobal.iX w X := by
  refine Prod.ext ?_ ?_
  · show (Pi.single w X : RP K → SquareMatrix₇ n ℝ) * Pi.single w' Y = (Pi.single w' Y : RP K → SquareMatrix₇ n ℝ) * Pi.single w X
    exact (single_ne h X Y).trans (single_ne h.symm Y X).symm
  · show (0 : CP K → SquareMatrix₇ n ℂ) * 0 = 0 * 0
    rfl
theorem cm_CC {w w' : CP K} (h : w ≠ w') (X Y : SquareMatrix₇ n ℂ) : iC (K := K) w X * iC w' Y = iC w' Y * iC w X := by
  refine Prod.ext ?_ ?_
  · show (0 : RP K → SquareMatrix₇ n ℝ) * 0 = 0 * 0
    rfl
  · show (Pi.single w X : CP K → SquareMatrix₇ n ℂ) * Pi.single w' Y = (Pi.single w' Y : CP K → SquareMatrix₇ n ℂ) * Pi.single w X
    exact (single_ne h X Y).trans (single_ne h.symm Y X).symm
theorem cm_RC (w : RP K) (w' : CP K) (X : SquareMatrix₇ n ℝ) (Y : SquareMatrix₇ n ℂ) : DedekindConjecture.WhittakerGaugeGlobal.iX (K := K) w X * iC w' Y = iC w' Y * DedekindConjecture.WhittakerGaugeGlobal.iX w X := by
  refine Prod.ext ?_ ?_
  · show (Pi.single w X : RP K → SquareMatrix₇ n ℝ) * (0 : RP K → SquareMatrix₇ n ℝ) = 0 * Pi.single w X
    simp
  · show (0 : CP K → SquareMatrix₇ n ℂ) * Pi.single w' Y = (Pi.single w' Y : CP K → SquareMatrix₇ n ℂ) * 0
    simp
def iD (w : CP K) (X : SquareMatrix₇ n ℂ) : ArchimedeanMatrixAlgebra₂ K n := iC w (RamanujanSelberg.CapelliAlongHomomorphism.cEx X).choose
theorem inc_D (w : CP K) : Inc (K := K) ((jC (ι := Fin n) w).comp (cj n)) (iD w) := fun X t => by
  rw [MonoidHom.comp_apply, (RamanujanSelberg.CapelliAlongHomomorphism.cEx X).choose_spec t]
  exact End.exp_complexPlace_inclusion w _ t
theorem cmt_jC_cj_of_cmt_jC {j : GLFin n 𝕜 →* GK K n} (w : CP K) (h : Cmt j (jC (ι := Fin n) w)) : Cmt j ((jC (ι := Fin n) w).comp (cj n)) := fun X φ hs u => by
  obtain ⟨Y, hY⟩ := RamanujanSelberg.CapelliAlongHomomorphism.cEx X
  have e : ∀ ψ : Fa K n, lieDerivativeAlong ((jC (ι := Fin n) w).comp (cj n)) X ψ = lieDerivativeAlong (jC w) Y ψ := fun ψ => funext fun g => by
    show deriv (fun t : ℝ => ψ (g * jC w (cj n (matrixExpGL X t)))) 0 = deriv (fun t : ℝ => ψ (g * jC w (matrixExpGL Y t))) 0
    simp only [hY]
  rw [e, e]
  exact h Y φ hs u
theorem cl_of {j : GLFin n 𝕜 →* GK K n} (a : ∀ w, Cmt j (jR (ι := Fin n) w)) (b : ∀ w, Cmt j (jC (ι := Fin n) w)) :
    AtI fun _ _ j' => Cmt j j' := ⟨a, fun w => ⟨b w, cmt_jC_cj_of_cmt_jC w (b w)⟩⟩
theorem sa_D {φ : Fa K n} (hs : Sm φ) (w : CP K) : SmoothAt ((jC (ι := Fin n) w).comp (cj n)) φ := fun g => by
  obtain ⟨F, hF, e⟩ := RamanujanSelberg.CapelliConjugation.smooth_comp_conjGL (RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt (Cen.smoothAt_jC hs w) g)
  exact ⟨F, hF, fun h => e h⟩
theorem dec_R (w : RP K) (k) : ∃ x h, ((k, 1) : GK K n) = jR (ι := Fin n) w x * h ∧ ∀ y, h * jR (ι := Fin n) w y = jR w y * h := by
  refine ⟨k.1 w, ((Function.update k.1 w 1, k.2), 1), Prod.ext (Prod.ext (funext fun v => ?_) ?_) ?_, fun y => ?_⟩
  · by_cases e : v = w
    · subst e; simp [jR]
    · simp [jR, e]
  · simp [jR]
  · simp [jR]
  · refine Prod.ext (Prod.ext (funext fun v => ?_) ?_) ?_
    · by_cases e : v = w
      · subst e; simp [jR]
      · simp [jR, e]
    · simp [jR]
    · simp [jR]
theorem dec_C (w : CP K) (k) : ∃ x h, ((k, 1) : GK K n) = jC (ι := Fin n) w x * h ∧ ∀ y, h * jC (ι := Fin n) w y = jC w y * h := by
  refine ⟨k.2 w, ((k.1, Function.update k.2 w 1), 1), Prod.ext (Prod.ext ?_ (funext fun v => ?_)) ?_, fun y => ?_⟩
  · simp [jC]
  · by_cases e : v = w
    · subst e; simp [jC]
    · simp [jC, e]
  · simp [jC]
  · refine Prod.ext (Prod.ext ?_ (funext fun v => ?_)) ?_
    · simp [jC]
    · by_cases e : v = w
      · subst e; simp [jC]
      · simp [jC, e]
    · simp [jC]
theorem good_R (w : RP K) : Good (K := K) (jR (ι := Fin n) w) where
  sa φ hs := Cen.smoothAt_jR hs w
  lieDerivativeStable U hU X φ h := (hU φ h).1.1 w X
  dif φ hs := (End.differentiableAt_exp_of_smooth hs).1 w
  cl := cl_of (fun w' => by
      by_cases e : w' = w
      · subst e; exact capelli_commutes_of_exp_eq (fun φ hs => Cen.smoothAt_jR hs w') fun X => ⟨X, fun _ => rfl⟩
      · exact capelli_commutes_of_inclusions_commute (inc_R w) (inc_R w') fun X Y => realPlace_inclusion_commute_of_ne (Ne.symm e) X Y)
    fun w' => capelli_commutes_of_inclusions_commute (inc_R w) (inc_C w') fun X Y => cm_RC w w' X Y
  dec := dec_R w
  ctr y := by simp [jR]
theorem good_C (w : CP K) : Good (K := K) (jC (ι := Fin n) w) where
  sa φ hs := Cen.smoothAt_jC hs w
  lieDerivativeStable U hU X φ h := ((hU φ h).1.2 w).1 X
  dif φ hs := ((End.differentiableAt_exp_of_smooth hs).2 w).1
  cl := cl_of (fun w' => capelli_commutes_of_inclusions_commute (inc_C w) (inc_R w') fun X Y => (cm_RC w' w Y X).symm)
    fun w' => by
      by_cases e : w' = w
      · subst e; exact capelli_commutes_of_exp_eq (fun φ hs => Cen.smoothAt_jC hs w') fun X => ⟨X, fun _ => rfl⟩
      · exact capelli_commutes_of_inclusions_commute (inc_C w) (inc_C w') fun X Y => cm_CC (Ne.symm e) X Y
  dec := dec_C w
  ctr y := by simp [jC]
theorem good_D (w : CP K) : Good (K := K) ((jC (ι := Fin n) w).comp (cj n)) where
  sa φ hs := sa_D hs w
  lieDerivativeStable U hU X φ h := ((hU φ h).1.2 w).2 X
  dif φ hs := ((End.differentiableAt_exp_of_smooth hs).2 w).2
  cl := cl_of (fun w' => capelli_commutes_of_inclusions_commute (inc_D w) (inc_R w') fun X Y => (cm_RC w' w Y _).symm)
    fun w' => by
      by_cases e : w' = w
      · subst e
        refine capelli_commutes_of_exp_eq (fun φ hs => sa_D hs w') fun X => ?_
        obtain ⟨Y, hY⟩ := RamanujanSelberg.CapelliAlongHomomorphism.cEx X
        refine ⟨Y, fun t => ?_⟩
        rw [MonoidHom.comp_apply, ← hY, RamanujanSelberg.CapelliAlongHomomorphism.cc]
      · exact capelli_commutes_of_inclusions_commute (inc_D w) (inc_C w') fun X Y => cm_CC (Ne.symm e) _ Y
  dec k := by
    obtain ⟨x, h, e, c⟩ := dec_C (n := n) w k
    refine ⟨cj n x, h, by rw [MonoidHom.comp_apply, RamanujanSelberg.CapelliAlongHomomorphism.cc]; exact e, fun y => c _⟩
  ctr y := by simp [jC]
theorem good : AtI (K := K) (n := n) fun _ _ j => Good j := ⟨good_R, fun w => ⟨good_C w, good_D w⟩⟩
theorem atInfinity_forall {ι : Type} {P : ι → ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop} (h : ∀ u, AtI (P u)) :
    AtI fun 𝕜 _ j => ∀ u, P u 𝕜 j :=
  ⟨fun w u => (h u).1 w, fun w => ⟨fun u => ((h u).2 w).1, fun u => ((h u).2 w).2⟩⟩
theorem core {j : GLFin n 𝕜 →* GK K n} (G : Good j) {W V : Submodule ℂ (Fa K n)} (R : IsRep W V) {P : Submodule ℂ (GLFin n 𝕜 → ℂ)}
    (hP : ∀ f ∈ P, ∀ X, lD X f ∈ P) (c : ℂ → ℂ) (hc : ∀ f ∈ P, ∀ u, capelli (.id _) u f = c u • f)
    (T : (GLFin n 𝕜 → ℂ) →ₗ[ℂ] Fa K n) {f : GLFin n 𝕜 → ℂ} (hf : f ∈ P) (h0 : T f ∉ W)
    (hT : ∀ f ∈ P, T f ∈ V ∧ ∀ X, T (lD X f) - lieDerivativeAlong j X (T f) ∈ W) (u : ℂ) {φ : Fa K n} (hφ : φ ∈ V) :
    capelli j u φ - c u • φ ∈ W := by
  obtain ⟨⟨sW, sV, lt, irr⟩, pre⟩ := R
  have smV : ∀ φ ∈ V, Sm φ := fun φ h => (pre φ h).1.sm
  have capV : ∀ φ ∈ V, ∀ u, capelli j u φ ∈ V := fun φ h u => cap_mem V (G.lieDerivativeStable V sV) h u
  let U : Submodule ℂ (Fa K n) :=
    { carrier := {φ | φ ∈ V ∧ ∀ u, capelli j u φ - c u • φ ∈ W}
      add_mem' := fun {a b} ha hb => ⟨V.add_mem ha.1 hb.1, fun u => by
        have e : capelli j u (a + b) - c u • (a + b) = (capelli j u a - c u • a) + (capelli j u b - c u • b) := by
          rw [capelli_add_of_smoothAt (G.sa _ (smV _ ha.1)) (G.sa _ (smV _ hb.1))]; module
        rw [e]; exact W.add_mem (ha.2 u) (hb.2 u)⟩
      zero_mem' := ⟨V.zero_mem, fun u => by
        have e := capelli_smul_of_smoothAt (G.sa 0 (smS K n).zero_mem) (0 : ℂ) u
        simp only [zero_smul] at e
        simp [e]⟩
      smul_mem' := fun z a ha => ⟨V.smul_mem z ha.1, fun u => by
        have e : capelli j u (z • a) - c u • (z • a) = z • (capelli j u a - c u • a) := by
          rw [capelli_smul_of_smoothAt (G.sa _ (smV _ ha.1))]; module
        rw [e]; exact W.smul_mem z (ha.2 u)⟩ }
  have hU : IsAdelicLieCompactSubmodule U := fun ψ hψ => by
    have sψ := smV ψ hψ.1
    have sc : ∀ u, Sm (capelli j u ψ) := fun u => smV _ (capV ψ hψ.1 u)
    refine ⟨?_, fun k hk => ⟨(sV ψ hψ.1).2.1 k hk, fun u => ?_⟩, fun h => ⟨(sV ψ hψ.1).2.2 h, fun u => ?_⟩⟩
    · have a := atInfinity_forall fun u => (sW _ (hψ.2 u)).1
      have d1 := End.differentiableAt_exp_of_smooth sψ
      have d2 := atInfinity_forall fun u => End.differentiableAt_exp_of_smooth ((smS K n).sub_mem (sc u) ((smS K n).smul_mem (c u) sψ))
      have d3 := atInfinity_forall fun u => End.differentiableAt_exp_of_smooth (sc u)
      have d4 := atInfinity_forall fun u => End.differentiableAt_exp_of_smooth ((smS K n).smul_mem (c u) sψ)
      refine End.atInfinitePlaces_imp ?_ (End.atInfinitePlaces_and (End.atInfinitePlaces_and (End.atInfinitePlaces_and a G.cl) (sV ψ hψ.1).1) (End.atInfinitePlaces_and d3 d4))
      rintro 𝕜' _ j' ⟨⟨⟨a, cm⟩, v⟩, d3, d4⟩ X
      refine ⟨v X, fun u => ?_⟩
      have e := End.lie_sub (d3 u X) (d4 u X)
      rw [Cen.lie_smul] at e
      rw [cm X ψ sψ u, ← e]
      exact a u X
    · obtain ⟨x, h, e, cm⟩ := G.dec k
      have e1 : capelli j u (rt ((k, 1) : GK K n) ψ) = rt ((k, 1) : GK K n) (capelli j u ψ) := by
        rw [e]; exact cap_dec cm (G.sa ψ sψ) x u
      rw [e1]
      exact (sW _ (hψ.2 u)).2.1 k hk
    · have cm : ∀ y, ((1, h) : GK K n) * j y = j y * (1, h) := fun y => Prod.ext (by simp) (by simp [G.ctr y])
      rw [capelli_rt_of_commute cm]
      exact (sW _ (hψ.2 u)).2.2 h
  have hWU : W ≤ U := fun ψ hψ => ⟨lt.le hψ, fun u =>
    W.sub_mem (cap_mem W (G.lieDerivativeStable W sW) hψ u) (W.smul_mem _ hψ)⟩
  have hUV : U ≤ V := fun ψ hψ => hψ.1
  have hfU : T f ∈ U := ⟨(hT f hf).1, fun u => by
    have ls : ∀ X, ∀ φ ∈ V, ∀ ψ ∈ V, lieDerivativeAlong j X (φ - ψ) = lieDerivativeAlong j X φ - lieDerivativeAlong j X ψ := fun X φ hφ ψ hψ =>
      End.lie_sub (G.dif φ (smV φ hφ) X) (G.dif ψ (smV ψ hψ) X)
    have m := map_capelli_sub_capelli_map_mem hP T (G.lieDerivativeStable V sV) (G.lieDerivativeStable W sW) ls hT hf u
    rw [hc f hf, map_smul] at m
    have e : capelli j u (T f) - c u • T f = -(c u • T f - capelli j u (T f)) := by abel
    rw [e]
    exact W.neg_mem m⟩
  rcases irr U hU hWU hUV with e | e
  · exact absurd (e ▸ hfU) h0
  · exact (e ▸ hφ : φ ∈ U).2 u
end CapelliOperators
end AutomorphicRepComparison
end
end
