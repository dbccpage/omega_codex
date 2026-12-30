import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
open Matrix Complex
set_option linter.unusedSimpArgs false
noncomputable section
namespace TotallyRealModularity.Up
open AutomorphicRepresentationsGL (SmoothG lieDerivativeAlong)
open AutomorphicRepresentationsGL.CM (LieDerivativeGL HalfCartanMatrixElement UpperNilpotentMatrix LowerNilpotentMatrix CasimirGL2 G2R M2 smoothG_LD lieDerivativeGL_add lieDerivativeGL_smul₂ LD_add_left LD_smul_left LD_LD_commutator)
variable {H : Type} [Group H] (j : GL (Fin 2) ℝ →* H)

theorem lie_zero (φ : H → ℂ) (g : H) : RamanujanSelberg.lie j (0 : Matrix (Fin 2) (Fin 2) ℝ) φ g = 0 := by
  simp [RamanujanSelberg.lie]

theorem dE_eq_lie_single (a b : Fin 2) (φ : H → ℂ) : RamanujanSelberg.elementaryLieDerivative j a b φ = RamanujanSelberg.lie j (single a b (1 : ℝ)) φ := by
  funext g
  simp [RamanujanSelberg.elementaryLieDerivative, lie_zero]

theorem capelli_two (u : ℂ) (φ : H → ℂ) (g : H) : RamanujanSelberg.capelli j u φ g =
    RamanujanSelberg.lie j (single 0 0 (1 : ℝ)) (fun x => RamanujanSelberg.lie j (single 1 1 (1 : ℝ)) φ x + (u - 1 / 2) * φ x) g +
      (u + 1 / 2) * (RamanujanSelberg.lie j (single 1 1 (1 : ℝ)) φ g + (u - 1 / 2) * φ g) -
      RamanujanSelberg.lie j (single 1 0 (1 : ℝ)) (RamanujanSelberg.lie j (single 0 1 (1 : ℝ)) φ) g := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have l : List.finRange 2 = [0, 1] := by decide
  have e : (fun x => RamanujanSelberg.elementaryLieDerivative j 1 1 φ x + (u + (((2 : ℕ) : ℂ) - 1) / 2 - ((1 : Fin 2).val : ℂ)) * φ x) =
      fun x => RamanujanSelberg.lie j (single 1 1 (1 : ℝ)) φ x + (u - 1 / 2) * φ x := by
    funext x; rw [dE_eq_lie_single]; congr 2; push_cast; simp; ring
  have s0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
  have s1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
  rw [RamanujanSelberg.capelli, hu, Finset.sum_pair (by decide)]
  simp only [l, List.foldr_cons, List.foldr_nil, Equiv.Perm.coe_one, id, if_true, s0, s1, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), zero_ne_one, one_ne_zero, if_false, add_zero]
  rw [e]
  simp [dE_eq_lie_single]
  ring

theorem lie_pull (X : Matrix (Fin 2) (Fin 2) ℝ) (φ : H → ℂ) (g : H) :
    (fun h => RamanujanSelberg.lie j X φ (g * j h)) = LieDerivativeGL X fun h => φ (g * j h) := by
  funext h
  simp only [RamanujanSelberg.lie, lieDerivativeAlong, AutomorphicRepresentationsGL.matrixExpGL, map_mul, mul_assoc, MonoidHom.id_apply]

theorem capelli_pull (u : ℂ) (φ : H → ℂ) (g : H) :
    (fun h => RamanujanSelberg.capelli j u φ (g * j h)) = RamanujanSelberg.capelli (.id _) u fun h => φ (g * j h) := by
  have a (X : Matrix (Fin 2) (Fin 2) ℝ) (c : ℂ) (ψ : H → ℂ) : (fun h => RamanujanSelberg.lie j X ψ (g * j h) + c * ψ (g * j h)) =
      fun h => RamanujanSelberg.lie (.id _) X (fun h => ψ (g * j h)) h + c * ψ (g * j h) := by
    funext h
    exact congrArg (· + c * ψ (g * j h)) (congrFun (lie_pull j X ψ g) h)
  funext h
  rw [capelli_two, capelli_two]
  have b := fun X ψ => congrFun (lie_pull j X ψ g) h
  rw [b, b, b, a, lie_pull]
  rfl

theorem ldA {f : G2R → ℂ} (h : SmoothG f) : LieDerivativeGL HalfCartanMatrixElement f = (1 / 2 : ℂ) • (LieDerivativeGL (single 0 0 (1 : ℝ)) f - LieDerivativeGL (single 1 1 (1 : ℝ)) f) := by
  have e : HalfCartanMatrixElement = (1 / 2 : ℝ) • single (0 : Fin 2) 0 (1 : ℝ) + (-(1 / 2) : ℝ) • single (1 : Fin 2) 1 (1 : ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [HalfCartanMatrixElement]
  rw [e, LD_add_left h, LD_smul_left h, LD_smul_left h]
  ext g
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
  push_cast; ring

theorem casimir_zero {f : G2R → ℂ} (hf : SmoothG f)
    (h : ∀ u x, RamanujanSelberg.capelli (.id _) u f x = (u + 1 / 2) * (u - 1 / 2) * f x) : CasimirGL2 f = 0 := by
  set P : (G2R → ℂ) → G2R → ℂ := LieDerivativeGL (single 0 0 (1 : ℝ)) with hP
  set Q : (G2R → ℂ) → G2R → ℂ := LieDerivativeGL (single 1 1 (1 : ℝ)) with hQ
  have sP : SmoothG (P f) := smoothG_LD hf _
  have sQ : SmoothG (Q f) := smoothG_LD hf _
  have sc : ∀ c : ℂ, SmoothG (c • f) := fun c => (AutomorphicRepresentationsGL.CM.SmoothFunctionsGL (Fin 2)).smul_mem c hf
  have ex : ∀ u x, P (Q f + (u - 1 / 2) • f) x + (u + 1 / 2) * (Q f x + (u - 1 / 2) * f x) -
      LieDerivativeGL (single 1 0 (1 : ℝ)) (LieDerivativeGL (single 0 1 (1 : ℝ)) f) x = (u + 1 / 2) * (u - 1 / 2) * f x := fun u x => by
    rw [← h u x, capelli_two]
    rfl
  have ex2 : ∀ u x, P (Q f) x + (u - 1 / 2) * P f x + (u + 1 / 2) * Q f x -
      LieDerivativeGL (single 1 0 (1 : ℝ)) (LieDerivativeGL (single 0 1 (1 : ℝ)) f) x = 0 := fun u x => by
    have := ex u x
    rw [hP, lieDerivativeGL_add sQ (sc _), lieDerivativeGL_smul₂ hf, ← hP] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination this
  have e1 : Q f = -P f := by
    ext x
    have a := ex2 (1 / 2) x
    have b := ex2 (-1 / 2) x
    simp only [Pi.neg_apply]
    linear_combination a - b
  have sPP : SmoothG (P (P f)) := smoothG_LD sP _
  have e2 : LieDerivativeGL HalfCartanMatrixElement f = P f := by
    rw [ldA hf, ← hP, ← hQ, e1]; ext x; simp; ring
  have z0 : (single 1 1 (1 : ℝ) : M2) * (single 0 0 (1 : ℝ) : M2) - (single 0 0 (1 : ℝ) : M2) * (single 1 1 (1 : ℝ) : M2) = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have l0 : LieDerivativeGL (0 : Matrix (Fin 2) (Fin 2) ℝ) f = 0 := by
    have := LD_smul_left hf 0 (0 : Matrix (Fin 2) (Fin 2) ℝ)
    simpa using this
  have e3 : Q (P f) = -P (P f) := by
    have := LD_LD_commutator hf (single 1 1 (1 : ℝ)) (single 0 0 (1 : ℝ))
    rw [z0, l0, add_zero, ← hP, ← hQ] at this
    rw [this, e1]
    have n := lieDerivativeGL_smul₂ sP (-1) (single 0 0 (1 : ℝ))
    simpa using n
  have e4 : LieDerivativeGL HalfCartanMatrixElement (LieDerivativeGL HalfCartanMatrixElement f) = P (P f) := by
    rw [e2, ldA sP, ← hP, ← hQ, e3]; ext x; simp; ring
  have z1 : UpperNilpotentMatrix * LowerNilpotentMatrix - LowerNilpotentMatrix * UpperNilpotentMatrix = (2 : ℝ) • HalfCartanMatrixElement := by
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [UpperNilpotentMatrix, LowerNilpotentMatrix, HalfCartanMatrixElement, Matrix.mul_apply, Fin.sum_univ_two]
  have c1 := LD_LD_commutator hf UpperNilpotentMatrix LowerNilpotentMatrix
  rw [z1, LD_smul_left hf, e2] at c1
  have n1 : (single (0 : Fin 2) 1 (1 : ℝ)) = UpperNilpotentMatrix := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [UpperNilpotentMatrix]
  have n2 : (single (1 : Fin 2) 0 (1 : ℝ)) = LowerNilpotentMatrix := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [LowerNilpotentMatrix]
  have nP : P (Q f) = -P (P f) := by
    rw [e1]
    have n := lieDerivativeGL_smul₂ sP (-1) (single 0 0 (1 : ℝ))
    simpa using n
  ext x
  have a := ex2 (-1 / 2) x
  rw [nP, n1, n2] at a
  simp only [CasimirGL2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.neg_apply] at a ⊢
  rw [e4, c1]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  linear_combination -a

theorem lie_derivative_eq (X : Matrix (Fin 2) (Fin 2) ℝ) (φ : H → ℂ) : GT.lie j X φ = RamanujanSelberg.lie j X φ := rfl

theorem casimir_eq_zero_of_infinitesimalCharacter {φ : H → ℂ} (h : RamanujanSelberg.InfAt j φ {1 / 2, -1 / 2}) (g : H) : GT.casimir (GT.lie j) φ g = 0 := by
  set f : G2R → ℂ := fun x => φ (g * j x) with hfd
  have hf : SmoothG f := by
    obtain ⟨Φ, a, b⟩ := h.2.1 g
    exact ⟨Φ, a, b⟩
  have hc : ∀ u x, RamanujanSelberg.capelli (.id _) u f x = (u + 1 / 2) * (u - 1 / 2) * f x := fun u x => by
    rw [hfd, ← capelli_pull]
    show RamanujanSelberg.capelli j u φ (g * j x) = _ * φ (g * j x)
    rw [h.2.2]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    ring
  have cz := casimir_zero hf hc
  have l2 : ∀ X Y, GT.lie j X (GT.lie j Y φ) g = LieDerivativeGL X (LieDerivativeGL Y f) 1 := fun X Y => by
    have := congrFun (lie_pull j X (RamanujanSelberg.lie j Y φ) g) 1
    simp only [map_one, mul_one] at this
    rw [lie_derivative_eq, lie_derivative_eq, this, lie_pull]
  have H : (!![1, 0; 0, -1] : M2) = (2 : ℝ) • HalfCartanMatrixElement := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [HalfCartanMatrixElement]
  have e1 : LieDerivativeGL ((2 : ℝ) • HalfCartanMatrixElement) f = (2 : ℂ) • LieDerivativeGL HalfCartanMatrixElement f := by rw [LD_smul_left hf]; norm_num
  have e2 : LieDerivativeGL ((2 : ℝ) • HalfCartanMatrixElement) (LieDerivativeGL ((2 : ℝ) • HalfCartanMatrixElement) f) = (4 : ℂ) • LieDerivativeGL HalfCartanMatrixElement (LieDerivativeGL HalfCartanMatrixElement f) := by
    rw [e1, lieDerivativeGL_smul₂ (smoothG_LD hf HalfCartanMatrixElement), LD_smul_left (smoothG_LD hf HalfCartanMatrixElement), smul_smul]; norm_num
  have c := congrFun cz 1
  simp only [CasimirGL2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at c
  simp only [GT.casimir, l2]
  rw [H, e2]
  show -((4 : ℂ) * LieDerivativeGL HalfCartanMatrixElement (LieDerivativeGL HalfCartanMatrixElement f) 1 / 4 + (LieDerivativeGL UpperNilpotentMatrix (LieDerivativeGL LowerNilpotentMatrix f) 1 + LieDerivativeGL LowerNilpotentMatrix (LieDerivativeGL UpperNilpotentMatrix f) 1) / 2) = 0
  linear_combination -c
end TotallyRealModularity.Up
