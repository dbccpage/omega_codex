import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.LieAction
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.StableMain
import Gln.Functoriality.Statements.AutomorphicRepresentations.KFiniteVectors
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.TestFunctions
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Irreducible
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwistGrowth
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.Stab
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin')
open RamanujanSelberg (GK GLFin SquareMatrix₇)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
section main
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
  {𝕜 : Type} [RCLike 𝕜] {J : ∀ n, GLFin n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLFin n 𝕜}
theorem slc_apply₂ (f : Fa K (∑ i, m i)) (y : AdelicLevi K m) : slc f y = (dlt y)⁻¹ * f (adelicBlockDiagonal₂ y) := rfl
theorem rt_one_adelic {n : ℕ} (f : Fa K n) : rt (1 : GK K n) f = f := funext fun g => by simp [SymplecticTransfer.rt]
theorem slc_mem_finiteVectorTensor (h : ∀ i, 0 < m i) (I : InducedModuleBasicProperties) {f : Fa K (∑ i, m i)} (hf : f ∈ globalInducedModule π) : slc f ∈ finiteVectorTensor π := by
  have := ((I K r m h π).2.1 f hf 1 (one_mem _)).2.1
  rwa [rt_one_adelic] at this
theorem dlt_mulSingle (i : Fin r) (g : GK K (m i)) : dlt (Pi.mulSingle i g : AdelicLevi K m) = AutomorphicRepComparison.DeterminantTwist₂.cx (rho m i) g := by
  unfold dlt AutomorphicRepComparison.DeterminantTwist₂.cx
  rw [Finset.prod_eq_single i (fun l _ hl => by rw [Pi.mulSingle_eq_of_ne hl, adelicDet_one, ideleNorm_one₂, Real.one_rpow])
    (by simp), Pi.mulSingle_eq_same, Complex.ofReal_cpow (ideleNorm_pos₂ _).le]
theorem cx_apply_one (x : ℝ) {n : ℕ} : AutomorphicRepComparison.DeterminantTwist₂.cx x (1 : GK K n) = 1 := AutomorphicRepComparison.DeterminantTwist₂.absDetPow_eq_one (by rw [adelicDet_one, ideleNorm_one₂])
theorem deriv_mem_tensor_span (h : ∀ i, 0 < m i) (fl : ∀ n, IsLinearOneParameterFlow (J n))
    (sj : ∀ n (U : Submodule ℂ (Fa K n)), AutomorphicRepComparison.IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U)
    (i : Fin r) (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜) :
    ∀ u ∈ finiteVectorTensor π, ∃ u' ∈ finiteVectorTensor π, ∀ y, HasDerivAt (fun t => u (y * Pi.mulSingle i (J _ (matrixExpGL Y t)))) (u' y) 0 := by
  refine prods_der _ i _ fun φ hφ => ?_
  have e := (AutomorphicRepComparison.u1 K (m i) (h i) (π i)).1
  have s := (AutomorphicRepComparison.u1 K (m i) (h i) (π i)).2.1
  have c := (AutomorphicRepComparison.u5 AutomorphicRepComparison.u1 AutomorphicRepComparison.u2 AutomorphicRepComparison.u4 AutomorphicRepComparison.twP K (m i) (h i) (π i)).1
  have hφ' : φ ∈ AutomorphicRepComparison.fin (π i) := by rw [← SetLike.mem_coe, e]; exact hφ
  refine ⟨lieDerivativeAlong (J _) Y φ, ?_, fun g => hd (fl _) (c.2 φ hφ').1.toFin'.sm Y g⟩
  rw [← e]; exact sj _ _ s φ hφ' Y
end main
section cases
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
  {𝕜 : Type} [RCLike 𝕜] {J : ∀ n, GLFin n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLFin n 𝕜}
  {C : ∀ n, Subgroup (GLFin n 𝕜)}
theorem f_lev (G : Grp) (y : AdelicLevi K m) (f : Fa K (∑ i, m i)) : f (adelicBlockDiagonal₂ y) = dlt y * slc f y := by
  obtain ⟨-, -, g3, -⟩ := G K r m
  rw [slc_apply₂, mul_inv_cancel_left₀ (g3 y y).2.2]
theorem slc_lieD_single_eq_zero_of_lt (h : ∀ i, 0 < m i) (G : Grp) (I : InducedModuleBasicProperties) (P : PlaceInclusionData J R C) {f : Fa K (∑ i, m i)} (hf : f ∈ globalInducedModule π)
    {a b : Fin (∑ i, m i)} (e : (finSigmaFinEquiv.symm a).1 < (finSigmaFinEquiv.symm b).1) (z : 𝕜) :
    slc (lieDerivativeAlong (J _) (single a b z) f) = 0 := by
  obtain ⟨-, g2, -, -, -, -, g7, -⟩ := G K r m
  have c : ∀ y t, f (adelicBlockDiagonal₂ y * J _ (matrixExpGL (single a b z) t)) = f (adelicBlockDiagonal₂ y) := fun y t => by
    have l1 := P.levJ r m _ _ (lev_N (m := m) e z t)
    have e1 : (fun i => J (m i) ((1 : ∀ i, GLFin (m i) 𝕜) i)) = (1 : AdelicLevi K m) := funext fun i => map_one _
    rw [e1] at l1
    have l2 := g7 _ _ _ _ (g2 y) l1
    rw [mul_one] at l2
    have := (I K r m h π).2.2.1 f hf _ _ l2 1
    simpa using this
  funext y
  simp only [slc_apply₂, lieDerivativeAlong, c, deriv_const', mul_zero, Pi.zero_apply]
end cases
section caseL
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
  {𝕜 : Type} [RCLike 𝕜] {J : ∀ n, GLFin n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLFin n 𝕜}
  {C : ∀ n, Subgroup (GLFin n 𝕜)}
theorem f_L (h : ∀ i, 0 < m i) (G : Grp) (I : InducedModuleBasicProperties) (P : PlaceInclusionData J R C) {f : Fa K (∑ i, m i)} (hf : f ∈ globalInducedModule π)
    (i : Fin r) (a b : Fin (m i)) (z : 𝕜) (y : AdelicLevi K m) (t : ℝ) :
    f (adelicBlockDiagonal₂ y * J _ (matrixExpGL (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) t)) =
      dlt y * (AutomorphicRepComparison.DeterminantTwist₂.cx (rho m i) (1 * J _ (matrixExpGL (single a b z) t)) *
        slc f (y * Pi.mulSingle i (J _ (matrixExpGL (single a b z) t)))) := by
  obtain ⟨-, g2, g3, -, -, -, g7, -⟩ := G K r m
  have l1 := P.levJ r m _ _ (lev_L (m := m) i a b z t)
  have e1 : (fun l => J (m l) ((Pi.mulSingle i (matrixExpGL (single a b z) t) : ∀ l, GLFin (m l) 𝕜) l)) =
      (Pi.mulSingle i (J _ (matrixExpGL (single a b z) t)) : AdelicLevi K m) := funext fun l => by
    by_cases hl : l = i
    · subst hl; simp
    · simp [Pi.mulSingle_eq_of_ne hl]
  rw [e1] at l1
  have l2 := g7 _ _ _ _ (g2 y) l1
  have := (I K r m h π).2.2.1 f hf _ _ l2 1
  rw [mul_one, mul_one] at this
  rw [this, f_lev G (y * _) f, (g3 _ _).2.1, dlt_mulSingle, one_mul, mul_assoc]
theorem slc_lieD_single_levi (h : ∀ i, 0 < m i) (G : Grp) (I : InducedModuleBasicProperties) (P : PlaceInclusionData J R C) (fl : ∀ n, IsLinearOneParameterFlow (J n))
    (sj : ∀ n (U : Submodule ℂ (Fa K n)), AutomorphicRepComparison.IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U)
    {f : Fa K (∑ i, m i)} (hf : f ∈ globalInducedModule π) (i : Fin r) (a b : Fin (m i)) (z : 𝕜) :
    slc (lieDerivativeAlong (J _) (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) f) ∈ finiteVectorTensor π := by
  have hs := slc_mem_finiteVectorTensor h I hf
  obtain ⟨u', hu', hd'⟩ := deriv_mem_tensor_span h fl sj i (single a b z) _ hs
  have hδ := hd (fl (m i)) (AutomorphicRepComparison.DeterminantTwist₂.sm_cx_holds (K := K) (n := m i) (rho m i)) (single a b z) 1
  have key : ∀ y, lieDerivativeAlong (J _) (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) f (adelicBlockDiagonal₂ y) =
      dlt y * (lieDerivativeAlong (J (m i)) (single a b z) (AutomorphicRepComparison.DeterminantTwist₂.cx (rho m i)) 1 * slc f y + u' y) := fun y => by
    have d := ((hδ.mul (hd' y)).const_mul (dlt y)).congr_of_eventuallyEq (.of_forall fun t => f_L h G I P hf i a b z y t)
    refine d.deriv.trans ?_
    simp only [AutomorphicRepresentationsGL.Loc.expG_zero, map_one, Pi.mulSingle_one, mul_one, one_mul, cx_apply_one]
  have e : slc (lieDerivativeAlong (J _) (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) f) =
      lieDerivativeAlong (J (m i)) (single a b z) (AutomorphicRepComparison.DeterminantTwist₂.cx (rho m i)) 1 • slc f + u' := funext fun y => by
    obtain ⟨-, -, g3, -⟩ := G K r m
    rw [slc_apply₂, key, inv_mul_cancel_left₀ (g3 y y).2.2]
    rfl
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ hs) hu'
end caseL
section dl
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
  {𝕜 : Type} [RCLike 𝕜] {J : ∀ n, GLFin n 𝕜 →* GK K n}
def D0 (h : ∀ i, 0 < m i) (fl : ∀ n, IsLinearOneParameterFlow (J n))
    (sj : ∀ n (U : Submodule ℂ (Fa K n)), AutomorphicRepComparison.IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U)
    (i : Fin r) (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜) : finiteVectorTensor π →ₗ[ℂ] AdelicLeviFunction K m where
  toFun u y := deriv (fun t => u.1 (y * Pi.mulSingle i (J _ (matrixExpGL Y t)))) 0
  map_add' u v := funext fun y => by
    obtain ⟨a, -, ha⟩ := deriv_mem_tensor_span h fl sj i Y u.1 u.2
    obtain ⟨b, -, hb⟩ := deriv_mem_tensor_span h fl sj i Y v.1 v.2
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [(ha y).deriv, (hb y).deriv]
    exact ((ha y).add (hb y)).deriv
  map_smul' c u := funext fun y => by
    obtain ⟨a, -, ha⟩ := deriv_mem_tensor_span h fl sj i Y u.1 u.2
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [(ha y).deriv]
    exact ((ha y).const_mul c).deriv
def LeviBlockDerivative (h : ∀ i, 0 < m i) (fl : ∀ n, IsLinearOneParameterFlow (J n))
    (sj : ∀ n (U : Submodule ℂ (Fa K n)), AutomorphicRepComparison.IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U)
    (i : Fin r) (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜) : AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m :=
  Classical.choose (LinearMap.exists_extend (D0 (π := π) h fl sj i Y))
theorem Dl_spec_of_mem_tenS (h : ∀ i, 0 < m i) (fl : ∀ n, IsLinearOneParameterFlow (J n))
    (sj : ∀ n (U : Submodule ℂ (Fa K n)), AutomorphicRepComparison.IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U)
    (i : Fin r) (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜) (u : AdelicLeviFunction K m) (hu : u ∈ finiteVectorTensor π) :
    LeviBlockDerivative (π := π) h fl sj i Y u ∈ finiteVectorTensor π ∧
      ∀ y, HasDerivAt (fun t => u (y * Pi.mulSingle i (J _ (matrixExpGL Y t)))) (LeviBlockDerivative (π := π) h fl sj i Y u y) 0 := by
  obtain ⟨a, a1, ha⟩ := deriv_mem_tensor_span h fl sj i Y u hu
  have e := LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_extend (D0 (π := π) h fl sj i Y))) ⟨u, hu⟩
  have e2 : LeviBlockDerivative (π := π) h fl sj i Y u = a := by
    refine e.trans (funext fun y => ?_)
    exact (ha y).deriv
  rw [e2]
  exact ⟨a1, ha⟩
end dl
end InducedModule.Stab
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.Stab
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin')
open RamanujanSelberg (GK GLFin SquareMatrix₇)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
section sk
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
  {𝕜 : Type} [RCLike 𝕜] {J : ∀ n, GLFin n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLFin n 𝕜}
  {C : ∀ n, Subgroup (GLFin n 𝕜)}
theorem rt_lieD_eq_lieD_conj_rt (P : PlaceInclusionData J R C) {n : ℕ} (k : GK K n) (X : Matrix (Fin n) (Fin n) 𝕜) (f : Fa K n) :
    rt k (lieDerivativeAlong (J n) X f) = lieDerivativeAlong (J n) ((R n k).val * X * ((R n k)⁻¹).val) (rt k f) := by
  have e0 : R n (k * (J n (R n k))⁻¹) = 1 := by rw [map_mul, map_inv, P.sec, mul_inv_cancel]
  funext g
  show deriv (fun t => f (g * k * J n (matrixExpGL X t))) 0 = deriv (fun t => f (g * J n (matrixExpGL _ t) * k)) 0
  congr 1
  funext t
  congr 1
  have c := P.commuteOfEqOne₂ n (R n k * matrixExpGL X t * (R n k)⁻¹) _ e0
  rw [AutomorphicRepresentationsGL.Loc.expG_conj]
  simp only [map_mul, map_inv] at c ⊢
  calc g * k * J n (matrixExpGL X t) = g * (k * (J n (R n k))⁻¹ * (J n (R n k) * J n (matrixExpGL X t) * (J n (R n k))⁻¹)) *
        J n (R n k) := by group
    _ = g * (J n (R n k) * J n (matrixExpGL X t) * (J n (R n k))⁻¹ * (k * (J n (R n k))⁻¹)) * J n (R n k) := by rw [c]
    _ = _ := by group
theorem lie_sk (h : ∀ i, 0 < m i) (F : SmoothKFiniteClosure₂) (I : InducedModuleBasicProperties) (P : PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n)) (fl : ∀ n, IsLinearOneParameterFlow (J n))
    {f : Fa K (∑ i, m i)} (hf : f ∈ globalInducedModule π) {Z : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) 𝕜} (hZ : Zᴴ = -Z) :
    lieDerivativeAlong (J _) Z f ∈ globalInducedModule π := by
  have hf' := ((I K r m h π).1 f).1 hf
  obtain ⟨-, -, c3, -⟩ := F K (∑ i, m i)
  have fu := (c3 f hf'.1).2.1
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' (StandardMaximalCompactAdelic K (∑ i, m i) : Set _))) := fu
  obtain ⟨a, -⟩ := LocalHarmonicAnalysis.Lr.P.dif (X' := GK K (∑ i, m i)) (Submodule.span ℂ ((fun k => rt k f) '' (StandardMaximalCompactAdelic K (∑ i, m i) : Set _)))
    (fun t => rt (J _ (matrixExpGL Z t)) f) (fun t => Submodule.subset_span ⟨_, P.kJ _ _ (LocalHarmonicAnalysis.Lr.P.sk_K hZ t), rfl⟩)
    (fun x => hd (fl _) hf'.1.sm Z x)
  exact Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact ((I K r m h π).2.1 f hf k hk).1) a
end sk
section lie
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
  {𝕜 : Type} [RCLike 𝕜] {J : ∀ n, GLFin n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLFin n 𝕜}
theorem slc_lieD_mem_finiteVectorTensor (h : ∀ i, 0 < m i) (G : Grp) (F : SmoothKFiniteClosure₂) (I : InducedModuleBasicProperties) (P : PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n))
    (fl : ∀ n, IsLinearOneParameterFlow (J n)) (sj : ∀ n (U : Submodule ℂ (Fa K n)), AutomorphicRepComparison.IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U)
    {f : Fa K (∑ i, m i)} (hf : f ∈ globalInducedModule π) (X : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) 𝕜) :
    slc (lieDerivativeAlong (J _) X f) ∈ finiteVectorTensor π := by
  have sm : RankinSelbergTheory.Sm f := (((I K r m h π).1 f).1 hf).1.sm
  let Q : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) 𝕜 → Prop := fun X => slc (lieDerivativeAlong (J _) X f) ∈ finiteVectorTensor π
  have ad : ∀ X Y, Q X → Q Y → Q (X + Y) := fun X Y a b => by
    simp only [Q, lie_add (fl _) sm, map_add]; exact add_mem a b
  have z : Q 0 := by simp only [Q, lie_zero (fl _) sm, map_zero]; exact zero_mem _
  have N : ∀ a b, (finSigmaFinEquiv.symm a).1 < (finSigmaFinEquiv.symm b).1 → ∀ z, Q (single a b z) :=
    fun a b e z => by simp only [Q, slc_lieD_single_eq_zero_of_lt h G I P hf e z]; exact zero_mem _
  rw [matrix_eq_sum_single X]
  refine Finset.sum_induction _ Q ad z fun a _ => Finset.sum_induction _ Q ad z fun b _ => ?_
  generalize X a b = z
  rcases lt_trichotomy (finSigmaFinEquiv.symm a).1 (finSigmaFinEquiv.symm b).1 with e | e | e
  · exact N a b e z
  · obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective a
    obtain ⟨⟨i', b⟩, rfl⟩ := finSigmaFinEquiv.surjective b
    simp only [Equiv.symm_apply_apply] at e
    subst e
    exact slc_lieD_single_levi h G I P fl sj hf i a b z
  · rw [← sub_add_cancel (single a b z) (single b a (star z))]
    refine ad _ _ ?_ (N b a e _)
    exact slc_mem_finiteVectorTensor h I (lie_sk h F I P fl hf (by simp [conjTranspose_single]))
theorem lie_mem (h : ∀ i, 0 < m i) (G : Grp) (F : SmoothKFiniteClosure₂) (I : InducedModuleBasicProperties) (P : PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n))
    (fl : ∀ n, IsLinearOneParameterFlow (J n)) (sj : ∀ n (U : Submodule ℂ (Fa K n)), AutomorphicRepComparison.IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U)
    (fj : ∀ n (φ : Fa K n), Fin' φ → ∀ X, Fin' (lieDerivativeAlong (J n) X φ))
    {f : Fa K (∑ i, m i)} (hf : f ∈ globalInducedModule π) (X : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) 𝕜) :
    lieDerivativeAlong (J _) X f ∈ globalInducedModule π := by
  obtain ⟨i1, i2, i3, -⟩ := I K r m h π
  obtain ⟨-, -, g3, -⟩ := G K r m
  have hf' := (i1 f).1 hf
  rw [i1]
  refine ⟨fj _ f hf'.1 X, fun k hk => ⟨slc (rt k (lieDerivativeAlong (J _) X f)), ?_, fun p y hp => ?_⟩⟩
  · rw [rt_lieD_eq_lieD_conj_rt P k X f]
    exact slc_lieD_mem_finiteVectorTensor h G F I P fl sj (i2 f hf k hk).1 _
  · show _ = dlt y * _
    rw [slc_apply₂, mul_inv_cancel_left₀ (g3 y y).2.2]
    show deriv (fun t => f (p * k * J _ (matrixExpGL X t))) 0 = deriv (fun t => f (adelicBlockDiagonal₂ y * k * J _ (matrixExpGL X t))) 0
    simp only [mul_assoc, i3 f hf p y hp]
end lie
end InducedModule.Stab
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa Fin')
open RamanujanSelberg (GK GLFin)
theorem lieD_comp_cj {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K) (X : Matrix (Fin n) (Fin n) ℂ) (φ : Fa K n) :
    lieDerivativeAlong ((jC w).comp (RamanujanSelberg.cj n)) X φ = lieDerivativeAlong (jC w) (X.map (starRingEnd ℂ)) φ := funext fun g => by
  simp only [lieDerivativeAlong, MonoidHom.comp_apply, AutomorphicRepComparison.DeterminantTwist₂.conj_expG]
theorem asSt : AsSt := fun G F P I K _ _ r m h π φ hφ => by
  have pl := (P K).1
  have fR : ∀ w n (ψ : Fa K n), Fin' ψ → ∀ X, Fin' (lieDerivativeAlong (jR w) X ψ) := fun w n ψ hψ X => by
    obtain ⟨-, -, c3, -⟩ := F K n
    exact ((c3 ψ hψ).2.2.2.2.2.1 w X).1
  have fC : ∀ w n (ψ : Fa K n), Fin' ψ → ∀ X, Fin' (lieDerivativeAlong (jC w) X ψ) := fun w n ψ hψ X => by
    obtain ⟨-, -, c3, -⟩ := F K n
    exact (((c3 ψ hψ).2.2.2.2.2.2 w).1 X).1
  have lC : ∀ w X, lieDerivativeAlong (jC w) X φ ∈ globalInducedModule π := fun w X =>
    Stab.lie_mem (J := fun n => jC (ι := Fin n) w) (R := fun n => complexPlaceProjection w) h G F I (pl.2 w) (fun _ => Stab.isLinearOneParameterFlow_complex w)
      (fun n U hU ψ hψ X => ((hU ψ hψ).1.2 w).1 X) (fC w) hφ X
  refine ⟨⟨fun w X => Stab.lie_mem (J := fun n => jR (ι := Fin n) w) (R := fun n => pRe w) h G F I (pl.1 w)
      (fun _ => Stab.isLinearOneParameterFlow_real w) (fun n U hU ψ hψ X => (hU ψ hψ).1.1 w X) (fR w) hφ X,
    fun w => ⟨lC w, fun X => by rw [lieD_comp_cj]; exact lC w _⟩⟩, fun k hk => ?_, fun g => (I K r m h π).2.2.2.2.1 φ hφ g⟩
  exact ((I K r m h π).2.1 φ hφ _ (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨hk, one_mem _⟩)).1
end InducedModule
end
end
