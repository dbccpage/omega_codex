import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.LieStable
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.Slices
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.ArchimedeanExtension
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.PlaceRestriction
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.IwasawaDecomposition
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.SmoothFiniteFunctions
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.V.FrobeniusReciprocity
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (prods HasLeviBlocks rho)
open RamanujanSelberg (GK GLFin)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc finiteVectorTensor globalInducedModule dlt PlaceInclusionData)
open InducedModule.Stab (IsLinearOneParameterFlow)
section gen
variable {r : ℕ} {H : Fin r → Type} [∀ i, Group (H i)]
def Der (i : Fin r) (c : ℝ → H i) (u u' : (∀ i, H i) → ℂ) : Prop :=
  ∀ y, HasDerivAt (fun t => u (y * Pi.mulSingle i (c t))) (u' y) 0
theorem der_pure (i : Fin r) (c : ℝ → H i) (φ : ∀ i, H i → ℂ) (φ' : H i → ℂ)
    (h2 : ∀ g, HasDerivAt (fun t => φ i (g * c t)) (φ' g) 0) :
    Der i c (fun y => ∏ l, φ l (y l)) fun y => ∏ l, (Function.update φ i φ' l) (y l) := fun y => by
  have e1 : ∀ t, ∏ l, φ l ((y * Pi.mulSingle i (c t)) l) =
      φ i (y i * c t) * ∏ l ∈ Finset.univ.erase i, φ l (y l) := fun t => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun l hl => ?_
      simp [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hl)]
  have e2 : ∏ l, (Function.update φ i φ' l) (y l) = φ' (y i) * ∏ l ∈ Finset.univ.erase i, φ l (y l) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun l hl => ?_
      simp [Finset.ne_of_mem_erase hl]
  simp only [e1, e2]
  exact (h2 (y i)).mul_const _
end gen
section one
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rt_eq_rt_fst_rt_snd (y : GK K n) (φ : Fa K n) : rt y φ = rt ((y.1, 1) : GK K n) (rt ((1, y.2) : GK K n) φ) := by
  funext g
  show φ (g * y) = φ (g * (y.1, 1) * (1, y.2))
  rw [mul_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)
theorem rightTranslate_mem_of_fst_mem_compact {V : Submodule ℂ (Fa K n)} (s : IsAdelicLieCompactSubmodule V) {y : GK K n} (hy : y.1 ∈ ArchimedeanMaximalCompactGL K n) {φ} (h : φ ∈ V) : rt y φ ∈ V := by
  rw [rt_eq_rt_fst_rt_snd]
  exact (s _ ((s φ h).2.2 y.2)).2.1 y.1 hy
theorem equivariant_rightTranslate_of_fst_mem {V : Submodule ℂ (Fa K n)} (s : IsAdelicLieCompactSubmodule V) {T : Fa K n →ₗ[ℂ] Fa K n} (e : Eqv V T) {y : GK K n}
    (hy : y.1 ∈ ArchimedeanMaximalCompactGL K n) {φ} (h : φ ∈ V) : T (rt y φ) = rt y (T φ) := by
  rw [rt_eq_rt_fst_rt_snd y φ, rt_eq_rt_fst_rt_snd y (T φ), (e _ ((s φ h).2.2 y.2)).2.1 y.1 hy, (e φ h).2.2]
theorem rightTranslate_rightTranslate_adelic (a b : GK K n) (φ : Fa K n) : rt a (rt b φ) = rt (a * b) φ := funext fun g => by
  show φ (g * a * b) = φ (g * (a * b))
  rw [mul_assoc]
theorem fin_le (π : Cusp K (Fin n)) : fin π ≤ Sig K n := le_iSup (fun π : Cusp K (Fin n) => fin π) π
end one
section ten
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
  {p : ∀ i, Module.End ℂ (Fa K (m i))} {P : Module.End ℂ (AdelicLeviFunction K m)}
structure Dat (π : ∀ i, Cusp K (Fin (m i))) (p : ∀ i, Module.End ℂ (Fa K (m i))) (P : Module.End ℂ (AdelicLeviFunction K m)) : Prop where
  pos : ∀ i, 0 < m i
  stable₂ : ∀ i, IsAdelicLieCompactSubmodule (Sig K (m i))
  fn : ∀ i, ∀ φ ∈ Sig K (m i), Fin' φ
  eqv : ∀ i, Eqv (Sig K (m i)) (p i)
  mem : ∀ i, ∀ φ ∈ Sig K (m i), p i φ ∈ fin (π i)
  ten : IsTensorOperator p P
theorem P_mem (D : Dat π p P) {u} (hu : u ∈ leviTensorSpace K m) : P u ∈ finiteVectorTensor π := by
  unfold leviTensorSpace prods at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    rw [D.ten φ hφ]
    exact Submodule.subset_span ⟨fun i => p i (φ i), fun i => AutomorphicRepComparison.FiniteVectorStability.mem_fin.1 (D.mem i _ (hφ i)), rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
theorem tensorOperator_rightTranslate (D : Dat π p P) {y : AdelicLevi K m} (hy : ∀ i, (y i).1 ∈ ArchimedeanMaximalCompactGL K (m i)) {u} (hu : u ∈ leviTensorSpace K m) :
    P (rt y u) = rt y (P u) := by
  unfold leviTensorSpace prods at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    rw [D.ten φ hφ]
    refine (D.ten (fun i => rt (y i) (φ i)) fun i => rightTranslate_mem_of_fst_mem_compact (D.stable₂ i) (hy i) (hφ i)).trans ?_
    funext z
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [equivariant_rightTranslate_of_fst_mem (D.stable₂ i) (D.eqv i) (hy i) (hφ i)]
    rfl
  | zero => rw [map_zero]; exact map_zero P
  | add a b _ _ ha hb =>
    rw [map_add, show rt y (a + b) = rt y a + rt y b from rfl, map_add, ha, hb]; rfl
  | smul c a _ ha =>
    rw [map_smul, show rt y (c • a) = c • rt y a from rfl, map_smul, ha]; rfl
theorem P_der (D : Dat π p P) {𝕜 : Type} [RCLike 𝕜] {J : ∀ n, GLFin n 𝕜 →* GK K n} (fl : ∀ n, IsLinearOneParameterFlow (J n))
    (sj : ∀ n (U : Submodule ℂ (Fa K n)), IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U)
    (ej : ∀ n (U : Submodule ℂ (Fa K n)) T, Eqv U T → ∀ φ ∈ U, ∀ X, T (lieDerivativeAlong (J n) X φ) = lieDerivativeAlong (J n) X (T φ))
    (i : Fin r) (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜) {u} (hu : u ∈ leviTensorSpace K m) :
    ∃ u', Der i (fun t => J _ (matrixExpGL Y t)) u u' ∧ Der i (fun t => J _ (matrixExpGL Y t)) (P u) (P u') := by
  unfold leviTensorSpace prods at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    refine ⟨_, der_pure i _ φ (lieDerivativeAlong (J _) Y (φ i)) (InducedModule.Stab.hd (fl _) (D.fn i _ (hφ i)).sm Y), ?_⟩
    rw [D.ten φ hφ, D.ten (Function.update φ i (lieDerivativeAlong (J _) Y (φ i))) (fun l => by
      by_cases e : l = i
      · subst e; simpa using sj _ _ (D.stable₂ l) _ (hφ l) Y
      · simpa [e] using hφ l)]
    have d := der_pure i (fun t => J _ (matrixExpGL Y t)) (fun l => p l (φ l)) (lieDerivativeAlong (J _) Y (p i (φ i)))
      (InducedModule.Stab.hd (fl _) (D.fn i _ (fin_le _ (D.mem i _ (hφ i)))).sm Y)
    convert d using 3 with y l
    by_cases e : l = i
    · subst e
      rw [Function.update_self, Function.update_self, ej _ _ _ (D.eqv l) _ (hφ l)]
    · rw [Function.update_of_ne e, Function.update_of_ne e]
  | zero => exact ⟨0, fun y => hasDerivAt_const _ _, by rw [map_zero]; exact fun y => hasDerivAt_const _ _⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', a1, a2⟩ := ha
    obtain ⟨b', b1, b2⟩ := hb
    exact ⟨a' + b', fun y => (a1 y).add (b1 y), by rw [map_add, map_add]; exact fun y => (a2 y).add (b2 y)⟩
  | smul c a _ ha =>
    obtain ⟨a', a1, a2⟩ := ha
    exact ⟨c • a', fun y => (a1 y).const_mul c, by rw [map_smul, map_smul]; exact fun y => (a2 y).const_mul c⟩
end ten
section ni
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem apply_mul_eq_apply_levG_mul_of_levI {f : Fa K (∑ i, m i)} (hf : IsUnipotentRadicalInvariant₃ f) {q : GK K _} {y : AdelicLevi K m} (l : HasAdelicLeviComponent q y) (g : GK K _) :
    f (q * g) = f (adelicBlockDiagonal₂ y * g) := by
  obtain ⟨gM, gL, gMul, g1, gC, dC, pMul, pInv, -⟩ := InducedModule.grp K r m
  have l2 := pMul _ _ _ _ l (pInv _ _ (gL y)).1
  rw [mul_inv_cancel] at l2
  rw [← hf _ l2 (adelicBlockDiagonal₂ y * g), mul_assoc, inv_mul_cancel_left]
theorem unipotentInvariant_rightTranslate {f : Fa K (∑ i, m i)} (hf : IsUnipotentRadicalInvariant₃ f) (k : GK K _) : IsUnipotentRadicalInvariant₃ (rt k f) := fun u l g => by
  show f (u * g * k) = f (g * k)
  rw [mul_assoc, hf u l]
theorem NI_of_mem_indM (h : ∀ i, 0 < m i) {π : ∀ i, Cusp K (Fin (m i))} {f} (hf : f ∈ globalInducedModule π) : IsUnipotentRadicalInvariant₃ f := fun u l g => by
  obtain ⟨gM, gL, gMul, g1, -⟩ := InducedModule.grp K r m
  rw [(InducedModule.asI0 InducedModule.grp InducedModule.finC K r m h π).2.2.1 f hf u 1 l g, g1, one_mul]
theorem slice_rightTranslate {f : Fa K (∑ i, m i)} (hf : IsUnipotentRadicalInvariant₃ f) {q : GK K _} {y : AdelicLevi K m} (l : HasAdelicLeviComponent q y) :
    slc (rt q f) = dlt y • rt y (slc f) := funext fun z => by
  obtain ⟨gM, gL, gMul, g1, gC, dC, pMul, pInv, -⟩ := InducedModule.grp K r m
  have := apply_mul_eq_apply_levG_mul_of_levI hf (pMul _ _ _ _ (gL z) l) 1
  rw [mul_one, mul_one] at this
  show (dlt z)⁻¹ * f (adelicBlockDiagonal₂ z * q) = dlt y * slc f (z * y)
  rw [this, InducedModule.Stab.f_lev InducedModule.grp (z * y) f, (gMul z y).2.1, mul_assoc, inv_mul_cancel_left₀ (gMul z z).2.2]
end ni
end AutomorphicRepComparison.V.FrobeniusReciprocity
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.V.FrobeniusReciprocity
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (prods HasLeviBlocks rho)
open RamanujanSelberg (GK GLFin)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc finiteVectorTensor globalInducedModule dlt PlaceInclusionData)
open InducedModule.Stab (IsLinearOneParameterFlow)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
  {p : ∀ i, Module.End ℂ (Fa K (m i))} {P : Module.End ℂ (AdelicLeviFunction K m)}
  {𝕜 : Type} [RCLike 𝕜] {J : ∀ n, GLFin n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLFin n 𝕜} {C : ∀ n, Subgroup (GLFin n 𝕜)}
theorem slice_lieDeriv_nilradical_eq_zero (pl : PlaceInclusionData J R C) {f : Fa K (∑ i, m i)} (hf : IsUnipotentRadicalInvariant₃ f)
    {a b : Fin (∑ i, m i)} (e : (finSigmaFinEquiv.symm a).1 < (finSigmaFinEquiv.symm b).1) (z : 𝕜) :
    slc (lieDerivativeAlong (J _) (single a b z) f) = 0 := by
  obtain ⟨-, g2, -, -, -, -, g7, -⟩ := InducedModule.grp K r m
  have c : ∀ y t, f (adelicBlockDiagonal₂ y * J _ (matrixExpGL (single a b z) t)) = f (adelicBlockDiagonal₂ y) := fun y t => by
    have l1 := pl.levJ r m _ _ (InducedModule.Stab.lev_N (m := m) e z t)
    have e1 : (fun i => J (m i) ((1 : ∀ i, GLFin (m i) 𝕜) i)) = (1 : AdelicLevi K m) := funext fun i => map_one _
    rw [e1] at l1
    have l2 := g7 _ _ _ _ (g2 y) l1
    rw [mul_one] at l2
    have := apply_mul_eq_apply_levG_mul_of_levI hf l2 1
    simpa using this
  funext y
  simp only [InducedModule.Stab.slc_apply₂, lieDerivativeAlong, c, deriv_const', mul_zero, Pi.zero_apply]
theorem fL (pl : PlaceInclusionData J R C) {f : Fa K (∑ i, m i)} (hf : IsUnipotentRadicalInvariant₃ f)
    (i : Fin r) (a b : Fin (m i)) (z : 𝕜) (y : AdelicLevi K m) (t : ℝ) :
    f (adelicBlockDiagonal₂ y * J _ (matrixExpGL (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) t)) =
      dlt y * (AutomorphicRepComparison.DeterminantTwist₂.cx (rho m i) (1 * J _ (matrixExpGL (single a b z) t)) *
        slc f (y * Pi.mulSingle i (J _ (matrixExpGL (single a b z) t)))) := by
  obtain ⟨-, g2, g3, -, -, -, g7, -⟩ := InducedModule.grp K r m
  have l1 := pl.levJ r m _ _ (InducedModule.Stab.lev_L (m := m) i a b z t)
  have e1 : (fun l => J (m l) ((Pi.mulSingle i (matrixExpGL (single a b z) t) : ∀ l, GLFin (m l) 𝕜) l)) =
      (Pi.mulSingle i (J _ (matrixExpGL (single a b z) t)) : AdelicLevi K m) := funext fun l => by
    by_cases hl : l = i
    · subst hl; simp
    · simp [Pi.mulSingle_eq_of_ne hl]
  rw [e1] at l1
  have l2 := g7 _ _ _ _ (g2 y) l1
  have := apply_mul_eq_apply_levG_mul_of_levI hf l2 1
  rw [mul_one, mul_one] at this
  rw [this, InducedModule.Stab.f_lev InducedModule.grp (y * _) f, (g3 _ _).2.1, InducedModule.Stab.dlt_mulSingle, one_mul, mul_assoc]
theorem slice_lieDeriv_levi (pl : PlaceInclusionData J R C) (fl : ∀ n, IsLinearOneParameterFlow (J n)) {f : Fa K (∑ i, m i)} (hf : IsUnipotentRadicalInvariant₃ f) (i : Fin r) (a b : Fin (m i))
    (z : 𝕜) {u'} (hd' : Der i (fun t => J _ (matrixExpGL (single a b z) t)) (slc f) u') :
    slc (lieDerivativeAlong (J _) (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) f) =
      lieDerivativeAlong (J (m i)) (single a b z) (AutomorphicRepComparison.DeterminantTwist₂.cx (rho m i)) 1 • slc f + u' := by
  have hδ := InducedModule.Stab.hd (fl (m i)) (AutomorphicRepComparison.DeterminantTwist₂.sm_cx_holds (K := K) (n := m i) (rho m i)) (single a b z) 1
  have key : ∀ y, lieDerivativeAlong (J _) (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) f (adelicBlockDiagonal₂ y) =
      dlt y * (lieDerivativeAlong (J (m i)) (single a b z) (AutomorphicRepComparison.DeterminantTwist₂.cx (rho m i)) 1 * slc f y + u' y) := fun y => by
    have d := ((hδ.mul (hd' y)).const_mul (dlt y)).congr_of_eventuallyEq (.of_forall fun t => fL pl hf i a b z y t)
    refine d.deriv.trans ?_
    simp only [AutomorphicRepresentationsGL.Loc.expG_zero, map_one, Pi.mulSingle_one, mul_one, one_mul, InducedModule.Stab.cx_apply_one]
  funext y
  obtain ⟨-, -, g3, -⟩ := InducedModule.grp K r m
  rw [InducedModule.Stab.slc_apply₂, key, inv_mul_cancel_left₀ (g3 y y).2.2]
  rfl
theorem slice_lieDeriv_skewHermitian (pl : PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n)) (fl : ∀ n, IsLinearOneParameterFlow (J n)) {f F : Fa K (∑ i, m i)} (hf : Fin' f)
    (hF : Fin' F) (rel : ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k F) = P (slc (rt k f)))
    {Z : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) 𝕜} (hZ : Zᴴ = -Z) :
    slc (lieDerivativeAlong (J _) Z F) = P (slc (lieDerivativeAlong (J _) Z f)) := by
  have k : ∀ (φ : Fa K (∑ i, m i)) (T : Fa K (∑ i, m i) →ₗ[ℂ] AdelicLeviFunction K m), Fin' φ → ∀ y,
      HasDerivAt (fun t => T (rt (J _ (matrixExpGL Z t)) φ) y) (T (lieDerivativeAlong (J _) Z φ) y) 0 := fun φ T h => by
    have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k φ) '' (StandardMaximalCompactAdelic K (∑ i, m i) : Set _))) :=
      ((InducedModule.finC K _).2.2.1 φ h).2.1
    exact (LocalHarmonicAnalysis.Lr.P.dif (Submodule.span ℂ ((fun k => rt k φ) '' (StandardMaximalCompactAdelic K (∑ i, m i) : Set _)))
      (fun t => rt (J _ (matrixExpGL Z t)) φ) (fun t => Submodule.subset_span ⟨_, pl.kJ _ _ (LocalHarmonicAnalysis.Lr.P.sk_K hZ t), rfl⟩)
      (fun x => InducedModule.Stab.hd (fl _) h.sm Z x)).2 T
  funext y
  have a := k F slc hF y
  have b := k f (P ∘ₗ slc) hf y
  simp only [fun t => rel _ (pl.kJ _ _ (LocalHarmonicAnalysis.Lr.P.sk_K hZ t))] at a
  exact a.unique b
theorem slice_lieDeriv_eq (D : Dat π p P) (pl : PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n)) (fl : ∀ n, IsLinearOneParameterFlow (J n))
    (sj : ∀ n (U : Submodule ℂ (Fa K n)), IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U)
    (ej : ∀ n (U : Submodule ℂ (Fa K n)) T, Eqv U T → ∀ φ ∈ U, ∀ X, T (lieDerivativeAlong (J n) X φ) = lieDerivativeAlong (J n) X (T φ))
    {f F : Fa K (∑ i, m i)} (hf : Fin' f) (hF : Fin' F) (nf : IsUnipotentRadicalInvariant₃ f) (nF : IsUnipotentRadicalInvariant₃ F) (tf : slc f ∈ leviTensorSpace K m)
    (rel : ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k F) = P (slc (rt k f))) (X : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) 𝕜) :
    slc (lieDerivativeAlong (J _) X F) = P (slc (lieDerivativeAlong (J _) X f)) := by
  let Q : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) 𝕜 → Prop :=
    fun X => slc (lieDerivativeAlong (J _) X F) = P (slc (lieDerivativeAlong (J _) X f))
  have ad : ∀ X Y, Q X → Q Y → Q (X + Y) := fun X Y a b => by
    simp only [Q, InducedModule.Stab.lie_add (fl _) hf.sm, InducedModule.Stab.lie_add (fl _) hF.sm, map_add] at a b ⊢
    rw [a, b]
  have z : Q 0 := by simp only [Q, InducedModule.Stab.lie_zero (fl _) hf.sm, InducedModule.Stab.lie_zero (fl _) hF.sm, map_zero]
  have N : ∀ a b, (finSigmaFinEquiv.symm a).1 < (finSigmaFinEquiv.symm b).1 → ∀ z, Q (single a b z) :=
    fun a b e z => by simp only [Q, slice_lieDeriv_nilradical_eq_zero pl nf e z, slice_lieDeriv_nilradical_eq_zero pl nF e z, map_zero]
  have r1 : slc F = P (slc f) := by simpa only [InducedModule.Stab.rt_one_adelic] using rel 1 (one_mem _)
  rw [matrix_eq_sum_single X]
  refine Finset.sum_induction _ Q ad z fun a _ => Finset.sum_induction _ Q ad z fun b _ => ?_
  generalize X a b = z
  rcases lt_trichotomy (finSigmaFinEquiv.symm a).1 (finSigmaFinEquiv.symm b).1 with e | e | e
  · exact N a b e z
  · obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective a
    obtain ⟨⟨i', b⟩, rfl⟩ := finSigmaFinEquiv.surjective b
    simp only [Equiv.symm_apply_apply] at e
    subst e
    obtain ⟨u', d1, d2⟩ := P_der D fl sj ej i (single a b z) tf
    rw [← r1] at d2
    simp only [Q]
    rw [slice_lieDeriv_levi pl fl nf i a b z d1, slice_lieDeriv_levi pl fl nF i a b z d2, map_add, map_smul, r1]
  · rw [← sub_add_cancel (single a b z) (single b a (star z))]
    refine ad _ _ ?_ (N b a e _)
    exact slice_lieDeriv_skewHermitian pl fl hf hF rel (by simp [conjTranspose_single])
end AutomorphicRepComparison.V.FrobeniusReciprocity
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.V.FrobeniusReciprocity
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (prods HasLeviBlocks rho)
open RamanujanSelberg (GK GLFin)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc finiteVectorTensor globalInducedModule dlt PlaceInclusionData)
open InducedModule.Stab (IsLinearOneParameterFlow)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
  {p : ∀ i, Module.End ℂ (Fa K (m i))} {P : Module.End ℂ (AdelicLeviFunction K m)} {V : Submodule ℂ (Fa K (∑ i, m i))}
def Rel (π : ∀ i, Cusp K (Fin (m i))) (P : Module.End ℂ (AdelicLeviFunction K m)) (f F : Fa K (∑ i, m i)) : Prop :=
  F ∈ globalInducedModule π ∧ ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k F) = P (slc (rt k f))
theorem ind0 : InducedModule.InducedModuleBasicProperties := InducedModule.asI0 InducedModule.grp InducedModule.finC
theorem rel_uniq (h : ∀ i, 0 < m i) {f F F'} (a : Rel π P f F) (b : Rel π P f F') : F = F' :=
  sub_eq_zero.1 ((ind0 K r m h π).2.2.2.1 _ (sub_mem a.1 b.1) fun k hk => by
    rw [show rt k (F - F') = rt k F - rt k F' from rfl, map_sub, a.2 k hk, b.2 k hk, sub_self])
theorem rel_add {f F g G} (a : Rel π P f F) (b : Rel π P g G) : Rel π P (f + g) (F + G) :=
  ⟨add_mem a.1 b.1, fun k hk => by
    rw [show rt k (F + G) = rt k F + rt k G from rfl, show rt k (f + g) = rt k f + rt k g from rfl, map_add, map_add,
      map_add, a.2 k hk, b.2 k hk]⟩
theorem rel_smul (c : ℂ) {f F} (a : Rel π P f F) : Rel π P (c • f) (c • F) :=
  ⟨Submodule.smul_mem _ c a.1, fun k hk => by
    rw [show rt k (c • F) = c • rt k F from rfl, show rt k (c • f) = c • rt k f from rfl, map_smul, map_smul,
      map_smul, a.2 k hk]⟩
theorem rel_K (h : ∀ i, 0 < m i) {f F} (a : Rel π P f F) {k} (hk : k ∈ StandardMaximalCompactAdelic K _) : Rel π P (rt k f) (rt k F) :=
  ⟨((ind0 K r m h π).2.1 F a.1 k hk).1, fun k' hk' => by rw [rightTranslate_rightTranslate_adelic, rightTranslate_rightTranslate_adelic, a.2 _ (mul_mem hk' hk)]⟩
theorem rel_ex (D : Dat π p P) (s : IsAdelicLieCompactSubmodule V) (hV : ∀ f ∈ V, Fin' f ∧ IsUnipotentRadicalInvariant₃ f ∧ slc f ∈ leviTensorSpace K m) {f} (hf : f ∈ V) :
    ∃ F, Rel π P f F := by
  obtain ⟨gM, gL, gMul, g1, gC, dC, pMul, pInv, -⟩ := InducedModule.grp K r m
  obtain ⟨-, fu, lf, -⟩ := (InducedModule.finC K _).2.2.1 f (hV f hf).1
  let N := Submodule.span ℂ ((fun k => rt k f) '' (StandardMaximalCompactAdelic K (∑ i, m i) : Set _))
  have : FiniteDimensional ℂ N := fu
  have kV : ∀ k ∈ StandardMaximalCompactAdelic K _, rt k f ∈ V := fun k hk => rightTranslate_mem_of_fst_mem_compact s (mem_KA'.1 hk).1 hf
  have le : N ≤ V := Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact kV k hk)
  obtain ⟨S, h1, h2⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.interp N
  let e := S.equivFin.symm
  have key : ∀ k ∈ StandardMaximalCompactAdelic K _, ∑ a, f ((e a).1.1 * k) • P (slc (e a).1.2) = P (slc (rt k f)) := fun k hk => by
    rw [h2 (rt k f) (Submodule.subset_span ⟨k, hk, rfl⟩), map_sum, map_sum, ← Finset.sum_coe_sort S, ← e.sum_comp]
    simp only [map_smul]
    rfl
  obtain ⟨F, hF, eF⟩ := InducedModule.asEx InducedModule.grp InducedModule.finC ind0 K r m D.pos π S.card (fun a g => f ((e a).1.1 * g))
    (fun a => P (slc (e a).1.2)) (fun a => ⟨lf _, P_mem D (hV _ (le (h1 _ (e a).2))).2.2⟩) (fun κ hκ y l k hk => by
      obtain ⟨yk, d1⟩ := (pInv _ _ l).2.2 hκ
      rw [key _ (mul_mem hκ hk), key k hk, ← rightTranslate_rightTranslate_adelic, slice_rightTranslate (unipotentInvariant_rightTranslate (hV f hf).2.1 k) l, d1, one_smul,
        tensorOperator_rightTranslate D (fun i => (mem_KA'.1 (yk i)).1) (hV _ (kV k hk)).2.2])
  exact ⟨F, hF, fun k hk => (eF k hk).trans (key k hk)⟩
theorem rel_H (D : Dat π p P) (s : IsAdelicLieCompactSubmodule V) (hV : ∀ f ∈ V, Fin' f ∧ IsUnipotentRadicalInvariant₃ f ∧ slc f ∈ leviTensorSpace K m) {f F} (hf : f ∈ V)
    (a : Rel π P f F) (g) : Rel π P (rt ((1, g) : GK K _) f) (rt ((1, g) : GK K _) F) := by
  obtain ⟨gM, gL, gMul, g1, gC, dC, pMul, pInv, gKA, iw, -⟩ := InducedModule.grp K r m
  refine ⟨(ind0 K r m D.pos π).2.2.2.2.1 F a.1 g, fun k hk => ?_⟩
  obtain ⟨q, y, k₀, hk₀, l, e⟩ := iw ((1, k.2 * g) : GK K _)
  have t : ∀ (A : Type) [CommRing A], HasLeviBlocks (1 : GL (Fin (∑ i, m i)) A) (fun i => (1 : GL (Fin (m i)) A)) := fun A _ => by
    have := gM A 1
    rwa [map_one] at this
  let p' : GK K (∑ i, m i) := (1, q.2)
  let y' : AdelicLevi K m := fun i => (1, (y i).2)
  let k' : GK K (∑ i, m i) := (k.1, k₀.2)
  have l' : HasAdelicLeviComponent p' y' := ⟨fun w => t ℝ, fun w => t ℂ, l.2.2⟩
  have hk' : k' ∈ StandardMaximalCompactAdelic K _ := mem_KA'.2 ⟨(mem_KA'.1 hk).1, (mem_KA'.1 hk₀).2⟩
  have e' : k * ((1, g) : GK K _) = p' * k' :=
    Prod.ext (by simp [p', k']) (by simpa [p', k'] using congrArg Prod.snd e)
  rw [rightTranslate_rightTranslate_adelic, rightTranslate_rightTranslate_adelic, e', ← rightTranslate_rightTranslate_adelic, ← rightTranslate_rightTranslate_adelic, slice_rightTranslate (unipotentInvariant_rightTranslate (hV f hf).2.1 k') l', slice_rightTranslate (unipotentInvariant_rightTranslate (NI_of_mem_indM D.pos a.1) k') l',
    map_smul, tensorOperator_rightTranslate D (fun i => one_mem _) (hV _ (rightTranslate_mem_of_fst_mem_compact s (mem_KA'.1 hk').1 hf)).2.2, a.2 k' hk']
theorem rel_lie (D : Dat π p P) (s : IsAdelicLieCompactSubmodule V) (hV : ∀ f ∈ V, Fin' f ∧ IsUnipotentRadicalInvariant₃ f ∧ slc f ∈ leviTensorSpace K m)
    {𝕜 : Type} [RCLike 𝕜] {J : ∀ n, GLFin n 𝕜 →* GK K n} {R : ∀ n, GK K n →* GLFin n 𝕜}
    (pl : PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n)) (fl : ∀ n, IsLinearOneParameterFlow (J n))
    (sj : ∀ n (U : Submodule ℂ (Fa K n)), IsAdelicLieCompactSubmodule U → ∀ φ ∈ U, ∀ X, lieDerivativeAlong (J n) X φ ∈ U)
    (ej : ∀ n (U : Submodule ℂ (Fa K n)) T, Eqv U T → ∀ φ ∈ U, ∀ X, T (lieDerivativeAlong (J n) X φ) = lieDerivativeAlong (J n) X (T φ))
    {f F} (hf : f ∈ V) (a : Rel π P f F) (X) : Rel π P (lieDerivativeAlong (J _) X f) (lieDerivativeAlong (J _) X F) := by
  refine ⟨sj _ _ (InducedModule.asSt InducedModule.grp InducedModule.finC InducedModule.placeStructure_holds ind0 K r m D.pos π) F a.1 X, fun k hk => ?_⟩
  have b := rel_K D.pos a hk
  obtain ⟨v1, v2, v3⟩ := hV _ (rightTranslate_mem_of_fst_mem_compact s (mem_KA'.1 hk).1 hf)
  rw [InducedModule.Stab.rt_lieD_eq_lieD_conj_rt pl k X f, InducedModule.Stab.rt_lieD_eq_lieD_conj_rt pl k X F]
  exact slice_lieDeriv_eq D pl fl sj ej v1 (((ind0 K r m D.pos π).1 _).1 b.1).1 v2 (NI_of_mem_indM D.pos b.1) v3 b.2 _
theorem ex_T (D : Dat π p P) (s : IsAdelicLieCompactSubmodule V) (hV : ∀ f ∈ V, Fin' f ∧ IsUnipotentRadicalInvariant₃ f ∧ slc f ∈ leviTensorSpace K m) :
    ∃ T : Fa K (∑ i, m i) →ₗ[ℂ] Fa K (∑ i, m i), ∀ f ∈ V, Rel π P f (T f) := by
  choose t ht using fun f : V => rel_ex D s hV f.2
  let T₀ : V →ₗ[ℂ] Fa K (∑ i, m i) :=
    { toFun := t
      map_add' := fun a b => rel_uniq D.pos (ht (a + b)) (rel_add (ht a) (ht b))
      map_smul' := fun c a => rel_uniq D.pos (ht (c • a)) (rel_smul c (ht a)) }
  obtain ⟨T, hT⟩ := LinearMap.exists_extend T₀
  refine ⟨T, fun f hf => ?_⟩
  have : T f = t ⟨f, hf⟩ := LinearMap.congr_fun hT ⟨f, hf⟩
  rw [this]
  exact ht ⟨f, hf⟩
end AutomorphicRepComparison.V.FrobeniusReciprocity
namespace AutomorphicRepComparison.V
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open FrobeniusReciprocity
theorem frob : Frob := fun prj K _ _ r m π h V p P s hV hp ten => by
  have D : Dat π p P := ⟨h, fun i => (prj K _ (h i)).1, fun i => (prj K _ (h i)).2.1, fun i => (hp i).1,
    fun i => (hp i).2, ten⟩
  obtain ⟨T, hT⟩ := ex_T D s hV
  have pl := (InducedModule.placeStructure_holds K).1
  refine ⟨T, fun f hf => ?_, fun f hf => ⟨((ind0 K r m h π).1 _).1 (hT f hf).1, ?_⟩⟩
  · have lC : ∀ w X, T (lieDerivativeAlong (jC w) X f) = lieDerivativeAlong (jC w) X (T f) := fun w X =>
      rel_uniq h (hT _ (((s f hf).1.2 w).1 X))
        (rel_lie D s hV (J := fun n => jC (ι := Fin n) w) (R := fun n => InducedModule.complexPlaceProjection w) (pl.2 w) (fun _ => InducedModule.Stab.isLinearOneParameterFlow_complex w)
          (fun n U hU ψ hψ X => ((hU ψ hψ).1.2 w).1 X) (fun n U T e ψ hψ X => ((e ψ hψ).1.2 w).1 X) hf (hT f hf) X)
    refine ⟨⟨fun w X => rel_uniq h (hT _ ((s f hf).1.1 w X))
        (rel_lie D s hV (J := fun n => jR (ι := Fin n) w) (R := fun n => InducedModule.pRe w) (pl.1 w) (fun _ => InducedModule.Stab.isLinearOneParameterFlow_real w)
          (fun n U hU ψ hψ X => (hU ψ hψ).1.1 w X) (fun n U T e ψ hψ X => (e ψ hψ).1.1 w X) hf (hT f hf) X),
      fun w => ⟨lC w, fun X => by rw [InducedModule.lieD_comp_cj, InducedModule.lieD_comp_cj]; exact lC w _⟩⟩, fun k hk => ?_, fun g => ?_⟩
    · exact rel_uniq h (hT _ ((s f hf).2.1 k hk)) (rel_K h (hT f hf) (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨hk, one_mem _⟩))
    · exact rel_uniq h (hT _ ((s f hf).2.2 g)) (rel_H D s hV hf (hT f hf) g)
  · simpa only [InducedModule.Stab.rt_one_adelic] using (hT f hf).2 1 (one_mem _)
end AutomorphicRepComparison.V
end
end
