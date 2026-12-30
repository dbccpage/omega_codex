import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.UnitaryCartanBases
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
open Matrix UnitaryWhittaker Topology
open scoped ComplexOrder Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
variable {N : ℕ} (sg : Fin N → ℤˣ)
def rU : UC (Sg sg) →* ComplexFinMatrix N := (Units.coeHom (ComplexFinMatrix N)).comp (UC (Sg sg)).subtype
theorem unitaryMatrixRep_apply (x : UC (Sg sg)) : rU sg x = mat x := rfl
theorem span_U (Z : ComplexFinMatrix N) (hZ : Z ∈ gU sg) : ∃ (y : NoncompactBasisIndex sg → ℝ) (x : IK sg → ℝ),
    Z = ∑ i, y i • Y sg i + ∑ a, x a • X sg a := by
  have hZ' : InUnitaryLieAlgebra (Sg sg) Z := hZ
  refine ⟨fun i => cp sg i ((1 / 2 : ℝ) • (Z + Zᴴ)), fun a => ck sg a ((1 / 2 : ℝ) • (Z - Zᴴ)), ?_⟩
  rw [← eq_sum_noncompactBasis sg (dec_p sg hZ'), ← eq_sum_compactBasis sg (dec_k sg hZ')]
  exact dec
def symUOf (loc : ∀ V ∈ 𝓝 (0 : gU sg), {x | ∃ Z ∈ V, x = exU sg Z 1} ∈ 𝓝 (1 : UC (Sg sg)))
    (genK : ∀ k ∈ RealUnitaryMaximalCompact (Sg sg), k ∈ Subgroup.closure {x | ∃ (Z : gU sg) (t : ℝ) (y : IK sg → ℝ),
      Z.1 = ∑ a, y a • X sg a ∧ x = exU sg Z t})
    (genG : ∀ x, x ∈ Subgroup.closure {g | ∃ Z t, g = exU sg Z t}) :
    Sym (UC (Sg sg)) (ComplexFinMatrix N) (NoncompactBasisIndex sg) (IK sg) where
  r := rU sg
  emb := (mat_emb (hS sg)).isEmbedding
  g := gU sg
  ex := exU sg
  r_ex _ _ := rfl
  ad x X hX := ad_mem sg x hX
  K := RealUnitaryMaximalCompact (Sg sg)
  cpt := isCompact_realUnitaryMaximalCompact (hS sg)
  Y i := ⟨Y sg i, (noncompactBasis_mem sg i).inG sg⟩
  X a := ⟨X sg a, (compactBasis_inCompactSubalgebra sg a).inG sg⟩
  span Z hZ := span_U sg Z hZ
  adp := unitaryAdjointP sg
  adk := unitaryAdjointK sg
  adjointNoncompactEq k hk j := mul_noncompactBasis_eq_unitaryAdjointP sg hk j
  adjointCompactEq k hk b := mul_compactBasis_eq_unitaryAdjointK sg hk b
  adjointP_orthogonal k hk := adjointP_orthogonal sg hk
  adjointK_orthogonal k hk := adjointK_orthogonal sg hk
  exK a t := exU_K sg _ (compactBasis_inCompactSubalgebra sg a) t
  c := cU sg
  c_anti := c_anti sg
  brXY := bracket_compact_noncompact_basis sg
  brYY := bracket_noncompact_noncompact_basis sg
  genK := genK
  genG := genG
  loc := loc
  U := BoundedSymmetricDomain sg
  U_open := isOpen_boundedSymmetricDomain sg
  U_zero := zero_mem_boundedSymmetricDomain sg
  act := moebiusCoordinateAction sg
  actionSmooth x y hy := contDiffAt_moebiusCoordinateAction sg x hy
  act_mem x y hy := act_mem sg hy
  act_one y _ := act_one sg y
  act_mul x x' y hy := act_mul sg x x' hy
  act_K k hk y _ := act_K sg hk y
  act_Y i := act_Y sg i ⟨Y sg i, (noncompactBasis_mem sg i).inG sg⟩ rfl
  stab x h := act_stab sg h
  trans y hy := act_trans sg hy
  proper Q hQU hQ := proper_U sg hQU hQ
  θ := MulEquiv.refl _
  θ_cont := continuous_id
  θθ _ := rfl
  θK _ _ := rfl
  s := 1
  hs := Or.inl rfl
  θY i t := by simp
  ϑ := id
  contDiffOn_theta := contDiffOn_id
  ϑ_act _ := rfl
end UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
