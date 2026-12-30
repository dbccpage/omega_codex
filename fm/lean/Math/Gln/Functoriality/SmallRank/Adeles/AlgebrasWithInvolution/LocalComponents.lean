import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.Landherr
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
section

open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE cO)

set_option linter.unusedSectionVars false
noncomputable section

namespace UnitaryBaseChange.LandherrOddDegree
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {n : ℕ}

variable (n) in
def J0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℤ := Matrix.reindex (ixE n) (ixE n) (OddFormMatrix n ℤ)

theorem J0_tr : (J0 n)ᵀ = J0 n := by
  have := UnitaryLift.oddFormMatrix_conjTranspose (n := n) (A := ℤ)
  rw [conjTranspose_eq_transpose_of_trivial] at this
  rw [J0, transpose_reindex, this]

theorem J0_sq : J0 n * J0 n = 1 := by
  rw [J0, ← reindexAlgEquiv_apply ℤ ℤ, ← map_mul, UnitaryLift.oddFormMatrix_mul_self, map_one]

theorem jT_submatrix_eq_SG (w : Pl E) : (jT (J0 n) w).submatrix (ixE n) (ixE n) = OddFormMatrix n (DefiniteUnitaryGroup.Ew E w) := by
  rw [jT, J0, RingHom.mapMatrix_apply, reindex_apply, submatrix_map, submatrix_submatrix]
  simp only [Equiv.symm_comp_self, submatrix_id_id]
  simp [UnitaryLift.OddFormMatrix, UnitaryLift.EvenFormMatrix, fromBlocks_map]

variable {S : Finset (Pl E)} (ψ : ∀ w, w ∉ S → DefiniteUnitaryGroup.Spl B (2 * n + 1) w)

def localComponentMatrix (v : V E) (hv : ∀ w ∈ v.1, w ∉ S) (y : FiniteAdelicAlgebra E B) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v) :=
  Matrix.of fun a b u => ψ u.1 (hv _ u.2) (DefiniteUnitaryGroup.pr B u.1 y) (ixE n a) (ixE n b)

theorem localComponentMatrix_map_evO (v : V E) (hv : ∀ w ∈ v.1, w ∉ S) (y : FiniteAdelicAlgebra E B) (u : Ov v) :
    (localComponentMatrix ψ v hv y).map (evO u) = (ψ u.1 (hv _ u.2) (DefiniteUnitaryGroup.pr B u.1 y)).submatrix (ixE n) (ixE n) := rfl

theorem mat_ext {v : V E} {M M' : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)} (h : ∀ u : Ov v, M.map (evO u) = M'.map (evO u)) :
    M = M' := Matrix.ext fun a b => funext fun u => congrFun (congrFun (h u) a) b

def rho (v : V E) (hv : ∀ w ∈ v.1, w ∉ S) : FiniteAdelicAlgebra E B →+* MatrixAlgebraWithInvolution₂ n (SemilocalCompletion v) where
  toFun := localComponentMatrix ψ v hv
  map_one' := mat_ext fun u => by
    rw [localComponentMatrix_map_evO, map_one]
    refine Matrix.ext fun a b => ?_
    change _ = evO u ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b)
    rw [submatrix_apply, map_one, Matrix.one_apply, Matrix.one_apply]
    by_cases h : a = b
    · rw [if_pos (congrArg _ h), if_pos h, map_one]
    · rw [if_neg ((ixE n).injective.ne h), if_neg h, map_zero]
  map_mul' y z := mat_ext fun u => by
    change _ = (localComponentMatrix ψ v hv y * localComponentMatrix ψ v hv z).map (evO u)
    rw [Matrix.map_mul, localComponentMatrix_map_evO, localComponentMatrix_map_evO, localComponentMatrix_map_evO, map_mul, map_mul, submatrix_mul_equiv]
  map_zero' := mat_ext fun u => by
    rw [localComponentMatrix_map_evO, map_zero, map_zero]
    exact Matrix.ext fun a b => by
      change _ = evO u ((0 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b)
      rw [submatrix_apply, Matrix.zero_apply, Matrix.zero_apply, map_zero]
  map_add' y z := mat_ext fun u => by
    change _ = (localComponentMatrix ψ v hv y + localComponentMatrix ψ v hv z).map (evO u)
    rw [Matrix.map_add _ (map_add _), localComponentMatrix_map_evO, localComponentMatrix_map_evO, localComponentMatrix_map_evO, map_add, map_add]; rfl

def prV (v : V E) (hv : ∀ w ∈ v.1, w ∉ S) : FiniteAdelicUnits₃ E B →* LocalInvolutionMatrixUnits n v := Units.map (rho ψ v hv).toMonoidHom

theorem reindex_prV_map_evO (v : V E) (hv : ∀ w ∈ v.1, w ∉ S) (w : Ov v) (x : FiniteAdelicUnits₃ E B) :
    Matrix.reindex (ixE n) (ixE n) ((prV ψ v hv x).val.m.map (evO w)) = ψ w.1 (hv _ w.2) (prW w.1 x).val := by
  refine Matrix.ext fun i j => ?_
  rw [reindex_apply, submatrix_apply, Matrix.map_apply]
  change (ψ w.1 _ _) ((ixE n) ((ixE n).symm i)) ((ixE n) ((ixE n).symm j)) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl

theorem SG_map_ringHom {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') : (OddFormMatrix n A).map f = OddFormMatrix n A' := by
  simp [UnitaryLift.OddFormMatrix, UnitaryLift.EvenFormMatrix, fromBlocks_map]

theorem prV_star (hrel : ∀ w hw u (h : conjPlace E w = u) hu x, ψ u hu (DefiniteUnitaryGroup.localDagger (UnitaryLift.cA E) h x) =
      jT (J0 n) u * ((ψ w hw x).map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h))ᵀ * jT (J0 n) u)
    (v : V E) (hv : ∀ w ∈ v.1, w ∉ S) (x : FiniteAdelicUnits₃ E B) : prV ψ v hv (star x) = star (prV ψ v hv x) := by
  refine Units.ext (mat_ext fun u => ?_)
  change (localComponentMatrix ψ v hv (star x.val)).map (evO u) = (OddFormMatrix n (SemilocalCompletion v) * (localComponentMatrix ψ v hv x.val)ᴴ * OddFormMatrix n (SemilocalCompletion v)).map (evO u)
  have hc : ((localComponentMatrix ψ v hv x.val)ᴴ).map (evO u) = (((ψ _ (hv _ (cO u).2) (DefiniteUnitaryGroup.pr B (conjPlace E u.1) x.val)).map
      (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) (cPl_cPl u.1)))ᵀ).submatrix (ixE n) (ixE n) := Matrix.ext fun a b => rfl
  rw [localComponentMatrix_map_evO, star_eq_dag_adc, DefiniteUnitaryGroup.pr_dagger_eq_localDagger (UnitaryLift.cA E) (cPl_cPl u.1)]
  refine (congrArg (fun M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (DefiniteUnitaryGroup.Ew E u.1) => M.submatrix (ixE n) (ixE n))
    (hrel _ (hv _ (cO u).2) u.1 (cPl_cPl u.1) (hv _ u.2) _)).trans ?_
  rw [Matrix.map_mul, Matrix.map_mul, hc, SG_map_ringHom, ← jT_submatrix_eq_SG, submatrix_mul_equiv, submatrix_mul_equiv]
  rfl

end UnitaryBaseChange.LandherrOddDegree
end
end
section

open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE cO cP)

set_option linter.unusedSectionVars false

namespace UnitaryBaseChange
open LandherrOddDegree

def FrameEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (B : Type) [DivisionRing B]
  [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B], Algebra.IsCentral E B →
  Module.finrank E B = (2 * n + 1) ^ 2 → UnitaryLift.Unr E → ∀ S : Finset (Pl E), (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) →
  (∀ w ∈ S, ∀ x : LocalisedAlgebra B w, x ≠ 0 → IsUnit x) → (∀ w ∉ S, Nonempty (DefiniteUnitaryGroup.Spl B (2 * n + 1) w)) →
  ∃ (F : DefiniteUnitaryGroup.Frame (2 * n + 1) B (UnitaryLift.cA E) S) (Z : Fr E n B), DefiniteUnitaryGroup.FrameFacts F ∧ Z.SB = S ∧
    (∀ w (hw : w ∉ Z.SB) (hw' : w ∉ S), Z.ψ w hw = F.ψ w hw') ∧
    (∀ w x, x ∈ Z.K w ↔ (x : LocalisedAlgebra B w) ∈ F.O w ∧ ((x⁻¹ : (LocalisedAlgebra B w)ˣ) : LocalisedAlgebra B w) ∈ F.O w) ∧
    ∀ w (hw : w ∉ S) u (h : conjPlace E w = u) (hu : u ∉ S) x, F.ψ u hu (DefiniteUnitaryGroup.localDagger (UnitaryLift.cA E) h x) =
      jT (J0 n) u * ((F.ψ w hw x).map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h)).transpose * jT (J0 n) u

noncomputable def frOf {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {B : Type} [DivisionRing B]
    [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] [Algebra.IsCentral E B]
    (hdim : Module.finrank E B = (2 * n + 1) ^ 2) {S : Finset (Pl E)} (hSsp : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hdiv : ∀ w ∈ S, ∀ x : LocalisedAlgebra B w, x ≠ 0 → IsUnit x) (F : DefiniteUnitaryGroup.Frame (2 * n + 1) B (UnitaryLift.cA E) S)
    (hNrd : DefiniteUnitaryGroup.ReducedNormProperties (2 * n + 1) E B)
    (hrel : ∀ w (hw : w ∉ S) u (h : conjPlace E w = u) (hu : u ∉ S) x, F.ψ u hu (DefiniteUnitaryGroup.localDagger (UnitaryLift.cA E) h x) =
      jT (J0 n) u * ((F.ψ w hw x).map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h)).transpose * jT (J0 n) u) : Fr E n B where
  SB := S
  Conj_ne_and_conj_mem := hSsp
  div := hdiv
  ψ := F.ψ
  K := LocalOrderUnits F
  K_spl := mem_KU_iff_map_mem_integralGL F
  K_div w hw x := mem_KU_iff_norm_eq_one_of_division F (by omega) hdim hNrd hw (hdiv w hw) x
  K_open := isOpen_localOrderUnits F
  K_cpt := isCompact_localOrderUnits F
  pr := prV F.ψ
  projectionStar := prV_star F.ψ hrel
  pr_eq := reindex_prV_map_evO F.ψ
  K_star w x hx := prU_mem_KU_conj_place_of_dag F w ((Units.coe_star x).trans (star_eq_dag_adc _))
    (by rw [← star_inv, Units.coe_star, star_eq_dag_adc]) hx
  star_loc w x y h := prU_conj_place_eq_of_dag w ((Units.coe_star x).trans (star_eq_dag_adc _))
    ((Units.coe_star y).trans (star_eq_dag_adc _)) h
  cont := continuous_prU
  ext x y h := prU_ext h
  ae := eventually_prU_mem_localOrderUnits F
  glue := exists_prU_eq_of_eventually_mem F
  inc := localUnitsToAdelicUnits
  inc_cont := continuous_localUnitsToAdelicUnits
  inc_self := prU_localUnitsToAdelicUnits_self
  inc_ne w x u h := prU_localUnitsToAdelicUnits_of_ne h x
  lev := isOpen_isCompact_adelic_level F
  nhd := exists_finset_nhds_one_prU F

theorem frameEx : FrameEx := by
  intro E _ _ _ n B _ _ _ _ _ descentField1 hdim unr S hSsp hdiv hspl
  have hN0 : 0 < 2 * n + 1 := by omega
  obtain ⟨F, hrel⟩ := mkFrame (UnitaryLift.cA E) hN0 ⟨n, by ring⟩ unr descentField1 hdim hSsp hdiv hspl J0_tr J0_sq
  have hNrd := reducedNormStatement_holds (2 * n + 1) E B hN0 descentField1 hdim
  exact ⟨F, frOf hdim hSsp hdiv F hNrd hrel, F.facts, rfl, fun _ _ _ => rfl, fun w x => mem_localOrderUnits_iff F x, hrel⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]

theorem UU_eq_U_adc : (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E B) : Subgroup (FiniteAdelicUnits₃ E B)) = DefiniteUnitaryGroup.U B (DefiniteUnitaryGroup.adc (UnitaryLift.cA E)) := by
  ext g
  rw [DefiniteUnitaryGroup.mem_U]
  change star g * g = 1 ↔ _
  rw [Units.ext_iff, Units.val_mul, Units.coe_star, star_eq_dag_adc, Units.val_one]

noncomputable def finAdelicUnitaryEquiv : FiniteAdelicUnitaryGroup₃ E B ≃ₜ* DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA E) where
  toMulEquiv := MulEquiv.subgroupCongr UU_eq_U_adc
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val _

theorem finAdelicUnitaryEquiv_val (g : FiniteAdelicUnitaryGroup₃ E B) : ((finAdelicUnitaryEquiv g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA E)) : (Ad E ⊗[E] B)ˣ) = g.1 := rfl

end UnitaryBaseChange

end
