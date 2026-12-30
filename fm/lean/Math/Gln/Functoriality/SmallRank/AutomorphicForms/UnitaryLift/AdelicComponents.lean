import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.PlacesAndProducts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ModuliOfLinearMaps
import Gln.Functoriality.SmallRank.LFunctions.UnitarySections.Admissibility
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.LaurentMatrices
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem mat_finitePlaceProj (g : AdelicOddUnitary E n) : mat (pV v g) = (mat g).map (prA v) := rfl
theorem val_complexPlaceProj (w) (g : AdelicOddUnitary E n) : (archimedeanProjection w g).1.val = (mat g).map (eC w) := rfl
theorem continuous_finitePlaceProj (v : V E) : Continuous (pV (n := n) v) := continuous_unitaryGroupMap (adeleProjection_star v) (oddFormMatrix_map _) (continuous_semilocalProj v)
theorem continuous_evenFinitePlaceProjection₂ (v : V E) : Continuous (evenFinitePlaceProjection (n := n) v) := continuous_unitaryGroupMap (adeleProjection_star v) (evenFormMatrix_map _) (continuous_semilocalProj v)
theorem continuous_complexPlaceProj (w : AutomorphicRepresentationsGL.CP E) : Continuous (archimedeanProjection (n := n) w) := continuous_unitaryGroupMap (eC_map_star w) (oddFormMatrix_map _) (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w)
theorem adelicMatrix_ext {ι κ : Type} {X Y : Matrix ι κ (AdeleRingProduct E)} (h : ∀ v, X.map (prA v) = Y.map (prA v))
    (h' : ∀ w, X.map (eC w) = Y.map (eC w)) : X = Y := Matrix.ext fun a b =>
  adele_ext_semilocal (fun v => congrFun (congrFun (h v) a) b) fun w => congrFun (congrFun (h' w) a) b
theorem adelicUnitary_ext {g h : AdelicOddUnitary E n} (e : ∀ v, pV v g = pV v h) (e' : ∀ w, archimedeanProjection w g = archimedeanProjection w h) : g = h :=
  unitaryGroup_ext_mat (adelicMatrix_ext (fun v => congrArg mat (e v)) fun w => congrArg (fun x : RealOddUnitary n => x.1.val) (e' w))
theorem eventually_finiteProj_mem_oddIntegralSubgroup (g : AdelicOddUnitary E n) : ∀ᶠ v in cofinite, pV v g ∈ OddUnitaryIntegralPoints n v :=
  (eventually_all.2 fun a => eventually_all.2 fun b => eventually_norm_semilocalProj_le_one (mat g a b)).mono fun v h => mem_oddUnitaryIntegralPoints_iff.2 h
theorem finitePlaceProj_emb (h : AdelicEvenUnitary E n) : pV v (emb h) = emb (evenFinitePlaceProjection v h) := mapOddUnitary_emb _ _ h
theorem whittakerArg_finitePlaceProj (g : AdelicOddUnitary E n) : whittakerArgument (pV v g) = prA v (whittakerArgument g) := whittakerArg_mapOddUnitary _ _ g
theorem whittakerArg_complexPlaceProj (w) (g : AdelicOddUnitary E n) : whittakerArgument (A := ℂ) (archimedeanProjection w g) = eC w (whittakerArgument g) := whittakerArg_mapOddUnitary _ _ g
theorem adelicMatrix_unitary_of_components {M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (AdeleRingProduct E)} (h : ∀ v, ∃ g : LocalOddUnitary n v, M.map (prA v) = mat g)
    (h' : ∀ w, ∃ g : GG n ℂ, M.map (eC w) = mat g) : M * OddFormMatrix n _ * Mᴴ = OddFormMatrix n _ := adelicMatrix_ext
  (fun v => by
    obtain ⟨g, e⟩ := h v
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (adeleProjection_star v), e, oddFormMatrix_map, mat_form])
  fun w => by
    obtain ⟨g, e⟩ := h' w
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (eC_map_star w), e, oddFormMatrix_map, mat_form]
theorem map_one_add {A B ι : Type} [CommRing A] [CommRing B] [DecidableEq ι] (f : AdeleRingProduct E →+* B) (s : A → AdeleRingProduct E)
    (g : Matrix ι ι A) : (1 + (g - 1).map s).map f = 1 + (g - 1).map (f ∘ s) := by
  ext a b; simp [one_apply, apply_ite f]
theorem map_prA_one_add_map_sA_self (g : LocalOddUnitary n v) : (1 + (mat g - 1).map (sA v)).map (prA v) = mat g := by
  rw [map_one_add]; ext a b; simp [semilocalProj_semilocalIncl]
theorem map_prA_one_add_map_sA_of_ne (g : LocalOddUnitary n v) {v'} (h : v' ≠ v) : (1 + (mat g - 1).map (sA v)).map (prA v') = 1 := by
  rw [map_one_add]; ext a b; simp [semilocalProj_semilocalIncl_of_ne h]
theorem map_eC_one_add_map_sA (g : LocalOddUnitary n v) (w) : (1 + (mat g - 1).map (sA v)).map (eC w) = 1 := by
  rw [map_one_add]; ext a b; simp [eC_sA_eq_zero]
def jV' (v : V E) (g : LocalOddUnitary n v) : AdelicOddUnitary E n := mkU oddFormMatrix_mul_self (1 + (mat g - 1).map (sA v)) (adelicMatrix_unitary_of_components
  (fun v' => by
    by_cases h : v' = v
    · subst h; exact ⟨g, map_prA_one_add_map_sA_self g⟩
    · exact ⟨1, map_prA_one_add_map_sA_of_ne g h⟩) fun w => ⟨1, map_eC_one_add_map_sA g w⟩)
theorem finiteIncl_components (g : LocalOddUnitary n v) : pV v (finitePlaceInclusion v g) = g ∧ (∀ v' ≠ v, pV v' (finitePlaceInclusion v g) = 1) ∧ ∀ w, archimedeanProjection w (finitePlaceInclusion v g) = 1 :=
  Classical.epsilon_spec (p := fun y => pV v y = g ∧ (∀ v' ≠ v, pV v' y = 1) ∧ ∀ w, archimedeanProjection w y = 1)
    ⟨jV' v g, unitaryGroup_ext_mat (map_prA_one_add_map_sA_self g), fun v' h => unitaryGroup_ext_mat (map_prA_one_add_map_sA_of_ne g h), fun w => Subtype.ext (Units.ext (map_eC_one_add_map_sA g w))⟩
@[simp] theorem finiteProj_finiteIncl (g : LocalOddUnitary n v) : pV v (finitePlaceInclusion v g) = g := (finiteIncl_components g).1
theorem finiteProj_finiteIncl_of_ne {v' : V E} (h : v' ≠ v) (g : LocalOddUnitary n v) : pV v' (finitePlaceInclusion v g) = 1 := (finiteIncl_components g).2.1 v' h
@[simp] theorem complexProj_finiteIncl (w) (g : LocalOddUnitary n v) : archimedeanProjection w (finitePlaceInclusion v g) = 1 := (finiteIncl_components g).2.2 w
theorem eq_finitePlaceIncl_of_components {y : AdelicOddUnitary E n} {g : LocalOddUnitary n v} (h1 : pV v y = g) (h2 : ∀ v' ≠ v, pV v' y = 1) (h3 : ∀ w, archimedeanProjection w y = 1) :
    y = finitePlaceInclusion v g := adelicUnitary_ext (fun v' => by
  by_cases h : v' = v
  · subst h; rw [h1, finiteProj_finiteIncl]
  · rw [h2 v' h, finiteProj_finiteIncl_of_ne h]) fun w => by rw [h3, complexProj_finiteIncl]
theorem mat_finitePlaceIncl (g : LocalOddUnitary n v) : mat (finitePlaceInclusion v g) = 1 + (mat g - 1).map (sA v) := by
  rw [← eq_finitePlaceIncl_of_components (y := jV' v g) (unitaryGroup_ext_mat (map_prA_one_add_map_sA_self g)) (fun v' h => unitaryGroup_ext_mat (map_prA_one_add_map_sA_of_ne g h))
    fun w => Subtype.ext (Units.ext (map_eC_one_add_map_sA g w))]; rfl
theorem finitePlaceIncl_mul (g h : LocalOddUnitary n v) : finitePlaceInclusion v (g * h) = finitePlaceInclusion v g * finitePlaceInclusion v h :=
  (eq_finitePlaceIncl_of_components (by simp) (fun v' e => by simp [finiteProj_finiteIncl_of_ne e]) (by simp)).symm
@[simp] theorem finiteIncl_one : finitePlaceInclusion v (1 : LocalOddUnitary n v) = 1 := (eq_finitePlaceIncl_of_components (by simp) (by simp) (by simp)).symm
def finitePlaceInclusionHom (v : V E) : LocalOddUnitary n v →* AdelicOddUnitary E n := ⟨⟨finitePlaceInclusion v, finiteIncl_one⟩, finitePlaceIncl_mul⟩
@[simp] theorem finitePlaceInclusionHom_apply (g : LocalOddUnitary n v) : finitePlaceInclusionHom v g = finitePlaceInclusion v g := rfl
theorem finiteIncl_inv (g : LocalOddUnitary n v) : finitePlaceInclusion v g⁻¹ = (finitePlaceInclusion v g)⁻¹ := (finitePlaceInclusionHom v).map_inv g
theorem continuous_finitePlaceIncl (v : V E) : Continuous (finitePlaceInclusion (n := n) v) := continuous_unitaryGroupOfForm_of_matrix oddFormMatrix_mul_self (by
  simp only [mat_finitePlaceIncl]
  exact continuous_const.add ((mat_cont.sub continuous_const).matrix_map sA_cont))
theorem mul_finiteIncl_comm_of_finiteProj_comm {g : LocalOddUnitary n v} {y : AdelicOddUnitary E n} (h : pV v y * g = g * pV v y) : y * finitePlaceInclusion v g = finitePlaceInclusion v g * y :=
  adelicUnitary_ext (fun v' => by
    by_cases e : v' = v
    · subst e; simpa using h
    · simp [finiteProj_finiteIncl_of_ne e]) (by simp)
theorem finiteIncl_comm_of_ne {v' : V E} (h : v' ≠ v) (g : LocalOddUnitary n v) (g' : LocalOddUnitary n v') : finitePlaceInclusion v' g' * finitePlaceInclusion v g = finitePlaceInclusion v g * finitePlaceInclusion v' g' :=
  mul_finiteIncl_comm_of_finiteProj_comm (by simp [finiteProj_finiteIncl_of_ne h.symm])
theorem mul_finitePlaceIncl_eq_conj_mul (y : AdelicOddUnitary E n) (g : LocalOddUnitary n v) : y * finitePlaceInclusion v g = finitePlaceInclusion v (pV v y * g * (pV v y)⁻¹) * y :=
  adelicUnitary_ext (fun v' => by
    by_cases e : v' = v
    · subst e; simp
    · simp [finiteProj_finiteIncl_of_ne e]) (by simp)
theorem mem_finiteAdelicSubgroup {g : AdelicOddUnitary E n} : g ∈ FiniteAdelicSubgroup E n ↔ ∀ w, archimedeanProjection w g = 1 := by simp [FiniteAdelicSubgroup, Subgroup.mem_iInf]
theorem mem_archimedeanUnitarySubgroup_iff {g : AdelicOddUnitary E n} : g ∈ ArchimedeanUnitarySubgroup E n ↔ ∀ v, pV v g = 1 := by simp [ArchimedeanUnitarySubgroup, Subgroup.mem_iInf]
theorem finiteIncl_mem_finiteAdelicSubgroup (g : LocalOddUnitary n v) : finitePlaceInclusion v g ∈ FiniteAdelicSubgroup E n := mem_finiteAdelicSubgroup.2 fun w => complexProj_finiteIncl w g
theorem fin_inf_comm {g h : AdelicOddUnitary E n} (hg : g ∈ FiniteAdelicSubgroup E n) (hh : h ∈ ArchimedeanUnitarySubgroup E n) : g * h = h * g :=
  adelicUnitary_ext (by simp [mem_archimedeanUnitarySubgroup_iff.1 hh]) (by simp [mem_finiteAdelicSubgroup.1 hg])
theorem sA_zero : sA v 0 = 0 := by simp [sA, Prod.mk_zero_zero]
theorem mem_adelic_unitaryRadical_iff {wt : OddUnitaryIndex n → ℤ} {g : AdelicOddUnitary E n} : g ∈ unitaryUnipotentRadical (OddFormMatrix n _) wt ↔
    (∀ v, pV v g ∈ unitaryUnipotentRadical (OddFormMatrix n _) wt) ∧ ∀ w, (archimedeanProjection w g : GG n ℂ) ∈ unitaryUnipotentRadical (OddFormMatrix n ℂ) wt :=
  ⟨fun h => ⟨fun v => mapUnitary_mem_unitaryRadical _ (adeleProjection_star v) (oddFormMatrix_map _) h, fun w => mapUnitary_mem_unitaryRadical _ (eC_map_star w) (oddFormMatrix_map _) h⟩,
    fun h => mem_unitaryRadical_iff.2 fun a b e => adele_ext_semilocal
      (fun v => (mem_unitaryRadical_iff.1 (h.1 v) a b e).trans (by simp [one_apply, apply_ite (prA v)]))
      fun w => (mem_unitaryRadical_iff.1 (h.2 w) a b e).trans (by simp [one_apply, apply_ite (eC w)])⟩
theorem finiteIncl_mem_radU_iff {wt : OddUnitaryIndex n → ℤ} {g : LocalOddUnitary n v} : finitePlaceInclusion v g ∈ unitaryUnipotentRadical (OddFormMatrix n _) wt ↔ g ∈ unitaryUnipotentRadical (OddFormMatrix n _) wt := by
  rw [mem_adelic_unitaryRadical_iff]
  refine ⟨fun h => by simpa using h.1 v, fun h => ⟨fun v' => ?_, fun w => by rw [complexProj_finiteIncl]; exact one_mem _⟩⟩
  by_cases e : v' = v
  · subst e; simpa using h
  · rw [finiteProj_finiteIncl_of_ne e]; exact one_mem _
theorem whittakerArg_finitePlaceIncl (g : LocalOddUnitary n v) : whittakerArgument (finitePlaceInclusion v g) = sA v (whittakerArgument g) := adele_ext_semilocal (fun v' => by
  by_cases e : v' = v
  · subst e; rw [← whittakerArg_finitePlaceProj, finiteProj_finiteIncl, semilocalProj_semilocalIncl]
  · rw [← whittakerArg_finitePlaceProj, finiteProj_finiteIncl_of_ne e, semilocalProj_semilocalIncl_of_ne e, whittakerArg_one₂]) fun w => by
  rw [← whittakerArg_complexPlaceProj, complexProj_finiteIncl, eC_sA_eq_zero]; exact whittakerArg_one₂
theorem UnramifiedTraceCharacter.adelicChar_whittakerArg_finitePlaceIncl (ψ : UnramifiedTraceCharacter E) (g : LocalOddUnitary n v) : ψ.χ (whittakerArgument (finitePlaceInclusion v g)) = semilocalAddChar₂ (ψ.at v) (whittakerArgument g) := by
  rw [whittakerArg_finitePlaceIncl, ψ.χ_sA]
variable {w : AutomorphicRepresentationsGL.CP E}
theorem map_eC_one_add_map_sC_self (g : RealOddUnitary n) : (1 + (g.1.val - 1).map (sC w)).map (eC w) = g.1.val := by
  rw [map_one_add]; ext a b; simp [eC_sC_self]
theorem map_eC_one_add_map_sC_of_ne (g : RealOddUnitary n) {w'} (h : w' ≠ w) : (1 + (g.1.val - 1).map (sC w)).map (eC w') = 1 := by
  rw [map_one_add]; ext a b; simp [eC_sC_of_ne h]
theorem map_prA_one_add_map_sC (g : RealOddUnitary n) (v) : (1 + (g.1.val - 1).map (sC w)).map (prA v) = 1 := by
  rw [map_one_add]; ext a b; simp [semilocalProj_complexIncl]
def jC' (w : AutomorphicRepresentationsGL.CP E) (g : RealOddUnitary n) : AdelicOddUnitary E n := mkU oddFormMatrix_mul_self (1 + (g.1.val - 1).map (sC w)) (adelicMatrix_unitary_of_components
  (fun v => ⟨1, map_prA_one_add_map_sC g v⟩) fun w' => by
    by_cases h : w' = w
    · subst h; exact ⟨g, map_eC_one_add_map_sC_self g⟩
    · exact ⟨1, map_eC_one_add_map_sC_of_ne g h⟩)
theorem jC'_spec (g : RealOddUnitary n) : archimedeanProjection w (jC' w g) = g ∧ (∀ w' ≠ w, archimedeanProjection w' (jC' w g) = 1) ∧ ∀ v, pV v (jC' w g) = 1 :=
  ⟨Subtype.ext (Units.ext (map_eC_one_add_map_sC_self g)), fun w' h => Subtype.ext (Units.ext (map_eC_one_add_map_sC_of_ne g h)), fun v => unitaryGroup_ext_mat (map_prA_one_add_map_sC g v)⟩
theorem complexIncl_components (g : RealOddUnitary n) : archimedeanProjection w (archimedeanInclusion₂ w g) = g ∧ (∀ w' ≠ w, archimedeanProjection w' (archimedeanInclusion₂ w g) = 1) ∧ ∀ v, pV v (archimedeanInclusion₂ w g) = 1 :=
  Classical.epsilon_spec (p := fun y => archimedeanProjection w y = g ∧ (∀ w' ≠ w, archimedeanProjection w' y = 1) ∧ ∀ v, pV v y = 1) ⟨_, jC'_spec g⟩
@[simp] theorem complexProj_complexIncl (g : RealOddUnitary n) : archimedeanProjection w (archimedeanInclusion₂ w g) = g := (complexIncl_components g).1
theorem complexProj_complexIncl_of_ne {w' : AutomorphicRepresentationsGL.CP E} (h : w' ≠ w) (g : RealOddUnitary n) : archimedeanProjection w' (archimedeanInclusion₂ w g) = 1 := (complexIncl_components g).2.1 w' h
@[simp] theorem finiteProj_complexIncl (v) (g : RealOddUnitary n) : pV v (archimedeanInclusion₂ w g) = 1 := (complexIncl_components g).2.2 v
theorem eq_complexPlaceIncl_of_components {y : AdelicOddUnitary E n} {g : RealOddUnitary n} (h1 : archimedeanProjection w y = g) (h2 : ∀ w' ≠ w, archimedeanProjection w' y = 1) (h3 : ∀ v, pV v y = 1) :
    y = archimedeanInclusion₂ w g := adelicUnitary_ext (fun v => by rw [h3, finiteProj_complexIncl]) fun w' => by
  by_cases h : w' = w
  · subst h; rw [h1, complexProj_complexIncl]
  · rw [h2 w' h, complexProj_complexIncl_of_ne h]
theorem mat_complexPlaceIncl (g : RealOddUnitary n) : mat (archimedeanInclusion₂ w g) = 1 + (g.1.val - 1).map (sC w) := by
  rw [← eq_complexPlaceIncl_of_components (jC'_spec g).1 (jC'_spec g).2.1 (jC'_spec g).2.2]; rfl
theorem complexPlaceIncl_mul (g h : RealOddUnitary n) : archimedeanInclusion₂ w (g * h) = archimedeanInclusion₂ w g * archimedeanInclusion₂ w h :=
  (eq_complexPlaceIncl_of_components (by simp) (fun w' e => by simp [complexProj_complexIncl_of_ne e]) (by simp)).symm
@[simp] theorem complexIncl_one : archimedeanInclusion₂ w (1 : RealOddUnitary n) = 1 := (eq_complexPlaceIncl_of_components (by simp) (by simp) (by simp)).symm
def complexPlaceInclusionHom (w : AutomorphicRepresentationsGL.CP E) : RealOddUnitary n →* AdelicOddUnitary E n := ⟨⟨archimedeanInclusion₂ w, complexIncl_one⟩, complexPlaceIncl_mul⟩
@[simp] theorem complexPlaceInclusionHom_apply (g : RealOddUnitary n) : complexPlaceInclusionHom w g = archimedeanInclusion₂ w g := rfl
theorem complexIncl_inv (g : RealOddUnitary n) : archimedeanInclusion₂ w g⁻¹ = (archimedeanInclusion₂ w g)⁻¹ := (complexPlaceInclusionHom w).map_inv g
theorem continuous_complexPlaceIncl (w : AutomorphicRepresentationsGL.CP E) : Continuous (archimedeanInclusion₂ (n := n) w) := continuous_unitaryGroupOfForm_of_matrix oddFormMatrix_mul_self (by
  simp only [mat_complexPlaceIncl]
  exact continuous_const.add
    (((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).matrix_map (sC_cont w)))
theorem complexIncl_mem_Ginf (g : RealOddUnitary n) : archimedeanInclusion₂ w g ∈ ArchimedeanUnitarySubgroup E n := mem_archimedeanUnitarySubgroup_iff.2 fun v => finiteProj_complexIncl v g
theorem mul_complexIncl_comm_of_complexProj_comm {g : RealOddUnitary n} {y : AdelicOddUnitary E n} (h : archimedeanProjection w y * g = g * archimedeanProjection w y) : y * archimedeanInclusion₂ w g = archimedeanInclusion₂ w g * y :=
  adelicUnitary_ext (by simp) fun w' => by
    by_cases e : w' = w
    · subst e; simpa using h
    · simp [complexProj_complexIncl_of_ne e]
theorem complexPlaceIncl_comm {w' : AutomorphicRepresentationsGL.CP E} (h : w' ≠ w) (g g' : RealOddUnitary n) : archimedeanInclusion₂ w' g' * archimedeanInclusion₂ w g = archimedeanInclusion₂ w g * archimedeanInclusion₂ w' g' :=
  mul_complexIncl_comm_of_complexProj_comm (by simp [complexProj_complexIncl_of_ne h.symm])
theorem finiteIncl_complexIncl_comm (g : LocalOddUnitary n v) (g' : RealOddUnitary n) : finitePlaceInclusion v g * archimedeanInclusion₂ w g' = archimedeanInclusion₂ w g' * finitePlaceInclusion v g := mul_complexIncl_comm_of_complexProj_comm (by simp)
theorem whittakerArg_complexPlaceIncl (g : RealOddUnitary n) : whittakerArgument (archimedeanInclusion₂ w g) = sC w (whittakerArgument (A := ℂ) g) := adele_ext_semilocal
  (fun v => by rw [← whittakerArg_finitePlaceProj, finiteProj_complexIncl, semilocalProj_complexIncl, whittakerArg_one₂]) fun w' => by
  by_cases e : w' = w
  · subst e; rw [← whittakerArg_complexPlaceProj, complexProj_complexIncl, eC_sC_self]
  · rw [← whittakerArg_complexPlaceProj, complexProj_complexIncl_of_ne e, eC_sC_of_ne e]; exact whittakerArg_one₂
theorem UnramifiedTraceCharacter.adelicChar_whittakerArg_complexPlaceIncl (ψ : UnramifiedTraceCharacter E) (g : RealOddUnitary n) : ψ.χ (whittakerArgument (archimedeanInclusion₂ w g)) = ψ.re w g := by rw [whittakerArg_complexPlaceIncl]; rfl
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem lc_int {W : LocalOddUnitary n v → ℂ} (hW : FSmooth W) {F : LocalEvenUnitary n v → FnL n v} (hF : FSmooth F) :
    IsLocallyConstant fun h : LocalEvenUnitary n v => W (emb h) * F h 1 :=
  ((hW.isLocallyConstant.comp_continuous emb_cont)).mul (hF.isLocallyConstant.comp fun G => G 1)
theorem zetaIntegrableOnCosets_of_smooth {W : LocalOddUnitary n v → ℂ} (hW : FSmooth W) {F : LocalEvenUnitary n v → FnL n v} (hF : FSmooth F) : ZetaIntegrableOnCosets W F := fun d =>
  Continuous.integrable_of_hasCompactSupport ((lc_int hW hF).continuous.comp (by fun_prop))
    (HasCompactSupport.of_compactSpace _)
theorem ZH_rightTranslate_invariant (hIw : IwasawaProperties n v) {W : LocalOddUnitary n v → ℂ} (hW : FSmooth W) (hWh : IsUnitaryWhittakerFunction ψ W)
    {P : Submodule ℂ (FnL n v)} {F : LocalEvenUnitary n v → FnL n v} (hF : IsSec P 0 F) (hP : ∀ W' ∈ P, WhL ψ W')
    (hn : zetaIntegrandNorm W F < ⊤) (x : LocalEvenUnitary n v) : EvenUnitaryZetaIntegral (SymplecticTransfer.rt (emb x) W) (SymplecticTransfer.rt x F) = EvenUnitaryZetaIntegral W F := by
  have hN : ∀ y ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v), ∀ h, W (emb (y * h)) * F (y * h) 1 = W (emb h) * F h 1 := by
    intro y hy h
    obtain ⟨u, b, hu, rfl⟩ := mem_evenUnitaryBorelRadical_iff.1 hy
    rw [map_mul, hWh _ (emb_mem_oddUnitaryBorelRadical_iff.2 hy), whittakerArg_emb_siegelLevi_mul_unipotent, hF.2.1 u b h]
    have := hP _ (hF.1 h) u hu 1
    simp only [mul_one] at this
    simp only [Pi.smul_apply, smul_eq_mul, SymplecticTransfer.rt, one_mul, absDet_eq_one_of_unitriangular hu, Complex.ofReal_one, Complex.one_cpow, this]
    have := semilocalAddChar_ne_zero (ψ := ψ) (supA u.val)
    field_simp
  have := ((hIw.2.2.2.2 _ (lc_int hW hF.2.2) hN).2.2 x).2 hn
  unfold EvenUnitaryZetaIntegral
  rw [← this]
  congr 1
  funext h
  simp [SymplecticTransfer.rt, map_mul]
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}
theorem inducedSectionSpace_isSec {P : Submodule ℂ (FnL n v)} {s : ℂ} {φ} (h : φ ∈ InducedSectionSpace P s) : IsSec P s φ := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSec_zero
  | add x y _ _ hx hy => exact isSec_add hx hy
  | smul c x _ hx => exact isSec_smul hx c
theorem isSec_sum {P : Submodule ℂ (FnL n v)} {s : ℂ} {κ : Type} [Fintype κ] (c : κ → ℂ)
    {F : κ → LocalEvenUnitary n v → FnL n v} (h : ∀ l, IsSec P s (F l)) : IsSec P s (∑ l, c l • F l) := by
  classical
  have : ∀ u : Finset κ, IsSec P s (∑ l ∈ u, c l • F l) := fun u => by
    induction u using Finset.induction_on with
    | empty => simpa using (isSec_zero : IsSec P s 0)
    | insert i u hi ih => rw [Finset.sum_insert hi]; exact isSec_add (isSec_smul (h i) _) ih
  exact this _
theorem flat_tw (hIw : IwasawaProperties n v) (api : FlatFamilyAndSectionProperties ψ 𝔉 Λ) {f} (hf : FlatSec 𝔉 Λ true f) (z : ZZ 𝔉) (t : ℝ) :
    IsSec (WhittakerModelOverPlaces 𝔉 ψ true z) t (fun x => ((LocalSiegelHeight x : ℝ) : ℂ) ^ (t : ℂ) • f z x) ∧
    tw t (fun x => ((LocalSiegelHeight x : ℝ) : ℂ) ^ (t : ℂ) • f z x) = f fun j => z j + ((-t : ℝ) : ℂ) := by
  have L := (api true).2.line f hf z ((-t : ℝ) : ℂ)
  have e2 : boolSignComplex true * ((-t : ℝ) : ℂ) = t := by simp [boolSignComplex]
  rw [e2] at L
  refine ⟨L.1, funext fun x => funext fun g => ?_⟩
  obtain ⟨a, b, k, hk, rfl⟩ := hIw.2.1 x
  rw [L.2 a b k hk g]
  simp only [tw, Pi.smul_apply, smul_eq_mul, cpow_absDet_mul, hIw.2.2.2.1 a b k hk]
  ring
namespace Ctx
variable (C : Ctx ψ 𝔉 𝒲 Λ θ)
include C
theorem zcS {du : Bool} {y : ZZ 𝔉} (hy : y ∈ strip _ (1 / 2 - θ)) {F} (hF : IsSec (WhittakerModelOverPlaces 𝔉 ψ du y) 0 F)
    {W} (hW : W ∈ 𝒲) : ZetaConverges W F := by
  obtain ⟨f, hf, e⟩ := (C.api du).2.ext y F hF
  rw [← e]; exact ⟨C.zi' hf hW y, C.nz hf hW hy⟩
theorem isSection_dualFamilyOperator (hIw : IwasawaProperties n v) {y : ZZ 𝔉} (hG : Good 𝔉 Λ y) {φ} (hφ : IsSec (WhittakerModelOverPlaces 𝔉 ψ true y) 0 φ) :
    IsSec (WhittakerModelOverPlaces 𝔉 ψ false y) 0 (Lop Λ y φ) := by
  obtain ⟨κ, _, c, g, hg, e⟩ := Lop_rep hIw C.api hG hφ
  rw [e]; exact isSec_sum c fun l => (C.api false).2.mem _ (hg l) y
end Ctx
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}
def form (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (P : Submodule ℂ (FnL n v)) (s : ℂ)
    (Q : (LocalEvenUnitary n v → FnL n v) → LocalEvenUnitary n v → FnL n v)
    (hadd : ∀ φ ∈ InducedSectionSpace P s, ∀ φ' ∈ InducedSectionSpace P s, Q (φ + φ') = Q φ + Q φ')
    (hsm : ∀ (c : ℂ), ∀ φ ∈ InducedSectionSpace P s, Q (c • φ) = c • Q φ)
    (hz : ∀ φ ∈ InducedSectionSpace P s, ∀ W ∈ 𝒲, ZetaConverges W (Q φ)) : 𝒲 →ₗ[ℂ] InducedSectionSpace P s →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun W φ => EvenUnitaryZetaIntegral W.1 (Q φ.1)) (fun W W' φ => ZetaConverges.evenUnitaryZetaIntegral_add_left (hz _ φ.2 _ W.2) (hz _ φ.2 _ W'.2))
    (fun c W φ => ZH_smul_left c _ _)
    (fun W φ φ' => by
      show EvenUnitaryZetaIntegral W.1 (Q (φ.1 + φ'.1)) = _
      rw [hadd _ φ.2 _ φ'.2]; exact ((hz _ φ.2 _ W.2).add (hz _ φ'.2 _ W.2)).2)
    (fun c W φ => by
      show EvenUnitaryZetaIntegral W.1 (Q (c • φ.1)) = _
      rw [hsm c _ φ.2]; exact ((hz _ φ.2 _ W.2).smul c).2)
theorem form_apply (P : Submodule ℂ (FnL n v)) (s : ℂ) (Q) (h1 h2 h3) (W : 𝒲) (φ : InducedSectionSpace P s) :
    form 𝒲 P s Q h1 h2 h3 W φ = EvenUnitaryZetaIntegral W.1 (Q φ.1) := rfl
theorem cross (C : Ctx ψ 𝔉 𝒲 Λ θ) (hIw : IwasawaProperties n v) (hU : StUniq ψ 𝒲) (z : ZZ 𝔉) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ t : ℝ, t ∉ S → (fun j => z j + ((-t : ℝ) : ℂ)) ∈ strip _ (1 / 2 - θ) →
      ∀ W₀ ∈ 𝒲, ∀ W ∈ 𝒲, ∀ f₀ f, FlatSec 𝔉 Λ true f₀ → FlatSec 𝔉 Λ true f →
        EvenUnitaryZetaIntegral W₀ (f₀ fun j => z j + ((-t : ℝ) : ℂ)) *
          EvenUnitaryZetaIntegral W (Lop Λ (fun j => z j + ((-t : ℝ) : ℂ)) (f fun j => z j + ((-t : ℝ) : ℂ))) =
        EvenUnitaryZetaIntegral W (f fun j => z j + ((-t : ℝ) : ℂ)) *
          EvenUnitaryZetaIntegral W₀ (Lop Λ (fun j => z j + ((-t : ℝ) : ℂ)) (f₀ fun j => z j + ((-t : ℝ) : ℂ))) := by
  obtain ⟨S, hS, hU'⟩ := hU C.wm _ ((C.api true).1.good z)
  refine ⟨S ∪ (fun t : ℝ => -t) ⁻¹' {t | ¬ Good 𝔉 Λ fun j => z j + (t : ℂ)},
    hS.union ((good_ae C.api (C.rat true) z).preimage neg_injective), fun t ht hy W₀ hW₀ W hW f₀ f hf₀ hf => ?_⟩
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_setOf_eq, not_or, not_not] at ht
  obtain ⟨htS, hG⟩ := ht
  set y : ZZ 𝔉 := fun j => z j + ((-t : ℝ) : ℂ) with hy_def
  have hsec : ∀ φ ∈ InducedSectionSpace (WhittakerModelOverPlaces 𝔉 ψ true z) t, IsSec (WhittakerModelOverPlaces 𝔉 ψ true y) 0 (tw t φ) :=
    fun φ h => tw_sec C.api (inducedSectionSpace_isSec h)
  let T0 := form 𝒲 (WhittakerModelOverPlaces 𝔉 ψ true z) t (tw t) (fun φ _ φ' _ => tw_add t φ φ') (fun c φ _ => tw_smul t c φ)
    fun φ h W hW => C.zcS hy (hsec φ h) hW
  let T1 := form 𝒲 (WhittakerModelOverPlaces 𝔉 ψ true z) t (fun φ => Lop Λ y (tw t φ))
    (fun φ h φ' h' => by rw [tw_add, Lop_add hIw C.api hG (hsec φ h) (hsec φ' h')])
    (fun c φ h => by rw [tw_smul, Lop_smul hIw C.api hG (hsec φ h)])
    fun φ h W hW => C.zcS hy (C.isSection_dualFamilyOperator hIw hG (hsec φ h)) hW
  have inv : ∀ j (x : LocalEvenUnitary n v) (W W' : 𝒲) (φ φ' : InducedSectionSpace (WhittakerModelOverPlaces 𝔉 ψ true z) t), W'.1 = SymplecticTransfer.rt (emb x) W.1 →
      φ'.1 = SymplecticTransfer.rt x φ.1 → (![T0, T1] j) W' φ' = (![T0, T1] j) W φ := by
    refine Fin.forall_fin_two.2 ⟨fun x W W' φ φ' e1 e2 => ?_, fun x W W' φ φ' e1 e2 => ?_⟩
    · show EvenUnitaryZetaIntegral W'.1 (tw t φ'.1) = EvenUnitaryZetaIntegral W.1 (tw t φ.1)
      rw [e1, e2, twist_rightTranslate₂]
      exact ZH_rightTranslate_invariant hIw (C.wm.1.2.2.1 _ W.2) (C.wm.2.1 _ W.2) (hsec _ φ.2)
        ((C.api true).1.good y).wh (C.zcS hy (hsec _ φ.2) W.2).2 x
    · show EvenUnitaryZetaIntegral W'.1 (Lop Λ y (tw t φ'.1)) = EvenUnitaryZetaIntegral W.1 (Lop Λ y (tw t φ.1))
      rw [e1, e2, twist_rightTranslate₂, sectionOperator_rightTranslate hIw C.api hG (hsec _ φ.2)]
      exact ZH_rightTranslate_invariant hIw (C.wm.1.2.2.1 _ W.2) (C.wm.2.1 _ W.2) (C.isSection_dualFamilyOperator hIw hG (hsec _ φ.2))
        ((C.api false).1.good y).wh (C.zcS hy (C.isSection_dualFamilyOperator hIw hG (hsec _ φ.2)) W.2).2 x
  obtain ⟨c, hc, e⟩ := hU' t htS ![T0, T1] inv
  have ev : ∀ {W} (_ : W ∈ 𝒲) {f} (_ : FlatSec 𝔉 Λ true f),
      c 0 * EvenUnitaryZetaIntegral W (f y) + c 1 * EvenUnitaryZetaIntegral W (Lop Λ y (f y)) = 0 := fun {W} hW {f} hf => by
    have ft := flat_tw hIw C.api hf z t
    have := congrArg (fun T => T ⟨W, hW⟩ ⟨_, Submodule.subset_span ft.1⟩) e
    simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at this
    rw [← ft.2]
    exact this
  have e1 := ev hW₀ hf₀
  have e2 := ev hW hf
  by_cases h0 : c 0 = 0
  · have h1 : c 1 ≠ 0 := fun h1 => hc (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
    refine mul_left_cancel₀ h1 ?_
    linear_combination EvenUnitaryZetaIntegral W₀ (f₀ y) * e2 - EvenUnitaryZetaIntegral W (f y) * e1
  · refine mul_left_cancel₀ h0 ?_
    linear_combination EvenUnitaryZetaIntegral W (Lop Λ y (f y)) * e1 - EvenUnitaryZetaIntegral W₀ (Lop Λ y (f₀ y)) * e2
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}
theorem line_zero {σ : Type} [Fintype σ] {q η : ℝ} {G : (σ → ℂ) → ℂ} (hq : 1 < q) (hG : Laurent q G) (hη : 0 < η)
    {S : Set ℝ} (hS : S.Countable) {z : σ → ℂ} (h : ∀ s : ℝ, s ∉ S → |s| < η → G (fun i => z i + s) = 0) :
    G z = 0 := by
  have c : Continuous fun s : ℝ => G (fun i => z i + s) := (hG.cont hq).comp (by fun_prop)
  have := (isClosed_eq c continuous_const).closure_subset_iff.2 (fun s hs => h s hs.2 (by simpa using hs.1))
    ((hS.dense_compl ℝ).open_subset_closure_inter Metric.isOpen_ball (Metric.mem_ball_self (x := (0 : ℝ)) hη))
  simpa using this
theorem zeros_real {F : (FamilyBlockIndex 𝔉 → ℂ) → ℂ} (hF : Laurent (residueCardAbove v) F) (hN : NonzeroOnDiagonalLines F) (z : ZZ 𝔉) :
    {s : ℝ | F (fun j => z j + (s : ℂ)) = 0}.Countable := by
  have hz := SymplecticTransfer.GlobalIntertwining.zeros_count (ldiff (hq v) hF z) fun h => by
    obtain ⟨s, hs⟩ := hN z; exact hs (congrFun h s)
  exact hz.preimage Complex.ofReal_injective
theorem zM (C : Ctx ψ 𝔉 𝒲 Λ θ) (hIw : IwasawaProperties n v) {f D m} {ρ : Fin m → ZZ 𝔉 → ℂ} {g}
    (hf : FlatSec 𝔉 Λ true f) (hM : IsIntertwiningExpansion₂ 𝔉 Λ true f D ρ g) {W} (hW : W ∈ 𝒲) {y : ZZ 𝔉}
    (hy : y ∈ strip _ (1 / 2 - θ)) (hD : D y ≠ 0) :
    D y * EvenUnitaryZetaIntegral W (Lop Λ y (f y)) = ∑ l, ρ l y * EvenUnitaryZetaIntegral W (g l y) := by
  have hl := (C.api false).2.lau
  rw [Lop_eq hIw C.api hf rfl (IsIntertwiningContinuation₂.of hl hM).1 (IsIntertwiningContinuation₂.of hl hM).2 hD,
    ((ZetaConverges.sum (fun l => ρ l y) fun l => C.zcS hy ((C.api false).2.mem _ (hM.2.2.1 l).2 y) hW).smul _).2,
    C.zetaIntegral_sum_smul (fun l => (hM.2.2.1 l).2) hW hy, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]
end UnitaryLift.Gm
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Gm
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}
theorem exists_isGamma_of_localZetaConstantNonzero (C : Ctx ψ 𝔉 𝒲 Λ θ) (hIw : IwasawaProperties n v) (hU : StUniq ψ 𝒲) (h22b : LocalZetaConstantNonzero ψ 𝔉 𝒲) :
    ∃ a b, IsGamma 𝔉 Λ 𝒲 a b := by
  have hq := hq v
  have hη : 0 < 1 / 2 - θ := by linarith [C.lt]
  have hb : ∀ z₀ : ZZ 𝔉, ∃ W ∈ 𝒲, ∃ f c, FlatSec 𝔉 Λ true f ∧ (∀ x, f z₀ x ∈ WhittakerModelOverPlaces 𝔉 ψ true z₀) ∧ c ≠ 0 ∧
      ∀ s : ℂ, zetaIntegrandNorm W (f fun j => z₀ j + s) < ⊤ ∧ EvenUnitaryZetaIntegral W (f fun j => z₀ j + s) = c := fun z₀ =>
    h22b C.wm Λ C.api true z₀ _ le_rfl ((C.api true).1.good z₀).ne ((C.api true).1.good z₀).rinv
  obtain ⟨W₀, hW₀, f₀, c₀, hf₀, -, hc₀, e₀⟩ := hb 0
  obtain ⟨D₀, m₀, ρ₀, g₀, hM₀⟩ := C.rat true f₀ hf₀
  have lD := hM₀.1
  have nD := hM₀.2.1
  obtain ⟨P₀, Q₀, lP₀, lQ₀, -, E₀, N₀⟩ := C.pq hf₀ hW₀
  obtain ⟨R₀, S₀, lR₀, lS₀, nS₀, E₀'⟩ := C.pqS (du := false) Finset.univ hM₀.2.2.1 hW₀
  have nP : P₀ ≠ 0 := fun h => by
    obtain ⟨s, hs⟩ := N₀ 0 c₀ hc₀ (fun s => (e₀ s).2); exact hs (congrFun h _)
  obtain ⟨a, b, la, lb, eab, red⟩ := reduce hq (lR₀.mul lQ₀) ((lD.mul lP₀).mul lS₀)
    (lne hq (lD.mul lP₀) lS₀ (lne hq lD lP₀ (ne_zero_of_nonzeroOnDiagonalLines nD) nP) (ne_zero_of_nonzeroOnDiagonalLines nS₀))
  have fe1 : ∀ W ∈ 𝒲, ∀ f D m (ρ : Fin m → ZZ 𝔉 → ℂ) g, FlatSec 𝔉 Λ true f → IsIntertwiningExpansion₂ 𝔉 Λ true f D ρ g →
      ∀ z ∈ strip _ (1 / 2 - θ), b z * ∑ l, ρ l z * EvenUnitaryZetaIntegral W (g l z) = a z * D z * EvenUnitaryZetaIntegral W (f z) := by
    intro W hW f D m ρ g hf hM
    obtain ⟨P, Q, lP, lQ, -, E, -⟩ := C.pq hf hW
    obtain ⟨R, S, lR, lS, -, E'⟩ := C.pqS (du := false) Finset.univ hM.2.2.1 hW
    have lG := lsub (((lP₀.mul lD).mul lR).mul (lQ.mul lS₀)) (((lP.mul hM.1).mul lR₀).mul (lQ₀.mul lS))
    have G0 : ∀ z ∈ strip _ ((1 / 2 - θ) / 2),
        P₀ z * D₀ z * R z * (Q z * S₀ z) - P z * D z * R₀ z * (Q₀ z * S z) = 0 := by
      intro z hz
      obtain ⟨T, hT, hcr⟩ := cross C hIw hU z
      refine line_zero hq lG (half_pos hη) ((hT.preimage neg_injective).union
        ((zeros_real lD nD z).union (zeros_real hM.1 hM.2.1 z))) fun s hs h2 => ?_
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_setOf_eq, not_or] at hs
      obtain ⟨hs1, hs2, hs3⟩ := hs
      have hy : (fun j => z j + (s : ℂ)) ∈ strip _ (1 / 2 - θ) := fun i => by
        have := hz i
        simp only [Complex.add_re, Complex.ofReal_re]
        calc |(z i).re + s| ≤ |(z i).re| + |s| := abs_add_le _ _
          _ < _ := by linarith
      have hy' : (fun j => z j + (((- -s : ℝ)) : ℂ)) ∈ strip _ (1 / 2 - θ) := by simpa using hy
      have cr := hcr (-s) hs1 hy' W₀ hW₀ W hW f₀ f hf₀ hf
      simp only [neg_neg] at cr
      have z1 := zM C hIw hf hM hW hy hs3
      have z0 := zM C hIw hf₀ hM₀ hW₀ hy hs2
      have a1 := E₀ _ hy
      have a2 := E₀' _ hy
      have a3 := E _ hy
      have a4 := E' _ hy
      rw [← a1.2, ← a2.2, ← a3.2, ← a4.2, ← z1, ← z0]
      linear_combination (D₀ (fun j => z j + (s : ℂ)) * D (fun j => z j + (s : ℂ)) *
        Q₀ (fun j => z j + (s : ℂ)) * S₀ (fun j => z j + (s : ℂ)) * Q (fun j => z j + (s : ℂ)) *
        S (fun j => z j + (s : ℂ))) * cr
    have G00 := fun z => laurent_eq_of_eqOn_open hq lG (Laurent.const 0) (strip_open _) (strip_ne (half_pos hη)) G0 z
    refine cancel hq ((lP₀.mul lS₀).mul lD) (lne hq (lP₀.mul lS₀) lD (lne hq lP₀ lS₀ nP (ne_zero_of_nonzeroOnDiagonalLines nS₀)) (ne_zero_of_nonzeroOnDiagonalLines nD))
      (strip_open _) ((C.rcS hM.2.2.1 hW).mulL hq lb).1 ((C.rc hf hW).mulL hq (la.mul hM.1)).1 fun z hz => ?_
    have t := G00 z
    have h3 := E z hz
    have h4 := E' z hz
    refine mul_left_cancel₀ (mul_ne_zero h3.1 h4.1) ?_
    rw [← h3.2, ← h4.2] at t
    linear_combination b z * t - (EvenUnitaryZetaIntegral W (f z) * Q z * D z * S z) * eab z
  refine ⟨a, b, la, lb, fun z₀ => ?_, 1 / 2 - θ, hη, fun W hW f D m ρ g hf hM z hz => fe1 W hW f D m ρ g hf hM z hz⟩
  obtain ⟨W, hW, f, c, hf, -, hc, e⟩ := hb z₀
  obtain ⟨D, m, ρ, g, hM⟩ := C.rat true f hf
  obtain ⟨P, Q, lP, lQ, -, E, N⟩ := C.pq hf hW
  obtain ⟨R, S, lR, lS, nS, E'⟩ := C.pqS (du := false) Finset.univ hM.2.2.1 hW
  have lB := (hM.1.mul lP).mul lS
  obtain ⟨s, hs⟩ := NonzeroOnDiagonalLineThrough.mul hq (hM.1.mul lP) lS (NonzeroOnDiagonalLineThrough.mul hq hM.1 lP (hM.2.1 z₀) (N z₀ c hc fun s => (e s).2)) (nS z₀)
  refine ⟨s, (red _ _ (lR.mul lQ) lB (laurent_eq_of_eqOn_open hq (la.mul lB) (lb.mul (lR.mul lQ)) (strip_open _) (strip_ne hη)
    fun z hz => ?_) _).2 hs⟩
  rw [← (E z hz).2, ← (E' z hz).2]
  linear_combination -Q z * S z * fe1 W hW f D m ρ g hf hM z hz
end UnitaryLift.Gm
end
end
section
noncomputable section
namespace UnitaryLift
theorem tLine (hI : IwasawaPropertiesAll) (hF : FlatFamiliesAll) (hS : SectionPropertiesAll) (hR : IntertwiningRationalityAll) (h22a : LocalZetaIntegralRationalAll) (h22b : LocalZetaConstantNonzeroAll) : LineRestrictionAll :=
  Gm.tLine_of (fun _ _ _ _ _ _ _ _ _ _ hW W hWm _ hF => Gm.zetaIntegrableOnCosets_of_smooth (hW.1.2.2.1 W hWm) hF) hI hF hS hR h22a h22b
end UnitaryLift
end
end
section
noncomputable section
namespace UnitaryLift
theorem t24 (hI : IwasawaPropertiesAll) (hF : FlatFamiliesAll) (hS : SectionPropertiesAll) (hR : IntertwiningRationalityAll) (h22a : LocalZetaIntegralRationalAll) (h22b : LocalZetaConstantNonzeroAll) (hU : LocalUniquenessAll) :
    ExistsGammaFactorAll := by
  intro E _ _ _ n v ψ hn hok 𝔉 𝒲 θ hθ hW hE Λ hΛ
  have hE' := Gm.exponentBound_mono₂ hE (le_max_left θ 0)
  have hlt : max θ 0 < 1 / 2 := max_lt hθ (by norm_num)
  exact Gm.exists_isGamma_of_localZetaConstantNonzero (Gm.mkCtx hF hS hR h22a hn hok (le_max_right _ _) hlt hW hE' hΛ
      fun W hWm F hF => Gm.zetaIntegrableOnCosets_of_smooth (hW.1.2.2.1 W hWm) hF)
    (hI E n v ψ hn hok) (hU E n v ψ hn hok 𝔉 𝒲) (h22b E n v ψ hn hok 𝔉 𝒲)
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
section blk
variable {R : Type} [CommRing R] {α : Type} [Fintype α]
theorem toBlocks21_mul₄ (M N : Matrix (α ⊕ α) (α ⊕ α) R) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  conv_lhs => rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N, fromBlocks_multiply]
  simp
theorem toBlocks22_mul₆ (M N : Matrix (α ⊕ α) (α ⊕ α) R) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N, fromBlocks_multiply]
  simp
theorem toBlocks12_mul₂ (M N : Matrix (α ⊕ α) (α ⊕ α) R) :
    (M * N).toBlocks₁₂ = M.toBlocks₁₁ * N.toBlocks₁₂ + M.toBlocks₁₂ * N.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N, fromBlocks_multiply]
  simp
theorem toBlocks11_mul₄ (M N : Matrix (α ⊕ α) (α ⊕ α) R) :
    (M * N).toBlocks₁₁ = M.toBlocks₁₁ * N.toBlocks₁₁ + M.toBlocks₁₂ * N.toBlocks₂₁ := by
  conv_lhs => rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N, fromBlocks_multiply]
  simp
end blk
theorem Bd_blocks {r : ℝ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (SemilocalCompletion v)} :
    Bd r M ↔ Bd r M.toBlocks₁₁ ∧ Bd r M.toBlocks₁₂ ∧ Bd r M.toBlocks₂₁ ∧ Bd r M.toBlocks₂₂ :=
  ⟨fun h => ⟨fun i j => h _ _, fun i j => h _ _, fun i j => h _ _, fun i j => h _ _⟩,
    fun ⟨h1, h2, h3, h4⟩ i j => by rcases i with i | i <;> rcases j with j | j
                                   exacts [h1 i j, h2 i j, h3 i j, h4 i j]⟩
theorem rows_inv {y : LocalEvenUnitary n v} (hy : y ∈ EvenUnitaryIntegralPoints n v) :
    (mat y).toBlocks₂₁ * (mat y⁻¹).toBlocks₁₂ + (mat y).toBlocks₂₂ * (mat y⁻¹).toBlocks₂₂ = 1 ∧
    Bd 1 (mat y⁻¹).toBlocks₁₂ ∧ Bd 1 (mat y⁻¹).toBlocks₂₂ := by
  have h := mem_evenUnitaryIntegralPoints_iff.1 (inv_mem hy)
  refine ⟨?_, fun i j => h _ _, fun i j => h _ _⟩
  rw [← toBlocks22_mul₆, mat_mul_inv]
  ext i j; simp [toBlocks₂₂, one_apply]
theorem blk_P (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) (y : LocalEvenUnitary n v) :
    (mat (mH a * nH b * y)).toBlocks₂₁ = (a⁻¹).valᴴ * (mat y).toBlocks₂₁ ∧
    (mat (mH a * nH b * y)).toBlocks₂₂ = (a⁻¹).valᴴ * (mat y).toBlocks₂₂ := by
  rw [mat_mul, toBlocks21_mul₄, toBlocks22_mul₆, mat_siegelLevi_mul_siegelUnipotent]; simp
theorem mat_form' (j : LocalEvenUnitary n v) : (mat j)ᴴ * EvenFormMatrix n (SemilocalCompletion v) * mat j = EvenFormMatrix n (SemilocalCompletion v) := by
  have h1 := mat_inv_mul j
  rw [mat_inv evenFormMatrix_mul_self] at h1
  calc (mat j)ᴴ * EvenFormMatrix n (SemilocalCompletion v) * mat j = EvenFormMatrix n (SemilocalCompletion v) * (EvenFormMatrix n (SemilocalCompletion v) * (mat j)ᴴ * EvenFormMatrix n (SemilocalCompletion v) * mat j) := by
        simp only [← Matrix.mul_assoc, evenFormMatrix_mul_self, Matrix.one_mul]
    _ = _ := by rw [h1, Matrix.mul_one]
def EvenUnitaryCongruenceSubgroup (n : ℕ) (v : V E) (m : ℕ) : Subgroup (LocalEvenUnitary n v) := (SemilocalPrincipalCongruence (EvenUnitaryIndex n) v m).subgroupOf (EvenUnitaryGroup n (SemilocalCompletion v))
def LeviCongruenceSubgroup (n : ℕ) (v : V E) (m : ℕ) : Subgroup (LocalSiegelLevi n v) := SemilocalPrincipalCongruence (Fin n) v m
theorem mem_evenUnitaryCongruenceSubgroup_iff {m : ℕ} {j : LocalEvenUnitary n v} : j ∈ EvenUnitaryCongruenceSubgroup n v m ↔ j ∈ EvenUnitaryIntegralPoints n v ∧ Bd (εm v m) (mat j - 1) := Iff.rfl
theorem mem_leviCongruenceSubgroup_iff {m : ℕ} {a : LocalSiegelLevi n v} : a ∈ LeviCongruenceSubgroup n v m ↔ a ∈ SemilocalIntegralGL (Fin n) v ∧ Bd (εm v m) (a.val - 1) := Iff.rfl
theorem JH_le_evenIntegralSubgroup (m : ℕ) : EvenUnitaryCongruenceSubgroup n v m ≤ EvenUnitaryIntegralPoints n v := fun _ h => h.1
theorem antitone_JH : Antitone (EvenUnitaryCongruenceSubgroup n v) := fun _ _ h _ hj => JG_antitone h hj
theorem antitone_JL : Antitone (LeviCongruenceSubgroup n v) := fun _ _ h _ hj => JG_antitone h hj
theorem conj_mem_JH {m : ℕ} {k j : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) (hj : j ∈ EvenUnitaryCongruenceSubgroup n v m) : k * j * k⁻¹ ∈ EvenUnitaryCongruenceSubgroup n v m :=
  conj_mem_JG_of_mem_KA (ι := EvenUnitaryIndex n) hk hj
theorem inv_conj_mem_JH {m : ℕ} {k j : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) (hj : j ∈ EvenUnitaryCongruenceSubgroup n v m) : k⁻¹ * j * k ∈ EvenUnitaryCongruenceSubgroup n v m := by
  simpa using conj_mem_JH (inv_mem hk) hj
theorem isOpen_JH (m : ℕ) : IsOpen (EvenUnitaryCongruenceSubgroup n v m : Set (LocalEvenUnitary n v)) :=
  (isOpen_JG (ι := EvenUnitaryIndex n) m).preimage continuous_subtype_val
theorem isOpen_leviCongruenceSubgroup (m : ℕ) : IsOpen (LeviCongruenceSubgroup n v m : Set (LocalSiegelLevi n v)) := isOpen_JG m
theorem exists_evenUnitaryCongruenceSubgroup_subset {U : Set (LocalEvenUnitary n v)} (hU : IsOpen U) (h1 : (1 : LocalEvenUnitary n v) ∈ U) : ∃ m, (EvenUnitaryCongruenceSubgroup n v m : Set _) ⊆ U :=
  exists_sub_open isCompact_evenIntegralSubgroup (EvenUnitaryCongruenceSubgroup n v) (fun m => JH_le_evenIntegralSubgroup m) isOpen_JH antitone_JH
    (fun g hg => Subtype.ext (eq_one_of_forall_mem_JG (ι := EvenUnitaryIndex n) hg)) hU h1
theorem exists_leviCongruenceSubgroup_subset {U : Set (LocalSiegelLevi n v)} (hU : IsOpen U) (h1 : (1 : LocalSiegelLevi n v) ∈ U) : ∃ m, (LeviCongruenceSubgroup n v m : Set _) ⊆ U :=
  exists_sub_open isCompact_semilocalIntegralGL (LeviCongruenceSubgroup n v) (fun m => JG_le_KA m) isOpen_leviCongruenceSubgroup antitone_JL (fun g hg => eq_one_of_forall_mem_JG hg) hU h1
theorem mem_JL_of_evenLevi_mul_evenUnipotent_mem_JH {m : ℕ} {a : LocalSiegelLevi n v} {b : Skew n (SemilocalCompletion v)} (h : mH a * nH b ∈ EvenUnitaryCongruenceSubgroup n v m) : a ∈ LeviCongruenceSubgroup n v m := by
  refine ⟨(evenLevi_mul_evenUnipotent_mem_integral_iff.1 h.1).1, ?_⟩
  have := (Bd_blocks.1 h.2).1
  have e : (mat (mH a * nH b) - 1).toBlocks₁₁ = a.val - 1 := by
    rw [mat_siegelLevi_mul_siegelUnipotent]; ext i j; simp [toBlocks₁₁, one_apply]
  rw [← e]; exact this
theorem absDet_eq_one_of_mem_congruenceSubgroup {m : ℕ} {a : LocalSiegelLevi n v} {b : Skew n (SemilocalCompletion v)} (h : mH a * nH b ∈ EvenUnitaryCongruenceSubgroup n v m) : abA a = 1 :=
  absDet_eq_one_of_mem_integralGL (mem_JL_of_evenLevi_mul_evenUnipotent_mem_JH h).1
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
def coefficientCombinations {Z X : Type} [AddCommGroup X] [Module ℂ X] (R : Submodule ℂ (Z → ℂ)) (S : Set (Z → X)) :
    Submodule ℂ (Z → X) :=
  Submodule.span ℂ {G | ∃ ρ ∈ R, ∃ F ∈ S, G = fun z => ρ z • F z}
def StConv : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (ψ : Psi v)
  (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉), IsUnramifiedAdditiveDatum ψ → IwasawaProperties n v → FlatFamilyAndSectionProperties ψ 𝔉 Λ → ∀ du f, FlatSec 𝔉 Λ du f →
    ∀ B : ℝ, ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal du * s.re → ∀ x a,
      Integrable (fun b => f (fun j => z₀ j + s) ((w0 n _)⁻¹ * nH b * x) a) (volU n v)
def StAsm : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (ψ : Psi v)
  (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉), IsUnramifiedAdditiveDatum ψ → IwasawaProperties n v → FlatFamilyAndSectionProperties ψ 𝔉 Λ → ∀ (du : Bool) (m : ℕ)
    (R : Submodule ℂ (ZZ 𝔉 → ℂ)) (S : Set (ZZ 𝔉)) (G : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v),
    (∀ z a b x, G z (mH a * nH b * x) = ((abA a : ℂ) ^ ((0 : ℂ) + n / 2)) • rt a (G z x)) →
    (∀ z, ∀ j ∈ EvenUnitaryCongruenceSubgroup n v m, rt j (G z) = G z) →
    (∀ k ∈ EvenUnitaryIntegralPoints n v, ∃ Y ∈ coefficientCombinations R (flatWhittakerFamilies 𝔉 Λ du : Set (ZZ 𝔉 → FnL n v)), ∀ z ∈ S, G z k = Y z) →
    ∃ G' ∈ coefficientCombinations R {f | FlatSec 𝔉 Λ du f ∧ ∀ z, ∀ j ∈ EvenUnitaryCongruenceSubgroup n v m, rt j (f z) = f z}, ∀ z ∈ S, G z = G' z
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def sc (π : (SemilocalCompletion v)ˣ) : LocalSiegelLevi n v := dg fun _ => π
theorem sc_val (π : (SemilocalCompletion v)ˣ) : (sc (n := n) π).val = π.val • 1 := by
  rw [sc, diagonalGL_val, smul_one_eq_diagonal]
theorem sc_mul (π ρ : (SemilocalCompletion v)ˣ) : sc (n := n) π * sc ρ = sc (π * ρ) := Units.ext (by
  rw [Units.val_mul, sc_val, sc_val, sc_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Units.val_mul,
    mul_comm])
theorem sc_one : sc (n := n) (1 : (SemilocalCompletion v)ˣ) = 1 := Units.ext (by rw [sc_val]; simp)
theorem sc_inv (π : (SemilocalCompletion v)ˣ) : (sc (n := n) π)⁻¹ = sc π⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [sc_mul, mul_inv_cancel, sc_one])
theorem star_unit_inv {π : (SemilocalCompletion v)ˣ} (hπ : star π.val = π.val) : star (π⁻¹).val = (π⁻¹).val := by
  have h := congrArg star π.inv_mul
  rw [star_mul', hπ, star_one] at h
  calc star (π⁻¹).val = star (π⁻¹).val * (π.val * (π⁻¹).val) := by rw [π.mul_inv, mul_one]
    _ = (star (π⁻¹).val * π.val) * (π⁻¹).val := by ring
    _ = (π⁻¹).val := by rw [h, one_mul]
theorem mat_siegelLevi_scalar {π : (SemilocalCompletion v)ˣ} (hπ : star π.val = π.val) :
    mat (mH (sc π) : LocalEvenUnitary n v) = fromBlocks (π.val • 1) 0 0 ((π⁻¹).val • 1) := by
  rw [mat_siegelLevi₂, sc_inv, sc_val, sc_val, conjTranspose_smul, conjTranspose_one, star_unit_inv hπ]
theorem mat_scalarLevi_mul_mul_scalarLevi {c d : (SemilocalCompletion v)ˣ} (hc : star c.val = c.val) (hd : star d.val = d.val) (y : LocalEvenUnitary n v) :
    mat (mH (sc c) * y * mH (sc d)) = fromBlocks ((c.val * d.val) • (mat y).toBlocks₁₁)
      ((c.val * (d⁻¹).val) • (mat y).toBlocks₁₂) (((c⁻¹).val * d.val) • (mat y).toBlocks₂₁)
      (((c⁻¹).val * (d⁻¹).val) • (mat y).toBlocks₂₂) := by
  rw [mat_mul, mat_mul, mat_siegelLevi_scalar hc, mat_siegelLevi_scalar hd]
  conv_lhs => rw [← fromBlocks_toBlocks (mat y)]
  simp only [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_smul]
  congr 1 <;> rw [mul_comm]
theorem star_units_inv (a : LocalSiegelLevi n v) : (star a)⁻¹ = star a⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← star_mul, inv_mul_cancel, star_one])
theorem star_units_val (a : LocalSiegelLevi n v) : (star a).val = a.valᴴ := rfl
theorem det_int {X : Matrix (Fin n) (Fin n) (SemilocalCompletion v)} (hX : Bd 1 X) (w : Ov v) : ‖evO w X.det‖ ≤ 1 := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  exact IsIntegralMatrix₃.det fun i j => (norm_semilocalEval_le _ _).trans (hX i j)
theorem height {π : (SemilocalCompletion v)ˣ} (hπ : star π.val = π.val) (hπ1 : ‖π.val * π.val‖ ≤ 1) {y k : LocalEvenUnitary n v}
    (hy : y ∈ EvenUnitaryIntegralPoints n v) (hk : k ∈ EvenUnitaryIntegralPoints n v) {a : LocalSiegelLevi n v} {b : Skew n (SemilocalCompletion v)}
    (h : mH (sc π) * y * mH (sc π) = mH a * nH b * k) :
    (∀ w, ‖evO w a.val.det‖ ≤ 1) ∧ (abA a = 1 → Bd ‖π.val * π.val‖ (mat y).toBlocks₂₂) := by
  have T := mat_scalarLevi_mul_mul_scalarLevi hπ hπ y
  rw [h] at T
  obtain ⟨B1, B2⟩ := blk_P a b k
  have T1 := congrArg toBlocks₂₁ T
  have T2 := congrArg toBlocks₂₂ T
  rw [toBlocks_fromBlocks₂₁, B1, Units.inv_mul, one_smul] at T1
  rw [toBlocks_fromBlocks₂₂, B2] at T2
  obtain ⟨R, hR1, hR2⟩ := rows_inv hy
  have hkB := mem_evenUnitaryIntegralPoints_iff.1 hk
  set Q := (mat k).toBlocks₂₁ * (mat y⁻¹).toBlocks₁₂ + (π.val * π.val) • ((mat k).toBlocks₂₂ * (mat y⁻¹).toBlocks₂₂)
  have hQ1 : (a⁻¹).valᴴ * Q = 1 := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, T1, Matrix.mul_smul, ← Matrix.mul_assoc, T2, smul_mul, smul_smul,
      show π.val * π.val * ((π⁻¹).val * (π⁻¹).val) = 1 by
        rw [mul_mul_mul_comm, π.mul_inv, one_mul], one_smul, R]
  have hQ : Q = a.valᴴ := by
    have e : a.valᴴ * (a⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
    calc Q = a.valᴴ * (a⁻¹).valᴴ * Q := by rw [e, Matrix.one_mul]
      _ = a.valᴴ := by rw [Matrix.mul_assoc, hQ1, Matrix.mul_one]
  have hQB : Bd 1 Q := ((Bd.mul zero_le_one zero_le_one (fun i j => hkB _ _) hR1).mono (by norm_num)).add
    (((Bd.mul zero_le_one zero_le_one (fun i j => hkB _ _) hR2).mono (by norm_num)).smul hπ1 zero_le_one)
  rw [hQ] at hQB
  have hdet : ∀ w, ‖evO w a.val.det‖ ≤ 1 := fun w => by
    have := det_int hQB (cO w)
    rwa [det_conjTranspose, norm_semilocalEval_star, conjPlaceOver_conjPlaceOver] at this
  refine ⟨hdet, fun ha => ?_⟩
  have h1 : ∀ w, ‖evO w a.val.det‖ = 1 := fun w => by
    classical
    refine le_antisymm (hdet w) ?_
    have e := Finset.mul_prod_erase Finset.univ (fun u => ‖evO u a.val.det‖) (Finset.mem_univ w)
    have : ∏ u ∈ Finset.univ.erase w, ‖evO u a.val.det‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun u _ => hdet u
    have hab : abA a = ∏ u, ‖evO u a.val.det‖ := rfl
    nlinarith [norm_nonneg (evO w a.val.det)]
  have hsa : star a ∈ SemilocalIntegralGL (Fin n) v := mem_semilocalIntegralGL_iff.2 fun w => mem_integralGL_iff_norm_det.2 ⟨fun i j => by
      rw [placeComponent_val_apply, star_units_val]; exact (norm_semilocalEval_le _ _).trans (hQB i j), by
      rw [placeComponent_det, star_units_val, det_conjTranspose, norm_semilocalEval_star]; exact h1 _⟩
  have hai : Bd 1 (a⁻¹).valᴴ := by
    have := (mem_KA'.1 hsa).2
    rw [star_units_inv] at this
    exact this
  have e : (mat y).toBlocks₂₂ = (π.val * π.val) • ((a⁻¹).valᴴ * (mat k).toBlocks₂₂) := by
    rw [T2, smul_smul, show π.val * π.val * ((π⁻¹).val * (π⁻¹).val) = 1 by
        rw [mul_mul_mul_comm, π.mul_inv, one_mul], one_smul]
  rw [e]
  exact Bd.smul' ((Bd.mul zero_le_one zero_le_one hai fun i j => hkB _ _).mono (by norm_num))
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem blk_sub_one (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (SemilocalCompletion v)) :
    (M - 1).toBlocks₁₁ = M.toBlocks₁₁ - 1 ∧ (M - 1).toBlocks₁₂ = M.toBlocks₁₂ ∧
    (M - 1).toBlocks₂₁ = M.toBlocks₂₁ ∧ (M - 1).toBlocks₂₂ = M.toBlocks₂₂ - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, one_apply]
theorem skewCongruence_neg (a : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) (b : Skew n (SemilocalCompletion v)) : skC a (-b) = -skC a b :=
  Subtype.ext (by simp [Matrix.mul_neg, Matrix.neg_mul])
theorem P_mul_P (a a' : LocalSiegelLevi n v) (b b' : Skew n (SemilocalCompletion v)) (y : LocalEvenUnitary n v) :
    mH a * nH b * (mH a' * nH b' * y) = mH (a * a') * nH (skC (a'⁻¹).val b + b') * y := by
  rw [← mul_assoc, evenLevi_mul_evenUnipotent_mul]
theorem P_inv (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) : mH a⁻¹ * nH (-(skC a.val b)) * (mH a * nH b) = 1 := by
  rw [evenLevi_mul_evenUnipotent_mul, inv_mul_cancel, skewCongruence_neg, skewCongruence_skewCongruence, Units.inv_mul, skewCongruence_one, neg_add_cancel, map_one, siegelUnipotent_zero₄,
    mul_one]
def ParabolicSmallBlockSet (ε : ℝ) : Set (LocalEvenUnitary n v) :=
  {x | ∃ (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) (y : LocalEvenUnitary n v), y ∈ EvenUnitaryIntegralPoints n v ∧ Bd ε (mat y).toBlocks₂₂ ∧ x = mH a * nH b * y}
theorem parabolic_mul_mem_Om_iff {ε : ℝ} (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) (x : LocalEvenUnitary n v) : mH a * nH b * x ∈ ParabolicSmallBlockSet ε ↔ x ∈ ParabolicSmallBlockSet ε := by
  constructor
  · rintro ⟨a', b', y, hy, hB, e⟩
    refine ⟨a⁻¹ * a', skC (a'⁻¹).val (-(skC a.val b)) + b', y, hy, hB, ?_⟩
    rw [← P_mul_P, ← e, ← mul_assoc, P_inv, one_mul]
  · rintro ⟨a', b', y, hy, hB, rfl⟩
    exact ⟨_, _, y, hy, hB, P_mul_P _ _ _ _ _⟩
theorem mul_mem_Om_of_mem_JH {ε : ℝ} {m : ℕ} (hm : εm v m ≤ ε) (h1 : ε ≤ 1) {x j : LocalEvenUnitary n v} (hx : x ∈ ParabolicSmallBlockSet ε)
    (hj : j ∈ EvenUnitaryCongruenceSubgroup n v m) : x * j ∈ ParabolicSmallBlockSet ε := by
  obtain ⟨a, b, y, hy, hB, rfl⟩ := hx
  refine ⟨a, b, y * j, mul_mem hy hj.1, ?_, by rw [mul_assoc]⟩
  obtain ⟨-, h12, -, h22⟩ := blk_sub_one (mat j)
  have hJ := Bd_blocks.1 (mem_evenUnitaryCongruenceSubgroup_iff.1 hj).2
  rw [h12, h22] at hJ
  have hyB := Bd_blocks.1 (mem_evenUnitaryIntegralPoints_iff.1 hy)
  have e : (mat (y * j)).toBlocks₂₂ = (mat y).toBlocks₂₁ * (mat j).toBlocks₁₂ +
      (mat y).toBlocks₂₂ * ((mat j).toBlocks₂₂ - 1) + (mat y).toBlocks₂₂ := by
    rw [mat_mul, toBlocks22_mul₆, Matrix.mul_sub, Matrix.mul_one]; abel
  have e0 : 0 ≤ ε := (εm_nonneg m).trans hm
  rw [e]
  refine ((((hyB.2.2.1.mul zero_le_one (εm_nonneg m) hJ.2.1).mono (by linarith)).add
    ((hB.mul e0 (εm_nonneg m) hJ.2.2.2).mono ?_))).add hB
  nlinarith [εm_nonneg (v := v) m]
theorem mul_mem_Om_iff_of_mem_JH {ε : ℝ} {m : ℕ} (hm : εm v m ≤ ε) (h1 : ε ≤ 1) {x j : LocalEvenUnitary n v} (hj : j ∈ EvenUnitaryCongruenceSubgroup n v m) :
    x * j ∈ ParabolicSmallBlockSet ε ↔ x ∈ ParabolicSmallBlockSet ε :=
  ⟨fun h => by simpa using mul_mem_Om_of_mem_JH hm h1 h (inv_mem hj), fun h => mul_mem_Om_of_mem_JH hm h1 h hj⟩
theorem bound_toBlocks22_of_mem_parabolicSmallBlockSet {ε : ℝ} (e0 : 0 ≤ ε) {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) (h : k ∈ ParabolicSmallBlockSet ε) : Bd ε (mat k).toBlocks₂₂ := by
  obtain ⟨a, b, y, hy, hB, rfl⟩ := h
  have hP : mH a * nH b ∈ EvenUnitaryIntegralPoints n v := by simpa using mul_mem hk (inv_mem hy)
  have ha := (evenLevi_mul_evenUnipotent_mem_integral_iff.1 hP).1
  rw [(blk_P a b y).2]
  have := (Bd.mul zero_le_one e0 (Bd.star (mem_KA'.1 ha).2) hB)
  rwa [one_mul] at this
theorem mem_Om_of_integral_of_block_bound {ε : ℝ} {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) (h : Bd ε (mat k).toBlocks₂₂) : k ∈ ParabolicSmallBlockSet ε :=
  ⟨1, 0, k, hk, h, by simp⟩
theorem mat_antidiagWeyl_mul_siegelUnipotent (b : Skew n (SemilocalCompletion v)) :
    mat (w0 n (SemilocalCompletion v) * nH b) = fromBlocks 0 (Jn n (SemilocalCompletion v)).val (Jn n (SemilocalCompletion v)).val ((Jn n (SemilocalCompletion v)).val * b.1) := by
  rw [mat_mul, mat_w0, mat_siegelUnipotent₃, fromBlocks_multiply]; simp
theorem w0_mul_evenUnipotent_mem_Om_iff {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε < 1) (b : Skew n (SemilocalCompletion v)) :
    w0 n (SemilocalCompletion v) * nH b ∈ ParabolicSmallBlockSet ε ↔ Bd ε b.1 := by
  have hJ : Bd 1 (Jn n (SemilocalCompletion v)).val := (mem_KA'.1 Jn_mem_integralGL₂).1
  constructor
  · rintro ⟨a, b', y, hy, hB, e⟩
    obtain ⟨B1, B2⟩ := blk_P a b' y
    rw [← e, mat_antidiagWeyl_mul_siegelUnipotent, toBlocks_fromBlocks₂₁] at B1
    rw [← e, mat_antidiagWeyl_mul_siegelUnipotent, toBlocks_fromBlocks₂₂] at B2
    obtain ⟨R, hR1, hR2⟩ := rows_inv hy
    have ea : a.valᴴ * (a⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
    have y21 : (mat y).toBlocks₂₁ = a.valᴴ * (Jn n (SemilocalCompletion v)).val := by
      calc (mat y).toBlocks₂₁ = a.valᴴ * ((a⁻¹).valᴴ * (mat y).toBlocks₂₁) := by rw [← Matrix.mul_assoc, ea, Matrix.one_mul]
        _ = _ := by rw [← B1]
    have y22 : (mat y).toBlocks₂₂ = a.valᴴ * (Jn n (SemilocalCompletion v)).val * b.1 := by
      calc (mat y).toBlocks₂₂ = a.valᴴ * ((a⁻¹).valᴴ * (mat y).toBlocks₂₂) := by rw [← Matrix.mul_assoc, ea, Matrix.one_mul]
        _ = _ := by rw [← B2, Matrix.mul_assoc]
    have h1 : a.valᴴ * (Jn n (SemilocalCompletion v)).val * ((mat y⁻¹).toBlocks₁₂ + b.1 * (mat y⁻¹).toBlocks₂₂) = 1 := by
      rw [← R, y21, y22, Matrix.mul_add]; simp only [Matrix.mul_assoc]
    have h2 := mul_eq_one_comm.1 h1
    have e3 : b.1 = (mat y⁻¹).toBlocks₁₂ * (mat y).toBlocks₂₂ + b.1 * ((mat y⁻¹).toBlocks₂₂ * (mat y).toBlocks₂₂) := by
      rw [← Matrix.mul_assoc, ← Matrix.add_mul, y22, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    exact bd_fix e0 e1 ((hR1.mul zero_le_one e0 hB).mono (by linarith)) ((hR2.mul zero_le_one e0 hB).mono (by linarith)) e3
  · intro hb
    refine mem_Om_of_integral_of_block_bound (mul_mem antidiagWeyl_mem_evenUnitaryIntegralPoints (evenUnipotent_mem_evenIntegralSubgroup_iff.2 fun i j => (hb i j).trans e1.le)) ?_
    rw [mat_antidiagWeyl_mul_siegelUnipotent, toBlocks_fromBlocks₂₂]
    have := hJ.mul zero_le_one e0 hb
    rwa [one_mul] at this
theorem Bd_of_sub_one {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ℝ} (h1 : ε ≤ 1) {M : Matrix ι ι (SemilocalCompletion v)}
    (h : Bd ε (M - 1)) : Bd 1 M := by
  have := (h.mono h1).add Bd_one
  rwa [sub_add_cancel] at this
theorem mem_evenUnitaryCongruenceSubgroup_of_bound {m : ℕ} {j : LocalEvenUnitary n v} (h : Bd (εm v m) (mat j - 1)) : j ∈ EvenUnitaryCongruenceSubgroup n v m :=
  ⟨mem_evenUnitaryIntegralPoints_iff.2 (Bd_of_sub_one (εm_le_one m) h), h⟩
theorem decomp {m : ℕ} (hm : m ≠ 0) {j : LocalEvenUnitary n v} (hj : j ∈ EvenUnitaryCongruenceSubgroup n v m) :
    ∃ β : Skew n (SemilocalCompletion v), nH β ∈ EvenUnitaryCongruenceSubgroup n v m ∧ (mat ((nH β)⁻¹ * j)).toBlocks₁₂ = 0 := by
  obtain ⟨-, hjB⟩ := mem_evenUnitaryCongruenceSubgroup_iff.1 hj
  obtain ⟨e11, e12, e21, e22⟩ := blk_sub_one (mat j)
  obtain ⟨h11, h12, h21, h22⟩ := Bd_blocks.1 hjB
  rw [e12] at h12; rw [e22] at h22
  set B := (mat j).toBlocks₁₂
  set D := (mat j).toBlocks₂₂
  have hD : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).1 (isUnit_near (εm_nonneg m) (εm_lt_one hm) h22)
  have hf := mat_form' j
  rw [← fromBlocks_toBlocks (mat j)] at hf
  simp only [EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply] at hf
  have hf22 := congrArg toBlocks₂₂ hf
  simp only [toBlocks_fromBlocks₂₂, Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_zero,
    Matrix.mul_one] at hf22
  have hsk : (B * D⁻¹)ᴴ = -(B * D⁻¹) := by
    have hDi : D * D⁻¹ = 1 := mul_nonsing_inv D hD
    have hDh : (Dᴴ)⁻¹ * Dᴴ = 1 := nonsing_inv_mul _ (by rw [det_conjTranspose]; exact hD.star)
    have e1 : Bᴴ = -(Dᴴ * B * D⁻¹) := by
      calc Bᴴ = Bᴴ * D * D⁻¹ := by rw [Matrix.mul_assoc, hDi, Matrix.mul_one]
        _ = -(Dᴴ * B * D⁻¹) := by
          have e0 : Bᴴ * D = -(Dᴴ * B) := by
            first
            | exact eq_neg_of_add_eq_zero_left hf22
            | exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hf22)
          rw [e0, Matrix.neg_mul]
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, e1, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hDh, Matrix.one_mul]
  let β : Skew n (SemilocalCompletion v) := ⟨B * D⁻¹, hsk⟩
  have hβD : β.1 * D = B := by
    show B * D⁻¹ * D = B
    rw [Matrix.mul_assoc, nonsing_inv_mul D hD, Matrix.mul_one]
  have hβ : Bd (εm v m) β.1 := bd_fix (εm_nonneg m) (εm_lt_one hm) h12 (by simpa using h22.neg)
    (by rw [Matrix.mul_sub, Matrix.mul_one, hβD]; abel)
  refine ⟨β, mem_evenUnitaryCongruenceSubgroup_of_bound ?_, ?_⟩
  · refine Bd_blocks.2 ?_
    obtain ⟨f11, f12, f21, f22⟩ := blk_sub_one (mat (nH β))
    rw [f11, f12, f21, f22, mat_siegelUnipotent₃]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, sub_self]
    exact ⟨Bd_zero (εm_nonneg m), hβ, Bd_zero (εm_nonneg m), Bd_zero (εm_nonneg m)⟩
  · rw [← evenUnipotent_neg, mat_mul, toBlocks12_mul₂, mat_siegelUnipotent₃]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, Matrix.one_mul, NegMemClass.coe_neg, Matrix.neg_mul]
    rw [hβD, add_neg_cancel]
theorem torus_conj_mem_congruence_of_lower_block {π : (SemilocalCompletion v)ˣ} (hπ : star π.val = π.val) (hπ1 : ‖π.val * π.val‖ ≤ 1) {m : ℕ} {p : LocalEvenUnitary n v}
    (hp : p ∈ EvenUnitaryCongruenceSubgroup n v m) (h12 : (mat p).toBlocks₁₂ = 0) : (mH (sc π))⁻¹ * p * mH (sc π) ∈ EvenUnitaryCongruenceSubgroup n v m := by
  rw [← map_inv, sc_inv]
  refine mem_evenUnitaryCongruenceSubgroup_of_bound (Bd_blocks.2 ?_)
  obtain ⟨e11, e12, e21, e22⟩ := blk_sub_one (mat (mH (sc π⁻¹) * p * mH (sc π)))
  obtain ⟨f11, f12, f21, f22⟩ := blk_sub_one (mat p)
  obtain ⟨h11, h12', h21, h22⟩ := Bd_blocks.1 (mem_evenUnitaryCongruenceSubgroup_iff.1 hp).2
  rw [f11] at h11; rw [f21] at h21; rw [f22] at h22
  rw [e11, e12, e21, e22, mat_scalarLevi_mul_mul_scalarLevi (star_unit_inv hπ) hπ, inv_inv]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, h12,
    smul_zero, π.inv_mul, π.mul_inv, one_smul]
  exact ⟨h11, Bd_zero (εm_nonneg m), h21.smul hπ1 (εm_nonneg m), h22⟩
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem semilocal_norm_one_le_one : ‖(1 : SemilocalCompletion v)‖ ≤ 1 := semilocalCompletion_norm_le_iff.2 fun w => by simp
theorem Bd_adj {X : Matrix (Fin n) (Fin n) (SemilocalCompletion v)} (hX : Bd 1 X) : Bd 1 X.adjugate := fun i j => by
  rw [adjugate_apply]
  refine semilocalCompletion_norm_le_iff.2 fun w => det_int (fun p q => ?_) w
  rw [updateRow_apply]
  split_ifs with h
  · rw [Pi.single_apply]
    split_ifs
    · exact semilocal_norm_one_le_one
    · simp
  · exact hX p q
theorem absDet_le_norm_evalAt_det {a : LocalSiegelLevi n v} (h : ∀ w, ‖evO w a.val.det‖ ≤ 1) (w : Ov v) : abA a ≤ ‖evO w a.val.det‖ := by
  classical
  have e := Finset.mul_prod_erase Finset.univ (fun u => ‖evO u a.val.det‖) (Finset.mem_univ w)
  have h1 : ∏ u ∈ Finset.univ.erase w, ‖evO u a.val.det‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun u _ => h u
  have hab : abA a = ∏ u, ‖evO u a.val.det‖ := rfl
  nlinarith [norm_nonneg (evO w a.val.det)]
theorem Bd_inv {a : LocalSiegelLevi n v} (ha : Bd 1 a.val) : abA a ≤ 1 ∧ Bd (abA a)⁻¹ (a⁻¹).val := by
  have hd : ∀ w, ‖evO w a.val.det‖ ≤ 1 := det_int ha
  refine ⟨Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun u _ => hd u, fun i j => semilocalCompletion_norm_le_iff.2 fun w => ?_⟩
  have e : a.val.adjugate = a.val.det • (a⁻¹).val := by
    have h1 : (a⁻¹).val * (a.val * a.val.adjugate) = a.val.adjugate := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h1
    exact h1.symm
  have h2 := congrArg (fun X : Matrix (Fin n) (Fin n) (SemilocalCompletion v) => ‖evO w (X i j)‖) e
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul] at h2
  have h3 : ‖evO w (a.val.adjugate i j)‖ ≤ 1 := (norm_semilocalEval_le _ _).trans (Bd_adj ha i j)
  have hp : 0 < abA a := absDet_pos₃ a
  have h4 := absDet_le_norm_evalAt_det hd w
  rw [show (abA a)⁻¹ = 1 / abA a from (one_div _).symm, le_div_iff₀ hp]
  calc ‖evO w ((a⁻¹).val i j)‖ * abA a ≤ ‖evO w ((a⁻¹).val i j)‖ * ‖evO w a.val.det‖ :=
        mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = ‖evO w (a.val.adjugate i j)‖ := by rw [h2]; ring
    _ ≤ 1 := h3
theorem iwasawa_component_bounds {b : Skew n (SemilocalCompletion v)} {a : LocalSiegelLevi n v} {β : Skew n (SemilocalCompletion v)} {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v)
    (e : (w0 n (SemilocalCompletion v))⁻¹ * nH b = mH a * nH β * k) :
    Bd 1 a.val ∧ abA a ≤ 1 ∧ Bd (abA a)⁻¹ (a⁻¹).val ∧ Bd (abA a)⁻¹ b.1 := by
  rw [w0_inv] at e
  obtain ⟨B1, B2⟩ := blk_P a β k
  rw [← e, mat_antidiagWeyl_mul_siegelUnipotent, toBlocks_fromBlocks₂₁] at B1
  rw [← e, mat_antidiagWeyl_mul_siegelUnipotent, toBlocks_fromBlocks₂₂] at B2
  have hkB := mem_evenUnitaryIntegralPoints_iff.1 hk
  have hk21 : Bd 1 (mat k).toBlocks₂₁ := fun i j => hkB _ _
  have hk22 : Bd 1 (mat k).toBlocks₂₂ := fun i j => hkB _ _
  have hJi : Bd 1 ((Jn n (SemilocalCompletion v))⁻¹).val := (mem_KA'.1 Jn_mem_integralGL₂).2
  have ea : a.valᴴ * (a⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
  have y21 : (mat k).toBlocks₂₁ = a.valᴴ * (Jn n (SemilocalCompletion v)).val := by
    calc (mat k).toBlocks₂₁ = a.valᴴ * ((a⁻¹).valᴴ * (mat k).toBlocks₂₁) := by rw [← Matrix.mul_assoc, ea, Matrix.one_mul]
      _ = _ := by rw [← B1]
  have h1 : a.valᴴ = (mat k).toBlocks₂₁ * ((Jn n (SemilocalCompletion v))⁻¹).val := by
    rw [y21, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hH : Bd 1 a.valᴴ := by
    rw [h1]
    exact (Bd.mul zero_le_one zero_le_one hk21 hJi).mono (by norm_num)
  have ha : Bd 1 a.val := by simpa using hH.star
  obtain ⟨hD, hI⟩ := Bd_inv ha
  refine ⟨ha, hD, hI, ?_⟩
  have hp : 0 ≤ (abA a)⁻¹ := inv_nonneg.2 (absDet_pos₃ a).le
  have e2 : b.1 = ((Jn n (SemilocalCompletion v))⁻¹).val * ((a⁻¹).valᴴ * (mat k).toBlocks₂₂) := by
    rw [← B2, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [e2]
  have := Bd.mul zero_le_one (mul_nonneg hp zero_le_one) hJi (Bd.mul hp zero_le_one hI.star hk22)
  simpa using this
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnitaryLift.Sec
theorem exists_fin_sum_of_mem_coefficientCombinations {Z X : Type} [AddCommGroup X] [Module ℂ X] {R : Submodule ℂ (Z → ℂ)} {S : Set (Z → X)}
    {Y : Z → X} (h : Y ∈ coefficientCombinations R S) : ∃ (m : ℕ) (ρ : Fin m → Z → ℂ) (F : Fin m → Z → X),
      (∀ l, ρ l ∈ R) ∧ (∀ l, F l ∈ S) ∧ Y = ∑ l, fun z => ρ l z • F l z := by
  obtain ⟨m, c, g, rfl⟩ := Submodule.mem_span_set'.1 h
  choose ρ hρ F hF e using fun i => (g i).2
  refine ⟨m, fun l => c l • ρ l, F, fun l => Submodule.smul_mem _ _ (hρ l), hF, ?_⟩
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [e l]
  funext z
  simp [smul_smul]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
variable {ψ : Psi v} {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {du : Bool} {r : LocalEvenUnitary n v} {J : Subgroup (LocalEvenUnitary n v)}
theorem one_class (hI : IwasawaProperties n v) (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) (hr : r ∈ EvenUnitaryIntegralPoints n v) (hJ : J ≤ EvenUnitaryIntegralPoints n v)
    (hJo : IsOpen (J : Set (LocalEvenUnitary n v))) (R : Submodule ℂ (ZZ 𝔉 → ℂ)) (S : Set (ZZ 𝔉)) (g : ZZ 𝔉 → FnL n v)
    (hg : ∀ z, IsStabilizerInvariant r J (g z))
    (hY : ∃ Y ∈ coefficientCombinations R (flatWhittakerFamilies 𝔉 Λ du : Set (ZZ 𝔉 → FnL n v)), ∀ z ∈ S, g z = Y z) :
    ∃ G' ∈ coefficientCombinations R {f | FlatSec 𝔉 Λ du f ∧ ∀ z, ∀ j ∈ J, rt j (f z) = f z}, ∀ z ∈ S, fcl r J 0 (g z) = G' z := by
  obtain ⟨Y, hY, hYS⟩ := hY
  obtain ⟨m, ρ, F, hρ, hFm, rfl⟩ := exists_fin_sum_of_mem_coefficientCombinations hY
  obtain ⟨κ, _, _, t, ht, hinv⟩ := avg_fam hF (Stab r J) (stabilizer_le_integralGL hr hJ) F hFm
  let L' : Fin m → ZZ 𝔉 → FnL n v := fun l => ((Fintype.card κ : ℂ)⁻¹) • ∑ k, rtF (t k) (F l)
  have hL'm : ∀ l, L' l ∈ flatWhittakerFamilies 𝔉 Λ du := fun l => Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun k _ => hF.compact_stable _ (hFm l) _ (stabilizer_le_integralGL hr hJ (ht k)))
  have hL'inv : ∀ l z, IsStabilizerInvariant r J (L' l z) := fun l z => sInv_of_stab_invariant fun c hc => by
    have e : rtF c (L' l) = L' l := by
      simp only [L']; rw [rightTranslateFamily_const_smul, hinv l c hc]
    exact congrFun e z
  refine ⟨∑ l, fun z => ρ l z • fcl r J 0 (L' l z), Submodule.sum_mem _ fun l _ =>
    Submodule.subset_span ⟨ρ l, hρ l, _, ⟨flatSec_fcl ψ 𝔉 Λ hI hF hr hJ hJo (hL'm l) (hL'inv l),
      fun z j hj => rt_fcl_of_mem hI hr hJ (hL'inv l z) hj⟩, rfl⟩, fun z hz => ?_⟩
  have e1 : g z = ((Fintype.card κ : ℂ)⁻¹) • ∑ k, rt (t k) (g z) := by
    simp only [stab_inv (hg z) _ (ht _), Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  have e : g z = ∑ l, ρ l z • L' l z := by
    rw [e1, hYS z hz]
    funext a
    simp only [L', Pi.smul_apply, Finset.sum_apply, rtF, rightTranslate_apply₂, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e, ← cosetSectionLinear_apply, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul]; rfl
theorem stAsm : StAsm := by
  intro E _ _ _ n v ψ 𝔉 Λ _ hI hA du m R S G hP hJ hK
  have hF := (hA du).1
  obtain ⟨ι, _, r, hr, hu⟩ := classes hI (JH_le_evenIntegralSubgroup (n := n) (v := v) m) (isOpen_JH m)
  have hs : ∀ i z, IsStabilizerInvariant (r i) (EvenUnitaryCongruenceSubgroup n v m) (G z (r i)) := fun i z =>
    sInv_apply_of_equivariant (s := 0) hI (hr i) (JH_le_evenIntegralSubgroup m) (hP z) (hJ z)
  choose G1 hG1 hG1' using fun i => one_class hI hF (hr i) (JH_le_evenIntegralSubgroup m) (isOpen_JH m) R S (fun z => G z (r i)) (hs i)
    (hK (r i) (hr i))
  refine ⟨∑ i, G1 i, Submodule.sum_mem _ fun i _ => hG1 i, fun z hz => ?_⟩
  conv_lhs => rw [sec_decomp (s := 0) hI hr hu (JH_le_evenIntegralSubgroup m) (hP z) (hJ z)]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hG1' i z hz
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
def laurentSubmodule (σ : Type) [Fintype σ] (q : ℝ) : Submodule ℂ ((σ → ℂ) → ℂ) where
  carrier := {ρ | LocalFactorsTheory.Laurent q ρ}
  add_mem' := LocalFactorsTheory.Laurent.add
  zero_mem' := LocalFactorsTheory.Laurent.const 0
  smul_mem' c ρ h := (LocalFactorsTheory.Laurent.const c).mul h
def decayingLaurentSubmodule (σ : Type) [Fintype σ] (q sg : ℝ) : Submodule ℂ ((σ → ℂ) → ℂ) where
  carrier := {ρ | LocalFactorsTheory.Laurent q ρ ∧ ∀ z₀ : σ → ℂ, Tendsto (fun x : ℝ => ρ fun j => z₀ j + ((sg * x : ℝ) : ℂ)) atTop (𝓝 0)}
  add_mem' h h' := ⟨h.1.add h'.1, fun z₀ => by simpa using (h.2 z₀).add (h'.2 z₀)⟩
  zero_mem' := ⟨LocalFactorsTheory.Laurent.const 0, fun z₀ => tendsto_const_nhds⟩
  smul_mem' c ρ h := ⟨(LocalFactorsTheory.Laurent.const c).mul h.1, fun z₀ => by simpa using (h.2 z₀).const_mul c⟩
theorem decayingLaurentSubmodule_le (σ : Type) [Fintype σ] (q sg : ℝ) : decayingLaurentSubmodule σ q sg ≤ laurentSubmodule σ q := fun _ h => h.1
section cmb
variable {Z X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
theorem smul_mem_coefficientCombinations {R : Submodule ℂ (Z → ℂ)} {S : Set (Z → X)} {ρ : Z → ℂ} (hρ : ρ ∈ R) {F : Z → X} (hF : F ∈ S) :
    (fun z => ρ z • F z) ∈ coefficientCombinations R S := Submodule.subset_span ⟨ρ, hρ, F, hF, rfl⟩
theorem coefficientCombinations_mono {R R' : Submodule ℂ (Z → ℂ)} {S S' : Set (Z → X)} (hR : R ≤ R') (hS : S ⊆ S') :
    coefficientCombinations R S ≤ coefficientCombinations R' S' :=
  Submodule.span_mono fun _ ⟨ρ, hρ, F, hF, e⟩ => ⟨ρ, hR hρ, F, hS hF, e⟩
theorem map_mem_coefficientCombinations {R : Submodule ℂ (Z → ℂ)} {S : Set (Z → X)} {S' : Set (Z → Y)} (Φ : X →ₗ[ℂ] Y)
    (h : ∀ F ∈ S, (fun z => Φ (F z)) ∈ S') {G : Z → X} (hG : G ∈ coefficientCombinations R S) : (fun z => Φ (G z)) ∈ coefficientCombinations R S' := by
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨ρ, hρ, F, hF, rfl⟩ := hG
    simpa using smul_mem_coefficientCombinations hρ (h F hF)
  | zero => convert (coefficientCombinations R S').zero_mem using 1; funext z; simp
  | add G G' _ _ ih ih' => convert (coefficientCombinations R S').add_mem ih ih' using 1; funext z; simp
  | smul c G _ ih => convert (coefficientCombinations R S').smul_mem c ih using 1; funext z; simp
theorem exists_basis_coords_of_mem_coefficientCombinations {R : Submodule ℂ (Z → ℂ)} {V : Submodule ℂ (Z → X)} {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℂ V) {G : Z → X} (hG : G ∈ coefficientCombinations R (V : Set (Z → X))) :
    ∃ ρ : ι → Z → ℂ, (∀ i, ρ i ∈ R) ∧ ∀ z, G z = ∑ i, ρ i z • (b i : Z → X) z := by
  obtain ⟨m, ρ, F, hρ, hF, rfl⟩ := exists_fin_sum_of_mem_coefficientCombinations hG
  have hc : ∀ l, F l = ∑ i, b.repr ⟨F l, hF l⟩ i • (b i : Z → X) := fun l => by
    have := b.sum_repr ⟨F l, hF l⟩
    have := congrArg Subtype.val this
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  refine ⟨fun i => ∑ l, b.repr ⟨F l, hF l⟩ i • ρ l, fun i => Submodule.sum_mem _ fun l _ =>
    Submodule.smul_mem _ _ (hρ l), fun z => ?_⟩
  simp only [Finset.sum_apply, Finset.sum_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs => rw [hc l]
  simp [Finset.smul_sum, smul_smul, mul_comm]
end cmb
theorem isOpen_of_mul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {T U : Set G}
    (hT : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) (hU : IsOpen U) (h1 : (1 : G) ∈ U) (hUT : U ⊆ T) : IsOpen T := by
  refine isOpen_iff_forall_mem_open.2 fun a ha => ⟨(fun x => a * x) '' U, fun x hx => ?_,
    isOpenMap_mul_left a U hU, ⟨1, h1, by simp⟩⟩
  obtain ⟨u, hu, rfl⟩ := hx
  exact hT a ha u (hUT hu)
theorem avg_fix {G : Type} [Group G] (J J' : Subgroup G) (hJ' : J' ≤ J) [Finite (J ⧸ J'.subgroupOf J)] :
    ∃ (M : ℕ) (s : Fin M → G), 0 < M ∧ (∀ q, s q ∈ J) ∧ ∀ {X : Type} [AddCommMonoid X] (φ : G → X),
      (∀ j ∈ J', rt j φ = φ) → ∀ j ∈ J, rt j (∑ q, rt (s q) φ) = ∑ q, rt (s q) φ := by
  classical
  let Q := J ⧸ J'.subgroupOf J
  have : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  refine ⟨Fintype.card Q, fun q => (e.symm q).out.1, Fintype.card_pos, fun q => (e.symm q).out.2,
    fun {X} _ φ hφ j hj => ?_⟩
  have hrt : ∀ (a b : G), rt a (rt b φ) = rt (a * b) φ := fun a b => by funext x; simp [rt, mul_assoc]
  have hrt' : ∀ (a : G), ∀ u ∈ J', rt (a * u) φ = rt a φ := fun a u hu => by
    rw [← hrt, hφ u hu]
  let σ : Equiv.Perm Q := MulAction.toPerm (⟨j, hj⟩ : J)
  have key : ∀ q : Q, rt (j * q.out.1) φ = rt (σ q).out.1 φ := fun q => by
    have h1 : (σ q) = QuotientGroup.mk (⟨j, hj⟩ * q.out) := by
      simp only [σ, MulAction.toPerm_apply]
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have h2 : ((σ q).out)⁻¹ * (⟨j, hj⟩ * q.out) ∈ J'.subgroupOf J := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', h1]
    have h3 : j * q.out.1 = (σ q).out.1 * (((σ q).out)⁻¹ * (⟨j, hj⟩ * q.out) : J).1 := by simp
    rw [h3]; exact hrt' _ _ (Subgroup.mem_subgroupOf.1 h2)
  simp only [Finset.smul_sum]
  rw [show rt j (∑ q, rt (e.symm q).out.1 φ) = ∑ q, rt j (rt (e.symm q).out.1 φ) from by
    funext x; simp [rt, Finset.sum_apply]]
  simp only [hrt, key]
  exact Fintype.sum_equiv (e.symm.trans (σ.trans e)) _ _ fun q => by simp
section V
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {du : Bool}
theorem flat_smul (c : ℂ) {f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hf : FlatSec 𝔉 Λ du f) : FlatSec 𝔉 Λ du (c • f) := by
  refine ⟨fun z => ⟨fun _ => Submodule.mem_top, fun a b x => ?_, ?_⟩,
    fun k hk => Submodule.smul_mem _ c (hf.2.1 k hk), ?_⟩
  · simp only [Pi.smul_apply, (hf.1 z).2.1, rightTranslate_smul, smul_comm c]
  · have h := (hf.1 z).2.2
    rw [iff_stab] at h ⊢
    exact Subgroup.isOpen_mono (fun j hj => by
      rw [mem_stab] at hj ⊢; simp only [Pi.smul_apply, rightTranslate_smul, hj]) h
  · have h := hf.2.2
    rw [Sec.setOf_rightTranslate_fixed_eq_stab] at h ⊢
    exact Subgroup.isOpen_mono (fun j hj => by
      rw [mem_stab] at hj ⊢
      funext x z
      have := congrFun (congrFun hj x) z
      simpa using congrArg (c • ·) this) h
def FlatSectionsOfLevel (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉) (du : Bool) (m : ℕ) : Submodule ℂ (ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) where
  carrier := {f | FlatSec 𝔉 Λ du f ∧ ∀ z, ∀ j ∈ EvenUnitaryCongruenceSubgroup n v m, rt j (f z) = f z}
  zero_mem' := ⟨Sec.flat_zero, fun z j hj => rfl⟩
  add_mem' := fun {f g} hf hg => ⟨Sec.flat_add hf.1 hg.1, fun z j hj => by
    simp only [Pi.add_apply, rightTranslate_add, hf.2 z j hj, hg.2 z j hj]⟩
  smul_mem' := fun c f hf => ⟨flat_smul c hf.1, fun z j hj => by
    simp only [Pi.smul_apply, rightTranslate_smul, hf.2 z j hj]⟩
theorem mem_flatSectionsOfLevel_iff {m : ℕ} {f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} :
    f ∈ FlatSectionsOfLevel 𝔉 Λ du m ↔ FlatSec 𝔉 Λ du f ∧ ∀ z, ∀ j ∈ EvenUnitaryCongruenceSubgroup n v m, rt j (f z) = f z := Iff.rfl
theorem finiteDimensional_VJ (hS : FlatSectionProperties ψ 𝔉 Λ du) (m : ℕ) : FiniteDimensional ℂ (FlatSectionsOfLevel 𝔉 Λ du m) := by
  obtain ⟨X, hX, hXf⟩ := hS.adm (EvenUnitaryCongruenceSubgroup n v m) (isOpen_JH m)
  exact Submodule.finiteDimensional_of_le (fun f hf => hXf f hf.1 hf.2)
end V
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem Bd.smul_gen {ι κ : Type} {r : ℝ} (c : SemilocalCompletion v) {X : Matrix ι κ (SemilocalCompletion v)} (hX : Bd r X) :
    Bd (‖c‖ * r) (c • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hX i j) (norm_nonneg _))
theorem semilocal_norm_eq_of_forall_evalAt {x : SemilocalCompletion v} {r : ℝ} (h : ∀ w, ‖evO w x‖ = r) : ‖x‖ = r :=
  le_antisymm (semilocalCompletion_norm_le_iff.2 fun w => (h w).le) ((h (chosenPlaceAbove₂ v)).symm.le.trans (norm_semilocalEval_le _ _))
section pi
variable {ϖ : (SemilocalCompletion v)ˣ} (hϖ : star ϖ.val = ϖ.val) (hϖn : ∀ w, ‖evO w ϖ.val‖ = (residueCardAbove v)⁻¹)
include hϖ in
theorem star_pow_unit (N : ℕ) : star (ϖ ^ N).val = (ϖ ^ N).val := by
  rw [Units.val_pow_eq_pow_val, star_pow, hϖ]
include hϖn in
theorem norm_pi2 (N : ℕ) : ‖(ϖ ^ N).val * (ϖ ^ N).val‖ = εm v (2 * N) := by
  refine semilocal_norm_eq_of_forall_evalAt fun w => ?_
  rw [map_mul, norm_mul, Units.val_pow_eq_pow_val, map_pow, norm_pow, hϖn, εm, ← pow_add, two_mul]
include hϖn in
theorem norm_pi2_inv (N : ℕ) : ‖((ϖ ^ N)⁻¹).val * ((ϖ ^ N)⁻¹).val‖ = (residueCardAbove v) ^ (2 * N) := by
  refine semilocal_norm_eq_of_forall_evalAt fun w => ?_
  have h1 : ‖evO w (ϖ ^ N).val‖ * ‖evO w ((ϖ ^ N)⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have h2 : ‖evO w (ϖ ^ N).val‖ = (residueCardAbove v)⁻¹ ^ N := by rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, hϖn]
  have h3 : ‖evO w ((ϖ ^ N)⁻¹).val‖ = residueCardAbove v ^ N := by
    rw [eq_inv_of_mul_eq_one_right h1, h2, inv_pow, inv_inv]
  rw [map_mul, norm_mul, h3, ← pow_add, two_mul]
include hϖ hϖn in
theorem inv_mul_congruenceSubgroup_mul_mem {N m : ℕ} {j : LocalEvenUnitary n v} (hj : j ∈ EvenUnitaryCongruenceSubgroup n v (m + 2 * N)) :
    (mH (sc (ϖ ^ N)))⁻¹ * j * mH (sc (ϖ ^ N)) ∈ EvenUnitaryCongruenceSubgroup n v m := by
  have hs := star_pow_unit hϖ N
  rw [← map_inv, sc_inv]
  refine mem_evenUnitaryCongruenceSubgroup_of_bound (Bd_blocks.2 ?_)
  obtain ⟨e11, e12, e21, e22⟩ := blk_sub_one (mat (mH (sc (ϖ ^ N)⁻¹) * j * mH (sc (ϖ ^ N))))
  obtain ⟨f11, f12, f21, f22⟩ := blk_sub_one (mat j)
  obtain ⟨h11, h12, h21, h22⟩ := Bd_blocks.1 (mem_evenUnitaryCongruenceSubgroup_iff.1 hj).2
  rw [f11] at h11; rw [f12] at h12; rw [f21] at h21; rw [f22] at h22
  rw [e11, e12, e21, e22, mat_scalarLevi_mul_mul_scalarLevi (star_unit_inv hs) hs, inv_inv]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
    Units.inv_mul, Units.mul_inv, one_smul]
  have hmono : εm v (m + 2 * N) ≤ εm v m := εm_anti (Nat.le_add_right _ _)
  refine ⟨h11.mono hmono, ?_, ?_, h22.mono hmono⟩
  · have := h12.smul_gen (((ϖ ^ N)⁻¹).val * ((ϖ ^ N)⁻¹).val)
    rw [norm_pi2_inv hϖn, εm_mul, εm] at this
    refine this.mono (le_of_eq ?_)
    rw [εm, mul_left_comm, ← mul_pow, mul_inv_cancel₀ (residueCardAbove_pos₂ v).ne', one_pow, mul_one]
    rfl
  · have := h21.smul_gen ((ϖ ^ N).val * (ϖ ^ N).val)
    rw [norm_pi2 hϖn] at this
    exact this.mono (by nlinarith [εm_le_one (v := v) (2 * N), εm_nonneg (v := v) (m + 2 * N)])
theorem star_unit_eq {π : (SemilocalCompletion v)ˣ} (hπ : star π.val = π.val) : star π = π := Units.ext hπ
theorem outerInvolution_scalar {π : (SemilocalCompletion v)ˣ} (hπ : star π.val = π.val) : stU (sc (n := n) π) = sc π⁻¹ := by
  rw [sc, outerInvolution_diagonal, star_unit_eq hπ]; rfl
theorem t_w0 {π : (SemilocalCompletion v)ˣ} (hπ : star π.val = π.val) :
    (mH (sc π) : LocalEvenUnitary n v) * (w0 n (SemilocalCompletion v))⁻¹ = (w0 n (SemilocalCompletion v))⁻¹ * mH (sc π⁻¹) := by
  rw [w0_inv, evenLevi_mul_w0, outerInvolution_scalar hπ]
theorem skewCongruenceAction_eq_skewCongruence (c : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) : skewCongruenceAction c b = skC c.val b := rfl
theorem skewCongruenceAction_add (c : LocalSiegelLevi n v) (b b' : Skew n (SemilocalCompletion v)) : skewCongruenceAction c (b + b') = skewCongruenceAction c b + skewCongruenceAction c b' :=
  Subtype.ext (by simp [skewCongruenceAction_val, Matrix.mul_add, Matrix.add_mul])
theorem path {π : (SemilocalCompletion v)ˣ} (hπ : star π.val = π.val) (bb β : Skew n (SemilocalCompletion v)) (p : LocalEvenUnitary n v) :
    mH (sc π) * ((w0 n (SemilocalCompletion v))⁻¹ * nH bb * (nH β * p)) * mH (sc π) =
      (w0 n (SemilocalCompletion v))⁻¹ * nH (skewCongruenceAction (sc π⁻¹) (bb + β)) * ((mH (sc π))⁻¹ * p * mH (sc π)) := by
  have e1 : (mH (sc π) : LocalEvenUnitary n v) * (w0 n (SemilocalCompletion v))⁻¹ * nH bb * nH β =
      (w0 n (SemilocalCompletion v))⁻¹ * nH (skewCongruenceAction (sc π⁻¹) (bb + β)) * (mH (sc π))⁻¹ := by
    rw [t_w0 hπ, mul_assoc, mul_assoc, ← nH_add, evenLevi_mul_evenUnipotent, ← skewCongruenceAction_eq_skewCongruence, ← map_inv, sc_inv, mul_assoc]
  calc mH (sc π) * ((w0 n (SemilocalCompletion v))⁻¹ * nH bb * (nH β * p)) * mH (sc π)
      = (mH (sc π) * (w0 n (SemilocalCompletion v))⁻¹ * nH bb * nH β) * p * mH (sc π) := by group
    _ = _ := by rw [e1]; group
end pi
def longWeylUnipotentIntegral (φ : LocalEvenUnitary n v → FnL n v) : FnL n v := fun g => ∫ b, φ ((w0 n _)⁻¹ * nH b) g ∂volU n v
def Lop (t : LocalEvenUnitary n v) (φ : LocalEvenUnitary n v → FnL n v) : LocalEvenUnitary n v → FnL n v := fun x => φ (t * x * t)
section lt
variable {ϖ : (SemilocalCompletion v)ˣ} (hϖ : star ϖ.val = ϖ.val) (hϖn : ∀ w, ‖evO w ϖ.val‖ = (residueCardAbove v)⁻¹)
include hϖ hϖn in
theorem rightTranslate_apply_openCell_eq_shift {N : ℕ} (hN : N ≠ 0) {φ : LocalEvenUnitary n v → FnL n v} (hφ : ∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N), rt j φ = φ)
    {s : LocalEvenUnitary n v} (hs : s ∈ EvenUnitaryCongruenceSubgroup n v (2 * N)) : ∃ β : Skew n (SemilocalCompletion v), ∀ bb,
      rt s (Lop (mH (sc (ϖ ^ N))) φ) ((w0 n _)⁻¹ * nH bb) = φ ((w0 n _)⁻¹ * nH (skewCongruenceAction (sc (ϖ ^ N)⁻¹) (bb + β))) := by
  have h2N : 2 * N ≠ 0 := by omega
  obtain ⟨β, hβ, h12⟩ := decomp h2N hs
  have hp : (nH β)⁻¹ * s ∈ EvenUnitaryCongruenceSubgroup n v (2 * N) := mul_mem (inv_mem hβ) hs
  have hs' := star_pow_unit hϖ N
  have ht := torus_conj_mem_congruence_of_lower_block hs' (by rw [norm_pi2 hϖn]; exact εm_le_one _) hp h12
  refine ⟨β, fun bb => ?_⟩
  have key := path (n := n) hs' bb β ((nH β)⁻¹ * s)
  rw [mul_inv_cancel_left] at key
  show φ (mH (sc (ϖ ^ N)) * ((w0 n _)⁻¹ * nH bb * s) * mH (sc (ϖ ^ N))) = _
  rw [key]
  exact congrFun (hφ _ ht) _
variable (u : (SemilocalCompletion v)ˣ) (hu : star (u : SemilocalCompletion v) = -u)
include hϖ hϖn hu in
theorem intertwiningIntegral_rightTranslate_scalarLevi {N : ℕ} (hN : N ≠ 0) {φ : LocalEvenUnitary n v → FnL n v} (hφ : ∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N), rt j φ = φ)
    {s : LocalEvenUnitary n v} (hs : s ∈ EvenUnitaryCongruenceSubgroup n v (2 * N)) :
    longWeylUnipotentIntegral (rt s (Lop (mH (sc (ϖ ^ N))) φ)) = ((abA (sc (n := n) (ϖ ^ N)⁻¹) ^ n)⁻¹ : ℝ) • longWeylUnipotentIntegral φ ∧
    ∀ g, Integrable (fun bb => φ ((w0 n _)⁻¹ * nH bb) g) (volU n v) →
      Integrable (fun bb => rt s (Lop (mH (sc (ϖ ^ N))) φ) ((w0 n _)⁻¹ * nH bb) g) (volU n v) := by
  obtain ⟨β, hβ⟩ := rightTranslate_apply_openCell_eq_shift hϖ hϖn hN hφ hs
  set c : LocalSiegelLevi n v := sc (ϖ ^ N)⁻¹
  refine ⟨funext fun g => ?_, fun g hg => ?_⟩
  · simp only [longWeylUnipotentIntegral, hβ, skewCongruenceAction_add, Pi.smul_apply]
    rw [integral_skewCongruenceAction u hu c (fun y => φ ((w0 n _)⁻¹ * nH (y + skewCongruenceAction c β)) g),
      integral_add_right_eq_self (fun y => φ ((w0 n _)⁻¹ * nH y) g), Complex.real_smul]
  · simp only [hβ, skewCongruenceAction_add]
    exact (integrable_skewCongruenceAction_iff u hu c (F := fun y => φ ((w0 n _)⁻¹ * nH (y + skewCongruenceAction c β)) g)).2 (hg.comp_add_right _)
end lt
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
instance CompactSpace_evenUnitaryCongruence (m : ℕ) : CompactSpace (EvenUnitaryCongruenceSubgroup n v m) :=
  isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset isCompact_evenIntegralSubgroup
    (Subgroup.isClosed_of_isOpen _ (isOpen_JH m)) (JH_le_evenIntegralSubgroup m))
instance Finite_evenUnitaryCongruence_quotient (m m' : ℕ) : Finite (EvenUnitaryCongruenceSubgroup n v m ⧸ (EvenUnitaryCongruenceSubgroup n v m').subgroupOf (EvenUnitaryCongruenceSubgroup n v m)) :=
  Subgroup.quotient_finite_of_isOpen _ ((isOpen_JH m').preimage continuous_subtype_val)
def Top (t : LocalEvenUnitary n v) {M : ℕ} (s : Fin M → LocalEvenUnitary n v) (Δ : ℝ) (φ : LocalEvenUnitary n v → FnL n v) : LocalEvenUnitary n v → FnL n v :=
  (((M : ℂ) * Δ)⁻¹) • ∑ q, rt (s q) (Lop t φ)
theorem Top_apply (t : LocalEvenUnitary n v) {M : ℕ} (s : Fin M → LocalEvenUnitary n v) (Δ : ℝ) (φ : LocalEvenUnitary n v → FnL n v) (x) :
    Top t s Δ φ x = (((M : ℂ) * Δ)⁻¹) • ∑ q, φ (t * (x * s q) * t) := by
  simp [Top, rt, Lop, Finset.sum_apply]
section T
variable {ϖ : (SemilocalCompletion v)ˣ} (hϖ : star ϖ.val = ϖ.val) (hϖn : ∀ w, ‖evO w ϖ.val‖ = (residueCardAbove v)⁻¹)
  {N : ℕ} (hN : N ≠ 0) {M : ℕ} {s : Fin M → LocalEvenUnitary n v} (hM : 0 < M) (hs : ∀ q, s q ∈ EvenUnitaryCongruenceSubgroup n v (2 * N))
  (havg : ∀ (φ : LocalEvenUnitary n v → FnL n v), (∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N + 2 * N), rt j φ = φ) →
    ∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N), rt j (∑ q, rt (s q) φ) = ∑ q, rt (s q) φ)
include hϖ hϖn havg in
theorem Top_fix {φ : LocalEvenUnitary n v → FnL n v} (hφ : ∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N), rt j φ = φ) (Δ : ℝ) :
    ∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N), rt j (Top (mH (sc (ϖ ^ N))) s Δ φ) = Top (mH (sc (ϖ ^ N))) s Δ φ := by
  intro j hj
  have hL : ∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N + 2 * N), rt j (Lop (mH (sc (ϖ ^ N))) φ) = Lop (mH (sc (ϖ ^ N))) φ := by
    intro j' hj'
    have h := inv_mul_congruenceSubgroup_mul_mem hϖ hϖn hj'
    funext x
    show φ (mH (sc (ϖ ^ N)) * (x * j') * mH (sc (ϖ ^ N))) = φ (mH (sc (ϖ ^ N)) * x * mH (sc (ϖ ^ N)))
    have e : mH (sc (ϖ ^ N)) * (x * j') * mH (sc (ϖ ^ N)) =
        mH (sc (ϖ ^ N)) * x * mH (sc (ϖ ^ N)) * ((mH (sc (ϖ ^ N)))⁻¹ * j' * mH (sc (ϖ ^ N))) := by group
    rw [e]; exact congrFun (hφ _ h) _
  rw [Top, rightTranslate_smul, havg _ hL j hj]
theorem Top_eval (t : LocalEvenUnitary n v) {M : ℕ} (s : Fin M → LocalEvenUnitary n v) (Δ : ℝ) (φ : LocalEvenUnitary n v → FnL n v) (x g) :
    Top t s Δ φ x g = ((M : ℂ) * Δ)⁻¹ * ∑ q, rt (s q) (Lop t φ) x g := by
  simp [Top, Finset.sum_apply]
variable (u : (SemilocalCompletion v)ˣ) (hu : star (u : SemilocalCompletion v) = -u)
include hϖ hϖn hN hM hs hu in
theorem leviTwist_translationOperator {φ : LocalEvenUnitary n v → FnL n v} (hφ : ∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N), rt j φ = φ)
    (hint : ∀ g, Integrable (fun bb => φ ((w0 n _)⁻¹ * nH bb) g) (volU n v)) :
    longWeylUnipotentIntegral (Top (mH (sc (ϖ ^ N))) s ((abA (sc (n := n) (ϖ ^ N)⁻¹) ^ n)⁻¹) φ) = longWeylUnipotentIntegral φ ∧
    ∀ g, Integrable (fun bb => Top (mH (sc (ϖ ^ N))) s ((abA (sc (n := n) (ϖ ^ N)⁻¹) ^ n)⁻¹) φ
      ((w0 n _)⁻¹ * nH bb) g) (volU n v) := by
  set Δ : ℝ := (abA (sc (n := n) (ϖ ^ N)⁻¹) ^ n)⁻¹
  have h := fun q => intertwiningIntegral_rightTranslate_scalarLevi hϖ hϖn u hu hN hφ (hs q)
  have hi : ∀ g q, Integrable (fun bb => rt (s q) (Lop (mH (sc (ϖ ^ N))) φ) ((w0 n _)⁻¹ * nH bb) g) (volU n v) :=
    fun g q => (h q).2 g (hint g)
  have hΔ : (Δ : ℂ) ≠ 0 := by
    have : 0 < Δ := inv_pos.2 (pow_pos (absDet_pos₃ _) n)
    exact_mod_cast this.ne'
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨funext fun g => ?_, fun g => ?_⟩
  · simp only [longWeylUnipotentIntegral, Top_eval]
    rw [integral_const_mul, integral_finset_sum _ fun q _ => hi g q]
    have e : ∀ q, ∫ bb, rt (s q) (Lop (mH (sc (ϖ ^ N))) φ) ((w0 n _)⁻¹ * nH bb) g ∂volU n v = Δ * longWeylUnipotentIntegral φ g :=
      fun q => by
        have := congrFun (h q).1 g
        simp only [longWeylUnipotentIntegral, Pi.smul_apply, Complex.real_smul] at this
        rw [this]; simp only [Δ]; push_cast; rfl
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [longWeylUnipotentIntegral]
    field_simp
  · simp only [Top_eval]
    exact (integrable_finsetSum _ fun q _ => hi g q).const_mul _
end T
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def Eqv (G : LocalEvenUnitary n v → FnL n v) : Prop :=
  ∀ a b x, G (mH a * nH b * x) = ((abA a : ℂ) ^ ((0 : ℂ) + n / 2)) • rt a (G x)
open Classical in
def TruncateOffSmallBlockSet (ε : ℝ) (G : LocalEvenUnitary n v → FnL n v) : LocalEvenUnitary n v → FnL n v := fun x => if x ∈ ParabolicSmallBlockSet ε then 0 else G x
theorem evenUnipotent_mem_JH_of_bound {m : ℕ} {b : Skew n (SemilocalCompletion v)} (h : Bd (εm v m) b.1) : nH b ∈ EvenUnitaryCongruenceSubgroup n v m := by
  refine mem_evenUnitaryCongruenceSubgroup_of_bound (Bd_blocks.2 ?_)
  obtain ⟨f11, f12, f21, f22⟩ := blk_sub_one (mat (nH b))
  rw [f11, f12, f21, f22, mat_siegelUnipotent₃]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, sub_self]
  exact ⟨Bd_zero (εm_nonneg m), h, Bd_zero (εm_nonneg m), Bd_zero (εm_nonneg m)⟩
theorem ball_meas (ε : ℝ) : MeasurableSet {b : Skew n (SemilocalCompletion v) | Bd ε b.1} :=
  (skew_ball_compact ε).isClosed.measurableSet
theorem ball_fin (ε : ℝ) : volU n v {b : Skew n (SemilocalCompletion v) | Bd ε b.1} < ⊤ := (skew_ball_compact ε).measure_lt_top
theorem intertwiningIntegral_eq_add_and_integrable {N : ℕ} (hN : N ≠ 0) {G : LocalEvenUnitary n v → FnL n v} (hfix : ∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N), rt j G = G)
    (hint : ∀ g, Integrable (fun bb => G ((w0 n _)⁻¹ * nH bb) g) (volU n v)) :
    longWeylUnipotentIntegral G = (volU n v {b | Bd (εm v (2 * N)) b.1}).toReal • G (w0 n _)⁻¹ + longWeylUnipotentIntegral (TruncateOffSmallBlockSet (εm v (2 * N)) G) ∧
    ∀ g, Integrable (fun bb => TruncateOffSmallBlockSet (εm v (2 * N)) G ((w0 n _)⁻¹ * nH bb) g) (volU n v) := by
  classical
  set ε := εm v (2 * N)
  have hε1 : ε < 1 := εm_lt_one (by omega)
  have hpt : ∀ bb g, G ((w0 n _)⁻¹ * nH bb) g = Set.indicator {b : Skew n (SemilocalCompletion v) | Bd ε b.1}
      (fun _ => G (w0 n _)⁻¹ g) bb + TruncateOffSmallBlockSet ε G ((w0 n _)⁻¹ * nH bb) g := fun bb g => by
    by_cases hb : Bd ε bb.1
    · have h1 : (w0 n (SemilocalCompletion v))⁻¹ * nH bb ∈ ParabolicSmallBlockSet ε := by rw [w0_inv]; exact (w0_mul_evenUnipotent_mem_Om_iff (εm_nonneg _) hε1 bb).2 hb
      have h2 := congrFun (congrFun (hfix _ (evenUnipotent_mem_JH_of_bound hb)) (w0 n _)⁻¹) g
      simp only [rt] at h2
      simp [Set.indicator, hb, TruncateOffSmallBlockSet, h1, h2]
    · have h1 : (w0 n (SemilocalCompletion v))⁻¹ * nH bb ∉ ParabolicSmallBlockSet ε := by rw [w0_inv]; exact fun h => hb ((w0_mul_evenUnipotent_mem_Om_iff (εm_nonneg _) hε1 bb).1 h)
      simp [Set.indicator, hb, TruncateOffSmallBlockSet, h1]
  have hind : ∀ g, Integrable (Set.indicator {b : Skew n (SemilocalCompletion v) | Bd ε b.1} (fun _ => G (w0 n _)⁻¹ g)) (volU n v) :=
    fun g => (integrable_indicator_iff (ball_meas ε)).2 (integrableOn_const (ball_fin ε).ne)
  have hGe : ∀ g, Integrable (fun bb => TruncateOffSmallBlockSet ε G ((w0 n _)⁻¹ * nH bb) g) (volU n v) := fun g => by
    have := (hint g).sub (hind g)
    refine this.congr (Filter.Eventually.of_forall fun bb => ?_)
    simp only [Pi.sub_apply, hpt bb g]; ring
  refine ⟨funext fun g => ?_, hGe⟩
  simp only [longWeylUnipotentIntegral, Pi.add_apply, Pi.smul_apply, hpt _ g]
  rw [integral_add (hind g) (hGe g), integral_indicator_const _ (ball_meas ε), Complex.real_smul]
  rfl
theorem sc_comm (π : (SemilocalCompletion v)ˣ) (a : LocalSiegelLevi n v) : sc π * a = a * sc π := Units.ext (by
  rw [Units.val_mul, Units.val_mul, sc_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one])
theorem t_P {π : (SemilocalCompletion v)ˣ} (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) (x : LocalEvenUnitary n v) :
    mH (sc π) * (mH a * nH b * x) * mH (sc π) = mH a * nH (skC (sc π).val b) * (mH (sc π) * x * mH (sc π)) := by
  have e1 : (mH (sc π) : LocalEvenUnitary n v) * mH a = mH a * mH (sc π) := by rw [← map_mul, sc_comm, map_mul]
  calc mH (sc π) * (mH a * nH b * x) * mH (sc π) = (mH (sc π) * mH a) * nH b * x * mH (sc π) := by group
    _ = mH a * (mH (sc π) * nH b) * x * mH (sc π) := by rw [e1]; group
    _ = _ := by rw [evenLevi_mul_evenUnipotent]; group
theorem Lop_eqv {π : (SemilocalCompletion v)ˣ} {φ : LocalEvenUnitary n v → FnL n v} (h : Eqv φ) : Eqv (Lop (mH (sc π)) φ) := fun a b x => by
  simp only [Lop]; rw [t_P, h]
theorem eqv_rightTranslate {φ : LocalEvenUnitary n v → FnL n v} (h : Eqv φ) (s : LocalEvenUnitary n v) : Eqv (rt s φ) := fun a b x => by
  simp only [rt]; rw [mul_assoc, h]
theorem Top_eqv {π : (SemilocalCompletion v)ˣ} {M : ℕ} (s : Fin M → LocalEvenUnitary n v) (Δ : ℝ) {φ : LocalEvenUnitary n v → FnL n v} (h : Eqv φ) :
    Eqv (Top (mH (sc π)) s Δ φ) := fun a b x => by
  simp only [Top, Pi.smul_apply, Finset.sum_apply, eqv_rightTranslate (Lop_eqv h) _ a b x, rightTranslate_smul, ← Finset.smul_sum,
    smul_comm (((M : ℂ) * Δ)⁻¹)]
  congr 1
  funext g; simp [rt, Finset.sum_apply]
theorem Ge_eqv (ε : ℝ) {G : LocalEvenUnitary n v → FnL n v} (h : Eqv G) : Eqv (TruncateOffSmallBlockSet ε G) := fun a b x => by
  classical
  simp only [TruncateOffSmallBlockSet, parabolic_mul_mem_Om_iff]
  split_ifs
  · funext g; simp [rt]
  · exact h a b x
theorem Ge_fix {ε : ℝ} {m : ℕ} (hm : εm v m ≤ ε) (h1 : ε ≤ 1) {G : LocalEvenUnitary n v → FnL n v}
    (h : ∀ j ∈ EvenUnitaryCongruenceSubgroup n v m, rt j G = G) : ∀ j ∈ EvenUnitaryCongruenceSubgroup n v m, rt j (TruncateOffSmallBlockSet ε G) = TruncateOffSmallBlockSet ε G := fun j hj => by
  classical
  funext x
  simp only [rt, TruncateOffSmallBlockSet, mul_mem_Om_iff_of_mem_JH hm h1 hj]
  split_ifs
  · rfl
  · exact congrFun (h j hj) x
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {du : Bool}
theorem sum_smul_mem_coefficientCombinations {Z X : Type} [AddCommGroup X] [Module ℂ X] {R : Submodule ℂ (Z → ℂ)} {S : Set (Z → X)}
    {m : ℕ} {ρ : Fin m → Z → ℂ} {F : Fin m → Z → X} (hρ : ∀ l, ρ l ∈ R) (hF : ∀ l, F l ∈ S) :
    (fun z => ∑ l, ρ l z • F l z) ∈ coefficientCombinations R S := by
  have e : (fun z => ∑ l, ρ l z • F l z) = ∑ l, fun z => ρ l z • F l z := funext fun z => by simp [Finset.sum_apply]
  rw [e]; exact Submodule.sum_mem _ fun l _ => smul_mem_coefficientCombinations (hρ l) (hF l)
theorem dec_of_hom {ρ : ZZ 𝔉 → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hl : LocalFactorsTheory.Laurent (residueCardAbove v) ρ)
    (hh : ∀ z (s : ℂ), ρ (fun j => z j + s) = (r : ℂ) ^ (boolSignComplex du * s) * ρ z) : ρ ∈ decayingLaurentSubmodule (FamilyBlockIndex 𝔉) (residueCardAbove v) (dualSignReal du) := by
  refine ⟨hl, fun z₀ => ?_⟩
  simp_rw [hh]
  have e : ∀ x : ℝ, (r : ℂ) ^ (boolSignComplex du * ((dualSignReal du * x : ℝ) : ℂ)) = ((r ^ x : ℝ) : ℂ) := fun x => by
    rw [Complex.ofReal_cpow hr0.le]; congr 1; cases du <;> simp [boolSignComplex, dualSignReal]
  simp_rw [e]
  have ht := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_rpow_atTop_of_base_lt_one r (by linarith) hr1)
  simpa using ht.mul_const (ρ z₀)
theorem absDet_le_one {a : LocalSiegelLevi n v} (h : ∀ w, ‖evO w a.val.det‖ ≤ 1) : abA a ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun w _ => h w
theorem exists_apply_scalarLevi_eq_sum_flat (hI : IwasawaProperties n v) (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) {f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hf : FlatSec 𝔉 Λ du f)
    {π : (SemilocalCompletion v)ˣ} (hπ : star π.val = π.val) (hπ1 : ‖π.val * π.val‖ ≤ 1) {y : LocalEvenUnitary n v} (hy : y ∈ EvenUnitaryIntegralPoints n v) :
    ∃ a : LocalSiegelLevi n v, (∀ w, ‖evO w a.val.det‖ ≤ 1) ∧ (abA a = 1 → Bd ‖π.val * π.val‖ (mat y).toBlocks₂₂) ∧
    ∃ (m : ℕ) (ρ : Fin m → ZZ 𝔉 → ℂ) (F : Fin m → ZZ 𝔉 → FnL n v), (∀ l, LocalFactorsTheory.Laurent (residueCardAbove v) (ρ l) ∧
      F l ∈ flatWhittakerFamilies 𝔉 Λ du ∧ ∀ z (s : ℂ), ρ l (fun j => z j + s) = (abA a : ℂ) ^ (boolSignComplex du * s) * ρ l z) ∧
      ∀ z, f z (mH (sc π) * y * mH (sc π)) = ∑ l, ρ l z • F l z := by
  obtain ⟨a, b, k, hk, e⟩ := hI.2.1 (mH (sc π) * y * mH (sc π))
  obtain ⟨h1, h2⟩ := height hπ hπ1 hy hk e
  obtain ⟨m, ρ, F, hρ, hsum⟩ := hF.tr (fun z => f z k) (hf.2.1 k hk) a
  refine ⟨a, h1, h2, m, fun l z => (abA a : ℂ) ^ ((0 : ℂ) + n / 2) * ρ l z, F, fun l =>
    ⟨(LocalFactorsTheory.Laurent.const _).mul (hρ l).1, (hρ l).2.1, fun z s => by simp only; rw [(hρ l).2.2]; ring⟩, fun z => ?_⟩
  rw [e, (hf.1 z).2.1, hsum z, Finset.smul_sum]
  simp [smul_smul]
section V
variable {ϖ : (SemilocalCompletion v)ˣ} (hϖ : star ϖ.val = ϖ.val) (hϖn : ∀ w, ‖evO w ϖ.val‖ = (residueCardAbove v)⁻¹)
  {N : ℕ} (hN : N ≠ 0) {M : ℕ} {s : Fin M → LocalEvenUnitary n v} (hs : ∀ q, s q ∈ EvenUnitaryCongruenceSubgroup n v (2 * N))
  (hI : IwasawaProperties n v) (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) {f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hf : FlatSec 𝔉 Λ du f)
include hϖ hϖn hN hs hI hF hf in
theorem val_Ge (Δ : ℝ) {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) :
    (fun z => TruncateOffSmallBlockSet (εm v (2 * N)) (Top (mH (sc (ϖ ^ N))) s Δ (f z)) k) ∈
      coefficientCombinations (decayingLaurentSubmodule (FamilyBlockIndex 𝔉) (residueCardAbove v) (dualSignReal du)) (flatWhittakerFamilies 𝔉 Λ du : Set (ZZ 𝔉 → FnL n v)) := by
  classical
  have hs' := star_pow_unit hϖ N
  have hn2 := norm_pi2 hϖn N
  have hπ1 : ‖(ϖ ^ N).val * (ϖ ^ N).val‖ ≤ 1 := by rw [hn2]; exact εm_le_one _
  have hε1 : εm v (2 * N) ≤ 1 := εm_le_one _
  by_cases hk' : k ∈ ParabolicSmallBlockSet (εm v (2 * N))
  · have e : (fun z => TruncateOffSmallBlockSet (εm v (2 * N)) (Top (mH (sc (ϖ ^ N))) s Δ (f z)) k) = 0 := by
      funext z; simp [TruncateOffSmallBlockSet, hk']
    rw [e]; exact zero_mem _
  have e : (fun z => TruncateOffSmallBlockSet (εm v (2 * N)) (Top (mH (sc (ϖ ^ N))) s Δ (f z)) k) =
      (((M : ℂ) * Δ)⁻¹) • ∑ q, fun z => f z (mH (sc (ϖ ^ N)) * (k * s q) * mH (sc (ϖ ^ N))) := by
    funext z; simp [TruncateOffSmallBlockSet, hk', Top_apply, Finset.sum_apply]
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ => ?_)
  have hy : k * s q ∈ EvenUnitaryIntegralPoints n v := mul_mem hk (JH_le_evenIntegralSubgroup _ (hs q))
  obtain ⟨a, h1, h2, m, ρ, F, hρ, hsum⟩ := exists_apply_scalarLevi_eq_sum_flat hI hF hf hs' hπ1 hy
  have hlt : abA a < 1 := lt_of_le_of_ne (absDet_le_one h1) fun ha => by
    have := mem_Om_of_integral_of_block_bound hy (h2 ha)
    rw [hn2, mul_mem_Om_iff_of_mem_JH le_rfl hε1 (hs q)] at this
    exact hk' this
  rw [show (fun z => f z (mH (sc (ϖ ^ N)) * (k * s q) * mH (sc (ϖ ^ N)))) = fun z => ∑ l, ρ l z • F l z from
    funext hsum]
  exact sum_smul_mem_coefficientCombinations (fun l => dec_of_hom (absDet_pos₃ a) hlt (hρ l).1 (hρ l).2.2) fun l => (hρ l).2.1
include hϖ hϖn hN hs hI hF hf in
theorem apply_antidiagWeyl_inv_mem_coefficientCombinations (Δ : ℝ) :
    (fun z => Top (mH (sc (ϖ ^ N))) s Δ (f z) (w0 n _)⁻¹) ∈
      coefficientCombinations (laurentSubmodule (FamilyBlockIndex 𝔉) (residueCardAbove v)) (flatWhittakerFamilies 𝔉 Λ du : Set (ZZ 𝔉 → FnL n v)) := by
  have hs' := star_pow_unit hϖ N
  have hπ1 : ‖(ϖ ^ N).val * (ϖ ^ N).val‖ ≤ 1 := by rw [norm_pi2 hϖn]; exact εm_le_one _
  have e : (fun z => Top (mH (sc (ϖ ^ N))) s Δ (f z) (w0 n _)⁻¹) =
      (((M : ℂ) * Δ)⁻¹) • ∑ q, fun z => f z (mH (sc (ϖ ^ N)) * ((w0 n _)⁻¹ * s q) * mH (sc (ϖ ^ N))) := by
    funext z; simp [Top_apply, Finset.sum_apply]
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ => ?_)
  have hy : (w0 n (SemilocalCompletion v))⁻¹ * s q ∈ EvenUnitaryIntegralPoints n v := mul_mem (inv_mem antidiagWeyl_mem_evenUnitaryIntegralPoints) (JH_le_evenIntegralSubgroup _ (hs q))
  obtain ⟨a, h1, h2, m, ρ, F, hρ, hsum⟩ := exists_apply_scalarLevi_eq_sum_flat hI hF hf hs' hπ1 hy
  rw [show (fun z => f z (mH (sc (ϖ ^ N)) * ((w0 n _)⁻¹ * s q) * mH (sc (ϖ ^ N)))) = fun z => ∑ l, ρ l z • F l z from
    funext hsum]
  exact sum_smul_mem_coefficientCombinations (fun l => (hρ l).1) fun l => (hρ l).2.1
end V
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {du : Bool}
theorem laurent_smul_mem_coefficientCombinations {Z X : Type} [Fintype Z] [AddCommGroup X] [Module ℂ X] {q : ℝ} {S : Set ((Z → ℂ) → X)}
    {ρ : (Z → ℂ) → ℂ} (hρ : LocalFactorsTheory.Laurent q ρ) {Y : (Z → ℂ) → X} (hY : Y ∈ coefficientCombinations (laurentSubmodule Z q) S) :
    (fun z => ρ z • Y z) ∈ coefficientCombinations (laurentSubmodule Z q) S := by
  induction hY using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨ρ', hρ', F, hF, rfl⟩ := hG
    simpa [smul_smul] using smul_mem_coefficientCombinations (R := laurentSubmodule Z q) (S := S) (ρ := fun z => ρ z * ρ' z) (hρ.mul hρ') hF
  | zero => convert (coefficientCombinations (laurentSubmodule Z q) S).zero_mem using 1; funext z; simp
  | add G G' _ _ ih ih' => convert (coefficientCombinations (laurentSubmodule Z q) S).add_mem ih ih' using 1; funext z; simp
  | smul c G _ ih => convert (coefficientCombinations (laurentSubmodule Z q) S).smul_mem c ih using 1; funext z; simp [smul_comm c]
theorem intertwiningIntegral_sum_smul {ι : Type} (t : Finset ι) (c : ι → ℂ) (F : ι → LocalEvenUnitary n v → FnL n v)
    (h : ∀ i g, Integrable (fun bb => F i ((w0 n _)⁻¹ * nH bb) g) (volU n v)) :
    longWeylUnipotentIntegral (∑ i ∈ t, c i • F i) = ∑ i ∈ t, c i • longWeylUnipotentIntegral (F i) := by
  funext g
  simp only [longWeylUnipotentIntegral, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_finset_sum _ fun i _ => (h i g).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
theorem det_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (L Y : Fin d → ℂ) (h : ∀ i, L i = Y i + ∑ j, A i j * L j)
    (i : Fin d) : (1 - A).det * L i = ∑ j, (1 - A).adjugate i j * Y j := by
  have h1 : (1 - A) *ᵥ L = Y := funext fun i => by
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, h i]; simp [mulVec, dotProduct]
  have h2 := congrFun (congrArg (fun x => (1 - A).adjugate *ᵥ x) h1) i
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at h2
  rw [h2]; simp [mulVec, dotProduct]
theorem nonzeroOnDiagonalLines_det_one_sub {d : ℕ} {A : Fin d → Fin d → ZZ 𝔉 → ℂ} (hA : ∀ i j, A i j ∈ decayingLaurentSubmodule (FamilyBlockIndex 𝔉) (residueCardAbove v) (dualSignReal du)) :
    NonzeroOnDiagonalLines fun z => (1 - Matrix.of fun i j => A i j z).det := fun z₀ => by
  have hc : Continuous fun M : Matrix (Fin d) (Fin d) ℂ => (1 - M).det := (continuous_const.sub continuous_id).matrix_det
  have hM : Tendsto (fun x : ℝ => Matrix.of fun i j => A i j fun k => z₀ k + ((dualSignReal du * x : ℝ) : ℂ)) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (hA i j).2 z₀
  have ht := (hc.tendsto 0).comp hM
  simp only [sub_zero, det_one] at ht
  obtain ⟨x, hx⟩ := (ht.eventually_ne one_ne_zero).exists
  exact ⟨_, hx⟩
theorem rat_core (hψ : IsUnramifiedAdditiveDatum ψ) (hI : IwasawaProperties n v) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (du : Bool) {N : ℕ} (hN : N ≠ 0) :
    ∃ D : ZZ 𝔉 → ℂ, LocalFactorsTheory.Laurent (residueCardAbove v) D ∧ NonzeroOnDiagonalLines D ∧ ∀ f ∈ FlatSectionsOfLevel 𝔉 Λ du (2 * N),
      ∃ Y ∈ coefficientCombinations (laurentSubmodule (FamilyBlockIndex 𝔉) (residueCardAbove v)) (flatWhittakerFamilies 𝔉 Λ du : Set (ZZ 𝔉 → FnL n v)), ∀ z,
        (∀ f' ∈ FlatSectionsOfLevel 𝔉 Λ du (2 * N), ∀ g, Integrable (fun bb => f' z ((w0 n _)⁻¹ * nH bb) g) (volU n v)) →
        D z • longWeylUnipotentIntegral (f z) = Y z := by
  obtain ⟨ϖ, hϖ, hϖn⟩ := exists_fixed_unif hψ
  obtain ⟨u, hu⟩ := skew_unit hψ
  obtain ⟨hF, hS⟩ := hA du
  haveI := finiteDimensional_VJ hS (2 * N)
  set V := FlatSectionsOfLevel 𝔉 Λ du (2 * N)
  let b := Module.finBasis ℂ V
  set d := Module.finrank ℂ V
  obtain ⟨M, s, hM, hs, havg⟩ := avg_fix (EvenUnitaryCongruenceSubgroup n v (2 * N)) (EvenUnitaryCongruenceSubgroup n v (2 * N + 2 * N)) (antitone_JH (by omega))
  have havg' : ∀ (φ : LocalEvenUnitary n v → FnL n v), (∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N + 2 * N), rt j φ = φ) →
      ∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N), rt j (∑ q, rt (s q) φ) = ∑ q, rt (s q) φ := fun φ hφ => havg φ hφ
  set t : LocalEvenUnitary n v := mH (sc (ϖ ^ N))
  set Δ : ℝ := (abA (sc (n := n) (ϖ ^ N)⁻¹) ^ n)⁻¹
  set ε := εm v (2 * N)
  have hε1 : ε ≤ 1 := εm_le_one _
  have hbi : ∀ i, FlatSec 𝔉 Λ du (b i : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) ∧
      ∀ z, ∀ j ∈ EvenUnitaryCongruenceSubgroup n v (2 * N), rt j ((b i : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z) = (b i : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z :=
    fun i => (b i).2
  have hG : ∀ i, ∃ A : Fin d → ZZ 𝔉 → ℂ, (∀ j, A j ∈ decayingLaurentSubmodule (FamilyBlockIndex 𝔉) (residueCardAbove v) (dualSignReal du)) ∧
      ∀ z, TruncateOffSmallBlockSet ε (Top t s Δ ((b i : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z)) = ∑ j, A j z • (b j : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z :=
    fun i => by
      obtain ⟨G', hG', hGe⟩ := stAsm E n v ψ 𝔉 Λ hψ hI hA du (2 * N) (decayingLaurentSubmodule (FamilyBlockIndex 𝔉) (residueCardAbove v) (dualSignReal du)) Set.univ
        (fun z => TruncateOffSmallBlockSet ε (Top t s Δ ((b i : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z)))
        (fun z => Ge_eqv ε (Top_eqv s Δ ((hbi i).1.1 z).2.1))
        (fun z => Ge_fix le_rfl hε1 (Top_fix hϖ hϖn havg' ((hbi i).2 z) Δ))
        (fun k hk => ⟨_, val_Ge hϖ hϖn hN hs hI hF (hbi i).1 Δ hk, fun z _ => rfl⟩)
      have e : (fun z => TruncateOffSmallBlockSet ε (Top t s Δ ((b i : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z))) = G' := funext fun z => hGe z trivial
      rw [← e] at hG'
      exact exists_basis_coords_of_mem_coefficientCombinations b hG'
  choose A hA hGA using hG
  let vol : ℂ := ((volU n v {b | Bd ε b.1}).toReal : ℂ)
  let y : Fin d → ZZ 𝔉 → FnL n v := fun i z => vol • Top t s Δ ((b i : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z) (w0 n _)⁻¹
  have hy : ∀ i, y i ∈ coefficientCombinations (laurentSubmodule (FamilyBlockIndex 𝔉) (residueCardAbove v)) (flatWhittakerFamilies 𝔉 Λ du : Set (ZZ 𝔉 → FnL n v)) := fun i => by
    have := Submodule.smul_mem _ vol (apply_antidiagWeyl_inv_mem_coefficientCombinations hϖ hϖn hN hs hI hF (hbi i).1 Δ)
    convert this using 1
  have hrel : ∀ z, (∀ f' ∈ V, ∀ g, Integrable (fun bb => f' z ((w0 n _)⁻¹ * nH bb) g) (volU n v)) →
      ∀ i g, longWeylUnipotentIntegral ((b i : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z) g = y i z g +
        ∑ j, A i j z * longWeylUnipotentIntegral ((b j : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z) g := by
    intro z hz i g
    obtain ⟨h1, h2⟩ := leviTwist_translationOperator hϖ hϖn hN hM hs u hu ((hbi i).2 z) (hz _ (b i).2)
    obtain ⟨h3, h4⟩ := intertwiningIntegral_eq_add_and_integrable hN (Top_fix hϖ hϖn havg' ((hbi i).2 z) Δ) h2
    have h5 : longWeylUnipotentIntegral (TruncateOffSmallBlockSet ε (Top t s Δ ((b i : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z))) =
        ∑ j, A i j z • longWeylUnipotentIntegral ((b j : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z) := by
      rw [hGA i z, intertwiningIntegral_sum_smul _ _ _ fun j g => hz _ (b j).2 g]
    rw [← h1, h3, h5]
    simp [y, vol, Finset.sum_apply, Complex.real_smul]
    rfl
  let Am : ZZ 𝔉 → Matrix (Fin d) (Fin d) ℂ := fun z => Matrix.of fun i j => A i j z
  have hLM : LC.IsLaurentMatrix (residueCardAbove v) Am := fun i j => (hA i j).1
  have hadj := (LC.IsLaurentMatrix.one_sub hLM).adj
  refine ⟨fun z => (1 - Am z).det, (LC.IsLaurentMatrix.one_sub hLM).det, nonzeroOnDiagonalLines_det_one_sub hA, fun f hf => ?_⟩
  let c := b.repr ⟨f, hf⟩
  have hfb : ∀ z, f z = ∑ i, c i • (b i : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z := fun z => by
    have := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    conv_lhs => rw [← this]
    simp [Finset.sum_apply]
    rfl
  let Y' : Fin d → ZZ 𝔉 → FnL n v := fun i z => ∑ j, (1 - Am z).adjugate i j • y j z
  have hY' : ∀ i, Y' i ∈ coefficientCombinations (laurentSubmodule (FamilyBlockIndex 𝔉) (residueCardAbove v)) (flatWhittakerFamilies 𝔉 Λ du : Set (ZZ 𝔉 → FnL n v)) := fun i => by
    have e : Y' i = ∑ j, fun z => (1 - Am z).adjugate i j • y j z := funext fun z => by simp [Y', Finset.sum_apply]
    rw [e]; exact Submodule.sum_mem _ fun j _ => laurent_smul_mem_coefficientCombinations (hadj i j) (hy j)
  refine ⟨∑ i, c i • Y' i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hY' i), fun z hz => ?_⟩
  rw [hfb z, intertwiningIntegral_sum_smul _ _ _ fun i g => hz _ (b i).2 g]
  funext g
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, det_eq (Am z) (fun i => longWeylUnipotentIntegral ((b i : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) z) g) (fun i => y i z g)
    (fun i => hrel z hz i g) i]
  simp [Y', Finset.sum_apply, Finset.mul_sum]
end UnitaryLift.Rat
end
end
