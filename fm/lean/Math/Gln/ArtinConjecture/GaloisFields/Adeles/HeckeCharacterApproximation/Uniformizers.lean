import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.FinitePlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCharacterApproximation₂
open ArtinGaloisProofs.HeckeCharacterOfForm
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [NumberField F]

theorem complexCompletionEquiv_algebraMap₂ {w : InfinitePlace F} (hw : w.IsComplex) (y : F) : eC hw (algebraMap F w.Completion y) = w.embedding y := by
  rw [InfinitePlace.Completion.algebraMap_apply, InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
  exact InfinitePlace.Completion.extensionEmbedding_coe w _

def pi (v : RamanujanSelberg.Pl F) : (v.adicCompletion F)ˣ := Classical.choose (unifEx v)
theorem pi_spec (v : RamanujanSelberg.Pl F) : RamanujanSelberg.Unif v (pi v) := Classical.choose_spec (unifEx v)

theorem exp_ne (s : ℝ) : ((Real.exp s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos s).ne'

def Cinf (T : Finset (RamanujanSelberg.Pl F)) (w : InfinitePlace F) : Set (LocalProductSubgroup T) :=
  if hw : w.IsReal then
    Set.range (fun s : Set.Icc (0 : ℝ) 1 =>
      (⟨uI w (eR hw) (Units.mk0 (Real.exp s) (Real.exp_pos s).ne'), infiniteLocalIdele_mem_localProductSubgroup T _ _ _⟩ : LocalProductSubgroup T)) ∪
    {⟨uI w (eR hw) (-1), infiniteLocalIdele_mem_localProductSubgroup T _ _ _⟩}
  else
    Set.range (fun z : Circle =>
      (⟨uI w (eC (InfinitePlace.not_isReal_iff_isComplex.1 hw)) (Units.mk0 (z : ℂ) (Circle.coe_ne_zero z)),
        infiniteLocalIdele_mem_localProductSubgroup T _ _ _⟩ : LocalProductSubgroup T)) ∪
    Set.range (fun s : Set.Icc (0 : ℝ) 1 =>
      (⟨uI w (eC (InfinitePlace.not_isReal_iff_isComplex.1 hw)) (Units.mk0 _ (exp_ne s)), infiniteLocalIdele_mem_localProductSubgroup T _ _ _⟩ : LocalProductSubgroup T))

def ApproximationCompactSet (T : Finset (RamanujanSelberg.Pl F)) : Set (LocalProductSubgroup T) :=
  (⋃ v : T, Set.range (fun k : (v.1.adicCompletionIntegers F)ˣ => (⟨uO v k, finiteLocalIdele_mem_localProductSubgroup v.2 _⟩ : LocalProductSubgroup T)) ∪
    {⟨uF v (pi v.1), finiteLocalIdele_mem_localProductSubgroup v.2 _⟩}) ∪ ⋃ w, Cinf T w

instance unitsO_cpt (v : RamanujanSelberg.Pl F) : CompactSpace ((v.adicCompletionIntegers F)ˣ) := inferInstance

theorem cptO (T : Finset (RamanujanSelberg.Pl F)) (v : T) :
    IsCompact (Set.range (fun k : (v.1.adicCompletionIntegers F)ˣ => (⟨uO v k, finiteLocalIdele_mem_localProductSubgroup v.2 _⟩ : LocalProductSubgroup T))) :=
  isCompact_range ((continuous_uO v.1).subtype_mk _)

theorem isCompact_Cset (T : Finset (RamanujanSelberg.Pl F)) : IsCompact (ApproximationCompactSet T) := by
  refine (isCompact_iUnion fun v => (cptO T v).union isCompact_singleton).union
    (isCompact_iUnion fun w => ?_)
  unfold Cinf
  split_ifs with hw
  · refine (isCompact_range ?_).union isCompact_singleton
    exact ((continuous_infiniteLocalIdele w _ (continuous_realCompletionEquiv_symm hw)).comp
      (cont_mk0 (Real.continuous_exp.comp continuous_subtype_val) _)).subtype_mk _
  · refine (isCompact_range ?_).union (isCompact_range ?_)
    · exact ((continuous_infiniteLocalIdele w _ (continuous_eC_symm _)).comp (cont_mk0 continuous_subtype_val _)).subtype_mk _
    · exact ((continuous_infiniteLocalIdele w _ (continuous_eC_symm _)).comp
        (cont_mk0 (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_subtype_val)) _)).subtype_mk _

theorem localUnit_mem_approximationCompactSet {T : Finset (RamanujanSelberg.Pl F)} {v : RamanujanSelberg.Pl F} (hv : v ∈ T) (k : (v.adicCompletionIntegers F)ˣ) :
    (⟨uO v k, finiteLocalIdele_mem_localProductSubgroup hv _⟩ : LocalProductSubgroup T) ∈ ApproximationCompactSet T :=
  Or.inl (Set.mem_iUnion.2 ⟨⟨v, hv⟩, Or.inl ⟨k, rfl⟩⟩)

theorem uniformizer_mem_approximationCompactSet {T : Finset (RamanujanSelberg.Pl F)} {v : RamanujanSelberg.Pl F} (hv : v ∈ T) :
    (⟨uF v (pi v), finiteLocalIdele_mem_localProductSubgroup hv _⟩ : LocalProductSubgroup T) ∈ ApproximationCompactSet T :=
  Or.inl (Set.mem_iUnion.2 ⟨⟨v, hv⟩, Or.inr rfl⟩)

theorem memInf {T : Finset (RamanujanSelberg.Pl F)} {w : InfinitePlace F} {y : LocalProductSubgroup T} (h : y ∈ Cinf T w) : y ∈ ApproximationCompactSet T :=
  Or.inr (Set.mem_iUnion.2 ⟨w, h⟩)

theorem neg_one_real_mem_compactSet (T : Finset (RamanujanSelberg.Pl F)) {w : InfinitePlace F} (hw : w.IsReal) :
    (⟨uI w (eR hw) (-1), infiniteLocalIdele_mem_localProductSubgroup T _ _ _⟩ : LocalProductSubgroup T) ∈ ApproximationCompactSet T :=
  memInf (by unfold Cinf; rw [dif_pos hw]; exact Or.inr rfl)

theorem memRexp (T : Finset (RamanujanSelberg.Pl F)) {w : InfinitePlace F} (hw : w.IsReal) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (⟨uI w (eR hw) (Units.mk0 (Real.exp s) (Real.exp_pos s).ne'), infiniteLocalIdele_mem_localProductSubgroup T _ _ _⟩ : LocalProductSubgroup T) ∈ ApproximationCompactSet T :=
  memInf (by unfold Cinf; rw [dif_pos hw]; exact Or.inl ⟨⟨s, hs⟩, rfl⟩)

theorem circle_complex_mem_compactSet (T : Finset (RamanujanSelberg.Pl F)) {w : InfinitePlace F} (hw : w.IsComplex) (z : Circle) :
    (⟨uI w (eC hw) (Units.mk0 (z : ℂ) (Circle.coe_ne_zero z)), infiniteLocalIdele_mem_localProductSubgroup T _ _ _⟩ : LocalProductSubgroup T) ∈ ApproximationCompactSet T :=
  memInf (by unfold Cinf; rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw)]; exact Or.inl ⟨z, rfl⟩)

theorem memCexp (T : Finset (RamanujanSelberg.Pl F)) {w : InfinitePlace F} (hw : w.IsComplex) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (⟨uI w (eC hw) (Units.mk0 _ (exp_ne s)), infiniteLocalIdele_mem_localProductSubgroup T _ _ _⟩ : LocalProductSubgroup T) ∈ ApproximationCompactSet T :=
  memInf (by unfold Cinf; rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw)]; exact Or.inr ⟨⟨s, hs⟩, rfl⟩)

theorem matrix_eq_det_smul_one_of_eq_one {n : ℕ} (h : n = 1) (M : Matrix (Fin n) (Fin n) ℂ) : M = M.det • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  subst h
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.det_unique]

end ArtinGaloisProofs.HeckeCharacterApproximation₂
