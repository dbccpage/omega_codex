import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.WhittakerExpansion
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 : ℝ}
open CellEstimates.MirabolicSeriesAndConstantTerms
theorem quot_transport {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H] [IsTopologicalGroup G]
    [IsTopologicalGroup H] (Φ : G ≃ₜ* H) {Γ : Subgroup G} {Γ' : Subgroup H}
    (hΓ : ∀ g, g ∈ Γ ↔ Φ g ∈ Γ') {ν : Measure G} [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    {E : Set G} (hE : IsFundamentalDomain Γ E ν) (h1 : ν E = 1) (hK : ∃ K, IsCompact K ∧ E ⊆ K) :
    ∃ (ν' : Measure H) (D : Set H), ν'.IsMulLeftInvariant ∧ ν'.IsMulRightInvariant ∧
      IsFundamentalDomain Γ' D ν' ∧ ν' D = 1 ∧ ∃ K, IsCompact K ∧ D ⊆ K := by
  let e : G ≃ᵐ H := Φ.toHomeomorph.toMeasurableEquiv
  have he : ∀ x, e x = Φ x := fun _ => rfl
  have hm : Measurable Φ := e.measurable
  refine ⟨ν.map e, e.symm ⁻¹' E, ⟨fun h => ?_⟩, ⟨fun h => ?_⟩, ?_, ?_, ?_⟩
  · rw [Measure.map_map (measurable_const_mul h) e.measurable]
    conv_rhs => rw [← map_mul_left_eq_self ν (Φ.symm h),
      Measure.map_map e.measurable (measurable_const_mul _)]
    congr 1; funext x; simp [he]
  · rw [Measure.map_map (measurable_mul_const h) e.measurable]
    conv_rhs => rw [← map_mul_right_eq_self ν (Φ.symm h),
      Measure.map_map e.measurable (measurable_mul_const _)]
    congr 1; funext x; simp [he]
  · refine hE.preimage_of_equiv (e.measurePreserving_symm ν).quasiMeasurePreserving
      (e := fun γ => ⟨Φ γ, (hΓ _).1 γ.2⟩) ⟨fun a b h => Subtype.ext (Φ.injective (congrArg Subtype.val h)),
        fun γ => ⟨⟨Φ.symm γ, (hΓ _).2 (by simp)⟩, by simp⟩⟩ fun γ x => ?_
    show Φ.symm (Φ γ * x) = γ * Φ.symm x
    simp
  · rw [e.map_apply, ← Set.preimage_comp]; simpa using h1
  · obtain ⟨K, hK, hEK⟩ := hK
    exact ⟨_, Φ.toHomeomorph.symm.isCompact_preimage.2 hK, Set.preimage_mono hEK⟩
section pair
variable {A B : Type} [CommRing A] [CommRing B] {m : ℕ}
def x1pairM (a : Matrix (Fin m) (Fin m) A) (b : Matrix (Fin m) (Fin m) B) : Matrix (Fin m) (Fin m) (A × B) :=
  Matrix.of fun i j => (a i j, b i j)
theorem x1pairM_mul (a a' : Matrix (Fin m) (Fin m) A) (b b' : Matrix (Fin m) (Fin m) B) :
    x1pairM a b * x1pairM a' b' = x1pairM (a * a') (b * b') := by
  ext i j <;> simp [x1pairM, Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum]
theorem x1pairM_one : x1pairM (1 : Matrix (Fin m) (Fin m) A) (1 : Matrix (Fin m) (Fin m) B) = 1 := by
  ext i j <;> by_cases h : i = j <;> simp [x1pairM, Matrix.one_apply, h]
def glPair : GL (Fin (m + 1)) A × GL (Fin (m + 1)) B ≃* GL (Fin (m + 1)) (A × B) where
  toFun a := ⟨x1pairM a.1.val a.2.val, x1pairM (a.1⁻¹).val (a.2⁻¹).val, by simp [x1pairM_mul, x1pairM_one],
    by simp [x1pairM_mul, x1pairM_one]⟩
  invFun g := (cR g, cf g)
  left_inv _ := Prod.ext (Units.ext rfl) (Units.ext rfl)
  right_inv _ := Units.ext rfl
  map_mul' _ _ := Units.ext (x1pairM_mul _ _ _ _).symm
theorem fstComponent_glPair (a : GL (Fin (m + 1)) A × GL (Fin (m + 1)) B) : cR (glPair a) = a.1 := Units.ext rfl
theorem sndComponent_glPair (a : GL (Fin (m + 1)) A × GL (Fin (m + 1)) B) : cf (glPair a) = a.2 := Units.ext rfl
theorem mem_unipotentGroup_iff_unitriangular {k : ℕ} {u : GL (Fin k) A} : u ∈ NN k A ↔ UniT u :=
  ⟨fun h i j hj => (h i j (Nat.zero_le _) hj).trans (by simp [Matrix.one_apply, eq_comm]),
    fun h i j _ hj => (h i j hj).trans (by simp [Matrix.one_apply, eq_comm])⟩
theorem x1supA_succ (u : Matrix (Fin (m + 1)) (Fin (m + 1)) A) :
    supA u = ∑ i : Fin m, u i.castSucc i.succ := by
  rw [superdiagonalSum_fin, Fin.sum_univ_castSucc]
  have : ∑ j : Fin (m + 1), (if (j : ℕ) = (Fin.last m : ℕ) + 1 then u (Fin.last m) j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; simp; omega)
  rw [this, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i.succ, if_pos (by simp)]
  · intro j _ hj
    exact if_neg fun h => hj (Fin.ext (by simpa using h))
  · simp
theorem unipotentCharacter_eq_superdiagonalSum (f : A → ℂ) (u : GL (Fin (m + 1)) A) : unipotentGenericCharacter f u = f (supA u.val) := by
  rw [x1supA_succ]; rfl
theorem glPair_mem_unipotentGroup_iff {a : GL (Fin (m + 1)) A × GL (Fin (m + 1)) B} :
    glPair a ∈ NN (m + 1) (A × B) ↔ UniT a.1 ∧ UniT a.2 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => mem_unipotentGroup_iff_unitriangular.2 fun i j hj => Prod.ext ?_ ?_⟩
  · rw [← fstComponent_glPair a]; exact mem_unipotentGroup_iff_unitriangular.1 (fstComponent_mem_NN h)
  · rw [← sndComponent_glPair a]; exact mem_unipotentGroup_iff_unitriangular.1 (sndComponent_mem_NN h)
  · exact (h.1 i j hj).trans (by by_cases e : i = j <;> simp [Matrix.one_apply, e])
  · exact (h.2 i j hj).trans (by by_cases e : i = j <;> simp [Matrix.one_apply, e])
variable [TopologicalSpace A] [TopologicalSpace B]
theorem glPair_cont : Continuous (glPair : GL (Fin (m + 1)) A × GL (Fin (m + 1)) B → _) :=
  cont_gl (fun i j => ((gl_entry_cont i j).comp continuous_fst).prodMk
      ((gl_entry_cont i j).comp continuous_snd))
    fun i j => ((gl_inv_entry_cont i j).comp continuous_fst).prodMk
      ((gl_inv_entry_cont i j).comp continuous_snd)
theorem glPair_symm_cont :
    Continuous (glPair.symm : _ → GL (Fin (m + 1)) A × GL (Fin (m + 1)) B) :=
  (glMap_cont (f := RingHom.fst A B) continuous_fst).prodMk (glMap_cont (f := RingHom.snd A B) continuous_snd)
end pair
variable (F S0) in
@[reducible] def algebraPlaceProduct : Algebra F (RR F S0) := (toSemilocalRing F S0).toAlgebra
attribute [local instance] algebraPlaceProduct
variable {m : ℕ}
theorem glPair_rat (γ : GL (Fin (m + 1)) F) :
    glPair (rationalToAdelicGL₃ γ : AdelicGL F S0 _) = glAlgebraMap (RR F S0 × Af F S0) γ := Units.ext rfl
theorem exists_isQuot (e1 : E1Quot F S0 (m + 1)) :
    ∃ ν D, IsQuot (m + 1) F (RR F S0 × Af F S0) ν D := by
  obtain ⟨wt, hw⟩ := exists_strictAnti (Fin (m + 1))
  obtain ⟨ν, E, ⟨h1, h2, h3, h4⟩, h5⟩ := e1 wt
  have hm : ∀ a : AdelicGL F S0 (Fin (m + 1)), a ∈ adelicUnipotentRadicalGL F S0 _ wt ↔ glPair a ∈ NN (m + 1) _ := fun a => by
    rw [glPair_mem_unipotentGroup_iff, mem_adelicRadicalGL_iff, isUnitriangular_iff_radical hw, isUnitriangular_iff_radical hw]
  let Φ : adelicUnipotentRadicalGL F S0 (Fin (m + 1)) wt ≃ₜ* NN (m + 1) (RR F S0 × Af F S0) :=
    { toFun := fun a => ⟨glPair a.1, (hm _).1 a.2⟩
      invFun := fun g => ⟨glPair.symm g.1, (hm _).2 (by simp)⟩
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp
      map_mul' := fun _ _ => Subtype.ext (by simp)
      continuous_toFun := (glPair_cont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (glPair_symm_cont.comp continuous_subtype_val).subtype_mk _ }
  refine quot_transport Φ (fun g => ?_) h2 h3 h4
  rw [Subgroup.mem_subgroupOf, mem_ΓL, RationalUnitriangularSubgroup, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, mem_unipotentGroup_iff_unitriangular.2 ((isUnitriangular_iff_radical hw).2 (mem_unipotentRadicalGL.1 (rationalGL_mem_adelicRadicalGL_iff.1 (hγ ▸ g.2)))), ?_⟩
    rw [← glPair_rat, hγ]; rfl
  · rintro ⟨γ, -, hγ⟩
    exact ⟨γ, glPair.injective ((glPair_rat γ).trans hγ)⟩
end SymplecticTransfer
