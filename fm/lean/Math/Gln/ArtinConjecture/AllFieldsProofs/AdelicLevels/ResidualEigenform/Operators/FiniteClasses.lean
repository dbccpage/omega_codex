import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Operators.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.Ops
open NumberField
open scoped Classical Matrix Pointwise
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

omit [IsCMField k] in
theorem isOpen_congruenceSubgroup_two (w : Pl k) (N : ℕ) : IsOpen (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 2 : Set (GLv (Fin N) w)) := by
  refine Subgroup.isOpen_mono (H₁ := SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) 2) ?_ (SymplecticTransfer.principalCongruenceSubgroupGL_open 2)
  intro g hg
  exact Subgroup.subset_closure ⟨SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 2 hg, hg.1⟩

def localLevelSubgroup₄ (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) (w : Pl k) : Subgroup (LocalisedAlgebra (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w)ˣ :=
  Z.K w ⊓ (if h : w = w₁ then (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n + 1) 2).comap (Z.gl (h ▸ h₁)) else ⊤)

theorem level_iff_forall_mem_localLevelSubgroup (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) (hc : cP w₁ ≠ w₁) (u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    IsInUnitaryLevel Z w₁ h₁ u ↔ ∀ w, prW w u.1 ∈ localLevelSubgroup₄ Z w₁ h₁ w := by
  constructor
  · intro hu w
    refine ⟨integral_of_level₂ Z w₁ h₁ hc hu w, ?_⟩
    by_cases h : w = w₁
    · subst h; rw [dif_pos rfl]; exact hu.2
    · rw [dif_neg h]; exact Subgroup.mem_top _
  · intro hu
    refine ⟨fun w e1 _ => (hu w).1, ?_⟩
    have := (hu w₁).2
    rw [dif_pos rfl] at this
    exact this

theorem isOpen_localLevelSubgroup (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) [FiniteDimensional k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)] (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB)
    (w : Pl k) : IsOpen (localLevelSubgroup₄ Z w₁ h₁ w : Set (LocalisedAlgebra (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w)ˣ) := by
  unfold localLevelSubgroup₄
  rw [Subgroup.coe_inf]
  refine (Z.K_open w).inter ?_
  by_cases h : w = w₁
  · subst h; rw [dif_pos rfl, Subgroup.coe_comap]
    exact (isOpen_congruenceSubgroup_two w _).preimage (UnitaryBaseChange.RegularElementLinearAlgebra.gl_cont Z _)
  · rw [dif_neg h, Subgroup.coe_top]; exact isOpen_univ

theorem isOpen_and_isCompact_localLevel_set (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) [FiniteDimensional k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)] (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) :
    IsOpen {x : FiniteAdelicUnits₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) | ∀ w, prW w x ∈ localLevelSubgroup₄ Z w₁ h₁ w} ∧
      IsCompact {x : FiniteAdelicUnits₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) | ∀ w, prW w x ∈ localLevelSubgroup₄ Z w₁ h₁ w} := by
  refine Z.lev _ (fun w => ⟨isOpen_localLevelSubgroup Z w₁ h₁ w, inf_le_left⟩) ?_
  refine (Set.finite_singleton w₁).subset ?_
  intro w hw
  by_contra h
  apply hw
  show Z.K w ⊓ _ = Z.K w
  rw [dif_neg (show w ≠ w₁ from h), inf_top_eq]

theorem coe_levelSubgroup_eq_preimage (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) (hc : cP w₁ ≠ w₁) :
    (levelSubgroup₂ Z w₁ h₁ : Set (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) =
      Subtype.val ⁻¹' {x : FiniteAdelicUnits₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) | ∀ w, prW w x ∈ localLevelSubgroup₄ Z w₁ h₁ w} := by
  ext u
  exact level_iff_forall_mem_localLevelSubgroup Z w₁ h₁ hc u

theorem isOpen_levelSubgroup₄ (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) [FiniteDimensional k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)] (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB)
    (hc : cP w₁ ≠ w₁) : IsOpen (levelSubgroup₂ Z w₁ h₁ : Set (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) := by
  rw [coe_levelSubgroup_eq_preimage Z w₁ h₁ hc]
  exact continuous_subtype_val.isOpen_preimage _ (isOpen_and_isCompact_localLevel_set Z w₁ h₁).1

theorem isCompact_levelSubgroup₂ (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) [FiniteDimensional k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)] (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB)
    (hc : cP w₁ ≠ w₁) : IsCompact (levelSubgroup₂ Z w₁ h₁ : Set (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) := by
  rw [coe_levelSubgroup_eq_preimage Z w₁ h₁ hc]
  exact (UnitaryBaseChange.Sf.isClosed_unitarySubgroupOfUnits).isClosedEmbedding_subtypeVal.isCompact_preimage (isOpen_and_isCompact_localLevel_set Z w₁ h₁).2

theorem lat (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) [FiniteDimensional k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)] :
    UnitaryBaseChange.CocompactLatticeForms.Lat (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :=
  UnitaryBaseChange.CocompactLatticeForms.lat (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n) (by omega) (fun _ _ => rfl)

theorem hasFinitelyManyLevelClasses₂ (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) [FiniteDimensional k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)] (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB)
    (hc : cP w₁ ≠ w₁) : HasFinitelyManyLevelClasses Z w₁ h₁ := by
  have : IsTopologicalGroup (FiniteAdelicUnits₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) := UnitaryBaseChange.Sf.isTopologicalGroup_finAdelicUnits
  obtain ⟨Q, hQ, hcov⟩ := (lat k n).cpt
  set S : Set (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) := (levelSubgroup₂ Z w₁ h₁ : Set (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) with hSdef
  have hSo : IsOpen S := isOpen_levelSubgroup₄ Z w₁ h₁ hc
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover (fun q : Q => (q.1 • S)) (fun q => hSo.smul q.1) (by
    intro q hq
    refine Set.mem_iUnion.2 ⟨⟨q, hq⟩, ?_⟩
    rw [mem_leftCoset_iff]
    simp only [inv_mul_cancel]
    exact (levelSubgroup₂ Z w₁ h₁).one_mem)
  refine ⟨t.image Subtype.val, fun g => ?_⟩
  obtain ⟨γ, q, hq, rfl⟩ := hcov g
  obtain ⟨i, hi, hqi⟩ := Set.mem_iUnion₂.1 (ht hq)
  rw [mem_leftCoset_iff] at hqi
  refine ⟨γ, i.1, Finset.mem_image_of_mem _ hi, i.1⁻¹ * q, hqi, ?_⟩
  group

theorem gl_inj (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) {w : Pl k} (hw : w ∉ Z.SB) {x : (LocalisedAlgebra (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w)ˣ} (h : Z.gl hw x = 1) :
    x = 1 := by
  apply Units.ext
  have h2 := congrArg Units.val h
  change (Z.ψ w hw).toRingEquiv.toRingHom x.val = 1 at h2
  apply (Z.ψ w hw).injective
  rw [Units.val_one, map_one]
  exact h2

set_option maxHeartbeats 1600000 in
theorem rationalPointsActFreely_of_torsionFree (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) [FiniteDimensional k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)] (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB)
    (hc : cP w₁ ≠ w₁) (htor : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2, IsOfFinOrder g → g = 1) : RationalPointsActFreely Z w₁ h₁ := by
  have : IsTopologicalGroup (FiniteAdelicUnits₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) := UnitaryBaseChange.Sf.isTopologicalGroup_finAdelicUnits
  intro γ g u hu e
  have hγ : rationalUnitaryInclusion γ = g * u⁻¹ * g⁻¹ := by
    calc rationalUnitaryInclusion γ = rationalUnitaryInclusion γ * g * u * u⁻¹ * g⁻¹ := by group
    _ = g * u⁻¹ * g⁻¹ := by rw [e]
  set S : Set (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) := (levelSubgroup₂ Z w₁ h₁ : Set (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
  have hK : IsCompact ((fun x => g * x * g⁻¹) '' S) :=
    (isCompact_levelSubgroup₂ Z w₁ h₁ hc).image (by fun_prop)
  have hT := (lat k n).disc _ hK
  have hfin : IsOfFinOrder γ := by
    by_contra h
    have inj := injective_pow_iff_not_isOfFinOrder.2 h
    apply Set.infinite_range_of_injective inj
    refine hT.subset ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨u⁻¹ ^ m, (levelSubgroup₂ Z w₁ h₁).pow_mem ((levelSubgroup₂ Z w₁ h₁).inv_mem hu) m, ?_⟩
    show g * u⁻¹ ^ m * g⁻¹ = rationalUnitaryInclusion (γ ^ m)
    rw [map_pow, hγ, conj_pow]
  have hu' : u = g⁻¹ * (rationalUnitaryInclusion γ)⁻¹ * g := by rw [hγ]; group
  have hfu : IsOfFinOrder u := by
    have h0 : IsOfFinOrder (rationalUnitaryInclusion (E := k) γ) := (UnitaryBaseChange.rationalUnitaryInclusion (E := k) (𝔅 := UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)).isOfFinOrder hfin
    have h2 := (MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder h0.inv
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at h2
    rw [hu']
    exact h2
  have hx : Z.gl h₁ (prW w₁ u.1) = 1 :=
    htor _ hu.2 (((Z.gl h₁).comp ((prW w₁).comp (UnitarySubgroupOfUnits (FiniteAdelicAlgebra k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))).subtype)).isOfFinOrder hfu)
  have hpu : prW w₁ u.1 = 1 := gl_inj Z h₁ hx
  have hpr : prW w₁ (rationalUnitaryInclusion (E := k) γ).1 = 1 := by
    rw [hγ]
    show prW w₁ (g.1 * u.1⁻¹ * g.1⁻¹) = 1
    rw [map_mul, map_mul, map_inv, map_inv, hpu]
    group
  have h1 : γ.1 = 1 := UnitaryBaseChange.CocompactLatticeForms.loc_inj w₁ hpr
  have hγ1 : γ = 1 := Subtype.ext h1
  subst hγ1
  refine ⟨rfl, ?_⟩
  rw [map_one, one_mul] at e
  exact mul_left_cancel (e.trans (mul_one g).symm)

end ArtinAllFieldsProofs.ResidualEigenfunction.Ops
