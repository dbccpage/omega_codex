import Gln.Functoriality.Statements.Statements.AdmissibleFields.HypothesisExamples
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.ArtinFormalism
section
open NumberField IntermediateField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField
namespace SolubleGaloisTower

theorem sol_of_surj {A B C : Type} [Group A] [Group B] [Group C] (f : A →* B) (g : A →* C)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hs : Group.IsSolvable C)
    (h : g.ker ≤ f.ker) : Group.IsSolvable B := by
  obtain ⟨n, hn⟩ := (Group.isSolvable_def C).1 hs
  refine (Group.isSolvable_def B).2 ⟨n, ?_⟩
  rw [← map_derivedSeries_eq hf n, Subgroup.map_eq_bot_iff]
  refine le_trans ?_ h
  rw [← Subgroup.map_eq_bot_iff, map_derivedSeries_eq hg, hn]

section tower
variable {F K L M Ω : Type} [Field F] [Field K] [Field L] [Field M] [Field Ω] [Algebra F K] [Algebra F L]
  [Algebra F M] [Algebra F Ω] [Algebra K L] [Algebra K M] [Algebra K Ω] [Algebra L Ω] [Algebra M Ω]
  [IsScalarTower F K L] [IsScalarTower F K M] [IsScalarTower F K Ω] [IsScalarTower F L Ω]
  [IsScalarTower K L Ω] [IsScalarTower K M Ω] [IsScalarTower F M Ω]

theorem fix_of_mem {A B E : Type} [Field A] [Field B] [Field E] [Algebra A B] [Algebra A E] [Algebra B E]
    [IsScalarTower A B E] [Normal A B] [Normal A E] {n : ℕ} (hn : derivedSeries Gal(B/A) n = ⊥)
    {x : Gal(E/A)} (hx : x ∈ derivedSeries Gal(E/A) n) (y : B) : x (algebraMap B E y) = algebraMap B E y := by
  have h1 : AlgEquiv.restrictNormalHom (F := A) (K₁ := E) B x ∈ derivedSeries Gal(B/A) n :=
    map_derivedSeries_le_derivedSeries _ n (Subgroup.mem_map_of_mem _ hx)
  rw [hn, Subgroup.mem_bot] at h1
  have h2 : x.restrictNormal B = 1 := h1
  rw [← AlgEquiv.restrictNormal_commutes, h2]
  rfl

theorem tower_fix [Normal F L] [Normal K M] [Normal F Ω] [Normal K Ω]
    (hL : Group.IsSolvable Gal(L/F)) (hM : Group.IsSolvable Gal(M/K)) :
    ∃ n, ∀ x ∈ derivedSeries Gal(Ω/F) n, ∀ y : M, x (algebraMap M Ω y) = algebraMap M Ω y := by
  obtain ⟨a, ha⟩ := (Group.isSolvable_def _).1 hL
  obtain ⟨b, hb⟩ := (Group.isSolvable_def _).1 hM
  let r : Gal(Ω/K) →* Gal(Ω/F) := AlgEquiv.restrictScalarsHom F
  have h1 : ∀ m, derivedSeries Gal(Ω/F) (a + m) ≤ (derivedSeries Gal(Ω/K) m).map r := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have hk : ∀ k : K, x (algebraMap K Ω k) = algebraMap K Ω k := fun k => by
        rw [IsScalarTower.algebraMap_apply K L Ω, fix_of_mem ha hx]
      exact ⟨AlgEquiv.ofRingEquiv (f := x.toRingEquiv) hk, trivial, by ext; rfl⟩
    | succ m ih =>
      rw [← add_assoc, derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih ih
  refine ⟨a + b, fun x hx y => ?_⟩
  obtain ⟨u, hu, rfl⟩ := h1 b hx
  exact fix_of_mem hb hu y

theorem closure_sol {F M Ω : Type} [Field F] [Field M] [Field Ω] [Algebra F M] [Algebra F Ω] [Algebra M Ω]
    [IsScalarTower F M Ω] [CharZero F] [FiniteDimensional F M] [Normal F Ω] {n : ℕ}
    (hn : ∀ x ∈ derivedSeries Gal(Ω/F) n, ∀ y : M, x (algebraMap M Ω y) = algebraMap M Ω y) :
    ∃ T : IntermediateField F Ω, FiniteDimensional F T ∧ IsGalois F T ∧ Group.IsSolvable Gal(T/F) ∧
      ∀ y : M, algebraMap M Ω y ∈ T := by
  let B : IntermediateField F Ω := (IsScalarTower.toAlgHom F M Ω).fieldRange
  have : FiniteDimensional F B := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F M Ω)).toLinearEquiv.finiteDimensional
  let T : IntermediateField F Ω := normalClosure F B Ω
  have hT : T ≤ fixedField (derivedSeries Gal(Ω/F) n) := by
    show normalClosure F B Ω ≤ _
    rw [normalClosure_def'']
    refine iSup_le fun g => ?_
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    intro x
    have h2 := hn (g⁻¹ * x.1 * g) ((derivedSeries_normal _ n).conj_mem' _ x.2 g) y
    have h3 : g⁻¹ (x.1 (g (algebraMap M Ω y))) = algebraMap M Ω y := h2
    have h4 := congrArg g h3
    have h5 : ∀ z, g (g⁻¹ z) = z := fun z => g.apply_symm_apply z
    exact (h5 _).symm.trans h4
  refine ⟨T, inferInstance, ⟨⟩, (Group.isSolvable_def _).2 ⟨n, ?_⟩, fun y => ?_⟩
  · rw [← map_derivedSeries_eq (f := AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) T)
      (AlgEquiv.restrictNormalHom_surjective Ω) n, Subgroup.map_eq_bot_iff]
    intro x hx
    show x.restrictNormal T = 1
    ext t
    exact (AlgEquiv.restrictNormal_commutes x T t).trans (hT t.2 ⟨x, hx⟩)
  · exact le_normalClosure B ⟨y, rfl⟩

theorem tower_sol [CharZero F] [FiniteDimensional F M] [Normal F L] [Normal K M] [Normal F Ω] [Normal K Ω]
    (hL : Group.IsSolvable Gal(L/F)) (hM : Group.IsSolvable Gal(M/K)) :
    ∃ T : IntermediateField F Ω, FiniteDimensional F T ∧ IsGalois F T ∧ Group.IsSolvable Gal(T/F) ∧
      ∀ y : M, algebraMap M Ω y ∈ T := by
  obtain ⟨n, hn⟩ := tower_fix (F := F) (K := K) (L := L) (M := M) (Ω := Ω) hL hM
  exact closure_sol hn
end tower
end SolubleGaloisTower
end AdmissibleField
end
end
section
open NumberField IntermediateField SolubleTowers
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField
namespace SolubleGaloisTower

theorem adm_tr (K : Type) [Field K] [NumberField K] [IsTotallyReal K] : Admissible K := by
  have : Group.IsSolvable Gal(K/K) := by
    have : Subsingleton Gal(K/K) := inferInstance
    exact inferInstance
  exact SolubleTowers.TowerEquivalences.adm (F := K) (K := K) (L := K) this

theorem adm_cm (K : Type) [Field K] [NumberField K] [IsCMField K] : Admissible K := by
  have : Group.IsSolvable Gal(K/maximalRealSubfield K) := by
    have : IsCyclic Gal(K/maximalRealSubfield K) := inferInstance
    let _ : CommGroup Gal(K/maximalRealSubfield K) := IsCyclic.commGroup
    exact inferInstance
  exact SolubleTowers.TowerEquivalences.adm (F := maximalRealSubfield K) (K := K) (L := K) this

theorem adm_closure (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K]
    [Algebra F K] (H : SolubleClosure F K) : Admissible K := by
  obtain ⟨L, _, _, _, _, hs, ⟨e⟩⟩ := H
  let _ : Algebra K L := e.toRingHom.toAlgebra
  have tw : IsScalarTower F K L := .of_algebraMap_eq fun x => (e.commutes x).symm
  exact SolubleTowers.TowerEquivalences.adm (F := F) (K := K) (L := L) hs

theorem adm_aux {K K' L L' Ω : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    [Field L] [NumberField L] [Algebra K L] [Field L'] [NumberField L'] [Algebra K L'] [IsGalois K L']
    [Field Ω] [Algebra K Ω] [Algebra L' Ω] [IsScalarTower K L' Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic L' Ω]
    (F : Subfield K) [IsTotallyReal F] [IsGalois F L] (hs : Group.IsSolvable Gal(L/F))
    (hs' : Group.IsSolvable Gal(L'/K)) (e : K' →ₐ[K] L') : Admissible K' := by
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let j : L →ₐ[K] Ω := IsAlgClosed.lift
  let _ : Algebra L Ω := j.toRingHom.toAlgebra
  have t1 : IsScalarTower K L Ω := .of_algebraMap_eq fun x => (j.commutes x).symm
  have t2 : IsScalarTower F L Ω := .of_algebraMap_eq fun x => (j.commutes (x : K)).symm
  have t3 : IsScalarTower F L' Ω := .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply K L' Ω (x : K)
  have : FiniteDimensional F L' := Module.Finite.of_restrictScalars_finite ℚ F L'
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F L' Ω
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L' Ω
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : Normal F Ω := IsAlgClosure.normal F Ω
  have : Normal K Ω := IsAlgClosure.normal K Ω
  obtain ⟨T, _, _, hT, hm⟩ := tower_sol (F := F) (K := K) (L := L) (M := L') (Ω := Ω) hs hs'
  have : NumberField T := by
    have : Module.Finite ℚ T := Module.Finite.trans F T
    exact ⟨⟩
  let f : K' →+* T := ((algebraMap L' Ω).comp e.toRingHom).codRestrict T.toSubfield fun y => hm _
  let _ : Algebra K' T := f.toAlgebra
  have tw : IsScalarTower F K' T := .of_algebraMap_eq fun x => by
    apply Subtype.ext
    show algebraMap F Ω x = algebraMap L' Ω (e (algebraMap K K' (x : K)))
    rw [e.commutes, ← IsScalarTower.algebraMap_apply K L' Ω]
    rfl
  exact SolubleTowers.TowerEquivalences.adm (F := F) (K := K') (L := T) hT

theorem adm_step (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    (H : SolubleClosure K K') (hA : Admissible K) : Admissible K' := by
  obtain ⟨L', _, _, _, _, hs', ⟨e⟩⟩ := H
  obtain ⟨F, L, _, _, _, hF, _, hs⟩ := hA
  exact adm_aux (L := L) (L' := L') (Ω := AlgebraicClosure L') F hs hs' e

theorem adm_iff (K : Type) [Field K] [NumberField K] :
    Admissible K ↔ SolubleClosure (maximalRealSubfield K) K := by
  refine ⟨fun ⟨F, L, _, _, _, hF, _, hs⟩ => ?_, adm_closure _ K⟩
  have hle := IsTotallyReal.le_maximalRealSubfield F
  let _ : Algebra F (maximalRealSubfield K) := (Subfield.inclusion hle).toAlgebra
  have t1 : IsScalarTower F (maximalRealSubfield K) L := .of_algebraMap_eq fun _ => rfl
  have : IsGalois (maximalRealSubfield K) L := IsGalois.tower_top_of_isGalois F _ L
  let r : Gal(L/maximalRealSubfield K) →* Gal(L/F) := AlgEquiv.restrictScalarsHom F
  have hs' : Group.IsSolvable Gal(L/maximalRealSubfield K) :=
    Group.isSolvable_of_isSolvable_injective (f := r) (AlgEquiv.restrictScalarsHom_injective F)
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hs', ⟨IsScalarTower.toAlgHom _ K L⟩⟩

theorem checkFields : CheckFields := by
  refine ⟨fun K _ _ h => ?_, adm_step, fun F K _ _ _ _ _ _ H => adm_closure F K H, adm_iff⟩
  rcases h with h | h
  · exact adm_tr K
  · exact adm_cm K
end SolubleGaloisTower
end AdmissibleField
end
end
