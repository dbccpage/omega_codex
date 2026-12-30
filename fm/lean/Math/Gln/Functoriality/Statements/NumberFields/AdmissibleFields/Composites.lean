import Gln.Functoriality.Statements.Statements.Cuspidality.FamilyStatements
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.TotallyRealComposita
open NumberField IntermediateField
noncomputable section
namespace TransferCuspidality
namespace AdmissibleComposites

theorem derivedSeries_fixes_image {K L M Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (A : Subfield K)
    [Normal A L] {n : ℕ} (hn : derivedSeries Gal(L/A) n = ⊥) [Field M] [NumberField M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic M Ω] (Fs : Subfield M) [Normal Fs Ω] (e : K →+* M) (he : ∀ a ∈ A, e a ∈ Fs)
    {x : Gal(Ω/Fs)} (hx : x ∈ derivedSeries Gal(Ω/Fs) n) (k : K) :
    x (algebraMap M Ω (e k)) = algebraMap M Ω (e k) := by
  let _ : Algebra K M := e.toAlgebra
  let _ : Algebra K Ω := ((algebraMap M Ω).comp e).toAlgebra
  have t0 : IsScalarTower K M Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let j : L →ₐ[K] Ω := IsAlgClosed.lift
  let _ : Algebra L Ω := j.toRingHom.toAlgebra
  have t1 : IsScalarTower K L Ω := .of_algebraMap_eq fun x => (j.commutes x).symm
  have t2 : IsScalarTower A L Ω := .of_algebraMap_eq fun x => (j.commutes (x : K)).symm
  let f : A →+* Fs := (e.comp A.subtype).codRestrict Fs.toSubring fun y => he _ y.2
  let _ : Algebra A Fs := f.toAlgebra
  have t3 : IsScalarTower A Fs Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic Fs M := Algebra.IsAlgebraic.tower_top (K := ℚ) Fs
  have : Algebra.IsAlgebraic Fs Ω := Algebra.IsAlgebraic.trans Fs M Ω
  have : FiniteDimensional A Fs := Module.Finite.of_restrictScalars_finite ℚ A Fs
  have : Algebra.IsAlgebraic A Ω := Algebra.IsAlgebraic.trans A Fs Ω
  have : IsAlgClosure A Ω := ⟨inferInstance, inferInstance⟩
  have : Normal A Ω := IsAlgClosure.normal A Ω
  let r : Gal(Ω/Fs) →* Gal(Ω/A) := AlgEquiv.restrictScalarsHom A
  have h1 : r x ∈ derivedSeries Gal(Ω/A) n :=
    map_derivedSeries_le_derivedSeries _ n (Subgroup.mem_map_of_mem _ hx)
  have h2 := AdmissibleField.SolubleGaloisTower.fix_of_mem hn h1 (algebraMap K L k)
  have h3 : algebraMap L Ω (algebraMap K L k) = algebraMap M Ω (e k) := j.commutes k
  rw [h3] at h2
  exact h2

theorem admAux {F K L M Ω : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra F M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω]
    (A : Subfield K) (hF : IsTotallyReal A) [IsGalois A L] (hs : Group.IsSolvable Gal(L/A)) (i j : K →ₐ[F] M)
    (hij : i.fieldRange ⊔ j.fieldRange = ⊤) : SolubleTowers.Admissible M := by
  let g1 : A →+* M := i.toRingHom.comp A.subtype
  let g2 : A →+* M := j.toRingHom.comp A.subtype
  have : IsTotallyReal A := hF
  let Fs : Subfield M := g1.fieldRange ⊔ g2.fieldRange
  have tr : IsTotallyReal Fs :=
    isTotallyReal_iff_le_maximalRealSubfield.2 (sup_le (AdmissibleField.SolubleGaloisTower.range_le g1) (AdmissibleField.SolubleGaloisTower.range_le g2))
  have : Algebra.IsAlgebraic Fs M := Algebra.IsAlgebraic.tower_top (K := ℚ) Fs
  have : Algebra.IsAlgebraic Fs Ω := Algebra.IsAlgebraic.trans Fs M Ω
  have : IsAlgClosure Fs Ω := ⟨inferInstance, inferInstance⟩
  have : Normal Fs Ω := IsAlgClosure.normal Fs Ω
  have : FiniteDimensional Fs M := Module.Finite.of_restrictScalars_finite ℚ Fs M
  obtain ⟨n, hn⟩ := (Group.isSolvable_def _).1 hs
  refine AdmissibleField.SolubleGaloisTower.adm_of_fix (F := Fs) (M := M) (Ω := Ω) (n := n) fun x hx y => ?_
  have hi : ∀ k : K, x (algebraMap M Ω (i k)) = algebraMap M Ω (i k) := fun k =>
    AdmissibleComposites.derivedSeries_fixes_image A hn Fs i.toRingHom (fun a ha => (le_sup_left : g1.fieldRange ≤ Fs) ⟨⟨a, ha⟩, rfl⟩) hx k
  have hj : ∀ k : K, x (algebraMap M Ω (j k)) = algebraMap M Ω (j k) := fun k =>
    AdmissibleComposites.derivedSeries_fixes_image A hn Fs j.toRingHom (fun a ha => (le_sup_right : g2.fieldRange ≤ Fs) ⟨⟨a, ha⟩, rfl⟩) hx k
  let S : Subfield M := ((x : Ω →+* Ω).comp (algebraMap M Ω)).eqLocusField (algebraMap M Ω)
  let H : IntermediateField F M := { S with
    algebraMap_mem' := fun r => by
      have e : algebraMap F M r = i (algebraMap F K r) := (i.commutes r).symm
      show x (algebraMap M Ω (algebraMap F M r)) = algebraMap M Ω (algebraMap F M r)
      rw [e]
      exact hi _ }
  have h1 : i.fieldRange ≤ H := by
    rintro _ ⟨k, rfl⟩
    exact hi k
  have h2 : j.fieldRange ≤ H := by
    rintro _ ⟨k, rfl⟩
    exact hj k
  have h3 : y ∈ H := (hij ▸ sup_le h1 h2 : (⊤ : IntermediateField F M) ≤ H) (mem_top)
  exact h3

end AdmissibleComposites

theorem admissibleOfComposite_holds : CompositeAdmissible₂ := by
  intro F K _ _ _ _ _ hA M _ _ _ i j hij
  obtain ⟨A, L, _, _, _, hF, _, hs⟩ := hA
  exact AdmissibleComposites.admAux (L := L) (Ω := AlgebraicClosure M) A hF hs i j hij

theorem mackeyAdm : CuspidalityInputs → AdjunctionInExtensions → AdmissibleTransfers → CompositeAdmissible₂ → Mackey → MackeyAdm := by
  intro k ad tr aj mk F K _ _ _ _ _ hG b hb
  have hAb : Aut b := (k.dec K).ofCusp b hb
  refine mk F K b hb ((ad F K).ai (tr.2 F K hG).1 b hAb) ?_
  intro M _ _ _ i j hij
  have hM : SolubleTowers.Admissible M := aj F K hG.2 M i j hij
  let _ : Algebra K M := i.toRingHom.toAlgebra
  exact (ad K M).bc (tr.2 K M ⟨hG.2, hM⟩).2 b hAb

end TransferCuspidality
