import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.DualFixedVectorsPairing
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.WhittakerDensities
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureLocalStep
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {T : Finset (RamanujanSelberg.Pl k)}

def PiS (w : T) (Ks : ∀ v : T, Subgroup (GL (Fin r) (v.1.adicCompletion k)))
    (A : Subgroup (GL (Fin r) (w.1.adicCompletion k))) : Subgroup (ArtinGalois.AdelicMeasuresSpectralDensities.GT T r) where
  carrier := {u | u w ∈ A ∧ ∀ v, v ≠ w → u v ∈ Ks v}
  one_mem' := ⟨A.one_mem, fun v _ => (Ks v).one_mem⟩
  mul_mem' := fun {a b} ha hb => ⟨A.mul_mem ha.1 hb.1, fun v hv => (Ks v).mul_mem (ha.2 v hv) (hb.2 v hv)⟩
  inv_mem' := fun {a} ha => ⟨A.inv_mem ha.1, fun v hv => (Ks v).inv_mem (ha.2 v hv)⟩

variable {w : T} {Ks : ∀ v : T, Subgroup (GL (Fin r) (v.1.adicCompletion k))}

theorem mem_placeProductSubgroup_iff {A : Subgroup (GL (Fin r) (w.1.adicCompletion k))} {u : ArtinGalois.AdelicMeasuresSpectralDensities.GT T r} :
    u ∈ PiS w Ks A ↔ u w ∈ A ∧ ∀ v, v ≠ w → u v ∈ Ks v := Iff.rfl

theorem isOpen_placeProductSubgroup (hK : ∀ v, IsOpen (Ks v : Set (GL (Fin r) (v.1.adicCompletion k))))
    {A : Subgroup (GL (Fin r) (w.1.adicCompletion k))} (hA : IsOpen (A : Set (GL (Fin r) (w.1.adicCompletion k)))) :
    IsOpen (PiS w Ks A : Set (ArtinGalois.AdelicMeasuresSpectralDensities.GT T r)) := by
  have : (PiS w Ks A : Set (ArtinGalois.AdelicMeasuresSpectralDensities.GT T r)) =
      (fun u : ArtinGalois.AdelicMeasuresSpectralDensities.GT T r => u w) ⁻¹' A ∩ ⋂ v, {u : ArtinGalois.AdelicMeasuresSpectralDensities.GT T r | v ≠ w → u v ∈ Ks v} := by
    ext u; simp [mem_placeProductSubgroup_iff]
  rw [this]
  refine (hA.preimage (continuous_apply w)).inter (isOpen_iInter_of_finite fun v => ?_)
  by_cases h : v = w
  · have : {u : ArtinGalois.AdelicMeasuresSpectralDensities.GT T r | v ≠ w → u v ∈ Ks v} = Set.univ := by ext u; simp [h]
    rw [this]; exact isOpen_univ
  · have : {u : ArtinGalois.AdelicMeasuresSpectralDensities.GT T r | v ≠ w → u v ∈ Ks v} = (fun u : ArtinGalois.AdelicMeasuresSpectralDensities.GT T r => u v) ⁻¹' Ks v := by
      ext u; simp [h]
    rw [this]; exact (hK v).preimage (continuous_apply v)

theorem isCompact_placeProductSubgroup (hK : ∀ v, IsOpen (Ks v : Set (GL (Fin r) (v.1.adicCompletion k))))
    (hKc : ∀ v, IsCompact (Ks v : Set (GL (Fin r) (v.1.adicCompletion k))))
    {A : Subgroup (GL (Fin r) (w.1.adicCompletion k))} (hA : IsOpen (A : Set (GL (Fin r) (w.1.adicCompletion k))))
    (hAc : IsCompact (A : Set (GL (Fin r) (w.1.adicCompletion k)))) :
    IsCompact (PiS w Ks A : Set (ArtinGalois.AdelicMeasuresSpectralDensities.GT T r)) := by
  let S : ∀ v : T, Set (GL (Fin r) (v.1.adicCompletion k)) :=
    Function.update (fun v => (Ks v : Set (GL (Fin r) (v.1.adicCompletion k)))) w (A : Set _)
  have hS : IsCompact (Set.univ.pi S) := isCompact_univ_pi fun v => by
    by_cases h : v = w
    · subst h; simp only [S, Function.update_self]; exact hAc
    · simp only [S, Function.update_of_ne h]; exact hKc v
  refine hS.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_placeProductSubgroup hK hA)) fun u hu => ?_
  intro v _
  by_cases h : v = w
  · subst h; simp only [S, Function.update_self]; exact hu.1
  · simp only [S, Function.update_of_ne h]; exact hu.2 v h

section smk
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem isLocallyConstant_leftCosetIndicator {S : Subgroup G} (hS : IsOpen (S : Set G)) (Y : G) : IsLocallyConstant (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator S Y) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
  have t : Filter.Tendsto (fun y : G => z⁻¹ * y) (𝓝 z) (𝓝 1) := by
    simpa using (continuous_const_mul z⁻¹).tendsto z
  filter_upwards [t (hS.mem_nhds S.one_mem)] with z' hz'
  simp only [ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator]
  have e : Y⁻¹ * z' = (Y⁻¹ * z) * (z⁻¹ * z') := by group
  have hz'' : z⁻¹ * z' ∈ S := hz'
  rw [e]
  by_cases h : Y⁻¹ * z ∈ S
  · rw [if_pos (S.mul_mem h hz''), if_pos h]
  · rw [if_neg (fun h' => h (by simpa using S.mul_mem h' (S.inv_mem hz''))), if_neg h]

theorem hasCompactSupport_leftCosetIndicator [T2Space G] {S : Subgroup G} (hS : IsCompact (S : Set G)) (Y : G) :
    HasCompactSupport (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator S Y) := by
  refine HasCompactSupport.intro (hS.image (continuous_const_mul Y)) fun z hz => ?_
  simp only [ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator]
  rw [if_neg]
  intro h
  exact hz ⟨Y⁻¹ * z, h, by group⟩
end smk

end ArtinGaloisProofs.SpectralMeasureLocalStep
