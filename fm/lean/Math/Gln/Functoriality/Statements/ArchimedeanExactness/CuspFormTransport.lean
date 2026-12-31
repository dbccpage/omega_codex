import Gln.Functoriality.Statements.ArchimedeanExactness.TransportStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.IntegralModel
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArchimedeanWeilGroup
namespace CuspFormTransport
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk isConj_iff
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pull)
open AutomorphicRepresentationsGL.Lc (RIso.symm)
open RamanujanSelberg.CompletionIsometryTransport
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) {n : ℕ}
theorem conj_symm {π' : Cusp k (Fin n)} {π : Cusp K (Fin n)} (h : IsConj σ π' π) : IsConj σ.symm π π' := by
  have c : ∀ x : GA K (Fin n), cjG σ (cjG σ.symm x) = x := fun x => adelicTransport_symm_apply σ.symm x
  refine (AutomorphicRepresentationsGL.isConj_iff σ.symm).2 ?_
  rw [(AutomorphicRepresentationsGL.isConj_iff σ).1 h]
  ext f
  constructor
  · intro hf
    exact ⟨_, ⟨f, hf, rfl⟩, funext fun x => congrArg f (c x)⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have : LinearMap.funLeft ℂ ℂ (cjG σ.symm) (LinearMap.funLeft ℂ ℂ (cjG σ) g) = g := funext fun x => congrArg g (c x)
    rwa [this]
end
section
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) {n : ℕ}
theorem loc_tr {π' : Cusp k (Fin n)} {π : Cusp K (Fin n)} (h : IsConj σ π' π) (v : RamanujanSelberg.Pl K) :
    ((π'.loc (plE σ v)).Sph ↔ (π.loc v).Sph) ∧
      ((π.loc v).Sph → AutomorphicTensorProduct.sat (π'.loc (plE σ v)) = RamanujanSelberg.satR π v) := by
  obtain ⟨c, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ n π' π (plE σ v) v h (over_placeTransport σ v)
  have tp : IsNormPreservingLocalIso c := ⟨c1.norm_map_of_map_zero (map_zero _), (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm⟩
  have I : AutomorphicRepresentationsGL.IsIsomorphicRep (pull c (π.loc v)) (π'.loc (plE σ v)) := (LocalHarmonicAnalysis.locAll.1 k n π' (plE σ v)).2.2.1 _ c3
  refine ⟨both (fun _ _ => sph_iso) (fun _ _ => sph_iso) (fun _ => sph_pull tp) (fun _ => sph_pull tp.symm) I, fun _ => ?_⟩
  show Classical.epsilon _ = Classical.epsilon _
  congr 1
  funext t
  exact propext (exists_congr fun α => and_congr_left' (both (fun _ _ => heckeEigenvalues_of_iso) (fun _ _ => heckeEigenvalues_of_iso)
    (fun _ => heckeEigenvalues_pullback tp) (fun _ => heckeEigenvalues_pullback tp.symm) I))
end
end CuspFormTransport
open AutomorphicRepresentationsGL in
theorem trS : TrS := by
  intro k _ K _ _ σ n
  refine ⟨fun π => ⟨⟨_, isCusp_map_adelicTransport σ π.2⟩, (AutomorphicRepresentationsGL.isConj_iff σ).2 rfl⟩, fun π' =>
    ⟨⟨_, isCusp_map_adelicTransport σ.symm π'.2⟩, CuspFormTransport.conj_symm σ.symm ((AutomorphicRepresentationsGL.isConj_iff σ.symm).2 rfl)⟩, fun π' π h => ?_⟩
  refine ⟨⟨fun u => RamanujanSelberg.CompletionIsometryTransport.unit_tr σ.symm u ((AutomorphicRepresentationsGL.isConj_iff σ.symm).1 (CuspFormTransport.conj_symm σ h)),
    fun u => RamanujanSelberg.CompletionIsometryTransport.unit_tr σ u ((AutomorphicRepresentationsGL.isConj_iff σ).1 h)⟩, fun v => CuspFormTransport.loc_tr σ h v⟩
namespace CuspFormTransport
theorem ex_ext (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : ∃ (f k : CharactersWithLocalConditions.Fld) (_ : NumberField f)
    (_ : NumberField k) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K), ∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a) := by
  obtain ⟨k, θ, σ0, e⟩ := RamanujanSelberg.AlgebraicClosureModel.ex_model K
  let g : F →+* CharactersWithLocalConditions.Qb := (θ.toRingHom.comp (algebraMap K _)).comp (algebraMap F K)
  let j : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := g.toRatAlgHom
  let s0 : F ≃+* j.fieldRange := (AlgEquiv.ofInjectiveField j).toRingEquiv
  have e1 : ∀ x, ((s0 x : j.fieldRange) : CharactersWithLocalConditions.Qb) = g x := fun x => rfl
  have hle : j.fieldRange ≤ k := by
    rintro _ ⟨x, rfl⟩
    have : j x = ((σ0 (algebraMap F K x) : k) : CharactersWithLocalConditions.Qb) := (e _).symm
    change j x ∈ k
    rw [this]
    exact (σ0 (algebraMap F K x)).2
  refine ⟨j.fieldRange, k, NumberField.of_ringEquiv _ _ s0, NumberField.of_ringEquiv _ _ σ0, hle, s0.symm, σ0.symm, fun a => ?_⟩
  obtain ⟨x, rfl⟩ := s0.surjective a
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_eq]
  exact Subtype.ext ((e1 x).trans (e _).symm)
end CuspFormTransport
theorem mods : FieldModelsExist := by
  refine ⟨fun K _ _ => ?_, fun F K _ _ _ _ _ => CuspFormTransport.ex_ext F K⟩
  obtain ⟨k, θ, σ0, e⟩ := RamanujanSelberg.AlgebraicClosureModel.ex_model K
  exact ⟨k, NumberField.of_ringEquiv _ _ σ0, ⟨σ0.symm⟩⟩
end ArchimedeanWeilGroup
end
