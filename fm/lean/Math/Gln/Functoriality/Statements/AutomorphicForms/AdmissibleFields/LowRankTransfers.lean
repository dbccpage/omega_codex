import Gln.Functoriality.Statements.Statements.AdmissibleFields.ExactLifts
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.SolubleClosureModels
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.TemperedParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Clauses
import Gln.Functoriality.Statements.Statements.AdmissibleFields.TensorDominance
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.NonNormalTensorProducts
section
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option backward.isDefEq.respectTransparency false
namespace AdmissibleField
namespace LowRankTransfers
open SolubleTowers SolubleTowers.N
theorem adm_model {k : Fld} {K : Type} [Field K] [NumberField K] [NumberField k] (σ : k ≃+* K) (a : Admissible K) : Adm k := by
  let j : K →ₐ[ℚ] Qb := ((algebraMap k Qb).comp (σ.symm : K →+* k)).toRatAlgHom
  have e1 : j.fieldRange = k := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (σ.symm x).2
    · intro hy
      refine ⟨σ ⟨y, hy⟩, ?_⟩
      show ((σ.symm (σ ⟨y, hy⟩) : k) : Qb) = y
      rw [RingEquiv.symm_apply_apply]
  exact e1 ▸ InductionAlongTowers.adm_of j a
theorem solubleClosure_maximalRealSubfield (K : Type) [Field K] [NumberField K] (a : Admissible K) : SolubleClosure (maximalRealSubfield K) K := by
  obtain ⟨F, L, _, _, _, ht, hg, hs⟩ := a
  have le : F ≤ maximalRealSubfield K := by
    have := ht
    exact IsTotallyReal.le_maximalRealSubfield F
  let _ : Algebra F (maximalRealSubfield K) := (Subfield.inclusion le).toAlgebra
  have : IsScalarTower F (maximalRealSubfield K) L := IsScalarTower.of_algebraMap_eq fun x => rfl
  have hg' : IsGalois (maximalRealSubfield K) L := IsGalois.tower_top_of_isGalois F (maximalRealSubfield K) L
  refine ⟨L, inferInstance, inferInstance, inferInstance, hg', ?_, ⟨IsScalarTower.toAlgHom _ K L⟩⟩
  exact Group.isSolvable_of_isSolvable_injective (f := AlgEquiv.restrictScalarsHom F) (AlgEquiv.restrictScalars_injective F)
theorem endTransfers (H : Prerequisites₂) (hM : In.MixAdm) (K : Type) [Field K] [NumberField K] (a : Admissible K) : Transfers K := by
  intro K' _ _ _ a'
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -, hAd, -⟩ := H.model₂ K K'
  have ad' : Adm k' := adm_model σ a'
  obtain ⟨hA, hB⟩ := H.mw k k' hle (hM k k' hle (hAd a) ad')
  obtain ⟨t1, t6⟩ := H.automorphicTransferInputs_holds.t16 H.automorphicTransferInputs_holds.tr k k' K K' s σ hc
  have e := (H.automorphicTransferInputs_holds.e2 H.automorphicTransferInputs_holds.dn H.automorphicTransferInputs_holds.up H.automorphicTransferInputs_holds.isobaricSumRealization₂ H.automorphicTransferInputs_holds.rkl H.automorphicTransferInputs_holds.rks K).2.2.2.2.2 K'
  exact ⟨e.1 (t1 (SolubleClosureModels.r1 H.I H.wXa H.plD hle hi hA)), e.2 (t6 (SolubleClosureModels.r6 H.plD hle hi hB))⟩
theorem endTensor (H : Prerequisites₂) (K : Type) [Field K] [NumberField K] (a : Admissible K) : Tensor (maximalRealSubfield K) K :=
  H.ta _ K (solubleClosure_maximalRealSubfield K a)
theorem endC4 (H : Prerequisites₂) (K : Type) [Field K] [NumberField K] (a : Admissible K) : RamanujanSelberg.SymmetricPowerLifts K :=
  (H.nn K a).2.2.1
end LowRankTransfers
end AdmissibleField
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
namespace LowRankTransfers
open AutomorphicRepresentationsGL hiding WBC
open SolubleTowers WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (ofUnitaryCusp)
theorem exists_unitary_tensor_of_tempered (H : Prerequisites₂) {K : Fld} [NumberField K] {X Z B : Isob K} (adm : Adm K) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z)
    (tX : CMBaseChange.IsTemperedAlmostEverywhere₃ X) (W : IsWeakTensorProduct₂ X Z B) : AutomorphicTensorProduct.Unit B ∧
      (∀ v, SphI X v → SphI Z v → SphI B v ∧ satI B v = tens (satI X v) (satI Z v)) ∧
      ∀ φ, isobaricInfinitesimalCharacter B φ = (isobaricInfinitesimalCharacter X φ).bind fun p => (isobaricInfinitesimalCharacter Z φ).map (p + ·) := by
  have uB := H.uni K X Z B uX uZ tX W
  exact ⟨uB, fun v s s' => H.wXt K X Z B v uX uZ uB W (H.tpall K X adm uX tX v s) s', H.infta K X Z B adm uX uZ uB W⟩
theorem r2_fld (H : Prerequisites₂) {k : Fld} [NumberField k] (adm : Adm k) (tS : In.TensorSphericalEverywhere k) : RamanujanSelberg.R2 k := by
  intro π π'
  have uX : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π
  have uZ : AutomorphicTensorProduct.Unit {ofUnitaryCusp π'} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π'
  obtain ⟨B, rB, hB, -⟩ := tS {ofUnitaryCusp π} {ofUnitaryCusp π'} uX uZ
  have W : IsWeakTensorProduct₂ {ofUnitaryCusp π} {ofUnitaryCusp π'} B := by
    filter_upwards [sph_ev H.I ({ofUnitaryCusp π} : Isob k), sph_ev H.I ({ofUnitaryCusp π'} : Isob k)] with w a b using (hB w trivial a b).2
  obtain ⟨-, -, -, -, c5⟩ := H.plD k k le_rfl fun _ => rfl
  obtain ⟨S, rS, hU, hS⟩ := c5 B
  refine ⟨S, fun w p p' => ?_, fun ht => ?_⟩
  · obtain ⟨b1, b2⟩ := hB w trivial (isobaric_spherical_singleton_iff.2 p) (isobaric_spherical_singleton_iff.2 p')
    have := hS w b1
    rw [b2, isobaric_satake_singleton, isobaric_satake_singleton] at this
    exact this
  · have G : AutomorphicTensorProduct.Unit B ∧ ∀ φ, isobaricInfinitesimalCharacter B φ = (isobaricInfinitesimalCharacter {ofUnitaryCusp π} φ).bind fun p => (isobaricInfinitesimalCharacter {ofUnitaryCusp π'} φ).map (p + ·) := by
      rcases ht with t1 | t2
      · obtain ⟨a, -, c⟩ := exists_unitary_tensor_of_tempered H adm uX uZ (E3.temperedAE_ofUnitaryCusp t1) W
        exact ⟨a, c⟩
      · obtain ⟨a, -, c⟩ := exists_unitary_tensor_of_tempered H adm uZ uX (E3.temperedAE_ofUnitaryCusp t2) (E3.weakTensorProduct_comm W)
        exact ⟨a, fun φ => by rw [E3.add_comm']; exact c φ⟩
    obtain ⟨u1, u2⟩ := hU G.1
    refine ⟨u1, fun τ => ?_⟩
    rw [u2, G.2, E3.infChar_singleton_ofUnitaryCusp, E3.infChar_singleton_ofUnitaryCusp]
open SolubleTowers.N
theorem endRam (H : Prerequisites₂) (K : Type) [Field K] [NumberField K] (a : Admissible K) : RamanujanSelbergLeSixOrEssSelfDualSeven K := by
  intro f hf
  obtain ⟨k, k', _, _, _, s, σ, -, -, -, -, hAd, -⟩ := H.model₂ K K
  obtain ⟨pl, -, hd, -⟩ := RamanujanSelberg.ClauseTransportFieldIso.setup H.automorphicTransferInputs_holds.tr s
  have M : ∀ g : RamanujanSelberg.Form K, ∃ x : AutomorphicRepresentationsGL.UC k, x.1.1 = g.n ∧ (∀ v a, RamanujanSelberg.Sat v g.φ a → AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp x} (pl v) = a) ∧
      (TotallyRealAndCMFunctoriality.Tempered x → g.Tempered) := fun g => by
    obtain ⟨π, hn, hS, -, -, ht⟩ := H.automorphicTransferInputs_holds.dn K g
    obtain ⟨x, r⟩ := hd π
    refine ⟨x, r.hn.trans hn, fun v a h => ?_,
      fun T => ht (RamanujanSelberg.ClauseTransportFieldIso.temperedCondition_of_rel r ((RamanujanSelberg.TemperedSatakeParameter.b3' ⟨H.I, H.Z⟩ H.parU H.jacB).1 k x T))⟩
    exact (CyclicBaseChange.RamanujanGL6.CuspFormSystem.satake_singleton₄ (TotallyRealFunctoriality.ofUnitaryCusp x) _).trans ((r.hsat v (hS v a h).1).trans (hS v a h).2)
  obtain ⟨x, hn, hS, ht⟩ := M f
  refine ht (H.k67 k (hAd a) x (hf.imp (hn ▸ ·) fun ⟨r, χ, r1, e⟩ => ⟨hn.trans r, ?_⟩))
  obtain ⟨y, yn, yS, -⟩ := M χ
  refine ⟨y, yn.trans r1, ?_⟩
  filter_upwards [pl.symm.injective.tendsto_cofinite.eventually e] with w h
  obtain ⟨t, c, h1, h2, h3⟩ := h
  have x1 := hS _ t h1
  have x2 := yS _ _ h2
  rw [Equiv.apply_symm_apply] at x1 x2
  exact ⟨c, x2, by rw [x1]; exact h3⟩
theorem artin_of_admissible_kernel (H : Prerequisites₂) (hR : In.RadAdm) (K : Type) [Field K] [NumberField K] (a : Admissible K) : ArtinIf K (AdmKernel K) := by
  obtain ⟨k, k', _, _, _, s, σ, -⟩ := H.model₂ K K
  refine H.ab K k s (fun n r => N.FactorsSolubleOverTotallyReal k r) _ ?_ (fun n r hf hi hR => H.am k n r hi hR)
  rintro Nn ρ θ Φ r hΦ hr ⟨M, _, _, _, ι, aM, hι⟩
  let m' : M →ₐ[ℚ] CharactersWithLocalConditions.Qb := (θ.toRingHom.comp (ι : M →+* AlgebraicClosure K)).toRatAlgHom
  have hk : (m'.comp (algebraMap K M).toRatAlgHom).fieldRange = k := ImaginaryQuadraticFields.im_k θ Φ hΦ _ fun x => by
    show θ (ι (algebraMap K M x)) = _
    rw [ι.commutes]
  have adk : Adm k := hk ▸ InductionAlongTowers.adm_of _ a
  have adM : Adm m'.fieldRange := InductionAlongTowers.adm_of m' aM
  have le : k ≤ m'.fieldRange := by
    rw [← hk]
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K M x, rfl⟩
  haveI : NumberField m'.fieldRange := NumberField.of_ringEquiv M _ (AlgEquiv.ofInjectiveField m').toRingEquiv
  refine hR k m'.fieldRange le adk adM Nn r fun g hg => (E5.ker_iff ρ Φ r hr g).2 (hι _ fun x => θ.injective ?_)
  rw [hΦ]
  exact CharactersWithLocalConditions.mem_Gal.1 hg _ ⟨x, rfl⟩
end LowRankTransfers
end AdmissibleField
end
end
section
open NumberField
namespace AdmissibleField
open LowRankTransfers
theorem endTr (H : Prerequisites₂) (hM : In.MixAdm) : In.EndTr := fun K _ _ a =>
  ⟨endTransfers H hM K a, endTensor H K a, endC4 H K a, endRam H K a⟩
theorem endArt (H : Prerequisites₂) (hR : In.RadAdm) : In.ArtinForAdmissibleKernel := fun K _ _ a => artin_of_admissible_kernel H hR K a
theorem classicalTensorClause_of_prerequisites (H : Prerequisites₂) : In.ClassicalTensorClause := fun K _ _ k _ σ adm tS =>
  (H.automorphicTransferInputs_holds.e2 H.automorphicTransferInputs_holds.dn H.automorphicTransferInputs_holds.up H.automorphicTransferInputs_holds.isobaricSumRealization₂ H.automorphicTransferInputs_holds.rkl H.automorphicTransferInputs_holds.rks K).1
    ((H.automorphicTransferInputs_holds.transportAlongFieldIso₂ H.automorphicTransferInputs_holds.tr k K σ).1 (r2_fld H adm tS))
end AdmissibleField
end
