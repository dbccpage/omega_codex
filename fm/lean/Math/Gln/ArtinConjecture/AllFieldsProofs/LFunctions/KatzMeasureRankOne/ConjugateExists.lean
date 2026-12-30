import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.HeckeCharacterTransport
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzMeasureConjugateExistence
open ArtinSoluble ArtinSoluble.Z NumberField Polynomial
open scoped Pointwise

def fieldE (K : IntermediateField ℚ Qb) (a : GQ) : K ≃+* K.map (a : Qb →ₐ[ℚ] Qb) :=
  (K.equivMap (a : Qb →ₐ[ℚ] Qb)).toRingEquiv

theorem numberField_map (K : IntermediateField ℚ Qb) [NumberField K] (a : GQ) :
    NumberField (K.map (a : Qb →ₐ[ℚ] Qb)) :=
  NumberField.of_ringEquiv K _ (fieldE K a)

theorem placeEquiv_place_smul (π π' : Form) (a : GQ) (σ : π.K ≃+* π'.K) (hσ : ∀ x : π.K, (σ x : Qb) = a (x : Qb)) (v : QPlace) :
    AutomorphicRepresentationsGL.plE σ (π'.pl (a • v)) = π.pl v := by
  refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  show algebraMap (𝓞 π'.K) AlgebraicIntegers₃ (RingOfIntegers.mapRingEquiv σ x) ∈ (a • v).ideal ↔ algebraMap (𝓞 π.K) AlgebraicIntegers₃ x ∈ v.ideal
  have e : algebraMap (𝓞 π'.K) AlgebraicIntegers₃ (RingOfIntegers.mapRingEquiv σ x) = a • algebraMap (𝓞 π.K) AlgebraicIntegers₃ x :=
    Subtype.ext (hσ x)
  rw [e, QPlace.smul_ideal]
  exact Ideal.smul_mem_pointwise_smul_iff

theorem exists_unif {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) :
    ∃ ϖ : (LocalCorrespondence.lf w).Kˣ, ‖ϖ.val‖ = ((LocalCorrespondence.lf w).q : ℝ)⁻¹ := by
  obtain ⟨a, ε, r, ha, -⟩ := Form.FC.llc.2.2.1
  obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf w)
  have nm := (ha (LocalCorrespondence.lf w)).2.1 Φ
  rw [hΦ, zpow_neg_one] at nm
  exact ⟨_, nm⟩

theorem exists_uniformizers_transport_loc_eq {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : K ≃+* L) (w : RamanujanSelberg.Pl L) :
    ∃ (ϖ : (AdelicSymplecticBasics.Fv K (AutomorphicRepresentationsGL.plE σ w))ˣ) (ϖ' : (AdelicSymplecticBasics.Fv L w)ˣ),
      ‖ϖ.val‖ = ((LocalCorrespondence.lf (AutomorphicRepresentationsGL.plE σ w)).q : ℝ)⁻¹ ∧ ‖ϖ'.val‖ = ((LocalCorrespondence.lf w).q : ℝ)⁻¹ ∧
      ∀ η : AutomorphicRepresentationsGL.Hecke K, (tp σ η).loc w ϖ' = η.loc (AutomorphicRepresentationsGL.plE σ w) ϖ := by
  obtain ⟨ϖ, nm⟩ := exists_unif (AutomorphicRepresentationsGL.plE σ w)
  refine ⟨ϖ, Units.mapEquiv (AutomorphicRepresentationsGL.completionTransportEquiv σ w).toMulEquiv ϖ, nm, ?_, fun η => transport_loc₂ σ η w ϖ⟩
  rw [residueCard_placeEquiv₂ σ w]
  exact (norm_units_mapEquiv_localEquiv σ w ϖ).trans nm

theorem euler_eq {π π' : Form} (σ : π.K ≃+* π'.K) {η : AutomorphicRepresentationsGL.Hecke π.K} {k : (π.K →+* ℂ) → ℤ}
    {k' : (π'.K →+* ℂ) → ℤ} (h : π.IsHecke η k) (h' : π'.IsHecke (tp σ η) k') (w : RamanujanSelberg.Pl π'.K) :
    π'.euler w = π.euler (AutomorphicRepresentationsGL.plE σ w) := by
  by_cases u : η.Unr (AutomorphicRepresentationsGL.plE σ w)
  · obtain ⟨ϖ, ϖ', n1, n2, e⟩ := exists_uniformizers_transport_loc_eq σ w
    rw [h.euler_unr u n1, h'.euler_unr ((transport_unramified_iff₂ σ η w).2 u) n2, e η]
  · rw [h.euler_ram u, h'.euler_ram (mt (transport_unramified_iff₂ σ η w).1 u)]

theorem exists_conj (π : Form) (a : GQ) (K' : IntermediateField ℚ Qb) [NumberField K'] (σ : π.K ≃+* K')
    (hσ : ∀ x : π.K, (σ x : Qb) = a (x : Qb)) {η : AutomorphicRepresentationsGL.Hecke π.K} {k : (π.K →+* ℂ) → ℤ} (h : π.IsHecke η k) :
    ∃ π' : Form, π'.K = K' ∧ π'.N = 1 ∧ ∀ v, π'.euler (π'.pl (a • v)) = π.euler (π.pl v) := by
  have h' := Form.isHecke_ofHecke (transport_algebraic σ h.alg)
  refine ⟨Form.ofHecke (transport_algebraic σ h.alg), rfl, rfl, fun v => ?_⟩
  have e1 := @euler_eq π (Form.ofHecke (transport_algebraic σ h.alg)) σ η k _ h h'
    ((Form.ofHecke (transport_algebraic σ h.alg)).pl (a • v))
  have e2 := placeEquiv_place_smul π (Form.ofHecke (transport_algebraic σ h.alg)) a σ hσ v
  rw [e1, e2]

end ArtinAllFieldsLemmas.KatzMeasureConjugateExistence

open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsLemmas.KatzMeasureConjugateExistence in
open scoped Pointwise in
theorem ArtinAllFieldsProofs.C.KatzMeasureRankOne.conjExists_holds : ArtinAllFieldsProofs.C.KatzMeasureRankOne.ConjExists := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.ConjExists
  intro _ π a hN
  obtain ⟨η, k, h⟩ := π.exists_isHecke hN
  have := numberField_map π.K a
  obtain ⟨π', hK, hN', he⟩ := exists_conj π a _ (fieldE π.K a) (fun _ => rfl) h
  refine ⟨π', ⟨fun g => ?_, Filter.Eventually.of_forall he⟩, hN'⟩
  · show _ ∈ π'.K.fixingSubgroup ↔ g ∈ π.K.fixingSubgroup
    rw [hK]
    rw [IsGalois.map_fixingSubgroup, ← MulAut.conj_apply, ← MulAut.smul_def]
    exact Subgroup.smul_mem_pointwise_smul_iff
