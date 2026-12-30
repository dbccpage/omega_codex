import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.RankTwoFibres
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FibreRepresentation
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FrobeniusTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FermatFibre
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FermatEigenlines
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FermatLefschetzFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SpecialisationIsomorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SeparatingCharacter
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SymmetrisedLatticeAction
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DworkFamilyPairing
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.GenericFibreModel
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.G
namespace FibreFields
open DworkFibreRepresentation
theorem hy : Hy := ⟨symmetrisedLatticeAutTrace_holds eigenProjectorBasicFacts_holds symmetrisedLatticeFree_holds, latticeMatrixMultiplicativity_holds, latticeMatrixContinuity_holds, dwork_cohomology_system_Qbar, pullback_lattice_statement, fibre_galoisAction_statement⟩
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1)
  (hD : T.SmoothDworkFibreRank l hM n u j) (hF : T.FermatEigenspaceRanks l j)
include hP hl hD
theorem rep : T.DworkFibreIsRep l hM n u j := f_rep hM j hy hP hl hD
theorem unr : T.DworkFibreUnramified l hM n u j := f_unr hM j hy hP hl hD
theorem frob : T.DworkFibreFrobenius l hM n u j := f_frob hM j hy hP hl hD dwork_lefschetz_number
theorem cris : T.DworkFibreCrystalline l hM n u j := f_cris hM j hy hP hl hD
theorem pol : T.DworkFibrePolarised l hM n u j := f_pol hM j hy hP hl hD (symmetrisedLatticePolarisation_holds eigenProjectorBasicFacts_holds)
theorem dworkFibreRational_holds : T.DworkFibreRational l hM n u j := f_rat hM j hy hP hl hD
theorem scale₃ : T.DworkFibreScaling l hM n u j := dwork_fibre_scaling_iso hy hP hl hD
theorem dworkZeroFibreMultiplicative_holds : T.DworkZeroFibreMultiplicative l hM n u j := dworkZeroFibreMultiplicative_of_rank hy hP hl hD
theorem v0R : T.ZeroFibreRestrictsToRep l hM n u j := zeroFibreRestrictsToRep_of_rank hy hP hl hD
theorem v0c : T.ZeroFibreKummerTwistIso l hM n u j := zeroFibreKummerTwistIso_of_rank hy hP hl hD
include hF
theorem eig' : T.ScalingEigenbasisExists l hM n u j := eig hy hP hl hF hD (symmetrisedLatticeEigenbasis_holds eigenProjectorBasicFacts_holds symmetrisedLatticeFree_holds (symmetrisedLatticeAutTrace_holds eigenProjectorBasicFacts_holds symmetrisedLatticeFree_holds))
theorem v0z : T.ZeroFibreRootsOfUnityDiagonal l hM n u j := zeroFibreRootsOfUnityDiagonal_of_rank hy hP hl hD (eig' hM j hP hl hD hF)
theorem fer (J : DworkFamily.Jac l j) (hJ : T.JacobiCharacterOnEigenlines l j J) : T.DworkFibreFermat l hM n u j J :=
  dwork_fermat_fibre_induced hy hP hl hD (eig' hM j hP hl hD hF) (rep hM j hP hl hD) hF J hJ
omit hD
theorem dwork_rank_fermat_fibre : T.FermatFibreRankVanishing l hM n u j := fermat_fibre_rank_vanishing hy hP hl hF
theorem dwork_rank_smooth_fibres : T.SmoothDworkFibreRank l hM n u j := DworkGenericSpecialisation.dwork_rank_vanishing_of_fermat hM hP hl (dwork_rank_fermat_fibre hM j hP hl hF)
end FibreFields
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.G
namespace T
open DworkFibreRepresentation
def GenericFibreFields (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : Prop :=
  ∃ rhob : DworkFamily.GK → GL (Fin n) (kl l),
    (∀ g h, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u h → rhob (g * h) = rhob g * rhob h) ∧
    (∃ S : Finset DworkFamily.Kb, ∀ g h, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u h → (∀ y ∈ S, g y = h y) → rhob g = rhob h) ∧
    (∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → ∀ f : ℕ, l ^ f ≡ 1 [MOD M + 1] → (rhob g).val.trace ^ (l ^ f) = (rhob g).val.trace) ∧
    (∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0), t0 ≠ 0 → t0 ^ (M + 1) ≠ 1 → ∃ X : GL (Fin n) (kl l),
      ∀ g (σ : G), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ →
        rhob g = X * red (R l hM n u j (t0 ^ (M + 1))⁻¹ 1) σ * X⁻¹) ∧
    (∀ p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∃ X : GL (Fin n) (kl l),
      ∀ g (σ : G) (z : Qb), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ → g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt →
        rhob g = X * DworkFamily.rd (V0 l hM n u j σ z) * X⁻¹) ∧
    ∀ (h : DworkFamily.GK) (σ : G) (a : ZMod (M + 1)), DworkFamily.Over h σ → DworkFamily.MemPowersMod (M + 1) n u a → DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ (-a) →
      h DworkFamily.tt ^ (M + 1) = DworkFamily.tt ^ (M + 1) →
      ∃ lam : DworkFamily.GK → (kl l)ˣ,
        (∀ g g', DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g' → lam (g * g') = lam g * lam g') ∧
        (∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → lam (h * g * h⁻¹) = lam g) ∧
        (∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) g (σ' : G) (b : ZMod l), (t0 = 0 ∨ t0 ^ (M + 1) ≠ 1) → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g →
          MoretBaillyTheory.DecOn p g Set.univ σ' → DworkFamily.ActsOnRootsOfUnityByPow l σ' b → (lam g : kl l) * ((b.val : ℕ) : kl l) ^ (M + 1 - 2) = 1) ∧
        ∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → (rhob (h * g * h⁻¹)).val.trace = (lam g : kl l) * (rhob g)⁻¹.val.trace
end T

open DworkGenericSpecialisation in
theorem gen (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) (hp : DworkFamily.Par (M + 1) n u)
    (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) : T.GenericFibreFields l hM n u j := by
  refine ⟨residualMonodromy hM l j n u, fun g h hg hh => ?_, residual_monodromy_continuous l hM n u j hp hl h0, fun g hg f hf => trace_residualMonodromy_pow_eq hM hp hl h0 hg f hf,
    fun t0 p a b => residualMonodromy_specialisation hM hp hl h0 t0 p a b, fun p => spec0G hM hp hl h0 p,
    fun h σ a ho ia om hh => residualMonodromy_trace_polarised hM hp hl h0 h σ a ho ia om hh⟩
  change DworkFamily.rd _ = DworkFamily.rd _ * DworkFamily.rd _
  rw [mul_O hM hp hl h0 hg hh, DworkFamily.rd, DworkFamily.rd, DworkFamily.rd, map_mul]

theorem dworkFibres_rank_vanishing (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) (hp : DworkFamily.Par (M + 1) n u)
    (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) : T.SmoothDworkFibreRank l hM n u j := DworkGenericSpecialisation.dwork_rank_vanishing_of_fermat hM hp hl h0
end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DworkFamily.G

theorem fam : DworkFamily.DworkFamilyAndJacobiCharsExist := by
  intro l _ j
  refine ⟨FermatDiagonalActionJacobiCount.J0 l j, fun N n u hP hl => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hP.three; omega⟩
  have hM : 1 ≤ M := by have := hP.three; omega
  have hF : T.FermatEigenspaceRanks l j := fermat_hypersurface_eigenspaces l j
  have hJ : T.JacobiCharacterOnEigenlines l j (FermatDiagonalActionJacobiCount.J0 l j) := jacobi_character_on_eigenlines l j
  have hD := FibreFields.dwork_rank_smooth_fibres hM j hP hl hF
  obtain ⟨rhob, hmul, hcont, hrat, hspec, hspec0, polarization_condition⟩ := gen l hM n u j hP hl (FibreFields.dwork_rank_fermat_fibre hM j hP hl hF)
  exact ⟨⟨DworkFibreRepresentation.R l hM n u j, DworkFibreRepresentation.V0 l hM n u j, rhob,
    FibreFields.rep hM j hP hl hD, FibreFields.unr hM j hP hl hD, FibreFields.frob hM j hP hl hD,
    FibreFields.cris hM j hP hl hD, FibreFields.pol hM j hP hl hD, FibreFields.dworkFibreRational_holds hM j hP hl hD,
    FibreFields.fer hM j hP hl hD hF (FermatDiagonalActionJacobiCount.J0 l j) hJ, FibreFields.scale₃ hM j hP hl hD,
    FibreFields.dworkZeroFibreMultiplicative_holds hM j hP hl hD, FibreFields.v0R hM j hP hl hD, FibreFields.v0c hM j hP hl hD,
    FibreFields.v0z hM j hP hl hD hF, hmul, hcont, hrat, hspec, hspec0, polarization_condition⟩⟩

end DworkFamily.G

end
section
set_option linter.unusedSectionVars false
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkPolarisationAlgebra
open DworkFibreRepresentation DworkFibreLabels
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
theorem val_pow_ne₂ (hp : DworkFamily.Par₂ (M + 1) n u) {m m' : Fin n} (h : m ≠ m') :
    ((u : ZMod (M + 1)) ^ m.val).val ≠ ((u : ZMod (M + 1)) ^ m'.val).val := fun e => by
  have e1 := ZMod.val_injective (M + 1) e
  have hU : orderOf (u_unit₂ hp).unit = n := by
    rw [← orderOf_units, IsUnit.unit_spec]
    exact hp.ord
  have e2 : (u_unit₂ hp).unit ^ m.val = (u_unit₂ hp).unit ^ m'.val :=
    Units.ext (by simpa using e1)
  have := pow_injOn_Iio_orderOf (x := (u_unit₂ hp).unit)
  rw [hU] at this
  exact h (Fin.ext (this m.2 m'.2 e2))
theorem exists_symmetrisedLattice_eigenbasis_rankTwo (h2 : T.SymmetrisedLatticeFreeInclRankTwo) (h3 : T.SymmetrisedLatticeAutTraceInclRankTwo) {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)}
    {P : ZMod (M + 1) → (W →ₗ[Ql l] W)} (j : Qb →+* Ql l) (Z : Qb → (W →ₗ[Ql l] W)) (hs : Sys₂ l n u L D P)
    (hZN : ∀ z : Qb, z ^ (M + 1) = 1 → Nrm l n u D P 1 (Z z)) (hZ1 : Z 1 = LinearMap.id)
    (hZm : ∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → Z (z * z') = Z z ∘ₗ Z z')
    (hZL : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ v ∈ L, Z z v ∈ L)
    (hfr : Module.finrank (Ql l) (SymmetrisedEigenspace l j n u D P) = n)
    (hev : ∀ m < n, ∃ v ∈ SymmetrisedEigenspace l j n u D P, v ≠ 0 ∧ ∀ z : Qb, z ^ (M + 1) = 1 →
      Z z v = (j z ^ (((u : ZMod (M + 1)) ^ m).val)) • v) :
    ∃ b : Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice l j n u L D P), ∀ z : Qb, z ^ (M + 1) = 1 → ∀ m : Fin n,
      Z z (b m : W) = (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • (b m : W) := by
  have := hs.fd
  have hp := hs.par
  have hev' : ∀ m : Fin n, ∃ v ∈ SymmetrisedEigenspace l j n u D P, v ≠ 0 ∧ ∀ z : Qb, z ^ (M + 1) = 1 →
      Z z v = (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • v := fun m => hev m m.2
  choose v hvS hv0 hvZ using hev'
  have hπv : ∀ m m', prj j Z M ((u : ZMod (M + 1)) ^ (m : Fin n).val).val (v m') = if m = m' then v m else 0 := by
    intro m m'
    rw [prj_eig j Z (ZMod.val_lt _) (ZMod.val_lt _) (hvZ m')]
    by_cases h : m = m'
    · subst h
      simp
    · rw [if_neg h, if_neg (val_pow_ne₂ hp h)]
  have hli : LinearIndependent (Ql l) v := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h1 := congrArg (prj j Z M ((u : ZMod (M + 1)) ^ i.val).val) hg
    simp only [map_sum, map_smul, hπv, map_zero, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h1
    exact (smul_eq_zero.1 h1).resolve_right (hv0 i)
  have hspan : Submodule.span (Ql l) (Set.range v) = SymmetrisedEigenspace l j n u D P := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨m, rfl⟩
      exact hvS m
    · rw [finrank_span_eq_card hli, hfr, Fintype.card_fin]
  have hRestrictionMapsStabilizers : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ x ∈ SymmetrisedEigenlattice l j n u L D P, Z z x ∈ SymmetrisedEigenlattice l j n u L D P := by
    intro z hz x hx
    have hz' : z⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz, inv_one]
    have hz0 : z ≠ 0 := root_ne hz
    have i1 : Z z ∘ₗ Z z⁻¹ = LinearMap.id := by rw [← hZm z _ hz hz', mul_inv_cancel₀ hz0, hZ1]
    have i2 : Z z⁻¹ ∘ₗ Z z = LinearMap.id := by rw [← hZm _ z hz' hz, inv_mul_cancel₀ hz0, hZ1]
    have hA : DworkFamily.MemPowersMod (M + 1) n u 1 := ⟨0, hp.np.pos, by simp⟩
    exact ((h3 l j 1 1 (Z z) (Z z⁻¹) hs hA (one_mul 1) (hZN z hz) (hZN _ hz') i1 i2 (hZL z hz) (hZL _ hz')).1.2 x).2 hx
  obtain ⟨b0⟩ := (h2 l j hs).1
  have hb0 := ((h2 l j hs).2 b0).2
  obtain ⟨b, hb⟩ := basis_of_proj (SymmetrisedEigenlattice l j n u L D P) (LSG_finitelyGenerated j hs) v hli
    (fun m => prj j Z M ((u : ZMod (M + 1)) ^ m.val).val)
    (fun m x hx => prj_mem j Z _ hs.lN _ hRestrictionMapsStabilizers hx) hπv
    (fun x hx => by rw [hspan]; exact hx.2)
    (fun m => by
      have h1 := hvS m
      rw [← hb0] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨i, rfl⟩
      exact (b0 i).2)
  refine ⟨b, fun z hz m => ?_⟩
  obtain ⟨c, hc⟩ := hb m
  rw [hc, map_smul, hvZ m z hz, smul_comm]
end DworkPolarisationAlgebra
end DworkFamily.G
end
end
section
namespace DworkFamily.G
open DworkPolarisationAlgebra in
theorem symmetrisedLatticePolarisation_rankTwo (_h1 : T.EigenProjectorBasicsInclRankTwo) : T.PolarisationPairingInclRankTwo := by
  intro l _ M n u W _ _ L D P j B a t t' Gs Gs' G G' e hs hB hBD hBP ha ht htt hNs hs1 hs2 hN hG1 hG2 hBG
  exact lin6_core₂ j B a t t' Gs Gs' G G' e hs hB hBD hBP ha ht htt hNs hs1 hs2 hN hG1 hG2 hBG
open DworkPolarisationAlgebra in
theorem symmetrisedLatticeEigenbasis_rankTwo (_h1 : T.EigenProjectorBasicsInclRankTwo) (h2 : T.SymmetrisedLatticeFreeInclRankTwo) (h3 : T.SymmetrisedLatticeAutTraceInclRankTwo) : T.ScalingEigenbasisInclRankTwo := by
  intro l _ M n u W _ _ L D P j Z hs hZN hZ1 hZm hZL hfr hev
  exact exists_symmetrisedLattice_eigenbasis_rankTwo h2 h3 j Z hs hZN hZ1 hZm hZL hfr hev
end DworkFamily.G
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality
variable {M : ℕ} (hM : 1 ≤ M)
variable (l : ℕ) [Fact l.Prime]
variable {n u : ℕ}
theorem sysK₂ (hp : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (r : ℕ) :
    Sys₂ l n u (Lat l (xK hM) r) (fun ξ => pb l ((aK hM).h ξ) r) (fun b => pb l ((aK hM).p b) r) :=
  DworkFamily.G.dwork_system_field_incl_rank_two l kcH 1 DworkFamily.tt (iK hM) hM hp hl (hK hM) r inferInstance inferInstance
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkEigenspaceBasics
variable {M : ℕ} (hM : 1 ≤ M) {n u : ℕ}
variable (l : ℕ) [Fact l.Prime]
theorem g0_inv₂ (hp : DworkFamily.Par₂ (M + 1) n u) {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb}
    (h : GenericGroupElementData (M := M) n u g σ a z) : ∃ a' : ZMod (M + 1), a * a' = 1 ∧ GenericGroupElementData (M := M) n u g⁻¹ σ⁻¹ a' (σ⁻¹ z⁻¹) := by
  obtain ⟨i, hi, e⟩ := h.ia
  have h1 : a * (u : ZMod (M + 1)) ^ (n - i) = 1 := by
    rw [e, ← pow_add, Nat.add_sub_cancel' hi.le, ← hp.ord, pow_orderOf_eq_one]
  have hov : DworkFamily.Over g⁻¹ σ⁻¹ := fun x => by
    apply g.injective
    change g (g.symm _) = _
    rw [RingEquiv.apply_symm_apply, h.ov]
    congr 1
    exact ((σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply x).symm
  refine ⟨_, h1, hov, memPowersMod_of_mul_eq_one₃ hp h.ia h1, fun ζ hζ => ?_, ?_, ?_⟩
  · apply σ.injective
    change σ (σ⁻¹ ζ) = σ _
    have s1 : σ (σ⁻¹ ζ) = ζ := (σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply ζ
    rw [s1, map_pow, h.om ζ hζ, ← pow_mul]
    set a' := (u : ZMod (M + 1)) ^ (n - i)
    have h2 : a.val * a'.val ≡ 1 [MOD M + 1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using h1
    have h3 := pow_eq_pow_mod (a.val * a'.val) hζ
    rw [h3, h2, ← pow_eq_pow_mod 1 hζ, pow_one]
  · rw [← map_pow, inv_pow, h.zz, inv_one, map_one]
  · apply g.injective
    change _ = g (DworkFamily.kc _ * DworkFamily.tt)
    change g (g.symm _) = _
    rw [RingEquiv.apply_symm_apply, map_mul, h.gt]
    have s2 : g (DworkFamily.kc (σ⁻¹ z⁻¹)) = DworkFamily.kc z⁻¹ := by
      rw [h.ov]
      congr 1
      exact (σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply _
    rw [s2, ← mul_assoc, ← kcH_apply, ← kcH_apply, ← map_mul, inv_mul_cancel₀ (z_ne h.zz), map_one, one_mul]
theorem aG_inv_of_G0D (hp : DworkFamily.Par₂ (M + 1) n u) {g : DworkFamily.GK} {σ : G} {a a' : ZMod (M + 1)} {z z' : Qb}
    (h : GenericGroupElementData (M := M) n u g σ a z) (h' : GenericGroupElementData (M := M) n u g⁻¹ σ⁻¹ a' z') :
    aG hM g ≫ aG hM g⁻¹ = 𝟙 _ ∧ aG hM g⁻¹ ≫ aG hM g = 𝟙 _ := by
  rw [← genericFibre_aut_mul hM h h', ← genericFibre_aut_mul hM h' h, mul_inv_cancel, inv_mul_cancel]
  exact ⟨genericFibre_aut_one hM, genericFibre_aut_one hM⟩
variable (j : Qb →+* Ql l)
theorem lin3G₂ (hp : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb}
    (h : GenericGroupElementData (M := M) n u g σ a z) (r : ℕ) :
    Stab l (GenericFibreLattice hM l j (n := n) (u := u) r) (pb l (aG hM g) r) ∧ ∃ a', a * a' = 1 ∧ DworkFamily.MemPowersMod (M + 1) n u a' ∧
    ∀ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (GenericFibreLattice hM l j (n := n) (u := u) r)),
    ((mxB l b (pb l (aG hM g) r)).val.map (algebraMap (Ol l) (Ql l))).trace =
      LinearMap.trace (Ql l) (V l (xK hM) r) ((pb l ((aK hM).p a') r) ∘ₗ pb l (aG hM g) r ∘ₗ
        CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (fun ξ => pb l ((aK hM).h ξ) r)) := by
  obtain ⟨a', e, h'⟩ := g0_inv₂ hp h
  obtain ⟨i1, i2⟩ := aG_inv_of_G0D hM hp h h'
  have t := symmetrisedLatticeAutTrace_of_free eigenProjectorBasicFacts_rankTwo symmetrisedLatticeFree_rankTwo l j a a' (pb l (aG hM g) r) (pb l (aG hM g⁻¹) r) (sysK₂ hM l hp hl r) h.ia e
    (genericFibre_aut_normalises hM l h r) (genericFibre_aut_normalises hM l h' r) (by rw [← cohomology_pullback_comp, i1]; exact cohomology_pullback_id l _ r)
    (by rw [← cohomology_pullback_comp, i2]; exact cohomology_pullback_id l _ r) (fun v hv => pullback_mem_lattice l _ r v hv) (fun v hv => pullback_mem_lattice l _ r v hv)
  exact ⟨t.1, a', e, h'.ia, fun b => t.2 b⟩
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkEigenspaceBasics DworkSystemOverField
variable {M : ℕ} (hM : 1 ≤ M) {n u : ℕ} (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l)
theorem link_ss₂ (hp : DworkFamily.Par₂ (M + 1) n u) {Y : Scheme.{0}} {A : Act M Y} {r : ℕ}
    (e : V l Y r ≃ₗ[Ql l] V l (xK hM) r) (hL : ∀ v, e v ∈ Lat l (xK hM) r ↔ v ∈ Lat l Y r)
    (hD : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ v, pb l ((aK hM).h ξ) r (e v) = e (pb l (A.h ξ) r v))
    (hP : ∀ b v, pb l ((aK hM).p b) r (e v) = e (pb l (A.p b) r v)) :
    Module.finrank (Ql l) (SymmetrisedEigenspace₃ l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u r) =
      Module.finrank (Ql l) (SymmetrisedEigenspace₃ l A j (DworkFamily.labelNat (M + 1) n u) n u r) := by
  have h9 := (symmetrySystemTransport_holds l (n := n) (u := u) j e hL hD (fun b _ v => hP b v)).1
  have : (SymmetrisedEigenspace₃ l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u r) = (SymmetrisedEigenspace₃ l A j (DworkFamily.labelNat (M + 1) n u) n u r).map e.toLinearMap := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    constructor
    · intro h
      exact ⟨v, (h9 v).1 h, rfl⟩
    · rintro ⟨v', h', e'⟩
      have : v' = v := e.injective e'
      subst this
      exact (h9 _).2 h'
  rw [this]
  exact LinearEquiv.finrank_map_eq e _
theorem link_f₂ (hp : DworkFamily.Par₂ (M + 1) n u) (c τ : Qb) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (r : ℕ) :
    ∃ e : V l (geometricDworkFibre hM n u c τ) r ≃ₗ[Ql l] V l (xK hM) r, (∀ v, e v ∈ Lat l (xK hM) r ↔ v ∈ Lat l _ r) ∧
      (∀ ξ ∈ DiagonalProductOneGroup M, ∀ v, pb l ((aK hM).h ξ) r (e v) = e (pb l ((fA hM n u c τ).h ξ) r v)) ∧
      (∀ b v, pb l ((aK hM).p b) r (e v) = e (pb l ((fA hM n u c τ).p b) r v)) := by
  obtain ⟨w, hw⟩ := exists_unit_pow_succ_eq (M := M) c hc
  have hw0 : (w : Qb) ≠ 0 := w.ne_zero
  have h1 : (τ / w) ^ (M + 1) ≠ 1 := fun e => ht (by
    rw [div_pow, ← hw] at e
    exact (div_eq_one_iff_eq hc).1 e)
  obtain ⟨p⟩ := nonempty_place₆ (τ / w)
  obtain ⟨e, a, b, d, -⟩ := link l p hM h1 (iqH hM n u c τ) w hw (by field_simp) r
  exact ⟨e, a, b, d⟩
variable {l j}
theorem dwork_rank_of_fermat_fibre_rank (hp : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) : T.SmoothDworkFibreRank l hM n u j := by
  have h00 : (0 : Qb) ^ (M + 1) ≠ 1 := by rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one
  intro c τ hc ht
  have K1 : ∀ r, ∃ e : V l (geometricDworkFibre hM n u 1 0) r ≃ₗ[Ql l] V l (xK hM) r, _ := fun r => link_f₂ hM l hp 1 0 one_ne_zero h00 r
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨e, a, b, d⟩ := K1 (M - 1)
    obtain ⟨e', a', b', d'⟩ := link_f₂ hM l hp c τ hc ht (M - 1)
    rw [← link_ss₂ hM l j hp e' a' b' d', link_ss₂ hM l j hp e a b d]
    exact h0.1
  · obtain ⟨e, a, b, d⟩ := K1 r
    obtain ⟨e', a', b', d'⟩ := link_f₂ hM l hp c τ hc ht r
    exact (link_E hM l j e' b').1 ((link_E hM l j e b).2 (h0.2 r hr))
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.G
namespace FibreFields
open DworkFibreRepresentation
theorem hy₂ : Hy₂ := ⟨symmetrisedLatticeAutTrace_of_free eigenProjectorBasicFacts_rankTwo symmetrisedLatticeFree_rankTwo, latticeMatrixMultiplicativity_holds, latticeMatrixContinuity_holds, dwork_system_Qbar_incl_rank_two, pullback_lattice_statement, coefficient_action_incl_rank_two⟩
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1)
  (hD : T.SmoothDworkFibreRank l hM n u j) (hF : T.FermatEigenspaceRanks l j)
include hP hl hD
theorem rep₂ : T.DworkFibreIsRep l hM n u j := f_rep₂ hM j hy₂ hP hl hD
theorem unr₂ : T.DworkFibreUnramified l hM n u j := f_unr₂ hM j hy₂ hP hl hD
theorem frob₂ : T.DworkFibreFrobenius l hM n u j := f_frob₂ hM j hy₂ hP hl hD dwork_lefschetz_number
theorem cris₂ : T.DworkFibreCrystalline l hM n u j := f_cris₂ hM j hy₂ hP hl hD
theorem pol₂ : T.DworkFibrePolarised l hM n u j := f_pol₂ hM j hy₂ hP hl hD (symmetrisedLatticePolarisation_rankTwo eigenProjectorBasicFacts_rankTwo)
theorem ratR₂ : T.DworkFibreRational l hM n u j := f_rat₂ hM j hy₂ hP hl hD
theorem dwork_fibre_scaling : T.DworkFibreScaling l hM n u j := dwork_fibre_scaling_incl_rank_two hy₂ hP hl hD
theorem v0mul₂ : T.DworkZeroFibreMultiplicative l hM n u j := f_v0mul₂ hy₂ hP hl hD
theorem fermat_fibre_action_rep : T.ZeroFibreRestrictsToRep l hM n u j := dwork_zero_fibre_restrict_incl_rank_two hy₂ hP hl hD
theorem fermat_fibre_action_compat : T.ZeroFibreKummerTwistIso l hM n u j := dwork_zero_fibre_compat_incl_rank_two hy₂ hP hl hD
include hF
theorem eig'₂ : T.ScalingEigenbasisExists l hM n u j := eig₂ hy₂ hP hl hF hD (symmetrisedLatticeEigenbasis_rankTwo eigenProjectorBasicFacts_rankTwo symmetrisedLatticeFree_rankTwo (symmetrisedLatticeAutTrace_of_free eigenProjectorBasicFacts_rankTwo symmetrisedLatticeFree_rankTwo))
theorem fermat_fibre_action_root_of_unity : T.ZeroFibreRootsOfUnityDiagonal l hM n u j := fermatFibre_pairing_of_eigenbasis hy₂ hP hl hD (eig'₂ hM j hP hl hD hF)
theorem fermat_fibre_of_jacobi_character (J : DworkFamily.Jac l j) (hJ : T.JacobiCharacterOnEigenlines l j J) : T.DworkFibreFermat l hM n u j J :=
  fermat_fibre_jacobi_sum_rank_two hy₂ hP hl hD (eig'₂ hM j hP hl hD hF) (rep₂ hM j hP hl hD) hF J hJ
omit hD
theorem dwork_family_rank_fermat_fibre : T.FermatFibreRankVanishing l hM n u j := fermatFibreRankVanishing_of_not_dvd hy₂ hP hl hF
theorem dwork_family_rank_smooth_fibres : T.SmoothDworkFibreRank l hM n u j := DworkGenericSpecialisation.dwork_rank_of_fermat_fibre_rank hM hP hl (dwork_family_rank_fermat_fibre hM j hP hl hF)
end FibreFields
end DworkFamily.G
end
end
end
section
set_option linter.unusedSectionVars false
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkEigenspaceBasics DworkSystemOverField
variable {M : ℕ} (hM : 1 ≤ M) {n u : ℕ}
theorem gal_of_om₂ (hp : DworkFamily.Par₂ (M + 1) n u) {σ : G} {a : ZMod (M + 1)} (ia : DworkFamily.MemPowersMod (M + 1) n u a)
    (om : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ a) : σ ∈ Gal (DworkFamily.K0 (M + 1) n u) := by
  refine mem_Gal.2 fun x hx => ?_
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨ζ, hζ, rfl⟩ := hx
    obtain ⟨i, hi, rfl⟩ := ia
    have hu : (u : ZMod (M + 1)) ^ n = 1 := by rw [← hp.ord, pow_orderOf_eq_one]
    have s := sum_shift (n := n) (fun m => ζ ^ (u ^ m)) (fun m => pow_congr hζ (by
      push_cast
      rw [pow_add, hu, mul_one])) i
    rw [map_sum, ← s]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_pow, om ζ hζ, ← pow_mul]
    refine pow_congr hζ ?_
    simp [pow_add, mul_comm]
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
section plc
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0)
end plc
variable (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l)
theorem exists_bs_eq_some_of_finrank {X : Scheme.{0}} {A : Act M X} {r : ℕ}
    (s : Sys₂ l n u (Lat l X r) (fun ξ => pb l (A.h ξ) r) (fun b => pb l (A.p b) r))
    (hn : Module.finrank (Ql l) (SymmetrisedEigenspace₃ l A j (DworkFamily.labelNat (M + 1) n u) n u r) = n) :
    ∃ b, bs l A j (DworkFamily.labelNat (M + 1) n u) n u r = some b := by
  refine exists_bs_eq_some_of_nonempty_basis l A j _ r ?_
  obtain ⟨b⟩ := (symmetrisedLatticeFree_rankTwo l j s).1
  exact ⟨b.reindex (finCongr hn)⟩
variable {l j}
variable (hp : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j)
include hp hl h0
theorem rankK₂ (r : ℕ) (hr : r = M - 1) :
    Module.finrank (Ql l) (SymmetrisedEigenspace₃ l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u r) = n := by
  subst hr
  have h00 : (0 : Qb) ^ (M + 1) ≠ 1 := by rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one
  obtain ⟨e, a, b, d⟩ := link_f₂ hM l hp 1 0 one_ne_zero h00 (M - 1)
  rw [link_ss₂ hM l j hp e a b d]
  exact h0.1
theorem exists_basis_generic_fibre : ∃ b, bs l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) = some b :=
  exists_bs_eq_some_of_finrank l j (sysK₂ hM l hp hl _) (rankK₂ hM hp hl h0 _ rfl)
theorem mat_eq₂ {b : Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice₃ l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1))}
    (hb : bs l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) = some b) (T : V l (xK hM) (M - 1) →ₗ[Ql l] _) :
    mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) T = mxB l b T := by
  unfold mat mxO
  rw [hb]
  rfl
theorem mul_O₂ {g g' : DworkFamily.GK} (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) (hg' : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g') :
    integralMonodromy hM l j n u (g * g') = integralMonodromy hM l j n u g * integralMonodromy hM l j n u g' := by
  obtain ⟨σ, a, z, ho, ia, om, hz, ht⟩ := hg
  obtain ⟨σ', a', z', ho', ia', om', hz', ht'⟩ := hg'
  have d : GenericGroupElementData (M := M) n u g σ a z := ⟨ho, ia, om, hz, ht⟩
  have d' : GenericGroupElementData (M := M) n u g' σ' a' z' := ⟨ho', ia', om', hz', ht'⟩
  obtain ⟨b, hb⟩ := exists_basis_generic_fibre hM hp hl h0
  unfold integralMonodromy
  rw [mat_eq₂ hM hp hl h0 hb, mat_eq₂ hM hp hl h0 hb, mat_eq₂ hM hp hl h0 hb, genericFibre_aut_mul hM d d', cohomology_pullback_comp]
  exact (latticeMatrixMultiplicativity_holds l b b).1 _ _ (lin3G₂ hM l j hp hl d _).1 (lin3G₂ hM l j hp hl d' _).1
theorem conjK₂ {c τ : Qb} (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (hd : T.SmoothDworkFibreRank l hM n u j)
    (e : V l (geometricDworkFibre hM n u c τ) (M - 1) ≃ₗ[Ql l] V l (xK hM) (M - 1))
    (hL : ∀ v, e v ∈ Lat l (xK hM) (M - 1) ↔ v ∈ Lat l _ (M - 1))
    (hD : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ v, pb l ((aK hM).h ξ) (M - 1) (e v) = e (pb l ((fA hM n u c τ).h ξ) (M - 1) v))
    (hP : ∀ b v, pb l ((aK hM).p b) (M - 1) (e v) = e (pb l ((fA hM n u c τ).p b) (M - 1) v)) :
    ∃ X : GL (Fin n) (Ol l), ∀ (T : V l (geometricDworkFibre hM n u c τ) (M - 1) →ₗ[Ql l] _) (T' : V l (xK hM) (M - 1) →ₗ[Ql l] _),
      Stab l (GenericFibreLattice hM l j (n := n) (u := u) (M - 1)) T' → (∀ v, T' (e v) = e (T v)) →
      mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) T' =
        X * fm l hM n u j c τ T * X⁻¹ := by
  obtain ⟨bK, hbK⟩ := exists_basis_generic_fibre hM hp hl h0
  have hF : AllFin l (geometricDworkFibre hM n u c τ) := allFin_of_smoothProper (smoothProper_dwork_hypersurface hM (iqH hM n u c τ) hc ht)
  have s := fun (_ : Unit) => DworkFamily.G.dwork_system_field_incl_rank_two l (RingHom.id Qb) c τ (iq hM n u c τ) hM hp hl (iqH hM n u c τ) (M - 1)
    (hF.fg _) (by
      have := hF.fg (M - 1)
      exact Module.Finite.base_change ℤ_[l] ℚ_[l] (IntegralAdicCohomology l (geometricDworkFibre hM n u c τ) (M - 1)))
  obtain ⟨bY, hbY⟩ := exists_bs_eq_some_of_finrank l j (A := fA hM n u c τ) (s ()) (hd c τ hc ht).1
  have h9 := (symmetrySystemTransport_holds l (n := n) (u := u) j e hL hD (fun b _ v => hP b v)).2
  obtain ⟨X, hX⟩ := ((latticeMatrixMultiplicativity_holds l bY bK).2.2.2 e h9)
  refine ⟨X, fun T T' hs hT => ?_⟩
  rw [mat_eq₂ hM hp hl h0 hbK]
  have : fm l hM n u j c τ T = mxB l bY T := by
    unfold fm mat mxO
    rw [hbY]
    rfl
  rw [this]
  exact hX T T' (stab_pull l e h9 hT hs) hT
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkEigenspaceBasics DworkSystemOverField
variable {M : ℕ} (hM : 1 ≤ M) {n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l}
variable (hp : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j)
include hp hl h0
theorem specG₂ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (ht0 : t0 ≠ 0) (ht : t0 ^ (M + 1) ≠ 1) :
    ∃ X : GL (Fin n) (kl l), ∀ g (σ : G), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ →
      residualMonodromy hM l j n u g = X * red (DworkFibreRepresentation.R l hM n u j (t0 ^ (M + 1))⁻¹ 1) σ * X⁻¹ := by
  have hd := dwork_rank_of_fermat_fibre_rank hM hp hl h0
  set c : Qb := (t0 ^ (M + 1))⁻¹ with hcdef
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ ht0)
  have ht' : (1 : Qb) ^ (M + 1) ≠ c := by
    rw [one_pow, hcdef]
    exact fun e => ht (inv_eq_one.1 e.symm)
  let w : Qbˣ := Units.mk0 t0⁻¹ (inv_ne_zero ht0)
  have h1 : c = (w : Qb) ^ (M + 1) := by simp [w, hcdef]
  have h2 : (1 : Qb) = t0 * w := by simp [w, ht0]
  obtain ⟨e, a, b, d, G'⟩ := link l p hM ht (iqH hM n u c 1) w h1 h2 (M - 1)
  obtain ⟨X, hX⟩ := conjK₂ hM hp hl h0 hc ht' hd e a b d
  refine ⟨DworkFamily.rd X, fun g σ hg hdc => ?_⟩
  obtain ⟨a', z, D⟩ := g0_of p hdc hg
  have hσ := dec_t p hdc D.gt
  have hz0 := z_ne D.zz
  have hσc : σ c = c := by
    rw [hcdef, map_inv₀, map_pow, hσ, mul_pow, D.zz, one_mul]
  have hgal : σ ∈ Gal (k0 (M := M) n u c 1) := mem_k0 (gal_of_om₂ hp D.ia D.om) hσc (map_one σ)
  have Eγ := (coefficient_action_incl_rank_two l hM n u c 1 hp).1 σ hgal
  rw [← up_one] at Eγ
  have key := G' g σ z 1 _ (aG hM g) hdc D.zz D.gt (effP_genericFibre_aut_of_data hM D) Eγ (by
    change t0⁻¹ * z⁻¹ = 1 * σ t0⁻¹
    rw [map_inv₀, hσ, one_mul, mul_inv, mul_comm])
  have e1 := hX _ _ (lin3G₂ hM l j hp hl D (M - 1)).1 key
  have hR : DworkFibreRepresentation.R l hM n u j c 1 σ = fm l hM n u j c 1 (pb l (gm hM n u c 1 σ) (M - 1)) := by
    unfold DworkFibreRepresentation.R
    rw [if_pos ⟨hc, ht'⟩]
  change DworkFamily.rd (mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) (pb l (aG hM g) (M - 1))) = _
  rw [e1]
  change _ = DworkFamily.rd X * DworkFamily.rd (DworkFibreRepresentation.R l hM n u j c 1 σ) * (DworkFamily.rd X)⁻¹
  rw [hR]
  simp only [DworkFamily.rd, map_mul, map_inv]
theorem spec0G₂ (p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) :
    ∃ X : GL (Fin n) (kl l), ∀ g (σ : G) (z : Qb), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ →
      g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt → residualMonodromy hM l j n u g = X * DworkFamily.rd (DworkFibreRepresentation.V0 l hM n u j σ z) * X⁻¹ := by
  have hd := dwork_rank_of_fermat_fibre_rank hM hp hl h0
  have ht : (0 : Qb) ^ (M + 1) ≠ 1 := by rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one
  obtain ⟨e, a, b, d, G'⟩ := link l p hM ht (iqH hM n u 1 0) 1 (by simp) (by simp) (M - 1)
  obtain ⟨X, hX⟩ := conjK₂ hM hp hl h0 one_ne_zero ht hd e a b d
  refine ⟨DworkFamily.rd X, fun g σ z hg hdc hgz => ?_⟩
  obtain ⟨a', z', D⟩ := g0_of p hdc hg
  obtain rfl : z' = z := kcH_injective (mul_right_cancel₀ tt_ne (D.gt.symm.trans hgz))
  have hz0 := z_ne D.zz
  have hgal : σ ∈ Gal (k0 (M := M) n u 1 0) := mem_k0 (gal_of_om₂ hp D.ia D.om) (map_one σ) (map_zero σ)
  have Eg := (coefficient_action_incl_rank_two l hM n u 1 0 hp).1 σ hgal
  have sd : IsSub (iq hM n u 1 0) (up z'⁻¹) 1 ((fA hM n u 1 0).d z'⁻¹) :=
    substitutionMap_isSubstitution_dwork (iqH hM n u 1 0) (up z'⁻¹) 1 rfl (fun k => by
      by_cases h : k = 0
      · subst h; rw [up_zero, inv_pow, D.zz, inv_one]
      · rw [up_ne _ h, one_pow]) (zero_mul _)
  have Ec := (isSub_iff.1 sd).2.comp Eg
  have s1 : (RingHom.id Qb).comp (σ : Qb →+* Qb) = σ := RingHom.id_comp _
  have s2 : (fun k : Fin (M + 1) => up z'⁻¹ ((1 : Equiv.Perm (Fin (M + 1))) k) * (RingHom.id Qb) 1) = up z'⁻¹ := by
    funext k
    simp
  rw [s1, s2, mul_one] at Ec
  have key := G' g σ z' z'⁻¹ _ (aG hM g) hdc D.zz D.gt (effP_genericFibre_aut_of_data hM D) Ec (by
    change (1 : Qb) * z'⁻¹ = z'⁻¹ * σ 1
    rw [map_one, one_mul, mul_one])
  have e1 := hX _ _ (lin3G₂ hM l j hp hl D (M - 1)).1 key
  change DworkFamily.rd (mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) (pb l (aG hM g) (M - 1))) = _
  rw [e1, cohomology_pullback_comp]
  simp only [DworkFamily.rd, map_mul, map_inv]
  rfl
end DworkFamily.G.DworkGenericSpecialisation
end
end
end
section
set_option linter.unusedSectionVars false
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkEigenspaceBasics
variable {M : ℕ} (hM : 1 ≤ M) {n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l}
variable (hp : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j)
include hp hl h0
theorem integralMonodromy_one_rankTwo : integralMonodromy hM l j n u 1 = 1 := by
  obtain ⟨b, hb⟩ := exists_basis_generic_fibre hM hp hl h0
  unfold integralMonodromy
  rw [mat_eq₂ hM hp hl h0 hb, genericFibre_aut_one, cohomology_pullback_id]
  exact (latticeMatrixMultiplicativity_holds l b b).2.1
theorem rhob_inv_of_inG0 {g : DworkFamily.GK} (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) (hg' : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g⁻¹) :
    residualMonodromy hM l j n u g⁻¹ = (residualMonodromy hM l j n u g)⁻¹ := by
  have e := mul_O₂ hM hp hl h0 hg hg'
  rw [mul_inv_cancel, integralMonodromy_one_rankTwo hM hp hl h0] at e
  refine eq_inv_of_mul_eq_one_right ?_
  change DworkFamily.rd _ * DworkFamily.rd _ = 1
  rw [DworkFamily.rd, DworkFamily.rd, ← map_mul, ← e, map_one]
theorem ratG₂ {g : DworkFamily.GK} (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) (f : ℕ) (hf : l ^ f ≡ 1 [MOD M + 1]) :
    (residualMonodromy hM l j n u g).val.trace ^ (l ^ f) = (residualMonodromy hM l j n u g).val.trace := by
  obtain ⟨σ, a, z, D⟩ := g0_data hg
  obtain ⟨a', e, D'⟩ := g0_inv₂ hp D
  obtain ⟨i1, i2⟩ := aG_inv_of_G0D hM hp D D'
  obtain ⟨b, hb⟩ := exists_basis_generic_fibre hM hp hl h0
  have h7 := reducedTraceCyclotomic_rankTwo eigenProjectorBasicFacts_rankTwo symmetrisedLatticeFree_rankTwo (symmetrisedLatticeAutTrace_of_free eigenProjectorBasicFacts_rankTwo symmetrisedLatticeFree_rankTwo) latticeMatrixMultiplicativity_holds l
    (fun ξ => (W l).pull ((aK hM).h ξ) (M - 1)) (fun b => (W l).pull ((aK hM).p b) (M - 1)) j a a'
    ((W l).pull (aG hM g) (M - 1)) ((W l).pull (aG hM g⁻¹) (M - 1)) b f (sysK₂ hM l hp hl (M - 1)) D.ia e
    (genericFibre_aut_normalises hM l D (M - 1)) (genericFibre_aut_normalises hM l D' (M - 1))
    (by
      have := (W_pull_comp (l := l) (aG hM g) (aG hM g⁻¹) (M - 1)).symm
      rw [i1, W_pull_id] at this
      exact this)
    (by
      have := (W_pull_comp (l := l) (aG hM g⁻¹) (aG hM g) (M - 1)).symm
      rw [i2, W_pull_id] at this
      exact this)
    (fun v hv => pullback_mem_lattice l _ _ v hv) (fun v hv => pullback_mem_lattice l _ _ v hv) hf
  have e1 : (residualMonodromy hM l j n u g).val = (mxB l b (pb l (aG hM g) (M - 1))).val.map (IsLocalRing.residue (Ol l)) := by
    unfold residualMonodromy integralMonodromy
    rw [mat_eq₂ hM hp hl h0 hb]
    rfl
  rw [e1]
  exact h7
theorem polG₂ (h : DworkFamily.GK) (σ : G) (a : ZMod (M + 1)) (ho : DworkFamily.Over h σ) (ia : DworkFamily.MemPowersMod (M + 1) n u a)
    (om : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ (-a)) (hh : h DworkFamily.tt ^ (M + 1) = DworkFamily.tt ^ (M + 1)) :
    ∃ lam : DworkFamily.GK → (kl l)ˣ,
      (∀ g g', DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g' → lam (g * g') = lam g * lam g') ∧
      (∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → lam (h * g * h⁻¹) = lam g) ∧
      (∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) g (σ' : G) (b : ZMod l), (t0 = 0 ∨ t0 ^ (M + 1) ≠ 1) → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g →
        MoretBaillyTheory.DecOn p g Set.univ σ' → DworkFamily.ActsOnRootsOfUnityByPow l σ' b → (lam g : kl l) * ((b.val : ℕ) : kl l) ^ (M + 1 - 2) = 1) ∧
      ∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → (residualMonodromy hM l j n u (h * g * h⁻¹)).val.trace =
        (lam g : kl l) * (residualMonodromy hM l j n u g)⁻¹.val.trace := by
  obtain ⟨i, hi, hai⟩ := id ia
  have haa : a * (u : ZMod (M + 1)) ^ (n - i) = 1 := by
    rw [hai, ← pow_add, Nat.add_sub_cancel' hi.le, ← hp.ord, pow_orderOf_eq_one]
  set a' := (u : ZMod (M + 1)) ^ (n - i)
  obtain ⟨y, hy⟩ : ∃ y : DworkFamily.Kb, h DworkFamily.tt = y * DworkFamily.tt := ⟨h DworkFamily.tt / DworkFamily.tt, (div_mul_cancel₀ _ tt_ne).symm⟩
  have hy1 : y ^ (M + 1) = 1 := by
    rw [hy, mul_pow] at hh
    exact mul_right_cancel₀ (pow_ne_zero _ tt_ne) (hh.trans (one_mul _).symm)
  obtain ⟨zh, hzh, rfl⟩ := root_K (Nat.succ_pos M) hy1
  have HE : GenericAutomorphismData (M := M) h σ (-a) zh := ⟨ho, om, hzh, hy⟩
  have hn1 : (-a) * (-a') = 1 := by rw [neg_mul_neg, haa]
  have HEi := HE.inv hn1
  obtain ⟨g1, g2⟩ := isIso_genericFibre_aut hM HE hn1
  obtain ⟨B, hB, hBi⟩ := pairing_galois_cyclotomic_scaling hM l
  have hsp : UnitarySimilitudeShimura.spectrumMap₂ ((1 : DworkFamily.GK).toRingHom) = 𝟙 _ := specMap_ringHom_id₃
  have hB1 : ∀ (γ : xK hM ⟶ xK hM), IsIso γ → γ ≫ iK hM ≫ ProjSpace.π DworkFamily.Kb M = iK hM ≫ ProjSpace.π DworkFamily.Kb M →
      ∀ x y, B (pb l γ (M - 1) x) (pb l γ (M - 1) y) = B x y := fun γ hi hc x y => by
    have := hBi 1 1 γ (fun _ => rfl) hi (by rw [hc, hsp]; simp) x y
    have c1 : cZ l 1 = 1 := by simp [cZ, show (1 : G).toRingEquiv = 1 from rfl]
    rw [c1] at this
    simpa using this
  have hBD : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ x y, B (pb l ((aK hM).h ξ) (M - 1) x) (pb l ((aK hM).h ξ) (M - 1) y) = B x y :=
    fun ξ hξ x y => by
      have s := isSub_diagonal_action_ring (hK hM) kcH ξ hξ
      exact hB1 _ s.1 s.2.1 x y
  have hBP : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ x y, B (pb l ((aK hM).p b) (M - 1) x) (pb l ((aK hM).p b) (M - 1) y) = B x y :=
    fun b _ x y => by
      have s := isSub_perm_action_ring (hK hM) kcH b
      exact hB1 _ s.1 s.2.1 x y
  have cy1 : cy l 1 = 1 := by simp [cy, show (1 : G).toRingEquiv = 1 from rfl]
  refine ⟨lam l (M - 1), fun g g' hg hg' => ?_, fun g hg => ?_, fun t0 p g σ' b _ hg hd hb => ?_, fun g hg => ?_⟩
  · obtain ⟨s, a₁, z, D⟩ := g0_data hg
    obtain ⟨s', a₂, z', D'⟩ := g0_data hg'
    rw [lam_eq _ (D.e.mul D'.e).ov, lam_eq _ D.ov, lam_eq _ D'.ov, cyclotomic_mod_mul, mul_inv, mul_pow]
  · obtain ⟨s, t, z, D⟩ := g0_data hg
    have GG := (HE.mul D.e).mul HEi
    rw [lam_eq _ GG.ov, lam_eq _ D.ov, cyclotomic_mod_mul, cyclotomic_mod_mul]
    have e : cy l σ * cy l s * cy l σ⁻¹ = cy l s := by
      rw [mul_comm (cy l σ), mul_assoc, ← cyclotomic_mod_mul, mul_inv_cancel, cy1, mul_one]
    rw [e]
  · have ov : DworkFamily.Over g σ' := fun x => hd.2 x (Set.mem_univ x)
    rw [lam_eq _ ov, show M + 1 - 2 = M - 1 by omega, ← cyclotomic_mod_val l hb, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
  · obtain ⟨s, t, z, D⟩ := g0_data hg
    obtain ⟨t', ett, D'⟩ := g0_inv₂ hp D
    obtain ⟨i1, i2⟩ := aG_inv_of_G0D hM hp D D'
    have GG := (HE.mul D.e).mul HEi
    have et : -a * t * -a' = t := by
      have : -a * t * -a' = t * (a * a') := by ring
      rw [this, haa, mul_one]
    rw [et] at GG
    have DD : GenericGroupElementData (M := M) n u (h * g * h⁻¹) _ t _ := ⟨GG.ov, D.ia, GG.om, GG.zz, GG.gt⟩
    have aGc : aG hM (h * g * h⁻¹) = aG hM h ≫ aG hM g ≫ aG hM h⁻¹ := by
      rw [genericFibre_aut_mul hM (HE.mul D.e).d HEi.d, genericFibre_aut_mul hM HE.d D, Category.assoc]
    have pbc : pb l (aG hM (h * g * h⁻¹)) (M - 1) =
        pb l (aG hM h) (M - 1) ∘ₗ pb l (aG hM g) (M - 1) ∘ₗ pb l (aG hM h⁻¹) (M - 1) := by
      rw [aGc, cohomology_pullback_comp, cohomology_pullback_comp]
    have hBG := hBi g s (aG hM g) D.ov ⟨aG hM g⁻¹, i1, i2⟩ (effP_genericFibre_aut_of_data hM D).1
    have L6 := symmetrisedLatticePolarisation_rankTwo eigenProjectorBasicFacts_rankTwo l j B a t t' (pb l (aG hM h) (M - 1)) (pb l (aG hM h⁻¹) (M - 1)) (pb l (aG hM g) (M - 1))
      (pb l (aG hM g⁻¹) (M - 1)) _ (sysK₂ hM l hp hl (M - 1)) hB hBD hBP ia D.ia ett
      ⟨fun b _ => by rw [← cohomology_pullback_comp, ← cohomology_pullback_comp, genericFibre_aut_comm_perm hM HE.d], fun ξ hξ => by rw [← cohomology_pullback_comp, ← cohomology_pullback_comp, genericFibre_aut_comm_diagonal hM HE.d hξ]⟩
      (by rw [← cohomology_pullback_comp, g1]; exact cohomology_pullback_id l _ _) (by rw [← cohomology_pullback_comp, g2]; exact cohomology_pullback_id l _ _)
      (genericFibre_aut_normalises hM l D (M - 1)) (by rw [← cohomology_pullback_comp, i1]; exact cohomology_pullback_id l _ _) (by rw [← cohomology_pullback_comp, i2]; exact cohomology_pullback_id l _ _) hBG
    obtain ⟨-, a1, e1, -, t1⟩ := lin3G₂ hM l j hp hl DD (M - 1)
    obtain ⟨-, a2, e2, -, t2⟩ := lin3G₂ hM l j hp hl D' (M - 1)
    obtain rfl : a1 = t' := left_inv_eq_right_inv ((mul_comm _ _).trans e1) ett
    obtain rfl : t = a2 := left_inv_eq_right_inv ett e2
    obtain ⟨b, hb⟩ := exists_basis_generic_fibre hM hp hl h0
    have T1 := t1 b
    have T2 := t2 b
    rw [pbc] at T1
    rw [← T1, ← T2] at L6
    rw [← pbc] at L6
    set A := (integralMonodromy hM l j n u (h * g * h⁻¹)).val with hA
    set C := (integralMonodromy hM l j n u g⁻¹).val with hC
    have eA : (mxB l b (pb l (aG hM (h * g * h⁻¹)) (M - 1))).val = A := by
      rw [hA]; unfold integralMonodromy; rw [mat_eq₂ hM hp hl h0 hb]
    have eC : (mxB l b (pb l (aG hM g⁻¹) (M - 1))).val = C := by
      rw [hC]; unfold integralMonodromy; rw [mat_eq₂ hM hp hl h0 hb]
    have L7 : algebraMap ℚ_[l] (Ql l) ((cZ l s : ℚ_[l]) ^ (M - 1)) * (A.map (algebraMap (Ol l) (Ql l))).trace =
        (C.map (algebraMap (Ol l) (Ql l))).trace := by
      rw [← eA, ← eC]
      exact L6
    have tA : (A.map (algebraMap (Ol l) (Ql l))).trace = ((A.trace : Ol l) : Ql l) :=
      (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)).toAddMonoidHom A).symm
    have tC : (C.map (algebraMap (Ol l) (Ql l))).trace = ((C.trace : Ol l) : Ql l) :=
      (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)).toAddMonoidHom C).symm
    rw [tA, tC] at L7
    have E : zO l (cZ l s) ^ (M - 1) * A.trace = C.trace := Subtype.ext (by
      rw [← L7]
      simp [coe_padicIntInclusion])
    have R := congrArg (IsLocalRing.residue (Ol l)) E
    rw [map_mul, map_pow] at R
    have rA : (residualMonodromy hM l j n u (h * g * h⁻¹)).val.trace = IsLocalRing.residue (Ol l) A.trace :=
      (AddMonoidHom.map_trace (IsLocalRing.residue (Ol l)).toAddMonoidHom A).symm
    have rC : (residualMonodromy hM l j n u g⁻¹).val.trace = IsLocalRing.residue (Ol l) C.trace :=
      (AddMonoidHom.map_trace (IsLocalRing.residue (Ol l)).toAddMonoidHom C).symm
    have hu : (((cy l s)⁻¹ ^ (M - 1) : (kl l)ˣ) : kl l) * ((cy l s : (kl l)ˣ) : kl l) ^ (M - 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
    have hc : ((cy l s : (kl l)ˣ) : kl l) = IsLocalRing.residue (Ol l) (zO l (cZ l s)) := rfl
    rw [lam_eq _ D.ov, ← rhob_inv_of_inG0 hM hp hl h0 hg (GenericGroupElementData.in0 D'), rC, ← R, ← hc, ← mul_assoc, hu, one_mul, rA]
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
noncomputable section
namespace DworkFamily.G
namespace T
open DworkGenericSpecialisation AutomorphyLiftingStatement CharactersWithLocalConditions
def FiniteDeterminationModEll (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : Prop :=
  DworkFamily.Par₂ (M + 1) n u → ¬ l ∣ M + 1 → T.FermatFibreRankVanishing l hM n u j → ∃ S : Finset DworkFamily.Kb, ∀ g h, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g →
    DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u h → (∀ y ∈ S, g y = h y) → residualMonodromy hM l j n u g = residualMonodromy hM l j n u h
end T
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkFamily.G
open DworkFibreRepresentation DworkPullbackFunctoriality DworkGenericSpecialisation GenericMonodromyContinuity
theorem cong_aux₂ (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) {n u : ℕ} (j : Qb →+* Ql l) (hp : DworkFamily.Par₂ (M + 1) n u)
    (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) {g h : DworkFamily.GK} {σ σ' : G} {a a' : ZMod (M + 1)} {z z' : Qb}
    (d : GenericGroupElementData (M := M) n u g σ a z) (d' : GenericGroupElementData (M := M) n u h σ' a' z')
    (hpull : ∀ x : EtaleCohomologyTheory.TorsionEtaleCohomology l (xK hM) 1 (M - 1), ConstantSheafCohomology.pull (aG hM g) (Zn l 1) (M - 1) x = ConstantSheafCohomology.pull (aG hM h) (Zn l 1) (M - 1) x) :
    residualMonodromy hM l j n u g = residualMonodromy hM l j n u h := by
  obtain ⟨b, hb⟩ := exists_basis_generic_fibre hM hp hl h0
  have e1 : integralMonodromy hM l j n u g = mxB l b (pb l (aG hM g) (M - 1)) := mat_eq₂ hM hp hl h0 hb _
  have e2 : integralMonodromy hM l j n u h = mxB l b (pb l (aG hM h) (M - 1)) := mat_eq₂ hM hp hl h0 hb _
  change DworkFamily.rd (integralMonodromy hM l j n u g) = DworkFamily.rd (integralMonodromy hM l j n u h)
  rw [e1, e2]
  exact reduction_matrix_eq_of_congr_mod_inf l (Lt := Lat l (xK hM) (M - 1)) (Sp := SymmetrisedEigenspace₃ l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) b
    (lin3G₂ hM l j hp hl d (M - 1)).1 (lin3G₂ hM l j hp hl d' (M - 1)).1
    (pullback_sub_mem_smul_lattice l (allFin_K hM l) (aG hM g) (aG hM h) (M - 1) hpull)
theorem finite_determination_mod_ell (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : T.FiniteDeterminationModEll l hM n u j := by
  intro hp hl h0
  classical
  have hfin : Finite (EtaleCohomologyTheory.TorsionEtaleCohomology l (xK hM) 1 (M - 1)) := allFin_K hM l 1 (M - 1)
  choose S hS using dsc hM l algebraic_over_function_field_holds (M - 1)
  refine ⟨(Set.finite_univ (α := EtaleCohomologyTheory.TorsionEtaleCohomology l (xK hM) 1 (M - 1))).toFinset.biUnion S, fun g h hg hh hy => ?_⟩
  obtain ⟨σ, a, z, ho, ia, om, hz, ht⟩ := hg
  obtain ⟨σ', a', z', ho', ia', om', hz', ht'⟩ := hh
  exact cong_aux₂ l hM j hp hl h0 (σ := σ) (σ' := σ') (a := a) (a' := a') (z := z) (z' := z') ⟨ho, ia, om, hz, ht⟩
    ⟨ho', ia', om', hz', ht'⟩ fun x => hS x g h z z' hz hz' ht ht'
    (fun y m => hy y (Finset.mem_biUnion.2 ⟨x, by simp, m⟩))
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.G
namespace T
open DworkFibreRepresentation
end T
open DworkGenericSpecialisation in
theorem gen₂ (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) (hp : DworkFamily.Par₂ (M + 1) n u)
    (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) : T.GenericFibreFields l hM n u j := by
  refine ⟨residualMonodromy hM l j n u, fun g h hg hh => ?_, finite_determination_mod_ell l hM n u j hp hl h0, fun g hg f hf => ratG₂ hM hp hl h0 hg f hf,
    fun t0 p a b => specG₂ hM hp hl h0 t0 p a b, fun p => spec0G₂ hM hp hl h0 p,
    fun h σ a ho ia om hh => polG₂ hM hp hl h0 h σ a ho ia om hh⟩
  change DworkFamily.rd _ = DworkFamily.rd _ * DworkFamily.rd _
  rw [mul_O₂ hM hp hl h0 hg hh, DworkFamily.rd, DworkFamily.rd, DworkFamily.rd, map_mul]
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace DworkFamily.G
theorem fam₂ : DworkFamily.DworkFamilyNonempty := by
  intro l _ j
  refine ⟨FermatDiagonalActionJacobiCount.J0 l j, fun N n u hP hl => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hP.three; omega⟩
  have hM : 1 ≤ M := by have := hP.three; omega
  have hF : T.FermatEigenspaceRanks l j := fermat_hypersurface_eigenspaces l j
  have hJ : T.JacobiCharacterOnEigenlines l j (FermatDiagonalActionJacobiCount.J0 l j) := jacobi_character_on_eigenlines l j
  have hD := FibreFields.dwork_family_rank_smooth_fibres hM j hP hl hF
  obtain ⟨rhob, hmul, hcont, hrat, hspec, hspec0, polarization_condition⟩ := gen₂ l hM n u j hP hl (FibreFields.dwork_family_rank_fermat_fibre hM j hP hl hF)
  exact ⟨⟨DworkFibreRepresentation.R l hM n u j, DworkFibreRepresentation.V0 l hM n u j, rhob,
    FibreFields.rep₂ hM j hP hl hD, FibreFields.unr₂ hM j hP hl hD, FibreFields.frob₂ hM j hP hl hD,
    FibreFields.cris₂ hM j hP hl hD, FibreFields.pol₂ hM j hP hl hD, FibreFields.ratR₂ hM j hP hl hD,
    FibreFields.fermat_fibre_of_jacobi_character hM j hP hl hD hF (FermatDiagonalActionJacobiCount.J0 l j) hJ, FibreFields.dwork_fibre_scaling hM j hP hl hD,
    FibreFields.v0mul₂ hM j hP hl hD, FibreFields.fermat_fibre_action_rep hM j hP hl hD, FibreFields.fermat_fibre_action_compat hM j hP hl hD,
    FibreFields.fermat_fibre_action_root_of_unity hM j hP hl hD hF, hmul, hcont, hrat, hspec, hspec0, polarization_condition⟩⟩
end DworkFamily.G
end
end
