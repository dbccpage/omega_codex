import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.Fibres
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.GenericFibre
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FermatPointLifting
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SpecialisationWithLattices
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DworkFamily.DworkGeometryAllRanks

theorem fam : DworkFamily.DworkFamilyExistsAnyRank := by
  intro l _ j
  refine ⟨FermatCohomologyPairing.J0 l j, fun N n u hP hl => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hP.three; omega⟩
  have hM : 1 ≤ M := by have := hP.three; omega
  have hF : T.FermatEigenspaceRanks₂ l j := fermat_hypersurface_eigenspaces_allRanks l j
  have hJ : T.JacobiCharacterOnEigenlines l j (FermatCohomologyPairing.J0 l j) := jacobi_character_on_eigenlines l j
  have hD := DworkFibreProperties.dwork_rank_smooth_fibres hM j hP hl hF
  obtain ⟨rhob, hmul, hcont, hrat, hspec, hspec0, polarization_condition⟩ := gen l hM n u j hP hl (DworkFibreProperties.dwork_rank_fermat_fibre hM j hP hl hF)
  exact ⟨⟨SymmetrisedCharLattice.R l hM n u j, SymmetrisedCharLattice.V0 l hM n u j, rhob,
    DworkFibreProperties.rep hM j hP hl hD, DworkFibreProperties.unr hM j hP hl hD, DworkFibreProperties.frob hM j hP hl hD,
    DworkFibreProperties.cris hM j hP hl hD, DworkFibreProperties.pol hM j hP hl hD, DworkFibreProperties.dworkFibreRational_holds₂ hM j hP hl hD,
    DworkFibreProperties.fer hM j hP hl hD hF (FermatCohomologyPairing.J0 l j) hJ, DworkFibreProperties.scale₃ hM j hP hl hD,
    DworkFibreProperties.dworkZeroFibreMultiplicative_holds₂ hM j hP hl hD, DworkFibreProperties.v0R hM j hP hl hD, DworkFibreProperties.v0c hM j hP hl hD,
    DworkFibreProperties.v0z hM j hP hl hD hF, hmul, hcont, hrat, hspec, hspec0, polarization_condition⟩⟩

end DworkFamily.DworkGeometryAllRanks

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre

namespace ExplicitDworkFamily

theorem fam_explicit (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) {M : ℕ} (hM : 1 ≤ M) {n u : ℕ}
    (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) :
    ∃ F : DworkFamily.Fam (M + 1) n u l j (FermatCohomologyPairing.J0 l j), F.rhob = residualMonodromy₂ hM l j n u := by
  have hF : T.FermatEigenspaceRanks₂ l j := fermat_hypersurface_eigenspaces_allRanks l j
  have hJ : T.JacobiCharacterOnEigenlines l j (FermatCohomologyPairing.J0 l j) := jacobi_character_on_eigenlines l j
  have hD := DworkFibreProperties.dwork_rank_smooth_fibres hM j hP hl hF
  have h0 := DworkFibreProperties.dwork_rank_fermat_fibre hM j hP hl hF
  have hmul : ∀ g h, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u h →
      residualMonodromy₂ hM l j n u (g * h) = residualMonodromy₂ hM l j n u g * residualMonodromy₂ hM l j n u h := fun g h hg hh => by
    change DworkFamily.rd _ = DworkFamily.rd _ * DworkFamily.rd _
    rw [mul_O hM hP hl h0 hg hh, DworkFamily.rd, DworkFamily.rd, DworkFamily.rd, map_mul]
  exact ⟨⟨SymmetrisedCharLattice.R l hM n u j, SymmetrisedCharLattice.V0 l hM n u j, residualMonodromy₂ hM l j n u,
    DworkFibreProperties.rep hM j hP hl hD, DworkFibreProperties.unr hM j hP hl hD, DworkFibreProperties.frob hM j hP hl hD,
    DworkFibreProperties.cris hM j hP hl hD, DworkFibreProperties.pol hM j hP hl hD, DworkFibreProperties.dworkFibreRational_holds₂ hM j hP hl hD,
    DworkFibreProperties.fer hM j hP hl hD hF (FermatCohomologyPairing.J0 l j) hJ, DworkFibreProperties.scale₃ hM j hP hl hD,
    DworkFibreProperties.dworkZeroFibreMultiplicative_holds₂ hM j hP hl hD, DworkFibreProperties.v0R hM j hP hl hD, DworkFibreProperties.v0c hM j hP hl hD,
    DworkFibreProperties.v0z hM j hP hl hD hF, hmul, residual_monodromy_continuous l hM n u j hP hl h0,
    fun g hg f hf => trace_residualMonodromy_pow_eq₂ hM hP hl h0 hg f hf, fun t0 p a b => residualMonodromy_specialisation_conj hM hP hl h0 t0 p a b,
    fun p => spec0G hM hP hl h0 p, fun h σ a ho ia om hh => trace_residualMonodromy_conj_polarised hM hP hl h0 h σ a ho ia om hh⟩, rfl⟩

theorem map_sq {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S) (B : Matrix (Fin n) (Fin n) R) :
    ((B - 1) ^ 2).map f = (B.map f - 1) ^ 2 := by
  have := map_pow f.mapMatrix (B - 1) 2
  rw [map_sub, map_one] at this
  exact this

theorem rd_sub_one_sq_eq_zero {l n : ℕ} [Fact l.Prime] (A : GL (Fin n) (Ol l)) (h : ((DworkFamily.gn A).val - 1) ^ 2 = 0) :
    ((DworkFamily.rd A).val - 1) ^ 2 = 0 := by
  have hinj : Function.Injective (algebraMap (Ol l) (Ql l)) := Subtype.val_injective
  have hO : (A.val - 1) ^ 2 = 0 := by
    apply Matrix.map_injective hinj
    change ((A.val - 1) ^ 2).map (algebraMap (Ol l) (Ql l)) = (0 : Matrix (Fin n) (Fin n) (Ol l)).map _
    rw [map_sq, Matrix.map_zero _ (map_zero _)]
    exact h
  have := map_sq (IsLocalRing.residue (Ol l)) A.val
  rw [hO, Matrix.map_zero _ (map_zero _)] at this
  exact this.symm

end ExplicitDworkFamily

theorem dworkFamily_picardLefschetz_of_ell_adic : FamilyPicardLefschetzOfEllAdic := fun hR hQ l _ j => by
  refine ⟨FermatCohomologyPairing.J0 l j, fun N n u hP hl => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hP.three; omega⟩
  have hM : 1 ≤ M := by have := hP.three; omega
  obtain ⟨F, hF⟩ := ExplicitDworkFamily.fam_explicit l j hM hP hl
  refine ⟨F, fun t0 p g h1 h2 h3 => ?_⟩
  rw [hF]
  exact (hR l n _).trans (hQ l j M hM n u hP hl (DworkFibreProperties.dwork_rank_fermat_fibre hM j hP hl (fermat_hypersurface_eigenspaces_allRanks l j)) t0 p g h1 h2 h3)

theorem dworkFamily_unipotent_of_picardLefschetz : UnipotentFamilyOfPicardLefschetz := fun hR hQ l _ j => by
  refine ⟨FermatCohomologyPairing.J0 l j, fun N n u hP hl => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hP.three; omega⟩
  have hM : 1 ≤ M := by have := hP.three; omega
  obtain ⟨F, hF⟩ := ExplicitDworkFamily.fam_explicit l j hM hP hl
  refine ⟨F, fun t0 p g h1 h2 h3 => ?_⟩
  rw [hF]
  obtain ⟨a, b⟩ := hQ l j M hM n u hP hl (DworkFibreProperties.dwork_rank_fermat_fibre hM j hP hl (fermat_hypersurface_eigenspaces_allRanks l j)) t0 p g h1 h2 h3
  exact ⟨(hR l n _).trans a, ExplicitDworkFamily.rd_sub_one_sq_eq_zero _ b⟩

end DworkFamily.DworkPicardLefschetz

end
end
