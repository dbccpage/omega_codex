import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyRealStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArtinLocalParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.RankTwoParameters
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField Polynomial
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
namespace UnramifiedLocalGlobal
theorem satake_eq_satake_parameter {K : Fld} [NumberField K] {m : ℕ} (hm : 0 < m) (τ : AutomorphicRepresentationsGL.Cusp K (Fin m)) (P : Ideal Zb)
    (hP : P.IsMaximal) (hs : (τ.loc (ptP K inferInstance P hP).v).Sph) :
    AutomorphicTensorProduct.sat (τ.loc (ptP K inferInstance P hP).v) = SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τ) := by
  have I := AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh
  obtain ⟨_, _, _, _, _, _, _, _, _, sp, _⟩ := I.glob K m τ (ptP K inferInstance P hP).v hm
  obtain ⟨⟨α, a, -⟩, -⟩ := sp hs
  rw [AutomorphicTensorProduct.sat_of_hecke a]
  exact ((LocalCoefficients.hecke_recUnramifiedFrobenius_of_supercuspidal LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (ptP K inferInstance P hP) _ _ α
    (LocalCoefficients.locF_holds _ _ τ (ptP K inferInstance P hP).v).1.1 a).2.1).symm
theorem polyOf_roots (M : Multiset ℂ) : (AutomorphicRepresentationsGL.polyOf M).roots = M := by
  unfold AutomorphicRepresentationsGL.polyOf
  exact roots_multiset_prod_X_sub_C M
theorem hp_polyOf {K : Fld} [NumberField K] {m : ℕ} (τ : AutomorphicRepresentationsGL.Cusp K (Fin m)) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphyLifting.E.hp τ e P hP = AutomorphicRepresentationsGL.polyOf ((AutomorphicTensorProduct.sat (τ.loc (PolarisedDeformation.pt K P hP).v)).map
      fun α => (GaloisComparison.qq K P : ℂ) ^ ((e : ℂ) / 2) * α) := by
  unfold AutomorphyLifting.E.hp AutomorphicRepresentationsGL.polyOf
  rw [Multiset.map_map]
  rfl
end UnramifiedLocalGlobal
open UnramifiedLocalGlobal in
theorem unramifiedCompatibilityTotallyReal_holds : UnramifiedCompatibilityTotallyReal := by
  intro l m _ ι K _ _ τ r P hP hm ra d a ss hl hU
  obtain ⟨r', hr', ss', hF⟩ := UnitaryTraceFormula.Top.galoisTotallyRealSelfDual_holds₇ K l ι m τ hm ra d
  have a' : AutomorphyLifting.E.IsAttachedHalfExponent τ ι (AutomorphyLifting.E.hf m) r' := by
    obtain ⟨B, hB⟩ := PolarisedDeformation.ka.sph_AE τ
    refine ⟨hr', insert l B, fun Q hQ ho => ?_⟩
    have s := hB Q hQ fun p hp => ho p (Finset.mem_insert_of_mem hp)
    have hl' : (l : Zb) ∉ Q := ho l (Finset.mem_insert_self _ _) Fact.out
    have hw : (PolarisedDeformation.pt K Q hQ).v ∉ UnitaryTraceFormula.ovP K l := fun hmem => hl' (by
      have : algebraMap (𝓞 K) Zb (l : 𝓞 K) ∈ Q := hmem
      simpa using this)
    obtain ⟨_, s1⟩ := s
    refine ⟨⟨hQ, s1⟩, ?_⟩
    rw [AutomorphyLifting.X.AttachedRepRestriction.hp_HP hm τ hQ (PolarisedDeformation.pt K Q hQ).v rfl _ rfl]
    exact hF _ ⟨Q, hQ, rfl⟩ hw s1
  have iso : Iso (Gal K) (gen r') (gen r) := AutomorphyLifting.X.AttachedRepRestriction.iso_res le_rfl a a.1 ss a' ss'
  have sph := ((LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) m (ptP K inferInstance P hP) τ).2.2.2.2.2.1.2 hU
  have hw : (ptP K inferInstance P hP).v ∉ UnitaryTraceFormula.ovP K l := fun hmem => hl (by
    have : algebraMap (𝓞 K) Zb (l : 𝓞 K) ∈ P := hmem
    simpa using this)
  have fr := hF (ptP K inferInstance P hP).v ⟨P, hP, rfl⟩ hw sph
  have rq' : AutomorphicRepresentationsGL.IsRepQ (ptP K inferInstance P hP).D (gen r') := AutomorphicRepresentationsGL.isRep_genericFibre (hr'.mono inf_le_right)
  have e1 := AutomorphicRepresentationsGL.weilDeligneFacts_holds.iso l m (ptP K inferInstance P hP) ι (gen r') (gen r) hl rq' (iso.mono inf_le_right)
  rw [← e1]
  have un : Unram (ptP K inferInstance P hP).k (ptP K inferInstance P hP).P (gen r') := fun g hg => by
    simp [gen, fr.1 g hg]
  have uW := (AutomorphicRepresentationsGL.weilDeligneFacts_holds.unr l m (ptP K inferInstance P hP) ι (gen r') hl rq').2 un
  obtain ⟨φ, hφ⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_frob (ptP K inferInstance P hP)
  have c1 := AutomorphicRepresentationsGL.weilDeligneFacts_holds.frob l m (ptP K inferInstance P hP) ι (gen r') hl rq' uW φ hφ
  rw [fr.2 φ hφ, ← AutomorphyLifting.X.AttachedRepRestriction.hp_HP hm τ hP (ptP K inferInstance P hP).v rfl _ rfl, hp_polyOf] at c1
  have sW := (congrArg Polynomial.roots c1).symm
  rw [polyOf_roots, polyOf_roots] at sW
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_ext uW (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_shift _ |>.2 hU) ?_
  rw [sW, AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_shift, ← satake_eq_satake_parameter hm τ P hP sph]
  refine Multiset.map_congr rfl fun α _ => ?_
  rw [mul_comm]
  congr 2
  simp only [AutomorphyLifting.E.hf, Nat.cast_sub hm]
  push_cast
  ring
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField Polynomial
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
open UnramifiedLocalGlobal in
theorem unramifiedCompatibilityCM_holds : UnramifiedCompatibilityCM := by
  intro l m _ ι K _ _ τ r P hP hm rac a ss hl hU
  obtain ⟨r', hr', ss', -, hF⟩ := UnitaryTraceFormula.Top.galW K l ι m τ hm rac
  have a' : AutomorphyLifting.E.IsAttachedHalfExponent τ ι (AutomorphyLifting.E.hf m) r' := by
    obtain ⟨B, hB⟩ := PolarisedDeformation.ka.sph_AE τ
    refine ⟨hr', insert l B, fun Q hQ ho => ?_⟩
    have s := hB Q hQ fun p hp => ho p (Finset.mem_insert_of_mem hp)
    have hl' : (l : Zb) ∉ Q := ho l (Finset.mem_insert_self _ _) Fact.out
    have hw : (PolarisedDeformation.pt K Q hQ).v ∉ UnitaryTraceFormula.ovP K l := fun hmem => hl' (by
      have : algebraMap (𝓞 K) Zb (l : 𝓞 K) ∈ Q := hmem
      simpa using this)
    obtain ⟨_, s1⟩ := s
    refine ⟨⟨hQ, s1⟩, ?_⟩
    rw [AutomorphyLifting.X.AttachedRepRestriction.hp_HP hm τ hQ (PolarisedDeformation.pt K Q hQ).v rfl _ rfl]
    exact hF _ ⟨Q, hQ, rfl⟩ hw s1
  have iso : Iso (Gal K) (gen r') (gen r) := AutomorphyLifting.X.AttachedRepRestriction.iso_res le_rfl a a.1 ss a' ss'
  have sph := ((LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) m (ptP K inferInstance P hP) τ).2.2.2.2.2.1.2 hU
  have hw : (ptP K inferInstance P hP).v ∉ UnitaryTraceFormula.ovP K l := fun hmem => hl (by
    have : algebraMap (𝓞 K) Zb (l : 𝓞 K) ∈ P := hmem
    simpa using this)
  have fr := hF (ptP K inferInstance P hP).v ⟨P, hP, rfl⟩ hw sph
  have rq' : AutomorphicRepresentationsGL.IsRepQ (ptP K inferInstance P hP).D (gen r') := AutomorphicRepresentationsGL.isRep_genericFibre (hr'.mono inf_le_right)
  have e1 := AutomorphicRepresentationsGL.weilDeligneFacts_holds.iso l m (ptP K inferInstance P hP) ι (gen r') (gen r) hl rq' (iso.mono inf_le_right)
  rw [← e1]
  have un : Unram (ptP K inferInstance P hP).k (ptP K inferInstance P hP).P (gen r') := fun g hg => by
    simp [gen, fr.1 g hg]
  have uW := (AutomorphicRepresentationsGL.weilDeligneFacts_holds.unr l m (ptP K inferInstance P hP) ι (gen r') hl rq').2 un
  obtain ⟨φ, hφ⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_frob (ptP K inferInstance P hP)
  have c1 := AutomorphicRepresentationsGL.weilDeligneFacts_holds.frob l m (ptP K inferInstance P hP) ι (gen r') hl rq' uW φ hφ
  rw [fr.2 φ hφ, ← AutomorphyLifting.X.AttachedRepRestriction.hp_HP hm τ hP (ptP K inferInstance P hP).v rfl _ rfl, hp_polyOf] at c1
  have sW := (congrArg Polynomial.roots c1).symm
  rw [polyOf_roots, polyOf_roots] at sW
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_ext uW (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_shift _ |>.2 hU) ?_
  rw [sW, AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_shift, ← satake_eq_satake_parameter hm τ P hP sph]
  refine Multiset.map_congr rfl fun α _ => ?_
  rw [mul_comm]
  congr 2
  simp only [AutomorphyLifting.E.hf, Nat.cast_sub hm]
  push_cast
  ring
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
