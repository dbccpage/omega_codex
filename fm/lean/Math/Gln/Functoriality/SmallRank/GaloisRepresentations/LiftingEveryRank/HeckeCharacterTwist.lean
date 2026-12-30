import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.SumOfTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
namespace HalfExponentBaseChange
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n : ℕ}

lemma c1_mul {H : Subgroup G} {θ : G → (Ol l)ˣ} (c : IsRep H (c1 θ)) {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    ((θ (x * y) : Ol l) : Ql l) = ((θ x : Ol l) : Ql l) * ((θ y : Ol l) : Ql l) := by
  have := congrArg (fun M : GL (Fin 1) (Ql l) => M.val 0 0) (c.1.gen x hx y hy)
  simpa [quotientKrullDim.c1_val, Units.val_mul, Matrix.mul_apply] using this

lemma isRep_twist_character {H : Subgroup G} {R : Rep n (Ol l)} {θ : G → (Ol l)ˣ} (r : IsRep H R) (c : IsRep H (c1 θ)) :
    IsRep H (TensorProductLifting.tw R θ) := by
  refine ⟨fun x hx y hy => gen_inj ?_, ?_⟩
  · have : gen (TensorProductLifting.tw R θ) (x * y) = gen (TensorProductLifting.tw R θ) x * gen (TensorProductLifting.tw R θ) y := Units.ext (by
      rw [Units.val_mul, hu.gen_tw_val, hu.gen_tw_val, hu.gen_tw_val, c1_mul c hx hy, r.1.gen x hx y hy,
        Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul])
    exact this.trans (map_mul (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))) _ _).symm
  · have c0 : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) H := by
      have := (continuous_id.matrix_elem 0 0).comp_continuousOn c.2
      refine this.congr fun g _ => ?_
      exact (quotientKrullDim.c1_val θ g).symm
    simp only [hu.gen_tw_val]
    exact c0.smul r.2

theorem att_twist_heckeCharacter (gl : BaseChangeAndInduction.Glob) (hn : 0 < n) {π : Cusp K (Fin n)} {η : AutomorphicRepresentationsGL.Hecke K} {ι : Ql l ≃+* ℂ} {e e' : ℤ}
    {R : Rep n (Ol l)} {θ : G → (Ol l)ˣ} (h : IsAttachedHalfExponent π ι e R) (hc : IsAttachedHalfExponent η.cusp ι e' (c1 θ)) :
    IsAttachedHalfExponent (π.tw η) ι (e + e') (TensorProductLifting.tw R θ) := by
  obtain ⟨r, -, f⟩ := isAttachedHalfExponent_iff.1 h
  obtain ⟨rc, -, fc⟩ := isAttachedHalfExponent_iff.1 hc
  have rT := isRep_twist_character r rc
  have un : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => Unram K P (gen (TensorProductLifting.tw R θ)) := (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and f fc).mono fun P hP H g hg => by
    obtain ⟨a1, a2⟩ := H
    have t1 := a1.1 g hg
    have t2 := a2.1 g hg
    have c0 : ((θ g : Ol l) : Ql l) = 1 := by
      have := congrArg (fun x : GL (Fin 1) (Ql l) => x.val 0 0) t2
      simpa [quotientKrullDim.c1_val] using this
    refine Units.ext ?_
    rw [hu.gen_tw_val, c0, one_smul, t1]
  obtain ⟨t, ft, -⟩ := AutomorphicRepresentationsGL.exists_fr WeilDeligneTheory.weil inferInstance ι (AutomorphicRepresentationsGL.isRep_genericFibre rT).1 un
  refine isAttachedHalfExponent_iff.2 ⟨rT, ka.sph_AE _, ?_⟩
  refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rT) ft).2.1 _ ?_
  refine (((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and ft f).and fc).and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (hv.sat_tens gl {AutomorphicTensorProduct.cf π hn} η))).mono fun P hP' H => ?_
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := H
  have hP := hP'
  have := hP
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  have a4 : AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf (π.tw η) hn} (pt K P hP).v =
      AutomorphicTensorProduct.tens (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π hn} (pt K P hP).v) (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf η.cusp one_pos} (pt K P hP).v) := a4 hP
  have key : ∀ v : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf (π.tw η) hn} v =
      AutomorphicTensorProduct.tens (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π hn} v) (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf η.cusp one_pos} v) →
      AutomorphicTensorProduct.sat ((π.tw η).loc v) = AutomorphicTensorProduct.tens (AutomorphicTensorProduct.sat (π.loc v)) (AutomorphicTensorProduct.sat (η.cusp.loc v)) := fun v h => by
    rwa [ka.satake_isobaric_singleton, ka.satake_isobaric_singleton, ka.satake_isobaric_singleton] at h
  have a5 : AutomorphicTensorProduct.sat ((π.tw η).loc (pt K P hP).v) =
      AutomorphicTensorProduct.tens (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)) (AutomorphicTensorProduct.sat (η.cusp.loc (pt K P hP).v)) := key _ a4
  have e1 : tF (π.tw η) (e + e') P = AutomorphicTensorProduct.tens (tF π e P) (tF η.cusp e' P) := by
    rw [tF, tF, tF, dif_pos hP, dif_pos hP, dif_pos hP, ka.tens_map, a5, sq_add K hP]
  refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
  have hφ' := inv_mem hφ.1
  have t1 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a1.2 φ hφ) m
  have t2 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a2.2 φ hφ) m
  have t3 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a3.2 φ hφ) m
  rw [← Units.val_pow_eq_pow_val, ← (AutomorphicRepresentationsGL.isRep_genericFibre rT).1.pow hφ', hu.gen_tw_val, Matrix.trace_smul, smul_eq_mul, map_mul] at t1
  rw [← Units.val_pow_eq_pow_val, ← (AutomorphicRepresentationsGL.isRep_genericFibre r).1.pow hφ'] at t2
  rw [← Units.val_pow_eq_pow_val, ← (AutomorphicRepresentationsGL.isRep_genericFibre rc).1.pow hφ', Matrix.trace_fin_one, quotientKrullDim.c1_val] at t3
  rw [e1, ka.psum_tens, ← t1, t2, t3]
  exact mul_comm _ _

end HalfExponentBaseChange
end AutomorphyLifting.E
