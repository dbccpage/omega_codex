import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.ConstantOnCosets

noncomputable section

namespace PadicSections
namespace G

open HE

theorem isMultiplicativeKummerCharacter_mul (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (ka K : Type) [Field ka]
    [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (D : Datum K)
    (hR : DensityEvaluationRootConditions p l D) :
    ∀ io, IsEquivariantConstantEmbedding p D io → ∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, ∀ ga ∈ LevelCompositumField l D m b,
    be ≠ 0 → ga ≠ 0 → ∀ f f' : GK K → Cl K, IsFiniteOrderGaloisCharacter p l D io m b be f → IsFiniteOrderGaloisCharacter p l D io m b ga f' →
      IsFiniteOrderGaloisCharacter p l D io m b (be * ga) (fun g => f g * f' g) := by
  intro io hio m b _ be hbe ga hga _ _ f f' hf hf'
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (Cl K) p := charP_algClosure_of_algebra (ka := ka) p
  haveI : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  obtain ⟨N1, hN1, hf1⟩ := hf.2.1
  obtain ⟨N2, hN2, hf2⟩ := hf'.2.1
  refine ⟨?_, ⟨N1 ⊓ N2, ⟨inf_le_left.trans hN1.1, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro g hg h hh
    simp only
    rw [hf.1 g hg h hh, hf'.1 g hg h hh]
    ring
  · rw [Subgroup.coe_inf]; exact hN1.2.1.inter hN2.2.1
  · intro g hg x hx
    exact Subgroup.mem_inf.mpr ⟨hN1.2.2 g hg x (Subgroup.mem_inf.mp hx).1,
      hN2.2.2 g hg x (Subgroup.mem_inf.mp hx).2⟩
  · intro g hg
    simp only
    rw [hf1 g (Subgroup.mem_inf.mp hg).1, hf2 g (Subgroup.mem_inf.mp hg).2, one_mul]
  · intro g hg
    simp only
    rw [mul_pow, hf.2.2.1 g hg, hf'.2.2.1 g hg, one_mul]
  · intro i hi hFi
    have hfin : ({be, ga} : Set D.Om).Finite := (Set.finite_singleton ga).insert be
    obtain ⟨j, hij, hj⟩ := exists_level_ring_containing_finite hR.2.2.1 hfin i
    have hbj : be ∈ D.R j := hj be (Set.mem_insert _ _)
    have hgj : ga ∈ D.R j := hj ga (Set.mem_insert_of_mem _ rfl)
    have hFj : ∀ z ∈ rootsField D.Om l b, z ∈ D.R j := fun z hz => hR.2.2.1.1 hij (hFi z hz)
    have hA := almostAll_and (hf.2.2.2 j hbj hFj) (almostAll_and (hf'.2.2.2 j hgj hFj)
      (almostAll_and (existsUnique_powerResidue_mem_rootsField p l hp hl hpl ka K hK D hR m b be hbe j hbj hFj)
        (almostAll_and (existsUnique_powerResidue_mem_rootsField p l hp hl hpl ka K hK D hR m b ga hga j hgj hFj)
          (almostAll_evaluationClauseAt p D hR.2.2.1 i))))
    obtain ⟨S, hS, hSu⟩ := hA
    refine ⟨S, hS, fun u hu hb => ?_⟩
    obtain ⟨hu1, hu2, ⟨Gj, hz1⟩, ⟨-, hz2⟩, Gi⟩ := hSu u hu hb
    intro ph hph n hF z hz hze
    obtain ⟨-, z1, ⟨hz1m, hz1e⟩, -⟩ := hz1 ph hph n hF
    obtain ⟨-, z2, ⟨hz2m, hz2e⟩, -⟩ := hz2 ph hph n hF
    have hk := rootsField_mem_constants p D l hp hl hpl b
    have hzz : z1 * z2 = z := by
      apply evaluationClauseAt_ev_injOn Gj _ hFj ((rootsField D.Om l b).mul_mem hz1m hz2m) hz
      rw [(Gj.2.1 z1 (hFj z1 hz1m) z2 (hFj z2 hz2m)).2, hz1e, hz2e, ← mul_pow,
        ← (Gj.2.1 be hbj ga hgj).2, Gi.2.2.2.1 j hij _ hi, Gi.2.2.2.1 j hij _ (hFi z hz), hze]
    simp only
    rw [hu1 ph hph n hF z1 hz1m hz1e, hu2 ph hph n hF z2 hz2m hz2e, ← hzz,
      (hio.2.2.2.1 z1 (hk z1 hz1m) z2 (hk z2 hz2m)).2]

end G
end PadicSections
