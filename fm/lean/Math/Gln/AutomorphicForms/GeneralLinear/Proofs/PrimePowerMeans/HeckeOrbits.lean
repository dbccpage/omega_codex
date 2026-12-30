import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.HeckeLinearity
import Gln.AutomorphicForms.GeneralLinear.SymmetricFunctions.Statement

open NumberField IsDedekindDomain RamanujanSelberg Polynomial Filter Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerHeckeOrbits
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.PrimePowerMeans

theorem orb_fin (hc : SymmetricFunctions.St_cos) (k : Type) [Field k] [NumberField k] (v : Pl k) (n i : ℕ) (ϖ : (v.adicCompletion k)ˣ)
    (hϖ : Unif v ϖ) (hi : i ≤ n) : (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n)).Finite := by
  obtain ⟨U, -, hb⟩ := hc k v n i ϖ hϖ hi
  rw [← hb.image_eq]
  refine Set.Finite.image _ (Set.Finite.subset (Set.finite_iUnion fun I => ((U I).finite_toSet.image (Prod.mk I))) ?_)
  rintro ⟨I, u⟩ ⟨-, hu⟩
  exact Set.mem_iUnion.2 ⟨I, u, hu, rfl⟩

theorem main : SymmetricFunctions.St_cos → HeckeOperatorLinearity := by
  intro hc F _ _ v n i ϖ hϖ hi
  have hf := orb_fin hc F v n i ϖ hϖ hi
  constructor
  · intro φ ψ
    funext g
    simp only [hecke, Pi.add_apply]
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf,
      finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_add_distrib]
  · intro c φ
    funext g
    simp only [hecke, Pi.smul_apply, smul_eq_mul]
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.mul_sum]

end GeneralLinearForms.Proofs₂.PrimePowerHeckeOrbits
