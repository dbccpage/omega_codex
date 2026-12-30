import Gln.AnabelianGeometry.Foundations.Combinatorics.Necklaces.PeriodicWords
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.AugmentationDecomposition
noncomputable section
open Classical
namespace PadicSections.G
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.NecklaceSums PadicSections.G.AugmentationDecomposition
theorem necklaceCongruence_holds : PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius.UnramifiedGroupAlgebraFact := by
  intro l _ O _ _ si hU Γ _ j u
  let R := MonoidAlgebra O Γ
  let ψ : O × Γ →* R := { toFun := fun y => MonoidAlgebra.single y.2 y.1, map_one' := rfl, map_mul' := fun a b => by simp [R, MonoidAlgebra.single_mul_single] }
  let x : u.coeff.support → O × Γ := fun i => (u.coeff i, i)
  have hu : u = ∑ i, ψ (x i) := by
    have := MonoidAlgebra.sum_coeff_single u
    rw [Finsupp.sum, ← Finset.sum_coe_sort] at this
    exact this.symm
  let q := (CommutatorSubmodule O R).mkQ
  let Φ : R →+ R := AddMonoidHom.mk' (MonoidAlgebraFrobeniusPower O si l) (groupRingFrobenius_add si l)
  have hc : ∀ a b, q (ψ (a * b)) = q (ψ (b * a)) := fun a b => by
    rw [map_mul ψ, map_mul ψ]; exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨_, _, rfl⟩)
  have hs : ∀ (c : O) g, q (ψ (c, g)) = c • q (ψ (1, g)) := fun c g => by
    rw [← map_smul]; congr 1; simp [ψ, R]
  obtain ⟨a, -, ha⟩ := necklace_sum_congr_pow l ⊤ x (fun y => q (ψ y)) hc (fun _ => trivial) j
  obtain ⟨b, hb⟩ := necklace_sum_pow_smul l x j (fun y => (y.1 ^ l - si y.1) • q (ψ (1, y.2 ^ l))) 1 (fun a b => by
    have := tr_pow l (fun y => q (ψ y)) hc (1, a.2) (1, b.2)
    simp only [Prod.mk_mul_mk, Prod.pow_mk, mul_one, one_pow] at this
    simp only [Prod.fst_mul, Prod.snd_mul, this, mul_comm a.1]) fun i y => by
      obtain ⟨c, hc⟩ := dvd_sub_pow_of_dvd_sub (dvd_sub_comm.1 (hU.2.2.2.2.2 y.1)) i
      refine ⟨c • q (ψ (1, (y ^ l ^ i).2 ^ l)), ?_⟩
      rw [← Nat.cast_smul_eq_nsmul O, smul_smul, Nat.cast_pow, ← hc, Prod.pow_fst, map_pow, pow_right_comm]
  obtain ⟨c, hc'⟩ := (CommutatorSubmodule O R).mkQ_surjective (b + a)
  refine ⟨c, (Submodule.Quotient.mk_eq_zero _).1 ?_⟩
  change q (u ^ l ^ (j + 1) - Φ (u ^ l ^ j) - (l : O) ^ (j + 1) • c) = 0
  rw [map_sub, map_sub, map_smul, hc', ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, smul_add, ← hb]
  have e1 := expand ψ x (l ^ (j + 1))
  have e2 := expand ψ x (l ^ j)
  rw [← hu] at e1 e2
  rw [e1, e2, map_sum, ha, map_sum, map_sum, add_sub_right_comm, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_congr rfl fun w _ => ?_
  generalize pr x (l ^ j) w = y
  rw [sub_smul, ← hs, ← hs]
  congr 2
  exact groupRingFrobenius_single _ _ _ _
end PadicSections.G
