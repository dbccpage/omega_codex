import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.SimplePointComponents
import Gln.ArtinConjecture.GaloisFields.Families.LimitPoints.UltrafilterLimitHom
import Gln.ArtinConjecture.GaloisFields.Families.LimitPoints.IntegralValues
import Gln.ArtinConjecture.GaloisFields.Families.LimitPoints.CharpolyRoots
set_option autoImplicit false
open Filter Topology Polynomial
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.LimitPointExistence
open DworkFamily.St (Ql)

theorem ArtinGalois.Fam.limitEigensystemImplication_holds : ArtinGalois.Fam.LimitEigensystemImplication := by
  unfold ArtinGalois.Fam.LimitEigensystemImplication
  intro _ _
  unfold ArtinGalois.Fam.SimplePointLimitEigensystem
  intro B D c H C hC χ f hμ hev
  obtain ⟨Nμ, hNμ, hμN⟩ := pow_of_finOrder χ.μ hμ
  obtain ⟨Nδ, hNδ, hδN⟩ := pow_of_finOrder χ.δ χ.fδ
  have hN : 0 < Nμ * Nδ := Nat.mul_pos hNμ hNδ
  have hμ' : ∀ g, ((χ.μ g : (Ql B.p)ˣ) : Ql B.p) ^ (Nμ * Nδ) = 1 := fun g => by
    rw [pow_mul, hμN, one_pow]
  have hδ' : ∀ g, ((χ.δ g : (Ql B.p)ˣ) : Ql B.p) ^ (Nμ * Nδ) = 1 := fun g => by
    rw [mul_comm, pow_mul, hδN, one_pow]
  obtain ⟨R, hR⟩ := hC.rankBounded
  have hlim : ∀ t : bT D c, ∃ a, Tendsto (fun n => f n (t n)) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 a) := by
    intro t
    refine tendsto_root (compact_Oof (CyclotomicCoefficientField c (Nμ * Nδ))) (fun z hz => ((mem_Oof _ z).1 hz).2) (Subring.zero_mem _)
      (R D.β) (hyperfilter ℕ) (hev.mono fun n hn => ?_)
    obtain ⟨h1, h2⟩ := hn
    refine ⟨(C.opT n (t n) D.β).charpoly.map ((f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))),
      (Matrix.charpoly_monic _).map _, ?_, fun i => ?_, ?_⟩
    · have := ((f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))).domain_nontrivial
      refine (natDegree_map_le).trans ?_
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact hR n D.β
    · rw [coeff_map]
      exact levelEvaluation_mem_cyclotomicIntegers hN hμ' hδ' _ h1 _
    · exact isRoot_charpoly_of_occurs (f n) C D.β (by exact h2) t
  obtain ⟨y, hy⟩ := exists_lim_hom (A := fun n => AbstractLevelHeckeAlgebra D c n) (hyperfilter ℕ) f fun t => hlim t
  exact ⟨y, hy⟩
