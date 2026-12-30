import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.LinearDataChebotarev
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.KernelIndex
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.Coboundary
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.UnramifiedQuadratic
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.PowerNonResidue
import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.CocycleKernel
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.CyclotomicSquareRoots
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep

set_option autoImplicit false
open scoped NumberField Pointwise
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_i6lin

variable {d1 : I1}

lemma exists_neg (d2 : I2 d1) : ∃ s ∈ Gal d2.kp, d2.ω s = -1 := by
  have hd := d2.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨hq1, hq2, hl1, hl2⟩ := d2.prime
  obtain ⟨P1, hP1, h1⟩ := ArtinGaloisProofs.b1_b21.exists_max_over d2.l1 hl1
  obtain ⟨P2, hP2, h2⟩ := ArtinGaloisProofs.b1_b21.exists_max_over d2.l2 hl2
  have := hP1.isPrime
  have := hP2.isPrime
  have m1 := ArtinGaloisProofs.DihedralFieldConstruction.l1_mod d2
  have m2 := ArtinGaloisProofs.DihedralFieldConstruction.l2_mod d2
  have n21 : ((d2.l2 : ℕ) : Zb) ∉ P1 := fun h =>
    hd.2.2.1 (CharactersWithLocalConditions.prime_unique (Ideal.IsMaximal.ne_top hP1) hl1 hl2 h1 h)
  have n12 : ((d2.l1 : ℕ) : Zb) ∉ P2 := fun h =>
    hd.2.2.1 (CharactersWithLocalConditions.prime_unique (Ideal.IsMaximal.ne_top hP2) hl1 hl2 h h2)
  have hqq : (d2.q1 * d2.q2) % 4 = 1 := by
    refine ArtinGaloisProofs.DihedralFieldConstruction.mod4 (n := d2.S.prod id) ?_
    push_cast; rw [d2.cong.1, d2.cong.2.1]; norm_num
  have nq : ∀ (P : Ideal Zb) (l : ℕ), P.IsPrime → l.Prime → (l : Zb) ∈ P → l ≠ d2.q1 → l ≠ d2.q2 →
      ((d2.q1 * d2.q2 : ℕ) : Zb) ∉ P := by
    intro P l hP hl hlP e1 e2 h
    push_cast at h
    rcases hP.mem_or_mem h with h | h
    · exact e1 (CharactersWithLocalConditions.prime_unique hP.ne_top hl hq1 hlP h)
    · exact e2 (CharactersWithLocalConditions.prime_unique hP.ne_top hl hq2 hlP h)
  obtain ⟨g1, hg1, e1⟩ := ArtinGaloisProofs.b1_i9onto.exists_inertia_map_sqrt_ne hl1 (a := (d2.l1 : ℤ)) (Or.inl rfl) (by omega) hP1 h1
  obtain ⟨g2, hg2, e2⟩ := ArtinGaloisProofs.b1_i9onto.exists_inertia_map_sqrt_ne hl2 (a := (d2.l2 : ℤ)) (Or.inl rfl) (by omega) hP2 h2
  simp only [Int.cast_natCast] at e1 e2
  have f1 : g1 (ArtinGalois.Data.sq (d2.l1 : ℚ)) = -ArtinGalois.Data.sq (d2.l1 : ℚ) :=
    (ArtinGaloisProofs.DihedralFieldConstruction.g_sq _ g1).resolve_left e1
  have f2 : g2 (ArtinGalois.Data.sq (d2.l2 : ℚ)) = -ArtinGalois.Data.sq (d2.l2 : ℚ) :=
    (ArtinGaloisProofs.DihedralFieldConstruction.g_sq _ g2).resolve_left e2
  have x1 : g2 (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) := ArtinGaloisProofs.DihedralFieldConstruction.fix_sq m1 n12 hg2
  have x2 : g1 (ArtinGalois.Data.sq (d2.l2 : ℚ)) = ArtinGalois.Data.sq (d2.l2 : ℚ) := ArtinGaloisProofs.DihedralFieldConstruction.fix_sq m2 n21 hg1
  have y1 := ArtinGaloisProofs.DihedralFieldConstruction.fix_sq hqq (nq P1 d2.l1 inferInstance hl1 h1 (Ne.symm hd.1.2.1) (Ne.symm hd.2.1.1)) hg1
  have y2 := ArtinGaloisProofs.DihedralFieldConstruction.fix_sq hqq (nq P2 d2.l2 inferInstance hl2 h2 (Ne.symm hd.1.2.2) (Ne.symm hd.2.1.2)) hg2
  have eq : ((d2.q1 : ℚ) * d2.q2) = ((d2.q1 * d2.q2 : ℕ) : ℚ) := by push_cast; ring
  have s1 : (g1 * g2) (ArtinGalois.Data.sq (d2.l1 : ℚ)) = -ArtinGalois.Data.sq (d2.l1 : ℚ) := by
    rw [AlgEquiv.mul_apply, x1, f1]
  have s2 : (g1 * g2) (ArtinGalois.Data.sq (d2.l2 : ℚ)) = -ArtinGalois.Data.sq (d2.l2 : ℚ) := by
    rw [AlgEquiv.mul_apply, f2, map_neg, x2]
  refine ⟨g1 * g2, ?_, ?_⟩
  · show g1 * g2 ∈ CharactersWithLocalConditions.Gal (sqrtF ((d2.q1 : ℚ) * d2.q2) ⊔ sqrtF ((d2.l1 : ℚ) * d2.l2))
    rw [CharactersWithLocalConditions.Gal_sup, Subgroup.mem_inf, ArtinGaloisProofs.DihedralFieldConstruction.mem_Gal_sqrt, ArtinGaloisProofs.DihedralFieldConstruction.mem_Gal_sqrt, eq]
    refine ⟨by rw [AlgEquiv.mul_apply, y2, y1], ?_⟩
    rcases ArtinGaloisProofs.DihedralFieldConstruction.sq_prod (d2.l1 : ℚ) (d2.l2 : ℚ) with h | h <;> rw [h]
    · rw [map_mul, s1, s2]; ring
    · rw [map_neg, map_mul, s1, s2]; ring
  · exact (ArtinGaloisProofs.DihedralFieldConstruction.quad_eq_neg (ArtinGaloisProofs.DihedralFieldConstruction.l1_ne0 d2)).2 s1

end ArtinGaloisProofs.b1_i6lin
