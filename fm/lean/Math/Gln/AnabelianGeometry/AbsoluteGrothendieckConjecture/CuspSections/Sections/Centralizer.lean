import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.CuspSections₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.TruncatedMagnusSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem padicInt_hom_mul_eq_one_of_eq_one {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (a : ℤ_[p])
    (ha : e (Multiplicative.ofAdd a) = 1) (b : ℤ_[p]) : e (Multiplicative.ofAdd (b * a)) = 1 := by
  have h := CuspGroups₂.padicInt_hom_ext_one p (e.comp (CuspGroups₂.padicMulHom p a)) 1 (he.comp (CuspGroups₂.padicMulHom_cont p a))
    continuous_const (by simp [CuspGroups₂.padicMulHom_apply₂, ha]) (Multiplicative.ofAdd b)
  simpa [CuspGroups₂.padicMulHom_apply₂, mul_comm] using h

theorem sec_cen : CentralityStatement p := by
  intro F _ _ _ _ _ _ g n α β x hP hM
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := SurfaceGroupDouble.dbl_main p F g n α β x hP hM
  obtain ⟨hPD, hSS, hic, -, hrc, hri, -⟩ := hD
  refine ⟨fun z s hz hsz => ?_, fun e he he1 => ?_⟩
  · have hc : i s * i z = i z * i s := by rw [← map_mul, ← map_mul, hsz]
    obtain ⟨c, hzc, hsc⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.commutingMemProcyclic_holds p D _ A B hPD hSS (i s) (i z) hc
    have h1 := CuspGroups₂.grp_map_mem r hrc hsc
    have h2 := CuspGroups₂.grp_map_mem r hrc hzc
    rw [hri] at h1 h2
    exact hz.2 (r c) (CuspGroups₂.grp_le_of_mem h1) h2
  · have hker : ∀ a : ℤ_[p], e (Multiplicative.ofAdd a) = 1 → a = 0 := by
      intro a ha
      by_contra ha0
      have hspec := PadicInt.unitCoeff_spec ha0
      set u := PadicInt.unitCoeff ha0
      have hpk : e (Multiplicative.ofAdd ((p : ℤ_[p]) ^ a.valuation)) = 1 := by
        have := padicInt_hom_mul_eq_one_of_eq_one p e he a ha ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
        rwa [hspec, ← mul_assoc, Units.inv_mul, one_mul] at this
      have hpow : (e (Multiplicative.ofAdd 1)) ^ (p ^ a.valuation) = 1 := by
        rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
        simpa using hpk
      have hpow' : (i (e (Multiplicative.ofAdd 1))) ^ (p ^ a.valuation) = 1 := by
        rw [← map_pow, hpow, map_one]
      have := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.surfaceGroupTorsionFree_holds p D _ A B hPD hSS _ _
        (pow_pos (Nat.Prime.pos (Fact.out)) _) hpow'
      apply he1
      rw [← hri (e _), this, map_one]
    intro a b hab
    have h : e (Multiplicative.ofAdd (Multiplicative.toAdd (a * b⁻¹))) = 1 := by
      rw [ofAdd_toAdd, map_mul, map_inv, hab, mul_inv_cancel]
    have h2 := hker _ h
    rw [toAdd_mul, toAdd_inv] at h2
    have h3 : Multiplicative.toAdd a = Multiplicative.toAdd b := by
      linear_combination h2
    exact Multiplicative.toAdd.injective h3

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.CuspSections₃
