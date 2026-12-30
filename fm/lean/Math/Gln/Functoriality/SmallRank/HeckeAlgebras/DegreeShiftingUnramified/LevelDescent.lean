import Gln.Functoriality.SmallRank.LinearAlgebra.CommutingMatrices.CommonEigenvectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.SubquotientExistence
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.SmallLevelSystem
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open scoped Matrix Pointwise Classical
open _root_.ArithmeticGroupCohomology (Level PGa PGq rationalToAdelicPGL localToAdelicPGL localToAdelicGL localComponentGL prodSubgroupPGL prodGL)
open DerivedPatching.IwahoriCharacterSystem DerivedPatching.PGLTwoSmallLevel MvPolynomial
open _root_.ArithmeticGroupCohomology.PrimaryPartSmallLevel
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Level PGa PGq localComponentGL coh localToAdelicGL localToAdelicPGL prodGL prodSubgroupPGL rationalToAdelicPGL)
theorem levelCoefficientDescent_of_level_injective (hAct : ArithmeticGroupCohomology.ActMk) (hLG : ArithmeticGroupCohomology.LocGlob) (hLC : ArithmeticGroupCohomology.LocComm) (hSy : ArithmeticGroupCohomology.SiegelSystemExists) (hLD : ArithmeticGroupCohomology.LevDesc)
    (hLI : ArithmeticGroupCohomology.LevInj) (hF : VH.FiniteAndVanishingAboveDim) (hSM : ArithmeticGroupCohomology.SemiMap) : VH.LevelCoefficientDescent := by
  intro l F _ _ S Λ Λ' κ _ _ _ _ _ _ D c I ϖ J J₁ Z Z' e a 𝔪 𝔞 hl hLrg hTm hfin hr hp he hSm hSm₁ hI₁ hJJ h𝔪 hkill j f hf x hx
  obtain ⟨hc, -⟩ := hTm
  have hc' : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (fun y => rr S Λ Λ' (c w y)) := fun w hw => tame_map _ (hc w hw)
  have hJw := hSm.2.1
  have hle := prodSubgroupPGL_le_iwahoriLevelOn hJw
  have hle₁ := prodSubgroupPGL_le_iwahoriLevelOn hSm₁.2.1
  obtain ⟨L, hK, hχ, aZ, hopZ⟩ := Z
  have eL : L = iwahoriLevel hc := system_level_eq_iwahoriLevel ⟨L, hK, hχ, aZ, hopZ⟩ hc
  subst eL
  obtain ⟨L', hK', hχ', aJ0, hopJ0⟩ := Z'
  have eL' : L' = lvJ hc' hle := smallSystem_level_eq (c := fun w y => rr S Λ Λ' (c w y)) ⟨L', hK', hχ', aJ0, hopJ0⟩ hc' hJw hle
  subst eL'
  obtain ⟨r, hr⟩ := hr
  obtain ⟨p, hp⟩ := hp
  have hr' : (l : Λ') ^ r = 0 := by simpa using congrArg (algebraMap Λ Λ') hr
  have hfinΛ : Finite Λ := Finite.of_injective (algebraMap Λ Λ') fun x y h => by rw [← hp x, h, hp y]
  have hx' : x ∈ DerivedPatching.PrimaryPart 𝔪 (coh aZ Λ (rationalToAdelicPGL F) j) := hx
  change f • (show coh aZ Λ (rationalToAdelicPGL F) j from x) = 0
  by_cases hj : 3 * Fintype.card (AutomorphicRepresentationsGL.CP F) < j
  · have := (hF l F S (MvPolynomial I S) (iwahoriLevel hc) aZ Λ j hl hLrg (isLevel_prodSubgroupPGL_iwahoriLevelOn hSm.1 hJw) hfinΛ
      ⟨r, fun y => by rw [nsmul_eq_mul]; push_cast; rw [hr, zero_mul]⟩).2 hj
    exact Subsingleton.elim _ _
  have hj' : j ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F) := not_lt.1 hj
  obtain ⟨aJ, aw, eJ, hw, hchain⟩ := chain (ϖ := ϖ) hAct hLD hLI hc' hl hr' hle hle₁ hSm hSm₁ hI₁ hJJ (rationalToAdelicPGL F)
  obtain ⟨β, hβ, hβt⟩ := compare hSM (rationalToAdelicPGL F) aZ aw hopZ hw p hp j
  let v : I → Λ' := fun w => rr S Λ Λ' (a w)
  have hpr : (RingHom.ker (eval₂Hom e fun w => e (v w))).IsPrime := RingHom.ker_isPrime _
  let A : Ideal (MvPolynomial I Λ') :=
    ⨅ q : Fin (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1), Module.annihilator (MvPolynomial I Λ') (coh aJ Λ' (rationalToAdelicPGL F) q)
  have hiso : ∀ q, Nonempty (coh aJ0 Λ' (rationalToAdelicPGL F) q ≃ₗ[MvPolynomial I Λ'] coh aJ Λ' (rationalToAdelicPGL F) q) := fun q =>
    (hAct Λ' (PGa F) I (lvJ hc' hle)).2.2.2.2 (MvPolynomial I Λ') _ aJ0 aJ (rationalToAdelicPGL F) Λ' q
      ((hAct Λ' (PGa F) I (lvJ hc' hle)).2.1 aJ0 aJ fun w => by
        have h := hopJ0 w
        rw [hecke_eq_doubleCosetOperator_of_admissible (isDoubleCosetAdmissible_smallLevel hc' hle hJw w.1 (ϖ w) (fin_J hc' hSm w.2 (ϖ w)))] at h
        rw [eJ]; exact h)
  have hsat : ∀ f ∈ 𝔞, MvPolynomial.map (rr S Λ Λ') f ∈
      sat (RingHom.ker (eval₂Hom e fun w => e (v w))) hpr A := by
    intro f hf
    have hq : ∀ q : Fin (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1), ∃ s ∉ RingHom.ker (eval₂Hom e fun w => e (v w)),
        ∀ x : coh aJ Λ' (rationalToAdelicPGL F) q, (s * MvPolynomial.map (rr S Λ Λ') f) • x = 0 := by
      intro q
      have hfq : Finite (coh aJ0 Λ' (rationalToAdelicPGL F) q) :=
        (hF l F Λ' (MvPolynomial I Λ') (lvJ hc' hle) aJ0 Λ' q hl hLrg (isLevel_prodSubgroupPGL hSm.1) hfin
          ⟨r, fun y => by rw [nsmul_eq_mul]; push_cast; rw [hr', zero_mul]⟩).1
      obtain ⟨s, hs, hk⟩ := ex_kill (M := coh aJ0 Λ' (rationalToAdelicPGL F) q) hpr
        (hkill f hf q (Nat.lt_succ_iff.1 q.2))
      obtain ⟨E⟩ := hiso q
      refine ⟨s, hs, fun x => E.symm.injective ?_⟩
      rw [map_smul, hk, map_zero]
    choose s hs hk using hq
    refine ⟨∏ q, s q, fun hm => ?_, (Submodule.mem_iInf _).2 fun q => Module.mem_annihilator.2 fun x => ?_⟩
    · obtain ⟨q, -, hq⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hpr)).1 hm
      exact hs q hq
    · rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ q), mul_comm (s q), mul_assoc, mul_smul, hk, smul_zero]
  have hmap : MvPolynomial.map (rr S Λ Λ') f ∈
      sat (RingHom.ker (eval₂Hom e fun w => e (v w))) hpr (A ^ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1)) := by
    have h1 : Ideal.map (MvPolynomial.map (rr S Λ Λ')) 𝔞 ≤ sat (RingHom.ker (eval₂Hom e fun w => e (v w))) hpr A :=
      Ideal.map_le_iff_le_comap.2 fun f hf => hsat f hf
    have h2 : MvPolynomial.map (rr S Λ Λ') f ∈
        Ideal.map (MvPolynomial.map (rr S Λ Λ')) (𝔞 ^ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1)) := Ideal.mem_map_of_mem _ hf
    rw [Ideal.map_pow] at h2
    exact sat_pow _ _ _ _ (Ideal.pow_right_mono h1 _ h2)
  obtain ⟨s, hs, hsm⟩ := mem_sat.1 hmap
  have hkw := hchain A j (fun i hi t ht x => Module.mem_annihilator.1
      ((Submodule.mem_iInf _).1 ht ⟨i, by omega⟩) x) _ (Ideal.pow_le_pow_right (by omega) hsm)
  have hy : β x ∈ DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom e fun w => e (v w))) (coh aw Λ' (rationalToAdelicPGL F) j) := by
    refine mem_primary_of_generators_pow_smul_eq_zero _ (ker_le e v) fun g hg => ?_
    rcases hg with ⟨c₀, h0, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨n, hn⟩ := he c₀ h0
      exact ⟨n, by rw [← map_pow, hn, map_zero, zero_smul]⟩
    · have hm : (X w - C (a w) : MvPolynomial I S) ∈ 𝔪 := by
        rw [h𝔪, RingHom.mem_ker]; simp
      obtain ⟨n, hn⟩ := mem_primaryPart_iff_pow_smul_eq_zero.1 hx' _ hm
      refine ⟨n, ?_⟩
      have := hβt ((X w - C (a w)) ^ n) x
      rw [hn, map_zero] at this
      rw [map_pow, map_sub, map_X, map_C] at this
      exact this.symm
  have hz : MvPolynomial.map (rr S Λ Λ') f • β x = 0 :=
    eq_zero_of_mem_primary_of_smul_eq_zero (fun s hs => ker_inv e v s hs) hs (Submodule.smul_mem _ _ hy) (by rw [smul_smul]; exact hkw _)
  refine hβ ?_
  rw [hβt, map_zero]
  exact hz
end VH

end
end
end MiddleDegreeVanishing
