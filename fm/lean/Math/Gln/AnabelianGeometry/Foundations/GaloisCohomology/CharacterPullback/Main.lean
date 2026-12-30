import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.ConstantsEmbedding
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.CompatibleRoots
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.FactorsThroughRestriction
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.PullbackMembership
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.PullbackInjective
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.RestrictionIndex

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData

theorem isConstantsRingBijection_comp {p : ℕ} {C D kk : Type} [Field C] [Field D] [Field kk] {j : Cl C → Cl D}
    (hj : ConstIso p j) {ep : Cl D → AlgebraicClosure kk} (he : IsConstantsRingBijection p kk (Cl D) ep) :
    IsConstantsRingBijection p kk (Cl C) (fun x => ep (j x)) := by
  obtain ⟨⟨hj1, hj2, hj3⟩, hj4, hj5⟩ := hj
  obtain ⟨⟨he1, he2, he3⟩, he4, he5⟩ := he
  refine ⟨⟨fun x _ => trivial, fun x hx y hy hxy => hj2 hx hy (he2 (hj1 hx) (hj1 hy) hxy),
    fun z _ => ?_⟩, ?_, fun x hx y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := he3 (Set.mem_univ z)
    obtain ⟨x', hx', rfl⟩ := hj3 hx
    exact ⟨x', hx', rfl⟩
  · show ep (j 1) = 1
    rw [hj4, he4]
  · show ep (j (x + y)) = ep (j x) + ep (j y) ∧ ep (j (x * y)) = ep (j x) * ep (j y)
    rw [(hj5 x hx y hy).1, (hj5 x hx y hy).2]
    exact he5 _ (hj1 hx) _ (hj1 hy)

theorem pull_of (hg : PadicSections.G.TameCoverOfLine.OpenNormalSubgroupTameQuotient) (hr : PadicSections.G.TameCoverOfLine.RootsMemTameExtension) : SourceGaloisDataForLargePrimes := by
  intro p _ F _ _ _ c hc ka K' _ _ _ _ _ hK th j hI K'' X hX hk om n hn a haE LV LU hBV hBU
  have hp : p.Prime := Fact.out
  have hc0 : c ≠ 0 := by
    intro h0
    apply hc 1 le_rfl hp.one_lt
    rw [h0, pow_one, zero_pow hp.ne_zero]
  have hc1 : c ≠ 1 := by
    intro h1
    apply hc 1 le_rfl hp.one_lt
    rw [h1, one_pow]
  obtain ⟨hcont, hj, -, hjth, hUinp, -⟩ := hI
  have hX' := hX
  obtain ⟨hfin, hch, hfun, -, -, -, -, -, hhX, hcw, -, -⟩ := hX'
  haveI := hfin
  haveI := hch
  haveI : FiniteDimensional K' K'' := hk.1
  haveI : Algebra.IsAlgebraic K'' (Cl K') := Algebra.IsAlgebraic.tower_top (K := K') K''
  obtain ⟨f0, hf1, hqf⟩ := ConstantsRootsOfUnity.card_eq (p := p) X.k hp
  have hq : qq X = p ^ f0 := hqf
  have hNp : ¬ p ∣ qq X ^ n - 1 := by rw [hq]; exact ConstantsRootsOfUnity.not_dvd_pow_sub_one hp hf1 hn
  have hN : 1 ≤ qq X ^ n - 1 := by
    rcases Nat.eq_zero_or_pos (qq X ^ n - 1) with h | h
    · rw [h] at hNp; exact absurd (dvd_zero p) hNp
    · exact h
  obtain ⟨epU, hepU, hepUk⟩ := exists_isConstantsRingBijection p X.k K'' (Cl K')
  obtain ⟨gaU, hgaU⟩ := exists_algEquiv_frobenius_pow_on_constants p X.k K'' (Cl K') hfun.2.2 n
  obtain ⟨yF, hyF, yU, hyU, hrel⟩ := exists_compatible_root_kummer_ratio_eq hr hc0 hc1 th j hj hX hk n hn a
  have hyF0 : (yF : Cl (RatFunc F)) ≠ 0 := ne_zero_of_pow_eq_algebraMap_fz hN _ hyF
  have hba : ba X n a ≠ 0 := by
    unfold ba
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ ((map_ne_zero _).2 (hcw w)))
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hhX i).1)
  have hyU0 : yU ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hyU
    exact hba ((map_eq_zero _).1 hyU.symm)
  set sga := th (RestrictScalarsGaloisHom₂ K'' gaU) with hsga
  have hgaF : ∀ x : MaximalSolvablePrimeToPExtension₂ p c, LiftNormalToClosure sga x = (sga x : Cl (RatFunc F)) := liftNormalToClosure_apply sga
  refine ⟨epU, yU, gaU, ⟨⟨inferInstance, inferInstance, hepU, hyU, hgaU⟩, hepUk⟩,
    fun x => epU (j x), yF, LiftNormalToClosure sga,
    ⟨inferInstance, inferInstance, isConstantsRingBijection_comp hj hepU, hyF, ?_⟩, ?_, ?_⟩
  · intro x hx
    have hxM : x ∈ MaximalSolvablePrimeToPExtension₂ p c := characterPullback_forall_mem_kSet c x hx
    have e1 : LiftNormalToClosure sga x = (sga ⟨x, hxM⟩ : Cl (RatFunc F)) := hgaF ⟨x, hxM⟩
    rw [e1]
    have hin : ((sga ⟨x, hxM⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p := by
      rw [← e1]; exact galois_apply_mem_kSet _ hx
    refine hj.1.2.1 hin (ConstantsRootsOfUnity.kSet_pow hx _) ?_
    rw [hsga, hjth _ ⟨x, hxM⟩ hx, restrictScalarsGaloisHom₂_apply, ConstantsRootsOfUnity.constIso_pow hj hx]
    exact hgaU _ (hj.1.1 hx)
  · show epU (j (algebraMap F (Cl (RatFunc F)) c)) = _
    rw [hk.2.1]
    exact hepUk X.c
  · obtain ⟨M, hM⟩ := geometricRestrict_idx K'' th hUinp
    refine ⟨max p M + 1, fun l hl hl0 _ io B' hKU κ hκ => ?_⟩
    have hlp : l ≠ p := by
      intro h; rw [h] at hl0; exact absurd hl0 (by omega)
    obtain ⟨hkey, hfint⟩ := kummerCharacter_factors_through_finite hg hc0 hc1 om hl hlp io (fun x => epU (j x))
      (yF : Cl (RatFunc F)) yF.2 hN hNp (fun w => (a w).val) hyF hκ
    have hW : κ ∈ AdditiveFunctionsSubmodule p c l (yF : Cl (RatFunc F)) := ⟨hκ.1, hκ.2.1, hkey⟩
    have hmem := pullbackCharacter_mem om io epU th hcont j hj hjth yF yU hNp hyF0 hyF hyU0 hrel X.S
      hk.2.2.1 κ hκ.1 hκ.2.1 hkey hκ.2.2.2.2 hfint
    have hK0 := hKU _ hmem
    have hchi := chi_liftNormalToClosure_eq th j om io epU yF yU hrel gaU
    have hgainv : ∀ x ∈ MaximalSolvablePrimeToPExtension₂ p c, (LiftNormalToClosure sga)⁻¹ x ∈ MaximalSolvablePrimeToPExtension₂ p c := by
      intro x hx
      have e : (LiftNormalToClosure sga)⁻¹ x = ((sga⁻¹ ⟨x, hx⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) :=
        liftNormalToClosure_inv sga ⟨x, hx⟩
      rw [e]
      exact (sga⁻¹ ⟨x, hx⟩).2
    obtain ⟨h1, h2⟩ := map_aeval_apply_and_aeval_mem (TwistedConjugationOperator om io (fun x => epU (j x)) (yF : Cl (RatFunc F)) (LiftNormalToClosure sga))
      (TwistedConjugationOperator om io epU yU gaU) (CharacterPullbackMap K'' th) (AdditiveFunctionsSubmodule p c l (yF : Cl (RatFunc F)))
      (fun v hv => Ph_mem_additiveFunctionsSubmodule om io _ hNp hyF0 hyF _ hgainv v hv)
      (fun v hv => characterPullbackMap_Ph K'' th om io _ epU _ yU gaU _ hgaF hchi v hv) B' κ hW
    exact eq_zero_of_characterPullbackMap_eq_zero K'' th hl (yF : Cl (RatFunc F)) _ h2 M (by omega)
      (fun h hh => hM h hh.2) (by rw [h1]; exact hK0)

end LFunctionModPrime
end G
end PadicSections
