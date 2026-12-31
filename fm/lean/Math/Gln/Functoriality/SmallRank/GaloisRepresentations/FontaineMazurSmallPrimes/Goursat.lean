import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.BrauerNesbitt
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.GeometricElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Goursat

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.C.InnerActionGeometricSubgroup

theorem bigImageGoursatNonDvd_of_bigImage (bq : DworkBigImageSmallPrime) (specialLinearLargeFieldBound_holds : SpecialLinearLargeFieldBound) : DworkBigImageGoursatNonDvd := by
  intro n hn hodd
  obtain ⟨C0, hC⟩ := dworkBigImageTwoPrimesSmallPrime_of_goursat bq specialLinearLargeFieldBound_holds DworkFamily.M.goursatSimpleFactor_holds n hn
  refine ⟨C0, ?_⟩
  intro N u p f a l _ _ jp jl Jp Jl Fp Fl hX hlN hl hp2 hp3 hCe hpl hup hul
  have hnp : ¬ p ∣ n := fun h => hp2 (h.mul_left 2)
  have hp4 : ¬ (p - 1) ∣ n := fun h => by
    have hpo : Odd p := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left
      (fun e => hp2 (e ▸ Nat.dvd_mul_right 2 n))
    obtain ⟨k, hk⟩ := hpo
    have h2 : 2 ∣ n := (Dvd.intro k (by omega : 2 * k = p - 1)).trans h
    exact Nat.not_even_iff_odd.2 hodd (even_iff_two_dvd.2 h2)
  have hprimePowEqOne : (p : ZMod N) ^ f = 1 := by
    rw [hX.fo]
    exact pow_orderOf_eq_one _
  have hmod : p ^ f ≡ 1 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hprimePowEqOne
  have hed : ∀ d, ∃ e' : ℕ, d ∣ n → 1 < d → e'.Prime ∧ e' ∣ N ∧ orderOf (u : ZMod e') = d := by
    intro d
    by_cases h : d ∣ n ∧ 1 < d
    · obtain ⟨e', h1, h2, h3, -⟩ := hX.ed d h.1 h.2
      exact ⟨e', fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose e he using hed
  have hprm : DworkFamily.Q.HasPrimesOfPrescribedOrder n N u C0 e := fun d hd h1 => by
    obtain ⟨a1, a2, a3⟩ := he d hd h1
    exact ⟨a1, a2, hCe _ a1 a2, a3⟩
  obtain ⟨Xp, Xl, f', hf', hdvd, hmod', h1, -, h3, h4⟩ := hC N u p f l e jp jl Jp Jl Fp Fl hX.par
    hup.picardLefschetz_residual_of_unipotent hul.picardLefschetz_residual_of_unipotent hprm hX.cop hX.f0 hmod hl hp2 hp3 hp4 hpl hX.neg hX.triv
  have hff : f' = f := by
    refine Nat.dvd_antisymm hdvd ?_
    rw [hX.fo]
    apply orderOf_dvd_of_pow_eq_one
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod'
    push_cast at this
    exact this
  subst hff
  have hq0 : p ^ f' ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  exact DworkFamily.DworkMonodromyAllRanks.GoursatStructureAnyRank.goursat_structure_of_detClass_trivial hX.par hq0 Xp Xl h1 h3 h4
    (geometric_detClass_trivial_coprime N n u p f' jp Jp Fp Xp hX.par hX.pN hX.cop hnp hf' hmod' (fun _ => DworkFamily.DworkPicardLefschetz.trace_det_of_picardLefschetz_unipotent hup) h1)

theorem bigImageGoursatNonDvd_of_bigImage_alt (bq : DworkBigImageSmallPrime) (specialLinearLargeFieldBound_holds : SpecialLinearLargeFieldBound) : DworkBigImageGoursatNonDvd := bigImageGoursatNonDvd_of_bigImage bq specialLinearLargeFieldBound_holds

end DworkFamily.FontaineMazurCoprimeCase
