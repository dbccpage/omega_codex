import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
open TameTaylorWilesSystems TameTaylorWilesSystems.S1 NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LocalGlobalTorsion
namespace IwahoriEigenvector
noncomputable section

theorem nu_one_ne {x : WeilDeligneTheory.Pt} {ϖ : x.Kˣ} (h : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ)) :
    (BaseChangeAndInduction.nu x 1 ϖ : ℂ) = ((Ideal.absNorm x.v.asIdeal : ℂ))⁻¹ := by
  rw [nu_pi x h, Complex.cpow_neg_one]

theorem norm_ne_one (x : WeilDeligneTheory.Pt) : (Ideal.absNorm x.v.asIdeal : ℂ) ≠ 1 := by
  intro e
  have : Ideal.absNorm x.v.asIdeal = 1 := by exact_mod_cast e
  exact x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 this)

theorem norm_ne_zero (x : WeilDeligneTheory.Pt) : (Ideal.absNorm x.v.asIdeal : ℂ) ≠ 0 := by
  intro e
  have h0 : Ideal.absNorm x.v.asIdeal = 0 := by exact_mod_cast e
  exact x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)

theorem unl (x : WeilDeligneTheory.Pt) {a : ℕ} (ξ : Fin a → BaseChangeAndInduction.Chr x) (χ' : Fin a → x.K → ℂ) (ϖ : x.Kˣ) (c : Fin a → ℂ) (e : ℂ)
    (hϖ : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ))
    (hξu : ∀ i (t : x.Kˣ), Valued.v (t : x.K) = 1 → (ξ i t : ℂ) = χ' i t)
    (hξϖ : ∀ i, (ξ i ϖ : ℂ) * (Ideal.absNorm x.v.asIdeal : ℂ) ^ e = c i)
    (h : ∀ i j, i ≠ j → (∃ t : x.Kˣ, Valued.v (t : x.K) = 1 ∧ χ' i t ≠ χ' j t) ∨
      (Ideal.absNorm x.v.asIdeal : ℂ) * c i ≠ c j) :
    ∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu x 1 := by
  intro i j eq
  have hev : ∀ t : x.Kˣ, (ξ i t : ℂ) = (ξ j t : ℂ) * (BaseChangeAndInduction.nu x 1 t : ℂ) := fun t => by
    rw [eq]; simp [MonoidHom.mul_apply]
  have hq0 := norm_ne_zero x
  by_cases hij : i = j
  · subst hij
    have h1 := hev ϖ
    rw [nu_one_ne hϖ] at h1
    have h2 : (ξ i ϖ : ℂ) ≠ 0 := Units.ne_zero _
    have h3 : ((Ideal.absNorm x.v.asIdeal : ℂ))⁻¹ = 1 :=
      mul_left_cancel₀ h2 (h1.symm.trans (mul_one _).symm)
    exact norm_ne_one x (inv_eq_one.1 h3)
  · rcases h i j hij with ⟨t, ht, hne⟩ | hne
    · have h1 := hev t
      have h2 : (BaseChangeAndInduction.nu x 1 t : ℂ) = 1 := by
        rw [show BaseChangeAndInduction.nu x 1 t = 1 from WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one _ ht]; simp
      rw [h2, mul_one, hξu i t ht, hξu j t ht] at h1
      exact hne h1
    · apply hne
      have h1 := hev ϖ
      rw [nu_one_ne hϖ] at h1
      rw [← hξϖ i, ← hξϖ j, h1]
      field_simp

theorem ps_gen (hJ : TameTaylorWilesSystems.T.Jac) (hL : TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hGP : UnitaryTraceFormula.GaloisPrincipalSeriesSplit) (hG : BaseChangeAndInduction.Glob) {l a : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] [IsCMField F] (ha : 0 < a)
    (Pi : AutomorphicRepresentationsGL.Cusp F (Fin a)) (r : Rep a (Ol l)) (w : Pl F) (P : Ideal Zb) (ϖ : (Fv w)ˣ) (χ : Fin a → Fv w → Ql l)
    (y : (Pi.loc w).Y) (U : ℕ → Ql l) (hUn : AutomorphicTensorProduct.IsUnramifiedCMField F) (rc : Pi.IsRegularAlgebraicConjSelfDual) (hcont : IsRep (Gal F) r)
    (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen r))
    (hfr : ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ UnitaryTraceFormula.ovP F l → (Pi.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial a w (AutomorphicTensorProduct.sat (Pi.loc w))))
    (hw : Ov w P) (hl : (l : Zb) ∉ P) (hs : UnitaryLift.cP (E := F) w ≠ w) (hϖ : Unif ϖ) (hχ : ∀ i, IsTameChar w (χ i))
    (hy0 : y ≠ 0) (hy : y ∈ Iso (Pi.loc w).π (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i z => ι (χ i z)))
    (hu : ∀ j ≤ a, U j ≠ 0 ∧ hkR (Pi.loc w).π (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i z => ι (χ i z))
      (diagonalPowerOnSet ϖ (firstS a j)) y = ι (U j) • y)
    (hunl0 : ∀ i j : Fin a, i ≠ j → (∃ z, Valued.v z = 1 ∧ χ i z ≠ χ j z) ∨
      (Ideal.absNorm w.asIdeal : Ql l) * ((Ideal.absNorm w.asIdeal : Ql l) ^ i.val * U (i + 1) / U i) ≠
        (Ideal.absNorm w.asIdeal : Ql l) ^ j.val * U (j + 1) / U j) :
    PSg w P r ϖ χ fun i => (Ideal.absNorm w.asIdeal : Ql l) ^ i.val * U (i + 1) / U i := by
  have hunl1 : ∀ i j : Fin a, i ≠ j → (∃ t : (Fv w)ˣ, Valued.v (t : Fv w) = 1 ∧ χ i t ≠ χ j t) ∨
      (Ideal.absNorm w.asIdeal : Ql l) * ((Ideal.absNorm w.asIdeal : Ql l) ^ i.val * U (i + 1) / U i) ≠
        (Ideal.absNorm w.asIdeal : Ql l) ^ j.val * U (j + 1) / U j := fun i j hij =>
    (hunl0 i j hij).imp (fun ⟨z, hz, hne⟩ => by
      have hz0 : z ≠ 0 := fun h => by simp [h] at hz
      exact ⟨Units.mk0 z hz0, hz, hne⟩) id
  have hP := hw.1
  obtain rfl : (PolarisedDeformation.pt F P hP).v = w := place_eq_of_over hw hP
  set x := PolarisedDeformation.pt F P hP
  obtain ⟨hgood, -⟩ := hG F a Pi x.v ha
  obtain ⟨ξ, hξc, hξs, hξu, hξϖ⟩ := hJ x a (Pi.loc x.v) (fun i t => ι (χ i t)) ϖ (fun j => ι (U j))
    hgood (fun i => tame_map ι (hχ i)) hϖ y hy hy0
    (fun j hj => ⟨fun e => (hu j hj).1 (ι.injective (e.trans (map_zero ι).symm)), (hu j hj).2⟩)
  have hunl : ∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu x 1 := unl x ξ (fun i t => ι (χ i t)) ϖ _ _ hϖ hξu hξϖ
    (fun i j hij => (hunl1 i j hij).imp (fun ⟨t, ht, hne⟩ => ⟨t, ht, fun e => hne (ι.injective e)⟩) fun hne e => hne
      (ι.injective (by simp only [map_mul, map_div₀, map_pow, map_natCast]; exact e)))
  obtain ⟨hfin, htr⟩ := hGP F l ι hUn a Pi r ha rc hcont hss hfr P hP hl ((UnitaryTraceFormula.TwistedSpectralSide.split_iff _).2 hs) ξ hξc hξs hunl
  let ξ' : Fin a → (Fv x.v)ˣ →* (Ql l)ˣ := fun i =>
    (Units.map ι.symm.toRingHom.toMonoidHom).comp (ξ i * BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2))
  have hξ'v : ∀ i t, ((ξ' i t : (Ql l)ˣ) : Ql l) =
      ι.symm ((ξ i t : ℂ) * (BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2) t : ℂ)) := fun i t => by simp [ξ']
  have hps := hL l a F x.v P r ϖ ξ' χ hw (isRep_mono hcont inf_le_right) hϖ
    hχ (fun i t ht => by
      have h1 : (BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2) t : ℂ) = 1 := by
        rw [show BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2) t = 1 from WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one _ ht]; simp
      erw [hξ'v, hξu i t ht, h1, mul_one, RingEquiv.symm_apply_apply])
    hfin (fun g hg t ht => by
      obtain ⟨hW', ht'⟩ := rc_unit hP t ht
      subst ht'
      have h := htr ⟨g, hW'⟩
      apply ι.injective
      rw [h, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [hξ'v, RingEquiv.apply_symm_apply]
      simp only [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hW']
      simp [MonoidHom.mul_apply]
      rfl)
  convert hps using 1
  funext i
  erw [hξ'v, nu_pi x hϖ]
  have h := hξϖ i
  have e : (Ideal.absNorm x.v.asIdeal : ℂ) ^ (-((1 - (a : ℂ)) / 2)) =
      (Ideal.absNorm x.v.asIdeal : ℂ) ^ (((a : ℂ) - 1) / 2) := by congr 1; ring
  rw [e, h]
  simp [map_div₀]
  rfl

end
end IwahoriEigenvector
end LocalGlobalTorsion
