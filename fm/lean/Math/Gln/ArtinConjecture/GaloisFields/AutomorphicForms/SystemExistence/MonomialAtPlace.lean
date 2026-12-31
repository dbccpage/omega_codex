import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.LocalGroupHaar
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.ComponentOfProduct
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def νOf (μ : (places k).P →₀ ℕ) (v : (places k).V) : (Bool × ℕ+) →₀ ℕ :=
  (μ.filter (fun p => ArtinGalois.AW.Places.pl p = v)).mapDomain (fun p => (p.1.2.1, p.1.2.2))

theorem νOf_prod {M : Type} [CommMonoid M] (μ : (places k).P →₀ ℕ) (v : (places k).V) (X : Bool × ℕ+ → M) :
    (νOf μ v).prod (fun q e => X q ^ e) =
      ∏ p ∈ μ.support.filter (fun p => ArtinGalois.AW.Places.pl p = v), X (p.1.2.1, p.1.2.2) ^ μ p := by
  unfold νOf
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [Finsupp.prod, Finsupp.support_filter]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  congr 1
  exact Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp hp).2

theorem νOf_zero (v : (places k).V) : νOf (0 : (places k).P →₀ ℕ) v = 0 := by
  unfold νOf
  rw [Finsupp.filter_zero, Finsupp.mapDomain_zero]

theorem fOf_eq (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw)
    (μ : (places k).P →₀ ℕ) (v : (places k).V) :
    fOf T Tw n gc i μ v = locMono n ((places k).split v) ((W0 T Tw n gc).ζ i v) (νOf μ v) := by
  funext y
  unfold locMono
  rw [νOf_prod]
  unfold fOf
  refine Finset.prod_congr rfl (fun p hp => ?_)
  obtain ⟨-, hpv⟩ := Finset.mem_filter.mp hp
  subst hpv
  congr 1
  have e : Pi.mulSingle (M := fun v : (places k).V => grp n ((places k).split v)) (ArtinGalois.AW.Places.pl p) y
      (ArtinGalois.AW.Places.pl p) = y := Pi.mulSingle_eq_same _ _
  simp only [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime, xLoc, ArtinGalois.AW.Places.mu, ArtinGalois.AW.Places.deg]
  erw [e]
  rfl

theorem lenAt_eq (μ : (places k).P →₀ ℕ) (v : (places k).V) : lenAt μ v = locLen ((places k).q v) (νOf μ v) := by
  unfold locLen
  rw [νOf_prod (X := fun q : Bool × ℕ+ => (places k).q v ^ (q.2 : ℕ))]
  unfold lenAt
  refine Finset.prod_congr rfl (fun p hp => ?_)
  obtain ⟨-, hpv⟩ := Finset.mem_filter.mp hp
  subst hpv
  rfl

theorem q_ge_two (v : (places k).V) : 2 ≤ (places k).q v := by
  show 2 ≤ Ideal.absNorm v.1.asIdeal
  have h0 : Ideal.absNorm v.1.asIdeal ≠ 0 := fun h => v.1.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.1.asIdeal ≠ 1 := fun h => v.1.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

theorem νOf_eq_zero {μ : (places k).P →₀ ℕ} {v : (places k).V} (h : lenAt μ v = 1) : νOf μ v = 0 := by
  have hf : μ.filter (fun p => ArtinGalois.AW.Places.pl p = v) = 0 := by
    rw [Finsupp.filter_eq_zero_iff]
    intro p hpv
    by_contra hne
    have hp : p ∈ μ.support.filter (fun p => ArtinGalois.AW.Places.pl p = v) :=
      Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, hpv⟩
    have hge : ArtinGalois.AW.Places.nm p ^ μ p ≤ lenAt μ v := by
      unfold lenAt
      exact Finset.single_le_prod' (fun q _ => Nat.one_le_pow _ _ (by
        unfold ArtinGalois.AW.Places.nm; exact Nat.pow_pos (by have := q_ge_two (ArtinGalois.AW.Places.pl q); omega))) hp
    have h2 : 2 ≤ ArtinGalois.AW.Places.nm p ^ μ p := by
      have hq := q_ge_two (ArtinGalois.AW.Places.pl p)
      have hd : 1 ≤ ArtinGalois.AW.Places.deg p := p.1.2.2.pos
      have hn : 2 ≤ ArtinGalois.AW.Places.nm p := by
        unfold ArtinGalois.AW.Places.nm
        calc 2 ≤ (places k).q (ArtinGalois.AW.Places.pl p) := hq
          _ = (places k).q (ArtinGalois.AW.Places.pl p) ^ 1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) hd
      calc 2 ≤ ArtinGalois.AW.Places.nm p := hn
        _ = ArtinGalois.AW.Places.nm p ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.mpr hne)
    omega
  unfold νOf
  rw [hf, Finsupp.mapDomain_zero]

theorem symMono_eq (μ : (places k).P →₀ ℕ) (v : (places k).V) {N : ℕ} (a : RamanujanSelberg.Pl k → Fin N → ℂ) :
    symMono ((places k).split v) (a v.1) (a (conjOf v.1)) (νOf μ v) =
      ∏ p ∈ μ.support.filter (fun p => ArtinGalois.AW.Places.pl p = v),
        ((∑ b, a (wOf p) b ^ ArtinGalois.AW.Places.deg p - ArtinGalois.AW.Places.mu p) / (Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ)) ^ μ p := by
  unfold symMono
  rw [νOf_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  obtain ⟨-, hpv⟩ := Finset.mem_filter.mp hp
  subst hpv
  have hm : (if ¬ (places k).split (ArtinGalois.AW.Places.pl p) ∧ Odd ((p.1.2.2 : ℕ)) then (1 : ℂ) else 0) =
      ArtinGalois.AW.Places.mu p := rfl
  have hw : (if p.1.2.1 then a (conjOf (ArtinGalois.AW.Places.pl p).1) else a (ArtinGalois.AW.Places.pl p).1) = a (wOf p) := by
    unfold wOf
    cases p.1.2.1 <;> rfl
  simp only [hw, hm]
  rfl

end ArtinGaloisProofs.TestSystemExistence
