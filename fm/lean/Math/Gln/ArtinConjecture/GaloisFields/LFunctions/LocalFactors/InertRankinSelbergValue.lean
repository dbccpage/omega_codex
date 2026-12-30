import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovNorm
import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.ConjugateCoefficients
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.PowersInOpenSubgroup
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace ArtinGaloisProofs.InertRankinSelbergProduct
open ArtinGalois.AW ArtinGalois.AW.Places

theorem trace_pow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (α : Fin d → ℂ)
    (hα : Multiset.map α Finset.univ.val = M.charpoly.roots) (m : ℕ) : (M ^ m).trace = ∑ a, α a ^ m := by
  rw [Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), ArtinGaloisProofs.SlopeUniqueness.roots_pow, ← hα,
    Multiset.map_map]
  rfl

theorem log_series (z : ℂ) (hz : ‖z‖ < 1) : HasSum (fun m : ℕ+ => z ^ (m : ℕ) / (m : ℕ)) (-Complex.log (1 - z)) := by
  refine (Function.Injective.hasSum_iff (f := fun m : ℕ => z ^ m / (m : ℂ)) PNat.coe_injective ?_).2
    (Complex.hasSum_taylorSeries_neg_log hz)
  intro m hm
  have : m = 0 := by
    by_contra h
    exact hm ⟨⟨m, Nat.pos_of_ne_zero h⟩, rfl⟩
  subst this
  simp

def inP {B : Places} (v : B.V) (m : ℕ+) : B.P := ⟨(v, false, m), by simp⟩

theorem inert_tsum {B : Places} (v : B.V) (hv : ¬ B.split v) (f : B.P → ℂ) :
    (∑' p, if pl p = v then f p else 0) = ∑' m : ℕ+, f (inP v m) := by
  have hi : Function.Injective (inP (B := B) v) := fun a b h => by
    have := congrArg (fun p : B.P => p.1.2.2) h
    exact this
  rw [← hi.tsum_eq]
  · exact tsum_congr fun m => if_pos rfl
  · intro p hp
    obtain ⟨⟨w, s, m⟩, hs⟩ := p
    have hw : w = v := by
      by_contra h
      exact hp (if_neg h)
    subst hw
    cases s
    · exact ⟨m, rfl⟩
    · exact absurd (hs rfl) hv

theorem exp_series {d : ℕ} (α : Fin d → ℂ) (hα : ∀ a, ‖α a‖ = 1) (q : ℕ) (hq : 2 ≤ q) :
    ‖exp (∑' m : ℕ+, (∑ a, α a ^ (m : ℕ)) / (Real.sqrt ((m : ℕ) * ((q ^ (m : ℕ) : ℕ) : ℝ)) : ℂ) *
      conj ((∑ a, α a ^ (m : ℕ)) / (Real.sqrt ((m : ℕ) * ((q ^ (m : ℕ) : ℕ) : ℝ)) : ℂ)))‖ =
      (∏ a, ∏ b, ‖1 - α a * conj (α b) / (q : ℂ)‖)⁻¹ := by
  have hz : ∀ a b, ‖α a * conj (α b) / (q : ℂ)‖ < 1 := fun a b => by
    rw [norm_div, norm_mul, Complex.norm_conj, hα, hα, Complex.norm_natCast, one_mul]
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    rw [div_lt_one (by linarith)]
    linarith
  have hne : ∀ a b, (1 : ℂ) - α a * conj (α b) / (q : ℂ) ≠ 0 := fun a b h => by
    have := hz a b
    rw [← sub_eq_zero.1 h, norm_one] at this
    exact lt_irrefl _ this
  have hS : HasSum (fun m : ℕ+ => ∑ a, ∑ b, (α a * conj (α b) / (q : ℂ)) ^ (m : ℕ) / (m : ℕ))
      (∑ a, ∑ b, -Complex.log (1 - α a * conj (α b) / (q : ℂ))) :=
    hasSum_sum fun a _ => hasSum_sum fun b _ => log_series _ (hz a b)
  rw [tsum_congr fun m : ℕ+ => ?_, hS.tsum_eq, Complex.exp_sum, norm_prod, ← Finset.prod_inv_distrib]
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [Complex.exp_sum, norm_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Complex.exp_neg, Complex.exp_log (hne a b), norm_inv]
  · have h0 : (0 : ℝ) ≤ (m : ℕ) * ((q ^ (m : ℕ) : ℕ) : ℝ) := by positivity
    have hs : (Real.sqrt ((m : ℕ) * ((q ^ (m : ℕ) : ℕ) : ℝ)) : ℂ) * (Real.sqrt ((m : ℕ) * ((q ^ (m : ℕ) : ℕ) : ℝ)) : ℂ)
        = ((m : ℕ) : ℂ) * (q : ℂ) ^ (m : ℕ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
      push_cast
      ring
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, hs, map_sum, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_pow, div_pow, mul_pow, div_div, mul_comm ((m : ℕ) : ℂ)]

end ArtinGaloisProofs.InertRankinSelbergProduct

namespace ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor

theorem norm_localRankinSelbergLAtOne_eq {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (hax : (base T).toPlaces.HasBoundedNormMultiplicity) (i : ArtinGalois.PW.Fam Tw) (τ : ArtinGalois.PW.Mem Tw i) (π : (base T).Form)
    (hm : Match T gc Tw n i τ π) (v : (base T).V) (hv : v ∉ (W0 T Tw n gc).S) (hsp : ¬ (base T).split v)
    (α : Fin (2 * n + 1) → ℂ)
    (hα : Multiset.map α Finset.univ.val =
      (Matrix.charpoly ((((W0 T Tw n gc).ev i τ).2 v).val.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).roots)
    (hn : ∀ j, ‖α j‖ = 1) :
    ‖localRankinSelbergLAtOne (base T) v π‖ = (∏ a, ∏ b, ‖1 - α a * conj (α b) / ((base T).q v : ℂ)‖)⁻¹ := by
  have e1 : localRankinSelbergLAtOne (base T) v π =
      exp (∑' p, (if pl p = v then (base T).dat π p * conj ((base T).dat π p) else 0)) := by
    have := ArtinGaloisProofs.MeanTestUnramified.D_fib ((base T).dat π) v 0
    rw [ArtinGaloisProofs.MeanTestUnramified.sh_zero] at this
    unfold localRankinSelbergLAtOne
    rw [this]
    unfold ArtinGaloisProofs.MeanTestUnramified.evD
    rw [ArtinGaloisProofs.MeanTestUnramified.sh_zero]
  rw [e1, ArtinGaloisProofs.InertRankinSelbergProduct.inert_tsum (B := (base T).toPlaces) v hsp]
  have e2 : ∀ m : ℕ+, (base T).dat π (ArtinGaloisProofs.InertRankinSelbergProduct.inP v m) =
      (∑ a, α a ^ (m : ℕ)) / (Real.sqrt ((m : ℕ) * (((base T).q v ^ (m : ℕ) : ℕ) : ℝ)) : ℂ) := fun m => by
    rw [ArtinGaloisProofs.MeanTestUnramified.dat_eq T Tw n gc hax i τ π hm v hv _ rfl]
    unfold TowerWithFamilies.tracePowerAtPrime
    rw [if_neg (show ¬ (base T).split (pl (ArtinGaloisProofs.InertRankinSelbergProduct.inP v m)) from hsp)]
    rw [← ArtinGaloisProofs.InertRankinSelbergProduct.trace_pow _ α hα]
    rfl
  simp only [e2]
  exact ArtinGaloisProofs.InertRankinSelbergProduct.exp_series α hn ((base T).q v) (hax.1 v)

theorem localRankinSelbergValueProduct_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.LocalRankinSelbergValueProduct := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.LocalRankinSelbergValueProduct
  intro hPl k _ _ k' L K _ _ hS T gc hB g n hn1 O Tw hN i τ π hm v hv hsp α hα hn
  exact norm_localRankinSelbergLAtOne_eq T Tw n gc (hPl k) i τ π hm v hv hsp α hα hn

end ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm
