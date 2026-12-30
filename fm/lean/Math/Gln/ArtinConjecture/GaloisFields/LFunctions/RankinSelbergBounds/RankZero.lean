import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.FiniteFunctionComparison
import Gln.ArtinConjecture.GaloisFields.NumberFields.Places.NormCount
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.NormSquareMonotone
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NormSquareSeriesBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

variable {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem primePowerNorm_base_pos (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (p : (base T).P) : 0 < nm p :=
  pow_pos (lt_of_lt_of_le two_pos ((ArtinGalois.PW.placeNormCount_holds k).1 (pl p))) _

theorem fib_fin (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (m : ℕ) : {p : (base T).P | nm p = m}.Finite := by
  obtain ⟨M, hM⟩ := (ArtinGalois.PW.placeNormCount_holds k).2
  exact (hM m).1

theorem cond_nonneg (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (π : (base T).Form) : 0 ≤ (base T).cond π := by
  show 0 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  refine mul_nonneg (finprod_nonneg fun v => pow_nonneg ?_ _) (Finset.prod_nonneg fun τ _ => Multiset.prod_nonneg ?_)
  · unfold RamanujanSelberg.q; positivity
  · intro a ha
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha
    positivity

theorem roots_charpoly_of_finrank_eq_zero {M : Type} [AddCommGroup M] [Module ℂ M] [Module.Free ℂ M] [Module.Finite ℂ M]
    (g : M →ₗ[ℂ] M) (h : Module.finrank ℂ M = 0) : g.charpoly.roots = 0 := by
  have hd : g.charpoly.natDegree = Module.finrank ℂ M := LinearMap.charpoly_natDegree (f := g)
  rw [h] at hd
  have hm : g.charpoly.Monic := LinearMap.charpoly_monic (f := g)
  rw [Polynomial.eq_one_of_monic_natDegree_zero hm hd, Polynomial.roots_one]
  rfl

omit [IsCMField k] in
theorem roots_zero (f : RamanujanSelberg.Form k) (hf : f.n = 0) (w : RamanujanSelberg.Pl k) : roots f w = 0 := by
  unfold roots
  split_ifs with h h'
  · exact Multiset.card_eq_zero.1 (h.choose_spec.1.trans hf)
  · apply roots_charpoly_of_finrank_eq_zero
    have := Submodule.finrank_le h'.choose.inertiaInvariantsKerMonodromy
    rw [Module.finrank_fin_fun] at this
    omega
  · rfl

theorem dat_zero (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (π : (base T).Form) (h : (base T).rank π = 0) : (base T).dat π = 0 := by
  funext p
  show normalizedPowerSumDatum π.out.1 p = 0
  unfold normalizedPowerSumDatum
  rw [roots_zero _ h]
  simp

end ArtinGaloisProofs.NormSquareSeriesBound
