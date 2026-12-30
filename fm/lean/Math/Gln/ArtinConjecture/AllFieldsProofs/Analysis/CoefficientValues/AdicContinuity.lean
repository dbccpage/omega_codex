import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Overconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.ContAux
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open _root_.ArtinAllFields.EF.Op (IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K] {R : Type} [CommRing R]

theorem cont_of_dvd {I : Ideal R} (hp : (p : R) ∈ I) {f : GL (Fin N) K → R} (h : ℕ) (z : f.support ⊆ Vec.cpt K N)
    (k : ∀ e x, ∀ u ∈ lev K N (e + h), (p : R) ^ e ∣ f (x * u) - f x) : IsCont I f :=
  ⟨.intro Vec.RationalInterpolation.isCompact_cpt (Function.support_subset_iff'.1 z), fun e => (IsLocallyConstant.iff_eventually_eq _).2 fun x => (Overconvergence.ev_lev x (e + h)).mono <| by
    rintro _ ⟨u, hu, rfl⟩
    exact Ideal.Quotient.eq.2 (Ideal.mem_of_dvd _ (k e x u hu) (Ideal.pow_mem_pow hp e))⟩

theorem natCast_mem (R : Type) [CommRing R] [IsLocalRing R] [c : PComplete p R] : (p : R) ∈ IsLocalRing.maximalIdeal R := by
  have := c.out
  rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  exact IsAdicComplete.le_jacobson_bot (Ideal.span {(p : R)}) (Ideal.mem_span_singleton_self _)

theorem lev_anti {h h' : ℕ} (le : h ≤ h') {u : GL (Fin N) K} (hu : u ∈ lev K N h') : u ∈ lev K N h :=
  mem_lev.2 fun i j => (mem_lev.1 hu i j).trans (Circ.qle (by omega))

variable [Algebra (Polynomial (NormalClosureIntegers K)) R] [PComplete p R] {P : Par N} {φ : GL (Fin N) K → R}

theorem support_cpt (hφ : P.IsCoef φ) : φ.support ⊆ Vec.cpt K N := fun _ m => Overconvergence.mem_cpt (hφ.support m)

theorem coef_cont {I : Ideal R} (hp : (p : R) ∈ I) (hφ : P.IsCoef φ) : IsCont I φ :=
  (Par.coef_smooth K R P).elim fun c hc => cont_of_dvd hp c (support_cpt hφ) (hc φ hφ)

variable {𝔈 : Curve p} (F : Model 𝔈 K) (h : ℕ)

theorem near_mul {x u : GL (Fin N) K} (hu : u ∈ lev K N h) : x * u ∈ nearCen N F h ↔ x ∈ nearCen N F h :=
  exists_congr fun z => by rw [← mul_assoc]; exact mul_mem_cancel_right hu

theorem near_support (φ : GL (Fin N) K → R) : ((nearCen N F h).indicator φ).support ⊆ Vec.cpt K N := fun _ m =>
  Circ.iw_le_cptG (Circ.mem_iwahori_of_mem_nearCen F (Set.mem_of_indicator_ne_zero m))

theorem near_cont {I : Ideal R} (hp : (p : R) ∈ I) : IsCont I ((nearCen N F h).indicator (P.hiIn (K := K) R)) := by
  obtain ⟨c, hc⟩ := Par.coef_smooth K R P
  refine cont_of_dvd hp (h + c) (near_support F h _) fun e x u hu => ?_
  by_cases m : x ∈ nearCen N F h
  · rw [Set.indicator_of_mem m, Set.indicator_of_mem ((near_mul F h (lev_anti (by omega) hu)).2 m)]
    exact hc _ Par.isCoef_hi e x u (lev_anti (by omega) hu)
  · rw [Set.indicator_of_notMem m, Set.indicator_of_notMem (mt (near_mul F h (lev_anti (by omega) hu)).1 m), sub_zero]
    exact dvd_zero _

end ArtinAllFieldsProofs.AnalyticCoefficientValues.ContAux
