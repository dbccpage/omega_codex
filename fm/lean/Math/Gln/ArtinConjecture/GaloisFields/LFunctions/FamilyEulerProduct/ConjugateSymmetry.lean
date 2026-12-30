import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.FunctionalEquationHypotheses
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.BoundedMeasurableNorms
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace ArtinGaloisProofs.DualEulerProductMatch
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places

section w
variable {B : ArtinGalois.AW.Base}

theorem bar_bar (p : B.P) : bar (bar p) = p := by
  rcases p with ⟨⟨v, b, m⟩, hp⟩
  by_cases h : B.split v
  · simp [bar, h]; rfl
  · simp [bar, h]; rfl

theorem place_bar₄ (p : B.P) : pl (bar p) = pl p := by
  rcases p with ⟨⟨v, b, m⟩, hp⟩
  by_cases h : B.split v
  · simp [bar, pl, h]
  · simp [bar, pl, h]

theorem deg_bar (p : B.P) : deg (bar p) = deg p := by
  rcases p with ⟨⟨v, b, m⟩, hp⟩
  by_cases h : B.split v
  · simp [bar, deg, h]
  · simp [bar, deg, h]

theorem norm_bar₄ (p : B.P) : nm (bar p) = nm p := by
  unfold nm; rw [place_bar₄, deg_bar]

theorem mu_bar (p : B.P) : mu (bar p) = mu p := by
  unfold mu; rw [place_bar₄, deg_bar]

theorem conj_mu (p : B.P) : conj (mu p) = mu p := by
  unfold mu; split_ifs <;> simp

theorem traceAt_bar_eq_conj (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (g : W.K) : W.tracePowerAtPrime i (bar p) g = conj (W.tracePowerAtPrime i p g) := by
  have hx := ArtinGaloisProofs.A6Poly.x_conj W i p g
  unfold TowerWithFamilies.x at hx
  rw [mu_bar, deg_bar, map_div₀, map_sub, Complex.conj_ofReal, conj_mu] at hx
  have hs : (Real.sqrt (deg p : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < deg p := by
      unfold deg; exact_mod_cast p.1.2.2.pos
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  exact sub_left_inj.mp ((div_left_inj' hs).mp hx)

theorem conj_natCast_cpow₂ (m : ℕ) (z : ℂ) : conj ((m : ℂ) ^ z) = (m : ℂ) ^ (conj z) := by
  have harg : (m : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ harg, Complex.conj_natCast]
end w

theorem partialL_star_eq_conj {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (i : ArtinGalois.PW.Fam Tw) (τ : ArtinGalois.PW.Mem Tw i) (π : ArtinGalois.PW.Form k)
    (hd : (ArtinGalois.PW.base T).dat (ArtinGalois.PW.conjugateDualForm π) = st ((ArtinGalois.PW.base T).dat π)) (u : ℂ) :
    PartialRankinSelbergEulerProduct T Tw n gc i τ (ArtinGalois.PW.conjugateDualForm π) u = conj (PartialRankinSelbergEulerProduct T Tw n gc i τ π (conj u)) := by
  unfold PartialRankinSelbergEulerProduct
  simp only
  rw [← Complex.exp_conj, Complex.conj_tsum]
  congr 1
  rw [← (Equiv.mk bar bar bar_bar bar_bar).tsum_eq]
  congr 1
  have ht : ∀ p, (W0 T Tw n gc).tracePowerAtPrime i (bar p) ((W0 T Tw n gc).ev i τ).2 =
      conj ((W0 T Tw n gc).tracePowerAtPrime i p ((W0 T Tw n gc).ev i τ).2) := fun p =>
    traceAt_bar_eq_conj (B := ArtinGalois.PW.base T) (W0 T Tw n gc) i p ((W0 T Tw n gc).ev i τ).2
  funext p
  simp only [Equiv.coe_fn_mk, sh, TowerWithFamilies.dat, off, hd, st, place_bar₄, norm_bar₄, deg_bar, bar_bar, ht]
  split_ifs <;> simp [map_mul, map_div₀, conj_natCast_cpow₂, Complex.conj_ofReal]
end ArtinGaloisProofs.DualEulerProductMatch
