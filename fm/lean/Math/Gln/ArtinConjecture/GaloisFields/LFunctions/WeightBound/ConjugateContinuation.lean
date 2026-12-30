import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.RealTrace
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.AW ArtinGalois.AW.Places

theorem tsum_sym {B : Places} (a t : B.P → ℂ) (ht : ∀ p, t (bar p) = conj (t p)) (u : ℂ) :
    ∑' p, sh (st a) (conj u) p * t p = conj (∑' p, sh a u p * t p) := by
  rw [sh_st, Complex.conj_tsum, ← tsum_bar (fun p => conj (sh a u p * t p))]
  congr 1; funext p
  simp only [st, map_mul, ht, conj_conj]

theorem entire_conj (g h : ℂ → ℂ) (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (he : ∀ u : ℂ, 1 / 2 < u.re → h u = conj (g (conj u))) (u : ℂ) : h u = conj (g (conj u)) := by
  have hF : Differentiable ℂ (fun u => conj (g (conj u))) := by
    intro z
    have := (hg (conj z)).conj_conj
    rw [conj_conj] at this
    exact this
  have hU := (show AnalyticOnNhd ℂ h univ from fun z _ => hh.analyticAt z).eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℂ (fun u => conj (g (conj u))) univ from fun z _ => hF.analyticAt z)
    isPreconnected_univ (z₀ := 1) (mem_univ _) (by
      have ho : IsOpen {u : ℂ | 1 / 2 < u.re} := isOpen_lt continuous_const continuous_re
      filter_upwards [ho.mem_nhds (show (1 : ℂ) ∈ {u : ℂ | 1 / 2 < u.re} by simp only [mem_ofPred_eq, one_re]; norm_num)]
        with u hu
      exact he u hu)
  exact hU (mem_univ u)

open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers
section tw
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem dat_star (π : Form k) (hd : (base T).dat (conjugateDualForm π) = st ((base T).dat π)) :
    (W0 T Tw n gc).dat (conjugateDualForm π) = st ((W0 T Tw n gc).dat π) := by
  show off (PlacesOfRealSubfield Tw) ((base T).dat (conjugateDualForm π)) = st (off (PlacesOfRealSubfield Tw) ((base T).dat π))
  rw [hd]; exact off_st _ _

theorem LS_starF_conj (i : Fam Tw) (τ : Mem Tw i) (π : Form k) (hd : (base T).dat (conjugateDualForm π) = st ((base T).dat π))
    (u : ℂ) : PartialRankinSelbergEulerProduct T Tw n gc i τ (conjugateDualForm π) (conj u) = conj (PartialRankinSelbergEulerProduct T Tw n gc i τ π u) := by
  unfold PartialRankinSelbergEulerProduct
  dsimp only
  rw [← Complex.exp_conj]
  congr 1
  rw [dat_star T Tw n gc π hd]
  apply tsum_sym
  intro p
  have e := trp_bar_eq_conj₂ (W0 T Tw n gc) i p ((W0 T Tw n gc).ev i τ).2
  rw [deg_bar, map_div₀, Complex.conj_ofReal]
  exact congrArg (fun x => x / ((Real.sqrt (deg p) : ℝ) : ℂ)) e
end tw
end ArtinGaloisProofs.a12_wt
