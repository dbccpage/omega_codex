import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.ConjugateContinuation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

theorem epsilonGamma_conj_symmetry : ArtinGaloisProofs.a12_wt.EpsilonGammaConjSymmetry := by
  intro hep hit hsp haw hsl hfc hnp hlo hco hms htf heg ht hc hb hct hcd he1 he2 has hl1 k _ _ k' L K _ _ hS T gc hk R Tw n hN hR
    i π s hr hs0 hs1
  have hB := (hb k k' L K hS T gc hk).2
  obtain ⟨-, hrk, -, hd⟩ := hB π
  have hdρ := (hB (conjugateDualForm π)).2.2.2
  by_cases hex : ∃ t ∈ i.2.1, ∃ f, Tw.Member i.1 t f
  swap
  · have h0 : ∀ (π' : Form k) (u : ℂ), ArtinGalois.AsaiFamilyMasses.eps Tw i π' u = 0 := by
      intro π' u; unfold ArtinGalois.AsaiFamilyMasses.eps; rw [dif_neg hex]
    rw [h0, h0]; simp
  obtain ⟨t, ht, -⟩ := hex
  have hfin : i.2.1.Finite := by
    obtain ⟨C, hC⟩ := hfc k hk Tw
    obtain ⟨t0, -, hF⟩ := i.2.2
    exact (hC i.1).1.subset (by rw [hF]; exact fun x hx => hx.1)
  let τ : Mem Tw i := ⟨t, ht, hfin⟩
  have hlt : (base T).rank π < Tw.N := lt_of_le_of_lt hr hR
  have hltρ : (base T).rank (conjugateDualForm π) < Tw.N := by rw [hrk]; exact hlt
  obtain ⟨hA, hE⟩ := htf k k' L K hS T gc hk Tw n π hN hlt
  obtain ⟨hAρ, hEρ⟩ := htf k k' L K hS T gc hk Tw n (conjugateDualForm π) hN hltρ
  obtain ⟨g, g', hg, hg', -, -, hgL, hgF⟩ := hA i τ
  obtain ⟨h, h', hh, hh', -, -, hhL, hhF⟩ := hAρ i τ
  have s1 : ∀ u, h u = conj (g (conj u)) := entire_conj g h hg hh (fun u hu => by
    have e := LS_starF_conj T Tw n gc i τ π hd (conj u)
    rw [conj_conj] at e
    rw [(hhL u hu).1, e, ← (hgL (conj u) (by rwa [conj_re])).1])
  have s2 : ∀ u, h' u = conj (g' (conj u)) := entire_conj g' h' hg' hh' (fun u hu => by
    have e := LS_starF_conj T Tw n gc i τ (conjugateDualForm π) hdρ (conj u)
    rw [conj_conj] at e
    rw [(hhL u hu).2, e, ← (hgL (conj u) (by rwa [conj_re])).2])
  have hEq : ∀ u : ℂ, u.re < -1 / 2 → ArtinGalois.AsaiFamilyMasses.eps Tw i π u * ArtinGalois.AsaiFamilyMasses.gam Tw π u =
      conj (ArtinGalois.AsaiFamilyMasses.eps Tw i (conjugateDualForm π) (conj u) * ArtinGalois.AsaiFamilyMasses.gam Tw (conjugateDualForm π) (conj u)) := by
    intro u hu
    have hu0 : u.re ≤ 0 := by linarith
    have f1 := hgF u hu0
    have f2 := hhF (conj u) (by rw [conj_re]; exact hu0)
    rw [s1, conj_conj, s2, map_neg, conj_conj] at f2
    have hc : conj (g' (-u)) ≠ 0 := by
      rw [map_ne_zero, (hgL (-u) (by rw [neg_re]; linarith)).2]
      unfold PartialRankinSelbergEulerProduct; exact Complex.exp_ne_zero _
    have key : ArtinGalois.AsaiFamilyMasses.eps Tw i (conjugateDualForm π) (conj u) * ArtinGalois.AsaiFamilyMasses.gam Tw (conjugateDualForm π) (conj u) * conj (g' (-u)) =
        conj (ArtinGalois.AsaiFamilyMasses.eps Tw i π u * ArtinGalois.AsaiFamilyMasses.gam Tw π u) * conj (g' (-u)) := by
      rw [← f2, f1, map_mul]
    rw [mul_right_cancel₀ hc key, conj_conj]
  have hth : 0 < th R := by unfold th; positivity
  have hU : IsOpen {u : ℂ | u.re < th R} := isOpen_lt continuous_re continuous_const
  obtain ⟨-, A, K₁, J, hG⟩ := heg k k' L K hS T gc hk R Tw hR 0
  obtain ⟨K2, -, hK2⟩ := hE 0
  obtain ⟨K3, -, hK3⟩ := hEρ 0
  have hrρ : (base T).rank (conjugateDualForm π) ≤ R := by rw [hrk]; exact hr
  have dE : DifferentiableOn ℂ (fun u => ArtinGalois.AsaiFamilyMasses.eps Tw i π u * ArtinGalois.AsaiFamilyMasses.gam Tw π u) {u : ℂ | u.re < th R} :=
    (hK2 i).1.differentiableOn.mul (hG π hr).1
  have dF : DifferentiableOn ℂ (fun u => conj (ArtinGalois.AsaiFamilyMasses.eps Tw i (conjugateDualForm π) (conj u) *
      ArtinGalois.AsaiFamilyMasses.gam Tw (conjugateDualForm π) (conj u))) {u : ℂ | u.re < th R} := by
    intro u hu
    have hcu : conj u ∈ {u : ℂ | u.re < th R} := by
      show (conj u).re < th R; rw [conj_re]; exact hu
    have d1 : DifferentiableAt ℂ (fun u => ArtinGalois.AsaiFamilyMasses.eps Tw i (conjugateDualForm π) u * ArtinGalois.AsaiFamilyMasses.gam Tw (conjugateDualForm π) u) (conj u) :=
      ((hK3 i).1 (conj u)).mul ((hG (conjugateDualForm π) hrρ).1.differentiableAt (hU.mem_nhds hcu))
    have d2 := d1.conj_conj
    rw [conj_conj] at d2
    exact d2.differentiableWithinAt
  have heq := ((analyticOnNhd_iff_differentiableOn hU).2 dE).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_iff_differentiableOn hU).2 dF) (convex_halfSpace_re_lt _).isPreconnected (z₀ := -1)
    (show (-1 : ℂ).re < th R by rw [neg_re, one_re]; linarith) (by
      have ho : IsOpen {u : ℂ | u.re < -1 / 2} := isOpen_lt continuous_re continuous_const
      filter_upwards [ho.mem_nhds (show (-1 : ℂ) ∈ {u : ℂ | u.re < -1 / 2} by
        show (-1 : ℂ).re < -1 / 2; rw [neg_re, one_re]; norm_num)] with u hu
      exact hEq u hu)
  have hs : s ∈ {u : ℂ | u.re < th R} := by show s.re < th R; linarith
  have e := heq hs
  simp only at e
  rw [Complex.star_def, e, conj_conj]
end ArtinGaloisProofs.a12_wt
