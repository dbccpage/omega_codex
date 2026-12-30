import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.ResidueSymmetry
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

section places
variable {B : Places}

theorem natCast_cpow_conj (n : ℕ) (w : ℂ) : (n : ℂ) ^ (conj w) = conj ((n : ℂ) ^ w) := by
  rw [cpow_conj _ _ (by rw [natCast_arg]; exact Real.pi_ne_zero.symm), Complex.conj_natCast]

theorem sh_st (a : B.P → ℂ) (u : ℂ) : sh (st a) (conj u) = st (sh a u) := by
  funext p
  simp only [sh, st, map_mul, nm_bar_eq, ← natCast_cpow_conj, map_neg]

theorem conj_mu (p : B.P) : conj (mu p) = mu p := by
  unfold mu; split_ifs <;> simp

theorem pr_st_st_eq_conj (b : B.P → ℂ) : pr (st b) (st b) = conj (pr b b) := by
  unfold pr
  rw [Complex.conj_tsum, ← tsum_bar (fun p => conj (b p * b (bar p)))]
  congr 1; funext p
  simp only [st, bar_bar, map_mul, mul_comm]

end places

section world
variable {B : Base} (W : TowerWithFamilies B)

theorem Apm_st (c : ℤˣ) (b : B.P → ℂ) : Apm c (st b) = conj (Apm c b) := by
  unfold Apm
  rw [← Complex.exp_conj]
  congr 1
  have h1 : ∑' p, mu p * st b p / (Real.sqrt (deg p) : ℂ) = conj (∑' p, mu p * b p / (Real.sqrt (deg p) : ℂ)) := by
    rw [Complex.conj_tsum, ← tsum_bar (fun p => conj (mu p * b p / (Real.sqrt (deg p) : ℂ)))]
    congr 1; funext p
    simp only [st, map_div₀, map_mul, Complex.conj_ofReal, mu_bar, deg_bar, conj_mu]
  rw [h1, pr_st_st_eq_conj]
  simp only [map_add, map_mul, map_div₀, map_intCast, map_ofNat]

theorem isAs_asC_of_exists (c : ℤˣ) (π : B.Form) (h : ∃ G, IsAs W c π G) : IsAs W c π (AsC W c π) := by
  unfold AsC; rw [dif_pos h]; exact h.choose_spec

theorem isAs_eqOn (c : ℤˣ) (π : B.Form) (G₁ G₂ : ℂ → ℂ) (h₁ : IsAs W c π G₁) (h₂ : IsAs W c π G₂) :
    EqOn G₁ G₂ {u | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} := by
  have hp : (0 : ℝ) < (B.rank π : ℝ) ^ 2 + 1 := by positivity
  apply h₁.1.eqOn_of_preconnected_of_eventuallyEq h₂.1 (convex_halfSpace_re_gt _).isPreconnected (z₀ := 1)
  · show -1 / ((B.rank π : ℝ) ^ 2 + 1) < (1 : ℂ).re
    rw [one_re, neg_div]
    have := div_pos one_pos hp
    linarith
  · have ho : IsOpen {u : ℂ | 1 / 2 < u.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show (1 : ℂ) ∈ {u : ℂ | 1 / 2 < u.re} by simp only [mem_ofPred_eq, one_re]; norm_num)]
      with u hu
    rw [h₁.2 u hu, h₂.2 u hu]

theorem isAs_conj (c : ℤˣ) (π π' : B.Form) (hr : B.rank π' = B.rank π) (hd : W.dat π' = st (W.dat π))
    (G : ℂ → ℂ) (hG : IsAs W c π G) : IsAs W c π' (fun u => conj (G (conj u))) := by
  refine ⟨?_, ?_⟩
  · have ho : IsOpen {u : ℂ | -1 / ((B.rank π' : ℝ) ^ 2 + 1) < u.re} := isOpen_lt continuous_const continuous_re
    rw [analyticOnNhd_iff_differentiableOn ho]
    intro u hu
    have hu' : conj u ∈ {u : ℂ | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} := by
      show -1 / ((B.rank π : ℝ) ^ 2 + 1) < (conj u).re
      rw [conj_re, ← hr]; exact hu
    have hd' := ((hG.1 (conj u) hu').differentiableAt).conj_conj
    rw [conj_conj] at hd'
    exact hd'.differentiableWithinAt
  · intro u hu
    have e1 := hG.2 (conj u) (by rw [conj_re]; exact hu)
    have e2 : sh (W.dat π') u = st (sh (W.dat π) (conj u)) := by
      rw [hd, ← sh_st, conj_conj]
    show conj (G (conj u)) = u * Apm c (sh (W.dat π') u)
    rw [e1, e2, Apm_st, map_mul, conj_conj]
end world

open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW in
theorem asSym : ArtinGaloisProofs.a12_wt.AsSym := by
  intro ht hc hb hct hcd he1 he2 has hl1 k _ _ k' L K _ _ hS T gc hk Tw n c π u hu
  obtain ⟨h1, hrk, -, hdat⟩ := (hb k k' L K hS T gc hk).2 π
  have hex := (has k k' L K hS T gc hk Tw n c π).1
  have hG := isAs_asC_of_exists (W0 T Tw n gc) c π hex
  have hd : (W0 T Tw n gc).dat (conjugateDualForm π) = st ((W0 T Tw n gc).dat π) := by
    show off (PlacesOfRealSubfield Tw) ((base T).dat (conjugateDualForm π)) = st (off (PlacesOfRealSubfield Tw) ((base T).dat π))
    rw [hdat]; exact off_st _ _
  have hG' := isAs_conj (W0 T Tw n gc) c π (conjugateDualForm π) hrk hd _ hG
  have hG'' := isAs_asC_of_exists (W0 T Tw n gc) c (conjugateDualForm π) ⟨_, hG'⟩
  have e := isAs_eqOn (W0 T Tw n gc) c (conjugateDualForm π) _ _ hG'' hG'
    (show -1 / (((base T).rank (conjugateDualForm π) : ℝ) ^ 2 + 1) < (conj u).re by rw [conj_re, hrk]; exact hu)
  rw [conj_conj] at e
  exact e
end ArtinGaloisProofs.a12_wt
