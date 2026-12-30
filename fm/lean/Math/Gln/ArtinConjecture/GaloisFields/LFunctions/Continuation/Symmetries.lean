import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Symm
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Places}

theorem bar_cases (p : B.P) : (∃ h, bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), h⟩ ∧ B.split p.1.1) ∨
    (bar p = p ∧ ¬ B.split p.1.1) := by
  by_cases h : B.split p.1.1
  · exact Or.inl ⟨fun _ => h, dif_pos h, h⟩
  · exact Or.inr ⟨dif_neg h, h⟩

theorem bar_bar (p : B.P) : bar (bar p) = p := by
  rcases bar_cases p with ⟨h, e, hs⟩ | ⟨e, -⟩
  · rw [e]
    rcases bar_cases (⟨(p.1.1, !p.1.2.1, p.1.2.2), h⟩ : B.P) with ⟨h', e', -⟩ | ⟨-, hs'⟩
    · exact e'.trans (Subtype.ext (Prod.ext rfl (Prod.ext (Bool.not_not _) rfl)))
    · exact absurd hs hs'
  · rw [e, e]

theorem place_conjPlace (p : B.P) : pl (bar p) = pl p := by
  rcases bar_cases p with ⟨h, e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl

theorem norm_conjPlace (p : B.P) : nm (bar p) = nm p := by
  rcases bar_cases p with ⟨h, e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl

theorem conj_placeNorm_cpow₂ (p : B.P) (z : ℂ) :
    conj ((nm p : ℂ) ^ z) = (nm p : ℂ) ^ conj z := by
  rw [cpow_conj _ _ (by simp [Complex.natCast_arg, Real.pi_ne_zero.symm]), Complex.conj_natCast]

theorem st_st (a : B.P → ℂ) : st (st a) = a := by
  funext p; simp [st, bar_bar]

theorem pr_st_eq_tsum (a b : B.P → ℂ) : pr a (st b) = ∑' p, a p * conj (b p) := by
  simp only [pr, st, bar_bar]

theorem D_swap (a b : B.P → ℂ) (z : ℂ) :
    D (sh b z) (st a) = conj (D (sh a (conj z)) (st b)) := by
  simp only [D, ← exp_conj, pr_st_eq_tsum, conj_tsum]
  congr 1
  refine tsum_congr fun p => ?_
  simp only [sh, map_mul, conj_placeNorm_cpow₂, map_neg, Complex.conj_conj]
  ring

theorem D_star (a b : B.P → ℂ) (z : ℂ) :
    D (sh (st a) z) (st (st b)) = D (sh b z) (st a) := by
  unfold D
  rw [pr_st_eq_tsum, pr_st_eq_tsum]
  congr 1
  rw [← Equiv.tsum_eq (Function.Involutive.toPerm bar bar_bar) fun p => sh b z p * conj (a p)]
  refine tsum_congr fun p => ?_
  show _ = sh b z (bar p) * conj (a (bar p))
  simp only [sh, st, norm_conjPlace, Complex.conj_conj]
  ring

theorem off_st (S : Finset B.V) (a : B.P → ℂ) : off S (st a) = st (off S a) := by
  funext p
  unfold off st
  simp only [place_conjPlace]
  split <;> simp

variable {B : Base} {W : TowerWithFamilies B} {c : Consts}

theorem theta_pos (c : Consts) : 0 < c.ϑ := by
  unfold Consts.ϑ; positivity

theorem DL_eq_DD_mul (π π' : B.Form) (z : ℂ) :
    W.DL π π' z = W.DD π π' z * (if π = π' then (z + 1) / z else 1) := by
  unfold TowerWithFamilies.DL
  split <;> ring

theorem fac_ne (π π' : B.Form) {z : ℂ} (hz : 0 < z.re) :
    (if π = π' then (z + 1) / z else 1 : ℂ) ≠ 0 := by
  have h0 : z ≠ 0 := by intro h; simp [h] at hz
  have h1 : z + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  split
  · exact div_ne_zero h1 h0
  · exact one_ne_zero

theorem half_swap (h : W.A4 c) {π π' : B.Form} (hr : B.rank π ≤ c.R) (hr' : B.rank π' ≤ c.R)
    {z : ℂ} (hz : 0 < z.re) : W.DD π' π z = conj (W.DD π π' (conj z)) := by
  have e := h.eq π' π hr' hr z hz
  have e' := h.eq π π' hr hr' (conj z) (by simpa using hz)
  rw [D_swap, ← e', DL_eq_DD_mul, DL_eq_DD_mul, map_mul] at e
  have hf : conj (if π = π' then (conj z + 1) / conj z else 1 : ℂ) =
      (if π' = π then (z + 1) / z else 1 : ℂ) := by
    by_cases hp : π = π'
    · simp [hp]
    · simp [hp, Ne.symm hp]
  rw [hf] at e
  exact mul_right_cancel₀ (fac_ne π' π hz) e

theorem half_star (h : W.A4 c) {π π' : B.Form} (hr : B.rank π ≤ c.R) (hr' : B.rank π' ≤ c.R)
    {z : ℂ} (hz : 0 < z.re) : W.DD (B.star π) (B.star π') z = W.DD π' π z := by
  obtain ⟨hs, hk, -, hd⟩ := h.star π
  obtain ⟨hs', hk', -, hd'⟩ := h.star π'
  have e := h.eq _ _ (hk.trans_le hr) (hk'.trans_le hr') z hz
  have hda : W.dat (B.star π) = st (W.dat π) := by
    rw [TowerWithFamilies.dat, TowerWithFamilies.dat, hd, off_st]
  have hdb : W.dat (B.star π') = st (W.dat π') := by
    rw [TowerWithFamilies.dat, TowerWithFamilies.dat, hd', off_st]
  rw [hda, hdb, D_star, ← h.eq π' π hr' hr z hz, DL_eq_DD_mul, DL_eq_DD_mul] at e
  have hf : (if B.star π = B.star π' then (z + 1) / z else 1 : ℂ) =
      (if π' = π then (z + 1) / z else 1 : ℂ) := by
    refine if_congr ⟨fun he => ?_, fun he => by rw [he]⟩ rfl rfl
    rw [← hs, ← hs', he]
  rw [hf] at e
  exact mul_right_cancel₀ (fac_ne π' π hz) e

theorem extend {θ : ℝ} (hθ : 0 < θ) {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {z | -θ ≤ z.re})
    (hg : AnalyticOnNhd ℂ g {z | -θ ≤ z.re}) (he : ∀ z : ℂ, 0 < z.re → f z = g z)
    {z : ℂ} (hz : -θ ≤ z.re) : f z = g z := by
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_ge (-θ)).isPreconnected (z₀ := 1) (by simp; linarith) ?_ hz
  exact Filter.eventually_of_mem
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : (0:ℝ) < (1:ℂ).re)) he

theorem conj_analytic {θ : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {z | -θ ≤ z.re}) :
    AnalyticOnNhd ℂ (fun z => conj (f (conj z))) {z | -θ ≤ z.re} := by
  intro z hz
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have h1 := Complex.analyticAt_iff_eventually_differentiableAt.1
    (hf (conj z) (by simpa using hz))
  filter_upwards [(Complex.continuous_conj.tendsto z).eventually h1] with w hw
  simpa [Function.comp_def] using hw.conj_conj

theorem DD_conj_symm_and_star (h : W.A4 c) {π π' : B.Form} (hr : B.rank π ≤ c.R) (hr' : B.rank π' ≤ c.R)
    {z : ℂ} (hz : -c.ϑ ≤ z.re) :
    W.DD π' π (conj z) = conj (W.DD π π' z) ∧ W.DD (B.star π) (B.star π') z = W.DD π' π z := by
  constructor
  · have := extend (theta_pos c) (h.hol π' π hr' hr) (conj_analytic (h.hol π π' hr hr'))
      (fun w hw => half_swap h hr hr' hw) (z := conj z) (by simpa using hz)
    simpa using this
  · obtain ⟨-, hk, -, -⟩ := h.star π
    obtain ⟨-, hk', -, -⟩ := h.star π'
    exact extend (theta_pos c) (h.hol _ _ (hk.trans_le hr) (hk'.trans_le hr')) (h.hol π' π hr' hr)
      (fun w hw => half_star h hr hr' hw) hz

theorem exists_pick {F : Type} (r : F → F → Prop) (hsymm : ∀ a b, r a b → r b a)
    (hne : ∀ a b, r a b → a ≠ b) (hfun : ∀ a b b', r a b → r a b' → b = b') :
    ∃ M : Set F, (∀ a b, r a b → (a ∈ M ↔ b ∉ M)) ∧ ∀ b ∈ M, ∃ a, r a b := by
  refine ⟨{b | ∃ a, r a b ∧ WellOrderingRel a b}, fun a b hab => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, hx, hxl⟩ ⟨y, hy, hyl⟩
    rw [hfun a x b (hsymm _ _ hx) hab] at hxl
    rw [hfun b y a (hsymm _ _ hy) (hsymm _ _ hab)] at hyl
    exact asymm hxl hyl
  · intro hb
    rcases trichotomous_of WellOrderingRel a b with hl | hl | hl
    · exact absurd ⟨a, hab, hl⟩ hb
    · exact absurd hl (hne a b hab)
    · exact ⟨b, hsymm _ _ hab, hl⟩
  · rintro b ⟨a, ha, -⟩
    exact ⟨a, ha⟩

end ArtinGaloisProofs.A6Symm

namespace ArtinGalois.MeanValueTheory
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.A6Symm

theorem symm_holds : ArtinGalois.MeanValueTheory.Symm :=
  fun _ _ _ _ h _ _ hr hr' _ hz => DD_conj_symm_and_star h hr hr' hz

theorem choiceEx_holds : ArtinGalois.MeanValueTheory.ChoiceEx := by
  intro _ B c W hA
  obtain ⟨T₁, hT₁⟩ := hA.a4.zero_repulsion (c.C₁ + 1)
  refine ⟨1, max (max T₁ 7) (Real.exp (max 1 (1 / c.ϑ))), one_pos, fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨hi1, hi7⟩, hiL⟩ := hi
  have hL : max 1 (1 / c.ϑ) ≤ Real.log (W.T i) :=
    (Real.le_log_iff_exp_le (by linarith)).2 hiL
  have hL1 : 1 ≤ Real.log (W.T i) := le_trans (le_max_left _ _) hL
  have hLθ : Real.log (W.T i) ^ (-5 : ℝ) ≤ c.ϑ := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (-5 : ℝ) ≤ -1)) ?_
    rw [Real.rpow_neg_one]
    calc (Real.log (W.T i))⁻¹ ≤ (1 / c.ϑ)⁻¹ :=
          inv_anti₀ (by have := theta_pos c; positivity) (le_trans (le_max_right _ _) hL)
      _ = c.ϑ := by rw [one_div, inv_inv]
  have hpow : 7 * W.T i ^ c.C₁ ≤ W.T i ^ (c.C₁ + 1) := by
    rw [Real.rpow_add (by linarith : (0:ℝ) < W.T i), Real.rpow_one, mul_comm (W.T i ^ c.C₁)]
    exact mul_le_mul_of_nonneg_right hi7 (Real.rpow_nonneg (by linarith) _)
  have hH : W.H c i ≤ W.T i ^ (c.C₁ + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hsym : ∀ π π' z, A6.Couple W c i π π' z → A6.Couple W c i π' π (conj z) := by
    rintro π π' z ⟨hne, hp, hp', hz, hre, him⟩
    refine ⟨hne.symm, hp', hp, ?_, by simpa using hre, by simpa using him⟩
    have hθ : -c.ϑ ≤ z.re := le_trans (neg_le_neg hLθ) hre
    rw [(DD_conj_symm_and_star hA.a4 hp.1 hp'.1 hθ).1, hz, map_zero]
  have huniq : ∀ π π₁ π₂ z₁ z₂, A6.Couple W c i π π₁ z₁ → A6.Couple W c i π π₂ z₂ →
      π₁ = π₂ ∧ z₁ = z₂ := by
    rintro π π₁ π₂ z₁ z₂ ⟨-, hp, hp₁, h₁, hr₁, hi₁⟩ ⟨-, -, hp₂, h₂, hr₂, hi₂⟩
    have hre : -Real.log (W.T i) ^ (-2 : ℝ) ≤ -Real.log (W.T i) ^ (-5 : ℝ) :=
      neg_le_neg (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
    have hall : ∀ ρ ∈ [π, π₁, π₂], B.rank ρ ≤ c.R ∧ B.cond ρ ≤ W.T i ^ (c.C₁ + 1) := by
      intro ρ hρ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl | rfl
      · exact ⟨hp.1, hp.2.trans hH⟩
      · exact ⟨hp₁.1, hp₁.2.trans hH⟩
      · exact ⟨hp₂.1, hp₂.2.trans hH⟩
    have hzs : ∀ z ∈ [z₁, z₂], |z.im| ≤ W.T i ^ (c.C₁ + 1) ∧
        -Real.log (W.T i) ^ (-2 : ℝ) ≤ z.re := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨hi₁.trans hpow, hre.trans hr₁⟩
      · exact ⟨hi₂.trans hpow, hre.trans hr₂⟩
    obtain ⟨e₁, e₂, -⟩ := hT₁ (W.T i) hi1 π π₁ π₂ z₁ z₂ hall hzs h₁ h₂
    exact ⟨e₁, e₂⟩
  refine ⟨?_, fun π π₁ π₂ z₁ z₂ h₁ h₂ =>
    ⟨(huniq _ _ _ _ _ h₁ h₂).1, (huniq _ _ _ _ _ h₁ h₂).2, hsym _ _ _ h₁⟩⟩
  obtain ⟨M, hM, hM'⟩ := exists_pick (fun π π' => ∃ z, A6.Couple W c i π π' z)
    (fun a b ⟨z, hz⟩ => ⟨conj z, hsym a b z hz⟩) (fun a b ⟨z, hz⟩ => hz.1)
    (fun a b b' ⟨z, hz⟩ ⟨z', hz'⟩ => (huniq a b b' z z' hz hz').1)
  exact ⟨M, fun π π' z hz => hM π π' ⟨z, hz⟩, hM'⟩

end ArtinGalois.MeanValueTheory
