import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DivergenceTheorem.LocallyFinite
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z Filter Topology Set
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.z6div
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def Phi (b : X.H → ℝ) (Aq : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) (x : X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ℝ :=
  ∑' g : GL (Fin N) K, cosetCutoff X b Aq (X.act g x) (iK K N g • q)

theorem Phi_inv (b : X.H → ℝ) (Aq : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) (h : GL (Fin N) K) (x : X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    Phi X b Aq (X.act h x) (iK K N h • q) = Phi X b Aq x q := by
  unfold Phi
  refine Eq.trans ?_ ((Equiv.mulRight h).tsum_eq fun g => cosetCutoff X b Aq (X.act g x) (iK K N g • q))
  refine tsum_congr fun g => ?_
  simp only [Equiv.coe_mulRight, ArtinGaloisProofs.z6quo.act_mul, map_mul, mul_smul]

theorem act_smul (g : GL (Fin N) K) (r : ℝ) (x : X.H) : X.act g (r • x) = r • X.act g x :=
  (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g).map_smul r x

section
variable {b : X.H → ℝ} {L : Set X.H} (hL : IsCompact L) (hLc : L ⊆ X.cone) (hΦ : Nonempty X.Φ)
  (hb : ContDiffOn ℝ ∞ b X.cone) (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
  (hbs : ∀ x ∈ X.cone, b x ≠ 0 → x ∈ RaysOver X L) (hbr : ∀ x ∈ X.cone, ∀ r : ℝ, 0 < r → b (r • x) = b x)
  (Aq : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U))

include hbr in
theorem Phi_smul {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    Phi X b Aq (r • x) q = Phi X b Aq x q := by
  unfold Phi
  refine tsum_congr fun g => ?_
  simp only [cosetCutoff, act_smul]
  split_ifs
  · exact hbr _ (ArtinGaloisProofs.z6quo.act_cone X g hx) r hr
  · rfl

include hL hLc hΦ hbs in
theorem Phi_loc {x : X.H} (hx : x ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ∃ V : Set X.H, IsOpen V ∧ x ∈ V ∧ V ⊆ X.cone ∧ ∃ S : Finset (GL (Fin N) K),
      (∀ g ∉ S, ∀ y ∈ V, cosetCutoff X b Aq (X.act g y) (iK K N g • q) = 0) ∧
      ∀ y ∈ V, Phi X b Aq y q = ∑ g ∈ S, cosetCutoff X b Aq (X.act g y) (iK K N g • q) := by
  obtain ⟨V, hV, hxV, hVc, S, hS⟩ := loc_fin X hΦ hL hLc hbs Aq hx q
  exact ⟨V, hV, hxV, hVc, S, hS, fun y hy => tsum_eq_sum fun g hg => hS g hg y hy⟩

include hL hLc hΦ hbs in
theorem Phi_summable (x : X.H) (hx : x ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    Summable fun g : GL (Fin N) K => cosetCutoff X b Aq (X.act g x) (iK K N g • q) := by
  obtain ⟨V, -, hxV, -, S, hS, -⟩ := Phi_loc X hL hLc hΦ hbs Aq hx q
  exact summable_of_ne_finset_zero fun g hg => hS g hg x hxV

include hL hLc hΦ hbs hb0 in
theorem Phi_ge (x : X.H) (hx : x ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (g : GL (Fin N) K) :
    cosetCutoff X b Aq (X.act g x) (iK K N g • q) ≤ Phi X b Aq x q :=
  (Phi_summable X hL hLc hΦ hbs Aq x hx q).le_tsum g fun h _ => by
    unfold cosetCutoff; split_ifs
    · exact hb0 _
    · exact le_rfl

theorem contDiffAt_cosetCutoff_act (hb' : ContDiffOn ℝ ∞ b X.cone) (g : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {x : X.H} (hx : x ∈ X.cone) :
    ContDiffAt ℝ ∞ (fun y => cosetCutoff X b Aq (X.act g y) (iK K N g • q)) x := by
  unfold cosetCutoff
  split_ifs
  · have h1 : ContDiffAt ℝ ∞ b (X.act g x) :=
      hb'.contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds (ArtinGaloisProofs.z6quo.act_cone X g hx))
    exact h1.comp x (LinearMap.toContinuousLinearMap (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g)).contDiff.contDiffAt
  · exact contDiffAt_const

include hL hLc hΦ hbs hb in
theorem contDiffOn_Phi (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ContDiffOn ℝ ∞ (fun x => Phi X b Aq x q) X.cone := by
  intro x hx
  obtain ⟨V, hV, hxV, hVc, S, -, hS⟩ := Phi_loc X hL hLc hΦ hbs Aq hx q
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.congr_of_eventuallyEq ?_ (Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) hS)
  exact ContDiffAt.sum fun g _ => contDiffAt_cosetCutoff_act X Aq hb g q hx
end

def hh (c0 t : ℝ) : ℝ := c0 / 2 + (t - c0 / 2) * Real.smoothTransition ((t - c0 / 2) / (c0 / 2))

theorem half_le_hh {c0 : ℝ} (hc0 : 0 < c0) (t : ℝ) : c0 / 2 ≤ hh c0 t := by
  unfold hh
  rcases le_or_gt t (c0 / 2) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero,
      add_zero]
  · have := Real.smoothTransition.nonneg ((t - c0 / 2) / (c0 / 2))
    nlinarith

theorem hh_eq_self_of_le {c0 : ℝ} (hc0 : 0 < c0) {t : ℝ} (ht : c0 ≤ t) : hh c0 t = t := by
  unfold hh
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), mul_one]; ring

theorem contDiff_hh (c0 : ℝ) : ContDiff ℝ ∞ (hh c0) := by
  unfold hh
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

def zeta (c0 t : ℝ) : ℝ := (hh c0 t)⁻¹

theorem contDiff_zeta {c0 : ℝ} (hc0 : 0 < c0) : ContDiff ℝ ∞ (zeta c0) :=
  (contDiff_hh c0).inv fun t => (lt_of_lt_of_le (by linarith) (half_le_hh hc0 t)).ne'

theorem zeta_pos {c0 : ℝ} (hc0 : 0 < c0) (t : ℝ) : 0 < zeta c0 t :=
  inv_pos.2 (lt_of_lt_of_le (by linarith) (half_le_hh hc0 t))

theorem zeta_le {c0 : ℝ} (hc0 : 0 < c0) (t : ℝ) : zeta c0 t ≤ 2 / c0 := by
  unfold zeta
  rw [inv_le_comm₀ (lt_of_lt_of_le (by linarith) (half_le_hh hc0 t)) (by positivity), inv_div]
  exact half_le_hh hc0 t

def psi (b : X.H → ℝ) (Aq : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) (c0 : ℝ) (x : X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ℝ :=
  cosetCutoff X b Aq x q * zeta c0 (Phi X b Aq x q)

theorem fderiv_scale {f : X.H → ℝ} (hf : ContDiffOn ℝ ∞ f X.cone) {r : ℝ} (hr : 0 < r)
    (hinv : ∀ y ∈ X.cone, f (r • y) = f y) {x : X.H} (hx : x ∈ X.cone) :
    r • fderiv ℝ f (r • x) = fderiv ℝ f x := by
  have hrx : r • x ∈ X.cone := ArtinGaloisProofs.z6quo.smul_cone X hr hx
  have hl : DifferentiableAt ℝ f (r • x) :=
    (hf.contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hrx)).differentiableAt (by simp)
  have e : (fun y => f (r • y)) =ᶠ[𝓝 x] f := by
    filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy
    exact hinv y hy
  have h1 : HasFDerivAt (fun y => f (r • y))
      ((fderiv ℝ f (r • x)).comp (r • (ContinuousLinearMap.id ℝ X.H : X.H →L[ℝ] X.H))) x :=
    hl.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  have h2 := e.fderiv_eq (𝕜 := ℝ)
  rw [h1.fderiv] at h2
  rw [← h2]
  ext v
  simp

section
variable {b : X.H → ℝ} {L : Set X.H} (hL : IsCompact L) (hLc : L ⊆ X.cone) (hΦ : Nonempty X.Φ)
  (hb : ContDiffOn ℝ ∞ b X.cone) (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
  (hbs : ∀ x ∈ X.cone, b x ≠ 0 → x ∈ RaysOver X L) (hbr : ∀ x ∈ X.cone, ∀ r : ℝ, 0 < r → b (r • x) = b x)
  (Aq : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) {c0 : ℝ} (hc0 : 0 < c0)

include hL hLc hΦ hbs hb hc0 in
theorem contDiffOn_psi (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ContDiffOn ℝ ∞ (fun x => psi X b Aq c0 x q) X.cone := by
  unfold psi
  refine ContDiffOn.mul ?_ ((contDiff_zeta hc0).comp_contDiffOn (contDiffOn_Phi X hL hLc hΦ hb hbs Aq q))
  unfold cosetCutoff
  split_ifs
  · exact hb
  · exact contDiffOn_const

include hbr in
theorem psi_smul {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    psi X b Aq c0 (r • x) q = psi X b Aq c0 x q := by
  unfold psi
  rw [Phi_smul X hbr Aq hr hx]
  unfold cosetCutoff
  split_ifs
  · rw [hbr x hx r hr]
  · rfl

include hb0 hc0 in
theorem psi_nonneg (x : X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : 0 ≤ psi X b Aq c0 x q := by
  unfold psi cosetCutoff
  split_ifs
  · exact mul_nonneg (hb0 x) (zeta_pos hc0 _).le
  · simp

include hb1 hc0 in
theorem psi_le (x : X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : psi X b Aq c0 x q ≤ 2 / c0 := by
  unfold psi cosetCutoff
  split_ifs
  · calc b x * zeta c0 _ ≤ 1 * (2 / c0) := mul_le_mul (hb1 x) (zeta_le hc0 _) (zeta_pos hc0 _).le zero_le_one
      _ = 2 / c0 := one_mul _
  · simp; positivity

theorem psi_ne {x : X.H} {q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} (h : psi X b Aq c0 x q ≠ 0) : cosetCutoff X b Aq x q ≠ 0 := by
  intro h0; apply h; simp [psi, h0]

include hc0 in
theorem psi_sum {x : X.H} {q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} (hPhi : c0 ≤ Phi X b Aq x q) :
    ∑' g : GL (Fin N) K, psi X b Aq c0 (X.act g x) (iK K N g • q) = 1 := by
  unfold psi
  simp only [Phi_inv]
  rw [tsum_mul_right]
  show Phi X b Aq x q * zeta c0 (Phi X b Aq x q) = 1
  unfold zeta
  rw [hh_eq_self_of_le hc0 hPhi, mul_inv_cancel₀ (lt_of_lt_of_le hc0 hPhi).ne']
end

end ArtinGaloisProofs.z6div
