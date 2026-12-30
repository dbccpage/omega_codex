import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rows
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.FormsGradientsRanks

open Filter Topology MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open E

theorem shtRow_of (hP : ParRow) : ShtRow := by
  intro σ _ r M ν e h ho hc ha him S N hdep hh hS hb
  let Φ : ℂ × (Fin r → ℂ) → σ → ℂ := fun w => w.1 • ν w.2
  let D : Set (ℂ × (Fin r → ℂ)) := Set.univ ×ˢ M
  have hN : N M = Φ '' D := by
    ext x
    constructor
    · rintro ⟨m, hm, a, rfl⟩
      exact ⟨(a, m), ⟨trivial, hm.1⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, ⟨hw.2, hw.2⟩, w.1, rfl⟩
  rw [hN] at hb ⊢
  have cone : ∀ x ∈ Φ '' D, ∀ a : ℂ, a • x ∈ Φ '' D := by
    rintro _ ⟨w, hw, rfl⟩ a
    exact ⟨(a * w.1, w.2), ⟨trivial, hw.2⟩, mul_smul _ _ _⟩
  have one : ∀ m, Φ (1, m) = ν m := fun m => one_smul _ _
  have mem : ∀ m ∈ M, ν m ∈ Φ '' D := fun m hm => ⟨(1, m), ⟨trivial, hm⟩, one m⟩
  have sub : ∀ F ∈ S, F ∈ Idl (Φ '' D) := by
    rintro F ⟨⟨k, hk⟩, hF⟩ _ ⟨w, hw, rfl⟩
    rw [hom_smul hk, hF _ hw.2, mul_zero]
  have cmp : ∀ F ∈ Idl (Φ '' D), ∀ k ∈ Finset.range (F.totalDegree + 1), homogeneousComponent k F ∈ S := fun F hF k hk =>
    ⟨⟨k, homogeneousComponent_isHomogeneous k F⟩, fun m hm => homogeneousComponent_mem_vanishingIdeal cone hF hk _ (mem m hm)⟩
  have van : ∀ F ∈ Idl (Φ '' D), Van S F := fun F hF x hx => by
    rw [← sum_homogeneousComponent F, map_sum]
    exact Finset.sum_eq_zero fun k hk => hx.2 _ (cmp F hF k hk)
  have zs : ∀ x ∈ closure (Φ '' D), x ≠ 0 → x ∈ Zs S := fun x hx h0 => ⟨h0, fun F hF => eval_eq_zero_of_mem_closure (sub F hF) hx⟩
  have hI : h ∉ Idl (Φ '' D) := fun a => hS ⟨⟨e, hh⟩, fun m hm => a _ (mem m hm)⟩
  obtain ⟨m₀, hm₀⟩ : M.Nonempty := by
    by_contra a
    exact hS ⟨⟨e, hh⟩, fun m hm => absurd ⟨m, hm⟩ a⟩
  have op : IsOpen D := isOpen_univ.prod ho
  have cn : IsPreconnected D := isPreconnected_univ.prod hc.isPreconnected
  have an : AnalyticOnNhd ℂ Φ D := fun w hw =>
    analyticAt_fst.smul (AnalyticAt.comp (f := Prod.snd) (ha _ hw.2) analyticAt_snd)
  have rk : Module.finrank ℂ (ℂ × (Fin r → ℂ)) = r + 1 := by simp [add_comm]
  have im : ∀ w ∈ D, Φ w ≠ 0 → ∀ v, fderiv ℂ Φ w v = 0 → v = 0 := fun w hw h0 v hv => by
    have h1 : HasFDerivAt Φ _ w := (hasFDerivAt_fst (𝕜 := ℂ)).smul
      ((ha _ hw.2).differentiableAt.hasFDerivAt.comp w (hasFDerivAt_snd (𝕜 := ℂ)))
    rw [h1.fderiv] at hv
    have h2 : w.1 • fderiv ℂ ν w.2 v.2 + v.1 • ν w.2 = 0 := hv
    have h3 : w.1 ≠ 0 := left_ne_zero_of_smul h0
    have h4 : v.2 = 0 := (him _ hw.2).2 _ (-(w.1⁻¹ * v.1)) (by
      rw [neg_smul, mul_smul, ← smul_neg, eq_inv_smul_iff₀ h3]
      exact eq_neg_of_add_eq_zero_left h2)
    rw [h4, map_zero, smul_zero, zero_add] at h2
    exact Prod.ext ((smul_eq_zero.1 h2).resolve_right (him _ hw.2).1) h4
  have pr := isPrime_vanishingIdeal_image op cn ⟨(1, m₀), trivial, hm₀⟩ an
  have irr : Irr S := by
    refine ⟨⟨_, zs _ (subset_closure (mem _ hm₀)) (him _ hm₀).1⟩, fun f g a => ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (him _ hm₀).1
    have : X i * (f * g) ∈ Idl (Φ '' D) := fun x hx => by
      rw [map_mul, eval_X]
      by_cases h0 : x = 0
      · simp [h0]
      · rw [a x (zs x (subset_closure hx) h0), mul_zero]
    exact (pr.mem_or_mem ((pr.mem_or_mem this).resolve_left fun b => hi (by simpa using b _ (mem _ hm₀)))).imp (van f) (van g)
  have mk : ∀ t : Fin (r + 1) → MP σ ℂ, (∀ i, (t i).IsHomogeneous 1) → Zs (S ∪ Set.range t) = ∅ → ∀ m ∈ M,
      ∃ T R : (σ → ℂ) →L[ℂ] Fin (r + 1) → ℂ, Sit D Φ (T - R) ∧ (∀ v, (T - R) (fderiv ℂ Φ (1, m) v) = 0 → v = 0) ∧
        (∀ x i, T x i = eval x (t i)) ∧ ∀ x ∈ closure (Φ '' D), ‖T x‖ ≤ ‖R x‖ → x = 0 := fun t h1 h2 m hm => by
    let T : (σ → ℂ) →L[ℂ] Fin (r + 1) → ℂ := ContinuousLinearMap.pi fun i => fderiv ℂ (E.ev (t i)) 0
    have hT : ∀ x i, T x i = eval x (t i) := fun x i => hom_lin (h1 i) x
    have h3 : ∀ x ∈ closure (Φ '' D), T x = 0 → x = 0 := fun x hx a => by
      by_contra h0
      refine Set.eq_empty_iff_forall_notMem.1 h2 x ⟨h0, ?_⟩
      rintro f (hf | ⟨i, rfl⟩)
      · exact (zs x hx h0).2 f hf
      · exact (hT x i).symm.trans (congrFun a i)
    obtain ⟨R, a, b, c⟩ := choose_T (by rw [rk]; simp) cone T h3 (fderiv ℂ Φ (1, m))
      (im (1, m) ⟨trivial, hm⟩ (by rw [one]; exact (him m hm).1))
    exact ⟨T, R, ⟨op, cn, an, rk, im, fun u => (hdep u).imp fun Q hQ => ⟨hQ.1, sub _ hQ.2⟩, ⟨h, hI, hb⟩, b,
      (1, m), ⟨trivial, hm⟩, a⟩, a, hT, c⟩
  obtain ⟨t, ht1, ht2⟩ := (hP ℂ σ S r (fun f hf => ⟨hf.1, fun _ => trivial⟩) irr
    fun u => (hdep u).imp fun Q hQ => ⟨hQ.1, van _ (sub _ hQ.2)⟩).1
  refine ⟨?_, fun y hy => ?_, fun m hm hU => ?_⟩
  · rintro ⟨s, h1, h2⟩
    have h3 : Zs (S ∪ Set.range (Fin.cons 0 s : Fin (r + 1) → MP σ ℂ)) = ∅ := by
      refine Set.eq_empty_of_subset_empty (h2 ▸ fun x hx => ⟨hx.1, ?_⟩)
      rintro f (hf | ⟨i, rfl⟩)
      · exact hx.2 f (Or.inl hf)
      · exact hx.2 _ (Or.inr ⟨i.succ, rfl⟩)
    obtain ⟨T, R, a, -, b, c⟩ := mk (Fin.cons 0 s) (Fin.cases (isHomogeneous_zero _ _ _) h1) h3 m₀ hm₀
    obtain ⟨x, hx, e⟩ := a.onto (Pi.single 0 1)
    have h4 : x = 0 := c x hx ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (Fin.cases (by simp [b]) fun i => by
      have h5 : T x i.succ - R x i.succ = _ := congrFun e i.succ
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), sub_eq_zero] at h5
      rw [h5]
      exact norm_le_pi_norm _ _))
    simpa [h4] using congrFun e 0
  · obtain ⟨T, R, a, -⟩ := mk t ht1 ht2 m₀ hm₀
    exact a.dense fun F hF => van F hF y hy
  · obtain ⟨T, R, a, b, -⟩ := mk t ht1 ht2 m hm
    have hw : ((1 : ℂ), m) ∈ D := ⟨trivial, hm⟩
    obtain ⟨O, hO, hi⟩ := locInj (f := fun w => (T - R) (Φ w)) (((T - R).analyticAt _).comp (an _ hw)) fun v hv => by
      have h1 : HasFDerivAt (fun w => (T - R) (Φ w)) _ (1, m) := (T - R).hasFDerivAt.comp _ (an _ hw).differentiableAt.hasFDerivAt
      rw [h1.fderiv] at hv
      exact b v hv
    obtain ⟨i, hi0⟩ : ∃ i, ν m i ≠ 0 := Function.ne_iff.1 (him _ hm).1
    have c1 : ContinuousAt (fun u => ν u i) m := (continuous_apply i).continuousAt.comp (ha m hm).continuousAt
    have c0 : ContinuousAt (fun q : (σ → ℂ) × (Fin r → ℂ) => ν q.2 i) (ν m, m) :=
      ContinuousAt.comp (g := fun u => ν u i) (f := Prod.snd) (x := (ν m, m)) c1 continuousAt_snd
    have c0' : ContinuousAt (fun q : (σ → ℂ) × (Fin r → ℂ) => q.1 i) (ν m, m) := by fun_prop
    have c2 : ContinuousAt (fun q : (σ → ℂ) × (Fin r → ℂ) => (q.1 i / ν q.2 i, q.2)) (ν m, m) :=
      (c0'.div₀ c0 hi0).prodMk continuousAt_snd
    have c3 := c2.preimage_mem_nhds (t := O) (by simpa [hi0] using hO)
    rw [nhds_prod_eq] at c3
    obtain ⟨U, hU1, V, hV, c4⟩ := mem_prod_iff.1 c3
    have c5 : ∀ᶠ x in 𝓝 (ν m), x ∈ Φ '' D → x ∈ Φ '' O := by
      filter_upwards [hU _ (inter_mem hV (c1.eventually_ne hi0)), hU1, isOpen_ne.mem_nhds (him m hm).1] with x p q n hx
      obtain ⟨u, ⟨⟨u1, u2⟩, -⟩, s, rfl⟩ := p (zs x (subset_closure hx) n)
      have u3 : ν u i ≠ 0 := u2
      exact ⟨(s, u), by simpa [u3] using c4 (Set.mk_mem_prod q u1), rfl⟩
    have := rank_eq (by rw [rk]; simp) ((fun f i => eval (ν m) (pderiv i f)) '' S)
      (fderiv ℂ Φ (1, m)).toLinearMap (T - R).toLinearMap (im _ hw (by rw [one]; exact (him m hm).1)) ?_ fun v hv z => ?_
    · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      exact this
    · rintro _ ⟨F, hF, rfl⟩ u
      rw [← ev_grad, ← one m]
      exact fderiv_eval_image_tangent_eq_zero op an (sub F hF) hw u
    · refine a.simple (mem m hm) c5 (fun x hx y hy e => ?_) hv fun F hF => ?_
      · obtain ⟨p, hp, rfl⟩ := hx.2 hx.1
        obtain ⟨q, hq, rfl⟩ := hy.2 hy.1
        exact congrArg Φ (hi hp hq e)
      · rw [ev_grad, ← sum_homogeneousComponent F]
        simp only [map_sum, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun k hk => z _ ⟨_, cmp F hF k hk, rfl⟩

end MumfordTateTateForms.LG.LevelRing
