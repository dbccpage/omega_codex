import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge
open Topology Filter

private def scE (s : unitInterval) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))

private theorem continuous_scE : Continuous scE := by unfold scE; fun_prop

private theorem norm_scE (s : unitInterval) : ‖scE s‖ = 1 := by
  have : (2 * Real.pi * Complex.I * (s : ℝ) : ℂ) = ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [scE, this, Complex.norm_exp_ofReal_mul_I]

private theorem scE_zero : scE 0 = 1 := by simp [scE]

private theorem scE_one : scE 1 = 1 := by simp [scE, Complex.exp_two_pi_mul_I]

private theorem sc_small {K : Type} [Finite K] (d : K → ℂ) (A : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k, d k ≠ 0 → ε * A < ‖d k‖ := by
  refine eventually_all.2 fun k => ?_
  by_cases h : d k = 0
  · exact .of_forall fun _ h' => (h' h).elim
  · have c : Tendsto (fun ε : ℝ => ε * A) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_mul_const A).tendsto 0
    exact ((c.eventually (gt_mem_nhds (norm_pos_iff.2 h))).filter_mono nhdsWithin_le_nhds).mono
      fun _ h' _ => h'

private theorem sc_bd {α m : ℂ} {ε A : ℝ} (hε : 0 < ε) (hA : ‖α‖ < A) (hm : ‖m‖ ≤ 1) :
    ‖α * ε * m‖ < ε * A := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have := norm_nonneg α
  nlinarith [mul_nonneg (mul_nonneg this hε.le) (sub_nonneg.2 hm), mul_pos hε (sub_pos.2 hA)]

private theorem sc_inj {J : Type} {f α m : J → ℂ} {u w : J} {ε A : ℝ} (hε : 0 < ε)
    (hA : ∀ k, ‖α k‖ < A) (hd : ∀ j k, f j ≠ f k → ε * (2 * A) < ‖f j - f k‖)
    (hp : ∀ j k, j ≠ k → f j = f k → ({j, k} : Set J) = {u, w}) (hα : α u ≠ α w)
    (hm : ∀ k, ‖m k‖ ≤ 1) (h1 : m w = m u) (h0 : m u ≠ 0) :
    Function.Injective fun k => f k + α k * ε * m k := by
  intro j k h
  by_contra hjk
  simp only at h
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  by_cases hf : f j = f k
  · rw [hf, add_right_inj] at h
    rcases Set.pair_eq_pair_iff.1 (hp j k hjk hf) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h1] at h
      exact hα (mul_right_cancel₀ hε' (mul_right_cancel₀ h0 h))
    · rw [h1] at h
      exact hα (mul_right_cancel₀ hε' (mul_right_cancel₀ h0 h)).symm
  · have e : f j - f k = α k * ε * m k - α j * ε * m j := by linear_combination h
    have := hd j k hf
    rw [e] at this
    have := norm_sub_le (α k * ε * m k) (α j * ε * m j)
    linarith [sc_bd hε (hA j) (hm j), sc_bd hε (hA k) (hm k)]

open Classical in
private def scM {J : Type} (S : Set J) (q : unitInterval × unitInterval) (k : J) : ℂ :=
  if k ∈ S then scE q.2 else (1 - ((q.1 : ℝ) : ℂ)) * scE q.2 + ((q.1 : ℝ) : ℂ)

private theorem continuous_scM {J : Type} (S : Set J) (k : J) : Continuous fun q => scM S q k := by
  have := continuous_scE
  unfold scM
  split_ifs <;> fun_prop

private theorem norm_scM_le_one {J : Type} (S : Set J) (q) (k : J) : ‖scM S q k‖ ≤ 1 := by
  unfold scM
  split_ifs
  · exact (norm_scE _).le
  · refine (norm_add_le _ _).trans ?_
    have e : (1 - ((q.1 : ℝ) : ℂ)) = ((1 - (q.1 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, norm_scE, e, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg q.1.2.1, Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2)]
    linarith

private theorem scM_eq_one_of_scE_eq_one {J : Type} (S : Set J) (σ s) (k : J) (h : scE s = 1) :
    scM S (σ, s) k = 1 := by
  unfold scM
  split_ifs <;> simp [h]

private theorem scM_zero {J : Type} (S : Set J) (s) (k : J) : scM S (0, s) k = scE s := by
  unfold scM
  split_ifs <;> simp

theorem sc_of : rationalGaugeClauseSix := by
  intro hb I J _ _ a l α β u w t x hl huw hc
  set f : J → ℂ := fun k => α k * t + β k with hf
  have hfu : f u = f w := (hc u w huw).2 rfl
  have hα : α u ≠ α w := by
    intro h
    obtain ⟨c, e, -⟩ := hl x
    refine huw (c.2 ?_)
    rw [e]
    simp only [hf] at hfu
    show α u * x.1 + β u = α w * x.1 + β w
    linear_combination hfu + (x.1 - t) * h
  obtain ⟨A0, hA0⟩ := (Set.finite_range fun k => ‖α k‖).bddAbove
  have hA : ∀ k, ‖α k‖ < A0 + 1 := fun k => lt_of_le_of_lt (hA0 ⟨k, rfl⟩) (lt_add_one _)
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := (((sc_small (fun i => a.1 i - t) 1).and
    (sc_small (fun p : J × J => f p.1 - f p.2) (2 * (A0 + 1)))).and self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  have hd : ∀ j k, f j ≠ f k → ε * (2 * (A0 + 1)) < ‖f j - f k‖ :=
    fun j k h => h2 (j, k) (sub_ne_zero.2 h)
  have hin : ∀ s, t + ε * scE s ∉ Set.range a.1 := by
    rintro s ⟨i, hi⟩
    have hn : ‖a.1 i - t‖ = ε := by
      rw [hi, add_sub_cancel_left, norm_mul, norm_scE, Complex.norm_real,
        Real.norm_of_nonneg hε.le, mul_one]
    have := h1 i (fun h => by rw [h, norm_zero] at hn; exact hε.ne hn)
    linarith
  have hE := continuous_scE
  let y : PuncturedLine a := ⟨t + ε * scE 0, hin 0⟩
  let c : Path y y :=
    { toFun := fun s => ⟨t + ε * scE s, hin s⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := rfl
      target' := Subtype.ext (by simp only [y, scE_zero, scE_one]) }
  have hu : u ∈ ({u, w} : Set J) := Or.inl rfl
  have hw : w ∈ ({u, w} : Set J) := Or.inr rfl
  let H : C(unitInterval × unitInterval, PlaneConfiguration J) :=
    ⟨fun q => ⟨fun k => f k + α k * ε * scM {u, w} q k,
      sc_inj hε hA hd (fun j k h => (hc j k h).1) hα (norm_scM_le_one _ q)
        (by simp only [scM, if_pos hu, if_pos hw])
        (by simp only [scM, if_pos hu]; exact Complex.exp_ne_zero _)⟩,
      Continuous.subtype_mk (continuous_pi fun k =>
        continuous_const.add (continuous_const.mul (continuous_scM _ k))) _⟩
  have Hv : ∀ q k, (H q).1 k = f k + α k * ε * scM {u, w} q k := fun _ _ => rfl
  let b : PlaneConfiguration J := H (0, 0)
  have He : ∀ σ s, scE s = 1 → H (σ, s) = b := fun σ s h => Subtype.ext (funext fun k => by
    rw [Hv, Hv, scM_eq_one_of_scE_eq_one _ _ _ _ h, scM_eq_one_of_scE_eq_one _ _ _ _ scE_zero])
  have hbv : ∀ k, b.1 k = f k + α k * ε * 1 := fun k => by rw [Hv, scM_eq_one_of_scE_eq_one _ _ _ _ scE_zero]
  let γ : unitInterval → Path b b := fun σ =>
    { toFun := fun s => H (σ, s)
      continuous_toFun := by fun_prop
      source' := He _ _ scE_zero
      target' := He _ _ scE_one }
  have hom : (γ 0).Homotopic (γ 1) :=
    ⟨{ toFun := H
       continuous_toFun := H.continuous
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl
       prop' := by
        rintro σ s (rfl | rfl)
        · exact (He σ 0 scE_zero).trans (He 0 0 scE_zero).symm
        · exact (He σ 1 scE_one).trans (He 0 1 scE_one).symm }⟩
  have hlc : ∀ s, l (c s) = mk (H (0, s)) := fun s => by
    obtain ⟨d, e, e'⟩ := hl (c s)
    rw [e']
    congr 1
    refine Subtype.ext (funext fun k => ?_)
    rw [e, Hv, scM_zero]
    show α k * (t + ε * scE s) + β k = α k * t + β k + _
    ring
  have hly : l y = mk b := hlc 0
  have hfS : ∀ i ∈ ({u, w} : Set J), f i = f u := by
    rintro i (rfl | rfl)
    · rfl
    · exact hfu.symm
  have hT : Turn {u, w} (γ 1) := by
    refine ⟨f u, ε * (A0 + 1), fun i hi => ?_, fun i hi => ?_, fun s => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · rw [hbv, hfS i hi, add_sub_cancel_left]
      exact sc_bd hε (hA i) norm_one.le
    · have hiu : i ≠ u := fun h => hi (h ▸ hu)
      have hne : f i ≠ f u := fun h => hi ((hc i u hiu).1 h ▸ Or.inl rfl)
      have e : f i - f u = (b.1 i - f u) - α i * ε * 1 := by rw [hbv]; ring
      have h3 := hd i u hne
      rw [e] at h3
      linarith [norm_sub_le (b.1 i - f u) (α i * ε * 1), sc_bd hε (hA i) (norm_one (α := ℂ)).le]
    · show (H (1, s)).1 i = f u + scE s * _
      rw [Hv, hbv, hfS i hi, scM, if_pos hi]
      ring
    · show (H (1, s)).1 i = _
      rw [Hv, hbv, scM, if_neg hi]
      simp
  have := (hb.cn I).2.2 a
  let p : Path y x := PathConnectedSpace.somePath y x
  refine ⟨cls p * cls c * (cls p)⁻¹, mem_Pi.2 (P.mul (P.mul (cls_mem p) (cls_mem c))
    (P.inv (cls_mem p))), b, γ 1, hT, profinitePathMap l (cls p), hly ▸ P.map l (cls_mem p), ?_⟩
  rw [map_mul, map_mul, map_inv, ← cls_hom hom, gmap_cls_eq_cls_map l c, gmap_cls_eq_cls_map mk,
    cls_congr (c.map l.continuous) ((γ 0).map mk.continuous) hlc]

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
