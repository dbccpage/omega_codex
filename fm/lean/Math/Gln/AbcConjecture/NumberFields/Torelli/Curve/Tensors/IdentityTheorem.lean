import Gln.AbcConjecture.NumberFields.Torelli.Curve.Tensors.Orders

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

theorem basic_punct_conn (c : ℂ) (r : ℝ) : IsPreconnected (ball c r \ {c}) := by
  have e : ball c r \ {c} = (fun x : ℝ × ℝ => c + (x.1 : ℂ) * exp (x.2 * I)) '' (Ioo 0 r ×ˢ univ) := by
    ext w
    constructor
    · rintro ⟨hw, hne⟩
      have hne' : w - c ≠ 0 := sub_ne_zero.2 hne
      refine ⟨(‖w - c‖, arg (w - c)), ⟨⟨norm_pos_iff.2 hne', ?_⟩, mem_univ _⟩, ?_⟩
      · rwa [mem_ball, dist_eq_norm] at hw
      · simp only
        rw [norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨⟨t, θ⟩, ⟨⟨ht0, htr⟩, -⟩, rfl⟩
      have hn : ‖(t : ℂ) * exp (θ * I)‖ = t := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]; simp only [add_sub_cancel_left]; rw [hn]; exact htr
      · intro h
        have h2 : (t : ℂ) * exp (θ * I) = 0 := by simpa using h
        have := congrArg norm h2
        rw [hn, norm_zero] at this
        linarith
  rw [e]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {z : ℂ} {P : S.C} {a b : S.C → ℂ} {p q p' q' : ℤ} {n : ℕ}

theorem basic_ne_of_ord (hm : S.IsMeromorphicTensorAt p a P) (h : S.ord p a P ≠ ⊤) : ∀ᶠ Q in 𝓝[≠] P, a Q ≠ 0 := by
  have h1 := (MeromorphicAt.eventually_eq_zero_or_eventually_ne_zero hm).resolve_left
    (fun e => h (meromorphicOrderAt_eq_top_iff.2 e))
  apply eventually_nhdsNE_of_loc P
  filter_upwards [h1, (basic_tgt P).filter_mono nhdsWithin_le_nhds] with u hu hu'
  exact fun e => hu ((chartCoeff_eq_zero_iff hu').2 e)

theorem IsMeromorphicTensor.congr (h : S.IsMeromorphicTensor p a) (e : a =ᶠ[cofinite] b) : S.IsMeromorphicTensor p b :=
  fun P => (h P).congrNE (nhdsNE_le_cofinite P e)

theorem IsDiv.congr {D : S.C →₀ ℤ} (h : S.IsDiv p a D) (e : a =ᶠ[cofinite] b) : S.IsDiv p b D :=
  ⟨h.1.congr e, fun P => by rw [← ord_congr (nhdsNE_le_cofinite P e), h.2 P]⟩

theorem IsMeromorphicTensor.eventually_holAt (h : S.IsMeromorphicTensor p a) : ∀ᶠ Q in cofinite, S.HolAt p a Q :=
  eventually_cofinite_iff.2 fun P => (h P).eventually_holAt

theorem IsMeromorphicTensor.zero_or_div (h : S.IsMeromorphicTensor p a) : a =ᶠ[cofinite] 0 ∨ ∃ D, S.IsDiv p a D := by
  have hopen : IsOpen {P | S.ord p a P = ⊤} := by
    rw [isOpen_iff_mem_nhds]
    intro P hP
    have h1 := ord_eq_top_iff.1 hP
    rw [EventuallyEq, eventually_nhdsWithin_iff] at h1
    filter_upwards [h1.eventually_nhds] with Q hQ
    by_cases e : Q = P
    · rw [e]; exact hP
    · show S.ord p a Q = ⊤
      rw [ord_eq_top_iff]
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [hQ, isOpen_ne.mem_nhds e] with R h1 h2 using h1 h2
  have hclosed : IsOpen {P | S.ord p a P = ⊤}ᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro P hP
    have h1 := basic_ne_of_ord (h P) hP
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1.eventually_nhds] with Q hQ
    by_cases e : Q = P
    · rw [e]; exact hP
    · show ¬ S.ord p a Q = ⊤
      rw [ord_eq_top_iff]
      intro h2
      have h3 : ∀ᶠ R in 𝓝[≠] Q, a R ≠ 0 := by
        apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
        filter_upwards [hQ, isOpen_ne.mem_nhds e] with R h1 h2 using h1 h2
      obtain ⟨R, hR1, hR2⟩ := (h2.and h3).exists
      exact hR2 hR1
  rcases isClopen_iff.1 ⟨isOpen_compl_iff.1 hclosed, hopen⟩ with h0 | h0
  · right
    have hfin : ∀ P, S.ord p a P ≠ ⊤ := fun P hP => by
      have : P ∈ {P | S.ord p a P = ⊤} := hP
      rw [h0] at this; exact this
    have hsupp : {P | S.ord p a P ≠ 0}.Finite := by
      have : ∀ᶠ Q in cofinite, S.ord p a Q = 0 := by
        rw [eventually_cofinite_iff]
        intro P
        filter_upwards [(h P).eventually_holAt, basic_ne_of_ord (h P) (hfin P)] with Q h1 h2
        exact le_antisymm (not_lt.1 fun hh => h2 ((h1.ord_pos_iff).1 hh)) h1.ord_nonneg
      exact Filter.eventually_cofinite.1 this
    refine ⟨Finsupp.ofSupportFinite (fun P => (S.ord p a P).untop₀) (hsupp.subset fun P hP => ?_), h, fun P => ?_⟩
    · intro h0; apply hP; simp [h0]
    · simp [Finsupp.ofSupportFinite_coe, WithTop.coe_untop₀_of_ne_top (hfin P)]
  · left
    show ∀ᶠ Q in cofinite, a Q = 0
    rw [eventually_cofinite_iff]
    intro P
    have : P ∈ {P | S.ord p a P = ⊤} := by rw [h0]; exact mem_univ P
    exact ord_eq_top_iff.1 this

theorem IsDiv.eventually_ne {D : S.C →₀ ℤ} (h : S.IsDiv p a D) : ∀ᶠ Q in cofinite, a Q ≠ 0 :=
  eventually_cofinite_iff.2 fun P => basic_ne_of_ord (h.1 P) (by rw [h.2 P]; exact WithTop.coe_ne_top)

theorem IsDiv.mul {D E : S.C →₀ ℤ} (h : S.IsDiv p a D) (h' : S.IsDiv p' b E) :
    S.IsDiv (p + p') (fun Q => a Q * b Q) (D + E) :=
  ⟨fun P => (h.1 P).mul (h'.1 P), fun P => by rw [ord_mul (h.1 P) (h'.1 P), h.2 P, h'.2 P]; simp⟩

theorem IsDiv.inv {D : S.C →₀ ℤ} (h : S.IsDiv p a D) : S.IsDiv (-p) (fun Q => (a Q)⁻¹) (-D) :=
  ⟨fun P => (h.1 P).inv, fun P => by rw [ord_inv, h.2 P]; simp⟩

theorem IsMeromorphicTensor.exists_nice (h : S.IsMeromorphicTensor p a) : ∃ b, S.Nice p b ∧ b =ᶠ[cofinite] a ∧ ∀ P, S.HolAt p a P → b P = a P := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : S.C → ℂ, ∀ P, b P = if 0 ≤ S.ord p a P then
      toMeromorphicNFAt (S.rd p 0 a P) (S.pt P) (S.pt P) else a P := ⟨_, fun _ => rfl⟩
  have hba : ∀ P, S.HolAt p a P → b P = a P := by
    intro P hP
    rw [hb]; simp only [hP.ord_nonneg, ↓reduceIte]
    have hnf : MeromorphicNFAt (S.rd p 0 a P) (S.pt P) := AnalyticAt.meromorphicNFAt hP
    rw [toMeromorphicNFAt_eq_self.2 hnf, chartCoeff_center]
  have hcof : b =ᶠ[cofinite] a := h.eventually_holAt.mono fun Q hQ => hba Q hQ
  refine ⟨b, ⟨h.congr hcof.symm, fun P hP => ?_⟩, hcof, hba⟩
  have hP' : 0 ≤ S.ord p a P := by rwa [ord_congr (nhdsNE_le_cofinite P hcof)] at hP
  have han := (MeromorphicAt.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt (h P)).1 hP'
  refine AnalyticAt.congr han ?_
  have e1 : S.rd p 0 b P =ᶠ[𝓝[≠] S.pt P] S.rd p 0 a P := chartCoeff_congr_punctured (nhdsNE_le_cofinite P hcof)
  have e2 := MeromorphicAt.eq_nhdsNE_toMeromorphicNFAt (h P)
  have e3 : S.rd p 0 b P (S.pt P) = toMeromorphicNFAt (S.rd p 0 a P) (S.pt P) (S.pt P) := by
    rw [chartCoeff_center, hb]; simp only [hP', ↓reduceIte]
  have e4 := e1.trans e2
  rw [EventuallyEq, eventually_nhdsWithin_iff] at e4
  filter_upwards [e4] with u hu
  by_cases e : u = S.pt P
  · rw [e, e3]
  · exact (hu e).symm

theorem finite_or_univ {T : Set S.C}
    (h : ∀ P, ∃ f : ℂ → ℂ, AnalyticAt ℂ f (S.pt P) ∧ ∀ᶠ u in 𝓝 (S.pt P), S.loc P u ∈ T ↔ f u = 0) :
    T.Finite ∨ T = univ := by
  have key : ∀ P, T ∈ 𝓝 P ∨ ∀ᶠ Q in 𝓝[≠] P, Q ∉ T := by
    intro P
    obtain ⟨f, hf, hT⟩ := h P
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · left
      show ∀ᶠ Q in 𝓝 P, Q ∈ T
      apply basic_ev_of P
      filter_upwards [h1, hT] with u hu hu' using hu'.2 hu
    · right
      apply eventually_nhdsNE_of_loc P
      filter_upwards [h1, hT.filter_mono nhdsWithin_le_nhds] with u hu hu' using fun hm => hu (hu'.1 hm)
  have hcl : IsClopen (interior T) := by
    refine ⟨?_, isOpen_interior⟩
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro P hP
    rcases key P with h1 | h1
    · exact absurd (mem_interior_iff_mem_nhds.2 h1) hP
    · rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1.eventually_nhds] with Q hQ hQi
      by_cases e : Q = P
      · exact hP (e ▸ hQi)
      · have : ∀ᶠ R in 𝓝 Q, R ∉ T := by
          filter_upwards [hQ, isOpen_ne.mem_nhds e] with R h1 h2 using h1 h2
        obtain ⟨R, hR1, hR2⟩ := Filter.nonempty_of_mem (Filter.inter_mem (mem_interior_iff_mem_nhds.1 hQi) this)
        exact hR2 hR1
  rcases isClopen_iff.1 hcl with h0 | h0
  · left
    have : ∀ᶠ Q in cofinite, Q ∉ T := by
      rw [eventually_cofinite_iff]
      intro P
      rcases key P with h1 | h1
      · have := mem_interior_iff_mem_nhds.2 h1
        rw [h0] at this; exact absurd this (notMem_empty P)
      · exact h1
    simpa using Filter.eventually_cofinite.1 this
  · right
    exact eq_univ_of_univ_subset (by rw [← h0]; exact interior_subset)

theorem const_of_hol (h : ∀ P, S.HolAt 0 a P) : ∃ r, a = fun _ => r := by
  have hc : Continuous a := continuous_iff_continuousAt.2 fun P => ((h P).smoothAt.surfaceContDiffAt_of_smoothAt 0).continuousAt
  obtain ⟨P0, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (continuous_norm.comp hc).continuousOn
  refine ⟨a P0, ?_⟩
  set E := {P | a =ᶠ[𝓝 P] fun _ => a P0}
  have hE0 : P0 ∈ E := by
    have hf : AnalyticAt ℂ (S.rd 0 0 a P0) (S.pt P0) := h P0
    have hloc : IsLocalMax (norm ∘ S.rd 0 0 a P0) (S.pt P0) :=
      Filter.Eventually.of_forall fun u => by
        simp only [Function.comp_apply, chartCoeff_type_zero_zero]
        rw [loc_pt]; exact hmax (mem_univ _)
    have := Complex.eventually_eq_of_isLocalMax_norm ((AnalyticAt.eventually_analyticAt hf).mono fun u hu => hu.differentiableAt) hloc
    show ∀ᶠ Q in 𝓝 P0, a Q = a P0
    apply basic_ev_of P0
    filter_upwards [this] with u hu
    rw [chartCoeff_center, chartCoeff_type_zero_zero] at hu; exact hu
  have hEo : IsOpen E := isOpen_setOfPred_eventually_nhds
  have hEc : IsOpen Eᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro P hP
    have hg : S.HolAt 0 (fun Q => a Q - a P0) P := (h P).sub (HolAt.const _)
    have hord : S.ord 0 (fun Q => a Q - a P0) P ≠ ⊤ := by
      intro ht
      apply hP
      have h1 := ord_eq_top_iff.1 ht
      have hcg : ContinuousAt (fun Q => a Q - a P0) P := (hc.sub continuous_const).continuousAt
      have hP0 : a P - a P0 = 0 :=
        tendsto_nhds_unique (hcg.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' h1.symm)
      show ∀ᶠ Q in 𝓝 P, a Q = a P0
      have h2 := h1
      rw [EventuallyEq, eventually_nhdsWithin_iff] at h2
      filter_upwards [h2] with Q hQ
      by_cases e : Q = P
      · rw [e]; exact sub_eq_zero.1 hP0
      · exact sub_eq_zero.1 (hQ e)
    have h1 := basic_ne_of_ord hg.merAt hord
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with Q hQ hQE
    by_cases e : Q = P
    · exact hP (e ▸ hQE)
    · exact hQ e (sub_eq_zero.2 (Filter.Eventually.self_of_nhds (p := fun R => a R = a P0) hQE))
  rcases isClopen_iff.1 ⟨isOpen_compl_iff.1 hEc, hEo⟩ with h0 | h0
  · rw [h0] at hE0; exact absurd hE0 (notMem_empty _)
  · funext P
    have : P ∈ E := by rw [h0]; exact mem_univ P
    exact Filter.Eventually.self_of_nhds (p := fun R => a R = a P0) this

end Surf
end AbcNumberFields.Torelli
