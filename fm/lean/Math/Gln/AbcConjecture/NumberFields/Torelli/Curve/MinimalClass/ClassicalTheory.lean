import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace ComplexConjugate
open Module (finrank)

namespace MinimalClassCurveTheory

variable [UptoHodge]

private theorem theory_of_minimal {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ}
    [Nontrivial W] (hm : c.Minimal) (h : Level Λ 1 s) : c.Theory ⊤ := by
  obtain ⟨κ, hκ⟩ := Curve.exists_riemannConstant h hm
  have hg := hκ.good h hm
  have hf : c.AllForms ⊤ := hg.forms h hm
  have hj : c.Jacobi ⊤ := (Curve.onto h hm).2
  obtain ⟨hrr, hrig, habel⟩ := (hg.abelIf h).rr hm hf hj
  have hm' : c.MinimalIn ⊤ := (Curve.minimal_iff c).1 hm
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨D, hD, -⟩ := hm'.exists_div Submodule.mem_top hw
  have hrr' : c.SurfaceRiemannRoch (finrank ℂ (⊤ : Submodule ℂ W)) := by rwa [finrank_top]
  have hr := Surf.enoughFunctions_of_riemannRoch hrr hD
  have h1 := Surf.mittagLefflerForm_of_riemannRoch hrr hD
  have h2 := Surf.mittagLefflerFun_of_rr hrr hD
  have hd := hr.dbar h2
  exact { emb := hg.emb h, forms := hf, abel := habel, jacobi := hj, rr := hrr', rigid := hrig,
          general := hm'.general, mittagLefflerForm := h1, mittagLefflerFun := h2, dbar := hd,
          poisson := hf.poisson hm' hr h1 hd, mittag := hf.mittag hm' hd }


omit [UptoHodge] in
private theorem sum_sub_restrict {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {c : Curve Λ} {K : Submodule ℂ W} (hK : Splits Λ K)
    {w : W} (hx : ∀ P, c.x P - ((c.restrict K hK).x P : W) - w ∈ Λ) (T : Multiset c.C) :
    c.sum T - ((c.restrict K hK).sum T : W) - T.card • w ∈ Λ := by
  induction T using Multiset.induction_on with
  | empty => simp [Curve.sum]
  | cons P T ih =>
    have e : c.sum (P ::ₘ T) - ((c.restrict K hK).sum (P ::ₘ T) : W) - (P ::ₘ T).card • w =
        (c.x P - ((c.restrict K hK).x P : W) - w) +
          (c.sum T - ((c.restrict K hK).sum T : W) - T.card • w) := by
      simp only [Curve.sum, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
        Submodule.coe_add, succ_nsmul]
      abel
    rw [e]
    exact Λ.add_mem (hx P) ih

private theorem abelJacobi_sub_restrict_mem {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ}
    {K : Submodule ℂ W} (hK : Splits Λ K) {w : W}
    (hx : ∀ P, c.x P - ((c.restrict K hK).x P : W) - w ∈ Λ) (D : c.C →₀ ℤ) :
    c.aj D - ((c.restrict K hK).aj D : W) - D.degree • w ∈ Λ := by
  induction D using Finsupp.induction_linear with
  | zero => simp [Curve.aj]
  | add f g hf hg =>
    have e : c.aj (f + g) - ((c.restrict K hK).aj (f + g) : W) - (f + g).degree • w =
        (c.aj f - ((c.restrict K hK).aj f : W) - f.degree • w) +
          (c.aj g - ((c.restrict K hK).aj g : W) - g.degree • w) := by
      rw [c.curve_abelJacobi_add, (c.restrict K hK).curve_abelJacobi_add, map_add, add_smul, Submodule.coe_add]
      abel
    rw [e]
    exact Λ.add_mem hf hg
  | single P n =>
    have e : c.aj (Finsupp.single P n) - ((c.restrict K hK).aj (Finsupp.single P n) : W) -
        (Finsupp.single P n).degree • w = n • (c.x P - ((c.restrict K hK).x P : W) - w) := by
      simp [Curve.aj, Finsupp.sum_single_index, Finsupp.degree_single, smul_sub]
    rw [e]
    exact Λ.zsmul_mem (hx P) n

private theorem theory_of_restrict {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ}
    {K : Submodule ℂ W} (hm : c.MinimalIn K) (hK : Splits Λ K) (h : (c.restrict K hK).Theory ⊤) :
    c.Theory K := by
  obtain ⟨w, -, hx⟩ := hm.x_restrict hK
  have hvel : ∀ P, c.vel P = ((c.restrict K hK).vel P : W) := by
    intro P
    have e : (c.restrict K hK).vel P = K.orthogonalProjectionOnto (c.vel P) :=
      c.curve_velocity_push (Λ.comap K.subtype.toAddMonoidHom) K.orthogonalProjectionOnto hK 0 P
    rw [e, ← Submodule.starProjection_apply]
    exact ((K.starProjection_eq_self_iff).2 (hm.velocity_mem_of_minimalIn P)).symm
  have hf : c.AllForms K := by
    intro a ha
    obtain ⟨v, -, rfl⟩ := h.forms a ha
    exact ⟨v, v.2, c.form_restrict hK v⟩
  refine { emb := ⟨fun P Q hPQ => h.emb.1 P Q ?_, fun P hP => h.emb.2 P ?_⟩, forms := hf,
           abel := ?_, jacobi := ?_, rr := ?_, rigid := ?_, general := hm.general,
           mittagLefflerForm := h.mittagLefflerForm, mittagLefflerFun := h.mittagLefflerFun, dbar := h.dbar, poisson := h.poisson,
           mittag := hf.mittag hm h.dbar }
  · show (((c.restrict K hK).x P - (c.restrict K hK).x Q : K) : W) ∈ Λ
    have := Λ.sub_mem hPQ (Λ.sub_mem (hx P) (hx Q))
    convert this using 1
    push_cast
    abel
  · exact Submodule.coe_eq_zero.1 ((hvel P).symm.trans hP)
  · intro D hD
    refine (h.abel D hD).trans ?_
    have := abelJacobi_sub_restrict_mem hK hx D
    rw [hD, zero_smul, sub_zero] at this
    show (((c.restrict K hK).aj D : K) : W) ∈ Λ ↔ c.aj D ∈ Λ
    constructor
    · intro h1
      convert Λ.add_mem this h1 using 1
      abel
    · intro h1
      convert Λ.sub_mem h1 this using 1
      abel
  · intro y hy Q
    obtain ⟨T, hT, hmem⟩ := h.jacobi ⟨y, hy⟩ Submodule.mem_top Q
    rw [finrank_top] at hT hmem
    refine ⟨T, hT, ?_⟩
    have e : c.sum T - finrank ℂ K • c.x Q - y =
        (((c.restrict K hK).sum T - finrank ℂ K • (c.restrict K hK).x Q - ⟨y, hy⟩ : K) : W) +
          (c.sum T - ((c.restrict K hK).sum T : W) - T.card • w) -
            finrank ℂ K • (c.x Q - ((c.restrict K hK).x Q : W) - w) := by
      rw [hT]
      push_cast
      simp only [smul_sub]
      abel
    rw [e]
    exact Λ.sub_mem (Λ.add_mem hmem (sum_sub_restrict hK hx T)) (Λ.nsmul_mem (hx Q) _)
  · have := h.rr
    rwa [finrank_top] at this
  · intro T T' hT hc hs
    refine h.rigid T T' ?_ hc ?_
    · refine LinearIndepOn.of_comp K.subtype ?_
      have e : (K.subtype ∘ (c.restrict K hK).vel) = c.vel := funext fun P => (hvel P).symm
      rw [e]
      exact hT
    · show (((c.restrict K hK).sum T' - (c.restrict K hK).sum T.val : K) : W) ∈ Λ
      have h1 := sum_sub_restrict hK hx T'
      have h2 := sum_sub_restrict hK hx T.val
      rw [hc] at h1
      rw [Finset.card_val] at h2
      convert Λ.sub_mem hs (Λ.sub_mem h1 h2) using 1
      push_cast
      abel

private theorem restrict_theory {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (hP : Principal Λ) (hθ : HasTheta)
    {c : Curve Λ}
    {K : Submodule ℂ W} (hK : Splits Λ K) (hK0 : K ≠ ⊥)
    (hmin : ∀ v ∈ K, ∀ w ∈ K, c.gram v w = ⟪v, w⟫_ℂ) :
    (c.restrict K hK).Theory ⊤ := by
  have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.2 hK0
  obtain ⟨s, hs⟩ := hθ W Λ hP
  have hl := Theta.level hs
  obtain ⟨z, hz⟩ : ∃ z, s z ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hl.2.2 (funext hc)
  have hl' := hl.restrict K (K.sub_starProjection_mem_orthogonal z)
    ⟨K.starProjection z, K.starProjection_apply_mem z, by rwa [add_sub_cancel]⟩
  exact theory_of_minimal (c.minimal_restrict hK hmin) hl'

end MinimalClassCurveTheory

theorem oneCurveLemmas_holds : OneCurveLemmasOf := by
  intro _
  refine ⟨MinimalClassCurveTheory.theory_of_minimal, MinimalClassCurveTheory.theory_of_restrict, fun hθ => ?_, fun hθ => ?_⟩
  · intro W _ _ _ Λ c K hP hK hK0 hm
    have := hP.1
    exact MinimalClassCurveTheory.theory_of_restrict hm hK (MinimalClassCurveTheory.restrict_theory hP hθ hK hK0
      fun v _ w hw => by rw [hm v w, (K.starProjection_eq_self_iff).2 hw])
  · rintro W _ _ _ Λ hP ⟨c, hm⟩ ⟨K, hK0, hKt, hK⟩
    have := hP.1
    have ht := MinimalClassCurveTheory.restrict_theory hP hθ hK hK0 fun v _ w _ => hm v w
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ Kᗮ, u ≠ 0 :=
      Submodule.exists_mem_ne_zero_of_ne_bot (by rwa [Ne, Submodule.orthogonal_eq_bot_iff])
    have hh : ∀ P, (c.restrict K hK).HolAt 1 (c.form u) P := fun P => c.form_hol u P
    obtain ⟨v, -, hv⟩ := ht.forms (c.form u) hh
    rw [c.form_restrict hK] at hv
    have h1 : c.gram u u = c.gram (v : W) u := by
      unfold Curve.gram
      exact congrArg (fun f : c.C → ℂ => c.int fun P => f P * conj (c.form u P)) hv
    rw [hm, hm, Submodule.inner_right_of_mem_orthogonal v.2 hu] at h1
    exact hu0 (inner_self_eq_zero.1 h1)

end AbcNumberFields.Torelli
