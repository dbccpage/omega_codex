import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
namespace RiemannTorelliTheorems
open Set Module

variable [UptoAlbanese]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W}

omit [UptoAlbanese] [FiniteDimensional ℂ W] in
private lemma sum_map_cl (c : Curve Λ) (T : Multiset c.C) :
    (T.map c.cl).sum = ((c.sum T : W) : W ⧸ Λ) := by
  change (T.map ((QuotientAddGroup.mk' Λ) ∘ c.x)).sum = QuotientAddGroup.mk' Λ (T.map c.x).sum
  rw [← Multiset.map_map, map_multiset_sum]

omit [UptoAlbanese] [FiniteDimensional ℂ W] in
private lemma mem_image_iff (c : Curve Λ) (y : W) : y ∈ c.image ↔ (y : W ⧸ Λ) ∈ range c.cl := by
  simp only [Curve.image, Set.mem_range, Curve.cl]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, (QuotientAddGroup.eq_iff_sub_mem.2 hP).symm⟩
  · rintro ⟨P, hP⟩
    exact ⟨P, QuotientAddGroup.eq_iff_sub_mem.1 hP.symm⟩

omit [UptoAlbanese] [FiniteDimensional ℂ W] in
private lemma uncountable_points (c : Curve Λ) : Uncountable c.C := by
  obtain ⟨P⟩ : Nonempty c.C := inferInstance
  refine ⟨fun hC => ?_⟩
  have ht : (chartAt ℂ P).target.Countable := by
    rw [← (chartAt ℂ P).image_source_eq_target]
    exact (Set.to_countable _).image _
  have h1 := continuum_le_cardinal_of_isOpen ℂ (chartAt ℂ P).open_target
    ⟨_, (chartAt ℂ P).map_source (mem_chart_source ℂ P)⟩
  have h2 : Cardinal.mk (chartAt ℂ P).target ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 ht.to_subtype
  exact absurd (h1.trans h2) (not_le.2 Cardinal.aleph0_lt_continuum)

private lemma exists_sys [DiscreteTopology Λ] {c : Curve Λ} (h : c.Theory ⊤) (hm : c.Minimal) {g : ℕ}
    (hg : finrank ℂ W = g + 1) :
    ∃ M : Sys c.C (W ⧸ Λ) (g + 1), M.φ = c.cl ∧ ∀ a D, c.IsDiv 1 a D → M.k = c.aj D := by
  obtain ⟨Φ⟩ := Surf.exists_functionField₂ c.toSurf
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hg]; omega)
  have := uncountable_points c
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨K, hK, -⟩ := ((Curve.minimal_iff c).1 hm).exists_div Submodule.mem_top hw
  have hrr : Φ.V.PlacesRiemannRoch (g + 1) K := by
    have := h.rr Φ _ K hK
    rwa [finrank_top, hg] at this
  have hsum : ∀ D : c.C →₀ ℤ, (D.sum fun P n => n • c.cl P) = ((c.aj D : W) : W ⧸ Λ) := by
    intro D
    change _ = QuotientAddGroup.mk' Λ (D.sum fun P n => n • c.x P)
    rw [map_finsuppSum]
    simp only [map_zsmul]
    rfl
  have hi : Function.Injective c.cl := fun P Q e =>
    h.emb.1 P Q (QuotientAddGroup.eq_iff_sub_mem.1 e)
  have hj : sums c.cl (g + 1) = univ := by
    refine eq_univ_of_forall fun a => ?_
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨Q⟩ : Nonempty c.C := inferInstance
    obtain ⟨T, hT, hy⟩ :=
      h.jacobi (y - finrank ℂ (⊤ : Submodule ℂ W) • c.x Q) Submodule.mem_top Q
    refine ⟨T, by rw [hT, finrank_top, hg], ?_⟩
    rw [sum_map_cl, QuotientAddGroup.eq_iff_sub_mem]
    generalize finrank ℂ (⊤ : Submodule ℂ W) • c.x Q = z at hy
    convert hy using 1
    abel
  have ha : ∀ D : c.C →₀ ℤ, D.degree = 0 →
      ((∃ f ≠ 0, Φ.V.dv f = D) ↔ (D.sum fun P n => n • c.cl P) = 0) := by
    intro D hD
    rw [← Φ.isDiv_iff, h.abel D hD, hsum, QuotientAddGroup.eq_zero_iff]
  obtain ⟨M, hφ, hk, -⟩ := Φ.V.exists_sys hrr c.cl hi hj ha
  refine ⟨M, hφ, fun a D hD => ?_⟩
  rw [hk, hsum, QuotientAddGroup.eq_iff_sub_mem]
  obtain ⟨f, hf⟩ := Φ.exists_ratio hK hD.1
  have key : ∀ D' : c.C →₀ ℤ, f ∈ Φ.V.L (K + D') ↔ ∀ P, -D' P ≤ D P := by
    intro D'
    rw [Φ.mem_L_iff hK hf]
    refine forall_congr' fun P => ?_
    rw [hD.2 P, WithTop.coe_le_coe]
  obtain ⟨P₀⟩ : Nonempty c.C := inferInstance
  have hf0 : f ≠ 0 := by
    intro hf0
    have := (key (-(D + Finsupp.single P₀ 1))).1 (hf0 ▸ Submodule.zero_mem _) P₀
    simp at this
  have hE : 0 ≤ Φ.V.dv f + (K + -D) :=
    ((key (-D)).2 fun P => by simp).resolve_left hf0
  obtain ⟨T, hT⟩ := exists_multisetDivisor.2 hE
  have hdeg : T.card = 0 := by
    have h1 := multisetDivisor_degree T
    rw [hT, map_add, map_add, map_neg, Φ.V.deg f,
      Surf.IsDiv.degree_eq hK hD] at h1
    omega
  rw [Multiset.card_eq_zero.1 hdeg] at hT
  have hdv : Φ.V.dv f + K = D := by
    have h0 : divisorOfMultiset (0 : Multiset c.C) = 0 := by simp [divisorOfMultiset]
    calc Φ.V.dv f + K = Φ.V.dv f + (K + -D) + D := by abel
      _ = D := by rw [← hT, h0, zero_add]
  have hΛ : c.aj (Φ.V.dv f) ∈ Λ := (h.abel _ (Φ.V.deg f)).1 (Φ.isDiv_iff.2 ⟨f, hf0, rfl⟩)
  rw [← hdv, Curve.curve_abelJacobi_add]
  simpa using Λ.neg_mem hΛ

omit [UptoAlbanese] [FiniteDimensional ℂ W] in
private lemma theta_iff {c : Curve Λ} {s : W → ℂ} {κ : W} (hκ : c.RConst s κ) {g : ℕ}
    (hg : finrank ℂ W = g + 1) (y : W) :
    s y = 0 ↔ -(((y + κ : W)) : W ⧸ Λ) ∈ sums c.cl g := by
  rw [hκ.theta y]
  simp only [sums, sum_map_cl, hg, ← QuotientAddGroup.mk_neg]
  refine exists_congr fun T => and_congr ⟨fun h => by omega, fun h => by omega⟩ ?_
  rw [QuotientAddGroup.eq_iff_sub_mem, show c.sum T - -(y + κ) = y + c.sum T + κ by abel]

private lemma zeros_of_linearIndep [DiscreteTopology Λ] [Nontrivial W] {c : Curve Λ} {s : W → ℂ}
    {κ : W} (h : Level Λ 1 s) (hm : c.Minimal) (hκ : c.RConst s κ) (T : Finset c.C)
    (hT : T.card = finrank ℂ W) (hi : LinearIndepOn ℂ c.vel T) :
    c.Zeros 1 s (c.sum T.val + κ) T.val := by
  have hth : c.Theory ⊤ := hm.theory h
  have := uncountable_points c
  have hP : ∃ P, s (c.x P - (c.sum T.val + κ)) ≠ 0 := by
    by_contra hne
    simp only [not_exists, ne_eq, not_not] at hne
    have hall : ∀ P, P ∈ T := by
      intro P
      obtain ⟨T', hT', hl⟩ := (hκ.theta _).1 (hne P)
      have e := hth.rigid T (P ::ₘ T') hi (by rw [Multiset.card_cons, hT', hT]) (by
        convert hl using 1
        simp only [Curve.sum, Multiset.map_cons, Multiset.sum_cons]
        abel)
      rw [← Finset.mem_val, ← e]
      exact Multiset.mem_cons_self _ _
    have : Finite c.C := Set.finite_univ_iff.1 (T.finite_toSet.subset fun P _ => hall P)
    exact not_countable (α := c.C) inferInstance
  obtain ⟨Z, hZ⟩ := (c.exists_zeros h _).2 hP
  have hcard := (Curve.Zeros.eq_of_subset h ((Curve.minimal_iff c).1 hm) hZ Multiset.nodup_zero
    (by simp)).1
  rw [finrank_top] at hcard
  have e := hth.rigid T Z hi (by rw [hcard, hT]) (by
    convert hκ.zeros _ Z hZ using 1
    abel)
  rwa [e] at hZ

private lemma mem_of_forall_zero [DiscreteTopology Λ] [Nontrivial W] {c : Curve Λ} {s : W → ℂ}
    (h : Level Λ 1 s) (hm : c.Minimal) {κ : W} (hκ : c.RConst s κ) (a : W)
    (ha : ∀ y, s y = 0 → s (y + a) = 0) : a ∈ Λ := by
  obtain ⟨g, hg⟩ : ∃ g, finrank ℂ W = g + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  obtain ⟨M, hφ, -⟩ := exists_sys (hm.theory h) hm hg
  have key : ∀ b ∈ sums M.φ g, -(a : W ⧸ Λ) + b ∈ sums M.φ g := by
    rw [hφ]
    intro b hb
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    have h1 : s (-y - κ) = 0 := by
      rw [theta_iff hκ hg, show -y - κ + κ = -y by abel, QuotientAddGroup.mk_neg, neg_neg]
      exact hb
    have h2 := (theta_iff hκ hg _).1 (ha _ h1)
    have e : -(((-y - κ + a + κ : W)) : W ⧸ Λ) = -(a : W ⧸ Λ) + y := by
      rw [← QuotientAddGroup.mk_neg, show -(-y - κ + a + κ) = -a + y by abel]
      simp
    rwa [e] at h2
  obtain ⟨T, hT, hs⟩ := (M.mem_iff (r := 0) (m := g) (by omega) (-(a : W ⧸ Λ))).2 key
  rw [Multiset.card_eq_zero.1 hT] at hs
  rw [← QuotientAddGroup.eq_zero_iff]
  simpa using hs.symm

private lemma riemann : Riemann := by
  intro W _ _ _ Λ _ _ c s h hm
  obtain ⟨κ, hκ⟩ := Curve.exists_riemannConstant h hm
  exact ⟨κ, hκ, fun T hT hi => zeros_of_linearIndep h hm hκ T hT hi,
    fun a ha => mem_of_forall_zero h hm hκ a ha⟩

private lemma torelliLaw (hθ : HasTheta) : TorelliLaw := by
  intro W _ _ _ Λ c c' hΛ hm hm'
  have : DiscreteTopology Λ := hΛ.1
  rcases subsingleton_or_nontrivial W with hW | hW
  · have hall : ∀ (d : Curve Λ) y, y ∈ d.image := fun d y =>
      ⟨Classical.arbitrary _, by rw [Subsingleton.elim (y - d.x _) 0]; exact Λ.zero_mem⟩
    exact ⟨0, Or.inl (Set.ext fun y => iff_of_true (hall _ _) ⟨y, hall _ _, add_zero y⟩)⟩
  obtain ⟨s, hs⟩ := hθ W Λ hΛ
  have h := hs.level
  obtain ⟨g, hg⟩ : ∃ g, finrank ℂ W = g + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  obtain ⟨κ, hκ⟩ := Curve.exists_riemannConstant h hm
  obtain ⟨κ', hκ'⟩ := Curve.exists_riemannConstant h hm'
  obtain ⟨M, hφ, -⟩ := exists_sys (hm.theory h) hm hg
  obtain ⟨M', hφ', -⟩ := exists_sys (hm'.theory h) hm' hg
  have hc : ∀ b, b ∈ sums M'.φ g ↔ b - ((κ - κ' : W) : W ⧸ Λ) ∈ sums M.φ g := by
    intro b
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [hφ, hφ']
    have e1 := theta_iff hκ' hg (-y - κ')
    have e2 := theta_iff hκ hg (-y - κ')
    rw [show -y - κ' + κ' = -y by abel, QuotientAddGroup.mk_neg, neg_neg] at e1
    have e3 : -(((-y - κ' + κ : W)) : W ⧸ Λ) = (y : W ⧸ Λ) - ((κ - κ' : W) : W ⧸ Λ) := by
      rw [← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_sub]
      congr 1
      abel
    rw [← e1, e2, e3]
  obtain ⟨e, he⟩ := M.martens M' hc
  rw [hφ, hφ'] at he
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective e
  rcases he with he | he
  · refine ⟨e, Or.inl (Set.ext fun y => ?_)⟩
    rw [mem_image_iff, he]
    constructor
    · rintro ⟨u, hu, huy⟩
      simp only at huy
      refine ⟨y - e, (mem_image_iff c _).2 ?_, sub_add_cancel y e⟩
      rw [QuotientAddGroup.mk_sub, ← huy]
      simpa using hu
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (mem_image_iff c u).1 hu, by simp⟩
  · refine ⟨e, Or.inr (Set.ext fun y => ?_)⟩
    rw [mem_image_iff, he]
    constructor
    · rintro ⟨u, hu, huy⟩
      simp only at huy
      refine ⟨e - y, (mem_image_iff c _).2 ?_, sub_sub_cancel e y⟩
      rw [QuotientAddGroup.mk_sub, ← huy, sub_sub_cancel]
      exact hu
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (mem_image_iff c u).1 hu, by simp⟩

end RiemannTorelliTheorems

open RiemannTorelliTheorems in
theorem riemannTorelliLemmas_holds : RiemannTorelliLemmasOf := by
  intro _
  exact ⟨fun h hm => exists_sys h hm, riemann, torelliLaw⟩

end AbcNumberFields.Torelli
