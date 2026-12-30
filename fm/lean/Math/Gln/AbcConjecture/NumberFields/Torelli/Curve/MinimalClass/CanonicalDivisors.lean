import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter
open scoped InnerProductSpace ComplexConjugate
open Module (finrank)

namespace CanonicalDivisorsOfCurve

variable [UptoAbelIf] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W}

omit [UptoAbelIf] [DiscreteTopology Λ] in
private lemma eq_zero_of_form (hm : c.MinimalIn K) {w : W} (hw : w ∈ K)
    (h0 : c.form w =ᶠ[cofinite] 0) : w = 0 := by
  have e := hm w w
  rw [(Submodule.starProjection_eq_self_iff).2 hw] at e
  have : c.gram w w = 0 := by
    unfold Curve.gram
    rw [Surf.int_congr (S := c.toSurf) (k := fun _ => 0) (h0.mono fun P hP => by simp [hP])]
    exact Surf.int_zero
  rw [this] at e
  exact inner_self_eq_zero.1 e.symm

private lemma exists_div (hm : c.MinimalIn K) {w : W} (hw : w ∈ K) (h0 : w ≠ 0) :
    ∃ D, c.IsDiv 1 (c.form w) D ∧ 0 ≤ D := by
  have hmer : c.IsMeromorphicTensor 1 (c.form w) := fun P => (c.form_hol w P).merAt
  rcases hmer.zero_or_div with h | ⟨D, hD⟩
  · exact absurd (eq_zero_of_form hm hw h) h0
  · refine ⟨D, hD, fun P => ?_⟩
    have h1 := (c.form_hol w P).ord_nonneg
    rw [hD.2 P] at h1
    simpa using (WithTop.coe_le_coe.1 h1 : (0 : ℤ) ≤ D P)

private lemma finite_velocity_mem (hm : c.MinimalIn K) {V : Submodule ℂ W}
    (hV : finrank ℂ V < finrank ℂ K) : {P | c.vel P ∈ V}.Finite := by
  have h1 : finrank ℂ (V ⊓ K : Submodule ℂ W) + finrank ℂ ((V ⊓ K)ᗮ ⊓ K : Submodule ℂ W) =
      finrank ℂ K := Submodule.finrank_add_inf_finrank_orthogonal inf_le_right
  have h2 : finrank ℂ (V ⊓ K : Submodule ℂ W) ≤ finrank ℂ V := Submodule.finrank_mono inf_le_left
  have hne : ((V ⊓ K)ᗮ ⊓ K : Submodule ℂ W) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨D, hD, -⟩ := exists_div hm (Submodule.mem_inf.1 hw).2 h0
  refine D.support.finite_toSet.subset fun P hP => ?_
  have hz : c.form w P = 0 :=
    (Submodule.mem_orthogonal' _ _).1 (Submodule.mem_inf.1 hw).1 (c.vel P)
      (Submodule.mem_inf.2 ⟨hP, hm.velocity_mem_of_minimalIn P⟩)
  have h3 := ((c.form_hol w P).ord_pos_iff).2 hz
  rw [hD.2 P] at h3
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  exact (WithTop.coe_lt_coe.1 h3).ne'

open Classical in
private lemma exists_insert_linearIndepOn (hm : c.MinimalIn K) {O : Set c.C} (hO : O.Infinite)
    (S : Finset c.C)
    (hS : ∀ T ⊆ S, T.card ≤ finrank ℂ K → LinearIndepOn ℂ c.vel (T : Set c.C)) :
    ∃ P ∈ O, P ∉ S ∧
      ∀ T ⊆ insert P S, T.card ≤ finrank ℂ K → LinearIndepOn ℂ c.vel (T : Set c.C) := by
  set B : Set c.C := ⋃ T ∈ S.powerset.filter (fun T => T.card < finrank ℂ K),
    {P | c.vel P ∈ Submodule.span ℂ (c.vel '' (T : Set c.C))} with hBdef
  have hB : B.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun T hT => finite_velocity_mem hm ?_
    have hT' := (Finset.mem_filter.1 hT).2
    calc finrank ℂ (Submodule.span ℂ (c.vel '' (T : Set c.C)))
        ≤ (T.image c.vel).card := by
          rw [← Finset.coe_image]; exact finrank_span_finset_le_card _
      _ ≤ T.card := Finset.card_image_le
      _ < _ := hT'
  obtain ⟨P, hPO, hP⟩ := (hO.sdiff (hB.union S.finite_toSet)).nonempty
  simp only [Set.mem_union, not_or, Finset.mem_coe] at hP
  refine ⟨P, hPO, hP.2, fun T hT hc => ?_⟩
  by_cases hPT : P ∈ T
  · have hsub : T.erase P ⊆ S := fun Q hQ => by
      rcases Finset.mem_insert.1 (hT (Finset.mem_of_mem_erase hQ)) with h | h
      · exact absurd h (Finset.ne_of_mem_erase hQ)
      · exact h
    have hcard : (T.erase P).card < finrank ℂ K := by
      rw [Finset.card_erase_of_mem hPT]
      have := Finset.card_pos.2 ⟨P, hPT⟩
      omega
    rw [← Finset.insert_erase hPT, Finset.coe_insert]
    refine (linearIndepOn_insert (by simp)).2 ⟨hS _ hsub hcard.le, fun h => hP.1 ?_⟩
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hcard⟩) h
  · exact hS T (fun Q hQ => (Finset.mem_insert.1 (hT hQ)).resolve_left
      (fun h : Q = P => hPT (h ▸ hQ))) hc

private lemma general_of_minimalIn (hm : c.MinimalIn K) : c.General (finrank ℂ K) := by
  classical
  intro O T₀ N hO h₀
  induction N with
  | zero =>
    exact ⟨∅, by simp, by simp, by simp, fun T hT hc => h₀ T (by simpa using hT) hc⟩
  | succ N ih =>
    obtain ⟨T₁, hO₁, hc₁, hd₁, hg₁⟩ := ih
    obtain ⟨P, hPO, hPS, hg⟩ := exists_insert_linearIndepOn hm hO (T₀ ∪ T₁) fun T hT hc =>
      hg₁ T (by rw [← Finset.coe_union]; exact Finset.coe_subset.2 hT) hc
    refine ⟨insert P T₁, ?_, ?_, ?_, fun T hT hc => hg T ?_ hc⟩
    · intro Q hQ
      rcases Finset.mem_insert.1 hQ with rfl | h
      exacts [hPO, hO₁ h]
    · rw [Finset.card_insert_of_notMem (fun h => hPS (Finset.mem_union_right _ h)), hc₁]
    · exact Finset.disjoint_insert_right.2 ⟨fun h => hPS (Finset.mem_union_left _ h), hd₁⟩
    · intro Q hQ
      have := hT hQ
      simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff, Finset.mem_coe] at this
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto

private lemma l_sub_add_card (hf : c.AllForms K) (hm : c.MinimalIn K) (Φ : c.MeromorphicFunctionField₃) {a : c.C → ℂ}
    {D : c.C →₀ ℤ} (ha : c.IsDiv 1 a D) {T : Finset c.C} (hT : LinearIndepOn ℂ c.vel T) :
    Φ.V.l (D - divisorOfMultiset T.val) + T.card = finrank ℂ K := by
  classical
  have hne := ha.eventually_ne
  have uniq : ∀ f g : Φ.F, (fun P => Φ.r f P * a P) =ᶠ[cofinite] (fun P => Φ.r g P * a P) →
      f = g := fun f g h =>
    Φ.eq_of_r ((h.and hne).mono fun P hP => mul_right_cancel₀ hP.2 hP.1)
  have ex : ∀ w : W, ∃ f : Φ.F, c.form w =ᶠ[cofinite] fun P => Φ.r f P * a P :=
    fun w => Φ.exists_ratio ha fun P => (c.form_hol w P).merAt
  choose F hF using ex
  have Fadd : ∀ v w, F (v + w) = F v + F w := by
    intro v w
    refine uniq _ _ ?_
    filter_upwards [hF (v + w), hF v, hF w, Φ.add (F v) (F w)] with P h1 h2 h3 h4
    rw [← h1, h4, Pi.add_apply, add_mul, ← h2, ← h3]
    simp [Curve.form]
  have Fsmul : ∀ (t : ℝ) w, F ((t : ℂ) • w) = (t : ℂ) • F w := by
    intro t w
    refine uniq _ _ ?_
    filter_upwards [hF ((t : ℂ) • w), hF w, Φ.r_smul (t : ℂ) (F w)] with P h1 h2 h3
    rw [← h1, h3, mul_assoc, ← h2]
    simp [Curve.form]
  have one_le : ∀ x : WithTop ℤ, 0 < x → 1 ≤ x := by
    intro x hx
    induction x using WithTop.recTopCoe with
    | top => exact le_top
    | coe n => exact WithTop.coe_le_coe.2 (WithTop.coe_lt_coe.1 hx)
  have memL : ∀ w, F w ∈ Φ.V.L (D - divisorOfMultiset T.val) ↔ ∀ P ∈ T, c.form w P = 0 := by
    intro w
    rw [sub_eq_add_neg, Φ.mem_L_iff ha (hF w)]
    constructor
    · intro h P hP
      have h1 := h P
      rw [Finsupp.neg_apply, neg_neg, multisetDivisor_apply, Multiset.count_eq_one_of_mem T.nodup hP] at h1
      exact ((c.form_hol w P).ord_pos_iff).1 (lt_of_lt_of_le (by norm_num) h1)
    · intro h P
      rw [Finsupp.neg_apply, neg_neg, multisetDivisor_apply]
      by_cases hP : P ∈ T
      · rw [Multiset.count_eq_one_of_mem T.nodup hP]
        exact one_le _ (((c.form_hol w P).ord_pos_iff).2 (h P hP))
      · rw [Multiset.count_eq_zero.2 hP]
        exact (c.form_hol w P).ord_nonneg
  set S : Submodule ℂ W := Submodule.span ℂ (c.vel '' (T : Set c.C)) with hSdef
  have hSK : S ≤ K := Submodule.span_le.2 (by rintro _ ⟨P, -, rfl⟩; exact hm.velocity_mem_of_minimalIn P)
  have hdim := Submodule.finrank_add_inf_finrank_orthogonal hSK
  have hS : finrank ℂ S = T.card := by
    rw [hSdef, Set.image_eq_range, finrank_span_eq_card hT]
    simp
  have orth : ∀ w, w ∈ Sᗮ ↔ ∀ P ∈ T, c.form w P = 0 := by
    intro w
    rw [Submodule.mem_orthogonal']
    constructor
    · intro h P hP
      exact h _ (Submodule.subset_span ⟨P, hP, rfl⟩)
    · intro h u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨P, hP, rfl⟩ := hx
        exact h P hP
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul t x _ hx => rw [inner_smul_right, hx, mul_zero]
  let G : ↥(Sᗮ ⊓ K) →ₗ[ℝ] Φ.V.L (D - divisorOfMultiset T.val) :=
    { toFun := fun w => ⟨F w, (memL w).2 ((orth w).1 (Submodule.mem_inf.1 w.2).1)⟩
      map_add' := fun v w => Subtype.ext (Fadd v w)
      map_smul' := fun t w => Subtype.ext (by
        simpa only [Submodule.coe_smul_of_tower, RingHom.id_apply, ← Complex.coe_smul]
          using Fsmul t w) }
  have hinj : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).2 fun w hw => ?_
    have h0 : F w = 0 := congrArg Subtype.val hw
    refine Subtype.ext (eq_zero_of_form hm (Submodule.mem_inf.1 w.2).2 ?_)
    filter_upwards [hF w] with P hP
    rw [hP, h0, Φ.r_zero]
    simp
  have hsurj : Function.Surjective G := by
    rintro ⟨f, hfL⟩
    by_cases hf0 : f = 0
    · exact ⟨0, by rw [map_zero]; exact Subtype.ext hf0.symm⟩
    obtain ⟨b, hbn, hbd, hbr⟩ := Φ.exists_tensor ha hf0
    have hfL' := hfL
    rw [sub_eq_add_neg, Φ.mem_L_iff ha hbr] at hfL'
    have hhol : ∀ P, c.HolAt 1 b P := fun P => hbn.2 P (le_trans (by
      rw [Finsupp.neg_apply, neg_neg, multisetDivisor_apply]; exact_mod_cast Nat.zero_le _) (hfL' P))
    obtain ⟨w, hwK, rfl⟩ := hf b hhol
    have hFw : F w = f := uniq _ _ ((hF w).symm.trans hbr)
    have hw : w ∈ Sᗮ ⊓ K := Submodule.mem_inf.2 ⟨(orth w).2 ((memL w).1 (hFw ▸ hfL)), hwK⟩
    exact ⟨⟨w, hw⟩, Subtype.ext hFw⟩
  have e := (LinearEquiv.ofBijective G ⟨hinj, hsurj⟩).finrank_eq
  rw [finrank_real_of_complex, finrank_real_of_complex] at e
  have hl : Φ.V.l (D - divisorOfMultiset T.val) = finrank ℂ ↥(Sᗮ ⊓ K) := by
    unfold Places.l
    omega
  omega

end CanonicalDivisorsOfCurve

open CanonicalDivisorsOfCurve in
theorem canonicalDivisorLemmas_holds : CanonicalDivisorLemmasOf := by
  intro _
  exact ⟨fun hm _ hw h0 => exists_div hm hw h0, fun hm => general_of_minimalIn hm,
    fun hf hm Φ _ _ ha _ hT => l_sub_add_card hf hm Φ ha hT⟩

end AbcNumberFields.Torelli
