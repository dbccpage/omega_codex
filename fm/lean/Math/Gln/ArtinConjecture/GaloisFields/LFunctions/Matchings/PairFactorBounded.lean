import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.StepStatement
import Gln.ArtinConjecture.GaloisFields.LFunctions.ContourWeights.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.ContourContinuity
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ContourIntegrability
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGaloisProofs.ContourWeightMass
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {Q : ℝ} {M : Set B.Form}

def q (W : TowerWithFamilies B) (i : W.Fam) (e t : ℝ) : ℂ := ((W.ι i + e : ℝ) : ℂ) + t * I

def IsOccurringKindShift (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form) (κ : Kind B) (e : ℝ) : Prop :=
  IsAdmissibleKind W c i M κ ∧ (e = 0 ∨ ∃ π, κ = .inl π ∧ π ∈ M ∧ e = bb W i)

lemma not_both_mem_choice_of_zero (g : Gd W c i Q) (hM : Choice W c i M) {π π₁ : B.Form} (p : W.Pool c i π) (p₁ : W.Pool c i π₁)
    {u : ℂ} (hz : IsZeroInRegion W c i π π₁ u) : ¬(π ∈ M ∧ π₁ ∈ M) := by
  rintro ⟨hm, hm₁⟩
  obtain ⟨π₂, z, hc⟩ := hM.2 π₁ hm₁
  obtain ⟨-, p₂, -⟩ := id hc
  have h := g.flip _ _ _ p p₁ hz
  have h' := g.flip _ _ _ p₂ p₁ (g.coupleIsZeroInRegion _ _ _ hc)
  obtain ⟨rfl, -⟩ := g.uniq _ _ _ _ _ p₁ p p₂ h h'
  exact (hM.1 _ _ _ hc).1 hm hm₁

lemma DD_ne_zero_on_contours (g : Gd W c i Q) (ax : W.Ax c) (hM : Choice W c i M) {π π₁ : B.Form} (p : W.Pool c i π)
    (p₁ : W.Pool c i π₁) {u : ℂ} (hr : |u.re| ≤ qq W i) (hi : |u.im| ≤ 7 * W.H c i) (hL : 1 ≤ W.𝓛 i)
    (h : u.re = 0 ∨ (π ∈ M ∧ π₁ ∈ M)) : W.DD π π₁ u ≠ 0 := by
  intro h0
  rcases h with h | h
  · obtain ⟨K, K0, hb⟩ := ax.a4.brumleyBound₂
    have hu : u = (u.im : ℂ) * I := by apply Complex.ext <;> simp [h]
    have := hb π π₁ p.1 p₁.1 u.im
    rw [← hu, h0, norm_zero] at this
    have c1 := (ax.a4.rank π).2
    have c2 := (ax.a4.rank π₁).2
    have c1' : (1 : ℝ) ≤ B.cond π := by exact_mod_cast c1
    have c2' : (1 : ℝ) ≤ B.cond π₁ := by exact_mod_cast c2
    have : 0 < K * (B.cond π * B.cond π₁ * (1 + |u.im|) : ℝ) ^ (-c.C) := by positivity
    linarith
  · refine not_both_mem_choice_of_zero g hM p p₁ (u := u) ⟨by linarith [g.big], ?_, h0⟩ h
    have := (abs_le.1 hr).1
    have h3 : qq W i ≤ W.𝓛 i ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    linarith

lemma inv_cont (g : Gd W c i Q) (ax : W.Ax c) (hs : ArtinGaloisProofs.LoneResidue.Sm W c i) (hM : Choice W c i M) {π π₁ : B.Form}
    (p : W.Pool c i π) (p₁ : W.Pool c i π₁) {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℂ} (hu : Continuous u)
    (hr : ∀ x ∈ D, |(u x).re| ≤ qq W i ∧ |(u x).im| ≤ 7 * W.H c i ∧ ((u x).re = 0 ∨ (π ∈ M ∧ π₁ ∈ M))) :
    ContinuousOn (fun x => (W.DL π π₁ (u x))⁻¹) D := by
  have hL : 1 ≤ W.𝓛 i := by linarith [hs.L2]
  have hι := hs.ιy
  have hy : c.y = c.ϑ / 20 := rfl
  have hq : qq W i ≤ W.ι i := by
    refine ArtinGaloisProofs.LoneResidue.small_pow hs _ ?_
    norm_num
  have := hs.ι0
  have := hs.ι1
  have th := ArtinGaloisProofs.LoneResidue.th_pos c
  have th1 := ArtinGaloisProofs.LoneResidue.th_le c
  have hd : ContinuousOn (fun x => (W.DD π π₁ (u x))⁻¹) D := by
    refine ((ax.a4.hol π π₁ p.1 p₁.1).continuousOn.comp hu.continuousOn fun x hx => ?_).inv₀ fun x hx =>
      DD_ne_zero_on_contours g ax hM p p₁ (hr x hx).1 (hr x hx).2.1 hL (hr x hx).2.2
    have := (abs_le.1 (hr x hx).1).1
    show -c.ϑ ≤ (u x).re
    linarith
  by_cases e : π = π₁
  · subst e
    simp only [inv_DL_self]
    refine hd.mul (hu.continuousOn.div (hu.continuousOn.add continuousOn_const) fun x hx h => ?_)
    have h1 := congrArg Complex.re h
    have := (abs_le.1 (hr x hx).1).1
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h1
    linarith
  · simp only [DL_eq_DD_of_ne e]
    exact hd

lemma rng_abs {κ : Kind B} {t : ℝ} (h : t ∈ rng W c i κ) : |t| ≤ 3 * W.H c i := by
  match κ, h with
  | .inl _, h => exact abs_le.2 ⟨by linarith [h.1], h.2⟩
  | .inr (_, _, _), h => exact h.1

lemma rng_compact (κ : Kind B) : IsCompact (rng W c i κ) := by
  match κ with
  | .inl _ => exact isCompact_Icc
  | .inr (p, p', z) =>
    have e : rng W c i (.inr (p, p', z)) =
        Set.Icc (-(3 * W.H c i)) (3 * W.H c i) ∩ Set.Icc (z.im - 3 * W.H c i) (z.im + 3 * W.H c i) := by
      ext t
      simp only [rng, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc, abs_le]
      constructor <;> intro h <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    rw [e]
    exact isCompact_Icc.inter isCompact_Icc

lemma mem_q (g : Gd W c i Q) (hM : Choice W c i M) {κ : Kind B} {e t : ℝ} (h : IsOccurringKindShift W c i M κ e)
    (ht : t ∈ rng W c i κ) : ∀ a ∈ kindPointMembers (κ, q W i e t),
    W.Pool c i a.1 ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ W.ι i + bb W i ∧ |a.2.im| ≤ 3 * W.H c i := by
  have := g.e0
  have := g.eb
  match κ, h, ht with
  | .inl π, ⟨hk, he⟩, ht =>
    have h' := rng_abs ht
    simp only [kindPointMembers, List.mem_singleton, forall_eq]
    refine ⟨hk, ?_, ?_, by simpa [q] using h'⟩ <;> rcases he with he | ⟨-, -, -, he⟩ <;> simp [q, he] <;> linarith
  | .inr (p, p', w), ⟨hk, he⟩, ht =>
    rcases he with he | ⟨_, he, -⟩
    · have e1 : ((.inr (p, p', w) : Kind B), q W i e t) = pt W i M (.inr (p, p', w)) t := by simp [q, pt, he]
      rw [e1]
      exact mem_facts g hM ⟨hk, t, ht, rfl⟩
    · simp at he

def den (W : TowerWithFamilies B) (ξ ξ₁ : KindPoint B) : ℂ := (ContinuedListDirichletProduct W (kindPointMembers ξ) (hmL ξ₁) 0)⁻¹

lemma den_bdd (g : Gd W c i Q) (ax : W.Ax c) (hs : ArtinGaloisProofs.LoneResidue.Sm W c i) (hM : Choice W c i M) {κ κ₁ : Kind B}
    {e e₁ : ℝ} (h : IsOccurringKindShift W c i M κ e) (h₁ : IsOccurringKindShift W c i M κ₁ e₁) :
    ∃ K : ℝ, ∀ t ∈ rng W c i κ, ∀ t₁ ∈ rng W c i κ₁, ‖den W (κ, q W i e t) (κ₁, q W i e₁ t₁)‖ ≤ K := by
  have good : ∀ {κ e}, IsOccurringKindShift W c i M κ e → (∃ ρ, κ = .inl ρ ∧ ρ ∈ M ∧ e = 0) ∨
      ∀ t ∈ rng W c i κ, OnC W c i M (κ, q W i e t) := by
    rintro (π | ⟨p, p', w⟩) e ⟨hk, he⟩
    · by_cases hm : π ∈ M
      · rcases he with he | ⟨π', he', -, he⟩
        · exact Or.inl ⟨π, rfl, hm, he⟩
        · exact Or.inr fun t ht => ⟨hk, t, ht, by simp [q, pt, hm, he, bb]⟩
      · rcases he with he | ⟨π', he', hm', -⟩
        · exact Or.inr fun t ht => ⟨hk, t, ht, by simp [q, pt, hm, he]⟩
        · rw [Sum.inl.injEq] at he'
          exact absurd (he' ▸ hm') hm
    · rcases he with he | ⟨π', he', -⟩
      · exact Or.inr fun t ht => ⟨hk, t, ht, by simp [q, pt, he]⟩
      · simp at he'
  have := g.e0
  have := g.eb
  have := g.bq
  have := g.H1
  suffices H : (∃ ρ, (κ = .inl ρ ∧ ρ ∈ M ∧ e = 0) ∨ (κ₁ = .inl ρ ∧ ρ ∈ M ∧ e₁ = 0)) →
      ContinuousOn (fun x : ℝ × ℝ => den W (κ, q W i e x.1) (κ₁, q W i e₁ x.2)) (rng W c i κ ×ˢ rng W c i κ₁) by
    have hc := (rng_compact (W := W) (c := c) (i := i) κ).prod (rng_compact (W := W) (c := c) (i := i) κ₁)
    rcases good h with ⟨ρ, hρ⟩ | a
    · obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn (H ⟨ρ, Or.inl hρ⟩)
      exact ⟨K, fun t ht t₁ ht₁ => hK (t, t₁) ⟨ht, ht₁⟩⟩
    rcases good h₁ with ⟨ρ, hρ⟩ | a₁
    · obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn (H ⟨ρ, Or.inr hρ⟩)
      exact ⟨K, fun t ht t₁ ht₁ => hK (t, t₁) ⟨ht, ht₁⟩⟩
    exact ⟨Q ^ 4, fun t ht t₁ ht₁ => den_le g hM (a t ht) (a₁ t₁ ht₁)⟩
  intro hρ
  have key : ∀ (a : B.Form) (za : ℂ) (b : B.Form) (zb : ℂ),
      (∀ t ∈ rng W c i κ, (a, ((W.ι i + e : ℝ) : ℂ) + za + t * I) ∈ kindPointMembers (κ, q W i e t)) →
      (∀ t ∈ rng W c i κ₁, (b, ((W.ι i + e₁ : ℝ) : ℂ) + zb + t * I) ∈ kindPointMembers (κ₁, q W i e₁ t)) →
      (e + za.re = e₁ + zb.re ∨ (a ∈ M ∧ b ∈ M)) →
      ContinuousOn (fun x : ℝ × ℝ => (W.DL a b ((((W.ι i + e : ℝ) : ℂ) + za + x.1 * I) -
        (((W.ι i + e₁ : ℝ) : ℂ) + zb + x.2 * I)))⁻¹) (rng W c i κ ×ˢ rng W c i κ₁) := by
    intro a za b zb ha hb hab
    by_cases hne : (rng W c i κ ×ˢ rng W c i κ₁).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      refine inv_cont g ax hs hM (mem_q g hM h hx₀.1 _ (ha _ hx₀.1)).1 (mem_q g hM h₁ hx₀.2 _ (hb _ hx₀.2)).1
        (by fun_prop) fun x hx => ?_
      obtain ⟨-, a1, a2, a3⟩ := mem_q g hM h hx.1 _ (ha _ hx.1)
      obtain ⟨-, b1, b2, b3⟩ := mem_q g hM h₁ hx.2 _ (hb _ hx.2)
      have A := abs_le.1 a3
      have B' := abs_le.1 b3
      simp at a1 a2 b1 b2 A B'
      refine ⟨?_, ?_, hab.imp_left fun h => ?_⟩
      · rw [abs_le]; constructor <;> simp <;> linarith
      · rw [abs_le]; constructor <;> simp <;> linarith
      · simp; linarith
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact continuousOn_empty _
  have st : ∀ x, B.star (B.star x) = x := g.ss
  obtain ⟨ρ, ⟨rfl, hm, rfl⟩ | ⟨rfl, hm, rfl⟩⟩ := hρ
  · match κ₁, h₁ with
    | .inl σ, ⟨hk, he⟩ =>
      refine (key ρ 0 σ 0 (by simp [kindPointMembers, q]) (by simp [kindPointMembers, q])
        (by rcases he with he | ⟨π, hπ, hσ, -⟩
            · simp [he]
            · exact Or.inr ⟨hm, (Sum.inl.inj hπ) ▸ hσ⟩)).congr fun x _ => ?_
      simp [den, ContinuedListDirichletProduct, hmL, kindPointMembers, st, q]
      ring_nf
    | .inr (p, p', w), ⟨hk, he⟩ =>
      have he : e₁ = 0 := he.resolve_right (by simp)
      have := (key ρ 0 p 0 (by simp [kindPointMembers, q]) (by simp [kindPointMembers, q]) (by simp [he])).mul
        (key ρ 0 p' (-w) (by simp [kindPointMembers, q]) (by simp [kindPointMembers, q]; intros; right; ring) (Or.inr ⟨hm, hk.2⟩))
      refine this.congr fun x _ => ?_
      simp [den, ContinuedListDirichletProduct, hmL, kindPointMembers, st, q, he, mul_comm]
      ring_nf
  · match κ, h with
    | .inl σ, ⟨hk, he⟩ =>
      refine (key σ 0 ρ 0 (by simp [kindPointMembers, q]) (by simp [kindPointMembers, q])
        (by rcases he with he | ⟨π, hπ, hσ, -⟩
            · simp [he]
            · exact Or.inr ⟨(Sum.inl.inj hπ) ▸ hσ, hm⟩)).congr fun x _ => ?_
      simp [den, ContinuedListDirichletProduct, hmL, kindPointMembers, st, q]
      ring_nf
    | .inr (p, p', w), ⟨hk, he⟩ =>
      have he : e = 0 := he.resolve_right (by simp)
      have := (key p 0 ρ 0 (by simp [kindPointMembers, q]) (by simp [kindPointMembers, q]) (by simp [he])).mul
        (key p' (-w) ρ 0 (by simp [kindPointMembers, q]; intros; right; ring) (by simp [kindPointMembers, q]) (Or.inr ⟨hk.2, hm⟩))
      refine this.congr fun x _ => ?_
      simp [den, ContinuedListDirichletProduct, hmL, kindPointMembers, st, q, he, mul_comm]
      ring_nf

lemma groupPairFactor_eq_mul_den (hss : ∀ x, B.star (B.star x) = x) (ξ ξ₁ : KindPoint B) : pfG W 0 ξ ξ₁ =
    ContinuedListDirichletProduct W (hmL ξ) (hmL ξ₁) 0 * ContinuedListDirichletProduct W (kindPointMembers ξ) (kindPointMembers ξ₁) 0 * den W ξ ξ₁ * den W ξ₁ ξ := by
  rcases ξ with ⟨π | ⟨p, p', w⟩, s⟩ <;> rcases ξ₁ with ⟨π₁ | ⟨q₁, q₁', v⟩, s₁⟩ <;>
    simp only [pfG, den, ContinuedListDirichletProduct, hmL, kindPointMembers, TowerWithFamilies.pf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hss, mul_inv, ← sub_eq_add_neg, zero_add, zero_sub] <;>
    ring_nf

lemma exists_norm_groupPairFactor_le (g : Gd W c i Q) (ax : W.Ax c) (hs : ArtinGaloisProofs.LoneResidue.Sm W c i) (hM : Choice W c i M) {κ κ₁ : Kind B}
    {e e₁ : ℝ} (h : IsOccurringKindShift W c i M κ e) (h₁ : IsOccurringKindShift W c i M κ₁ e₁) :
    ∃ K : ℝ, ∀ t ∈ rng W c i κ, ∀ t₁ ∈ rng W c i κ₁, ‖pfG W 0 (κ, q W i e t) (κ₁, q W i e₁ t₁)‖ ≤ K := by
  obtain ⟨K, hK⟩ := den_bdd g ax hs hM h h₁
  obtain ⟨K', hK'⟩ := den_bdd g ax hs hM h₁ h
  have := g.ba
  have := g.e0
  have := g.H1
  refine ⟨Q ^ 4 * Q ^ 4 * K * K', fun t ht t₁ ht₁ => ?_⟩
  set ξ : KindPoint B := (κ, q W i e t) with hξ
  set ξ₁ : KindPoint B := (κ₁, q W i e₁ t₁) with hξ₁
  have n1 : ‖ContinuedListDirichletProduct W (hmL ξ) (hmL ξ₁) 0‖ ≤ Q ^ 4 := by
    refine norm_listPairProduct_le_pow_four g _ _ (by simpa [hmL] using length_members_le_two₂ ξ) (by simpa [hmL] using length_members_le_two₂ ξ₁) ?_
    simp only [hmL, List.forall_mem_map]
    intro a ha b hb
    obtain ⟨pa, a1, a2, a3⟩ := mem_q g hM h ht a ha
    obtain ⟨pb, b1, b2, b3⟩ := mem_q g hM h₁ ht₁ b hb
    rw [g.ss]
    have := abs_le.1 a3
    have := abs_le.1 b3
    refine g.up _ _ (g.star _ pa) pb _ ?_ ?_ ?_
    · rw [abs_of_nonpos (by simp; linarith)]; simp; linarith
    · rw [abs_of_nonpos (by simp; linarith)]; simp; linarith
    · rw [abs_le]; constructor <;> simp <;> linarith
  have n2 : ‖ContinuedListDirichletProduct W (kindPointMembers ξ) (kindPointMembers ξ₁) 0‖ ≤ Q ^ 4 := by
    refine norm_listPairProduct_le_pow_four g _ _ (length_members_le_two₂ ξ) (length_members_le_two₂ ξ₁) ?_
    intro a ha b hb
    obtain ⟨pa, a1, a2, a3⟩ := mem_q g hM h ht a ha
    obtain ⟨pb, b1, b2, b3⟩ := mem_q g hM h₁ ht₁ b hb
    have := abs_le.1 a3
    have := abs_le.1 b3
    refine g.up _ _ pa (g.star _ pb) _ ?_ ?_ ?_
    · rw [abs_of_nonneg (by simp; linarith)]; simp; linarith
    · rw [abs_of_nonneg (by simp; linarith)]; simp; linarith
    · rw [abs_le]; constructor <;> simp <;> linarith
  have k0 : 0 ≤ K := (norm_nonneg _).trans (hK t ht t₁ ht₁)
  have q0 := g.Q0.le
  rw [groupPairFactor_eq_mul_den g.ss, norm_mul, norm_mul, norm_mul]
  refine mul_le_mul (mul_le_mul (mul_le_mul n1 n2 (norm_nonneg _) (pow_nonneg q0 4)) (hK t ht t₁ ht₁)
    (norm_nonneg _) (by positivity)) (hK' t₁ ht₁ t ht) (norm_nonneg _) (by positivity)

end ArtinGaloisProofs.ContourIntegrability
