import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchingCount
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {M : Set B.Form}

theorem prod_prod_swap {α : Type} (f : α → α → ℂ) (l l' : List α) :
    (l.map fun a => (l'.map fun b => f a b).prod).prod =
      (l'.map fun b => (l.map fun a => f a b).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, List.prod_map_mul]

theorem prod_lt {m : ℕ} {J : Type} [LinearOrder J] (e : Fin m → J) (he : Function.Injective e)
    (f : Fin m → Fin m → ℂ) (hf : ∀ a b, f a b = f b a) :
    (∏ a, ∏ b, if e a < e b then f a b else 1) = ∏ a, ∏ b, if a < b then f a b else 1 := by
  have h : ∀ (r : Fin m → Fin m → Prop) [∀ a b, Decidable (r a b)], (∏ a, ∏ b, if r a b then f a b else 1) =
      ∏ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => r p.1 p.2), f p.1 p.2 := by
    intro r _
    rw [Finset.prod_filter, Fintype.prod_prod_type]
  rw [h (fun a b => e a < e b), h (fun a b => a < b)]
  refine Finset.prod_nbij' (fun p => if p.1 < p.2 then p else p.swap)
    (fun p => if e p.1 < e p.2 then p else p.swap) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_cases hab : a < b
    · simp [hab]
    · simp only [hab, if_false, Prod.swap]
      exact lt_of_le_of_ne (not_lt.1 hab) (fun h' => by simp [h'] at hp)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_cases hab : e a < e b
    · simp [hab]
    · simp only [hab, if_false, Prod.swap]
      exact lt_of_le_of_ne (not_lt.1 hab) (fun h' => hp.ne (he h').symm)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hab : a < b
    · simp [hab, hp]
    · simp [hab, hp.le.not_gt, Prod.swap]
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hab : e a < e b
    · simp [hab, hp]
    · simp [hab, hp.le.not_gt, Prod.swap]
  · rintro ⟨a, b⟩ -
    by_cases hab : a < b
    · simp [hab]
    · simp [hab, hf a b]

theorem re_nonpos (h : W.A4 c) {π π' : B.Form} {z : ℂ} (hc : Couple W c i π π' z) : z.re ≤ 0 := by
  obtain ⟨hne, hp, hp', hz, -, -⟩ := hc
  by_contra hlt
  have := h.eq π π' hp.1 hp'.1 z (not_le.1 hlt)
  rw [TowerWithFamilies.DL, if_neg hne, hz] at this
  exact Complex.exp_ne_zero _ this.symm

theorem pairFactor_zero_symm (h4 : W.A4 c) (hS : ArtinGalois.A6.Symm) {a b : Ptc B}
    (ha : B.rank a.1 ≤ c.R ∧ |a.2.re| ≤ c.ϑ / 2) (hb : B.rank b.1 ≤ c.R ∧ |b.2.re| ≤ c.ϑ / 2) :
    W.pf 0 a b = W.pf 0 b a := by
  have key : ∀ (π π₁ : B.Form), B.rank π ≤ c.R → B.rank π₁ ≤ c.R → ∀ z : ℂ, -c.ϑ ≤ z.re →
      W.DL (B.star π₁) π z = W.DL (B.star π) π₁ z ∧ W.DL π₁ (B.star π) z = W.DL π (B.star π₁) z := by
    intro π π₁ h h₁ z hz
    obtain ⟨hs, hk, -, -⟩ := h4.star π
    obtain ⟨hs₁, hk₁, -, -⟩ := h4.star π₁
    have d1 := (hS B c W h4 (B.star π) π₁ (hk.trans_le h) h₁ z hz).2
    rw [hs] at d1
    have d2 := (hS B c W h4 π₁ (B.star π) h₁ (hk.trans_le h) z hz).2
    rw [hs] at d2
    have q1 : B.star π₁ = π ↔ B.star π = π₁ :=
      ⟨fun e => by rw [← e, hs₁], fun e => by rw [← e, hs]⟩
    have q2 : π₁ = B.star π ↔ π = B.star π₁ :=
      ⟨fun e => by rw [e, hs], fun e => by rw [e, hs₁]⟩
    constructor
    · have d3 := (hS B c W h4 π₁ (B.star π) h₁ (hk.trans_le h) z hz).2
      rw [hs] at d3
      simp only [TowerWithFamilies.DL, d3, q1]
    · simp only [TowerWithFamilies.DL, d1, q2]
  obtain ⟨ha, hra⟩ := ha
  obtain ⟨hb, hrb⟩ := hb
  rw [abs_le] at hra hrb
  have e1 := (key a.1 b.1 ha hb (0 - a.2 - b.2) (by simp; linarith [hra.2, hrb.2])).1
  have e2 := (key a.1 b.1 ha hb (0 + a.2 + b.2) (by simp; linarith [hra.1, hrb.1])).2
  have w1 : (0 : ℂ) - b.2 - a.2 = 0 - a.2 - b.2 := by ring
  have w2 : (0 : ℂ) + b.2 + a.2 = 0 + a.2 + b.2 := by ring
  simp only [TowerWithFamilies.pf, w1, w2, e1, e2]
  ring

theorem groupPairFactor_pt_symm (h4 : W.A4 c) (hS : ArtinGalois.A6.Symm) (hL : 1 ≤ W.𝓛 i) (hLϑ : 4 / c.ϑ ≤ W.𝓛 i)
    {κ κ' : Kind B} (hκ : IsAdmissibleKind W c i M κ) (hκ' : IsAdmissibleKind W c i M κ') (t s : ℝ) :
    pfG W 0 (pt W i M κ t) (pt W i M κ' s) = pfG W 0 (pt W i M κ' s) (pt W i M κ t) := by
  have hϑ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  have hL0 : 0 < W.𝓛 i := by linarith
  have h2 : 2 / W.𝓛 i ≤ c.ϑ / 2 := by
    rw [div_le_iff₀ hϑ] at hLϑ
    rw [div_le_div_iff₀ hL0 two_pos]
    linarith
  have hι : W.ι i = 1 / W.𝓛 i := rfl
  have hι0 : 0 < 1 / W.𝓛 i := by positivity
  have hpow : ∀ x : ℝ, x ≤ -1 → 0 ≤ W.𝓛 i ^ x ∧ W.𝓛 i ^ x ≤ 1 / W.𝓛 i := fun x hx =>
    ⟨Real.rpow_nonneg hL0.le _, (Real.rpow_le_rpow_of_exponent_le hL hx).trans
      (le_of_eq (by rw [Real.rpow_neg_one, one_div]))⟩
  have hm : ∀ (κ : Kind B) (t : ℝ), IsAdmissibleKind W c i M κ → ∀ a ∈ kindPointMembers (pt W i M κ t),
      B.rank a.1 ≤ c.R ∧ |a.2.re| ≤ c.ϑ / 2 := by
    intro κ t hκ a ha
    have e2 : 2 / W.𝓛 i = 1 / W.𝓛 i + 1 / W.𝓛 i := by ring
    rcases κ with π | ⟨π, π', z⟩
    · simp only [pt, kindPointMembers, List.mem_singleton] at ha
      subst ha
      refine ⟨hκ.1, abs_le.2 ?_⟩
      obtain ⟨p0, p1⟩ := hpow (-4) (by norm_num)
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, hι]
      constructor <;> split <;> linarith
    · obtain ⟨hc, -⟩ := hκ
      simp [pt, kindPointMembers] at ha
      obtain ⟨p0, p1⟩ := hpow (-5) (by norm_num)
      have hz0 := re_nonpos h4 hc
      have hz1 := hc.2.2.2.2.1
      rcases ha with rfl | rfl
      · refine ⟨hc.2.1.1, abs_le.2 ?_⟩
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, hι]
        constructor <;> linarith
      · refine ⟨hc.2.2.1.1, abs_le.2 ?_⟩
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, hι]
        constructor <;> linarith
  unfold pfG
  rw [prod_prod_swap]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  congr 1
  exact List.map_congr_left fun a ha => pairFactor_zero_symm h4 hS (hm _ _ hκ a ha) (hm _ _ hκ' b hb)

variable (W c i M)
def G (Φ : List (KindPoint B) → ℂ) {m : ℕ} (κ : Fin m → Kind B) : ℂ :=
  ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t in Set.univ.pi fun a => rng W c i (κ a),
    (∏ a, ∏ b, if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else 1) *
    (∏ a, wt W c i (pt W i M (κ a) (t a))) * Φ (List.ofFn fun a => pt W i M (κ a) (t a))
variable {W c i M}

theorem cfg_eq {J : Type} [Fintype J] [LinearOrder J] {m : ℕ} (e : Fin m ≃ J) (κ : J → Kind B)
    (Φ : List (KindPoint B) → ℂ) (hΦ : ∀ l l', l.Perm l' → Φ l = Φ l')
    (hs : ∀ a b t s, pfG W 0 (pt W i M (κ a) t) (pt W i M (κ b) s) =
      pfG W 0 (pt W i M (κ b) s) (pt W i M (κ a) t)) :
    ArtinGalois.MeanValueIntermediateSteps.cfg W c i M κ Φ = G W c i M Φ (fun a => κ (e a)) := by
  have hcard : Fintype.card J = m := by rw [← Fintype.card_congr e, Fintype.card_fin]
  unfold ArtinGalois.MeanValueIntermediateSteps.cfg G
  rw [hcard]
  congr 1
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : J => ℝ) e).setIntegral_preimage_emb
    (MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e).measurableEmbedding]
  have happ : ∀ (t : Fin m → ℝ) a, MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e t (e a) = t a :=
    fun t a => MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => ℝ) e t a
  have hset : MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e ⁻¹' (Set.univ.pi fun a => rng W c i (κ a)) =
      Set.univ.pi fun a => rng W c i (κ (e a)) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h a => by simpa [happ] using h (e a),
      fun h j => by obtain ⟨a, rfl⟩ := e.surjective j; simpa [happ] using h a⟩
  rw [hset]
  congr 1
  funext t
  congr 1
  · congr 1
    · rw [← Equiv.prod_comp e]
      rw [← prod_lt e e.injective (fun a b => pfG W 0 (pt W i M (κ (e a)) (t a))
        (pt W i M (κ (e b)) (t b))) (fun a b => hs _ _ _ _)]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Equiv.prod_comp e]
      simp only [happ]
    · rw [← Equiv.prod_comp e]
      simp only [happ]
  · refine hΦ _ _ ?_
    have : (List.ofFn fun a => pt W i M (κ (e a)) (t a)) =
        ((List.finRange m).map e).map fun j => pt W i M (κ j) (MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e t j) := by
      simp [List.ofFn_eq_map, happ, Function.comp_def]
    rw [this]
    refine List.Perm.map _ ?_
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((List.nodup_finRange m).map e.injective)).2 fun j => ?_
    simp only [Finset.mem_sort, Finset.mem_univ, true_iff, List.mem_map]
    exact ⟨e.symm j, List.mem_finRange _, e.apply_symm_apply j⟩

end ArtinGaloisProofs.MatchingCount
