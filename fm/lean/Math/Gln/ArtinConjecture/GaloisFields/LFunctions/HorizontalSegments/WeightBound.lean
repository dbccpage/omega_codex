import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.InverseBounds
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims
open ArtinGaloisProofs.ContourWeightMass (Gd IsZeroInRegion ee qq norm_inv_pairL_double_double_le dv wt_le)

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {Q : ℝ} {M : Set B.Form}

lemma mul_le_pow_twelve {Q x1 x2 a1 a2 b1 b2 : ℝ} (hQ : 0 ≤ Q) (x1p : 0 ≤ x1) (x2p : 0 ≤ x2)
    (a1p : 0 ≤ a1) (a2p : 0 ≤ a2) (b1p : 0 ≤ b1) (b2p : 0 ≤ b2)
    (h1 : x1 ≤ Q ^ 2 * (a1 * b1)) (h2 : x2 ≤ Q ^ 2 * (a2 * b2)) (hA : a1 * a2 ≤ Q ^ 4) (hB : b1 * b2 ≤ Q ^ 4) :
    x1 * x2 ≤ Q ^ 12 := by
  calc x1 * x2 ≤ (Q ^ 2 * (a1 * b1)) * (Q ^ 2 * (a2 * b2)) := mul_le_mul h1 h2 x2p (by positivity)
    _ = Q ^ 4 * (a1 * a2) * (b1 * b2) := by ring
    _ ≤ Q ^ 4 * Q ^ 4 * Q ^ 4 := by gcongr
    _ = Q ^ 12 := by ring

lemma mul_mul_mul_le_pow_sixteen {Q x1 x2 x3 x4 a1 a2 a3 a4 b1 b2 b3 b4 : ℝ} (hQ : 0 ≤ Q) (x1p : 0 ≤ x1) (x2p : 0 ≤ x2)
    (x3p : 0 ≤ x3) (x4p : 0 ≤ x4) (a1p : 0 ≤ a1) (a2p : 0 ≤ a2) (a3p : 0 ≤ a3) (a4p : 0 ≤ a4)
    (b1p : 0 ≤ b1) (b2p : 0 ≤ b2) (b3p : 0 ≤ b3) (b4p : 0 ≤ b4)
    (h1 : x1 ≤ Q ^ 2 * (a1 * b1)) (h2 : x2 ≤ Q ^ 2 * (a2 * b2)) (h3 : x3 ≤ Q ^ 2 * (a3 * b3))
    (h4 : x4 ≤ Q ^ 2 * (a4 * b4)) (hA : a1 * a2 * (a3 * a4) ≤ Q ^ 4) (hB : b1 * b3 * (b2 * b4) ≤ Q ^ 4) :
    x1 * x2 * (x3 * x4) ≤ Q ^ 16 := by
  calc x1 * x2 * (x3 * x4) ≤ (Q ^ 2 * (a1 * b1)) * (Q ^ 2 * (a2 * b2)) * ((Q ^ 2 * (a3 * b3)) * (Q ^ 2 * (a4 * b4))) := by
        gcongr
    _ = Q ^ 8 * (a1 * a2 * (a3 * a4)) * (b1 * b3 * (b2 * b4)) := by ring
    _ ≤ Q ^ 8 * Q ^ 4 * Q ^ 4 := by gcongr
    _ = Q ^ 16 := by ring

lemma oq_zero_eq_dv (t : ℝ) : shiftedLinePoint W i 0 t = dv W i t := by simp [shiftedLinePoint, dv]

lemma pf2 (g : Gd W c i Q) {ρ ρ₁ : B.Form} (p : W.Pool c i ρ) (p₁ : W.Pool c i ρ₁) {u v : ℂ}
    (hu : W.ι i ≤ u.re ∧ u.re ≤ W.ι i + dl W i ∧ |u.im| ≤ 3 * W.H c i)
    (hv : W.ι i ≤ v.re ∧ v.re ≤ W.ι i + dl W i ∧ |v.im| ≤ 3 * W.H c i) :
    ‖W.pf 0 (ρ, u) (ρ₁, v)‖ ≤ Q ^ 2 * (‖(W.DL ρ ρ₁ (u - v))⁻¹‖ * ‖(W.DL ρ₁ ρ (v - u))⁻¹‖) := by
  have := (norm_pairFactor_le_sq_mul_inv_DL g p p₁ hu.1 hu.2.1 hu.2.2 hv.1 (by linarith [hv.2.1, g.e0]) hv.2.2).1
  rwa [neg_sub] at this


section st
variable {Φ : List (Ptc B) → ℂ} {b : ℝ} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)}
  {mt : Fin m → Option (Fin m)} {q : Fr mt}

lemma st_kind (hD : Dat W c i M Φ b π S q) (t : OtherUnmatchedIndex q → ℝ) (ht : t ∈ Box' W c i π q) (a : Fr mt) (h : a ≠ q) :
    (∃ ρ e, kindOf W c i π mt a = .inl ρ ∧ xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a = shiftedLinePoint W i e (t ⟨a, h⟩) ∧
      (e = 0 ∨ (e = dl W i ∧ ρ ∈ M)) ∧ W.Pool c i ρ ∧ |t ⟨a, h⟩| ≤ 3 * W.H c i) ∨
    (∃ p p' w, kindOf W c i π mt a = .inr (p, p', w) ∧ IsAdmissibleKind W c i M (.inr (p, p', w)) ∧
      xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a = shiftedLinePoint W i 0 (t ⟨a, h⟩) ∧ |t ⟨a, h⟩| ≤ 3 * W.H c i ∧
      |t ⟨a, h⟩ - w.im| ≤ 3 * W.H c i) := by
  obtain ⟨hM, -, hpool, -, hP, -, -⟩ := hD
  have hx : xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a = shiftedLinePoint W i (if a.1 ∈ S then dl W i else 0) (t ⟨a, h⟩) := by
    simp [xs, shiftedLinePoint, ArtinGalois.ContourResidueClaims.ext, dif_neg h]
  have hta := ht ⟨a, h⟩ (Set.mem_univ _)
  rcases kind_cases hM hP a with hk | ⟨p', w, hk, hc, hp', hS⟩
  · left
    refine ⟨π a.1, _, hk, hx, ?_, hpool _, ?_⟩
    · split_ifs with hS
      · exact Or.inr ⟨rfl, hP.2.1 _ hS⟩
      · exact Or.inl rfl
    · simp only [hk, rng, Set.mem_Icc] at hta
      exact abs_le.2 ⟨by linarith [hta.1], hta.2⟩
  · right
    simp only [hk, rng, Set.mem_ofPred_eq] at hta
    exact ⟨π a.1, p', w, hk, ⟨hc, hp'⟩, by rw [hx, if_neg hS], hta.1, hta.2⟩

end st


section st2
variable {Φ : List (Ptc B) → ℂ} {b : ℝ} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)}
  {mt : Fin m → Option (Fin m)} {q : Fr mt}

lemma norm_groupPairFactor_other_le_pow_sixteen (g : Gd W c i Q) (heps : ∀ π π' z, Couple W c i π π' z → 1 ≤ Q * (-z.re))
    (hD : Dat W c i M Φ b π S q) (t : OtherUnmatchedIndex q → ℝ) (ht : t ∈ Box' W c i π q) (a a' : Fr mt)
    (ha : a ≠ q) (ha' : a' ≠ q) :
    ‖pfG W 0 (kindOf W c i π mt a, xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a)
      (kindOf W c i π mt a', xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a')‖ ≤ Q ^ 16 := by
  have hM := hD.1
  have Q1 := g.Q1
  have Q0 := g.Q0
  have e0 := g.e0
  have eb := g.eb
  have ba := g.ba
  rw [← dl_eq_bb] at eb ba
  have mo : ∀ (e t' : ℝ), 0 ≤ e → e ≤ dl W i → |t'| ≤ 3 * W.H c i →
      W.ι i ≤ (shiftedLinePoint W i e t').re ∧ (shiftedLinePoint W i e t').re ≤ W.ι i + dl W i ∧ |(shiftedLinePoint W i e t').im| ≤ 3 * W.H c i := by
    intro e t' h1 h2 h3; simp only [shiftedLinePoint]; simp; exact ⟨h1, h2, h3⟩
  have md : ∀ (t' : ℝ) (w : ℂ), -ee W i ≤ w.re → w.re < 0 → |t' - w.im| ≤ 3 * W.H c i →
      W.ι i ≤ (shiftedLinePoint W i 0 t' - w).re ∧ (shiftedLinePoint W i 0 t' - w).re ≤ W.ι i + dl W i ∧
        |(shiftedLinePoint W i 0 t' - w).im| ≤ 3 * W.H c i := by
    intro t' w h1 h2 h3; simp only [shiftedLinePoint]; simp
    exact ⟨by linarith, by linarith, h3⟩
  have eR : ∀ {e : ℝ} {ρ : B.Form}, (e = 0 ∨ (e = dl W i ∧ ρ ∈ M)) → 0 ≤ e ∧ e ≤ dl W i := by
    intro e ρ h; rcases h with h | ⟨h, -⟩ <;> rw [h] <;> constructor <;> linarith
  have cf : ∀ {p p' : B.Form} {w : ℂ}, IsAdmissibleKind W c i M (.inr (p, p', w)) →
      W.Pool c i p ∧ W.Pool c i p' ∧ -ee W i ≤ w.re ∧ w.re < 0 := by
    intro p p' w hk
    exact ⟨hk.1.2.1, hk.1.2.2.1, hk.1.2.2.2.2.1, g.neg _ _ _ hk.1.2.1 hk.1.2.2.1 (g.coupleIsZeroInRegion _ _ _ hk.1)⟩
  have q16 : ∀ n, n ≤ 16 → Q ^ n ≤ Q ^ 16 := fun n hn => pow_le_pow_right₀ Q1 hn
  rcases st_kind hD t ht a ha with ⟨ρ, e, hk, hx, he, pρ, hta⟩ | ⟨p, p', w, hk, hkp, hx, hta, hga⟩ <;>
  rcases st_kind hD t ht a' ha' with ⟨ρ₁, e₁, hk₁, hx₁, he₁, pρ₁, hta₁⟩ | ⟨r, r', v, hk₁, hkp₁, hx₁, hta₁, hga₁⟩ <;>
  rw [hk, hx, hk₁, hx₁] <;>
  simp only [pfG, kindPointMembers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, norm_mul]
  · have h1 := pf2 g pρ pρ₁ (mo _ _ (eR he).1 (eR he).2 hta) (mo _ _ (eR he₁).1 (eR he₁).2 hta₁)
    have i1 := inv_oo' g hM heps pρ pρ₁ he he₁ hta hta₁
    have i2 := inv_oo' g hM heps pρ₁ pρ he₁ he hta₁ hta
    calc _ ≤ Q ^ 2 * (Q ^ 2 * Q ^ 2) := h1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul i1 i2 (norm_nonneg _) (by positivity)) (by positivity))
      _ = Q ^ 6 := by ring
      _ ≤ Q ^ 16 := q16 6 (by norm_num)
  · obtain ⟨pr, pr', hv1, hv2⟩ := cf hkp₁
    have h1 := pf2 g pρ pr (mo _ _ (eR he).1 (eR he).2 hta) (mo _ _ le_rfl (by linarith) hta₁)
    have h2 := pf2 g pρ pr' (mo _ _ (eR he).1 (eR he).2 hta) (md _ _ hv1 hv2 hga₁)
    have I := inv_do' g hM heps hkp₁ pρ he hta₁ hga₁ hta
    exact (mul_le_pow_twelve Q0.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) h1 h2 I.2 I.1).trans (q16 12 (by norm_num))
  · obtain ⟨pp, pp', hw1, hw2⟩ := cf hkp
    have h1 := pf2 g pp pρ₁ (mo _ _ le_rfl (by linarith) hta) (mo _ _ (eR he₁).1 (eR he₁).2 hta₁)
    have h2 := pf2 g pp' pρ₁ (md _ _ hw1 hw2 hga) (mo _ _ (eR he₁).1 (eR he₁).2 hta₁)
    have I := inv_do' g hM heps hkp pρ₁ he₁ hta hga hta₁
    exact (mul_le_pow_twelve Q0.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) h1 h2 I.1 I.2).trans (q16 12 (by norm_num))
  · obtain ⟨pp, pp', hw1, hw2⟩ := cf hkp
    obtain ⟨pr, pr', hv1, hv2⟩ := cf hkp₁
    have m1 := mo _ _ le_rfl (by linarith) hta
    have m2 := md _ _ hw1 hw2 hga
    have n1 := mo _ _ le_rfl (by linarith) hta₁
    have n2 := md _ _ hv1 hv2 hga₁
    have x1 := pf2 g pp pr m1 n1
    have x2 := pf2 g pp pr' m1 n2
    have x3 := pf2 g pp' pr m2 n1
    have x4 := pf2 g pp' pr' m2 n2
    have hA := norm_inv_pairL_double_double_le g hM hkp hkp₁ hta hga hta₁ hga₁
    have hB := norm_inv_pairL_double_double_le g hM hkp₁ hkp hta₁ hga₁ hta hga
    simp only [← oq_zero_eq_dv] at hA hB
    exact mul_mul_mul_le_pow_sixteen Q0.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) x1 x2 x3 x4 hA hB

lemma norm_weight_other_le_pow_nine (g : Gd W c i Q) (heps : ∀ π π' z, Couple W c i π π' z → 1 ≤ Q * (-z.re))
    (hres : ∀ π, W.Pool c i π → 1 ≤ Q * W.Res π)
    (hD : Dat W c i M Φ b π S q) (t : OtherUnmatchedIndex q → ℝ) (ht : t ∈ Box' W c i π q) (a : Fr mt) (ha : a ≠ q) :
    ‖wt W c i (kindOf W c i π mt a, xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a)‖ ≤ Q ^ 9 := by
  have hM := hD.1
  have Q1 := g.Q1
  have Q0 := g.Q0
  have e0 := g.e0
  have eb := g.eb
  have ba := g.ba
  rw [← dl_eq_bb] at eb ba
  rcases st_kind hD t ht a ha with ⟨ρ, e, hk, hx, he, pρ, hta⟩ | ⟨p, p', w, hk, hkp, hx, hta, hga⟩
  · rw [hk, hx]
    have he' : 0 ≤ e ∧ e ≤ dl W i := by rcases he with h | ⟨h, -⟩ <;> rw [h] <;> constructor <;> linarith
    have := g.om ρ pρ (shiftedLinePoint W i e (t ⟨a, ha⟩)) (by simp [shiftedLinePoint]; linarith) (by simp [shiftedLinePoint]; linarith)
      (by simp [shiftedLinePoint]; exact hta)
    simp only [wt]
    have hres' : Q / W.Res ρ ≤ Q ^ 2 := by
      have h1 := hres ρ pρ
      have h0 : 0 < W.Res ρ := by
        rcases (norm_nonneg (W.DD ρ ρ 0)).eq_or_lt with h | h
        · have : W.Res ρ = 0 := by rw [TowerWithFamilies.Res]; exact h.symm
          rw [this, mul_zero] at h1; linarith
        · exact h
      rw [div_le_iff₀ h0, sq]; nlinarith
    exact this.trans (hres'.trans (pow_le_pow_right₀ Q1 (by norm_num)))
  · rw [hk, hx]
    have hon : OnC W c i M (.inr (p, p', w), shiftedLinePoint W i 0 (t ⟨a, ha⟩)) :=
      ⟨hkp, t ⟨a, ha⟩, ⟨hta, hga⟩, by simp [pt, shiftedLinePoint]⟩
    have := wt_le g hM hon
    simp only [rho] at this
    have hw := heps _ _ _ hkp.1
    have hn : 0 < -w.re := by
      have := g.neg _ _ _ hkp.1.2.1 hkp.1.2.2.1 (g.coupleIsZeroInRegion _ _ _ hkp.1); linarith
    refine this.trans ?_
    rw [div_le_iff₀ hn, pow_succ]
    nlinarith [pow_pos Q0 8]

end st2

end ArtinGaloisProofs.HorizontalEndsEstimate
