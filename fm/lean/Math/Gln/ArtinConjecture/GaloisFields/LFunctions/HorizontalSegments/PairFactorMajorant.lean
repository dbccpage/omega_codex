import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.StepStatement
import Gln.ArtinConjecture.GaloisFields.LFunctions.ContourWeights.Main
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims
open ArtinGaloisProofs.ContourWeightMass (Gd IsZeroInRegion ee qq inv_le DL_eq_DD_of_ne diag3 free)

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {Q : ℝ}

lemma dl_eq_bb : dl W i = ArtinGaloisProofs.ContourWeightMass.bb W i := rfl

lemma kind_q {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}
    (hM : Choice W c i M) (hP : IsReachedMatchingState W c i M π S mt) (q : Fr mt) (hq : π q.1 ∈ M) :
    kindOf W c i π mt q = .inl (π q.1) := by
  unfold kindOf
  rw [dif_neg]
  rintro ⟨x, hx, hc⟩
  exact ((hM.1 _ _ _ hc).1 hq) (hP.1.1 _ _ hx).1

lemma partner (g : Gd W c i Q) {M : Set B.Form} (hM : Choice W c i M) {β : B.Form} (hβ : β ∈ M) :
    ∃ β' z, Couple W c i β' β z ∧ β' ∉ M ∧ W.Pool c i β ∧ W.Pool c i β' ∧ β ≠ β' ∧
      IsZeroInRegion W c i β β' (conj z) ∧ IsZeroInRegion W c i β' β z ∧
      (∀ ρ w, W.Pool c i ρ → IsZeroInRegion W c i β ρ w → ρ = β') ∧
      (∀ ρ w, W.Pool c i ρ → IsZeroInRegion W c i ρ β w → ρ = β') := by
  obtain ⟨β', z, hc⟩ := hM.2 β hβ
  have nM : β' ∉ M := fun h => (hM.1 _ _ _ hc).1 h hβ
  have pβ' : W.Pool c i β' := hc.2.1
  have pβ : W.Pool c i β := hc.2.2.1
  have z1 : IsZeroInRegion W c i β' β z := g.coupleIsZeroInRegion _ _ _ hc
  have z2 : IsZeroInRegion W c i β β' (conj z) := g.flip _ _ _ pβ' pβ z1
  refine ⟨β', z, hc, nM, pβ, pβ', fun h => hc.1 h.symm, z2, z1, ?_, ?_⟩
  · intro ρ w pρ h
    exact (g.uniq _ _ _ _ _ pβ pρ pβ' h z2).1
  · intro ρ w pρ h
    exact (g.uniq _ _ _ _ _ pβ pρ pβ' (g.flip _ _ _ pρ pβ h) z2).1

lemma reg_inv (g : Gd W c i Q) {β β' ρ : B.Form} (pβ : W.Pool c i β) (pρ : W.Pool c i ρ)
    (hz1 : ∀ ρ w, W.Pool c i ρ → IsZeroInRegion W c i β ρ w → ρ = β')
    (hz2 : ∀ ρ w, W.Pool c i ρ → IsZeroInRegion W c i ρ β w → ρ = β') (hρ : ρ ≠ β') {u : ℂ}
    (hr : |u.re| ≤ qq W i) (hr2 : |u.re| ≤ 1 / 2) (hi : |u.im| ≤ 7 * W.H c i) :
    ‖(W.DL β ρ u)⁻¹‖ ≤ Q ^ 2 ∧ ‖(W.DL ρ β (-u))⁻¹‖ ≤ Q ^ 2 := by
  have n1 : ∀ w, ¬IsZeroInRegion W c i β ρ w := fun w h => hρ (hz1 ρ w pρ h)
  have n2 : ∀ w, ¬IsZeroInRegion W c i ρ β w := fun w h => hρ (hz2 ρ w pρ h)
  have hr' : |(-u).re| ≤ qq W i := by simpa using hr
  have hr2' : |(-u).re| ≤ 1 / 2 := by simpa using hr2
  have hi' : |(-u).im| ≤ 7 * W.H c i := by simpa using hi
  by_cases e : β = ρ
  · subst e
    exact ⟨diag3 g pβ n1 hr hr2 hi, diag3 g pβ n1 hr' hr2' hi'⟩
  · exact ⟨(free g pβ pρ e n1 hr hi).trans (le_self_pow₀ g.Q1 (by norm_num)),
      (free g pρ pβ (Ne.symm e) n2 hr' hi').trans (le_self_pow₀ g.Q1 (by norm_num))⟩

lemma sing_inv (g : Gd W c i Q) {β β' : B.Form} {z : ℂ} (pβ : W.Pool c i β) (pβ' : W.Pool c i β')
    (ne : β ≠ β') (z2 : IsZeroInRegion W c i β β' (conj z)) (z1 : IsZeroInRegion W c i β' β z) (heps : 1 ≤ Q * (-z.re)) {u : ℂ}
    (hr : |u.re| ≤ qq W i) (hi : |u.im| ≤ W.T i ^ (c.C₁ + 1)) :
    ‖(W.DL β β' u)⁻¹‖ * ‖(W.DL β' β (-u))⁻¹‖ ≤
      Q ^ 3 * ((min 1 ‖u - conj z‖)⁻¹ + (min 1 ‖u + z‖)⁻¹) := by
  have Q0 := g.Q0
  have Q1 := g.Q1
  have hR : 0 ≤ Q ^ 3 * ((min 1 ‖u - conj z‖)⁻¹ + (min 1 ‖u + z‖)⁻¹) := by positivity
  rw [DL_eq_DD_of_ne ne, DL_eq_DD_of_ne (Ne.symm ne)]
  by_cases h1 : ‖u - conj z‖ = 0
  · have hu : u = conj z := by rw [norm_eq_zero, sub_eq_zero] at h1; exact h1
    have : W.DD β β' u = 0 := by rw [hu]; exact z2.2.2
    rw [this, inv_zero, norm_zero, zero_mul]; exact hR
  by_cases h2 : ‖u + z‖ = 0
  · have hu : -u = z := by rw [norm_eq_zero, add_eq_zero_iff_eq_neg] at h2; rw [h2]; ring
    have : W.DD β' β (-u) = 0 := by rw [hu]; exact z1.2.2
    rw [this, inv_zero, norm_zero, mul_zero]; exact hR
  have m1 : 0 < min 1 ‖u - conj z‖ := lt_min one_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h1))
  have m2 : 0 < min 1 ‖u + z‖ := lt_min one_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h2))
  have b1 : ‖(W.DD β β' u)⁻¹‖ ≤ Q / min 1 ‖u - conj z‖ := inv_le g m1 (g.low1 _ _ pβ pβ' _ z2 u hr hi)
  have b2 : ‖(W.DD β' β (-u))⁻¹‖ ≤ Q / min 1 ‖u + z‖ := by
    refine inv_le g m2 ?_
    have := g.low1 _ _ pβ' pβ _ z1 (-u) (by simpa using hr) (by simpa using hi)
    rwa [show -u - z = -(u + z) by ring, norm_neg] at this
  have sum : 1 ≤ Q * (min 1 ‖u - conj z‖ + min 1 ‖u + z‖) := by
    have tri : -2 * z.re ≤ ‖u - conj z‖ + ‖u + z‖ := by
      have := norm_sub_le (u + z) (u - conj z)
      have e : (u + z) - (u - conj z) = ((2 * z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      rw [e, Complex.norm_real, Real.norm_eq_abs] at this
      have := neg_abs_le (2 * z.re)
      have := norm_sub_rev (u + z) (u - conj z)
      linarith [abs_nonneg (2 * z.re), neg_le_abs (2 * z.re)]
    rcases le_total 1 ‖u - conj z‖ with h | h
    · rw [min_eq_left h]; nlinarith [min_le_left 1 ‖u + z‖, lt_min one_pos (lt_of_le_of_ne (norm_nonneg (u + z)) (Ne.symm h2))]
    rcases le_total 1 ‖u + z‖ with h' | h'
    · rw [min_eq_left h']; nlinarith [m1]
    rw [min_eq_right h, min_eq_right h']; nlinarith
  calc ‖(W.DD β β' u)⁻¹‖ * ‖(W.DD β' β (-u))⁻¹‖ ≤ (Q / min 1 ‖u - conj z‖) * (Q / min 1 ‖u + z‖) :=
        mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
    _ ≤ _ := by
        rw [div_mul_div_comm, div_le_iff₀ (mul_pos m1 m2)]
        have e : Q ^ 3 * ((min 1 ‖u - conj z‖)⁻¹ + (min 1 ‖u + z‖)⁻¹) * (min 1 ‖u - conj z‖ * min 1 ‖u + z‖) =
            Q ^ 2 * (Q * (min 1 ‖u - conj z‖ + min 1 ‖u + z‖)) := by
          field_simp; ring
        rw [e]; nlinarith [pow_pos Q0 2]


lemma num_bd (g : Gd W c i Q) {β ρ : B.Form} (pβ : W.Pool c i β) (pρ : W.Pool c i ρ) {s v : ℂ}
    (hs1 : W.ι i ≤ s.re) (hs2 : s.re ≤ W.ι i + dl W i) (hs3 : |s.im| ≤ 3 * W.H c i)
    (hv1 : W.ι i ≤ v.re) (hv2 : v.re ≤ W.ι i + dl W i + ee W i) (hv3 : |v.im| ≤ 3 * W.H c i) :
    ‖W.DL (B.star β) ρ (0 - s - v)‖ ≤ Q ∧ ‖W.DL β (B.star ρ) (0 + s + v)‖ ≤ Q ∧
    ‖W.DL (B.star ρ) β (0 - v - s)‖ ≤ Q ∧ ‖W.DL ρ (B.star β) (0 + v + s)‖ ≤ Q := by
  have ba := g.ba
  have e0 := g.e0
  have eb := g.eb
  have H1 := g.H1
  rw [dl_eq_bb] at hs2 hv2
  have hι : 0 < W.ι i := by linarith
  have a3 := abs_le.1 hs3
  have a4 := abs_le.1 hv3
  have hre : ∀ w : ℂ, (w.re = -(s.re + v.re) ∨ w.re = s.re + v.re) → w.im = -(s.im + v.im) ∨ w.im = s.im + v.im →
      W.ι i ≤ |w.re| ∧ |w.re| ≤ 5 * W.ι i ∧ |w.im| ≤ 7 * W.H c i := by
    intro w h1 h2
    have hp : |w.re| = s.re + v.re := by
      rcases h1 with h | h <;> rw [h]
      · rw [abs_neg, abs_of_nonneg (by linarith)]
      · rw [abs_of_nonneg (by linarith)]
    refine ⟨by rw [hp]; linarith, by rw [hp]; linarith, ?_⟩
    rw [abs_le]
    rcases h2 with h | h <;> rw [h] <;> constructor <;> linarith
  have sβ := g.star _ pβ
  have sρ := g.star _ pρ
  obtain ⟨x1, x2, x3⟩ := hre (0 - s - v) (Or.inl (by simp; ring)) (Or.inl (by simp; ring))
  obtain ⟨y1, y2, y3⟩ := hre (0 + s + v) (Or.inr (by simp)) (Or.inr (by simp))
  obtain ⟨z1, z2, z3⟩ := hre (0 - v - s) (Or.inl (by simp; ring)) (Or.inl (by simp; ring))
  obtain ⟨w1, w2, w3⟩ := hre (0 + v + s) (Or.inr (by simp; ring)) (Or.inr (by simp; ring))
  exact ⟨g.up _ _ sβ pρ _ x1 x2 x3, g.up _ _ pβ sρ _ y1 y2 y3, g.up _ _ sρ pβ _ z1 z2 z3,
    g.up _ _ pρ sβ _ w1 w2 w3⟩

lemma norm_pairFactor_le_sq_mul_inv_DL (g : Gd W c i Q) {β ρ : B.Form} (pβ : W.Pool c i β) (pρ : W.Pool c i ρ) {s v : ℂ}
    (hs1 : W.ι i ≤ s.re) (hs2 : s.re ≤ W.ι i + dl W i) (hs3 : |s.im| ≤ 3 * W.H c i)
    (hv1 : W.ι i ≤ v.re) (hv2 : v.re ≤ W.ι i + dl W i + ee W i) (hv3 : |v.im| ≤ 3 * W.H c i) :
    ‖W.pf 0 (β, s) (ρ, v)‖ ≤ Q ^ 2 * (‖(W.DL β ρ (s - v))⁻¹‖ * ‖(W.DL ρ β (-(s - v)))⁻¹‖) ∧
    ‖W.pf 0 (ρ, v) (β, s)‖ ≤ Q ^ 2 * (‖(W.DL β ρ (s - v))⁻¹‖ * ‖(W.DL ρ β (-(s - v)))⁻¹‖) := by
  obtain ⟨n1, n2, n3, n4⟩ := num_bd g pβ pρ hs1 hs2 hs3 hv1 hv2 hv3
  have Q0 := g.Q0
  have e1 : (0 : ℂ) + s - v = s - v := by ring
  have e2 : (0 : ℂ) + v - s = -(s - v) := by ring
  unfold TowerWithFamilies.pf
  dsimp only
  rw [e1, e2]
  constructor
  · rw [norm_mul, norm_mul, norm_mul, sq]
    have := mul_le_mul n1 n2 (norm_nonneg _) Q0.le
    have h3 := mul_nonneg (norm_nonneg ((W.DL β ρ (s - v))⁻¹)) (norm_nonneg ((W.DL ρ β (-(s - v)))⁻¹))
    nlinarith [norm_nonneg ((W.DL β ρ (s - v))⁻¹), norm_nonneg ((W.DL ρ β (-(s - v)))⁻¹),
      mul_nonneg (norm_nonneg (W.DL (B.star β) ρ (0 - s - v))) (norm_nonneg (W.DL β (B.star ρ) (0 + s + v)))]
  · rw [norm_mul, norm_mul, norm_mul, sq]
    have := mul_le_mul n3 n4 (norm_nonneg _) Q0.le
    have h3 := mul_nonneg (norm_nonneg ((W.DL β ρ (s - v))⁻¹)) (norm_nonneg ((W.DL ρ β (-(s - v)))⁻¹))
    nlinarith [norm_nonneg ((W.DL β ρ (s - v))⁻¹), norm_nonneg ((W.DL ρ β (-(s - v)))⁻¹),
      mul_nonneg (norm_nonneg (W.DL (B.star ρ) β (0 - v - s))) (norm_nonneg (W.DL ρ (B.star β) (0 + v + s)))]


structure MovedFormPartner (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (Q : ℝ) (β β' : B.Form) (z : ℂ) : Prop where
  pβ : W.Pool c i β
  pβ' : W.Pool c i β'
  ne : β ≠ β'
  z2 : IsZeroInRegion W c i β β' (conj z)
  z1 : IsZeroInRegion W c i β' β z
  u1 : ∀ ρ w, W.Pool c i ρ → IsZeroInRegion W c i β ρ w → ρ = β'
  u2 : ∀ ρ w, W.Pool c i ρ → IsZeroInRegion W c i ρ β w → ρ = β'
  eps : 1 ≤ Q * (-z.re)

def MemberFactorBound (Q : ℝ) (β' ρ : B.Form) (z u : ℂ) : ℝ :=
  if ρ = β' then Q ^ 5 * ((min 1 ‖u - conj z‖)⁻¹ + (min 1 ‖u + z‖)⁻¹) else Q ^ 6

lemma memberFactorBound_nonneg (Q0 : 0 ≤ Q) (β' ρ : B.Form) (z u : ℂ) : 0 ≤ MemberFactorBound Q β' ρ z u := by
  unfold MemberFactorBound; split_ifs <;> positivity

lemma mem_fac (g : Gd W c i Q) {β β' : B.Form} {z : ℂ} (P : MovedFormPartner W c i Q β β' z) {ρ : B.Form}
    (pρ : W.Pool c i ρ) {s v : ℂ}
    (hs1 : W.ι i ≤ s.re) (hs2 : s.re ≤ W.ι i + dl W i) (hs3 : |s.im| ≤ 3 * W.H c i)
    (hv1 : W.ι i ≤ v.re) (hv2 : v.re ≤ W.ι i + dl W i + ee W i) (hv3 : |v.im| ≤ 3 * W.H c i) :
    ‖W.pf 0 (β, s) (ρ, v)‖ ≤ MemberFactorBound Q β' ρ z (s - v) ∧ ‖W.pf 0 (ρ, v) (β, s)‖ ≤ MemberFactorBound Q β' ρ z (s - v) := by
  obtain ⟨h1, h2⟩ := norm_pairFactor_le_sq_mul_inv_DL g P.pβ pρ hs1 hs2 hs3 hv1 hv2 hv3
  have ba := g.ba
  have bq := g.bq
  have e0 := g.e0
  have eb := g.eb
  have a1 := g.a1
  have H1 := g.H1
  have big := g.big
  have Q0 := g.Q0
  rw [dl_eq_bb] at hs2 hv2
  have hr : |(s - v).re| ≤ qq W i := by
    rw [Complex.sub_re, abs_le]; constructor <;> linarith
  have hr2 : |(s - v).re| ≤ 1 / 2 := by
    rw [Complex.sub_re, abs_le]; constructor <;> linarith
  have hi : |(s - v).im| ≤ 7 * W.H c i := by
    rw [Complex.sub_im, abs_le]; have := abs_le.1 hs3; have := abs_le.1 hv3; constructor <;> linarith
  have hi' : |(s - v).im| ≤ W.T i ^ (c.C₁ + 1) := by linarith
  have key : Q ^ 2 * (‖(W.DL β ρ (s - v))⁻¹‖ * ‖(W.DL ρ β (-(s - v)))⁻¹‖) ≤ MemberFactorBound Q β' ρ z (s - v) := by
    unfold MemberFactorBound
    split_ifs with hρ
    · subst hρ
      have := sing_inv g P.pβ P.pβ' P.ne P.z2 P.z1 P.eps hr hi'
      calc _ ≤ Q ^ 2 * (Q ^ 3 * ((min 1 ‖s - v - conj z‖)⁻¹ + (min 1 ‖s - v + z‖)⁻¹)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    · obtain ⟨r1, r2⟩ := reg_inv g P.pβ pρ P.u1 P.u2 hρ hr hr2 hi
      calc _ ≤ Q ^ 2 * (Q ^ 2 * Q ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul r1 r2 (norm_nonneg _) (by positivity)) (by positivity)
        _ = _ := by ring
  exact ⟨h1.trans key, h2.trans key⟩

def kindFirstForm : Kind B → B.Form
  | .inl π => π
  | .inr (π, _, _) => π

def MovedPairFactorBound (Q : ℝ) (β' : B.Form) (z : ℂ) (κ : Kind B) (u : ℂ) : ℝ :=
  if kindFirstForm κ = β' then Q ^ 11 * ((min 1 ‖u - conj z‖)⁻¹ + (min 1 ‖u + z‖)⁻¹) else Q ^ 12

lemma pair_q (g : Gd W c i Q) {β β' : B.Form} {z : ℂ} (P : MovedFormPartner W c i Q β β' z) {M : Set B.Form}
    (hβ' : β' ∉ M) {κ : Kind B} {ya s : ℂ}
    (hk : (∃ ρ, κ = .inl ρ) ∨ ∃ p p' w, κ = .inr (p, p', w) ∧ p' ∈ M)
    (hm : ∀ u ∈ kindPointMembers (κ, ya), W.Pool c i u.1 ∧ W.ι i ≤ u.2.re ∧ u.2.re ≤ W.ι i + dl W i + ee W i ∧
      |u.2.im| ≤ 3 * W.H c i)
    (hs1 : W.ι i ≤ s.re) (hs2 : s.re ≤ W.ι i + dl W i) (hs3 : |s.im| ≤ 3 * W.H c i) :
    ‖pfG W 0 (κ, ya) (.inl β, s)‖ ≤ MovedPairFactorBound Q β' z κ (s - ya) ∧
      ‖pfG W 0 (.inl β, s) (κ, ya)‖ ≤ MovedPairFactorBound Q β' z κ (s - ya) := by
  have Q1 := g.Q1
  have Q0 := g.Q0
  have p5 : Q ^ 5 ≤ Q ^ 11 := pow_le_pow_right₀ Q1 (by norm_num)
  have p6 : Q ^ 6 ≤ Q ^ 12 := pow_le_pow_right₀ Q1 (by norm_num)
  rcases hk with ⟨ρ, rfl⟩ | ⟨p, p', w, rfl, hp'⟩
  · have hρ := hm (ρ, ya) (by simp [kindPointMembers])
    obtain ⟨f1, f2⟩ := mem_fac g P hρ.1 hs1 hs2 hs3 hρ.2.1 hρ.2.2.1 hρ.2.2.2
    have key : MemberFactorBound Q β' ρ z (s - ya) ≤ MovedPairFactorBound Q β' z (.inl ρ) (s - ya) := by
      unfold MemberFactorBound MovedPairFactorBound kindFirstForm
      split_ifs
      · exact mul_le_mul_of_nonneg_right p5 (by positivity)
      · exact p6
    simp only [pfG, kindPointMembers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact ⟨f2.trans key, f1.trans key⟩
  · have m1 := hm (p, ya) (by simp [kindPointMembers])
    have m2 := hm (p', ya - w) (by simp [kindPointMembers])
    obtain ⟨f1, f2⟩ := mem_fac g P m1.1 hs1 hs2 hs3 m1.2.1 m1.2.2.1 m1.2.2.2
    obtain ⟨f3, f4⟩ := mem_fac g P m2.1 hs1 hs2 hs3 m2.2.1 m2.2.2.1 m2.2.2.2
    have ne : p' ≠ β' := fun h => hβ' (h ▸ hp')
    have e3 : MemberFactorBound Q β' p' z (s - (ya - w)) = Q ^ 6 := by unfold MemberFactorBound; rw [if_neg ne]
    have key : MemberFactorBound Q β' p z (s - ya) * Q ^ 6 ≤ MovedPairFactorBound Q β' z (.inr (p, p', w)) (s - ya) := by
      unfold MemberFactorBound MovedPairFactorBound kindFirstForm
      split_ifs
      · rw [show Q ^ 11 = Q ^ 5 * Q ^ 6 by ring]; nlinarith [pow_pos Q0 6, pow_pos Q0 5]
      · rw [show Q ^ 12 = Q ^ 6 * Q ^ 6 by ring]
    have hF := memberFactorBound_nonneg Q0.le β' p z (s - ya)
    simp only [pfG, kindPointMembers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, norm_mul]
    rw [e3] at f3 f4
    exact ⟨(mul_le_mul f2 f4 (norm_nonneg _) hF).trans key, (mul_le_mul f1 f3 (norm_nonneg _) hF).trans key⟩

end ArtinGaloisProofs.HorizontalEndsEstimate
