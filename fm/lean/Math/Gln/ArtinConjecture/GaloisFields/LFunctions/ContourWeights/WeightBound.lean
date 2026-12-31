import Gln.ArtinConjecture.GaloisFields.LFunctions.ContourWeights.Couples
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace ArtinGaloisProofs.ContourWeightMass
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {Q : ℝ} {M : Set B.Form}

def sv (W : TowerWithFamilies B) (i : W.Fam) (M : Set B.Form) (π : B.Form) (t : ℝ) : ℂ :=
  ((W.ι i + if π ∈ M then bb W i else 0 : ℝ) : ℂ) + t * I
def dv (W : TowerWithFamilies B) (i : W.Fam) (t : ℝ) : ℂ := ((W.ι i : ℝ) : ℂ) + t * I

lemma mems_pt_inl (π : B.Form) (t : ℝ) : kindPointMembers (pt W i M (.inl π) t) = [(π, sv W i M π t)] := by
  simp [pt, kindPointMembers, sv, bb]
lemma mems_pt_inr (p p' : B.Form) (w : ℂ) (t : ℝ) :
    kindPointMembers (pt W i M (.inr (p, p', w)) t) = [(p, dv W i t), (p', dv W i t - w)] := by simp [pt, kindPointMembers, dv]

lemma mem_facts (g : Gd W c i Q) (hM : Choice W c i M) {ξ : KindPoint B} (h : OnC W c i M ξ) : ∀ a ∈ kindPointMembers ξ,
    W.Pool c i a.1 ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ W.ι i + bb W i ∧ |a.2.im| ≤ 3 * W.H c i := by
  obtain ⟨κ, ξ₂⟩ := ξ
  obtain ⟨hk, t, ht, he⟩ := h
  rw [he]
  have := g.e0
  have := g.eb
  match κ, hk, ht with
  | .inl π, hk, ht =>
    have h' : |t| ≤ 3 * W.H c i := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    simp only [mems_pt_inl, List.mem_singleton, forall_eq]
    refine ⟨hk, ?_, ?_, by simpa [sv] using h'⟩ <;> simp [sv] <;> split_ifs <;> linarith
  | .inr (p, p', w), hk, ht =>
    obtain ⟨hp, hp', _, _, _, _, _, hn, he', _⟩ := couple_facts g hM hk
    simp only [mems_pt_inr, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨hp, ?_, ?_, ?_⟩, hp', ?_, ?_, ?_⟩ <;>
      simp [dv] <;> first | exact ht.1 | exact ht.2 | linarith

lemma length_members_le_two₂ (ξ : KindPoint B) : (kindPointMembers ξ).length ≤ 2 := by
  match ξ with
  | (.inl π, s) => simp [kindPointMembers]
  | (.inr (p, p', w), s) => simp [kindPointMembers]

lemma prod_le (g : Gd W c i Q) (l : List ℂ) (h : ∀ x ∈ l, ‖x‖ ≤ Q) : ‖l.prod‖ ≤ Q ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul h.1 (ih h.2) (norm_nonneg _) g.Q0.le

lemma norm_listPairProduct_le_pow_four (g : Gd W c i Q) (l l' : List (Ptc B)) (hl : l.length ≤ 2) (hl' : l'.length ≤ 2)
    (h : ∀ a ∈ l, ∀ b ∈ l', ‖W.DL a.1 (B.star b.1) (0 + a.2 + b.2)‖ ≤ Q) : ‖ContinuedListDirichletProduct W l l' 0‖ ≤ Q ^ 4 := by
  unfold ContinuedListDirichletProduct
  have : ∀ x ∈ l.map (fun a => (l'.map fun b => W.DL a.1 (B.star b.1) (0 + a.2 + b.2)).prod), ‖x‖ ≤ Q ^ 2 := by
    simp only [List.forall_mem_map]
    intro a ha
    refine (prod_le g _ ?_).trans (g.pw (by simpa using hl'))
    simp only [List.forall_mem_map]
    exact h a ha
  match l, hl, this with
  | [], _, _ => simpa using one_le_pow₀ g.Q1
  | [a], h1, h2 => simpa using (h2 _ (List.mem_map_of_mem (List.mem_singleton_self a))).trans (g.pw (show 2 ≤ 4 by norm_num))
  | [a, b], h1, h2 =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, norm_mul]
    refine (mul_le_mul (h2 _ ?_) (h2 _ ?_) (norm_nonneg _) (pow_nonneg g.Q0.le 2)).trans (le_of_eq (by ring))
    all_goals simp

lemma num_le (g : Gd W c i Q) (hM : Choice W c i M) {ξ ξ₁ : KindPoint B} (h : OnC W c i M ξ) (h₁ : OnC W c i M ξ₁) :
    ‖ContinuedListDirichletProduct W (hmL ξ) (hmL ξ₁) 0‖ ≤ Q ^ 4 ∧ ‖ContinuedListDirichletProduct W (kindPointMembers ξ) (kindPointMembers ξ₁) 0‖ ≤ Q ^ 4 := by
  have := g.ba
  have := g.e0
  have := g.a1
  refine ⟨norm_listPairProduct_le_pow_four g _ _ (by simpa [hmL] using length_members_le_two₂ ξ) (by simpa [hmL] using length_members_le_two₂ ξ₁) ?_,
    norm_listPairProduct_le_pow_four g _ _ (length_members_le_two₂ ξ) (length_members_le_two₂ ξ₁) ?_⟩
  · simp only [hmL, List.forall_mem_map]
    intro a ha b hb
    obtain ⟨pa, a1, a2, a3⟩ := mem_facts g hM h a ha
    obtain ⟨pb, b1, b2, b3⟩ := mem_facts g hM h₁ b hb
    rw [g.ss]
    have := abs_le.1 a3
    have := abs_le.1 b3
    refine g.up _ _ (g.star _ pa) pb _ ?_ ?_ ?_
    · rw [abs_of_nonpos (by simp; linarith)]; simp; linarith
    · rw [abs_of_nonpos (by simp; linarith)]; simp; linarith
    · rw [abs_le]; constructor <;> simp <;> linarith [g.H1]
  · intro a ha b hb
    obtain ⟨pa, a1, a2, a3⟩ := mem_facts g hM h a ha
    obtain ⟨pb, b1, b2, b3⟩ := mem_facts g hM h₁ b hb
    have := abs_le.1 a3
    have := abs_le.1 b3
    refine g.up _ _ pa (g.star _ pb) _ ?_ ?_ ?_
    · rw [abs_of_nonneg (by simp; linarith)]; simp; linarith
    · rw [abs_of_nonneg (by simp; linarith)]; simp; linarith
    · rw [abs_le]; constructor <;> simp <;> linarith [g.H1]

lemma norm_inv_pairL_single_single_le (g : Gd W c i Q) (hM : Choice W c i M) {π π₁ : B.Form} (p : W.Pool c i π) (p₁ : W.Pool c i π₁)
    {t t₁ : ℝ} (ht : |t| ≤ 3 * W.H c i) (ht₁ : |t₁| ≤ 3 * W.H c i) :
    ‖(W.DL π π₁ (sv W i M π t - sv W i M π₁ t₁))⁻¹‖ ≤ Q ^ 2 := by
  have := g.e0
  have := g.eb
  have := g.bq
  have := g.H1
  have := abs_le.1 ht
  have := abs_le.1 ht₁
  set u := sv W i M π t - sv W i M π₁ t₁ with hu
  have hi : |u.im| ≤ 6 * W.H c i := by rw [hu, abs_le]; constructor <;> simp [sv] <;> linarith
  by_cases ne : π = π₁
  · subst ne
    exact (norm_inv_pairL_diag_le_of_re_eq_zero g p (by simp [u, sv]) (by linarith)).trans (le_self_pow₀ g.Q1 (by norm_num))
  refine far g p p₁ ne (by rw [hu, abs_le]; constructor <;> simp [sv] <;> split_ifs <;> linarith) (by linarith) ?_
  intro w hw
  by_cases hwi : 7 * W.H c i < |w.im|
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im]
    have := abs_sub_abs_le_abs_sub w.im u.im
    rw [abs_sub_comm] at this
    linarith [g.ba, g.a1]
  push Not at hwi
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re]
  have hn := g.neg _ _ _ p p₁ hw
  by_cases hwr : -ee W i ≤ w.re
  · have hc : Couple W c i π π₁ w := ⟨ne, p, p₁, hw.2.2, hwr, hwi⟩
    have := hM.1 _ _ _ hc
    by_cases hπ : π ∈ M
    · have hπ₁ : π₁ ∉ M := this.1 hπ
      rw [abs_of_nonneg] <;> simp [u, sv, hπ, hπ₁] <;> linarith
    · have hπ₁ : π₁ ∈ M := by tauto
      rw [abs_of_nonpos] <;> simp [u, sv, hπ, hπ₁] <;> linarith
  push Not at hwr
  have nM : π ∉ M ∧ π₁ ∉ M := by
    constructor <;> intro hm <;> obtain ⟨ρ, v, hc⟩ := hM.2 _ hm
    · have := g.uniq _ _ _ _ _ p p₁ hc.2.1 hw (g.flip _ _ _ hc.2.1 p (g.coupleIsZeroInRegion _ _ _ hc))
      rw [this.2, Complex.conj_re] at hwr
      have hv : -ee W i ≤ v.re := hc.2.2.2.2.1
      linarith
    · have := g.uniq _ _ _ _ _ p₁ p hc.2.1 (g.flip _ _ _ p p₁ hw) (g.flip _ _ _ hc.2.1 p₁ (g.coupleIsZeroInRegion _ _ _ hc))
      have := congrArg Complex.re this.2
      simp only [Complex.conj_re] at this
      have hv : -ee W i ≤ v.re := hc.2.2.2.2.1
      linarith
  rw [abs_of_nonneg] <;> simp [u, sv, nM.1, nM.2] <;> linarith

lemma norm_inv_pairL_double_single_le (g : Gd W c i Q) (hM : Choice W c i M) {p p' ρ : B.Form} {w : ℂ}
    (hk : IsAdmissibleKind W c i M (.inr (p, p', w))) (pρ : W.Pool c i ρ) {t t₁ : ℝ} (ht : |t| ≤ 3 * W.H c i)
    (hg : |t - w.im| ≤ 3 * W.H c i) (ht₁ : |t₁| ≤ 3 * W.H c i) :
    ‖(W.DL p ρ (dv W i t - sv W i M ρ t₁))⁻¹‖ * ‖(W.DL p' ρ (dv W i t - w - sv W i M ρ t₁))⁻¹‖ ≤ Q ^ 4 ∧
    ‖(W.DL ρ p (sv W i M ρ t₁ - dv W i t))⁻¹‖ * ‖(W.DL ρ p' (sv W i M ρ t₁ - (dv W i t - w)))⁻¹‖ ≤ Q ^ 4 := by
  obtain ⟨hp, hp', ne, hm', hm, hz, hz', hn, he, up, up', fp, fp'⟩ := couple_facts g hM hk
  have := g.e0
  have := g.eb
  have := g.bq
  have := g.ba
  have := g.a1
  have := g.H1
  have := g.big
  have := abs_le.1 ht
  have := abs_le.1 hg
  have := abs_le.1 ht₁
  by_cases h1 : ρ = p
  · subst h1
    have z0 : ∀ v, ¬IsZeroInRegion W c i ρ ρ v := fun v h => ne (up _ _ hp h).1
    constructor
    · refine (cancel g hp hp' hp ne.symm z0 hz' ?_ ?_ ?_ ?_ ?_).trans (g.pw (by norm_num))
      · simp [dv, sv, hm]
      · rw [abs_le]; constructor <;> simp [dv, sv] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv, sv, hm] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv, sv] <;> linarith
      · apply norm_imag_le <;> simp [dv, sv, hm]; ring
    · refine (cancel g hp hp hp' ne z0 hz ?_ ?_ ?_ ?_ ?_).trans (g.pw (by norm_num))
      · simp [dv, sv, hm]
      · rw [abs_le]; constructor <;> simp [dv, sv] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv, sv, hm] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv, sv] <;> linarith
      · exact le_of_eq (by congr 1; ring)
  by_cases h2 : ρ = p'
  · subst h2
    have z0 : ∀ v, ¬IsZeroInRegion W c i ρ ρ v := fun v h => ne.symm (up' _ _ hp' h).1
    constructor
    · refine (mul_le_mul (far g hp hp' ne ?_ ?_ ?_) (diag3 g hp' z0 ?_ ?_ ?_) (norm_nonneg _)
        (pow_nonneg g.Q0.le 2)).trans (le_of_eq (by ring))
      · rw [abs_le]; constructor <;> simp [dv, sv, hm'] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv, sv] <;> linarith
      · intro v hv
        rw [(up _ _ hp' hv).2]
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        rw [abs_of_nonpos] <;> simp [dv, sv, hm'] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv, sv, hm'] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv, sv, hm'] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv, sv] <;> linarith
    · refine (mul_le_mul (far g hp' hp ne.symm ?_ ?_ ?_) (diag3 g hp' z0 ?_ ?_ ?_) (norm_nonneg _)
        (pow_nonneg g.Q0.le 2)).trans (le_of_eq (by ring))
      · rw [abs_le]; constructor <;> simp [dv, sv, hm'] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv, sv] <;> linarith
      · intro v hv
        rw [(up' _ _ hp hv).2]
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        rw [abs_of_nonneg] <;> simp [dv, sv, hm'] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv, sv, hm'] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv, sv, hm'] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv, sv] <;> linarith
  constructor
  · refine (mul_le_mul (free g hp pρ (Ne.symm h1) (fun v h => h2 (up _ _ pρ h).1) ?_ ?_)
      (free g hp' pρ (Ne.symm h2) (fun v h => h1 (up' _ _ pρ h).1) ?_ ?_) (norm_nonneg _) g.Q0.le).trans
      ((le_of_eq (pow_two Q).symm).trans (g.pw (by norm_num)))
    all_goals rw [abs_le]; constructor <;> simp [dv, sv] <;> (try split_ifs) <;> linarith
  · refine (mul_le_mul (free g pρ hp h1 (fun v h => h2 (fp _ _ pρ h)) ?_ ?_)
      (free g pρ hp' h2 (fun v h => h1 (fp' _ _ pρ h)) ?_ ?_) (norm_nonneg _) g.Q0.le).trans
      ((le_of_eq (pow_two Q).symm).trans (g.pw (by norm_num)))
    all_goals rw [abs_le]; constructor <;> simp [dv, sv] <;> (try split_ifs) <;> linarith

lemma norm_inv_pairL_double_double_le (g : Gd W c i Q) (hM : Choice W c i M) {p p' q q' : B.Form} {w v : ℂ}
    (hk : IsAdmissibleKind W c i M (.inr (p, p', w))) (hk₁ : IsAdmissibleKind W c i M (.inr (q, q', v))) {t t₁ : ℝ}
    (ht : |t| ≤ 3 * W.H c i) (hg : |t - w.im| ≤ 3 * W.H c i) (ht₁ : |t₁| ≤ 3 * W.H c i)
    (hg₁ : |t₁ - v.im| ≤ 3 * W.H c i) :
    ‖(W.DL p q (dv W i t - dv W i t₁))⁻¹‖ * ‖(W.DL p q' (dv W i t - (dv W i t₁ - v)))⁻¹‖ *
    (‖(W.DL p' q (dv W i t - w - dv W i t₁))⁻¹‖ * ‖(W.DL p' q' (dv W i t - w - (dv W i t₁ - v)))⁻¹‖) ≤ Q ^ 4 := by
  obtain ⟨hp, hp', ne, hm', hm, hz, hz', hn, he, up, up', fp, fp'⟩ := couple_facts g hM hk
  obtain ⟨hq, hq', neq, hmq', hmq, hzq, hzq', hnq, heq, uq, uq', -, -⟩ := couple_facts g hM hk₁
  have := g.e0
  have := g.eb
  have := g.bq
  have := g.ba
  have := g.a1
  have := g.H1
  have := g.big
  have := abs_le.1 ht
  have := abs_le.1 hg
  have := abs_le.1 ht₁
  have := abs_le.1 hg₁
  by_cases h : p = q
  · subst h
    obtain ⟨rfl, rfl⟩ := up _ _ hq' hzq
    have z0 : ∀ x, ¬IsZeroInRegion W c i p p x := fun x h => ne (up _ _ hp h).1
    have z0' : ∀ x, ¬IsZeroInRegion W c i q' q' x := fun x h => ne.symm (up' _ _ hp' h).1
    have h1 : ‖(W.DL p p (dv W i t - dv W i t₁))⁻¹‖ * ‖(W.DL p q' (dv W i t - (dv W i t₁ - v)))⁻¹‖ ≤ Q ^ 2 := by
      refine cancel g hp hp hp' ne z0 hz ?_ ?_ ?_ ?_ ?_
      · simp [dv]
      · rw [abs_le]; constructor <;> simp [dv] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv] <;> linarith
      · exact le_of_eq (by congr 1; ring)
    have h2 : ‖(W.DL q' q' (dv W i t - v - (dv W i t₁ - v)))⁻¹‖ * ‖(W.DL q' p (dv W i t - v - dv W i t₁))⁻¹‖ ≤ Q ^ 2 := by
      refine cancel g hp' hp' hp ne.symm z0' hz' ?_ ?_ ?_ ?_ ?_
      · simp [dv]
      · rw [abs_le]; constructor <;> simp [dv] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv] <;> linarith
      · apply norm_imag_le <;> simp [dv]; ring
    refine (mul_le_mul h1 ((mul_comm _ _).trans_le h2) (by positivity) (pow_nonneg g.Q0.le 2)).trans (le_of_eq (by ring))
  have a : p ≠ q' := fun h => hm (h ▸ hmq')
  have b : p' ≠ q := fun h => hmq (h ▸ hm')
  have d : p' ≠ q' := fun he' => h
    (g.uniq _ _ _ _ _ hp' hp hq hz' (he'.symm ▸ hzq')).1
  refine (mul_le_mul (mul_le_mul (free g hp hq h (fun x h' => b (up _ _ hq h').1.symm) ?_ ?_)
      (free g hp hq' a (fun x h' => d (up _ _ hq' h').1.symm) ?_ ?_) (norm_nonneg _) g.Q0.le)
    (mul_le_mul (free g hp' hq b (fun x h' => h (up' _ _ hq h').1.symm) ?_ ?_)
      (free g hp' hq' d (fun x h' => a (up' _ _ hq' h').1.symm) ?_ ?_) (norm_nonneg _) g.Q0.le)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg g.Q0.le g.Q0.le)).trans (le_of_eq (by ring))
  all_goals rw [abs_le]; constructor <;> simp [dv] <;> linarith

lemma den_le (g : Gd W c i Q) (hM : Choice W c i M) {ξ ξ₁ : KindPoint B} (h : OnC W c i M ξ) (h₁ : OnC W c i M ξ₁) :
    ‖(ContinuedListDirichletProduct W (kindPointMembers ξ) (hmL ξ₁) 0)⁻¹‖ ≤ Q ^ 4 := by
  obtain ⟨κ, x⟩ := ξ
  obtain ⟨κ₁, x₁⟩ := ξ₁
  obtain ⟨hk, t, ht, he⟩ := h
  obtain ⟨hk₁, t₁, ht₁, he₁⟩ := h₁
  rw [he, he₁]
  match κ, hk, ht, κ₁, hk₁, ht₁ with
  | .inl π, hk, ht, .inl π₁, hk₁, ht₁ =>
    have := norm_inv_pairL_single_single_le g hM hk hk₁ (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) (abs_le.2 ⟨by linarith [ht₁.1], ht₁.2⟩)
    simpa [ContinuedListDirichletProduct, hmL, mems_pt_inl, g.ss, ← sub_eq_add_neg] using this.trans (g.pw (show 2 ≤ 4 by norm_num))
  | .inl π, hk, ht, .inr (q, q', v), hk₁, ht₁ =>
    simpa [ContinuedListDirichletProduct, hmL, mems_pt_inl, mems_pt_inr, g.ss, ← sub_eq_add_neg, sub_sub_eq_add_sub, add_sub, mul_comm] using
      (norm_inv_pairL_double_single_le g hM hk₁ hk ht₁.1 ht₁.2 (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)).2
  | .inr (p, p', w), hk, ht, .inl π₁, hk₁, ht₁ =>
    simpa [ContinuedListDirichletProduct, hmL, mems_pt_inl, mems_pt_inr, g.ss, ← sub_eq_add_neg, mul_comm] using
      (norm_inv_pairL_double_single_le g hM hk hk₁ ht.1 ht.2 (abs_le.2 ⟨by linarith [ht₁.1], ht₁.2⟩)).1
  | .inr (p, p', w), hk, ht, .inr (q, q', v), hk₁, ht₁ =>
    have := norm_inv_pairL_double_double_le g hM hk hk₁ ht.1 ht.2 ht₁.1 ht₁.2
    simp only [ContinuedListDirichletProduct, hmL, mems_pt_inr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      g.ss, zero_add, ← sub_eq_add_neg, mul_inv, norm_mul]
    exact this

lemma res_inv (g : Gd W c i Q) {π : B.Form} (p : W.Pool c i π) (hz : ∀ w, ¬IsZeroInRegion W c i π π w) :
    1 ≤ Q * W.Res π := g.low0 π π p p hz 0
      (by simp; linarith [g.bq, g.e0, g.eb]) (by simp; linarith [g.H1])

lemma deriv_low (g : Gd W c i Q) {p p' : B.Form} {w : ℂ} (hc : Couple W c i p p' w) :
    1 ≤ Q * ‖deriv (W.DD p p') w‖ := by
  obtain ⟨_, hp, hp', h0, hre, him⟩ := id hc
  have hz := g.coupleIsZeroInRegion _ _ _ hc
  replace hre : -ee W i ≤ w.re := hre
  have hn := g.neg _ _ _ hp hp' hz
  have lim := (hasDerivAt_iff_tendsto_slope.1 (g.diff _ _ _ hc).hasDerivAt).norm.const_mul Q
  refine ge_of_tendsto lim ?_
  have ev : ∀ᶠ z in 𝓝 w, ‖z - w‖ < ee W i := by
    filter_upwards [Metric.ball_mem_nhds w g.e0] with z hz
    simpa [dist_eq_norm] using hz
  filter_upwards [self_mem_nhdsWithin, ev.filter_mono nhdsWithin_le_nhds] with z hne hzw
  have h1 := (Complex.abs_re_le_norm (z - w)).trans_lt hzw
  have h2 := (Complex.abs_im_le_norm (z - w)).trans_lt hzw
  simp only [Complex.sub_re, Complex.sub_im] at h1 h2
  have := abs_lt.1 h1
  have := abs_lt.1 h2
  have := abs_le.1 him
  have := g.eb
  have := g.bq
  have := g.ba
  have := g.a1
  have := g.big
  have := g.e0
  have hl := g.low1 _ _ hp hp' w hz z (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)
  rw [min_eq_right (by linarith)] at hl
  have hne' : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [slope_def_field, h0, sub_zero, norm_div, mul_div_assoc', le_div_iff₀ hne', one_mul]
  exact hl

lemma wt_le (g : Gd W c i Q) (hM : Choice W c i M) {ξ : KindPoint B} (h : OnC W c i M ξ) :
    ‖wt W c i ξ‖ ≤ Q ^ 8 / rho W ξ.1 := by
  have := g.e0
  have := g.eb
  have := g.bq
  have := g.ba
  have := g.a1
  have := g.H1
  have := g.big
  obtain ⟨κ, x⟩ := ξ
  obtain ⟨hk, t, ht, he⟩ := h
  rw [he]
  match κ, hk, ht with
  | .inl π, hk, ht =>
    have h' : |t| ≤ 3 * W.H c i := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    have h1 := g.om π hk (sv W i M π t) (by simp [sv]; split_ifs <;> linarith)
      (by simp [sv]; split_ifs <;> linarith) (by simpa [sv] using h')
    show ‖W.ω i π (sv W i M π t) * W.χ c i (sv W i M π t)‖ ≤ Q ^ 8 / W.Res π
    exact h1.trans (div_le_div_of_nonneg_right (le_self_pow₀ g.Q1 (by norm_num)) (norm_nonneg _))
  | .inr (p, p', w), hk, ht =>
    obtain ⟨hp, hp', ne, -, -, hz, hz', hn, he', up, up', -, -⟩ := couple_facts g hM hk
    have := abs_le.1 ht.1
    have := abs_le.1 ht.2
    have e : pt W i M (.inr (p, p', w)) t = (.inr (p, p', w), dv W i t) := by simp [pt, dv]
    rw [e]
    show ‖W.ω i p (dv W i t) * W.χ c i (dv W i t) * (W.ω i p' (dv W i t - w) * W.χ c i (dv W i t - w)) *
      W.DL (B.star p) p' (-dv W i t - (dv W i t - w)) * W.DL p (B.star p') (dv W i t + (dv W i t - w)) *
      (W.DL p' p (-w))⁻¹ * (deriv (W.DD p p') w)⁻¹‖ ≤ Q ^ 8 / -w.re
    have o : ∀ π s, W.Pool c i π → (∀ v, ¬IsZeroInRegion W c i π π v) → W.ι i ≤ s.re → s.re ≤ 2 * W.ι i →
        |s.im| ≤ 3 * W.H c i → ‖W.ω i π s * W.χ c i s‖ ≤ Q ^ 2 := by
      intro π s hπ hz a b d
      have hr := res_inv g hπ hz
      have r0 : 0 < W.Res π := lt_of_not_ge fun hh => by nlinarith [g.Q0]
      refine (g.om π hπ s a b d).trans ?_
      rw [div_le_iff₀ r0]; nlinarith [g.Q0]
    have h1 := o p (dv W i t) hp (fun v h => ne (up _ _ hp h).1) (by simp [dv]) (by simp [dv]; linarith)
      (by simpa [dv] using ht.1)
    have h2 := o p' (dv W i t - w) hp' (fun v h => ne.symm (up' _ _ hp' h).1) (by simp [dv]; linarith)
      (by simp [dv]; linarith) (by simpa [dv] using ht.2)
    have h3 : ‖W.DL (B.star p) p' (-dv W i t - (dv W i t - w))‖ ≤ Q := by
      refine g.up _ _ (g.star _ hp) hp' _ ?_ ?_ ?_
      · rw [abs_of_nonpos] <;> simp [dv] <;> linarith
      · rw [abs_of_nonpos] <;> simp [dv] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv] <;> linarith
    have h4 : ‖W.DL p (B.star p') (dv W i t + (dv W i t - w))‖ ≤ Q := by
      refine g.up _ _ hp (g.star _ hp') _ ?_ ?_ ?_
      · rw [abs_of_nonneg] <;> simp [dv] <;> linarith
      · rw [abs_of_nonneg] <;> simp [dv] <;> linarith
      · rw [abs_le]; constructor <;> simp [dv] <;> linarith
    have h5 : ‖(W.DL p' p (-w))⁻¹‖ ≤ Q / -w.re := by
      rw [DL_eq_DD_of_ne ne.symm]
      refine inv_le g (by linarith) (le_trans ?_ (g.low1 _ _ hp' hp _ hz' (-w) ?_ ?_))
      · refine le_min (by linarith) (le_trans ?_ (Complex.re_le_norm _))
        simp; linarith
      · rw [abs_le]; constructor <;> simp <;> linarith
      · have := hk.1.2.2.2.2.2
        simp; linarith
    have h6 : ‖(deriv (W.DD p p') w)⁻¹‖ ≤ Q := by
      simpa using inv_le g one_pos (deriv_low g hk.1)
    have q := g.Q0
    calc _ ≤ Q ^ 2 * Q ^ 2 * Q * Q * (Q / -w.re) * Q := by
          simp only [norm_mul] at h1 h2 ⊢
          have hq0 : 0 ≤ Q / -w.re := div_nonneg q.le (by linarith)
          gcongr
      _ = _ := by ring

end ArtinGaloisProofs.ContourWeightMass
