import Gln.ArtinConjecture.GaloisFields.LFunctions.WickPairings.MainTerms
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Legs
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.IdlePieceBound

def IsContinuousBounded {X : Type} [TopologicalSpace X] (f : X → ℂ) : Prop := Continuous f ∧ ∃ b, ∀ x, ‖f x‖ ≤ b

section cb
variable {X : Type} [TopologicalSpace X] {f g : X → ℂ}

lemma IsContinuousBounded.const (z : ℂ) : IsContinuousBounded fun _ : X => z := ⟨continuous_const, ‖z‖, fun _ => le_rfl⟩
lemma IsContinuousBounded.add (hf : IsContinuousBounded f) (hg : IsContinuousBounded g) : IsContinuousBounded fun x => f x + g x := by
  obtain ⟨c1, b, hb⟩ := hf; obtain ⟨c2, b', hb'⟩ := hg
  exact ⟨c1.add c2, b + b', fun x => (norm_add_le _ _).trans (add_le_add (hb x) (hb' x))⟩
lemma IsContinuousBounded.mul (hf : IsContinuousBounded f) (hg : IsContinuousBounded g) : IsContinuousBounded fun x => f x * g x := by
  obtain ⟨c1, b, hb⟩ := hf; obtain ⟨c2, b', hb'⟩ := hg
  exact ⟨c1.mul c2, b * b', fun x => (norm_mul _ _).trans_le
    (mul_le_mul (hb x) (hb' x) (norm_nonneg _) ((norm_nonneg _).trans (hb x)))⟩
lemma IsContinuousBounded.neg (hf : IsContinuousBounded f) : IsContinuousBounded fun x => -f x := by
  obtain ⟨c1, b, hb⟩ := hf
  exact ⟨c1.neg, b, fun x => by rw [norm_neg]; exact hb x⟩
lemma IsContinuousBounded.int {w : ℝ → ℂ} {f : ℝ → ℂ} (hf : IsContinuousBounded f) (hw : Integrable w) : Integrable fun t => w t * f t := by
  obtain ⟨c1, b, hb⟩ := hf
  simpa only [mul_comm (w _)] using hw.bdd_mul c1.aestronglyMeasurable (Eventually.of_forall hb)

lemma CB_Sp {V : Type} (l : List V) : ∀ (F : X → List V → List V → ℂ),
    (∀ la lo, la ⊆ l → lo ⊆ l → la.length + lo.length = l.length → IsContinuousBounded fun x => F x la lo) → IsContinuousBounded fun x => SignedSplittingSum l (F x) := by
  induction l with
  | nil => intro F h; simpa [SignedSplittingSum] using h [] [] (by simp) (by simp) rfl
  | cons v l ih =>
    intro F h
    simp only [SignedSplittingSum, sub_eq_add_neg]
    refine (ih (fun x la lo => F x la (v :: lo)) fun la lo a b e => ?_).add
      (ih (fun x la lo => F x (v :: la) lo) fun la lo a b e => ?_).neg
    · exact h la (v :: lo) (List.Subset.trans a (List.subset_cons_self _ _)) (List.cons_subset_cons _ b) (by simp; omega)
    · exact h (v :: la) lo (List.cons_subset_cons _ a) (List.Subset.trans b (List.subset_cons_self _ _)) (by simp; omega)
end cb

lemma norm_signedSplitSum_le {V : Type} (l : List V) : ∀ (F : List V → List V → ℂ) (b : ℝ),
    (∀ la lo, la ⊆ l → lo ⊆ l → la.length + lo.length = l.length → ‖F la lo‖ ≤ b) → ‖SignedSplittingSum l F‖ ≤ 2 ^ l.length * b := by
  induction l with
  | nil => intro F b h; simpa [SignedSplittingSum] using h [] [] (by simp) (by simp) rfl
  | cons v l ih =>
    intro F b h
    simp only [SignedSplittingSum, List.length_cons]
    refine (norm_sub_le _ _).trans ((add_le_add (ih _ b fun la lo a c e => ?_) (ih _ b fun la lo a c e => ?_)).trans_eq (by ring))
    · exact h la (v :: lo) (List.Subset.trans a (List.subset_cons_self _ _)) (List.cons_subset_cons _ c) (by simp; omega)
    · exact h (v :: la) lo (List.cons_subset_cons _ a) (List.Subset.trans c (List.subset_cons_self _ _)) (by simp; omega)

def terms (n p q : ℕ) : List (Tm (Fin p ⊕ Fin q)) :=
  if h : p + q ≤ n then (expand n ((List.finRange p).map Sum.inl) ((List.finRange q).map Sum.inr) (by simpa using h)).choose else []

def TermCountBound (n A : ℕ) : ℕ := ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (2 * A + 1), (terms n p q).length

lemma terms_le {n A p q : ℕ} (hp : p ≤ n) (hq : q ≤ 2 * A) : (terms n p q).length ≤ TermCountBound n A :=
  (Finset.single_le_sum (f := fun q => (terms n p q).length) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun p => ∑ q ∈ Finset.range (2 * A + 1), (terms n p q).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega)))

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ Kn Kw : ℝ}
variable {M Y K₁ K₂ Kk : ℝ} {nB : ℕ} {a₀ : B.P → ℂ} {U : Set (B.P → ℂ)}

lemma norm_Pu_le_L0 (hv : UnshiftedWickData W c i M Y K₁ K₂ Kk nB a₀ U) {a b : B.P → ℂ} (ha : Sm W c i M a) (hb : Sm W c i M b) {z : ℂ}
    (hz : 0 ≤ z.re) : ‖ShiftedPairing₂ z a b‖ ≤ L0 W c i := by
  have h0 : ∀ f : B.P → ℂ, sh f ((0 : ℝ) : ℂ) = f := fun f => funext fun p => by simp [sh]
  refine (pair_le hv.api.1 hv.ax.pl (ha.summable_norm_sq_shift _) (hb.summable_norm_sq_shift _) (by rw [h0]; exact ha.zero) (by rw [h0]; exact hb.zero)
    (by linarith)).trans hv.L1.1

lemma differentiable_Pu {a b : B.P → ℂ} (hB : B.toPlaces.HasBoundedNormMultiplicity) (ha : (Function.support a).Finite) :
    Differentiable ℂ fun z => ShiftedPairing₂ z a b := by
  have e : (fun z => ShiftedPairing₂ z a b) = fun z => ∑ p ∈ ha.toFinset, sh a z p * sh b z (bar p) := by
    funext z
    exact tsum_eq_sum fun p hp => by simp [sh, show a p = 0 by simpa using hp]
  rw [e]
  refine Differentiable.fun_sum fun p _ => ?_
  have hne : ∀ p : B.P, (nm p : ℂ) ≠ 0 := fun p => by
    have := one_le_placeNorm_cast hB p
    exact_mod_cast (show (nm p : ℝ) ≠ 0 by linarith) 
  exact ((differentiable_id.neg.const_cpow (Or.inl (hne p))).const_mul (a p)).mul
    ((differentiable_id.neg.const_cpow (Or.inl (hne _))).const_mul (b (bar p)))

lemma list_le : ∀ {α : Type} (L : List α) (f : α → ℂ) (b : ℝ), 0 ≤ b → (∀ x ∈ L, ‖f x‖ ≤ b) → ‖(L.map f).prod‖ ≤ b ^ L.length := by
  intro α L f b hb h
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ']
    exact mul_le_mul (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (norm_nonneg _) hb

lemma list_diff {α : Type} (L : List α) (f : α → ℂ → ℂ) (h : ∀ x ∈ L, Differentiable ℂ (f x)) :
    Differentiable ℂ fun z => (L.map fun x => f x z).prod := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h x (by simp)).mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem line_bound (hx : Cx W c i e₂ Kn Kw) (hv : UnshiftedWickData W c i M Y K₁ K₂ Kk nB a₀ U)
    {b m l : B.P → ℂ} (hb : Sm W c i M b) (hm : m ∈ U) (hl : l ∈ U) {r₁ r₂ k : ℕ} (hr : r₁ + r₂ + k ≤ nB) (hr₂ : r₂ ≤ 2 * c.A)
    {w : ℝ → ℂ} (hw : Integrable w) (hK₁ : 0 ≤ K₁) (hKk : 0 ≤ Kk) {Kc Kh Ke : ℝ} (hKc : 0 ≤ Kc)
    (hT : L0 W c i ^ (2 * nB) ≤ W.T i)
    (hKe : ∀ q ≤ 2 * c.A, Kn * ((Kw * Kn) ^ q * (b0 W c i * (Kk * L0 W c i ^ nB * Y ^ (-c.ϑ / 2)))) ≤ Ke)
    (hlow : ∀ (t : ℝ) (med : List (B.P → ℂ)) (r : ℕ) (lg : Fin r → B.P → ℂ), med.length ≤ r₁ → r ≤ r₂ →
      (∀ a ∈ med, a = m) → (∀ j, lg j = l) → let u : ℂ := (3 * W.ι i : ℝ) + t * I
      ‖ArtinGalois.LabelledConfigurationBounds.main W c i e₂ (· ≤ c.R) (sh a₀ u) (med.map (sh · u)) (fun j => sh (lg j) u)‖ ≤ Kc)
    (hhigh : ∀ (med : List (B.P → ℂ)) (r : ℕ) (lg : Fin r → B.P → ℂ), med.length ≤ r₁ → r ≤ r₂ →
      (∀ a ∈ med, a = m) → (∀ j, lg j = l) → ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ u : ℂ, 0 ≤ u.re → ‖g u‖ ≤ W.T i) →
      ‖∫ t, w t * g ((3 * W.ι i : ℝ) + t * I) * ArtinGalois.LabelledConfigurationBounds.main W c i e₂ (c.R < ·) (sh a₀ ((3 * W.ι i : ℝ) + t * I))
        (med.map (sh · ((3 * W.ι i : ℝ) + t * I))) (fun j => sh (lg j) ((3 * W.ι i : ℝ) + t * I))‖ ≤ Kh) :
    ‖∫ t, w t * pr (sh b ((3 * W.ι i : ℝ) + t * I)) (sh b ((3 * W.ι i : ℝ) + t * I)) ^ k *
        mainPartSum W c i e₂ (sh a₀ ((3 * W.ι i : ℝ) + t * I)) (List.replicate r₁ (sh m ((3 * W.ι i : ℝ) + t * I)))
          (fun _ : Fin r₂ => sh l ((3 * W.ι i : ℝ) + t * I))‖ ≤
      TermCountBound nB c.A * ((∫ t, ‖w t‖) * L0 W c i ^ (2 * nB) * Kc + Kh) +
        (∫ t, ‖w t‖) * L0 W c i ^ (2 * nB) * (2 ^ (2 * c.A) * Ke) := by
  let u : ℝ → ℂ := fun t => (3 * W.ι i : ℝ) + t * I
  have hu : ∀ t, (u t).re = 3 * W.ι i := fun t => by simp [u]
  have hu0 : ∀ t, 0 ≤ (u t).re := fun t => by rw [hu]; linarith [hv.he.hi]
  have cu : Continuous u := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  obtain ⟨hL1, hL⟩ := hv.L1
  have hUm : ∀ {a}, a ∈ U → Sm W c i M a := fun ha => (hv.leg _ ha).1
  let φ : Fin r₁ ⊕ Fin r₂ → B.P → ℂ := Sum.elim (fun _ => m) (fun _ => l)
  have hφ : ∀ x, φ x ∈ U := by rintro (x | x) <;> assumption
  have hne : r₁ + r₂ ≤ nB := by omega
  let T := terms nB r₁ r₂
  obtain ⟨hT', eT⟩ : (∀ x ∈ T, x.1.length ≤ nB ∧ (∀ e ∈ x.1, e.1 ∈ (List.finRange r₁).map Sum.inl ++ (List.finRange r₂).map Sum.inr ∧
        e.2 ∈ (List.finRange r₁).map Sum.inl ++ (List.finRange r₂).map Sum.inr) ∧ x.2.1 ⊆ (List.finRange r₁).map Sum.inl ∧
        x.2.2 ⊆ (List.finRange r₂).map Sum.inr ∧ x.2.1.length ≤ ((List.finRange r₁).map Sum.inl : List (Fin r₁ ⊕ Fin r₂)).length ∧
        x.2.2.length ≤ ((List.finRange r₂).map Sum.inr : List (Fin r₁ ⊕ Fin r₂)).length) ∧ ∀ P F,
        SignedSplittingSum ((List.finRange r₂).map Sum.inr) (fun la lo => WickPairingSum P nB ((List.finRange r₁).map Sum.inl ++ lo) (F la)) =
          (T.map (val P F)).sum := by
    simp only [T, terms, dif_pos hne]
    exact (expand nB _ _ (by simpa using hne)).choose_spec
  let MQ : (ℕ → Prop) → Tm (Fin r₁ ⊕ Fin r₂) → ℝ → ℂ := fun Q x t => ArtinGalois.LabelledConfigurationBounds.main W c i e₂ Q (sh a₀ (u t))
    ((x.2.1.map φ).map (sh · (u t))) (fun j => sh ((x.2.2.map φ).get j) (u t))
  let g : Tm (Fin r₁ ⊕ Fin r₂) → ℂ → ℂ := fun x z => ShiftedPairing₂ z b b ^ k * (x.1.map fun e => ShiftedPairing₂ z (φ e.1) (φ e.2)).prod
  let E : ℝ → ℂ := fun t => ShiftedPairing₂ (u t) b b ^ k *
    SignedSplittingSum (List.ofFn fun _ : Fin r₂ => l) fun la lo => TotalWickPairingRemainder W c i e₂ nB a₀ la (List.replicate r₁ m ++ lo) (u t)
  have hid : ∀ t, w t * pr (sh b (u t)) (sh b (u t)) ^ k * mainPartSum W c i e₂ (sh a₀ (u t)) (List.replicate r₁ (sh m (u t)))
      (fun _ : Fin r₂ => sh l (u t)) =
      (T.map fun x => w t * (g x (u t) * MQ (· ≤ c.R) x t) + w t * g x (u t) * MQ (c.R < ·) x t).sum + w t * E t := by
    intro t
    have h1 := eq_signedSplitSum_mainTermOfRank_add_error hx hv (hu t) (med := List.replicate r₁ m) (lg := fun _ : Fin r₂ => l)
      (fun a ha => (List.eq_of_mem_replicate ha) ▸ hm) (fun _ => hl) hr₂ (by simpa using hne)
    rw [List.map_replicate] at h1
    have hmm : List.replicate r₁ m = ((List.finRange r₁).map (Sum.inl : _ → Fin r₁ ⊕ Fin r₂)).map φ := by
      simp [φ, Function.comp_def, List.map_const']
    have hll : (List.ofFn fun _ : Fin r₂ => l) = ((List.finRange r₂).map (Sum.inr : _ → Fin r₁ ⊕ Fin r₂)).map φ := by
      simp [φ, Function.comp_def, List.map_const', List.ofFn_const]
    have h2 := eT (fun e e' => ShiftedPairing₂ (u t) (φ e) (φ e')) fun la ρ =>
      MainTermOfRank W c i e₂ (· ≤ c.R) a₀ (la.map φ) (ρ.map φ) (u t) + MainTermOfRank W c i e₂ (c.R < ·) a₀ (la.map φ) (ρ.map φ) (u t)
    rw [h1]
    simp only [E]
    rw [show pr (sh b (u t)) (sh b (u t)) = ShiftedPairing₂ (u t) b b from rfl, mul_add, ← mul_assoc (w t)]
    congr 1
    rw [hll, signedSplittingSum_map, hmm]
    simp only [← List.map_append, wickPairingSum_map]
    rw [h2, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [val, g, MQ, main_eq_signedSplitSum_mainTermOfRank hv.api.2.2.2.2.2.2 hv.ax, List.ofFn_get, signedSplittingSum_map, signedSplittingSum_add, List.map_append]
    ring
  have gd : ∀ x ∈ T, Differentiable ℂ (g x) := fun x _ => ((differentiable_Pu hv.ax.pl hb.fin).pow k).mul
    (list_diff x.1 (fun e z => ShiftedPairing₂ z (φ e.1) (φ e.2)) fun e _ => differentiable_Pu hv.ax.pl (hUm (hφ _)).fin)
  have gb : ∀ x ∈ T, ∀ z : ℂ, 0 ≤ z.re → ‖g x z‖ ≤ L0 W c i ^ (2 * nB) := by
    intro x hx z hz
    simp only [g, norm_mul, norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_Pu_le_L0 hv hb hb hz) k)
      (list_le x.1 _ _ (by linarith) fun e _ => norm_Pu_le_L0 hv (hUm (hφ _)) (hUm (hφ _)) hz) (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hL (by have := (hT' x hx).1; omega)
  have gcb : ∀ x ∈ T, IsContinuousBounded fun t => g x (u t) := fun x hx => ⟨(gd x hx).continuous.comp cu, _, fun t => gb x hx _ (hu0 t)⟩
  have hsub : ∀ x ∈ T, (∀ a ∈ x.2.1.map φ, a = m) ∧ (∀ a ∈ x.2.2.map φ, a = l) ∧ (x.2.1.map φ).length ≤ r₁ ∧
      (x.2.2.map φ).length ≤ r₂ := by
    intro x hx
    obtain ⟨-, -, s1, s2, n1, n2⟩ := hT' x hx
    refine ⟨fun a ha => ?_, fun a ha => ?_, by simpa using n1, by simpa using n2⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 (s1 hy)
      rfl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 (s2 hy)
      rfl
  have mcb : ∀ Q : ℕ → Prop, ∀ x ∈ T, IsContinuousBounded (MQ Q x) := by
    intro Q x hx'
    obtain ⟨s1, s2, n1, n2⟩ := hsub x hx'
    simp only [MQ, main_eq_signedSplitSum_mainTermOfRank hv.api.2.2.2.2.2.2 hv.ax, List.ofFn_get]
    refine CB_Sp _ _ fun la lo a b' e => ?_
    have h := (continuous_bounded_wickPairingRemainder hv cu hu (la := la) (lo := x.2.1.map φ ++ lo) (fun y hy => s2 y (a hy) ▸ hl) (by omega)
      (fun y hy => ?_) (by simp at *; omega) (k := la.length) (by omega)).1
    · have hb0 : 0 ≤ b0 W c i * K₁ * L0 W c i ^ nB :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hv.he.hT]) _) (by positivity)) hK₁) (by positivity)
      exact ⟨(tot_ad hx hb0 (BoundedOnMainAndAuxiliaryGroups.ite hb0 h Q)).1, _, (tot_ad hx hb0 (BoundedOnMainAndAuxiliaryGroups.ite hb0 h Q)).2⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact s1 y hy ▸ hm
      · exact s2 y (b' hy) ▸ hl
  have hbE : 0 ≤ b0 W c i * (Kk * L0 W c i ^ nB * Y ^ (-c.ϑ / 2)) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hv.he.hT]) _) (by positivity))
      (mul_nonneg (mul_nonneg hKk (by positivity)) (Real.rpow_nonneg (by linarith [hv.hY]) _))
  have eF : ∀ la lo, la ⊆ (List.ofFn fun _ : Fin r₂ => l) → lo ⊆ (List.ofFn fun _ : Fin r₂ => l) →
      la.length + lo.length = (List.ofFn fun _ : Fin r₂ => l).length →
      (IsContinuousBounded fun t => TotalWickPairingRemainder W c i e₂ nB a₀ la (List.replicate r₁ m ++ lo) (u t)) ∧
        ∀ t, ‖TotalWickPairingRemainder W c i e₂ nB a₀ la (List.replicate r₁ m ++ lo) (u t)‖ ≤ Ke := by
    intro la lo a b' e
    have hmem : ∀ y, y ∈ (List.ofFn fun _ : Fin r₂ => l) → y ∈ U := fun y hy => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hy; exact hl
    simp only [List.length_ofFn] at e
    have h := (continuous_bounded_wickPairingRemainder hv cu hu (la := la) (lo := List.replicate r₁ m ++ lo) (fun y hy => hmem y (a hy)) (by omega)
      (fun y hy => ?_) (by simp; omega) (k := la.length) (by omega)).2
    · refine ⟨⟨(tot_ad hx hbE h).1, _, (tot_ad hx hbE h).2⟩, fun t => ((tot_ad hx hbE h).2 t).trans (hKe _ (by omega))⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact (List.eq_of_mem_replicate hy) ▸ hm
      · exact hmem y (b' hy)
  have hcbE : IsContinuousBounded E := (show IsContinuousBounded fun t => ShiftedPairing₂ (u t) b b ^ k from
    ⟨((differentiable_Pu hv.ax.pl hb.fin).pow k).continuous.comp cu, L0 W c i ^ k, fun t => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_Pu_le_L0 hv hb hb (hu0 t)) k⟩).mul
    (CB_Sp _ _ fun la lo a b' e => (eF la lo a b' e).1)
  have hint : ∀ x ∈ T, Integrable (fun t => w t * (g x (u t) * MQ (· ≤ c.R) x t)) ∧
      Integrable fun t => w t * g x (u t) * MQ (c.R < ·) x t := fun x hx =>
    ⟨((gcb x hx).mul (mcb _ x hx)).int hw, (((gcb x hx).mul (mcb _ x hx)).int hw).congr
      (Eventually.of_forall fun t => by ring)⟩
  have hI : 0 ≤ ∫ t, ‖w t‖ := integral_nonneg fun t => norm_nonneg _
  have hterm : ∀ L : List (Tm (Fin r₁ ⊕ Fin r₂)), (∀ x ∈ L, x ∈ T) →
      Integrable (fun t => (L.map fun x => w t * (g x (u t) * MQ (· ≤ c.R) x t) + w t * g x (u t) * MQ (c.R < ·) x t).sum) ∧
      ‖∫ t, (L.map fun x => w t * (g x (u t) * MQ (· ≤ c.R) x t) + w t * g x (u t) * MQ (c.R < ·) x t).sum‖ ≤
        L.length * ((∫ t, ‖w t‖) * L0 W c i ^ (2 * nB) * Kc + Kh) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons x L ih =>
      intro h
      have hx' := h x (by simp)
      obtain ⟨i1, i2⟩ := hint x hx'
      obtain ⟨i3, b3⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_one_mul]
      refine ⟨(i1.add i2).add i3, ?_⟩
      rw [integral_add _ i3, integral_add i1 i2]
      rotate_left
      · exact i1.add i2
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add (b := (∫ t, ‖w t‖) * L0 W c i ^ (2 * nB) * Kc) (d := Kh) ?_ ?_)) b3).trans_eq (by ring))
      · refine (norm_integral_le_integral_norm _).trans ?_
        rw [mul_assoc, ← integral_mul_const]
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) (hw.norm.mul_const _)
          (Eventually.of_forall fun t => ?_)
        simp only [norm_mul]
        obtain ⟨s1, s2, n1, n2⟩ := hsub x hx'
        exact mul_le_mul_of_nonneg_left (mul_le_mul (gb x hx' _ (hu0 t))
          (hlow t _ _ _ n1 n2 s1 fun j => s2 _ (List.get_mem _ _)) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      · obtain ⟨s1, s2, n1, n2⟩ := hsub x hx'
        exact hhigh _ _ _ n1 n2 s1 (fun j => s2 _ (List.get_mem _ _)) (g x) (gd x hx') fun z hz => (gb x hx' z hz).trans hT
  obtain ⟨iT, bT⟩ := hterm T fun _ h => h
  have hKh : 0 ≤ Kh := (norm_nonneg _).trans (hhigh [] 0 Fin.elim0 (by simp) (by simp) (by simp) (fun j => j.elim0)
    (fun _ => 0) (differentiable_const _) fun z _ => by simpa using (show 0 ≤ W.T i by linarith [hv.he.hT]))
  show ‖∫ t, w t * pr (sh b (u t)) (sh b (u t)) ^ k * mainPartSum W c i e₂ (sh a₀ (u t)) (List.replicate r₁ (sh m (u t)))
    (fun _ : Fin r₂ => sh l (u t))‖ ≤ _
  simp only [hid]
  rw [integral_add iT (hcbE.int hw)]
  refine (norm_add_le _ _).trans (add_le_add (bT.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast terms_le (by omega : r₁ ≤ nB) hr₂)
      (add_nonneg (by positivity) hKh)
  · refine (norm_integral_le_integral_norm _).trans ?_
    rw [mul_assoc, ← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) (hw.norm.mul_const _)
      (Eventually.of_forall fun t => ?_)
    simp only [norm_mul, E, norm_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) (norm_Pu_le_L0 hv hb hb (hu0 t)) k).trans
      (pow_le_pow_right₀ hL (by omega))) ((norm_signedSplitSum_le _ _ Ke fun la lo a b' e => (eF la lo a b' e).2 t).trans ?_)
      (norm_nonneg _) (by positivity)) (norm_nonneg _)
    have h0 : 0 ≤ Ke := le_trans (mul_nonneg hx.Kn0 (by simpa using hbE)) (hKe 0 (by omega))
    refine mul_le_mul_of_nonneg_right ?_ h0
    rw [List.length_ofFn]
    exact pow_le_pow_right₀ (by norm_num) hr₂

end ArtinGaloisProofs.A6Legs
