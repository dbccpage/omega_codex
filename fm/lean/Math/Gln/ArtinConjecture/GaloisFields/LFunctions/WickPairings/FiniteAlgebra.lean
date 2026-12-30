import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Legs
open ArtinGalois.AW ArtinGalois.AW.Places

variable {V : Type}

def SignedSplittingSum : List V → (List V → List V → ℂ) → ℂ
  | [], F => F [] []
  | x :: l, F => SignedSplittingSum l (fun la lo => F la (x :: lo)) - SignedSplittingSum l (fun la lo => F (x :: la) lo)

def picks : List V → List (V × List V)
  | [] => []
  | x :: l => (x, l) :: (picks l).map fun q => (q.1, x :: q.2)

def WickPairingSum (P : V → V → ℂ) : ℕ → List V → (List V → ℂ) → ℂ
  | _, [], G => G []
  | 0, _ :: _, _ => 0
  | n + 1, a :: l, G => WickPairingSum P n l (fun r => G (a :: r)) + ((picks l).map fun q => P a q.1 * WickPairingSum P n q.2 G).sum

lemma signedSplittingSum_add (l : List V) : ∀ F G : List V → List V → ℂ, SignedSplittingSum l (fun a b => F a b + G a b) = SignedSplittingSum l F + SignedSplittingSum l G := by
  induction l with
  | nil => intro F G; rfl
  | cons x l ih => intro F G; simp only [SignedSplittingSum, ih]; ring

lemma signedSplitSum_const_mul (l : List V) : ∀ (s : ℂ) (F : List V → List V → ℂ), SignedSplittingSum l (fun a b => s * F a b) = s * SignedSplittingSum l F := by
  induction l with
  | nil => intro s F; rfl
  | cons x l ih => intro s F; simp only [SignedSplittingSum, ih]; ring

lemma Sp_list_sum {α : Type} (L : List α) (l : List V) (F : α → List V → List V → ℂ) :
    SignedSplittingSum l (fun a b => (L.map fun q => F q a b).sum) = (L.map fun q => SignedSplittingSum l (F q)).sum := by
  induction L with
  | nil => simpa using signedSplitSum_const_mul l 0 (fun _ _ => 0)
  | cons q L ih => simp only [List.map_cons, List.sum_cons, signedSplittingSum_add, ih]

lemma signedSplittingSum_congr (l : List V) : ∀ (F G : List V → List V → ℂ),
    (∀ a b, a ⊆ l → b ⊆ l → a.length + b.length = l.length → F a b = G a b) → SignedSplittingSum l F = SignedSplittingSum l G := by
  induction l with
  | nil => intro F G h; exact h [] [] (by simp) (by simp) (by simp)
  | cons x l ih =>
    intro F G h
    simp only [SignedSplittingSum]
    rw [ih (fun la lo => F la (x :: lo)) (fun la lo => G la (x :: lo)) fun a b ha hb hl =>
        h a (x :: b) (List.Subset.trans ha (List.subset_cons_self _ _)) (List.cons_subset_cons _ hb) (by simp; omega),
      ih (fun la lo => F (x :: la) lo) (fun la lo => G (x :: la) lo) fun a b ha hb hl =>
        h (x :: a) b (List.cons_subset_cons _ ha) (List.Subset.trans hb (List.subset_cons_self _ _)) (by simp; omega)]

lemma signedSplittingSum_map {U : Type} (f : U → V) (l : List U) : ∀ F : List V → List V → ℂ,
    SignedSplittingSum (l.map f) F = SignedSplittingSum l (fun a b => F (a.map f) (b.map f)) := by
  induction l with
  | nil => intro F; rfl
  | cons x l ih => intro F; simp only [SignedSplittingSum, List.map_cons, ih]

lemma Sp_sum_picks (l : List V) : ∀ H : List V → V → List V → ℂ,
    SignedSplittingSum l (fun la lo => ((picks lo).map fun q => H la q.1 q.2).sum) =
      ((picks l).map fun q => SignedSplittingSum q.2 (fun la lo => H la q.1 lo)).sum := by
  induction l with
  | nil => intro H; rfl
  | cons x l ih =>
    intro H
    simp only [SignedSplittingSum, picks, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, signedSplittingSum_add]
    rw [ih fun la y r => H la y (x :: r), ih fun la y r => H (x :: la) y r, add_sub_assoc]
    congr 1
    induction picks l with
    | nil => simp
    | cons q L ih2 => simp only [List.map_cons, List.sum_cons]; rw [← ih2]; ring

lemma picks_mem (l : List V) : ∀ q ∈ picks l, q.1 ∈ l ∧ q.2 ⊆ l ∧ q.2.length + 1 = l.length := by
  induction l with
  | nil => simp [picks]
  | cons x l ih =>
    intro q hq
    simp only [picks, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨q, hq, rfl⟩
    · simp
    · obtain ⟨h1, h2, h3⟩ := ih q hq
      exact ⟨List.mem_cons_of_mem _ h1, List.cons_subset_cons _ h2, by simp [h3]⟩

lemma picks_length (l : List V) : (picks l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [picks, ih]

lemma picks_append (l₁ l₂ : List V) : picks (l₁ ++ l₂) =
    (picks l₁).map (fun q => (q.1, q.2 ++ l₂)) ++ (picks l₂).map (fun q => (q.1, l₁ ++ q.2)) := by
  induction l₁ with
  | nil => simp [picks]
  | cons x l ih => simp [picks, ih, Function.comp_def]

lemma picks_sum (l : List V) : ∀ f : V → List V → ℂ,
    ∑ k : Fin l.length, f (l.get k) (l.eraseIdx k) = ((picks l).map fun q => f q.1 q.2).sum := by
  induction l with
  | nil => simp [picks]
  | cons x l ih =>
    intro f
    simp only [List.length_cons, Fin.sum_univ_succ, picks, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [← ih fun y r => f y (x :: r)]
    simp

lemma Wk_succ_of_length_le (P : V → V → ℂ) : ∀ (n : ℕ) (l : List V) (G : List V → ℂ), l.length ≤ n → WickPairingSum P (n + 1) l G = WickPairingSum P n l G := by
  intro n
  induction n with
  | zero => intro l G h; rcases l with _ | ⟨a, l⟩ <;> simp_all [WickPairingSum]
  | succ n ih =>
    intro l G h
    rcases l with _ | ⟨a, l⟩
    · simp [WickPairingSum]
    · simp only [List.length_cons] at h
      rw [WickPairingSum, WickPairingSum.eq_3, ih l _ (by omega)]
      congr 2
      refine List.map_congr_left fun q hq => ?_
      rw [ih q.2 _ (by have := (picks_mem l q hq).2.2; omega)]

abbrev Tm (V : Type) := List (V × V) × List V × List V

def val (P : V → V → ℂ) (F : List V → List V → ℂ) (x : Tm V) : ℂ :=
  (x.1.map fun e => P e.1 e.2).prod * SignedSplittingSum x.2.2 (fun la lo => F la (x.2.1 ++ lo))

def Rep (m l : List V) (k : ℕ) (Φ : (V → V → ℂ) → (List V → List V → ℂ) → ℂ) : Prop :=
  ∃ T : List (Tm V), (∀ x ∈ T, x.1.length ≤ k ∧ (∀ e ∈ x.1, e.1 ∈ m ++ l ∧ e.2 ∈ m ++ l) ∧ x.2.1 ⊆ m ∧ x.2.2 ⊆ l ∧
    x.2.1.length ≤ m.length ∧ x.2.2.length ≤ l.length) ∧ ∀ P F, Φ P F = (T.map (val P F)).sum

lemma rep_add {m l : List V} {k : ℕ} {Φ Ψ : (V → V → ℂ) → (List V → List V → ℂ) → ℂ}
    (h : Rep m l k Φ) (h' : Rep m l k Ψ) : Rep m l k fun P F => Φ P F + Ψ P F := by
  obtain ⟨T, hT, e⟩ := h
  obtain ⟨T', hT', e'⟩ := h'
  exact ⟨T ++ T', fun x hx => (List.mem_append.1 hx).elim (hT x) (hT' x), fun P F => by simp [e, e']⟩

lemma rep_sum {α : Type} {m l : List V} {k : ℕ} {Φ : α → (V → V → ℂ) → (List V → List V → ℂ) → ℂ} (L : List α)
    (h : ∀ q ∈ L, Rep m l k (Φ q)) : Rep m l k fun P F => (L.map fun q => Φ q P F).sum := by
  induction L with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact rep_add (h q (by simp)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma rep_pair {m m' l l' : List V} {k : ℕ} {Φ : (V → V → ℂ) → (List V → List V → ℂ) → ℂ} (h : Rep m l k Φ)
    (hm : m ⊆ m') (hl : l ⊆ l') (hm' : m.length ≤ m'.length) (hl' : l.length ≤ l'.length) {a b : V}
    (ha : a ∈ m' ++ l') (hb : b ∈ m' ++ l') : Rep m' l' (k + 1) fun P F => P a b * Φ P F := by
  obtain ⟨T, hT, e⟩ := h
  refine ⟨T.map fun x => ((a, b) :: x.1, x.2), ?_, fun P F => ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT y hy
    refine ⟨by simpa using h1, ?_, List.Subset.trans h3 hm, List.Subset.trans h4 hl, h5.trans hm', h6.trans hl'⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨ha, hb⟩
    · obtain ⟨u, v⟩ := h2 q hq
      simp only [List.mem_append] at u v ⊢
      exact ⟨u.imp (fun w => hm w) (fun w => hl w), v.imp (fun w => hm w) (fun w => hl w)⟩
  · show P a b * Φ P F = _
    rw [e, ← List.sum_map_mul_left]
    simp [val, Function.comp_def, mul_assoc]

theorem expand : ∀ (n : ℕ) (m l : List V), m.length + l.length ≤ n →
    Rep m l n fun P F => SignedSplittingSum l fun la lo => WickPairingSum P n (m ++ lo) (F la) := by
  intro n
  induction n with
  | zero =>
    intro m l h
    obtain ⟨rfl, rfl⟩ : m = [] ∧ l = [] := ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
    exact ⟨[([], [], [])], by simp, fun P F => by simp [val, SignedSplittingSum, WickPairingSum]⟩
  | succ n ih =>
    intro m l h
    rcases m with _ | ⟨a, m⟩
    · rcases l with _ | ⟨x, l⟩
      · exact ⟨[([], [], [])], by simp, fun P F => by simp [val, SignedSplittingSum, WickPairingSum]⟩
      simp only [List.length_nil, List.length_cons, zero_add] at h
      obtain ⟨T, hT, e⟩ := ih [] l (by simpa using (by omega : l.length ≤ n))
      have main : Rep [] (x :: l) (n + 1) fun P F =>
          SignedSplittingSum l (fun la lo => WickPairingSum P n lo fun r => F la (x :: r) - F (x :: la) r) +
            ((picks l).map fun q => P x q.1 * SignedSplittingSum q.2 fun la lo => WickPairingSum P n ([] ++ lo) (F la)).sum := by
        refine rep_add ⟨T.map fun y => (y.1, y.2.1, x :: y.2.2), ?_, fun P F => ?_⟩ (rep_sum _ fun q hq => ?_)
        · intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT z hz
          refine ⟨by simp; omega, fun e he => ?_, h3, List.cons_subset_cons _ h4, h5, by simpa using h6⟩
          simp only [List.nil_append] at h2 ⊢
          exact ⟨List.mem_cons_of_mem _ (h2 e he).1, List.mem_cons_of_mem _ (h2 e he).2⟩
        · refine (e P fun la r => F la (x :: r) - F (x :: la) r).trans ?_
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun y hy => ?_
          have := List.subset_nil.1 (hT y hy).2.2.1
          simp only [val, Function.comp, this, List.nil_append, SignedSplittingSum, sub_eq_add_neg, signedSplittingSum_add]
          congr 2
          simpa [sub_eq_add_neg] using (signedSplitSum_const_mul y.2.2 (-1) fun la lo => F (x :: la) lo)
        · obtain ⟨h1, h2, h3⟩ := picks_mem l q hq
          exact rep_pair (ih [] q.2 (by simp; omega)) (by simp) (List.Subset.trans h2 (List.subset_cons_self _ _)) le_rfl
            (by simp; omega) (by simp) (by simp [h1])
      obtain ⟨T', hT', e'⟩ := main
      refine ⟨T', hT', fun P F => ?_⟩
      rw [← e' P F]
      simp only [List.nil_append, SignedSplittingSum, WickPairingSum, signedSplittingSum_add, ← signedSplitSum_const_mul, ← Sp_sum_picks l fun la y r => P x y * WickPairingSum P n r (F la)]
      rw [signedSplittingSum_congr l (fun la lo => WickPairingSum P (n + 1) lo (F (x :: la))) (fun la lo => WickPairingSum P n lo (F (x :: la)))
        fun _ b _ _ hb => Wk_succ_of_length_le P n b _ (by omega)]
      have sub : ∀ (lo : List V) (G H : List V → ℂ) (n : ℕ), WickPairingSum P n lo (fun r => G r - H r) = WickPairingSum P n lo G - WickPairingSum P n lo H := by
        intro lo G H n
        induction n generalizing lo G H with
        | zero => rcases lo with _ | ⟨b, lo⟩ <;> simp [WickPairingSum]
        | succ n ih2 =>
          rcases lo with _ | ⟨b, lo⟩
          · simp [WickPairingSum]
          · simp only [WickPairingSum, ih2, mul_sub]
            have hs : ∀ (L : List (V × List V)) (f g : V × List V → ℂ),
                (L.map fun q => f q - g q).sum = (L.map f).sum - (L.map g).sum := by
              intro L f g
              induction L with
              | nil => simp
              | cons q L ih3 => simp only [List.map_cons, List.sum_cons, ih3]; ring
            rw [hs]; ring
      simp only [sub]
      rw [show (fun la lo => WickPairingSum P n lo (fun r => F la (x :: r)) - WickPairingSum P n lo (fun r => F (x :: la) r)) =
        fun la lo => WickPairingSum P n lo (fun r => F la (x :: r)) + (-1) * WickPairingSum P n lo (fun r => F (x :: la) r) by funext la lo; ring,
        signedSplittingSum_add, signedSplitSum_const_mul]
      ring
    · simp only [List.length_cons] at h
      obtain ⟨T, hT, e⟩ := ih m l (by omega)
      have main : Rep (a :: m) l (n + 1) fun P F => SignedSplittingSum l (fun la lo => WickPairingSum P n (m ++ lo) fun r => F la (a :: r)) +
          (((picks m).map fun q => P a q.1 * SignedSplittingSum l fun la lo => WickPairingSum P n (q.2 ++ lo) (F la)).sum +
            ((picks l).map fun q => P a q.1 * SignedSplittingSum q.2 fun la lo => WickPairingSum P n (m ++ lo) (F la)).sum) := by
        refine rep_add ⟨T.map fun y => (y.1, a :: y.2.1, y.2.2), ?_, fun P F => ?_⟩
          (rep_add (rep_sum _ fun q hq => ?_) (rep_sum _ fun q hq => ?_))
        · intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT z hz
          exact ⟨by simp; omega, fun e he => ⟨List.mem_cons_of_mem _ (h2 e he).1, List.mem_cons_of_mem _ (h2 e he).2⟩,
            List.cons_subset_cons _ h3, h4, by simpa using h5, h6⟩
        · refine (e P fun la r => F la (a :: r)).trans ?_
          rw [List.map_map]; rfl
        · obtain ⟨h1, h2, h3⟩ := picks_mem m q hq
          exact rep_pair (ih q.2 l (by omega)) (List.Subset.trans h2 (List.subset_cons_self _ _)) (List.Subset.refl _)
            (by simp; omega) le_rfl (by simp) (by simp [h1])
        · obtain ⟨h1, h2, h3⟩ := picks_mem l q hq
          exact rep_pair (ih m q.2 (by omega)) (List.subset_cons_self _ _) h2
            (by simp) (by omega) (by simp) (by simp [h1])
      obtain ⟨T', hT', e'⟩ := main
      refine ⟨T', hT', fun P F => ?_⟩
      rw [← e' P F]
      simp only [List.cons_append, WickPairingSum, picks_append, List.map_append, List.sum_append, List.map_map, Function.comp_def,
        signedSplittingSum_add, ← signedSplitSum_const_mul, Sp_list_sum (picks m), ← Sp_sum_picks l fun la y r => P a y * WickPairingSum P n (m ++ r) (F la)]

lemma sort_cons {r : ℕ} (s : Finset (Fin r)) (hd : Bool) :
    ((s.image Fin.succ ∪ if hd then {0} else ∅ : Finset (Fin (r + 1)))).sort =
      (if hd then [0] else []) ++ s.sort.map Fin.succ := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h h' => le_antisymm h h') (Finset.pairwise_sort _ _) ?_ ?_
  · have h := (s.pairwise_sort (· ≤ ·)).map Fin.succ (fun _ _ h => Fin.succ_le_succ_iff.2 h)
    cases hd <;> simp [h]
  · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).2 fun a => ?_
    · have h := (s.sort_nodup (· ≤ ·)).map (Fin.succ_injective r)
      cases hd <;> simp [h, Fin.succ_ne_zero]
    · cases hd <;> simp

lemma sum_finset_eq_signedSplitSum : ∀ {r : ℕ} (lg : Fin r → V) (F : List V → List V → ℂ),
    ∑ s : Finset (Fin r), (-1 : ℂ) ^ s.card * F (s.sort.map lg) (sᶜ.sort.map lg) = SignedSplittingSum (List.ofFn lg) F := by
  intro r
  induction r with
  | zero => intro lg F; simp [SignedSplittingSum, Finset.eq_empty_of_isEmpty]
  | succ r ih =>
    intro lg F
    rw [List.ofFn_succ, SignedSplittingSum, ← ih (fun k => lg k.succ), ← ih (fun k => lg k.succ), ← Finset.powerset_univ,
      Fin.univ_succ, Finset.cons_eq_insert, Finset.map_eq_image, Finset.sum_powerset_insert (by simp [Fin.succ_ne_zero]),
      Finset.powerset_image, Finset.sum_image (by intro s _ t _; exact fun h => Finset.image_injective (Fin.succ_injective r) h),
      Finset.sum_image (by intro s _ t _; exact fun h => Finset.image_injective (Fin.succ_injective r) h),
      Finset.powerset_univ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_
    · have h1 := sort_cons s false
      have h2 := sort_cons sᶜ true
      simp only [Bool.false_eq_true, if_false, if_true, Finset.union_empty, List.nil_append, List.singleton_append] at h1 h2
      have hc : (s.image Fin.succ)ᶜ = sᶜ.image Fin.succ ∪ ({0} : Finset (Fin (r + 1))) := by
        ext a; cases a using Fin.cases <;> simp [Fin.succ_ne_zero]
      simp only [Function.Embedding.coeFn_mk]
      rw [Finset.card_image_of_injective _ (Fin.succ_injective r)]
      rw [hc, h1, h2]
      simp [List.map_map, Function.comp_def]
    · have h1 := sort_cons s true
      have h2 := sort_cons sᶜ false
      simp only [Bool.false_eq_true, if_false, if_true, Finset.union_empty, List.nil_append, List.singleton_append] at h1 h2
      have hc : (insert (0 : Fin (r + 1)) (s.image Fin.succ))ᶜ = sᶜ.image Fin.succ := by
        ext a; cases a using Fin.cases <;> simp [Fin.succ_ne_zero]
      simp only [Function.Embedding.coeFn_mk]
      rw [hc, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]), Finset.card_image_of_injective _ (Fin.succ_injective r),
        show insert (0 : Fin (r + 1)) (s.image Fin.succ) = s.image Fin.succ ∪ {0} by ext; simp [or_comm], h1, h2, pow_succ]
      simp [List.map_map, Function.comp_def]

lemma wick_eq_wickPairingSum {B : Base} (Θ : B.P → ℂ) : ∀ (n : ℕ) (l : List (B.P → ℂ)),
    ArtinGalois.LabelledConfigurationBounds.wick Θ n l = WickPairingSum pr n l fun r => (r.map fun a => pr a Θ).prod := by
  have mul : ∀ (n : ℕ) (l : List (B.P → ℂ)) (s : ℂ) (G : List (B.P → ℂ) → ℂ),
      WickPairingSum pr n l (fun r => s * G r) = s * WickPairingSum pr n l G := by
    intro n
    induction n with
    | zero => intro l s G; rcases l with _ | ⟨a, l⟩ <;> simp [WickPairingSum]
    | succ n ih =>
      intro l s G
      rcases l with _ | ⟨a, l⟩
      · simp [WickPairingSum]
      · simp only [WickPairingSum, ih, mul_add, ← List.sum_map_mul_left]
        congr 2
        exact List.map_congr_left fun q _ => by ring
  intro n
  induction n with
  | zero => intro l; rcases l with _ | ⟨a, l⟩ <;> simp [WickPairingSum, ArtinGalois.LabelledConfigurationBounds.wick]
  | succ n ih =>
    intro l
    rcases l with _ | ⟨a, l⟩
    · simp [WickPairingSum, ArtinGalois.LabelledConfigurationBounds.wick]
    · simp only [WickPairingSum, ArtinGalois.LabelledConfigurationBounds.wick, List.map_cons, List.prod_cons, mul]
      rw [picks_sum l fun y r => pr a y * ArtinGalois.LabelledConfigurationBounds.wick Θ n r]
      simp only [ih]

end ArtinGaloisProofs.A6Legs
