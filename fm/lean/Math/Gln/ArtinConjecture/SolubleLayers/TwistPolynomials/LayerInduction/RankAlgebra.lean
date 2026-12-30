import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.MovingDifference
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Finset
variable {F P B ι κ : Type} [Field F] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Fintype κ] [DecidableEq κ]

structure Cover (c : P → P) (cB : B → B) (π : P → B) (m : ℕ) : Prop where
  inv : Function.Involutive c
  invB : Function.Involutive cB
  comm : ∀ a, π (c a) = cB (π a)
  lift : ∀ q, ∃ a, π a = q ∧ (cB q = q → c a = a)
  card : ∀ q, Nat.card {a // π a = q} = m

variable {c : P → P} {cB : B → B} {π : P → B} {m r : ℕ} {Lim : Set P → Pair P F → Prop} {G : Pair P F}

def Loose (c : P → P) (π : P → B) (X : Set P) : Prop := ∀ x ∈ X, ∀ y ∈ X, (π x = π y → x = y) ∧ (π (c x) = π y → c x = y)

theorem Cover.section (h : Cover c cB π m) {X : Set P} (hX : Loose c π X) :
    ∃ s : B → P, (∀ q, π (s q) = q) ∧ (∀ q, s (cB q) = c (s q)) ∧ ∀ x ∈ X, s (π x) = x := by
  obtain ⟨Z, le, hZ⟩ := Finite.exists_le_maximal (p := Loose c π) hX
  have h0 := hZ.1
  have i1 : ∀ a, c (c a) = a := h.inv
  have i2 : ∀ a, cB (cB a) = a := h.invB
  have i3 := h.comm
  have st : ∀ x ∈ Z, c x ∈ Z := fun x hx => hZ.mem_of_prop_insert (by
    rintro a (rfl | ha) b (rfl | hb)
    · have := h0 x hx x hx; grind
    · have := h0 x hx b hb; grind
    · have := h0 x hx a ha; grind
    · exact h0 a ha b hb)
  have : ∀ q, ∃ x ∈ Z, π x = q := fun q => by
    by_contra! H
    obtain ⟨x, h1, h2⟩ := h.lift q
    refine H x (hZ.mem_of_prop_insert ?_) h1
    rintro a (rfl | ha) b (rfl | hb)
    · grind
    · have := H _ (st b hb); have := H b hb; grind
    · have := H _ (st a ha); have := H a ha; grind
    · exact h0 a ha b hb
  choose s h1 h2 using this
  exact ⟨s, h2, fun q => (h0 _ (h1 _) _ (st _ (h1 q))).1 (by rw [i3, h2, h2]), fun x hx => (h0 _ (h1 _) _ (le hx)).1 (h2 _)⟩

theorem Cover.card_over (h : Cover c cB π m) (X : Finset B) : Fintype.card {a // π a ∈ X} = m * #X := by
  have := h.card
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at this ⊢
  simp [← sum_card_fiberwise_eq_card_filter, this, mul_comm]

def Indep (cB : B → B) (π : P → B) (r : ℕ) (G : Pair P F) : Prop :=
  ∀ W X₁ X₂ : Finset B, #X₁ = r → #X₂ = #W + r → (∀ q ∈ W, cB q ∉ X₂) → ∀ u v : P → F, ∃ k : P → F, (∀ a, π a ∉ X₂ → k a = 0) ∧
    (∀ a, π a ∈ W → (G false *ᵥ k) a = u a) ∧ ∀ a, π a ∈ X₁ → (diff G *ᵥ k) a = v a

theorem mulVec_zero_of {M : Matrix P P F} {k : P → F} {a : P} (h : ∀ b, k b ≠ 0 → M a b = 0) : (M *ᵥ k) a = 0 :=
  sum_eq_zero fun b _ => by by_cases hb : k b = 0 <;> simp [hb, h]

def schur (D : Matrix P P F) (a b : κ → P) : Matrix P P F := D - D.submatrix id b * ((D.submatrix a b)⁻¹ * D.submatrix a id)

theorem det_border {D : Matrix P P F} {a b : κ → P} (h : (D.submatrix a b).det ≠ 0) {x y : P} (hs : schur D a b x y ≠ 0) :
    (D.submatrix (Sum.elim a fun _ : Unit => x) (Sum.elim b fun _ : Unit => y)).det ≠ 0 := by
  let _ := invertibleOfIsUnitDet _ h.isUnit
  rw [show D.submatrix (Sum.elim a fun _ : Unit => x) (Sum.elim b fun _ : Unit => y) = fromBlocks (D.submatrix a b)
    (D.submatrix a fun _ => y) (D.submatrix (fun _ => x) b) (D.submatrix (fun _ => x) fun _ => y) by ext (i | i) (j | j) <;> rfl,
    det_fromBlocks₁₁, det_unique (n := Unit), invOf_eq_nonsing_inv, Matrix.mul_assoc]
  exact mul_ne_zero h hs

theorem Indep.surj (h : Indep cB π r G) {a b : κ → P} {X₁ X₂ : Finset B} (h1 : #X₁ = r) (h2 : #X₂ = r)
    (h0 : ∀ x y, π x ∈ X₁ → π y ∈ X₂ → schur (diff G) a b x y = 0) :
    Function.Surjective ((diff G).submatrix (Subtype.val : {a // π a ∈ X₁} → P) b).mulVecLin := fun v => by
  obtain ⟨v, rfl⟩ := Subtype.val_injective.surjective_comp_right v
  obtain ⟨k, k0, -, hk⟩ := h ∅ X₁ X₂ h1 (by simpa) (by simp) 0 v
  refine ⟨(((diff G).submatrix a b)⁻¹ * (diff G).submatrix a id) *ᵥ k, funext fun x => ?_⟩
  have := mulVec_zero_of (k := k) fun y hy => h0 x y x.2 (by_contra fun h => hy (k0 y h))
  rw [schur, sub_mulVec, Pi.sub_apply, hk x x.2, sub_eq_zero, ← mulVec_mulVec] at this
  exact this.symm

theorem Indep.transversal (h : Indep cB π r G) (o : Cover c cB π m) {Y : Finset B} (hY : 2 * (m * r) + 2 * r ≤ #Y) (n : ℕ) (hn : n ≤ m * r) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (a b : κ → P) (X : Finset P), Fintype.card κ = n ∧ #X ≤ 2 * n ∧
      (∀ x ∈ X, π x ∈ Y) ∧ (∀ x ∈ X, ∀ y ∈ X, π x = π y → x = y) ∧ (∀ k, a k ∈ X) ∧ (∀ k, b k ∈ X) ∧ ((diff G).submatrix a b).det ≠ 0 := by
  induction n with
  | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, ∅, by simp⟩
  | succ n ih =>
    obtain ⟨κ, _, _, a, b, X, h1, h2, h3, h4, ha, hb, hd⟩ := ih (by omega)
    have c1 := le_card_sdiff (X.image π) Y
    have c2 := card_image_le (s := X) (f := π)
    obtain ⟨X₁, s1, e1⟩ := exists_subset_card_eq (s := Y \ X.image π) (n := r) (by omega)
    obtain ⟨X₂, s2, e2⟩ := exists_subset_card_eq (s := (Y \ X.image π) \ X₁) (n := r) (by rw [card_sdiff_of_subset s1]; omega)
    obtain ⟨x, y, hx, hy, hs⟩ : ∃ x y, π x ∈ X₁ ∧ π y ∈ X₂ ∧ schur (diff G) a b x y ≠ 0 := by
      by_contra! H
      have := LinearMap.finrank_le_finrank_of_surjective (h.surj e1 e2 H)
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, o.card_over, e1] at this; omega
    have hx' := s1 hx
    have hy' := s2 hy
    simp only [mem_sdiff, mem_image] at hx' hy'
    refine ⟨κ ⊕ Unit, inferInstance, inferInstance, _, _, insert x (insert y X), by simp [h1], ?_, ?_, ?_, ?_, ?_, det_border hd hs⟩
    · have := card_insert_le x (insert y X); have := card_insert_le y X; omega
    · clear * - h3 hx' hy'; grind
    · clear * - h4 hx hx' hy'; grind
    · simp [ha]
    · simp [hb]

theorem greedy {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] (v : P → V) {Y : Finset B} {n : ℕ}
    (hY : Module.finrank F V + n ≤ #Y) (h : ∀ X ⊆ Y, #X = n → Submodule.span F (v '' {a | π a ∈ X}) = ⊤) :
    ∃ U : Finset P, (∀ x ∈ U, π x ∈ Y) ∧ (∀ x ∈ U, ∀ y ∈ U, π x = π y → x = y) ∧ Submodule.span F (v '' U) = ⊤ := by
  by_contra! H
  have : ∀ k, ∃ U : Finset P, (∀ x ∈ U, π x ∈ Y) ∧ (∀ x ∈ U, ∀ y ∈ U, π x = π y → x = y) ∧ #U ≤ k ∧
      k ≤ Module.finrank F (Submodule.span F (v '' U)) := fun k => by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨U, h1, h2, h3, h4⟩ := ih
      have c1 := le_card_sdiff (U.image π) Y
      have c2 := card_image_le (s := U) (f := π)
      have c3 := (Submodule.span F (v '' U)).finrank_le
      obtain ⟨X, s1, e1⟩ := exists_subset_card_eq (s := Y \ U.image π) (n := n) (by omega)
      have := H U h1 h2
      rw [Ne, eq_top_iff, ← h X (s1.trans sdiff_subset) e1, Submodule.span_le, Set.image_subset_iff] at this
      obtain ⟨x, hx, hv⟩ := Set.not_subset.1 this
      have hx' := s1 hx
      simp only [mem_sdiff, mem_image] at hx'
      exact ⟨insert x U, by clear * - h1 hx'; grind, by clear * - h2 hx'; grind, (card_insert_le _ _).trans (by omega),
        h4.trans_lt (Submodule.finrank_lt_finrank_of_lt (SetLike.lt_iff_le_and_exists.2
          ⟨Submodule.span_mono (Set.image_mono (by simp)), v x, Submodule.subset_span ⟨x, by simp, rfl⟩, hv⟩))⟩
  obtain ⟨U, -, -, -, h⟩ := this (Module.finrank F V + 1)
  have := (Submodule.span F (v '' U)).finrank_le; omega

def Translates (cB : B → B) (π : P → B) (Lim : Set P → Pair P F → Prop) (G : Pair P F) : Prop :=
  ∀ C : Matrix B B F, IsSkew cB C → Lim .univ fun e => G e + C.submatrix π π

theorem skew_diff (hG : ∀ e, IsSkew c (G e)) : IsSkew c (diff G) := fun a b => by
  simp only [diff, Matrix.sub_apply, hG _ a b]; ring

theorem Cover.loose (o : Cover c cB π m) {Y : Finset B} (sp : ∀ q ∈ Y, cB q ∉ Y) {X : Set P} (h1 : ∀ x ∈ X, π x ∈ Y)
    (h2 : ∀ x ∈ X, ∀ y ∈ X, π x = π y → x = y) : Loose c π X :=
  fun x hx y hy => ⟨h2 x hx y hy, fun e => (sp _ (h1 x hx) (by rw [← o.comm, e]; exact h1 y hy)).elim⟩

variable [Infinite F] (S : IsLim c Lim) (o : Cover c cB π m) (h2 : (2 : F) ≠ 0) (hG : ∀ e, IsSkew c (G e)) (T : Translates cB π Lim G)
include S o h2 hG T

theorem attains_of_loose {n : ℕ} (hn : Even n) (hI : n ≤ Nat.card {q // cB q = q}) {X : Set P} (hX : Loose c π X) {a b : κ → P}
    (ha : ∀ k, a k ∈ X) (hb : ∀ k, b k ∈ X) (hr : n ≤ ((diff G).submatrix a b).rank + 1) : Attains c Lim n := by
  obtain ⟨s, s1, s2, s3⟩ := o.section hX
  refine S.attains o.inv h2 (X := Set.range s) (fun C hC => ?_) (skew_diff hG) (Set.forall_mem_range.2 fun q => ⟨_, s2 q⟩) hn
    (hI.trans (Nat.card_le_card_of_injective (fun q => ⟨s q, ⟨_, rfl⟩, by rw [← s2, q.2]⟩) fun q q' e => Subtype.ext ?_))
    (fun k => ⟨_, s3 _ (ha k)⟩) (fun k => ⟨_, s3 _ (hb k)⟩) hr
  · refine S.congr (S.mono (T ((C - G true).submatrix s s) fun q q' => ?_) (Set.subset_univ _)) ?_
    · simp only [submatrix_apply, s2, Matrix.sub_apply, hG _ (s q) (s q'), hC (s q) (s q')]; ring
    · rintro e _ ⟨q, rfl⟩ _ ⟨q', rfl⟩; cases e <;> simp [s1, diff]; ring
  · simpa [s1] using congrArg (fun a => π a.1) e

theorem attains_rank (I : Indep cB π r G) (hr : Even r) (hI : m * r ≤ Nat.card {q // cB q = q}) {Y : Finset B} (sp : ∀ q ∈ Y, cB q ∉ Y)
    (hY : 2 * (m * r) + 2 * r ≤ #Y) : Attains c Lim (m * r) := by
  obtain ⟨κ, _, _, a, b, X, h1, -, h3, h4, ha, hb, hd⟩ := I.transversal o hY _ le_rfl
  refine attains_of_loose S o h2 hG T (hr.mul_left m) hI (o.loose sp (X := X) h3 h4) ha hb ?_
  rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 hd.isUnit)]; omega

theorem all_of_translates (I : Indep cB π r G) (hr : Even r) (hI : m * r + 2 ≤ Nat.card {q // cB q = q}) (bd : ¬ Attains c Lim (m * r + 2))
    (inv : ∀ a b, π a = π b → ∃ δ : Equiv.Perm P, δ a = b ∧ (∀ x, π (δ x) = π x) ∧ ∀ e x y, G e (δ x) (δ y) = G e x y)
    {W Y : Finset B} (hW : ∀ q, cB q ∈ W ↔ q ∈ W) (sp : ∀ q ∈ Y, cB q ∉ Y) (dj : ∀ q ∈ W, q ∉ Y)
    (hY : 3 * (m * r) + 2 * r + m * #W + #W ≤ #Y) : All c Lim {a | π a ∈ W} (diff G) := by
  have i1 : ∀ a, c (c a) = a := o.inv
  have i2 : ∀ a, cB (cB a) = a := o.invB
  have i3 := o.comm
  obtain ⟨κ, _, _, a, b, X, h1, hX, h3, h4, ha, hb, hd⟩ := I.transversal o (Y := Y) (by omega) _ le_rfl
  have c1 := le_card_sdiff (X.image π) Y
  have c2 := card_image_le (s := X) (f := π)
  obtain ⟨X₁, s1, e1⟩ := exists_subset_card_eq (s := Y \ X.image π) (n := r) (by omega)
  obtain ⟨X₂, s2, e2⟩ := exists_subset_card_eq (s := (Y \ X.image π) \ X₁) (n := m * #W + m * r + (#W + r))
    (by rw [card_sdiff_of_subset s1]; omega)
  simp only [subset_iff, mem_sdiff, mem_image] at s1 s2
  have van : ∀ x y, π y ∈ X₂ → (π x ∈ X₁ ∨ π x ∈ W ∧ (cB (π x) = π x → c x = x)) → schur (diff G) a b x y = 0 := by
    intro x y hy hx
    by_contra hs
    refine bd (attains_of_loose S o h2 hG T ((hr.mul_left m).add even_two) hI (X := insert x (insert y X))
      (a := Sum.elim a fun _ : Unit => x) (b := Sum.elim b fun _ : Unit => y) ?_ (by simp [ha]) (by simp [hb]) ?_)
    · have hy' := s2 hy
      have hx' := @s1 (π x)
      have l := o.loose sp (X := insert y X) (by clear * - h3 hy'; grind) (by clear * - h4 hy'; grind)
      have k : ∀ z ∈ insert x (insert y (X : Set P)), (π x = π z → x = z) ∧ (π (c x) = π z → c x = z) := by
        clear * - hx hx' hy' h3 sp dj hW i1 i2 i3
        rintro z (h | h | h) <;> rcases hx with hx | hx <;> grind
      rintro u (rfl | hu) v hv
      · exact k v hv
      obtain rfl | hv := hv
      · have := k u (.inr hu); clear * - this i1 i2 i3; grind
      · exact l u hu v hv
    · rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (det_border hd hs).isUnit)]; simp [h1]
  have ker : ∀ k : P → F, (∀ y, k y ≠ 0 → π y ∈ X₂) → (∀ x, π x ∈ X₁ → (diff G *ᵥ k) x = 0) → diff G *ᵥ k = schur (diff G) a b *ᵥ k := by
    intro k k0 k1
    obtain ⟨X₃, s3, e3⟩ := exists_subset_card_eq (s := X₂) (n := r) (by omega)
    have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, o.card_over, e1, h1])).2
      (I.surj e1 e3 fun x y hx hy => van x y (s3 hy) (by simp [hx]))
    rw [schur, sub_mulVec, ← mulVec_mulVec, (injective_iff_map_eq_zero _).1 inj (_ *ᵥ k) (funext fun x => ?_), mulVec_zero, sub_zero]
    have := mulVec_zero_of (k := k) fun y hy => van x y (k0 y hy) (by simp [x.2])
    rw [schur, sub_mulVec, Pi.sub_apply, k1 x x.2, sub_eq_zero, ← mulVec_mulVec] at this
    exact this.symm
  let v : P → ({a // π a ∈ W} → F) × ({a // π a ∈ X₁} → F) := fun y => (fun x => G false x y, fun x => diff G x y)
  have hv : ∀ (Z : Set P) (u u' : P → F), (u ∘ Subtype.val, u' ∘ Subtype.val) ∈ Submodule.span F (v '' Z) ↔ ∃ k : P → F, (∀ a ∉ Z, k a = 0) ∧
      (∀ a, π a ∈ W → (G false *ᵥ k) a = u a) ∧ ∀ a, π a ∈ X₁ → (diff G *ᵥ k) a = u' a := fun Z u u' => by
    rw [Finsupp.mem_span_image_iff_linearCombination, Finsupp.equivFunOnFinite.symm.surjective.exists]
    simp [Finsupp.mem_supported', Finsupp.linearCombination_apply, Finsupp.sum_fintype, Prod.ext_iff, funext_iff, Prod.fst_sum, Prod.snd_sum,
      v, mulVec, dotProduct, mul_comm]
  obtain ⟨U, U1, U2, U3⟩ := greedy (F := F) (π := π) v (Y := X₂) (n := #W + r) (by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, o.card_over, o.card_over, e1, e2])
    fun Z hZ eZ => eq_top_iff.2 fun ⟨u, u'⟩ _ => by
      obtain ⟨u, rfl⟩ := Subtype.val_injective.surjective_comp_right u
      obtain ⟨u', rfl⟩ := Subtype.val_injective.surjective_comp_right u'
      exact (hv _ u u').2 (I W X₁ Z e1 eZ (fun q hq h => dj _ ((hW q).2 hq) (s2 (hZ h)).1.1) u u')
  choose k k0 k1 k2 using fun j : P => (hv U ((1 : Matrix P P F) · j) 0).1 (U3.ge trivial)
  have kU : ∀ j y, k j y ≠ 0 → y ∈ U := fun j y => Not.imp_symm (k0 j y)
  have UY : ∀ x ∈ U, π x ∈ Y := fun x hx => (s2 (U1 x hx)).1.1
  have dj' : ∀ x, π x ∈ W → x ∉ {x | x ∈ U ∨ c x ∈ U} := by clear * - UY dj hW i3; grind
  refine S.all_of_kernel o.inv (X := {a | π a ∈ W}) (Y := {x | x ∈ U ∨ c x ∈ U}) (by simp [i3, hW]) (by simp [i1, or_comm])
    (by clear * - UY sp i3; grind) dj' hG (of fun y j => k j y) (fun y hy j => k0 j y fun h => hy (.inl h)) ?_
    (fun x hx j => k1 j x hx) fun N hN N0 => ?_
  · rintro x (hx | hx) j <;> change (diff G *ᵥ k j) x = 0
    · obtain ⟨z, z1, z2⟩ := o.lift (π x)
      obtain ⟨δ, rfl, δ1, δ2⟩ := inv z x z1
      have e : ∀ z, (diff G *ᵥ k j) (δ z) = (diff G *ᵥ (k j ∘ δ)) z := fun z => by
        simp only [mulVec, dotProduct]; rw [← Equiv.sum_comp δ]; simp [diff, δ2]
      have sup : ∀ y, (k j ∘ δ) y ≠ 0 → π y ∈ X₂ := fun y hy => δ1 y ▸ U1 _ (kU j _ hy)
      rw [e, ker _ sup fun x hx => (e x).symm.trans (k2 j _ (by rwa [δ1]))]
      exact mulVec_zero_of fun y hy => van z y (sup y hy) (.inr (z1 ▸ ⟨hx, z2⟩))
    · rw [ker _ (fun y hy => U1 _ (kU j _ hy)) (k2 j)]
      refine mulVec_zero_of fun y hy => by_contra fun hs => ?_
      obtain ⟨s, t1, t2, t3⟩ := o.section (o.loose sp (X := (U : Set P) ∪ X) (by clear * - UY h3; grind) (by clear * - U1 U2 h4 s2; grind))
      refine bd (attains_of_loose S o h2 hG T ((hr.mul_left m).add even_two) hI (X := Set.range s)
        (a := Sum.elim a fun _ : Unit => x) (b := Sum.elim b fun _ : Unit => y) (by simp +contextual [Loose, ← t2, t1])
        (Sum.forall.2 ⟨fun i => ⟨_, t3 _ (.inr (ha i))⟩, fun _ => hx.elim (fun h => ⟨_, t3 _ (.inl h)⟩)
          fun h => ⟨cB (π (c x)), by rw [t2, t3 _ (.inl h)]; exact i1 x⟩⟩)
        (Sum.forall.2 ⟨fun i => ⟨_, t3 _ (.inr (hb i))⟩, fun _ => ⟨_, t3 _ (.inl (kU j y hy))⟩⟩) ?_)
      rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (det_border hd hs).isUnit)]; simp [h1]
  · obtain ⟨s, t1, t2, t3⟩ := o.section (o.loose sp (X := U) UY U2)
    have row : ∀ x ∈ {a | π a ∈ W} ∪ {x | x ∈ U ∨ c x ∈ U}, ∀ y, N (s (π x)) y = N x y := by
      rintro x (hx | hx | hx) y
      · rw [N0 x (dj' x hx), N0 _ (dj' _ (by rwa [t1]))]
      · rw [t3 x hx]
      · rw [o.inv.injective ((t2 _).symm.trans (i3 x ▸ t3 _ hx))]
    refine S.congr (S.mono (T (N.submatrix s s) fun q q' => by simpa [t2] using hN (s q) (s q')) (Set.subset_univ _)) fun e x hx y hy => ?_
    have := row (c y) (by simpa [i3, hW, i1, or_comm] using hy) (c x)
    rw [i3, t2, hN, hN, neg_inj] at this
    simp [row x hx, this]

end ArtinSoluble.G.LayerInduction
