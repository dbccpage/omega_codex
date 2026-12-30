import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.FreeLieAlgebra.WordLength

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Classical FreeAlgebra
variable {R Y : Type} [CommRing R]
variable (R) in
def reJ (d : ℕ) (S : Finset (FreeMonoid Y)) : Submodule R (FreeAlgebra R Y) where
  carrier := {v | v ∈ leftNormedBracketSpan R Y ∧ ∀ w : FreeMonoid Y, (w.length < d ∨ w ∈ S) → freeAlgebraWordCoeff w v = 0}
  add_mem' h h' := ⟨Submodule.add_mem _ h.1 h'.1, fun w hw => by rw [map_add, h.2 w hw, h'.2 w hw, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun w _ => map_zero _⟩
  smul_mem' r _ h := ⟨Submodule.smul_mem _ r h.1, fun w hw => by rw [map_smul, h.2 w hw, smul_zero]⟩
theorem wordLengthsSatisfy_of_mem_orderFiltration {d : ℕ} {S : Finset (FreeMonoid Y)} {v : FreeAlgebra R Y} (h : v ∈ reJ R d S) : wordLengthsSatisfy (d ≤ ·) (freeAlgebraWordEquiv v) :=
  fun w hw => h.2 w (Or.inl (not_le.1 hw))
theorem re_mul {d : ℕ} (hd : 0 < d) {a b : FreeAlgebra R Y} (ha : wordLengthsSatisfy (d ≤ ·) (freeAlgebraWordEquiv a)) (hb : wordLengthsSatisfy (d ≤ ·) (freeAlgebraWordEquiv b))
    (w : FreeMonoid Y) (hw : w.length ≤ d) : freeAlgebraWordCoeff w (a * b) = 0 := by
  change (freeAlgebraWordEquiv (a * b)).coeff w = 0
  rw [map_mul]
  exact wordLengthsSatisfy_mul (q'' := (d < ·)) ha hb (by intros; omega) w (by simpa using hw)
theorem re_word [IsDomain R] [CharZero R] [IsPrincipalIdealRing R] (d : ℕ) (hd : 0 < d) (x : FreeAlgebra R Y)
    (hx : ∀ w : FreeMonoid Y, w.length = d → coproductWordCoeff w x = 0) (h : x ∈ Algebra.adjoin R (reJ R d (∅ : Finset (FreeMonoid Y)) : Set (FreeAlgebra R Y)))
    (S : Finset (FreeMonoid Y)) (hS : ∀ w ∈ S, w.length = d) : x ∈ Algebra.adjoin R (reJ R d S : Set (FreeAlgebra R Y)) := by
  induction S using Finset.induction_on with
  | empty => exact h
  | insert w S _ ih =>
    have ih := ih fun u hu => hS u (Finset.mem_insert_of_mem hu)
    have hw := hS w (Finset.mem_insert_self _ _)
    obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal ((reJ R d S).map (freeAlgebraWordCoeff w))).principal
    obtain ⟨z, hz, hzc⟩ : c ∈ (reJ R d S).map (freeAlgebraWordCoeff w) := hc ▸ Submodule.mem_span_singleton_self c
    have hin : ∀ a ∈ reJ R d S, freeAlgebraWordCoeff w a = 0 → a ∈ reJ R d (insert w S) := fun a ha h0 => ⟨ha.1, fun u hu => by
      rw [Finset.mem_insert] at hu
      rcases hu with hu | rfl | hu
      exacts [ha.2 u (Or.inl hu), h0, ha.2 u (Or.inr hu)]⟩
    have hr : ∀ a ∈ reJ R d S, ∃ r : R, r • c = freeAlgebraWordCoeff w a := fun a ha =>
      Submodule.mem_span_singleton.1 (hc ▸ Submodule.mem_map_of_mem ha)
    by_cases h0 : c = 0
    · refine Algebra.adjoin_mono (fun a ha => hin a ha ?_) ih
      obtain ⟨r, hr⟩ := hr a ha
      rw [← hr, h0, smul_zero]
    have : CharZero (FreeAlgebra R Y) := charZero_of_injective_algebraMap algebraMap_leftInverse.injective
    subst hw
    refine mem_adjoin_of_derivation_eq_zero _ _ z c (coproductWordCoeff w) (coproductGapSubalgebra R Y w.length) (coproductGapSubalgebra_der w hd) (fun a ha => coproductGapSubalgebra_L _ a ha.1 (wordLengthsSatisfy_of_mem_orderFiltration ha))
      (coproductGapSubalgebra_L _ z hz.1 (wordLengthsSatisfy_of_mem_orderFiltration hz)) (fun a ha => ?_) (by rw [coproductWordCoeff_L w hd z hz.1, hzc]) (by simpa using h0) (fun a ha => ?_)
      (fun a ha => ?_) x ih (hx w rfl)
    · rw [coproductWordCoeff_L w hd a ha.1, ha.2 w (Or.inr (Finset.mem_insert_self _ _)), map_zero]
    · refine ⟨commutator_mem_leftNormedBracketSpan a ha.1 z hz.1, fun u hu => ?_⟩
      have hu' : u.length ≤ w.length := hu.elim le_of_lt fun hu => (hS u hu).le
      rw [map_sub, re_mul hd (wordLengthsSatisfy_of_mem_orderFiltration hz) (wordLengthsSatisfy_of_mem_orderFiltration ha) u hu', re_mul hd (wordLengthsSatisfy_of_mem_orderFiltration ha) (wordLengthsSatisfy_of_mem_orderFiltration hz) u hu', sub_zero]
    · obtain ⟨r, hr⟩ := hr a ha
      refine ⟨a - r • z, hin _ (Submodule.sub_mem _ ha (Submodule.smul_mem _ r hz)) ?_, r, by simp⟩
      rw [map_sub, map_smul, hzc, hr, sub_self]
theorem re_deg [IsDomain R] [CharZero R] [IsPrincipalIdealRing R] [Finite Y] (x : FreeAlgebra R Y) (d : ℕ)
    (hx : ∀ w : FreeMonoid Y, 0 < w.length → w.length ≤ d → coproductWordCoeff w x = 0) :
    x ∈ Algebra.adjoin R (reJ R (d + 1) (∅ : Finset (FreeMonoid Y)) : Set (FreeAlgebra R Y)) := by
  induction d with
  | zero =>
    have : x ∈ Algebra.adjoin R (Set.range (ι R : Y → FreeAlgebra R Y)) := by rw [adjoin_range_ι]; trivial
    refine Algebra.adjoin_mono ?_ this
    rintro _ ⟨y, rfl⟩
    refine ⟨leftNormedBracketSpan_B y [], fun w hw => leftNormedBracket_hom y [] w ?_⟩
    simp at hw
    simp [hw]
  | succ d ih =>
    have hf : {w : FreeMonoid Y | w.length = d + 1}.Finite := List.finite_length_eq Y (d + 1)
    have := re_word (d + 1) d.succ_pos x (fun w hw => hx w (by omega) hw.le) (ih fun w h h' => hx w h (by omega)) hf.toFinset (by simp)
    refine Algebra.adjoin_mono ?_ this
    refine fun a ha => ⟨ha.1, fun w hw => ha.2 w ?_⟩
    simp at hw ⊢
    omega
theorem re_top (d : ℕ) (hd : 0 < d) (x : FreeAlgebra R Y) (h : x ∈ Algebra.adjoin R (reJ R d (∅ : Finset (FreeMonoid Y)) : Set (FreeAlgebra R Y))) :
    ∃ (r : R) (a : FreeAlgebra R Y), x = r • 1 + a ∧ wordLengthsSatisfy (d ≤ ·) (freeAlgebraWordEquiv a) ∧ ∃ v ∈ leftNormedBracketSpan R Y, ∀ w : FreeMonoid Y, w.length = d → freeAlgebraWordCoeff w a = freeAlgebraWordCoeff w v := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact ⟨0, a, by simp, wordLengthsSatisfy_of_mem_orderFiltration ha, a, ha.1, fun _ _ => rfl⟩
  | algebraMap r => exact ⟨r, 0, by simp [Algebra.algebraMap_eq_smul_one], by simp [wordLengthsSatisfy], 0, Submodule.zero_mem _, fun _ _ => rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨r, a, rfl, ha, v, hv, h⟩ := ha
    obtain ⟨r', a', rfl, ha', v', hv', h'⟩ := hb
    refine ⟨r + r', a + a', by rw [add_smul]; abel, fun w hw => by simp [ha w hw, ha' w hw], v + v', Submodule.add_mem _ hv hv', fun w hw => ?_⟩
    rw [map_add, map_add, h w hw, h' w hw]
  | mul a b _ _ ha hb =>
    obtain ⟨r, a, rfl, ha, v, hv, h⟩ := ha
    obtain ⟨r', a', rfl, ha', v', hv', h'⟩ := hb
    refine ⟨r * r', r • a' + r' • a + a * a', by simp [mul_add, add_mul, smul_smul, mul_comm r]; abel, fun w hw => ?_,
      r • v' + r' • v, Submodule.add_mem _ (Submodule.smul_mem _ _ hv') (Submodule.smul_mem _ _ hv), fun w hw => ?_⟩
    · have := re_mul hd ha ha' w (by omega)
      change freeAlgebraWordCoeff w _ = 0
      rw [map_add, map_add, map_smul, map_smul, this, show freeAlgebraWordCoeff w a = 0 from ha w hw, show freeAlgebraWordCoeff w a' = 0 from ha' w hw]
      simp
    · simp [re_mul hd ha ha' w hw.le, h w hw, h' w hw]
theorem re_fin (j : ℕ) (x : FreeAlgebra R Y) (hx : wordLengthsSatisfy (· = j + 1) (freeAlgebraWordEquiv x))
    (h : x ∈ Algebra.adjoin R (reJ R (j + 1) (∅ : Finset (FreeMonoid Y)) : Set (FreeAlgebra R Y))) :
    x ∈ Submodule.span R (Set.range fun t : Fin (j + 1) → Y => (leftNormedBracket (t 0) (List.ofFn fun i : Fin j => t i.succ) : FreeAlgebra R Y)) := by
  obtain ⟨r, a, rfl, -, v, hv, h⟩ := re_top _ j.succ_pos x h
  obtain ⟨u, hu, hu', h'⟩ := leftNormedBracketSpan_ind (fun v => ∃ u ∈ Submodule.span R (Set.range fun t : Fin (j + 1) → Y =>
      (leftNormedBracket (t 0) (List.ofFn fun i : Fin j => t i.succ) : FreeAlgebra R Y)), wordLengthsSatisfy (· = j + 1) (freeAlgebraWordEquiv u) ∧
      ∀ w : FreeMonoid Y, w.length = j + 1 → freeAlgebraWordCoeff w v = freeAlgebraWordCoeff w u) ⟨0, Submodule.zero_mem _, by simp [wordLengthsSatisfy], fun _ _ => rfl⟩
    (by
      rintro a b ⟨u, hu, hp, h⟩ ⟨u', hu', hp', h'⟩
      exact ⟨u + u', Submodule.add_mem _ hu hu', fun w hw => by simp [hp w hw, hp' w hw], fun w hw => by simp [h w hw, h' w hw]⟩)
    (by
      rintro r a ⟨u, hu, hp, h⟩
      exact ⟨r • u, Submodule.smul_mem _ r hu, fun w hw => by simp [hp w hw], fun w hw => by simp [h w hw]⟩)
    (by
      intro y l
      by_cases hl : l.length = j
      · subst hl
        exact ⟨leftNormedBracket y l, Submodule.subset_span ⟨Fin.cons y l.get, by simp⟩, leftNormedBracket_hom y l, fun _ _ => rfl⟩
      · exact ⟨0, Submodule.zero_mem _, by simp [wordLengthsSatisfy], fun w hw => by
          rw [map_zero]; exact leftNormedBracket_hom y l w (by omega)⟩) v hv
  convert hu using 1
  apply freeAlgebraWordEquiv.injective
  ext w
  by_cases hw : w.length = j + 1
  · change freeAlgebraWordCoeff w _ = freeAlgebraWordCoeff w u
    have : freeAlgebraWordCoeff w (1 : FreeAlgebra R Y) = 0 := by
      change (freeAlgebraWordEquiv 1).coeff w = 0
      rw [map_one]
      exact wordLengthsSatisfy_single (q := (· = 0)) (w := 1) rfl _ w (by omega)
    rw [map_add, map_smul, this, h w hw, h' w hw]; simp
  · rw [hx w hw, hu' w hw]
theorem re_mono {I k : Type} [Semiring k] (l : List I) (S : I → Bool) (t : I → Y) (f : I → k) :
    (l.map fun i => if S i then MonoidAlgebra.single (FreeMonoid.of (t i)) (1 : k) else MonoidAlgebra.single 1 (f i)).prod =
      MonoidAlgebra.single (FreeMonoid.ofList ((l.filter S).map t)) (((l.filter fun i => !S i).map f).prod) := by
  induction l with
  | nil => simp [MonoidAlgebra.one_def]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    cases h : S i <;> simp [h, MonoidAlgebra.single_mul_single]
def reF {n : ℕ} (w : FreeMonoid Y) (t : Fin n → Y) : FreeAlgebra R Y :=
  if FreeMonoid.ofList ((List.ofFn t).take w.length) = w then (((List.ofFn t).drop w.length).map (ι R)).prod else 0
theorem re_E {n : ℕ} (w : FreeMonoid Y) (hw : w.length ≤ n) (t : Fin n → Y) :
    coproductWordCoeff w (List.ofFn fun i => ι R (t i)).prod = ∑ π ∈ BlockShuffles n w.length, (reF w (t ∘ π) : FreeAlgebra R Y) := by
  have h := sum_eq_sum_filter_finRange hw fun l l' => if FreeMonoid.ofList (l.map t) = w then (l'.map fun i => ι R (t i)).prod else 0
  have h1 : ∀ π : Equiv.Perm (Fin n), (reF w (t ∘ π) : FreeAlgebra R Y) =
      if FreeMonoid.ofList (((List.ofFn π).take w.length).map t) = w then (((List.ofFn π).drop w.length).map fun i => ι R (t i)).prod else 0 := by
    intro π
    rw [reF, ← List.map_ofFn, ← List.map_take, ← List.map_drop, List.map_map]
    rfl
  simp only [h1]
  rw [h]
  change (freeAlgebraCoproduct _).coeff w = _
  rw [map_list_prod, List.map_ofFn]
  have h2 : (freeAlgebraCoproduct ∘ fun i => ι R (t i)) = fun i => MonoidAlgebra.single (FreeMonoid.of (t i)) (1 : FreeAlgebra R Y) +
      MonoidAlgebra.single 1 (ι R (t i)) := by
    funext i
    simp [freeAlgebraCoproduct, wordRightInclusion_ι]
  rw [h2, prod_ofFn_add_eq_sum_bool, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [List.ofFn_eq_map, re_mono, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h3 h4 <;> try rfl
  exact absurd (by rw [← h3]; simp [FreeMonoid.length]) h4
theorem RE_of : ShuffleVanishingIsLieForm := by
  intro p _ Y _ j m hm
  have e : ∀ t : Fin (j + 1) → Y, (List.ofFn fun i : Fin j => ι ℤ_[p] (t i.succ)).foldl (fun a b => a * b - b * a) (ι ℤ_[p] (t 0)) =
      leftNormedBracket (t 0) (List.ofFn fun i : Fin j => t i.succ) := fun t => by rw [leftNormedBracket, List.map_ofFn]; rfl
  simp only [e]
  refine re_fin j _ (fun w hw => ?_) (re_deg _ j fun w h h' => ?_)
  · change freeAlgebraWordCoeff w _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    have : freeAlgebraWordEquiv (List.ofFn fun i => ι ℤ_[p] (t i)).prod = MonoidAlgebra.single (FreeMonoid.ofList ((List.finRange (j + 1)).map t)) 1 := by
      have := re_mono (List.finRange (j + 1)) (fun _ => true) t fun _ => (1 : ℤ_[p])
      simp only [if_true, List.filter_true, Bool.not_true, List.filter_false, List.map_nil, List.prod_nil] at this
      rw [← this, map_list_prod, List.ofFn_eq_map, List.map_map]
      simp only [Function.comp_def, freeAlgebraWordEquiv_generator]
    rw [map_smul]
    apply smul_eq_zero_of_right
    change (freeAlgebraWordEquiv _).coeff w = 0
    rw [this]
    exact wordLengthsSatisfy_single (q := (· = j + 1)) (by simp [FreeMonoid.length]) _ w hw
  · apply freeAlgebraWordEquiv.injective
    ext u
    change freeAlgebraWordCoeff u _ = freeAlgebraWordCoeff u 0
    rw [map_zero, ← hm w.length h (by omega) fun t => freeAlgebraWordCoeff u (reF w t)]
    simp only [map_sum, map_smul, re_E w (show w.length ≤ j + 1 by omega), smul_eq_mul]
end ProPGrothendieck.CuspidalExtension
