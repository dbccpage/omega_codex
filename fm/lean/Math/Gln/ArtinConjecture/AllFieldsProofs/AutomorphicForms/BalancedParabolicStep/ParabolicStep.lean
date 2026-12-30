import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.ParabolicStepStatement
set_option autoImplicit false
noncomputable section
open scoped Classical
open ArtinAllFieldsProofs.P3_11 NumberField

namespace ArtinAllFieldsLemmas.BalancedParabolicStep₂

theorem fin_cast {n : ℕ} (i : Fin n) :
    ((n - 1 - (i : ℕ) : ℕ) : ℤ) + ((n - 1 - (i.rev : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 := by
  have := i.isLt
  rw [Fin.val_rev]
  omega

theorem map_rev {n : ℕ} (F : Fin n → ℤ) :
    Multiset.map F Finset.univ.val = Multiset.map (fun i : Fin n => F i.rev) Finset.univ.val := by
  conv_lhs => rw [← Multiset.map_univ_val_equiv (Fin.revPerm : Equiv.Perm (Fin n)), Multiset.map_map]
  rfl

theorem pure_map {n : ℕ} (f g : Fin n → ℤ) (u c w : ℤ) (h : ∀ i, f i + g i.rev + ((n : ℤ) - 1) = u)
    (hw : w = u + 2 * c) :
    Multiset.map (wr g c) Finset.univ.val = (Multiset.map (wr f c) Finset.univ.val).map fun z => w - z := by
  rw [Multiset.map_map, map_rev (wr g c)]
  refine Multiset.map_congr rfl fun i _ => ?_
  have h1 := h i
  have h2 := fin_cast i
  simp only [Function.comp_apply, wr] at h1 ⊢
  omega

theorem strictAnti_wr_of_antitone {n : ℕ} {f : Fin n → ℤ} (hf : Antitone f) (c : ℤ) : StrictAnti (wr f c) := by
  intro i j hij
  have h1 := hf hij.le
  have h2 : (i : ℕ) < (j : ℕ) := hij
  have h3 := j.isLt
  simp only [wr]
  omega

theorem strictAnti_eq {n : ℕ} {f g : Fin n → ℤ} (hf : StrictAnti f) (hg : StrictAnti g)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) : f = g := by
  have hr : Set.range (fun i => -f i) = Set.range (fun i => -g i) := by
    ext z
    have := Multiset.ext.1 h (-z)
    constructor
    · rintro ⟨i, rfl⟩
      have hm : f i ∈ Multiset.map g Finset.univ.val := h ▸ Multiset.mem_map_of_mem f (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.1 hm
      exact ⟨j, by simp [hj]⟩
    · rintro ⟨i, rfl⟩
      have hm : g i ∈ Multiset.map f Finset.univ.val := h ▸ Multiset.mem_map_of_mem g (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.1 hm
      exact ⟨j, by simp [hj]⟩
  have hfg := (StrictMono.range_inj (f := fun i => -f i) (g := fun i => -g i)
    (fun i j hij => neg_lt_neg (hf hij)) (fun i j hij => neg_lt_neg (hg hij))).1 hr
  funext i
  exact neg_injective (congrFun hfg i)

theorem pure_of_map {n : ℕ} {f g : Fin n → ℤ} (hf : Antitone f) (hg : Antitone g) {w : ℤ}
    (h : Multiset.map (wr g 0) Finset.univ.val = (Multiset.map (wr f 0) Finset.univ.val).map fun z => w - z) :
    ∀ i, f i + g i.rev + ((n : ℤ) - 1) = w := by
  have e : (Multiset.map (wr f 0) Finset.univ.val).map (fun z => w - z) =
      Multiset.map (fun i : Fin n => w - wr f 0 i.rev) Finset.univ.val := by
    rw [Multiset.map_map]
    exact map_rev _
  rw [e] at h
  have h' := strictAnti_eq (strictAnti_wr_of_antitone hg 0) (fun i j hij => by
    have := strictAnti_wr_of_antitone hf 0 (Fin.rev_lt_rev.2 hij)
    omega) h
  intro i
  have h1 := congrFun h' i.rev
  have h2 := fin_cast i
  simp only [wr, Fin.rev_rev] at h1
  omega

theorem card_filter_map {a b : ℕ} (f : Fin a → ℤ) (g : Fin b → ℤ) :
    Multiset.card (Multiset.filter (fun q : ℤ × ℤ => q.1 < q.2)
      (Multiset.map f Finset.univ.val ×ˢ Multiset.map g Finset.univ.val)) =
      (Finset.univ.filter fun q : Fin a × Fin b => f q.1 < g q.2).card := by
  have e : Multiset.map f Finset.univ.val ×ˢ Multiset.map g Finset.univ.val =
      Multiset.map (Prod.map f g) (Finset.univ : Finset (Fin a × Fin b)).val := by
    rw [← Finset.univ_product_univ, Finset.product_val]
    simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
    rfl
  rw [e, Multiset.filter_map, Multiset.card_map]
  rfl

theorem properStepCount_insert {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (σ' : Finset ℕ) :
    stp (a + b) (insert a (σ'.image (a + ·))) = 1 + stp b σ' := by
  have e : (insert a (σ'.image (a + ·))).filter (fun j => 0 < j ∧ j < a + b) =
      insert a ((σ'.filter fun j => 0 < j ∧ j < b).image (a + ·)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨rfl | ⟨j, hj, rfl⟩, h1, h2⟩
      · exact Or.inl rfl
      · rcases Nat.eq_zero_or_pos j with rfl | hjp
        · exact Or.inl (by omega)
        · exact Or.inr ⟨j, ⟨hj, hjp, by omega⟩, rfl⟩
    · rintro (rfl | ⟨j, ⟨hj, h1, h2⟩, rfl⟩)
      · exact ⟨Or.inl rfl, ha, by omega⟩
      · exact ⟨Or.inr ⟨j, hj, rfl⟩, by omega, by omega⟩
  unfold stp
  rw [e, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
  · omega
  · simp only [Finset.mem_image, Finset.mem_filter, not_exists, not_and]
    intro j hj
    omega

theorem card_complexPlaces_pos (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  obtain ⟨v⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact Fintype.card_pos_iff.2 ⟨⟨v, IsTotallyComplex.isComplex v⟩⟩

theorem exists_int_of_pureWeight {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (hN : 0 < N) {a : (E →+* ℂ) → Fin N → ℤ} {r : ℝ}
    (h : IsPureOfWeight₃ a r) :
    ∃ u : ℤ, r = (u : ℝ) ∧ ∀ τ i, a τ i + a (ComplexEmbedding.conjugate τ) i.rev + ((N : ℤ) - 1) = u := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  refine ⟨a τ ⟨0, hN⟩ + a (ComplexEmbedding.conjugate τ) (Fin.rev ⟨0, hN⟩) + ((N : ℤ) - 1), ?_, fun τ' i => ?_⟩
  · rw [← h τ ⟨0, hN⟩]
    push_cast
    ring
  · have h1 := (h τ' i).trans (h τ ⟨0, hN⟩).symm
    rify
    push_cast at h1
    linarith

end ArtinAllFieldsLemmas.BalancedParabolicStep₂

open ArtinAllFieldsLemmas.BalancedParabolicStep₂ in
theorem ArtinAllFieldsProofs.P3_11.coreB2_holds : ArtinAllFieldsProofs.P3_11.CoreB2 := by
  unfold ArtinAllFieldsProofs.P3_11.CoreB2 ArtinAllFieldsProofs.P3_11.BalancedParabolicStepStatement
  intro hND hBL hKG hJ hC E _ _ a b ha hb hA σ' hB S m A l W θ k w hm hsph hW hbal hnd
  obtain ⟨φ, θ', aA, aB, κ, iκ, oκ, U, W', i, p, q, δ'', fδ, dδ, W'', z, l₁, l₂, W₁, W₂, P, P', hsat, hcomp,
    hspA, hspB, hlv, hk, hmod, hPP, hW₁, hW₂, hint, hnd₁, hnd₂⟩ :=
    hND E a b σ' S m A l W θ k ha hb hm hsph hW hnd
  rw [← hcomp] at hbal
  obtain ⟨hb₁, hb₂⟩ := hBL E S a b φ θ' w hsat hbal
  obtain ⟨hp₁, hle₁⟩ := hA S m aA l₁ W₁ _ p _ hm hspA hW₁ hb₁ hnd₁
  obtain ⟨hp₂, hle₂⟩ := hB S m aB l₂ W₂ _ q _ hm hspB hW₂ hb₂ hnd₂
  obtain ⟨u₁, hu₁, hi₁⟩ := exists_int_of_pureWeight ha hp₁
  obtain ⟨u, hu, hi₂⟩ := exists_int_of_pureWeight hb hp₂
  have huu : u = u₁ + 2 * (b : ℤ) := by
    rify
    linarith
  obtain ⟨hms, hi⟩ := hKG E a b l κ U W' hlv i δ'' W'' z hmod l₁ l₂ P P' hPP
    (fun g => by rw [← hW₁, ← hW₂]; exact hint g)
  have hX : ∀ τ, Multiset.map (wr (l₁.a (ComplexEmbedding.conjugate τ)) b) Finset.univ.val =
      (Multiset.map (wr (l₁.a τ) b) Finset.univ.val).map fun z => u - z :=
    fun τ => pure_map _ _ u₁ b u (hi₁ τ) huu
  have hY : ∀ τ, Multiset.map (wr (l₂.a (ComplexEmbedding.conjugate τ)) 0) Finset.univ.val =
      (Multiset.map (wr (l₂.a τ) 0) Finset.univ.val).map fun z => u - z :=
    fun τ => pure_map _ _ u 0 u (hi₂ τ) (by ring)
  have hcnt : i = Fintype.card (AutomorphicRepresentationsGL.CP E) * a * b := by
    rw [hi, ← hC E a b (fun τ => Multiset.map (wr (l₁.a τ) b) Finset.univ.val)
      (fun τ => Multiset.map (wr (l₂.a τ) 0) Finset.univ.val) u (by simp) (by simp) hX hY ?_]
    · exact Finset.sum_congr rfl fun τ _ => by convert (card_filter_map _ _).symm
    · intro τ x hx y hy hxy
      have hd : (Multiset.map (wr (l.a τ) 0) Finset.univ.val).Nodup :=
        Finset.univ.nodup.map (strictAnti_wr_of_antitone (l.anti τ) 0).injective
      rw [hms τ] at hd
      exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 hd).2.2 hx (hxy ▸ hy)
  refine ⟨fun τ j => ?_, ?_⟩
  · have hl : Multiset.map (wr (l.a (ComplexEmbedding.conjugate τ)) 0) Finset.univ.val =
        (Multiset.map (wr (l.a τ) 0) Finset.univ.val).map fun z => u - z := by
      rw [hms, hms, hX, hY, Multiset.map_add]
    have h := pure_of_map (l.anti τ) (l.anti _) hl j
    rw [hu, ← h]
    push_cast
    ring
  · have hj := hJ E (card_complexPlaces_pos E) a b ha hb
    have h0 : stp a ∅ = 0 := by simp [stp]
    rw [properStepCount_insert ha hb]
    omega
