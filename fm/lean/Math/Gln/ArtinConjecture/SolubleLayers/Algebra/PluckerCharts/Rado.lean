import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs

namespace ArtinSoluble.Charts
open Matrix Function Finset Module

variable {ι κ k : Type} [Fintype ι] [DecidableEq ι] [Field k]

namespace Rado

theorem pairs (ρ : Finset (ι ⊕ ι) → ℕ) (mono : Monotone ρ)
    (sub : ∀ X Y, ρ (X ∪ Y) + ρ (X ∩ Y) ≤ ρ X + ρ Y) (hall : ∀ I : Finset ι, #I ≤ ρ (I.disjSum I)) :
    ∃ J : Finset ι, Fintype.card ι ≤ ρ (univ.image (sel J)) := by
  suffices H : ∀ X : Finset (ι ⊕ ι), (∀ I : Finset ι, #I ≤ ρ (X ∩ I.disjSum I)) →
      ∃ J : Finset ι, Fintype.card ι ≤ ρ (univ.image (sel J)) from H univ (by simpa using hall)
  intro X
  induction X using Finset.strongInduction with | H X ih => ?_
  intro hX
  by_cases h : ∃ i, Sum.inl i ∈ X ∧ Sum.inr i ∈ X
  · obtain ⟨i, hl, hr⟩ := h
    by_contra hn
    have h1 := mt (ih _ (erase_ssubset hl)) hn
    have h2 := mt (ih _ (erase_ssubset hr)) hn
    push Not at h1 h2
    obtain ⟨I, hI⟩ := h1
    obtain ⟨I', hI'⟩ := h2
    have hi : i ∈ I := by
      by_contra hi
      refine hI.not_ge ((hX I).trans (mono ?_))
      rintro (x | x) <;> simp <;> grind
    have hi' : i ∈ I' := by
      by_contra hi
      refine hI'.not_ge ((hX I').trans (mono ?_))
      rintro (x | x) <;> simp <;> grind
    have s := sub (X.erase (.inl i) ∩ I.disjSum I) (X.erase (.inr i) ∩ I'.disjSum I')
    have a : #(I ∪ I') ≤ ρ (X.erase (.inl i) ∩ I.disjSum I ∪ X.erase (.inr i) ∩ I'.disjSum I') := by
      refine (hX _).trans (mono ?_)
      rintro (x | x) <;> simp <;> grind
    have b : #((I ∩ I').erase i) ≤
        ρ (X.erase (.inl i) ∩ I.disjSum I ∩ (X.erase (.inr i) ∩ I'.disjSum I')) := by
      refine (hX _).trans (mono ?_)
      rintro (x | x) <;> simp <;> grind
    have c := card_union_add_card_inter I I'
    have d := card_erase_add_one (mem_inter.2 ⟨hi, hi'⟩)
    omega
  · refine ⟨univ.filter fun i => Sum.inr i ∈ X, (hX univ).trans (mono ?_)⟩
    push Not at h
    rintro (x | x) hx <;> refine mem_image.2 ⟨x, mem_univ _, ?_⟩ <;> replace hx := (mem_inter.1 hx).1
    · simp [sel, h x hx]
    · simp [sel, hx]

theorem hall_of_stable (r : Finset ι → ℕ) (sub : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y) (c : ι → ι)
    (sym : ∀ i, ∃ g : Equiv.Perm ι, g i = c i ∧ ∀ I : Finset ι, r (I.image g) ≤ r I)
    (h : ∀ I : Finset ι, (∀ i ∈ I, c i ∈ I) → #I ≤ r I) (X : Finset ι) : #X ≤ r X := by
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Finset ι => toLex ((#I : ℤ) - r I, #I)
  simp only [Prod.Lex.toLex_le_toLex] at hI
  have : #I ≤ r I := by
    refine h I fun i hi => ?_
    obtain ⟨g, hg, hr⟩ := sym i
    have : I = I ∪ I.image g := by
      refine eq_of_subset_of_card_le subset_union_left ?_
      have := hI (I ∪ I.image g)
      have := hI (I ∩ I.image g)
      have := sub I (I.image g)
      have := hr I
      have := card_union_add_card_inter I (I.image g)
      have := card_image_of_injective I g.injective
      omega
    rw [this, ← hg]
    exact mem_union_right _ (mem_image_of_mem _ hi)
  have := hI X
  omega

def rowKernel (M : Matrix κ ι k) (X : Finset κ) : Submodule k (ι → k) :=
  ⨅ x ∈ X, LinearMap.ker (LinearMap.proj x ∘ₗ M.mulVecLin)

omit [DecidableEq ι] in
lemma mem_nullSpace_iff {M : Matrix κ ι k} {X : Finset κ} {v : ι → k} :
    v ∈ rowKernel M X ↔ ∀ x ∈ X, (M *ᵥ v) x = 0 := by simp [rowKernel]

omit [DecidableEq ι] in
lemma nullSpace_anti (M : Matrix κ ι k) {X Y : Finset κ} (h : X ⊆ Y) : rowKernel M Y ≤ rowKernel M X :=
  fun _ hv => mem_nullSpace_iff.2 fun x hx => mem_nullSpace_iff.1 hv x (h hx)

lemma two_mul_finrank_le {V n : Type} [AddCommGroup V] [Module k V] [Fintype n]
    (φ ψ : V →ₗ[k] n → k) (hφ : Injective φ) (hψ : Injective ψ) (h : ∀ x y, φ x ⬝ᵥ ψ y = 0) :
    2 * finrank k V ≤ Fintype.card n := by
  classical
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range ψ)
  rw [LinearMap.finrank_range_of_inj hψ, finrank_fintype_fun_eq_card] at h1
  have h2 : LinearMap.range ((dotProductEquiv k n).toLinearMap ∘ₗ φ) ≤ (LinearMap.range ψ).dualAnnihilator := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨y, rfl⟩
    exact h x y
  have h3 := Submodule.finrank_mono h2
  rw [LinearMap.finrank_range_of_inj (by exact (dotProductEquiv k n).injective.comp hφ)] at h3
  omega

lemma hall_stable (M : Matrix (ι ⊕ ι) ι k) (hM : ∀ x, M *ᵥ x = 0 → x = 0) {c : ι → ι} (hc : Involutive c)
    (iso : ∀ x y, form c (M *ᵥ x) (M *ᵥ y) = 0) (I : Finset ι) (hI : ∀ i ∈ I, c i ∈ I) :
    finrank k (rowKernel M (I.disjSum I)) + #I ≤ Fintype.card ι := by
  let a : ↥Iᶜ ⊕ ↥Iᶜ → ι ⊕ ι := Sum.map (↑) (c ·)
  let φ := LinearMap.funLeft k k a ∘ₗ M.mulVecLin ∘ₗ (rowKernel M (I.disjSum I)).subtype
  have hφ : Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine Subtype.ext (hM _ ?_)
    ext (i | i) <;> by_cases hi : i ∈ I
    · exact mem_nullSpace_iff.1 x.2 _ (by simpa)
    · exact congrFun hx (.inl ⟨i, by simpa⟩)
    · exact mem_nullSpace_iff.1 x.2 _ (by simpa)
    · rw [← hc i]
      exact congrFun hx (.inr ⟨c i, mem_compl.2 fun h => hi (hc i ▸ hI _ h)⟩)
  have := two_mul_finrank_le φ (LinearMap.funLeft k k Sum.swap ∘ₗ φ) hφ
    ((LinearMap.funLeft_injective_of_surjective k k _ Sum.swap_leftInverse.surjective).comp hφ)
    fun x y => by
      rw [← iso x y, dotProduct, Fintype.sum_sum_type, ← sum_add_distrib, form,
        ← sum_subset (subset_univ Iᶜ), ← sum_coe_sort Iᶜ]
      · rfl
      · intro i _ hi
        rw [mem_nullSpace_iff.1 x.2 (.inl i) (by simpa using hi), mem_nullSpace_iff.1 y.2 (.inl i) (by simpa using hi)]
        simp
  rw [Fintype.card_sum, Fintype.card_coe] at this
  have := card_compl_add_card I
  omega

end Rado

open Rado in
theorem exists_principal_of_frame (M : Matrix (ι ⊕ ι) ι k) (hM : ∀ x, M *ᵥ x = 0 → x = 0)
    {c : ι → ι} (hc : Involutive c) (iso : ∀ x y, form c (M *ᵥ x) (M *ᵥ y) = 0)
    (sym : ∀ i, ∃ g : Equiv.Perm ι, g i = c i ∧ ∃ P : Matrix ι ι k, M.submatrix (Sum.map g g) id = M * P) :
    ∃ J, pluckerVector₂ M (sel J) ≠ 0 := by
  have hle (X) : finrank k (rowKernel M X) ≤ Fintype.card ι := by simpa using (rowKernel M X).finrank_le
  let ρ (X : Finset (ι ⊕ ι)) := Fintype.card ι - finrank k (rowKernel M X)
  have sub (X Y) : ρ (X ∪ Y) + ρ (X ∩ Y) ≤ ρ X + ρ Y := by
    have h1 : finrank k ↥(rowKernel M X ⊓ rowKernel M Y) ≤ finrank k (rowKernel M (X ∪ Y)) :=
      Submodule.finrank_mono fun v hv => mem_nullSpace_iff.2 fun x hx =>
        (mem_union.1 hx).elim (mem_nullSpace_iff.1 hv.1 x) (mem_nullSpace_iff.1 hv.2 x)
    have h2 : finrank k ↥(rowKernel M X ⊔ rowKernel M Y) ≤ finrank k (rowKernel M (X ∩ Y)) :=
      Submodule.finrank_mono (sup_le (nullSpace_anti M inter_subset_left) (nullSpace_anti M inter_subset_right))
    have := Submodule.finrank_sup_add_finrank_inf_eq (rowKernel M X) (rowKernel M Y)
    have := hle (X ∪ Y)
    have := hle (X ∩ Y)
    simp only [ρ]; omega
  obtain ⟨J, hJ⟩ := pairs ρ (fun X Y h => Nat.sub_le_sub_left (Submodule.finrank_mono (nullSpace_anti M h)) _) sub <| by
    refine hall_of_stable _ (fun X Y => ?_) c (fun i => ?_) fun I hI => ?_
    · convert sub (X.disjSum X) (Y.disjSum Y) using 3 <;> ext (x | x) <;> simp
    · obtain ⟨g, hg, P, hP⟩ := sym i
      refine ⟨g, hg, fun I => Nat.sub_le_sub_left ?_ _⟩
      have key (v x) : (M *ᵥ v) (Sum.map g g x) = (M *ᵥ P *ᵥ v) x := by
        rw [mulVec_mulVec, ← hP]; rfl
      have hs : Surjective P.mulVecLin := by
        rw [← LinearMap.injective_iff_surjective, injective_iff_map_eq_zero]
        refine fun v hv => hM _ (funext fun x => ?_)
        obtain ⟨x, rfl⟩ := (g.surjective.sumMap g.surjective) x
        rw [key, show P *ᵥ v = 0 from hv]; simp
      refine le_trans (Submodule.finrank_mono fun v hv => ?_) (Submodule.finrank_map_le P.mulVecLin _)
      obtain ⟨v, rfl⟩ := hs v
      refine ⟨v, mem_nullSpace_iff.2 fun x hx => ?_, rfl⟩
      obtain ⟨x, rfl⟩ := (g.surjective.sumMap g.surjective) x
      rw [key]
      exact mem_nullSpace_iff.1 hv x (by cases x <;> simpa using hx)
    · have := hall_stable M hM hc iso I hI
      simp only [ρ]; omega
  refine ⟨J, fun h => ?_⟩
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  have : rowKernel M (univ.image (sel J)) = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    have := hle (univ.image (sel J))
    simp only [ρ] at hJ; omega
  refine hv (this.le (mem_nullSpace_iff.2 fun x hx => ?_))
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  exact congrFun h0 i

end ArtinSoluble.Charts
