import Gln.ArtinConjecture.GaloisFields.Combinatorics.OrderedSubdivision.Enumerations

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section
namespace ArtinGaloisProofs.v6_ord
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement ArtinGaloisProofs.FanOrdering

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem coef {Ω : Set E} {𝒜 : Set (Finset E)} (hF : SetFan Ω 𝒜) (hΩ : OpenCone Ω) {A A' : Finset E}
    (hA : A ∈ 𝒜) (hA' : A' ∈ 𝒜) {a a' : E → ℝ} (ha : ∀ v ∈ A, 0 ≤ a v) (ha' : ∀ v ∈ A', 0 ≤ a' v)
    (h : ∑ v ∈ A, a v • v = ∑ v ∈ A', a' v • v) : ∀ v ∈ A, 0 < a v → v ∈ A' ∧ a' v = a v := by
  intro v hv hpos
  set C := A.filter (fun v => 0 < a v) with hCdef
  set C' := A'.filter (fun v => 0 < a' v) with hC'def
  have hsC : ∑ w ∈ C, a w • w = ∑ w ∈ A, a w • w := by
    refine Finset.sum_filter_of_ne fun w hw hne => ?_
    exact lt_of_le_of_ne (ha w hw) (fun e => hne (by rw [← e, zero_smul]))
  have hsC' : ∑ w ∈ C', a' w • w = ∑ w ∈ A', a' w • w := by
    refine Finset.sum_filter_of_ne fun w hw hne => ?_
    exact lt_of_le_of_ne (ha' w hw) (fun e => hne (by rw [← e, zero_smul]))
  have hvC : v ∈ C := Finset.mem_filter.2 ⟨hv, hpos⟩
  have hCmem : C ∈ 𝒜 := hF.down A hA C (Finset.filter_subset _ _) ⟨v, hvC⟩
  have hpC : Pos C (∑ w ∈ A, a w • w) := ⟨a, fun w hw => (Finset.mem_filter.1 hw).2, hsC⟩
  have hx0 := hF.pos_ne hΩ hCmem hpC
  have hC'ne : C'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro e
    rw [e, Finset.sum_empty] at hsC'
    exact hx0 (by rw [h, ← hsC'])
  have hC'mem : C' ∈ 𝒜 := hF.down A' hA' C' (Finset.filter_subset _ _) hC'ne
  have hpC' : Pos C' (∑ w ∈ A, a w • w) := ⟨a', fun w hw => (Finset.mem_filter.1 hw).2, by rw [hsC', h]⟩
  have hCC := hF.uniq hΩ hCmem hC'mem hpC hpC'
  have hvC' : v ∈ C' := hCC ▸ hvC
  refine ⟨(Finset.mem_filter.1 hvC').1, ?_⟩
  have hz := hF.li C hCmem (fun w => a w - a' w) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [hsC, hCC, hsC', h, sub_self]) v hvC
  linarith

theorem tl_nonneg_of_nonneg {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) (j : Fin n) : 0 ≤ tl t j :=
  Finset.sum_nonneg fun i _ => ht i

theorem tailSum_antitone {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) : Antitone (tl t) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Ici.2 (hab.trans (Finset.mem_Ici.1 hi)))
    (fun i _ _ => ht i)

theorem add_tl_le_tl_of_lt {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) {j k : Fin n} (hjk : j < k) :
    t j + tl t k ≤ tl t j := by
  have hn : j ∉ Finset.Ici k := fun h => absurd (Finset.mem_Ici.1 h) (not_le.2 hjk)
  have hsub : insert j (Finset.Ici k) ⊆ Finset.Ici j := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Finset.mem_Ici.2 le_rfl
    · exact Finset.mem_Ici.2 (hjk.le.trans (Finset.mem_Ici.1 hi))
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ht i)
  rw [Finset.sum_insert hn] at this
  exact this

theorem t_eq {n : ℕ} (t : Fin n → ℝ) (j : Fin n) :
    t j = tl t j - (if h : j.val + 1 < n then tl t ⟨j.val + 1, h⟩ else 0) := by
  by_cases hl : j.val + 1 < n
  · have hs : Finset.Ici j = insert j (Finset.Ici ⟨j.val + 1, hl⟩) := by
      ext i
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    have hn : j ∉ Finset.Ici (⟨j.val + 1, hl⟩ : Fin n) := by
      simp [Fin.le_iff_val_le_val]
    rw [dif_pos hl]
    unfold tl
    rw [hs, Finset.sum_insert hn]
    ring
  · have hs : Finset.Ici j = {j} := by
      ext i
      simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]
      have := i.isLt
      omega
    rw [dif_neg hl]
    unfold tl
    rw [hs, Finset.sum_singleton]
    ring

theorem le_of_card {n : ℕ} {f g : Fin n → ℝ} (hf : Antitone f) (hg : Antitone g) (hf0 : ∀ j, 0 ≤ f j)
    (h : ∀ c, 0 < c → (Finset.univ.filter fun j => c ≤ f j).card = (Finset.univ.filter fun j => c ≤ g j).card)
    (j : Fin n) : g j ≤ f j := by
  by_contra hlt
  rw [not_le] at hlt
  have hc : 0 < g j := lt_of_le_of_lt (hf0 j) hlt
  have h1 : Finset.Iic j ⊆ Finset.univ.filter fun k => g j ≤ g k :=
    fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ _, hg (Finset.mem_Iic.1 hk)⟩
  have h2 : (Finset.univ.filter fun k => g j ≤ f k) ⊆ Finset.Iio j := by
    intro k hk
    refine Finset.mem_Iio.2 (lt_of_not_ge fun hkj => ?_)
    have := (Finset.mem_filter.1 hk).2
    linarith [hf hkj]
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  rw [Fin.card_Iic] at c1
  rw [Fin.card_Iio] at c2
  rw [h _ hc] at c2
  omega

theorem eq_of_card {n : ℕ} {f g : Fin n → ℝ} (hf : Antitone f) (hg : Antitone g) (hf0 : ∀ j, 0 ≤ f j)
    (hg0 : ∀ j, 0 ≤ g j)
    (h : ∀ c, 0 < c → (Finset.univ.filter fun j => c ≤ f j).card = (Finset.univ.filter fun j => c ≤ g j).card) :
    f = g :=
  funext fun j => le_antisymm (le_of_card hg hf hg0 (fun c hc => (h c hc).symm) j) (le_of_card hf hg hf0 h j)

end ArtinGaloisProofs.v6_ord
