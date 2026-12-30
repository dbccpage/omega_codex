import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace ArcTwist
open Filter Topology

theorem tendsto_div_pow_zero_of_lt {f : ℂ → ℂ} {m n : ℤ} {l : ℂ} (h : m < n)
    (hf : Tendsto (fun w => f w / w ^ n) (nhdsWithin 0 {0}ᶜ) (nhds l)) :
    Tendsto (fun w => f w / w ^ m) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + ((k + 1 : ℕ) : ℤ) := ⟨(n - m - 1).toNat, by omega⟩
  have h1 : Tendsto (fun w : ℂ => w ^ (k + 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have := ((continuous_pow (k + 1)).tendsto (0 : ℂ)).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  have h2 := hf.mul h1
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw : w ≠ 0 := hw
  have := zpow_ne_zero m hw
  rw [zpow_add₀ hw, zpow_natCast]
  field_simp

variable {I : Type} {a : ℂ → I → ℂ} {v : I → I → ℤ}

theorem symm_le (h : ModuliFrameLemmas.IsAsymptoticToMonomials a v) (i j : I) : v i j ≤ v j i := by
  by_cases hij : i = j
  · subst hij; exact le_rfl
  by_contra hlt
  obtain ⟨l, -, hl⟩ := h i j hij
  obtain ⟨l', h0, hl'⟩ := h j i (Ne.symm hij)
  have h1 := (tendsto_div_pow_zero_of_lt (not_le.1 hlt) hl).neg
  rw [neg_zero] at h1
  exact h0 (tendsto_nhds_unique hl' (h1.congr fun w => by ring))

theorem ultra (h : ModuliFrameLemmas.IsAsymptoticToMonomials a v) (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    min (v i j) (v j k) ≤ v i k := by
  by_contra hlt
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (not_le.1 hlt)
  obtain ⟨l, -, hl⟩ := h i j hij
  obtain ⟨l', -, hl'⟩ := h j k hjk
  obtain ⟨l'', h0, hl''⟩ := h i k hik
  have h3 := (tendsto_div_pow_zero_of_lt h1 hl).add (tendsto_div_pow_zero_of_lt h2 hl')
  rw [add_zero] at h3
  exact h0 (tendsto_nhds_unique hl'' (h3.congr fun w => by ring))

theorem eventually_mul_norm_sub_lt_of_Asy (h : ModuliFrameLemmas.IsAsymptoticToMonomials a v) (κ : ℝ) (i j k : I) :
    ∀ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ, i ≠ j → i ≠ k → v i k < v i j →
      κ * ‖a w i - a w j‖ < ‖a w i - a w k‖ := by
  by_cases H : i ≠ j ∧ i ≠ k ∧ v i k < v i j
  swap
  · exact Eventually.of_forall fun w h1 h2 h3 => (H ⟨h1, h2, h3⟩).elim
  obtain ⟨hij, hik, hlt⟩ := H
  obtain ⟨l, -, hl⟩ := h i j hij
  obtain ⟨l', h0, hl'⟩ := h i k hik
  have h1 := ((tendsto_div_pow_zero_of_lt hlt hl).norm.const_mul κ).eventually_lt hl'.norm (by simpa using h0)
  filter_upwards [h1, self_mem_nhdsWithin] with w hw hw0 _ _ _
  have hw0 : w ≠ 0 := hw0
  have hp : 0 < ‖w ^ v i k‖ := norm_pos_iff.2 (zpow_ne_zero _ hw0)
  rw [norm_div, norm_div, ← mul_div_assoc] at hw
  exact (div_lt_div_iff_of_pos_right hp).1 hw

theorem near (h : ModuliFrameLemmas.IsAsymptoticToMonomials a v) (i j : I) : ∃ l : ℂ,
    ∀ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ, i ≠ j → ‖(a w i - a w j) / w ^ v i j - l‖ < ‖l‖ / 10 := by
  by_cases hij : i = j
  · exact ⟨0, Eventually.of_forall fun w h1 => (h1 hij).elim⟩
  obtain ⟨l, h0, hl⟩ := h i j hij
  refine ⟨l, ?_⟩
  have := Metric.tendsto_nhds.1 hl (‖l‖ / 10) (by have := norm_pos_iff.2 h0; positivity)
  filter_upwards [this] with w hw _
  rwa [dist_eq_norm] at hw

theorem close {x y w e l : ℂ} {n : ℤ} (hw : w ≠ 0) (he : ‖e‖ = 1)
    (hx : ‖x / w ^ n - l‖ < ‖l‖ / 10) (hy : ‖y / (w * e) ^ n - l‖ < ‖l‖ / 10) :
    ‖y - x * e ^ n‖ ≤ ‖x‖ / 2 := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have h1 := zpow_ne_zero n hw
  have h2 := zpow_ne_zero n he0
  have e1 : y - x * e ^ n = w ^ n * e ^ n * ((y / (w * e) ^ n - l) - (x / w ^ n - l)) := by
    rw [mul_zpow]; field_simp; ring
  have e2 : ‖x‖ = ‖w ^ n‖ * ‖x / w ^ n‖ := by
    rw [← norm_mul]; congr 1; field_simp
  have h3 := norm_sub_le (y / (w * e) ^ n - l) (x / w ^ n - l)
  have h4 := norm_sub_norm_le l (x / w ^ n)
  rw [norm_sub_rev] at h4
  rw [e1, e2, norm_mul, norm_mul, norm_zpow e, he, one_zpow, mul_one, mul_div_assoc]
  have := norm_nonneg l
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

theorem cnt_lt {L : List (Set I)} (hL : Lam L) {A : Set I} (hA : A ∈ L) {i j k : I}
    (hi : i ∈ A) (hj : j ∈ A) (hk : k ∉ A) : cnt L 1 i k < cnt L 1 i j := by
  unfold cnt
  refine List.sum_lt_sum _ _ (fun B hB => ?_) ⟨A, hA, by simp [hi, hj, hk]⟩
  by_cases H : i ∈ B ∧ k ∈ B
  · have : j ∈ B := by
      rcases hL A hA B hB with h | h | h
      · exact h hj
      · exact (hk (h H.2)).elim
      · exact (Set.disjoint_left.1 h hi H.1).elim
    simp [H, this]
  · rw [if_neg H]; split_ifs <;> simp

end ArcTwist

open ArcTwist Filter in
theorem ArcTwist.main (cn : ConfigurationFact) (fr : ModuliFrameLemmas.FrameProperties₂) (ord : ModuliFrameLemmas.LaminarListsHaveOrders) (sep : ModuliFrameLemmas.SeparatedClustersFrame) : ModuliFrameLemmas.ArcLoopsArePositiveMultiTwists := by
  intro I _ a v h
  obtain ⟨κ, hκ⟩ := sep I
  choose l hl using near h
  have E := (eventually_all.2 fun i => eventually_all.2 fun j => hl i j).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => eventually_mul_norm_sub_lt_of_Asy h κ i j k)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at E
  obtain ⟨ε, hε, E⟩ := E
  refine ⟨ε, hε, fun w b γ hw hwε hγ => ?_⟩
  have hb : b.1 = a w := by simpa using hγ 0
  have E0 := E (y := w) (by simpa using hwε) hw
  have first : ∀ o L (n : ℤ), Lam L → (∀ A ∈ L, Itv o A) →
      (∀ i j, i ≠ j → v i j = n + cnt L 1 i j) →
      ∃ g, Tor o L (mk b) g ∧ profinitePathMap mk (cls γ) = multiTwist L g := by
    intro o L n hL ho hv
    obtain ⟨g, hg, -, H⟩ := hκ o L b hL ho (by
      intro A hA i hi j hj k hk
      have hik : i ≠ k := by rintro rfl; exact hk hi
      by_cases hij : i = j
      · subst hij
        simpa [sub_eq_zero] using b.2.ne hik
      · rw [hb]
        refine E0.2 i j k hij hik ?_
        rw [hv i j hij, hv i k hik]
        have := cnt_lt hL hA hi hj hk
        omega)
    refine ⟨g, ⟨hg, hL, ho⟩, ?_⟩
    have := H 1 n γ (by
      intro i j s
      by_cases hij : i = j
      · subst hij; simp
      have he : ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      have E1 := E (y := w * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))
        (by rw [dist_zero_right, norm_mul, he, mul_one]; exact hwε)
        (mul_ne_zero hw (Complex.exp_ne_zero _))
      rw [← hv i j hij, hγ s, hb, mul_comm _ ((v i j : ℤ) : ℂ), Complex.exp_int_mul]
      exact close hw he (E0.1 i j hij) (E1.1 i j hij))
    simpa [multiTwist] using this
  refine ⟨first, fun A hA hAv => ?_⟩
  obtain ⟨L, n, hL, hv, hm⟩ := (ord I).2 v (fun i j => le_antisymm (symm_le h i j) (symm_le h j i))
    (ultra h)
  obtain ⟨L, n, hL, hv, hAL⟩ : ∃ (L : List (Set I)) (n : ℤ), Lam L ∧
      (∀ i j, i ≠ j → v i j = n + cnt L 1 i j) ∧ A ∈ L := by
    refine ⟨Set.univ :: L, n - 1, ?_, fun i j hij => ?_, ?_⟩
    · intro B hB C hC
      rcases List.mem_cons.1 hC with rfl | hC
      · exact Or.inl (Set.subset_univ _)
      rcases List.mem_cons.1 hB with rfl | hB
      · exact Or.inr (Or.inl (Set.subset_univ _))
      exact hL B hB C hC
    · rw [hv i j hij]; simp [cnt]; ring
    · by_cases hu : A = Set.univ
      · exact List.mem_cons.2 (Or.inl hu)
      · exact List.mem_cons.2 (Or.inr ((hm A hA hu).2 hAv))
  obtain ⟨o, ho⟩ := ((ord I).1 L hL).1
  obtain ⟨g, hg, e⟩ := first o L n hL ho hv
  exact ⟨o, L, g, 1, hg, hAL, one_pos, by rw [pow_one, e]⟩

end PadicSections.GrothendieckTeichmullerTheory
