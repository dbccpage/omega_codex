import Gln.AnabelianGeometry.TeichmullerForms.Transfer.DivisionStatement
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Norms
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FibreSeparation.Jets

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Inequivalent
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {X K : IntermediateField Qbar F} {t u : Set F}
  {z z' : Point F} {v : AbsoluteValue Qbar ℝ} {c : ℝ} {d N : ℕ}

def SeparatesToOrder (v : AbsoluteValue Qbar ℝ) (u : Set F) (c : ℝ) (K : IntermediateField Qbar F)
    (t : Set F) (N : ℕ) (z : Point F) (S : Set (Point F)) : Prop :=
  ∃ G ∈ K, Dominated v u c G ∧ z G = 1 ∧ ∀ z' ∈ S, G ∈ maximalIdeal t z' ^ (N + 1)

theorem SeparatesToOrder.map (h : SeparatesToOrder v u c K t N z {z'}) (ht : t.Finite) {σ : F ≃+* F}
    (hσ : ∀ s ∈ t, σ s = s) (hu : ∀ f ∈ u, σ f = f) (hK : ∀ f ∈ K, σ f ∈ K) {v' : AbsoluteValue Qbar ℝ}
    (hv : ∀ a, v' (constants σ a) = v a) : SeparatesToOrder v' u c K t N (z.map σ) {z'.map σ} := by
  obtain ⟨G, hG, hd, h₁, h₀⟩ := h
  refine ⟨σ G, hK G hG, ?_, by simp [h₁], ?_⟩
  · simpa only [Set.EqOn.image_eq_self (f := σ) hu] using hd.map σ hv
  · rintro _ rfl
    exact map_mem_maximalIdeal_pow ht hσ (h₀ z' rfl)

theorem separatesToOrder_finset (ht : IsLinearSystem ⊤ t) {S : Finset (Point F)} {c : Point F → ℝ}
    (hu : ∀ z' ∈ S, u ⊆ z'.stalk ⊤ t) (h : ∀ z' ∈ S, SeparatesToOrder v u (c z') K t N z {z'}) :
    SeparatesToOrder v (u ^ S.card) (∏ z' ∈ S, c z') K t N z S := by
  classical
  choose! G hG hd h₁ h₀ using h
  refine ⟨∏ x ∈ S, G x, prod_mem hG, by simpa using Dominated.prod S hd, ?_, fun z' hz' => ?_⟩
  · rw [z.value_prod S fun x hx => z.mem_of_value_ne_zero (by simp [h₁ x hx]), Finset.prod_eq_one h₁]
  · rw [← Finset.mul_prod_erase S G hz']
    exact mul_mem_maximalIdeal_pow ht (h₀ z' hz' z' rfl) ((z'.localRing ht).prod_mem fun x hx =>
      Point.mem_stalk_of_mem_sections ht (hu z' hz') ((hd x (Finset.mem_of_mem_erase hx)).mem_sections trivial))

theorem exists_level (ht : IsLinearSystem X t) (hX : X.FG) (hK : X ≤ K) {ι : Type} [Finite ι] {x : ι → Point F}
    (hx : ∀ i, Point.SameCentre X t z (x i)) (h : Pairwise fun i j => ¬ Point.SameCentre K t (x i) (x j)) :
    ∃ Z : IntermediateField Qbar F, Z.FG ∧ X ≤ Z ∧ Z ≤ K ∧
      Pairwise fun i j => ¬ Point.SameCentre Z t (x i) (x j) := by
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  have hs (i) := (hx i).inChart ht hs
  have (q : {q : ι × ι // q.1 ≠ q.2}) : ∃ f ∈ chart K t s, x q.1.1 f ≠ x q.1.2 f := by
    by_contra! hf
    exact h q.2 ⟨s, hs _, hs _, hf⟩
  choose f hf hne using this
  refine ⟨X ⊔ .adjoin Qbar (Set.range f),
    IntermediateField.fg_sup hX (IntermediateField.fg_adjoin_of_finite (Set.finite_range f)), le_sup_left,
    sup_le hK (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun q => (hf q).1)),
    fun i j hij hc => hne ⟨(i, j), hij⟩ ?_⟩
  exact (((hs i).sameCentre_iff (ht.mono le_sup_left)).1 hc).2 _
    (mem_chart.2 ⟨le_sup_right (a := X) (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩), (hf _).2⟩)

theorem exists_finset_exceptions (ht : IsLinearSystem X t) (hX : X.FG) (hK : X ≤ K) (hv : IsNonarchimedean v)
    {C : Coordinates F d} (hC : C.IsEtaleAt ⊤ t z') (hz : u ⊆ z.stalk X t) (hz' : u ⊆ z'.stalk ⊤ t)
    (h : ∀ Z : IntermediateField Qbar F, Z.FG → X ≤ Z → ∀ x : Point F, u ⊆ x.stalk X t →
      Separates v u c Z x {y | Point.SameCentre X t x y ∧ ¬ Point.SameCentre Z t x y}) (N : ℕ) :
    ∃ E : Finset (Point F), ∀ x, Point.SameCentre X t z x → ¬ SeparatesToOrder v u c K t N x {z'} →
      ∃ y ∈ E, Point.SameCentre K t x y := by
  by_contra! hE
  obtain ⟨J, hJ⟩ := exists_combination hC (ht.mono le_top) N
  obtain ⟨x, hx, hne⟩ : ∃ x : Fin J → Point F,
      (∀ i, Point.SameCentre X t z (x i) ∧ ¬ SeparatesToOrder v u c K t N (x i) {z'}) ∧
        Pairwise fun i j => ¬ Point.SameCentre K t (x i) (x j) := by
    obtain ⟨x, hx, hne⟩ := exists_seq_of_forall_finset_exists
      (fun x => Point.SameCentre X t z x ∧ ¬ SeparatesToOrder v u c K t N x {z'})
      (fun y x => ¬ Point.SameCentre K t x y) fun E _ => (hE E).imp fun _ => and_assoc.2
    exact ⟨fun i => x i, fun i => hx i, fun i j hij hc =>
      hij.lt_or_gt.elim (fun h => hne i j h hc.symm) fun h => hne j i h hc⟩
  obtain ⟨Z, hZ, hXZ, hZK, hne⟩ := exists_level ht hX hK (fun i => (hx i).1) hne
  have hu (i) : u ⊆ (x i).stalk X t := (hx i).1.stalk_eq ht ▸ hz
  choose g hg hd h₁ h₀ using fun i => h Z hZ hXZ (x i) (hu i)
  obtain ⟨a, ⟨k, hk⟩, ha⟩ := hJ g fun i =>
    Point.mem_stalk_of_mem_sections (ht.mono le_top) hz' ((hd i).mem_sections trivial)
  have : Nonempty (Fin J) := ⟨k⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => v (a i)
  have hpos : 0 < v (a i) := (v.pos hk).trans_le (hi k)
  refine (hx i).2 ⟨∑ j, (a j / a i) • g j, sum_mem fun j _ => K.smul_mem (hZK (hg j)), ?_, ?_, ?_⟩
  · refine Dominated.sum_of_isNonarchimedean hv (hd i).nonempty (hd i).nonneg _ fun j _ =>
      ((hd j).smul _).mono (mul_le_of_le_one_left (hd i).nonneg ?_)
    rw [map_div₀, div_le_one hpos]
    exact hi j
  · rw [(x i).value_sum _ fun j _ =>
      (x i).smul_mem _ ((hd j).mem_ring fun f hf => Point.mem_ring_of_mem_stalk (hu i hf)),
      Fintype.sum_eq_single i fun j hj => by simp [h₀ j (x i) ⟨(hx j).1.symm.trans ht (hx i).1, hne hj⟩]]
    simp [h₁, v.pos_iff.1 hpos]
  · rintro _ rfl
    simpa only [Finset.smul_sum, smul_smul, inv_mul_eq_div] using Submodule.smul_mem _ (a i)⁻¹ ha

end MainClauses.AnabelianReciprocity.Forms.Transfer.Inequivalent
