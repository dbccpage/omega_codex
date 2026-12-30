import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.LeadingTerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.DegreeFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.FreeLieAlgebra.GeneratorElimination
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.LocallyConstantCurrying

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical
section
variable {P R : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CommRing R] {N : Subgroup P}

omit [IsTopologicalGroup P] in
theorem degree_bound_mono {a b : ℕ} {Φ : P → R} (H : IsDegreeBelow N a Φ) (h : a ≤ b) : IsDegreeBelow N b Φ := by
  induction h with
  | refl => exact H
  | step _ ih => exact isDegreeBelow_succ ih

omit [TopologicalSpace P] [IsTopologicalGroup P] in
theorem iteratedDifference_cons_apply_one (k : P) (l : List P) (Φ : P → R) : IteratedDifference₃ (k :: l) Φ 1 = IteratedDifference₃ l (fun x => Φ (k * x) - Φ x) 1 := by
  rw [iteratedDifference_cons_apply, iteratedDifference_sub_apply, pf_left, one_mul, mul_one]

omit [IsTopologicalGroup P] in
theorem iteratedDifference_filter_mul_filter_eq_zero {n a b : ℕ} {Φ Ψ : P → R} (H : IsDegreeBelow N a Φ) (H' : IsDegreeBelow N b Ψ) (x : Fin n → P) (hx : ∀ i, x i ∈ N) (S : Fin n → Bool)
    (h : a ≤ ((List.finRange n).filter S).length ∨ b + ((List.finRange n).filter S).length ≤ n) :
    IteratedDifference₃ (((List.finRange n).filter S).map x) Φ 1 * IteratedDifference₃ (((List.finRange n).filter fun i => !S i).map x) Ψ 1 = 0 := by
  have e := (List.filter_append_perm S (List.finRange n)).length_eq
  rw [List.length_append, List.length_finRange] at e
  have m : ∀ l : List (Fin n), ∀ k ∈ l.map x, k ∈ N := fun l k hk => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hk
    exact hx i
  rcases h with h | h
  · rw [(degree_bound_mono H h).2 _ (List.length_map _) (m _) 1 (one_mem _), zero_mul]
  · rw [(degree_bound_mono H' (by omega)).2 _ (List.length_map _) (m _) 1 (one_mem _), mul_zero]

theorem top_difference_mul_eq_sum_subsets (n : ℕ) : ∀ (a b : ℕ) (Φ Ψ : P → R) (x : Fin n → P), IsDegreeBelow N a Φ → IsDegreeBelow N b Ψ → (∀ i, x i ∈ N) → a + b ≤ n + 2 →
    IteratedDifference₃ (List.ofFn x) (fun y => Φ y * Ψ y) 1 = ∑ S : Fin n → Bool,
      IteratedDifference₃ (((List.finRange n).filter S).map x) Φ 1 * IteratedDifference₃ (((List.finRange n).filter fun i => !S i).map x) Ψ 1 := by
  induction n with
  | zero => intro a b Φ Ψ x _ _ _ _; simp [IteratedDifference₃]
  | succ n ih =>
    intro a b Φ Ψ x H H' hx h
    have z : a = 0 ∨ b = 0 → IsDegreeBelow N 0 fun y => Φ y * Ψ y := fun h0 => ⟨H.1.mul H'.1, fun l hl _ y hy => by
      obtain rfl := List.length_eq_zero_iff.1 hl
      rcases h0 with rfl | rfl
      · exact mul_eq_zero_of_left (H.2 [] rfl (by simp) y hy) _
      · exact mul_eq_zero_of_right _ (H'.2 [] rfl (by simp) y hy)⟩
    by_cases h0 : a = 0 ∨ b = 0
    · rw [(degree_bound_mono (z h0) (Nat.zero_le _)).2 _ rfl (by simpa [-List.ofFn_succ, List.mem_ofFn] using hx) 1 (one_mem _)]
      refine (Finset.sum_eq_zero fun S _ => iteratedDifference_filter_mul_filter_eq_zero H H' x hx S ?_).symm
      have := List.length_filter_le S (List.finRange (n + 1))
      rw [List.length_finRange] at this
      omega
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ a', b = a' + 1 := ⟨b - 1, by omega⟩
    have D := Dg_mul_left_sub H (hx 0)
    have D' := Dg_mul_left_sub H' (hx 0)
    have hx' : ∀ i : Fin n, x i.succ ∈ N := fun i => hx _
    have e1 := ih _ _ _ _ _ D H' hx' (by omega)
    have e2 := ih _ _ _ _ _ H D' hx' (by omega)
    have e3 := ih _ _ _ _ _ D D' hx' (by omega)
    rw [Finset.sum_eq_zero fun S _ => iteratedDifference_filter_mul_filter_eq_zero D D' _ hx' S (by omega)] at e3
    have e : (fun y => Φ (x 0 * y) * Ψ (x 0 * y) - Φ y * Ψ y) = fun y => ((Φ (x 0 * y) - Φ y) * Ψ y + Φ y * (Ψ (x 0 * y) - Ψ y)) +
        (Φ (x 0 * y) - Φ y) * (Ψ (x 0 * y) - Ψ y) := by funext y; ring
    rw [List.ofFn_succ, iteratedDifference_cons_apply_one, e, iteratedDifference_add₅, iteratedDifference_add₅, e1, e2, e3, add_zero, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp [List.finRange_succ, Fin.consEquiv, List.filter_map, iteratedDifference_cons_apply_one, Function.comp_def]

theorem Dg_mul_add {a b : ℕ} {Φ Ψ : P → R} (H : IsDegreeBelow N (a + 1) Φ) (H' : IsDegreeBelow N (b + 1) Ψ) : IsDegreeBelow N (a + b + 1) fun y => Φ y * Ψ y := by
  refine ⟨H.1.mul H'.1, fun l hl hN y hy => ?_⟩
  have hx : ∀ i, l.get i ∈ N := fun i => hN _ (List.get_mem _ _)
  have := top_difference_mul_eq_sum_subsets _ _ _ _ _ l.get (Dg_mul_left H hy) (Dg_mul_left H' hy) hx (by omega)
  rw [Finset.sum_eq_zero fun S _ => iteratedDifference_filter_mul_filter_eq_zero (Dg_mul_left H hy) (Dg_mul_left H' hy) _ hx S (by omega), List.ofFn_get] at this
  rw [← this, pf_left y l fun y => Φ y * Ψ y, mul_one]

theorem top_difference_mul_eq_sum_blockShuffles {a b : ℕ} {Φ Ψ : P → R} (H : IsDegreeBelow N (a + 1) Φ) (H' : IsDegreeBelow N (b + 1) Ψ) (x : Fin (a + b) → P) (hx : ∀ i, x i ∈ N) :
    IteratedDifference₃ (List.ofFn x) (fun y => Φ y * Ψ y) 1 = ∑ π ∈ BlockShuffles (a + b) a,
      IteratedDifference₃ (List.ofFn fun i => x (π (Fin.castAdd b i))) Φ 1 * IteratedDifference₃ (List.ofFn fun i => x (π (Fin.natAdd a i))) Ψ 1 := by
  have := sum_eq_sum_filter_finRange (n := a + b) (a := a) (by omega) fun u v => IteratedDifference₃ (u.map x) Φ 1 * IteratedDifference₃ (v.map x) Ψ 1
  rw [top_difference_mul_eq_sum_subsets _ _ _ _ _ x H H' hx (by omega), ← Finset.sum_filter_of_ne (p := fun S => ((List.finRange (a + b)).filter S).length = a)
    fun S _ h => by
      by_contra h'
      exact h (iteratedDifference_filter_mul_filter_eq_zero H H' x hx S (by omega))]
  refine Eq.trans (by convert this.symm) (Finset.sum_congr rfl fun π _ => ?_)
  congr 2
  · exact List.ext_getElem (by simp) fun i _ _ => by simp
  · exact List.ext_getElem (by simp) fun i _ _ => by simp
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F]

theorem killsShuffles_degreeLeadingMeasure (hB : FilledSurfaceGroupLemmaOne) (hC : FilledSurfaceGroupLemmaTwo) (A : FilledCuspSurfaceGroup p g n P F) (j : ℕ) (f : P) (hf : f ∈ KernelDegreeFiltration A j) : KillsShuffles (DegreeLeadingMeasure hC A j f) := by
  intro a h0 h1 k φ ψ h
  obtain ⟨b, rfl⟩ : ∃ b, j = a + b := ⟨j - a, by omega⟩
  let c : (Fin a → F) → (Fin b → F) → ZMod (p ^ k) := fun s s' => φ (Fin.append s s')
  have hc : IsLocallyConstant fun z : (Fin a → F) × (Fin b → F) => c z.1 z.2 :=
    φ.2.comp_continuous (f := fun z : (Fin a → F) × (Fin b → F) => Fin.append z.1 z.2) (Fin.continuous_append _ _)
  have hc' := isLocallyConstant_curry_of_compactSpace c hc
  have G := Finset.sum_induction (s := hc'.range_finite.toFinset)
    (fun (v : (Fin b → F) → ZMod (p ^ k)) (t : Fin (a + b) → F) => ∑ π ∈ BlockShuffles (a + b) a,
      (if c (fun i => t (π (Fin.castAdd b i))) = v then 1 else 0) * v fun i => t (π (Fin.natAdd a i)))
    (fun s => ∃ Θ, IsDegreeBelow A.N (a + b + 1) Θ ∧ A.IsSymbolOf (a + b) Θ s ∧ Θ f = Θ 1) ?_ ?_ ?_
  · obtain ⟨Θ, t1, t2, t3⟩ := G
    rw [filledCuspLemma2_key hB hC A _ k ψ Θ t1 (fun q => ?_) f hf, t3, sub_self]
    rw [t2, h, Finset.sum_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Set.Finite.mem_toFinset, Set.mem_range_self, if_true]
    exact congrArg φ (Fin.append_castAdd_natAdd (f := (A.φ ∘ q) ∘ π))
  · rintro s s' ⟨Θ, t1, t2, t3⟩ ⟨Θ', u1, u2, u3⟩
    exact ⟨_, Dg_add₃ t1 u1, fun q => by rw [iteratedDifference_add₅, t2, u2]; rfl, by simp only [t3, u3]⟩
  · refine ⟨_, Dg_sub₂ (Dg_succ_symbolFunction hC A _ k φ) (Dg_succ_symbolFunction hC A _ k φ), fun q => by rw [iteratedDifference_sub₇, sub_self]; rfl, by simp only [sub_self]⟩
  · intro v hv
    obtain ⟨s, rfl⟩ := (Set.Finite.mem_toFinset _).1 hv
    let α : LocallyConstant (Fin a → F) (ZMod (p ^ k)) := ⟨fun t => if c t = c s then 1 else 0, hc'.comp fun v => if v = c s then 1 else 0⟩
    let β : LocallyConstant (Fin b → F) (ZMod (p ^ k)) := ⟨c s, hc.comp_continuous (f := fun t => (s, t)) (by fun_prop)⟩
    have H := Dg_succ_symbolFunction hC A a k α
    have H' := Dg_succ_symbolFunction hC A b k β
    have hf' := ((mem_degreeFiltration A _ f).1 hf).2 k
    refine ⟨_, Dg_mul_add H H', fun q => ?_, ?_⟩
    · rw [top_difference_mul_eq_sum_blockShuffles H H' _ fun i => conj_cusp_mem_N A _ _]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Sy_symbolFunction hC A a k α fun i => q (π (Fin.castAdd b i)), Sy_symbolFunction hC A b k β fun i => q (π (Fin.natAdd a i))]
      rfl
    · simp only [hf' _ (degree_bound_mono H (by omega)), hf' _ (degree_bound_mono H' (by omega))]

theorem pr_commutator_cusp_eq (hB : FilledSurfaceGroupLemmaOne) (hC : FilledSurfaceGroupLemmaTwo) (A : FilledCuspSurfaceGroup p g n P F) (j : ℕ) (f : P) (hf : f ∈ KernelDegreeFiltration A j) (u : ℤ_[p]) (k : ℕ)
    (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) (ψ : LocallyConstant (Fin j → F) (ZMod (p ^ k)))
    (h : ∀ t, ψ t = PadicInt.toZModPow k u * (φ (Fin.snoc t 1) - φ (Fin.cons 1 t))) :
    DegreeLeadingMeasure hC A (j + 1) (f * A.c u * f⁻¹ * (A.c u)⁻¹) k φ = DegreeLeadingMeasure hC A j f k ψ := by
  have H := Dg_succ_symbolFunction hC A _ k φ
  have hs := Sy_symbolFunction hC A _ k φ
  have hc : A.c u ∈ A.N := map_cusp_eq_one A u
  have hf' := (mem_degreeFiltration A _ f).1 hf
  have hz : f * A.c u * f⁻¹ * (A.c u)⁻¹ ∈ DegreeFiltrationSet p A.N (j + 1) := by
    rw [← mem_degreeFiltration]
    convert inv_mem ((mem_degreeFiltration A _ _).2 ((measure_product_lemma_six p P A.N j).2.2.2.1 _ hc f hf')) using 1
    group
  have e := ((measure_product_lemma_six p P A.N (j + 1)).1 _ hz k _ H _ (mul_mem hc hf'.1)).2
  rw [show f * A.c u * f⁻¹ * (A.c u)⁻¹ * (A.c u * f) = f * A.c u by group] at e
  rw [filledCuspLemma2_key hB hC A j k ψ _ (Dg_sub₂ (Dg_mul_right_sub H hc) (Dg_mul_left_sub H hc)) (fun q => ?_) f hf]
  · unfold DegreeLeadingMeasure
    rw [one_mul, mul_one]
    linear_combination -e
  generalize FunctionWithSymbol hC A (j + 1) k φ = Φ at *
  have s1 := hs (Fin.snoc q 1)
  have s2 := hs (Fin.cons 1 q)
  rw [List.ofFn_succ', List.concat_eq_append, Fin.comp_snoc, map_one] at s1
  rw [List.ofFn_succ, Fin.comp_cons, map_one] at s2
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ] at s1 s2
  set l := List.ofFn fun i => q i * A.c 1 * (q i)⁻¹ with hl
  have hN : ∀ y ∈ l, y ∈ A.N := fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact conj_cusp_mem_N A _ _
  obtain ⟨a1, a2⟩ := measure_product_lemma_seven P _ A.N l [] Φ (by simpa [hl] using H) hN (by simp)
  obtain ⟨b1, b2⟩ := measure_product_lemma_seven P _ A.N [] l Φ (by simpa [hl] using H) (by simp) hN
  have r1 := additive_conj_cusp_eq_toZModPow_mul A _ a1 a2 1 u
  have r2 := additive_conj_cusp_eq_toZModPow_mul A _ b1 b2 1 u
  simp only [List.nil_append] at r2
  rw [s1] at r1
  rw [s2] at r2
  rw [one_mul, inv_one, mul_one] at r1 r2
  rw [iteratedDifference_sub₇, ← iteratedDifference_cons_apply_one, r2, h, mul_sub, ← r1, IteratedDifference₃, IteratedDifference₃, List.foldr_append]
  rfl
end

theorem FJa_of : FilledSurfaceGroupLemmaOne → FilledSurfaceGroupLemmaTwo → SL → FJa := by
  intro hB hC hL p _ g n P F _ _ _ _ _ _ A
  obtain ⟨L, h1, h2⟩ := exists_Fl_degreeFiltration hB hC hL A
  refine ⟨L, fun j f hf => ?_, fun j f hf u k φ ψ h => ?_⟩
  · rw [h2]; rw [h1] at hf
    exact killsShuffles_degreeLeadingMeasure hB hC A _ f hf
  · have := (L.ms _ f hf).2 k k (AddMonoidHom.mulLeft (PadicInt.toZModPow k u)) ψ (PadicInt.toZModPow k u • ψ) fun _ => rfl
    refine Eq.trans ?_ this
    rw [h2]; rw [h1] at hf
    exact pr_commutator_cusp_eq hB hC A _ f hf u k φ _ fun t => by rw [← h]; rfl
end ProPGrothendieck.CuspidalExtension
