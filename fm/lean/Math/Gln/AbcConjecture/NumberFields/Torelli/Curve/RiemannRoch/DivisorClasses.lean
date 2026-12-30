import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

namespace DivisorClassDimensions

variable {F X A : Type} [Field F] [Algebra ℂ F] [AddCommGroup A]

private noncomputable def divisorSum (φ : X → A) : (X →₀ ℤ) →+ A :=
  Finsupp.liftAddHom fun P => zmultiplesHom A (φ P)

private theorem sum_eq_divisorSum (φ : X → A) (D : X →₀ ℤ) :
    (D.sum fun P n => n • φ P) = divisorSum φ D := by
  rw [divisorSum, Finsupp.liftAddHom_apply]
  rfl

private theorem divisorSum_single (φ : X → A) (P : X) (m : ℤ) :
    divisorSum φ (Finsupp.single P m) = m • φ P := by
  simp [divisorSum]

private theorem divisorSum_multisetDivisor (φ : X → A) (T : Multiset X) :
    divisorSum φ (divisorOfMultiset T) = (T.map φ).sum := by
  simp [divisorOfMultiset, map_multiset_sum, Multiset.map_map, divisorSum_single]

variable [UptoDegree]

private theorem exists_sys_of_divisorSum (V : Places F X) [Uncountable X] {g : ℕ} {K : X →₀ ℤ}
    (h : V.PlacesRiemannRoch g K) (φ : X → A) (hi : Function.Injective φ) (hj : sums φ g = Set.univ)
    (ha : ∀ D : X →₀ ℤ, D.degree = 0 → ((∃ f ≠ 0, V.dv f = D) ↔ divisorSum φ D = 0)) :
    ∃ M : Sys X A g, M.φ = φ ∧ M.k = divisorSum φ K ∧
      ∀ D : X →₀ ℤ, M.h D.degree (divisorSum φ D) = V.l D := by
  have : Nonempty X := inferInstance
  have hex : ∀ (n : ℤ) (a : A), ∃ D : X →₀ ℤ, D.degree = n ∧ divisorSum φ D = a := by
    intro n a
    obtain ⟨P₀⟩ := ‹Nonempty X›
    have hmem : a - (n - g) • φ P₀ ∈ sums φ g := hj ▸ Set.mem_univ _
    obtain ⟨T, hTc, hTs⟩ := hmem
    refine ⟨divisorOfMultiset T + Finsupp.single P₀ (n - g), ?_, ?_⟩
    · rw [map_add, multisetDivisor_degree, Finsupp.degree_single, hTc]
      ring
    · rw [map_add, divisorSum_multisetDivisor, hTs, divisorSum_single]
      abel
  choose E hEdeg hEsum using hex
  have heff : ∀ D D' : X →₀ ℤ, D'.degree = D.degree → divisorSum φ D' = divisorSum φ D →
      ∃ f ≠ 0, V.dv f + D = D' := by
    intro D D' hd hs
    obtain ⟨f, hf, hfD⟩ := (ha (D' - D) (by rw [map_sub, hd, sub_self])).2
      (by rw [map_sub, hs, sub_self])
    exact ⟨f, hf, by rw [hfD, sub_add_cancel]⟩
  have hl : ∀ D D' : X →₀ ℤ, D'.degree = D.degree → divisorSum φ D' = divisorSum φ D →
      V.l D' = V.l D := by
    intro D D' hd hs
    obtain ⟨f, hf, hfD⟩ := heff D D' hd hs
    rw [← hfD, add_comm, V.places_riemannRochDim_add_divisor hf]
  have hdv : ∀ f : F, f ≠ 0 → divisorSum φ (V.dv f) = 0 := fun f hf =>
    (ha _ (V.deg f)).1 ⟨f, hf, rfl⟩
  refine ⟨Sys.mk φ (divisorSum φ K) (fun n a => V.l (E n a)) inferInstance hi ?_ ?_ ?_ ?_, rfl, rfl,
    fun D => hl D _ (hEdeg _ _) (hEsum _ _)⟩
  · intro n a
    show 0 < V.l (E n a) ↔ _
    rw [V.l_pos_iff]
    constructor
    · rintro ⟨f, hf, h0⟩
      obtain ⟨T, hT⟩ := exists_multisetDivisor.2 h0
      refine ⟨T, ?_, ?_⟩
      · rw [← multisetDivisor_degree, hT, map_add, V.deg, hEdeg, zero_add]
      · rw [← divisorSum_multisetDivisor, hT, map_add, hdv f hf, hEsum, zero_add]
    · rintro ⟨T, hTc, hTs⟩
      obtain ⟨f, hf, hfD⟩ := heff (E n a) (divisorOfMultiset T) (by rw [multisetDivisor_degree, hTc, hEdeg])
        (by rw [divisorSum_multisetDivisor, hTs, hEsum])
      exact ⟨f, hf, hfD ▸ exists_multisetDivisor.1 ⟨T, rfl⟩⟩
  · intro n a P
    show V.l (E (n - 1) (a - φ P)) ≤ V.l (E n a) ∧ V.l (E n a) ≤ V.l (E (n - 1) (a - φ P)) + 1
    have hs : V.l (E n a) = V.l (E (n - 1) (a - φ P) + Finsupp.single P 1) :=
      hl _ _ (by rw [map_add, hEdeg, Finsupp.degree_single, hEdeg]; ring)
        (by rw [map_add, hEsum, divisorSum_single, hEsum, one_smul, sub_add_cancel])
    rw [hs]
    exact ⟨V.l_mono (le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)),
      V.l_add_single _ P⟩
  · intro n a P
    show V.l (E (n - 1) (a - φ P)) = V.l (E n a) ↔ _
    have hs : V.l (E (n - 1) (a - φ P)) = V.l (E n a - Finsupp.single P 1) :=
      hl _ _ (by rw [map_sub, hEdeg, Finsupp.degree_single, hEdeg])
        (by rw [map_sub, hEsum, divisorSum_single, hEsum, one_smul])
    have hle : V.l (E n a - Finsupp.single P 1) ≤ V.l (E n a) :=
      V.l_mono (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one))
    rw [hs]
    constructor
    · intro heq T hTc hTs
      by_contra hP
      obtain ⟨f, hf, hfD⟩ := heff (E n a) (divisorOfMultiset T) (by rw [multisetDivisor_degree, hTc, hEdeg])
        (by rw [divisorSum_multisetDivisor, hTs, hEsum])
      have hlt : V.l (E n a - Finsupp.single P 1) < V.l (E n a) := by
        refine (V.l_lt_iff P).2 ⟨f, hf, hfD ▸ exists_multisetDivisor.1 ⟨T, rfl⟩, ?_⟩
        rw [← Finsupp.add_apply, hfD, multisetDivisor_apply]
        classical
        simp [Multiset.count_eq_zero.2 hP]
      exact hlt.ne heq
    · intro hall
      refine le_antisymm hle (not_lt.1 fun hlt => ?_)
      obtain ⟨f, hf, h0, hP⟩ := (V.l_lt_iff P).1 hlt
      obtain ⟨T, hT⟩ := exists_multisetDivisor.2 h0
      have hPT := hall T (by rw [← multisetDivisor_degree, hT, map_add, V.deg, hEdeg, zero_add])
        (by rw [← divisorSum_multisetDivisor, hT, map_add, hdv f hf, hEsum, zero_add])
      have hc : divisorOfMultiset T P = 0 := by rw [hT, Finsupp.add_apply, hP]
      rw [multisetDivisor_apply] at hc
      classical
      have := Multiset.count_pos.2 hPT
      omega
  · intro n a
    show (V.l (E n a) : ℤ) = V.l (E (2 * g - 2 - n) (divisorSum φ K - a)) + n + 1 - g
    have hs : V.l (E (2 * g - 2 - n) (divisorSum φ K - a)) = V.l (K - E n a) :=
      hl _ _ (by rw [map_sub, hEdeg, h.1, hEdeg]) (by rw [map_sub, hEsum, hEsum])
    rw [hs, h.2 (E n a), hEdeg]

end DivisorClassDimensions

theorem divisorClassLemmas_holds : DivisorClassLemmasOf := by
  intro _
  refine ⟨?_⟩
  intro F X _ _ V A _ _ g K h φ hi hj ha
  simp only [DivisorClassDimensions.sum_eq_divisorSum] at ha ⊢
  exact DivisorClassDimensions.exists_sys_of_divisorSum V h φ hi hj ha

end AbcNumberFields.Torelli
