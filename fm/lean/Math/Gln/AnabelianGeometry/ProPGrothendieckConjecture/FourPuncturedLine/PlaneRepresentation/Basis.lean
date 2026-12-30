import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneStatements

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.A
open Module
theorem kf_bas {C D : Type} [Field C] [AddCommGroup D] [Module C D] {R : Subfield C} {B : Submodule R D} (n : 0 < finrank C D) (h : finrank R B = finrank C D)
    (s : Submodule.span C (B : Set D) = ⊤) : ∃ β : Basis (Fin (finrank C D)) C D, Submodule.span R (Set.range β) = B := by
  have := finite_of_finrank_pos (h ▸ n : 0 < finrank R B)
  let b := finBasisOfFinrankEq R B h
  have e : Submodule.span R (Set.range (B.subtype ∘ b)) = B := by rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank (B.subtype ∘ b) (s.ge.trans (Submodule.span_le.2 fun v m => Submodule.span_subset_span R C _ (e.ge m))) (Fintype.card_fin _), ?_⟩
  rwa [coe_basisOfTopLeSpanOfCardEqFinrank]
theorem kf_holds : TwoFormsOfSimpleModule := by
  intro C D _ _ _ _ _ R O A A' si H
  obtain ⟨a1, a2, a3⟩ := H A (.inl rfl)
  obtain ⟨b1, b2, b3⟩ := H A' (.inr rfl)
  rcases subsingleton_or_nontrivial D with _ | _
  · exact ⟨1, one_ne_zero, fun v _ => by rw [Subsingleton.elim (_ • v) 0]; exact A.zero_mem⟩
  have n : 0 < finrank C D := finrank_pos
  obtain ⟨β, e⟩ := kf_bas n a1 a2
  obtain ⟨γ, e'⟩ := kf_bas n b1 b2
  obtain ⟨i, hi⟩ : ∃ i, β.repr (γ ⟨0, n⟩) i ≠ 0 := not_forall.1 fun o => γ.ne_zero ⟨0, n⟩ (β.repr.injective (by rw [map_zero]; exact Finsupp.ext o))
  obtain ⟨l, hl⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff R _).1 hi)
  let Λ : D →ₗ[R] D := ∑ i, (l ∘ₗ (β.coord i).restrictScalars R).smulRight (β i)
  have q : ∀ v, Λ v = ∑ i, (l (β.repr v i) : C) • β i := fun v => by simp [Λ, Subfield.smul_def]
  have m : ∀ v, Λ v ∈ A := fun v => q v ▸ A.sum_mem fun i _ => A.smul_mem (l _) (e.le (Submodule.subset_span ⟨i, rfl⟩))
  have k : ∀ (c : C), ∀ v ∈ A, Λ (c • v) = (l c : C) • v := fun c v o => by
    have := LinearMap.eqOn_span' (f := Λ ∘ₗ ((LinearMap.lsmul C D c).restrictScalars R)) (g := (LinearMap.lsmul C D (l c)).restrictScalars R) (s := Set.range β) (by
      rintro _ ⟨j, rfl⟩
      change Λ (c • β j) = (l c : C) • β j
      rw [q, Finset.sum_eq_single j (fun i _ o => by simp [o]) (by simp)]
      simp) (e.ge o)
    exact this
  have co : ∀ f ∈ O, ∀ v, Λ (f v) = f (Λ v) := fun f o v => by
    rw [← β.sum_repr v]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := e.le (Submodule.subset_span ⟨j, rfl⟩)
    rw [f.map_smul, k _ _ (a3 f o _ this), k _ _ this, f.map_smul]
  let T : End C D := γ.constr C (Λ ∘ γ)
  have t : ∀ v ∈ A', T v = Λ v := fun v o => LinearMap.eqOn_span' (f := T.restrictScalars R) (g := Λ) (s := Set.range γ) (by rintro _ ⟨j, rfl⟩; exact γ.constr_basis C _ j) (e'.ge o)
  have g : ∀ j, γ j ∈ A' := fun j => e'.le (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨c, hc⟩ := T.exists_eigenvalue
  have top := (si (T.eigenspace c) fun f o => by
    have : T ∘ₗ f = f ∘ₗ T := γ.ext fun j => by
      change T (f _) = f (T _)
      rw [t _ (b3 f o _ (g j)), t _ (g j), co f o]
    rintro _ ⟨v, w, rfl⟩
    rw [End.mem_eigenspace_iff, ← f.map_smul, ← End.mem_eigenspace_iff.1 w]
    exact LinearMap.congr_fun this v).resolve_left hc
  have z : ∀ v ∈ A', Λ v = c • v := fun v o => (t v o).symm.trans (End.mem_eigenspace_iff.1 (top.ge Submodule.mem_top))
  refine ⟨c, fun o => hl ?_, fun v o => z v o ▸ m v⟩
  have := z _ (g ⟨0, n⟩)
  rw [o, zero_smul, q] at this
  exact Subtype.ext (Fintype.linearIndependent_iff.1 β.linearIndependent _ this i)
end ProPGrothendieck.FourPuncturedLine.A
