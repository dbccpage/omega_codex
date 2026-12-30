import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.LatticeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.FiniteGroupAverage

namespace AbsoluteGrothendieck.W72.Sex
open Submodule

section
variable {K : Type} [NormedField K] [CharZero K] {E : Type} [AddCommGroup E] [Module K E]
  {G : Type} [Group G] [Fintype G] [DecidableEq G] {ρ : G →* Module.End K E}

theorem exists_basis_fixed_and_stable_complement {Pr : E → Prop} (hC : actionClosedPredicate ρ Pr) {N : ℕ} (z : Fin N → E) (hzP : ∀ i, Pr (z i))
    (hPW : ∀ x, Pr x → x ∈ span K (Set.range z)) {n : ℕ} (b0 : Fin n → E) (hb0 : LinearIndependent K b0)
    (hb0P : ∀ j, Pr (b0 j)) (hfix : ∀ g j, ρ g (b0 j) = b0 j) :
    ∃ (J : Type) (_ : Fintype J) (f : J → E) (ι0 : Fin n ↪ J) (T : Set J),
      (∀ j, f (ι0 j) = b0 j) ∧ LinearIndependent K f ∧ span K (Set.range f) = span K (Set.range z) ∧
      (∀ j, Pr (f j)) ∧ Set.range ι0 ⊆ T ∧ (∀ j ∈ T, ∀ g, ρ g (f j) = f j) ∧
      ∀ j, j ∉ T → ∀ g, ∃ la : J → K, (∀ j', ‖la j'‖ ≤ 1) ∧ (∀ j' ∈ T, la j' = 0) ∧
        ρ g (f j) = ∑ j', la j' • f j' := by
  classical
  let P := finiteGroupMeanEnd ρ
  let u : Fin N → E := fun i => P (z i)
  let y : Fin N → E := fun i => z i - P (z i)
  let v : Fin n ⊕ Fin N → E := Sum.elim b0 u
  have hs : LinearIndepOn K v (Set.range Sum.inl) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    exact hb0
  obtain ⟨B, -, hsB, hspB, hliB⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  let O : G × Fin N → E := fun q => ρ q.1 (y q.2)
  obtain ⟨s, hsli, hsO⟩ := exists_basis_integral_combinations (K := K) O (m := Module.finrank K (span K (Set.range O))) rfl
  let J := B ⊕ Fin (Module.finrank K (span K (Set.range O)))
  let f : J → E := Sum.elim (fun x : B => v x) (O ∘ s)
  let ι0 : Fin n ↪ J := ⟨fun j => Sum.inl ⟨Sum.inl j, hsB ⟨j, rfl⟩⟩, by
    intro a b h
    exact Sum.inl_injective (Subtype.ext_iff.mp (Sum.inl_injective h))⟩
  have hvfix : ∀ x g, ρ g (v x) = v x := by
    rintro (j | i) g
    · exact hfix g j
    · exact coefficientQuotientShortExact_rho_P ρ g (z i)
  have hPv : ∀ x, P (v x) = v x := fun x => finiteGroupMeanEnd_fix ρ _ fun g => hvfix x g
  have hPO : ∀ q, P (O q) = 0 := by
    rintro ⟨g, i⟩
    show finiteGroupMeanEnd ρ (ρ g (y i)) = 0
    rw [finiteGroupMeanEnd_rho]
    exact finiteGroupMeanEnd_sub ρ (z i)
  have hvP : ∀ x, Pr (v x) := by
    rintro (j | i)
    · exact hb0P j
    · exact hC.P _ (hzP i)
  have hOP : ∀ q, Pr (O q) := fun q => hC.act _ _ (hC.sub _ _ (hzP _) (hC.P _ (hzP _)))
  have hfP : ∀ j, Pr (f j) := by
    rintro (x | l)
    · exact hvP x
    · exact hOP _
  have hd : Disjoint (span K (Set.range (fun x : B => v x))) (span K (Set.range (O ∘ s))) := by
    rw [Submodule.disjoint_def]
    intro w h1 h2
    have e1 : P w = w := by
      refine Submodule.span_induction (p := fun w _ => P w = w) ?_ ?_ ?_ ?_ h1
      · rintro _ ⟨x, rfl⟩; exact hPv x
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a b _ hb; rw [map_smul, hb]
    have e2 : P w = 0 := by
      refine Submodule.span_induction (p := fun w _ => P w = 0) ?_ ?_ ?_ ?_ h2
      · rintro _ ⟨l, rfl⟩; exact hPO _
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro a b _ hb; rw [map_smul, hb, smul_zero]
    rw [← e1, e2]
  have hO1 : ∀ i, y i = O (1, i) := fun i => by simp [O]
  have hf_in : ∀ q, O q ∈ span K (Set.range f) := by
    intro q
    obtain ⟨la, -, hq⟩ := hsO q
    rw [hq]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr l, rfl⟩)
  refine ⟨J, inferInstance, f, ι0, Set.range Sum.inl, fun j => rfl, hliB.sum_type hsli hd, ?_, hfP,
    ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hPW _ (hfP j)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hz : z i = u i + y i := by simp [u, y]
      rw [SetLike.mem_coe, hz]
      refine Submodule.add_mem _ ?_ (by rw [hO1]; exact hf_in _)
      have h1 : u i ∈ span K (v '' B) := hspB ⟨Sum.inr i, Set.mem_univ _, rfl⟩
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
  · rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩ g; exact hvfix x g
  · rintro (x | l) hj g
    · exact absurd ⟨x, rfl⟩ hj
    · have hmul : ρ g (O (s l)) = O (g * (s l).1, (s l).2) := by
        simp [O, map_mul]
      obtain ⟨la, hla, heq⟩ := hsO (g * (s l).1, (s l).2)
      refine ⟨Sum.elim 0 la, ?_, ?_, ?_⟩
      · rintro (x | l')
        · simp
        · exact hla l'
      · rintro _ ⟨x, rfl⟩; rfl
      · show ρ g (O (s l)) = _
        rw [hmul, heq, Fintype.sum_sum_type]
        simp [f]

end
end AbsoluteGrothendieck.W72.Sex
