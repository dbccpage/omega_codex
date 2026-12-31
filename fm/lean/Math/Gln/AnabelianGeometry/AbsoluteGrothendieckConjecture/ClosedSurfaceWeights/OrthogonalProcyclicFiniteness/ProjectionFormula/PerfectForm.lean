import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem exists_dual_homs_surfaceGenerators {W : Subgroup F} {g : ℕ} {a b : Fin g → W} (hS : SurfSys p W g a b) :
    ∃ π : Fin g ⊕ Fin g → F → ℤ_[p], (∀ j, IsHom p W (π j)) ∧
      ∀ j k, π j ((Sum.elim a b k : W) : F) = if k = j then 1 else 0 := by
  classical
  choose π hπ hπe using fun j : Fin g ⊕ Fin g =>
    exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p hS) (fun k => if k = j then (1 : ℤ_[p]) else 0)
  exact ⟨π, hπ, fun j k => hπe j k⟩

theorem padicHom_eq_sum_dual_homs {W : Subgroup F} {g : ℕ} {a b : Fin g → W} (hS : SurfSys p W g a b)
    {π : Fin g ⊕ Fin g → F → ℤ_[p]} (hπ : ∀ j, IsHom p W (π j))
    (hπe : ∀ j k, π j ((Sum.elim a b k : W) : F) = if k = j then 1 else 0)
    {l' : F → ℤ_[p]} (hl' : IsHom p W l') :
    ∀ x ∈ W, l' x = ∑ j, l' ((Sum.elim a b j : W) : F) * π j x := by
  classical
  have hlam : IsHom p W (fun x => ∑ j, l' ((Sum.elim a b j : W) : F) * π j x) :=
    ⟨continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul (hπ j).1), fun x hx z hz => by
      simp only [(hπ _).2 x hx z hz, mul_add, Finset.sum_add_distrib]⟩
  refine isHom_ext_of_isAbelianPPowerBasis p (gen_of_surf p hS) hl' hlam (fun k => ?_)
  simp only [hπe, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem exists_surfaceForm_eq_eval {W : Subgroup F} {g : ℕ} {a b : Fin g → W} (hS : SurfSys p W g a b)
    {y : F} (hy : y ∈ W) :
    ∃ l, IsHom p W l ∧ ∀ l', IsHom p W l' → om p a b l l' = l' y := by
  classical
  obtain ⟨π, hπ, hπe⟩ := exists_dual_homs_surfaceGenerators p hS
  obtain ⟨l, hl, hle⟩ := exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p hS)
    (Sum.elim (fun i => π (.inr i) y) (fun i => -π (.inl i) y))
  refine ⟨l, hl, fun l' hl' => ?_⟩
  rw [padicHom_eq_sum_dual_homs p hS hπ hπe hl' y hy, Fintype.sum_sum_type]
  have ha : ∀ i, l (a i) = π (.inr i) y := fun i => by simpa using hle (.inl i)
  have hb : ∀ i, l (b i) = -π (.inl i) y := fun i => by simpa using hle (.inr i)
  simp only [om, ha, hb, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem eq_zero_of_surfaceForm_eq_zero {U : Subgroup F} {g : ℕ} {a b : Fin g → U} (hS : SurfSys p U g a b)
    {l : F → ℤ_[p]} (hl : IsHom p U l) (h0 : ∀ l', IsHom p U l' → om p a b l l' = 0) :
    ∀ x ∈ U, l x = 0 := by
  classical
  obtain ⟨π, hπ, hπe⟩ := exists_dual_homs_surfaceGenerators p hS
  have hz : IsHom p U (fun _ => (0 : ℤ_[p])) := ⟨continuousOn_const, fun _ _ _ _ => by simp⟩
  refine isHom_ext_of_isAbelianPPowerBasis p (gen_of_surf p hS) hl hz (fun k => ?_)
  have e1 : ∀ i j, π (.inl j) (a i) = if i = j then 1 else 0 := fun i j => by
    simpa using hπe (.inl j) (.inl i)
  have e2 : ∀ i j, π (.inl j) (b i) = 0 := fun i j => by simpa using hπe (.inl j) (.inr i)
  have e3 : ∀ i j, π (.inr j) (a i) = 0 := fun i j => by simpa using hπe (.inr j) (.inl i)
  have e4 : ∀ i j, π (.inr j) (b i) = if i = j then 1 else 0 := fun i j => by
    simpa using hπe (.inr j) (.inr i)
  cases k with
  | inl j =>
    have := h0 _ (hπ (.inr j))
    simp only [om, e3, e4, mul_ite, mul_one, mul_zero, sub_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    simpa using this
  | inr j =>
    have := h0 _ (hπ (.inl j))
    simp only [om, e1, e2, mul_ite, mul_one, mul_zero, zero_sub, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_neg_distrib, neg_eq_zero] at this
    simpa using this
end

theorem existsOrthogonalFamily_holds : ExistsOrthogonalFamily p := by
  intro F _ _ _ _ _ _ _ W _ g a b hS y hy
  exact exists_surfaceForm_eq_eval p hS hy

theorem surfaceFormNondegenerate_holds : surfaceFormNondegenerate p := by
  intro F _ _ _ _ _ _ U g a b hS l hl h0
  exact eq_zero_of_surfaceForm_eq_zero p hS hl h0

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
