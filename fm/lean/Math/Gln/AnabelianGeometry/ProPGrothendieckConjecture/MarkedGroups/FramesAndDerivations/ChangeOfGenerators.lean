import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.ThreeFrames
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.Assembly.FirstReduction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck Filter Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {g : ℕ}
def generatorChangeEquiv (e : HandleIndex g ≃ X.I) : HandleFreeAlgebra p g ≃ₐ[ℚ_[p]] GeneratorFreeAlgebra₂ X :=
  .ofAlgHom (FreeAlgebra.lift ℚ_[p] (FreeAlgebra.ι ℚ_[p] ∘ e)) (FreeAlgebra.lift ℚ_[p] (ia ∘ e.symm)) (by ext; simp) (by ext; simp)
theorem generatorChangeEquiv_generator (e : HandleIndex g ≃ X.I) (i) : generatorChangeEquiv e (ia i) = FreeAlgebra.ι ℚ_[p] (e i) := FreeAlgebra.lift_ι_apply ..
theorem map_iterate_lie₂ {A B F : Type} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B] (φ : F) (a b : A) (m : ℕ) : φ ((fun t => ⁅a, t⁆)^[m] b) = (fun t => ⁅φ a, t⁆)^[m] (φ b) :=
  Function.Semiconj.iterate_right (fun t => by simp [Ring.lie_def]) m b
theorem l1_D (L : M1 X g) {m} {δ : X.I → GeneratorFreeAlgebra₂ X} (h : IsHomogeneousLeadingTerm₂ m δ) : (generatorChangeEquiv L.e).symm ∘ δ ∘ L.e ∈ L.D m := by
  change IsHomogeneousLeadingTerm₂ m (generatorChangeEquiv L.e ∘ _ ∘ _)
  convert h
  ext i; simp
theorem l1_sk (L : M1 X g) (a : ∀ A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p], ∀ δ : X.I → GeneratorFreeAlgebra₂ X, (∀ i, δ (L.e i) = ∑ k, A i k • (FreeAlgebra.ι ℚ_[p] ∘ L.e) k) → IsHomogeneousLeadingTerm₂ 0 δ)
    (b : ∀ m (δ : X.I → GeneratorFreeAlgebra₂ X), IsHomogeneousLeadingTerm₂ m δ → mu (δ ∘ L.e) (FreeAlgebra.ι ℚ_[p] ∘ L.e) + mu (FreeAlgebra.ι ℚ_[p] ∘ L.e) (δ ∘ L.e) = 0) :
    (∀ A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p], (fun i => ∑ j, A i j • ia j) ∈ L.D 0) ∧ ∀ m, ∀ δ ∈ L.D m, mu δ ia + mu ia δ = 0 :=
  ⟨fun A h => a A h _ fun i => by simp [-Fintype.sum_sum_type], fun m δ h => (generatorChangeEquiv L.e).injective (by simpa [mu, generatorChangeEquiv] using b m _ h)⟩
theorem l1_holds : L1 := by
  intro p _ X g L
  obtain h | h := le_or_gt 2 g
  · obtain ⟨M, e, go⟩ := l1_mk L h
    obtain rfl : M.C.g = g := congrArg Sigma.fst e
    replace e : M.e = L.e := eq_of_heq (Sigma.mk.inj e).2
    obtain ⟨eu, sp, -, -, mu, -⟩ := onePuncture_loopLeadingTerm_holds p X M
    obtain ⟨m, m1, m2, o, η, η0, n⟩ := onePuncture_weightFiltration_holds p X M
    unfold OnePunctureFrame.ι at sp mu n
    rw [e] at sp mu n
    refine ⟨.inl ⟨h, m, m1, m2, o, η, η0, fun S s t y hy l l1 A a b => ?_⟩, eu, (l1_sk L sp mu).1, (l1_sk L sp mu).2, go⟩
    obtain ⟨δ, d1, d2, d3⟩ := n S s t (generatorChangeEquiv L.e ∘ y) (fun i => by simp [hy, generatorChangeEquiv_generator, -Fintype.sum_sum_type]) l l1 A a b
    exact ⟨_, l1_D L d1, fun i k => (generatorChangeEquiv L.e).injective (by simpa [map_iterate_lie₂, -Fintype.sum_sum_type] using d2 i k), fun φ i => d3 (φ.comp (generatorChangeEquiv L.e).symm) _⟩
  obtain rfl : g = 1 := by
    have := Fintype.one_lt_card (α := X.I)
    rw [← Fintype.card_congr L.e, Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨B, i, f, φ, cf, cφ, fu, go⟩ := l1_B X
  let M : E.OnePunctureMarking X :=
    { B := B, e := L.e, u := L.u, i := i, f := f, φ := φ, con := ⟨L.lop.1, cf, cφ⟩, lop := L.lop.2, cen := L.cen, auxiliaryFullCondition := fu
      op := L.op.imp fun N hN v w x y => by
        obtain ⟨_, ⟨s, m, rfl⟩, t⟩ := hN v w (fun l a m b => x l m a.1 b.1) fun l a => y l a.1
        exact ⟨_, ⟨s, m, rfl⟩, fun l c => t l ⟨c, fun _ => map_one _⟩⟩ }
  obtain ⟨eu, sp, -, -, mu, -⟩ := E.leadingTermCalculus_holds p X M
  obtain ⟨η, η0, sm⟩ := E.symplecticMovesLeadingTerms_holds p X M
  refine ⟨.inr ⟨rfl, 0, η, η0, Set.Infinite.mono ?_ (E.genusOne_n1_holds p X M)⟩, eu, (l1_sk L sp mu).1, (l1_sk L sp mu).2, go _ (E.genusOne_go_holds p X M)⟩
  intro m ⟨m2, δ, d1, d2, d3⟩
  refine ⟨m2, fun S s t y hy => ?_⟩
  let T : GeneratorFreeAlgebra₂ X →ₐ[ℚ_[p]] GeneratorFreeAlgebra₂ X := FreeAlgebra.lift ℚ_[p] fun j => ∑ k, S (L.e.symm j) k • M.ι k
  have a (i) : ∑ k, S i k • (fun j => ∑ l, S⁻¹ (L.e.symm j) l • T (δ (L.e l))) (L.e k) = T (δ (L.e i)) := by
    simp only [Equiv.symm_apply_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← mul_apply, mul_nonsing_inv S (SymplecticGroup.symplectic_det s)]
    simp [one_apply, -Fintype.sum_sum_type]
  have b (i) : T (M.ι i) = generatorChangeEquiv L.e (y i) := by simp [T, M, hy, generatorChangeEquiv_generator, -Fintype.sum_sum_type]
  refine ⟨_, l1_D L (sm S s t m δ (fun j => ∑ l, S⁻¹ (L.e.symm j) l • T (δ (L.e l))) d1 a), (generatorChangeEquiv L.e).injective ?_, fun φ i => ?_⟩
  · rw [map_iterate_lie₂, ← b, ← b, ← map_iterate_lie₂, ← d2, ← a]
    simp [-Fintype.sum_sum_type]
  · have := d3 ((φ.comp (generatorChangeEquiv L.e).symm).comp T)
    simp at this
    simp [this, -Fintype.sum_sum_type]
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
