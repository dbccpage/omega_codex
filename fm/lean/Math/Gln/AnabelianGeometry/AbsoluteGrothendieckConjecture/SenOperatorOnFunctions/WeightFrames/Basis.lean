import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightFrames.AlgebraicIndependence
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem frame_hom_det (hM : MagnusExpansion p) (V : Subgroup F) (hV : IsOpen (V : Set F)) {R : ℕ}
    (b : Fin R → (⊤ : Subgroup V)) (hP : ProP p V) (hb : IsFreeProPBasis p ⊤ R b) (φ : V → ℂ_[p])
    (hφ : isContinuousHomToCp p V φ) (h0 : ∀ r, φ (b r : V) = 0) : φ = 0 := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  have hK := (hM V R b hP hb).1 {v | φ v = 0} (isClosed_eq hφ.1 continuous_const)
    (frame_hom_one p hφ) (fun v hv r => by
      simp only [Set.mem_ofPred_eq] at hv ⊢; rw [hφ.2, hv, h0, add_zero])
  funext v
  have : v ∈ {v : V | φ v = 0} := by rw [hK]; trivial
  exact this

theorem frame_basis (hM : MagnusExpansion p) (hC : Ctx p ρ) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (R : ℕ) (x : Fin R → V → ℂ_[p]) (w : Fin R → ℕ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V ∧
      (∀ i, w i ≤ 1 ∧ isCyclotomicEigenHom p ρ V H (w i : ℤ) (x i)) ∧
      (∀ φ, isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p] (Set.range x)) ∧
      LinearIndependent ℂ_[p] x := by
  obtain ⟨H, hHo, hH0, hK, hG⟩ := hC.1.2.2.2.2.2 V hV
  obtain ⟨hP, R0, b, μ, hb, -⟩ := hC.2.2 V hV
  set S : Set (V → ℂ_[p]) := {φ | ∃ k : ℤ, isCyclotomicEigenHom p ρ V H k φ}
  obtain ⟨B, hBS, hBsp, hBli⟩ := exists_linearIndependent ℂ_[p] S
  let E : (V → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R0 → ℂ_[p]) := LinearMap.pi fun r => LinearMap.proj (b r : V)
  have hSh : Submodule.span ℂ_[p] (Set.range ((↑) : B → V → ℂ_[p])) ≤ frame_homs p V := by
    rw [Submodule.span_le, Subtype.range_coe]
    intro φ hφ; obtain ⟨k, hk⟩ := hBS hφ; exact hk.1
  have hEli : LinearIndependent ℂ_[p] (E ∘ ((↑) : B → V → ℂ_[p])) := by
    refine hBli.map ?_
    rw [Submodule.disjoint_def]
    intro φ hφ hφk
    exact frame_hom_det p hM V hV b hP hb φ (hSh hφ) fun r => congrFun hφk r
  have : Finite B := hEli.finite_of_isNoetherian
  have : Fintype B := Fintype.ofFinite B
  let e := Fintype.equivFin B
  let x : Fin (Fintype.card B) → V → ℂ_[p] := fun i => (e.symm i : V → ℂ_[p])
  have hxS : ∀ i, x i ∈ S := fun i => hBS (e.symm i).2
  have hxli : LinearIndependent ℂ_[p] x := hBli.comp e.symm e.symm.injective
  classical
  refine ⟨H, Fintype.card B, x, fun i => if isCyclotomicEigenHom p ρ V H 0 (x i) then 0 else 1, hHo, hH0, hK,
    fun i => ?_, fun φ hφ => ?_, hxli⟩
  · by_cases h0 : isCyclotomicEigenHom p ρ V H 0 (x i)
    · simp only [h0, if_true]; exact ⟨Nat.zero_le 1, by simpa using h0⟩
    · simp only [h0, if_false]
      refine ⟨le_rfl, ?_⟩
      obtain ⟨k, hk⟩ := hxS i
      rcases hC.2.1 V H k (x i) hV hHo hH0 (hxli.ne_zero i) hk with rfl | rfl
      · exact absurd hk h0
      · simpa using hk
  · have hr : Set.range x = B := by
      ext φ; constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hφB; exact ⟨e ⟨φ, hφB⟩, by simp [x]⟩
    rw [hr, hBsp]
    obtain ⟨n, c, ψ, k, hψ, rfl⟩ := hG φ hφ
    have : (fun u => ∑ i, c i * ψ i u) = ∑ i, c i • ψ i := by
      funext u; simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k i, hψ i⟩)
end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
