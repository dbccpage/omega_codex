import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FixedWeightOneVectors.AbelianisationCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightBasis

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_points_norm_le_of_linearIndependent₂ {T : Type} (Q : T → Prop) (φ : Fin 4 → T → ℂ_[p])
    (h : ∀ r : Fin 4 → ℂ_[p], (∀ u, Q u → ∑ i, r i * φ i u = 0) → r = 0) :
    ∃ (n : Fin 4 → T) (D : ℝ), 0 < D ∧ (∀ b, Q (n b)) ∧
      ∀ t : Fin 4 → ℂ_[p], ‖t‖ ≤ D * ‖fun i => ∑ b, t b * φ i (n b)‖ := by
  classical
  let s : Set (Fin 4 → ℂ_[p]) := {w | ∃ u, Q u ∧ w = fun i => φ i u}
  have top : Submodule.span ℂ_[p] s = ⊤ := by
    by_contra hne
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have e : ∀ w : Fin 4 → ℂ_[p], f w = ∑ i, f (Pi.single i 1) * w i := fun w => by
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    have := h (fun i => f (Pi.single i 1)) fun u hu =>
      (e _).symm.trans (hf (Submodule.subset_span ⟨u, hu, rfl⟩))
    refine f0 (LinearMap.ext fun w => ?_)
    rw [e]
    exact Finset.sum_eq_zero fun i _ => by rw [congrFun this i]; simp
  have ex := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p] s
  have r3 : Module.finrank ℂ_[p] (Submodule.span ℂ_[p] s) = 4 := by rw [top]; simp
  rw [r3] at ex
  obtain ⟨w, hw, -, li⟩ := ex
  choose n hn hwn using hw
  obtain ⟨K, hK, hA⟩ := (Fintype.linearCombination ℂ_[p] w).exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 fun t ht => funext (Fintype.linearIndependent_iff.1 li t ht))
  refine ⟨n, K, hK, hn, fun t => ?_⟩
  have := hA.le_mul_norm (map_zero _) t
  refine this.trans_eq (congrArg (fun x : Fin 4 → ℂ_[p] => (K : ℝ) * ‖x‖) (funext fun i => ?_))
  simp [Fintype.linearCombination_apply, hwn]


variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)

theorem exists_weight_eigenbasis_hom (hF : ProP p F) (hS : Surf p (⊤ : Subgroup F))
    (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ) (hW : OnlyWeightsZeroOne p ρ) {V : Subgroup F} (hV : IsOpen (V : Set F)) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (m : ℕ) (x : Fin m → V → ℂ_[p]) (w : Fin m → ℤ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V ∧
      (∀ i, (w i = 0 ∨ w i = 1) ∧ isCyclotomicEigenHom p ρ V H (w i) (x i)) ∧
      (∀ φ, isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p] (Set.range x)) ∧
      LinearIndependent ℂ_[p] x := by
  obtain ⟨H, hHo, hH0, hK, hG⟩ := hG1 V hV
  obtain ⟨R, b, π, -, hb⟩ := Hi.hc_rep hF hS hV
  set S : Set (V → ℂ_[p]) := {φ | ∃ k : ℤ, isCyclotomicEigenHom p ρ V H k φ}
  obtain ⟨B, hBS, hBsp, hBli⟩ := exists_linearIndependent ℂ_[p] S
  let E : (V → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → ℂ_[p]) := LinearMap.pi fun r => LinearMap.proj (b r)
  have hSh : Submodule.span ℂ_[p] (Set.range ((↑) : B → V → ℂ_[p])) ≤ cl_homs p V := by
    rw [Submodule.span_le, Subtype.range_coe]
    intro φ hφ; obtain ⟨k, hk⟩ := hBS hφ; exact hk.1
  have hEli : LinearIndependent ℂ_[p] (E ∘ ((↑) : B → V → ℂ_[p])) := by
    refine hBli.map ?_
    rw [Submodule.disjoint_def]
    intro φ hφ hφk
    have hφh : isContinuousHomToCp p V φ := hSh hφ
    funext v
    rw [hb φ hφh v, Pi.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    have : φ (b r) = 0 := congrFun hφk r
    rw [this, mul_zero]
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
    · simp [h0]
    · simp only [h0, if_false]
      refine ⟨by norm_num, ?_⟩
      obtain ⟨k, hk⟩ := hxS i
      rcases hW V H k (x i) hV hHo hH0 (hxli.ne_zero i) hk with rfl | rfl
      · exact absurd hk h0
      · exact hk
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
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
