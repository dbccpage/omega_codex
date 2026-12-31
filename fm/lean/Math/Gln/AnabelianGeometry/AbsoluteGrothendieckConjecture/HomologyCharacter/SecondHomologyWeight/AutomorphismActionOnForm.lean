import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.SecondHomologyWeight
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem exists_form_comp_aut_eq_mul {V : Subgroup F} {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b) (T : MulAut F)
    (hK : ∀ u : V, T (u : F) ∈ V) : ∃ z : ℤ_[p], ∀ l l' : F → ℤ_[p], IsHom p V l → IsHom p V l' →
      om p a b (fun x : F => l (T x)) (fun x : F => l' (T x)) = z * om p a b l l' := by
  let ψ : V →* V :=
    { toFun := fun x => ⟨T x, hK x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
  have hrel : (List.ofFn fun i => ψ (a i) * ψ (b i) * (ψ (a i))⁻¹ * (ψ (b i))⁻¹).prod = 1 := by
    have h0 := congrArg ψ hS.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at h0
    simpa [Function.comp_def] using h0
  obtain ⟨z, hz⟩ := surfaceForm_proportional p F V g g a b (fun i => ψ (a i)) (fun i => ψ (b i)) hS hrel
  exact ⟨z, fun l l' hl hl' => hz l l' hl hl'⟩

theorem wt_by {g : ℕ} {A B : Fin g → (⊤ : Subgroup F)} (hS : SurfSys p ⊤ g A B) (T : MulAut F) :
    ∃ z : ℤ_[p], ActsOnSecondHomologyBy p A B T z := exists_form_comp_aut_eq_mul p hS T (fun _ => Subgroup.mem_top _)

theorem wt_by_uniq {g : ℕ} {A B : Fin g → (⊤ : Subgroup F)} (hS : SurfSys p ⊤ g A B) {T : MulAut F}
    {z z' : ℤ_[p]} (h : ActsOnSecondHomologyBy p A B T z) (h' : ActsOnSecondHomologyBy p A B T z') : z = z' := by
  obtain ⟨l0, m0, hl0, hm0, h1⟩ := h2_dual_pair p hS
  have e := (h l0 m0 hl0 hm0).symm.trans (h' l0 m0 hl0 hm0)
  rwa [h1, mul_one, mul_one] at e

theorem wt_sys (hP : ProP p F) {g : ℕ} {A B : Fin g → (⊤ : Subgroup F)} (hS : SurfSys p ⊤ g A B)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ (g1 : ℕ) (a b : Fin g1 → V), SurfSys p V g1 a b ∧ ∀ (T : MulAut F) (z : ℤ_[p]), Continuous T →
      (∀ u : V, T (u : F) ∈ V) → ActsOnSecondHomologyBy p A B T z → ∀ l l' : F → ℤ_[p], IsHom p V l → IsHom p V l' →
      om p a b (fun x : F => l (T x)) (fun x : F => l' (T x)) = z * om p a b l l' := by
  obtain ⟨g1, a, b, hS1, y, hy, hom⟩ :=
    h2_good_all p (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (p := p)) (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.surfaceIndexPStep_holds p) hP hS V hV
  refine ⟨g1, a, b, hS1, fun T z hc hK hT l l' hl hl' => ?_⟩
  obtain ⟨z1, hz⟩ := exists_form_comp_aut_eq_mul p hS1 T hK
  obtain ⟨l0, m0, hl0, hm0, h1⟩ := h2_dual_pair p hS
  have e1 := hz l0 m0 (h2_hom_restrict p hl0) (h2_hom_restrict p hm0)
  rw [hom _ _ (h2_hom_comp p hc hl0) (h2_hom_comp p hc hm0), hT l0 m0 hl0 hm0,
    hom l0 m0 hl0 hm0, h1] at e1
  have hz0 : z1 = z := by
    apply mul_left_cancel₀ hy
    linear_combination -e1
  rw [hz l l' hl hl', hz0]

theorem wt_step {W : Subgroup F} (hW : IsOpen (W : Set F)) {g : ℕ} {a b : Fin g → W}
    (hS : SurfSys p W g a b) (T0 : MulAut F) (hkeep : ∀ u : W, T0 (u : F) ∈ W) (z : ℤ_[p])
    (hrel : ∀ l l' : F → ℤ_[p], IsHom p W l → IsHom p W l' →
      om p a b (fun x : F => l (T0 x)) (fun x : F => l' (T0 x)) = z * om p a b l l')
    (σ : padicInertiaSubgroup p) {k k' : ℤ} {ψ ψ' : W → ℂ_[p]} (hψ : isContinuousHomToCp p W ψ) (hψ' : isContinuousHomToCp p W ψ')
    (h1 : ∀ u : W, ψ ⟨T0 (u : F), hkeep u⟩ = cyclotomicCharPow p σ k * σ • ψ u)
    (h2 : ∀ u : W, ψ' ⟨T0 (u : F), hkeep u⟩ = cyclotomicCharPow p σ k' * σ • ψ' u) :
    σ • intersectionFormCp p a b ψ ψ' =
      (rankOneBaseCp p).ι (((inertiaCyclotomicChar p σ ^ (-(k + k')) : ℤ_[p]ˣ) : ℤ_[p]) * z) * intersectionFormCp p a b ψ ψ' := by
  classical
  obtain ⟨π, hπ, hπe⟩ := u0_h2_dual p hS
  set T : (W → ℂ_[p]) → W → ℂ_[p] := fun f u => f ⟨T0 (u : F), hkeep u⟩ with hT
  have hTotalTermRep : ∀ (f : W → ℂ_[p]), isContinuousHomToCp p W f → ∀ u, T f u =
      ∑ j, f (Sum.elim a b j) * (rankOneBaseCp p).ι (π j (T0 (u : F))) := fun f hf u =>
    u0_h2_span p hW hS hπ hπe hf _
  have E1 : intersectionFormCp p a b (T ψ) (T ψ') = (rankOneBaseCp p).ι z * intersectionFormCp p a b ψ ψ' := by
    rw [intersectionFormCp_sum_left p a b (T ψ) (T ψ') _ _ (hTotalTermRep ψ hψ),
      intersectionFormCp_sum_left p a b ψ ψ' _ _ (u0_h2_span p hW hS hπ hπe hψ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intersectionFormCp_sum_right p a b _ (T ψ') _ _ (hTotalTermRep ψ' hψ'),
      intersectionFormCp_sum_right p a b _ ψ' _ _ (u0_h2_span p hW hS hπ hπe hψ'), Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hio : intersectionFormCp p a b (fun u => (rankOneBaseCp p).ι (π j (T0 (u : F))))
        (fun u => (rankOneBaseCp p).ι (π m (T0 (u : F)))) =
        (rankOneBaseCp p).ι (om p a b (fun x => π j (T0 x)) (fun x => π m (T0 x))) :=
      intersectionFormCp_coe p a b (fun x => π j (T0 x)) (fun x => π m (T0 x))
    rw [hio, intersectionFormCp_coe, hrel _ _ (hπ j) (hπ m), map_mul]
    ring
  have E2 : intersectionFormCp p a b (T ψ) (T ψ') =
      cyclotomicCharPow p σ k * cyclotomicCharPow p σ k' * σ • intersectionFormCp p a b ψ ψ' := by
    have hs : ∀ x : ℂ_[p], σ • x = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ x :=
      fun x => rfl
    unfold intersectionFormCp
    rw [hs, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hT, h1, h2, hs, map_sub, map_mul]
    ring
  have h := E2.symm.trans E1
  rw [chiPow_add] at h
  have h3 := congrArg (fun x => cyclotomicCharPow p σ (-(k + k')) * x) h
  simp only [← mul_assoc, chiPow_add, neg_add_cancel, chiPow_zero, one_mul] at h3
  rw [h3, map_mul]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.SecondHomologyWeight
