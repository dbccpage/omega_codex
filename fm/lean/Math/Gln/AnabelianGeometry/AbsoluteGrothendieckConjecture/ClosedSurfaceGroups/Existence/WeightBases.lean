import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Existence.PreimagePassage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.AbelianizationFactoring

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ey
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.L0 (form chi GaussField₂ eps)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate Matrix
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

omit [IsTopologicalGroup F] [CompactSpace F] in
theorem exists_weight_basis_homs (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ) (hW : OnlyWeightsZeroOne p ρ) {V : Subgroup F} (hV : IsOpen (V : Set F)) {R : ℕ}
    {b : Fin R → V} (hb : ∀ φ, isContinuousHomToCp p V φ → (∀ r, φ (b r) = 0) → φ = 0) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (m : ℕ) (x : Fin m → V → ℂ_[p]) (w : Fin m → ℤ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V ∧
      (∀ i, (w i = 0 ∨ w i = 1) ∧ isCyclotomicEigenHom p ρ V H (w i) (x i)) ∧
      (∀ φ, isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p] (Set.range x)) ∧
      LinearIndependent ℂ_[p] x := by
  obtain ⟨H, hHo, hH0, hK, hG⟩ := hG1 V hV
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
    exact hb φ hφh fun r => congrFun hφk r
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

theorem exists_matrix_mulVec_ab {V : Subgroup F} (hV : IsOpen (V : Set F)) {h h' : ℕ} {ab : F → Fin h → ℤ_[p]}
    {a : F → Fin h' → ℤ_[p]} (hab : ∀ i, IsHom p V fun y => ab y i) (hon : ∀ x, ∃ v ∈ V, ab v = x)
    (ha : ∀ i, IsHom p V fun y => a y i) (hker : ∀ v ∈ V, ab v = 0 → a v = 0) :
    ∃ A : Matrix (Fin h') (Fin h) ℤ_[p], ∀ v ∈ V, a v = A *ᵥ ab v := by
  have hφ : ∀ i, isContinuousHomToCp p V fun v : V => (rankOneBaseCp p).ι (a (v : F) i) := fun i =>
    ⟨(rankOneBaseCp p).ι_cont.comp ((ha i).1.comp_continuous continuous_subtype_val fun v => v.2), fun u w => by
      have h := (ha i).2 u u.2 w w.2
      simp only at h
      show (rankOneBaseCp p).ι (a ((u : F) * w) i) = _
      rw [h, map_add]⟩
  choose l hl using fun i => AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction.ht_factor hV hab hon (hφ i) fun v hv => by
    simp only [hker v v.2 hv, Pi.zero_apply, map_zero]
  choose s hs hsab using fun k : Fin h => hon (Pi.single k 1)
  have hlk : ∀ i k, (rankOneBaseCp p).ι (a (s k) i) = l i k := fun i k => by
    rw [hl i ⟨s k, hs k⟩, Finset.sum_eq_single k
      (fun k' _ hk' => by simp [hsab k, Pi.single_eq_of_ne hk']) (by simp)]
    simp [hsab k]
  refine ⟨fun i k => a (s k) i, fun v hv => ?_⟩
  funext i
  refine sub_eq_zero.mp (cl_iota_inj p ?_)
  rw [map_sub, sub_eq_zero, hl i ⟨v, hv⟩]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hlk]

theorem exists_action_of_full (hp : p ≠ 2) (hT : TateTwistNoInvariants p) (hAct : isJointlyContinuousAction p H0 F ρ) (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ) (hW : OnlyWeightsZeroOne p ρ)
    {V : Subgroup F} (hV : IsOpen (V : Set F)) {R : ℕ} {b : Fin R → V}
    (hb : ∀ φ, isContinuousHomToCp p V φ → (∀ r, φ (b r) = 0) → φ = 0) {h : ℕ} {ab : F → Fin h → ℤ_[p]}
    (hab : ∀ i, IsHom p V fun y => ab y i) (hon : ∀ x, ∃ v ∈ V, ab v = x) (hF : Full p ρ V ab) :
    ∃ act : OpenInertiaAction p h, Pair p ρ V act ab ∧ spannedByWeightsZeroOne p ρ V act.G := by
  obtain ⟨H, m, x, w, hHo, hH0, hK, hx, hsp, hli⟩ := exists_weight_basis_homs ρ hG1 hW hV hb
  have hM : ∀ σ : padicInertiaSubgroup p, ∃ A : Matrix (Fin h) (Fin h) ℤ_[p], ∀ hσ : σ ∈ H, ∀ v ∈ V,
      ab (ρ ⟨σ, hH0 hσ⟩ v) = A *ᵥ ab v := by
    intro σ
    by_cases hσ : σ ∈ H
    swap
    · exact ⟨1, fun h => absurd h hσ⟩
    have hk := fun v hv => (hK ⟨σ, hH0 hσ⟩ hσ v).2 hv
    have hc : Continuous fun v => ρ ⟨σ, hH0 hσ⟩ v := hAct.comp (continuous_const.prodMk continuous_id)
    obtain ⟨A, hA⟩ := exists_matrix_mulVec_ab hV (a := fun v => ab (ρ ⟨σ, hH0 hσ⟩ v)) hab hon
      (fun i => ⟨(hab i).1.comp hc.continuousOn hk, fun u hu v hv => by
        simp only [map_mul]; exact (hab i).2 _ (hk u hu) _ (hk v hv)⟩) (fun v hv h0 => by
      refine (hF ⟨_, hk v hv⟩).2 fun φ hφ => ?_
      obtain ⟨c, hc0, rfl⟩ := weight_one_hom_eq_sum_basis p ρ hT hp hHo hH0 hK hx hsp hli φ hφ
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases (hx i).1 with hw | hw
      · simp [hc0 i hw]
      · have h1 := (hF ⟨v, hv⟩).1 h0 (x i) ⟨H, hHo, hH0, hw ▸ (hx i).2⟩
        rw [Pi.smul_apply, (hx i).2.2 ⟨σ, hH0 hσ⟩ hσ ⟨v, hv⟩ (hk v hv), h1, cl_smul_zero, mul_zero, smul_zero])
    exact ⟨A, fun _ => hA⟩
  choose M hM using hM
  have h1 : M 1 = 1 := Matrix.ext_of_mulVec_single fun i => by
    obtain ⟨v, hv, e⟩ := hon (Pi.single i 1)
    rw [← e, ← hM 1 H.one_mem v hv, Matrix.one_mulVec]
    exact congrArg ab (by rw [show (⟨1, hH0 H.one_mem⟩ : H0) = 1 from rfl, map_one, MulAut.one_apply])
  have hmul : ∀ σ ∈ H, ∀ τ ∈ H, M (σ * τ) = M σ * M τ := fun σ hσ τ hτ =>
    Matrix.ext_of_mulVec_single fun i => by
      obtain ⟨v, hv, e⟩ := hon (Pi.single i 1)
      rw [← e, ← hM _ (H.mul_mem hσ hτ) v hv, ← Matrix.mulVec_mulVec, ← hM τ hτ v hv,
        ← hM σ hσ _ ((hK ⟨τ, hH0 hτ⟩ hτ v).2 hv), ← MulAut.mul_apply, ← map_mul]
      rfl
  refine ⟨cl_act p H hHo M h1 hmul, ⟨hH0, hK, hab, hon, fun σ hσ v hv i => ?_⟩, fun φ hφ => ?_⟩
  · rw [cl_act_int (G := H) (hG := hHo) (h1 := h1) (hmul := hmul) hσ (ab v) i, ← hM σ hσ v hv]
  · refine Submodule.span_mono ?_ (hsp φ hφ)
    rintro _ ⟨i, rfl⟩
    have hxi := (hx i).2
    rcases (hx i).1 with h0 | h0
    · rw [h0] at hxi; exact Or.inl hxi
    · rw [h0] at hxi; exact Or.inr hxi

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ey
