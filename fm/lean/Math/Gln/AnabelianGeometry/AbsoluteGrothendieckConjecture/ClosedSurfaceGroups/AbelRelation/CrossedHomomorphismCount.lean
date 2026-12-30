import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.IsotypicProjection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.StableSubspaceBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.StableSubspaceFixedVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.CharacterKernel

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.AbelRelation₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights Module
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coeff_eq_zero_of_weight_zero_sum (hp : 3 ≤ p) {X ι : Type} [Fintype ι] (a : padicInertiaSubgroup p → X → X) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (x : ι → X → ℂ_[p]) (k : ι → ℤ) (hx : ∀ i, WtA p a H (k i) (x i))
    (hli : LinearIndependent ℂ_[p] x) (c : ι → ℂ_[p]) (hφ : WtA p a H 0 (∑ i, c i • x i)) (i : ι)
    (hi : k i ≠ 0) : c i = 0 := by
  refine TransportRankOne.TorsionPointFibre₂.tate_eq_zero_of_weight_ne_zero p hp hH (neg_ne_zero.2 hi) fun σ hσ => ?_
  have h1 := WeightLinearAlgebra.twisted_action_sum_weightVectors p a H x k hx σ hσ c
  have h2 : (fun y => σ⁻¹ • (∑ i, c i • x i) (a σ y)) = ∑ i, c i • x i := funext fun y => by
    rw [hφ σ hσ, CleanQuotientHodgeTate.cl_chi_zero, one_mul, WeightLinearAlgebra.inertia_inv_smul_smul₂]
  have h3 := congrArg (σ • ·) (Fintype.linearIndependent_iffₛ.1 hli _ _ (h1.symm.trans h2) i)
  simp only [CleanQuotientHodgeTate.cl_smul_mul, CleanQuotientHodgeTate.cl_smul_inv_smul, WeightLinearAlgebra.smul_cyclotomicCharPow] at h3
  rw [← h3, mul_left_comm, chiPow_add, neg_add_cancel, chiPow_zero, mul_one]

variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

theorem card_weight_zero_crossedHom_eq (hG : GalHypS p H0 F ρ) {s : ℤ → ℕ} (hU : SenWeightsSurfaceGroups.Unif p ρ s) {V : Subgroup F}
    (hV : IsOpen (V : Set F)) {ψ : V →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p V ψ) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0) {ι : Type} [Fintype ι]
    (Φ : ι → V → ℂ_[p]) (hZ : ∀ l, Φ l ∈ crossedHomSubmodule p V ψ) (hli : LinearIndependent ℂ_[p] Φ)
    (hw : ∀ l, WtA p (acW p ρ V) H 0 (Φ l))
    (hB : (fun v => (ψ v : ℂ_[p]) - 1) ∈ Submodule.span ℂ_[p] (Set.range Φ))
    (hsp : ∀ φ ∈ crossedHomSubmodule p V ψ, φ ∈ Submodule.span ℂ_[p] (Set.range Φ) ⊔
      Submodule.span ℂ_[p] {f | f ∈ crossedHomSubmodule p V ψ ∧ WtA p (acW p ρ V) H 1 f}) :
    Fintype.card ι = V.index * s 0 + 1 := by
  classical
  set U := characterKerInAmbient V ψ with hU'
  have hUo : IsOpen (U : Set F) := characterKerInAmbient_open hV hψ.1
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hUo
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set M := U.normalCore with hM
  have hMo : IsOpen (M : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen hUo))
  have hMU : M ≤ U := Subgroup.normalCore_le U
  have hMV : M ≤ V := hMU.trans (characterKerInAmbient_le V ψ)
  have hψM : ∀ v : V, (v : F) ∈ M → ψ v = 1 := fun v hv => (characterKerInAmbient_mem V ψ v).1 (hMU hv)
  have hMn : M.Normal := inferInstance
  clear_value M U
  obtain ⟨H', hH', -, hK', -⟩ := hG.2.2.2.2.2 M hMo
  obtain ⟨Th, hTh, -⟩ := AbsoluteGrothendieck.UniformWeights.DemushkinWeights.exists_sen_eigenspace_eq_span_homsOfWeight hG M hMo
  have hcnt := hU V M hV hMo hMn hMV ψ hψM Th hTh 0
  let t : M → V := fun u => ⟨u, hMV u.2⟩
  have hT : Continuous t := Continuous.subtype_mk continuous_subtype_val _
  have hψt : ∀ u : M, ψ (t u) = 1 := fun u => hψM _ u.2
  let Res : crossedHomSubmodule p V ψ →ₗ[ℂ_[p]] ContinuousPadicComplexHoms p M :=
    { toFun := fun φ => ⟨fun u => φ.1 (t u), φ.2.1.comp hT, fun u v => by
        have := φ.2.2 (t u) (t v)
        rwa [hψt, Units.val_one, one_mul] at this⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heig : ∀ (f : crossedHomSubmodule p V ψ) (k : ℤ), WtA p (acW p ρ V) H k f.1 → Th (Res f) = (k : ℂ_[p]) • Res f :=
    fun f k hf => hTh (H ⊓ H') k _ (hH.inter hH') (fun σ hσ => hH0 hσ.1) (fun σ hσ => hK' σ hσ.2)
      ⟨(Res f).2, fun σ hσ u hu => by
        have := hf σ hσ.1 (t u)
        rwa [CleanQuotientHodgeTate.restrictedAction_eq_of_mem p ρ σ.2 (t u) (hMV hu)] at this⟩
  have hres := crossedHom_restriction_iso_psiPart p F V M hMV hV hMo (fun v _ u hu => hMn.conj_mem u hu v) ψ hψ (fun u => hψM _ u.2)
  let L := Fintype.linearCombination ℂ_[p] Φ
  have hL : ∀ c, L c ∈ crossedHomSubmodule p V ψ := fun c => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hZ l)
  let R := Res.comp (L.codRestrict _ hL)
  have hR0 : ∀ c, Th (R c) = 0 := fun c => by
    have : L.codRestrict _ hL c = ∑ l, c l • (⟨Φ l, hZ l⟩ : crossedHomSubmodule p V ψ) :=
      Subtype.ext (by simp [L, Fintype.linearCombination_apply])
    simp only [R, LinearMap.comp_apply, this, map_sum, map_smul, heig ⟨_, hZ _⟩ 0 (hw _)]
    simp
  have hran : LinearMap.range R = End.eigenspace Th ((0 : ℤ) : ℂ_[p]) ⊓ Iso p M V ψ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      refine ⟨End.mem_eigenspace_iff.2 (by rw [hR0]; simp), fun v x y hxy => ?_⟩
      show L c (t y) = (ψ v : ℂ_[p]) * L c (t x)
      rw [show t y = v * t x * v⁻¹ from Subtype.ext hxy]
      exact crossedHom_conj_of_char_eq_one₃ (hL c) v (t x) (hψt x)
    · rintro θ ⟨h1, h2⟩
      obtain ⟨φ, hφ, hφθ⟩ := hres.2 (θ : M → ℂ_[p]) θ.2 (fun v u => h2 v u _ rfl)
      obtain ⟨φ0, h0, φ1, h3, rfl⟩ := Submodule.mem_sup.1 (hsp φ hφ)
      obtain ⟨c, rfl⟩ : φ0 ∈ LinearMap.range L := by rwa [Fintype.range_linearCombination]
      have h4 : ∃ h : φ1 ∈ crossedHomSubmodule p V ψ, Th (Res ⟨φ1, h⟩) = Res ⟨φ1, h⟩ := by
        clear hφ hφθ
        induction h3 using Submodule.span_induction with
        | mem f hf => exact ⟨hf.1, by simpa using heig ⟨f, hf.1⟩ 1 hf.2⟩
        | zero => exact ⟨zero_mem _, (congrArg Th (map_zero Res)).trans ((map_zero Th).trans (map_zero Res).symm)⟩
        | add f g _ _ hf hg =>
          obtain ⟨a, ha⟩ := hf
          obtain ⟨b, hb⟩ := hg
          exact ⟨add_mem a b, by
            rw [show (⟨f + g, add_mem a b⟩ : crossedHomSubmodule p V ψ) = ⟨f, a⟩ + ⟨g, b⟩ from rfl, map_add, map_add, ha, hb]⟩
        | smul r f _ hf =>
          obtain ⟨a, ha⟩ := hf
          exact ⟨Submodule.smul_mem _ r a, by
            rw [show (⟨r • f, Submodule.smul_mem _ r a⟩ : crossedHomSubmodule p V ψ) = r • ⟨f, a⟩ from rfl, map_smul, map_smul, ha]⟩
      obtain ⟨h4, h5⟩ := h4
      have h6 : θ = R c + Res ⟨φ1, h4⟩ := Subtype.ext (funext fun u => (hφθ u).symm)
      have h7 := End.mem_eigenspace_iff.1 h1
      rw [Int.cast_zero, zero_smul, h6, map_add, hR0, h5, zero_add] at h7
      exact ⟨c, by rw [h6, h7, add_zero]⟩
  have hker : LinearMap.ker R = (coboundarySubmodule p V ψ).comap L := by
    ext c
    rw [LinearMap.mem_ker, Submodule.mem_comap, ← hres.1 _ (hL c)]
    exact ⟨fun h u => congrFun (congrArg Subtype.val h) u, fun h => Subtype.ext (funext h)⟩
  have hk : finrank ℂ_[p] (LinearMap.ker R) = finrank ℂ_[p] (coboundarySubmodule p V ψ) := by
    rw [hker, (Submodule.equivMapOfInjective L hli.fintypeLinearCombination_injective _).finrank_eq,
      Submodule.map_comap_eq_self]
    rw [Fintype.range_linearCombination]
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hB)
  have h9 := LinearMap.finrank_range_add_finrank_ker R
  rw [hran, hcnt, hk, finrank_fintype_fun_eq_card] at h9
  rw [← h9, coboundarySubmodule]
  by_cases h1 : ψ = 1
  · have : (fun v => (ψ v : ℂ_[p]) - 1) = 0 := funext fun v => by simp [h1]
    rw [if_pos h1, this, Submodule.span_zero_singleton, finrank_bot]
    simp
  · rw [if_neg h1, finrank_span_singleton (v := fun v => (ψ v : ℂ_[p]) - 1) fun h =>
      h1 (MonoidHom.ext fun v => Units.ext (sub_eq_zero.1 (congrFun h v)))]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.AbelRelation₂
