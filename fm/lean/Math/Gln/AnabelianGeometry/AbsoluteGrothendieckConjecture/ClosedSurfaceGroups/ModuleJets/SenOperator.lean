import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.GeneralisedEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.LeibnizRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.LinkingStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.WholeGroup.WeightOne

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2)

section
variable {X X' : Type} {a : padicInertiaSubgroup p → X → X} {T : Module.End ℂ_[p] (X → ℂ_[p])} (hT : IsSen p a T)
include p2 hT

theorem comp_mem_maxGenEigenspace {a' : padicInertiaSubgroup p → X' → X'} {T' : Module.End ℂ_[p] (X' → ℂ_[p])} (hT' : IsSen p a' T') (ι : X' → X)
    {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hι : ∀ σ ∈ H, ∀ y, ι (a' σ y) = a σ (ι y))
    {f : X → ℂ_[p]} (hf : f ∈ Fn p a) {μ : ℂ_[p]} (hg : f ∈ T.maxGenEigenspace μ) :
    f ∘ ι ∈ T'.maxGenEigenspace μ := by
  obtain ⟨⟨A, hA⟩, hst, -⟩ := Top.senFunctions_innerNilpotentAlgebraStep_holds p p2 X a T hT
  have hm : ∀ g, g ∈ A.toSubmodule ↔ g ∈ Fn p a := fun g => by rw [← hA]; rfl
  have := map_mem_maxGenEigenspace_sub T T' A.toSubmodule (fun g hg => (hm _).2 (hst g ((hm g).1 hg))) (LinearMap.funLeft _ _ ι) 0
    (fun g hg => by
      rw [zero_smul, add_zero]
      exact (FiniteFunctionAlgebra.senOperatorEquivariance_holds p p2 X X' a a' T T' ι H hH hι hT hT' g ((hm g).1 hg)).2.symm) μ f ((hm f).2 hf) hg
  rwa [sub_zero] at this

theorem senOperator_const (c : ℂ_[p]) : T (fun _ => c) = 0 := by
  obtain ⟨A, hA⟩ := (Top.senFunctions_innerNilpotentAlgebraStep_holds p p2 X a T hT).1
  have h1 := Top.weightVectorIsEigenvector_holds p p2 X a T hT 1 (hA ▸ A.one_mem) ⊤ 0 (by simp) fun σ _ y => by
    rw [chiPow_zero, one_mul]; exact (smul_one σ).symm
  rw [show (fun _ : X => c) = c • 1 from funext fun _ => by simp, map_smul, h1]
  simp
end

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V : Subgroup F}
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {T : Module.End ℂ_[p] (F → ℂ_[p])} (hT : IsSen p (ac p ρ) T)
  {K : Subgroup (padicInertiaSubgroup p)} (hKo : IsOpen (K : Set (padicInertiaSubgroup p)))
include p2 hT hKo

open Classical in
theorem senOperator_eq_zero_of_invariant (hK : ∀ σ ∈ K, ∀ y, ac p ρ σ y * y⁻¹ ∈ V) {f : F → ℂ_[p]} (hf : f ∈ Fn p (ac p ρ))
    (h0 : ∀ (v : V) (y : F), f (v * y) = f y) : T f = 0 := by
  funext y
  let a' : padicInertiaSubgroup p → V → V := fun σ v => if h : ac p ρ σ (v * y) * y⁻¹ ∈ V then ⟨_, h⟩ else v
  obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main p p2 V a'
  have := (FiniteFunctionAlgebra.senOperatorEquivariance_holds p p2 F V _ a' T T' (fun v => v * y) K hKo (fun σ hσ v => by
    have h : ac p ρ σ (v * y) * y⁻¹ ∈ V := by simpa [mul_assoc] using V.mul_mem (hK σ hσ (v * y)) v.2
    simp [a', h]) hT hT' f hf).2
  rw [show (f ∘ fun v : V => v * y) = fun _ => f y from funext fun v => h0 v y, senOperator_const p2 hT'] at this
  simpa using (congrFun this 1).symm

theorem hom_coeff_eq_zero_of_weight_ne (hVo : IsOpen (V : Set F)) (hH0 : K ≤ H0) (hK : actionPreservesSubgroup p ρ K V) {h : ℕ}
    {x : Fin h → V → ℂ_[p]} {w : Fin h → ℕ} (hx : ∀ i, w i ≤ 1 ∧ isCyclotomicEigenHom p ρ V K (w i : ℤ) (x i))
    (hli : LinearIndependent ℂ_[p] x)
    (hFin : ∀ m, ∀ f ∈ Pol p V (m + 1), f ∈ Fn p (ac p ρ) ∧ Continuous (T f) ∧ (f 1 = 0 → T f 1 = 0))
    {f : F → ℂ_[p]} (hf : f ∈ Fn p (ac p ρ)) {μ : ℂ_[p]} (hg : f ∈ T.maxGenEigenspace μ) {a : Fin h → ℂ_[p]}
    (ha : ∀ v : V, f v = ∑ i, a i * x i v) (k : Fin h) (hk : (w k : ℂ_[p]) ≠ μ) : a k = 0 := by
  classical
  obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main p p2 V (acW p ρ V)
  have hι : ∀ σ ∈ K, ∀ y : V, ((acW p ρ V σ y : V) : F) = ac p ρ σ y := fun σ hσ y => by
    rw [CleanQuotientHodgeTate.restrictedAction_eq_of_mem p ρ (hH0 hσ) y ((hK ⟨σ, hH0 hσ⟩ hσ y).2 y.2)]
    simp [ac, hH0 hσ]
  have h1 := comp_mem_maxGenEigenspace p2 hT hT' Subtype.val hKo hι hf hg
  rw [show f ∘ Subtype.val = ∑ i, a i • x i from funext fun v => by simp [ha, Finset.sum_apply]] at h1
  refine coeff_eq_zero_of_mem_maxGenEigenspace T' x hli (fun i => (w i : ℂ_[p])) (fun i => ?_) a μ h1 k hk
  have h2 := (FiniteFunctionAlgebra.senOperatorEquivariance_holds p p2 F V _ _ T T' Subtype.val K hKo hι hT hT' _
    (monomialExtendByZero_eigenvector p2 hVo hKo hH0 hK hx hT hFin (Finsupp.single i 1)).1).1
  rw [show monomialExtendByZero p V x (Finsupp.single i 1) ∘ Subtype.val = x i from funext fun v => by
    simp [monomialExtendByZero_mem p V x _ v v.2, Finsupp.single_apply, pow_ite]] at h2
  simpa using Top.weightVectorIsEigenvector_holds p p2 V _ T' hT' _ h2 K _ hKo (CleanQuotientHodgeTate.weightVector_of_eigenvector p ρ hH0 hK (hx i).2)

open Classical in
theorem eq_zero_on_rad_of_additive [T2Space F] (hAct : isJointlyContinuousAction p H0 F ρ) (hH0 : K ≤ H0) (hK : ∀ σ ∈ K, ∀ y, ac p ρ σ y * y⁻¹ ∈ V)
    {n : ℕ} {c : Fin n → F} (hc : ∀ i, AtCusp p ρ (c i)) (hN : Up.L0.Rad c ≤ V) {f : F → ℂ_[p]}
    (hfc : Continuous f) (hf : f ∈ Fn p (ac p ρ)) {μ : ℂ_[p]} (hg : f ∈ T.maxGenEigenspace μ) (hμ : μ ≠ 1)
    (h1 : ∀ r ∈ Up.L0.Rad c, ∀ y, f (r * y) = f r + f y)
    (h2 : ∀ v : V, ∀ r ∈ Up.L0.Rad c, f (v * r) - f v = f r) : ∀ r ∈ Up.L0.Rad c, f r = 0 := by
  have hNn : (Up.L0.Rad c).Normal := Subgroup.is_normal_topologicalClosure _
  have hNc : IsClosed (Up.L0.Rad c : Set F) := Subgroup.isClosed_topologicalClosure _
  have key : ∀ i u, f (u * c i * u⁻¹) = 0 := by
    intro i u
    obtain ⟨e, he, he1, hσe⟩ := hc i
    have hec : Continuous fun a : ℤ_[p] => e (Multiplicative.ofAdd a) := he.comp continuous_ofAdd
    have hen : ∀ (m : ℕ) (a : ℤ_[p]), e (Multiplicative.ofAdd (a * m)) = e (Multiplicative.ofAdd a) ^ m :=
      fun m a => by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
    have hci : c i ∈ Up.L0.Rad c := Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)
    have heN : ∀ a, e (Multiplicative.ofAdd a) ∈ Up.L0.Rad c := fun a =>
      PadicInt.denseRange_natCast.induction_on a (hNc.preimage hec) fun m => by
        rw [← one_mul (m : ℤ_[p]), hen, he1]; exact pow_mem hci m
    have hρe : ∀ (σ : H0) a, ρ σ (e (Multiplicative.ofAdd a)) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * a)) :=
      fun σ a => PadicInt.denseRange_natCast.induction_on a (isClosed_eq
        ((hAct.comp (continuous_const.prodMk continuous_id)).comp hec) (hec.comp (continuous_const_mul _)))
        fun m => by rw [hen, ← hσe, ← one_mul (m : ℤ_[p]), hen, he1, map_pow]
    let a' : padicInertiaSubgroup p → V × ℤ_[p] → V × ℤ_[p] := fun σ q =>
      (if h : ac p ρ σ (q.1 * u) * u⁻¹ ∈ V then ⟨_, h⟩ else q.1, inertiaCyclotomicCharVal p σ * q.2)
    let ι : V × ℤ_[p] → F := fun q => q.1 * u * e (Multiplicative.ofAdd q.2) * (q.1 * u)⁻¹
    have hι : ∀ σ ∈ K, ∀ q, ι (a' σ q) = ac p ρ σ (ι q) := fun σ hσ q => by
      have h : ac p ρ σ (q.1 * u) * u⁻¹ ∈ V := by simpa [mul_assoc] using V.mul_mem (hK σ hσ (q.1 * u)) q.1.2
      simp only [ι, a', dif_pos h, inv_mul_cancel_right]
      simp only [ac, dif_pos (hH0 hσ), map_mul, map_inv, hρe]
    have hv : f ∘ ι = f (u * c i * u⁻¹) • fun q => padicIntToComplexPadic p q.2 := funext fun q => by
      have e1 := h2 q.1 _ (hNn.conj_mem _ (heN q.2) u)
      have e2 := h1 _ (hNn.conj_mem _ (heN q.2) (q.1 * u)) q.1
      have e3 := W.map_ofAdd_eq_mul_map_ofAdd_one (F := Up.L0.Rad c) (ψ := fun r => f r) (hfc.comp continuous_subtype_val)
        (fun r s => h1 r r.2 s) (((MulAut.conj u).toMonoidHom.comp e).codRestrict _ fun a => hNn.conj_mem _ (heN _) u)
        (((continuous_const.mul he).mul continuous_const).subtype_mk _) q.2
      have e4 : f (u * e (Multiplicative.ofAdd q.2) * u⁻¹) = padicIntToComplexPadic p q.2 * f (u * c i * u⁻¹) := he1 ▸ e3
      rw [show q.1 * u * e (Multiplicative.ofAdd q.2) * (q.1 * u)⁻¹ * q.1 =
        q.1 * (u * e (Multiplicative.ofAdd q.2) * u⁻¹) by group] at e2
      show f (q.1 * u * e (Multiplicative.ofAdd q.2) * (q.1 * u)⁻¹) = f (u * c i * u⁻¹) * padicIntToComplexPadic p q.2
      linear_combination e1 - e2 + e4
    obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main p p2 _ a'
    obtain ⟨A, hA⟩ := (Top.senFunctions_innerNilpotentAlgebraStep_holds p p2 _ a' T' hT').1
    by_contra h0
    have h3 : (fun q : V × ℤ_[p] => padicIntToComplexPadic p q.2) ∈ Fn p a' := by
      have := A.smul_mem (x := f ∘ ι) (hA.ge (FiniteFunctionAlgebra.senOperatorEquivariance_holds p p2 F _ _ a' T T' ι K hKo hι hT hT' f hf).1)
        (f (u * c i * u⁻¹))⁻¹
      rw [hv, smul_smul, inv_mul_cancel₀ h0, one_smul] at this
      exact hA.le this
    have h4 := Top.weightVectorIsEigenvector_holds p p2 _ a' T' hT' _ h3 ⊤ 1 (by simp) fun σ _ q => by
      rw [Top.inertia_smul_padicIntToComplexPadic₂, chiPow_eq, zpow_one]; exact map_mul _ _ _
    have h5 := eq_zero_of_mem_maxGenEigenspace_of_ne₂ T' _ (comp_mem_maxGenEigenspace p2 hT hT' ι hKo hι hf hg) (c := 1) (by rw [hv, map_smul, h4]; simp) hμ.symm
    rw [hv] at h5
    exact h0 (by simpa using congrFun h5 (1, 1))
  have h10 : f 1 = 0 := by simpa using h1 1 (one_mem _) 1
  let S : Subgroup F :=
    { carrier := {r | r ∈ Up.L0.Rad c ∧ f r = 0}
      one_mem' := ⟨one_mem _, h10⟩
      mul_mem' := fun {r s} hr hs => ⟨mul_mem hr.1 hs.1, by rw [h1 r hr.1, hr.2, hs.2, add_zero]⟩
      inv_mem' := fun {r} hr => ⟨inv_mem hr.1, by simpa [hr.2, h10] using (h1 r hr.1 r⁻¹).symm⟩ }
  have hS : Up.L0.Rad c ≤ S := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun r hr => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Group.mem_conjugatesOfSet_iff.1 hr
    obtain ⟨u, rfl⟩ := isConj_iff.1 hi
    exact ⟨hNn.conj_mem _ (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)) u, key i u⟩)
    (hNc.inter (isClosed_eq hfc continuous_const))
  exact fun r hr => (hS hr).2

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
