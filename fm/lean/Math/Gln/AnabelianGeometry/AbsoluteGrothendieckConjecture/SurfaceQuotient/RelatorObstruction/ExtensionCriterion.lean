import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RelatorObstruction.RelatorValue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RelatorObstruction.Augmentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.UniversalCrossedHomomorphisms

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ]
  [TotallyDisconnectedSpace Φ]

theorem d2_cross {M : Type} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction Φ M] [SMulCommClass Φ (ZMod p) M]
    (hP : ProP p Φ) {d : ℕ} {x : Fin d → (⊤ : Subgroup Φ)} (hF : FreeSys p ⊤ d x) (U : Subgroup Φ) [U.Normal]
    (hU : IsOpen (U : Set Φ)) (ht : ∀ u ∈ U, ∀ m : M, u • m = m) (j : Fin d) (m : M) :
    ∃ c : Φ → M, IsLocallyConstant c ∧ (∀ y z : Φ, c (y * z) = c y + y • c z) ∧
      ∀ i : Fin d, c (x i) = if i = j then m else 0 := by
  obtain ⟨dd, h1, h2, -⟩ := DualityKoszulLatticeNorm.universalCrossedHomsExist_holds p Φ d x U hP hF hU
  let r0 : Φ →* (Module.End (ZMod p) M)ˣ := (DistribMulAction.toModuleEnd (ZMod p) M).toHomUnits
  let r1 : Φ ⧸ U →* (Module.End (ZMod p) M)ˣ := QuotientGroup.lift U r0 fun u hu =>
    Units.ext (LinearMap.ext fun m => ht u hu m)
  let La : DualityKoszulLatticeNorm.QuotientGroupAlgebra p U →ₐ[ZMod p] Module.End (ZMod p) M :=
    MonoidAlgebra.lift (ZMod p) _ _ ((Units.coeHom _).comp r1)
  have hb : ∀ (y : Φ) (m : M), La (DualityKoszulLatticeNorm.bar p U y) m = y • m := fun y m => by
    simp only [La, DualityKoszulLatticeNorm.bar, MonoidAlgebra.lift_single, one_smul]
    rfl
  refine ⟨fun y => La (dd j y) m, (h1 j).1.comp fun a => La a m, fun y z => ?_, fun i => ?_⟩
  · beta_reduce
    rw [(h1 j).2, map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hb]
  · beta_reduce
    rw [h2]
    split_ifs <;> simp

omit [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ] in
theorem d2_top (hP : ProP p Φ) {d : ℕ} {x : Fin d → (⊤ : Subgroup Φ)} (hF : FreeSys p ⊤ d x) (U K : Subgroup Φ)
    [U.Normal] (hU : IsOpen (U : Set Φ)) (hle : U ≤ K) (hx : ∀ i, (x i : Φ) ∈ K) : K = ⊤ := by
  obtain ⟨n, hn⟩ := hP U hU inferInstance
  have hp : IsPGroup p (Φ ⧸ U) := IsPGroup.of_card hn
  have : Finite (Φ ⧸ U) := Nat.finite_of_card_ne_zero (by
    rw [← Subgroup.index, hn]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let K' := K.map (QuotientGroup.mk' U)
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := hF K' (hp.to_subgroup _) fun i => ⟨_, x i, hx i, rfl⟩
  have : DiscreteTopology (Φ ⧸ U) := QuotientGroup.discreteTopology hU
  have lc : IsLocallyConstant ((QuotientGroup.mk' U).comp (⊤ : Subgroup Φ).subtype) :=
    (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have e := (hF (Φ ⧸ U) hp fun i => (x i : Φ)).unique (y₁ := K'.subtype.comp t) ⟨t1.comp K'.subtype, fun i => by
    show ((t (x i) : K') : Φ ⧸ U) = _
    rw [t2]; rfl⟩ ⟨lc, fun _ => rfl⟩
  rw [eq_top_iff]
  intro y _
  have h1 : (QuotientGroup.mk' U y) ∈ K' := by
    have := DFunLike.congr_fun e ⟨y, Subgroup.mem_top _⟩
    exact this ▸ (t _).2
  obtain ⟨k, hk, e1⟩ := h1
  have := K.mul_mem hk (hle (QuotientGroup.eq.1 e1))
  simpa using this

theorem d2_ker (hP : ProP p Φ) {g d : ℕ} (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (e : Fin d ≃ ProPSurfaceGroupDuality.Gen g 0)
    (hF : FreeSys p ⊤ d fun i => ⟨x (e i), Subgroup.mem_top _⟩) (R W : Subgroup Φ) [Fintype (Φ ⧸ W)]
    (hR : (Subgroup.normalClosure {ProPSurfaceGroupDuality.surfaceRelator₄ x}).topologicalClosure = R) (hW : IsOpen (W : Set Φ)) (hle : R ≤ W)
    (β : Φ → ZMod p) (hβ : Inv R W β) (h0 : ∑ q : Φ ⧸ W, β (q.out⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * q.out) = 0) : Ext R W β := by
  classical
  have hn : R.Normal := hR ▸ Subgroup.is_normal_topologicalClosure _
  have hc : IsClosed (R : Set Φ) := hR ▸ Subgroup.isClosed_topologicalClosure _
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let _ : DistribMulAction Φ (Φ ⧸ W → ZMod p) :=
    { smul := fun y f q => f (y⁻¹ • q)
      one_smul := fun f => funext fun q => congrArg f (by rw [inv_one, one_smul])
      mul_smul := fun y z f => funext fun q => congrArg f (by rw [mul_inv_rev, mul_smul])
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  have sa : ∀ (y : Φ) (f : Φ ⧸ W → ZMod p) (q : Φ ⧸ W), (y • f) q = f (y⁻¹ • q) := fun _ _ _ => rfl
  have : SMulCommClass Φ (ZMod p) (Φ ⧸ W → ZMod p) := ⟨fun _ _ _ => rfl⟩
  have hU : IsOpen (W.normalCore : Set Φ) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (W.normalCore_isClosed (W.isClosed_of_isOpen hW))
  have tr : ∀ u ∈ W.normalCore, ∀ f : Φ ⧸ W → ZMod p, u • f = f := fun u hu f => funext fun q => by
    rw [sa]
    have := W.normalCore.inv_mem hu
    rw [Subgroup.normalCore_eq_ker] at this
    exact congrArg f (DFunLike.congr_fun (MonoidHom.mem_ker.1 this) q)
  have hRc : R ≤ W.normalCore := Subgroup.normal_le_normalCore.2 hle
  let I : Submodule (ZMod p) (Φ ⧸ W → ZMod p) :=
    { carrier := {v | ∃ c : Φ → Φ ⧸ W → ZMod p, IsLocallyConstant c ∧ (∀ y z : Φ, c (y * z) = c y + y • c z) ∧
        c (ProPSurfaceGroupDuality.surfaceRelator₄ x) = v}
      zero_mem' := ⟨fun _ => 0, IsLocallyConstant.const _, fun _ _ => by simp, rfl⟩
      add_mem' := by
        rintro _ _ ⟨c, h1, h2, rfl⟩ ⟨c', k1, k2, rfl⟩
        exact ⟨c + c', h1.add k1, fun y z => by simp only [Pi.add_apply, h2, k2, smul_add]; abel, rfl⟩
      smul_mem' := by
        rintro a _ ⟨c, h1, h2, rfl⟩
        exact ⟨fun y => a • c y, h1.comp fun v => a • v, fun y z => by beta_reduce; rw [h2, smul_add, smul_comm y a], rfl⟩ }
  have fx := d2_aug (Φ := Φ) I.mkQ.toAddMonoidHom x fun j m => by
    obtain ⟨c, h1, h2, h3⟩ := d2_cross p hP hF _ hU tr (e.symm j) m
    refine ⟨c, h2, by simpa using h3 (e.symm j), fun i hi => ?_, (Submodule.Quotient.mk_eq_zero I).2 ⟨c, h1, h2, rfl⟩⟩
    simpa [hi] using h3 (e.symm i)
  have ft : d2_fix Φ I.mkQ.toAddMonoidHom = ⊤ :=
    d2_top p hP hF _ _ hU (fun u hu m => by rw [tr u hu]) fun i => fx _
  have sg : ∀ q : Φ ⧸ W, I.mkQ (Pi.single q 1) = I.mkQ (Pi.single ((1 : Φ) : Φ ⧸ W) 1) := fun q => by
    have h1 : q.out ∈ d2_fix Φ I.mkQ.toAddMonoidHom := ft ▸ Subgroup.mem_top _
    refine Eq.trans (congrArg _ (funext fun t => ?_)) (h1 (Pi.single ((1 : Φ) : Φ ⧸ W) 1))
    rw [sa, Pi.single_apply, Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [inv_smul_eq_iff, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.out_eq']
  have hv : (fun q : Φ ⧸ W => β (q.out⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * q.out)) ∈ I := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, pi_eq_sum_univ' (fun q : Φ ⧸ W => β (q.out⁻¹ * ProPSurfaceGroupDuality.surfaceRelator₄ x * q.out)), map_sum]
    simp only [map_smul, sg]
    rw [← Finset.sum_smul, h0, zero_smul]
  obtain ⟨c, c1, c2, c3⟩ := hv
  have wd : ∀ r ∈ R, ∀ y : Φ, β ((y : Φ ⧸ W).out⁻¹ * r * (y : Φ ⧸ W).out) = β (y⁻¹ * r * y) := fun r hr y => by
    obtain ⟨w, hw, e1⟩ := d2_out W y
    have := hβ.2 w⁻¹ (W.inv_mem hw) _ (hn.conj_mem' r hr y)
    rw [e1, ← this]
    congr 1
    group
  let γ : Φ → Φ → ZMod p := fun r y => c r (y : Φ ⧸ W) - β (y⁻¹ * r * y)
  have cj : ∀ (y : Φ), ∀ r ∈ R, c (y * r * y⁻¹) = y • c r := fun y r hr => by
    rw [c2, c2, mul_smul, tr r (hRc hr), d2_inv c2]
    abel
  let K : Subgroup Φ :=
    { carrier := {r | r ∈ R ∧ ∀ y : Φ, c r (y : Φ ⧸ W) = β (y⁻¹ * r * y)}
      one_mem' := ⟨R.one_mem, fun y => by simp [d2_one c2, isContinuousHomOn_map_one hβ.1]⟩
      mul_mem' := fun {a b} ha hb => ⟨R.mul_mem ha.1 hb.1, fun y => by
        rw [c2, tr a (hRc ha.1), Pi.add_apply, ha.2, hb.2, ← hβ.1.2 _ (hn.conj_mem' _ ha.1 y) _ (hn.conj_mem' _ hb.1 y)]
        congr 1
        group⟩
      inv_mem' := fun {a} ha => ⟨R.inv_mem ha.1, fun y => by
        have := d2_inv c2 a
        rw [tr a (hRc ha.1)] at this
        rw [this, Pi.neg_apply, ha.2, ← isContinuousHomOn_map_inv hβ.1 (hn.conj_mem' _ ha.1 y)]
        congr 1
        group⟩ }
  have : K.Normal := ⟨fun a ha z => ⟨hn.conj_mem _ ha.1 z, fun y => by
    rw [cj z a ha.1, sa, MulAction.Quotient.smul_mk, ha.2]
    congr 1
    simp only [smul_eq_mul]
    group⟩⟩
  have hK : IsClosed (K : Set Φ) := by
    have e1 : (K : Set Φ) = ⋂ y : Φ, (R : Set Φ) ∩ (fun r => γ r y) ⁻¹' {0} := by
      ext r
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, γ, sub_eq_zero]
      exact ⟨fun h y => ⟨h.1, h.2 y⟩, fun h => ⟨(h 1).1, fun y => (h y).2⟩⟩
    rw [e1]
    refine isClosed_iInter fun y => ContinuousOn.preimage_isClosed_of_isClosed ?_ hc isClosed_singleton
    exact ((c1.comp fun v => v (y : Φ ⧸ W)).continuous.continuousOn).sub
      (hβ.1.1.comp (by fun_prop) fun r hr => hn.conj_mem' r hr y)
  have hx : ProPSurfaceGroupDuality.surfaceRelator₄ x ∈ R := hR ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
  have hRK : R ≤ K := hR ▸ Subgroup.topologicalClosure_minimal _
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ⟨hx, fun y => by rw [c3]; exact wd _ hx y⟩)) hK
  refine ⟨fun y => c y ((1 : Φ) : Φ ⧸ W), ⟨(c1.comp fun v => v ((1 : Φ) : Φ ⧸ W)).continuous.continuousOn,
    fun y hy z _ => ?_⟩, fun r hr => by simpa using (hRK hr).2 1⟩
  beta_reduce
  rw [c2, Pi.add_apply, sa, MulAction.Quotient.smul_mk]
  congr 2
  exact QuotientGroup.eq.2 (by simpa using hy)

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
