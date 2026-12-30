import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Generators.CommutatorGeneration

namespace AbsoluteGrothendieck.DepthThreeToAllJets.GeneratorDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.InnerNilpotentPart AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B B1 : Base p}

theorem fox_eq_sub_of_generator_differences {F K : Type} [Group F] [Field K] {V : Subgroup F} {g : ℕ} (α β : Fin g → V)
    (m : Fin g × Bool → F → K) (f : F → K) (h : ∀ r w, f (w * gn α β r) = f w + m r w) (w : F) :
    foxRelatorSum₂ α β m w = f (w * pf α β g) - f w := by
  have e := Finset.sum_range_sub (fun n => f (w * pf α β n)) g
  rw [← Fin.sum_univ_eq_sum_range (fun n => f (w * pf α β (n + 1)) - f (w * pf α β n)),
    show pf α β 0 = 1 from rfl, mul_one] at e
  rw [← e, foxRelatorSum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show pf α β (i + 1) = pf α β i * cm (α i : F) (β i) by
    rw [pf, List.prod_take_succ _ _ (by simp), pf]; simp, ← mul_assoc]
  generalize w * pf α β i = u
  have h1 : f (u * α i) = _ := h (i, false) u
  have h2 : f (u * α i * β i) = _ := h (i, true) (u * α i)
  have h3 : f (u * α i * β i * (α i : F)⁻¹ * α i) = _ := h (i, false) (u * α i * β i * (α i : F)⁻¹)
  have h4 : f (u * cm (α i : F) (β i) * β i) = _ := h (i, true) (u * cm (α i : F) (β i))
  rw [inv_mul_cancel_right] at h3
  rw [show u * cm (α i : F) (β i) * β i = u * α i * β i * (α i : F)⁻¹ by rw [cm]; group] at h4
  linear_combination h3 + h4 - h1 - h2

theorem relatorPrefix_mul_cusp_eq_one {c : Cap p B} (hc : c.n = 1) (i : Fin c.n) : pf (ta c) (tb c) c.g * c.x i = 1 := by
  obtain ⟨j, hj⟩ := (JetDuality₂.isFreeProPBasis_of_markSys_one_cusp hc c.hyp.2.1).2
  obtain rfl : j = i := Fin.ext (by have := j.2; have := i.2; omega)
  rw [← hj, pf, List.take_of_length_le (by simp), AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel]
  simp [cm, ta, tb]

theorem exists_kil_primitive_of_fox_eq_zero {c : Cap p B} (hc : c.n = 1) (m : Fin c.g × Bool → c.F → ℂ_[p]) (hm : ∀ r, Continuous (m r))
    (hk : ∀ r, FactorsThroughCuspQuotient (m r)) (hf : ∀ w, foxRelatorSum₂ (ta c) (tb c) m w = 0) :
    ∃ h : c.F → ℂ_[p], Continuous h ∧ h 1 = 0 ∧ FactorsThroughCuspQuotient h ∧ ∀ r w, h (w * gn (ta c) (tb c) r) = h w + m r w := by
  obtain ⟨h, h1, h2, h3⟩ := exists_continuous_differences_along_generators hc (fun i => m (i, false)) (fun i => m (i, true)) (fun _ => hm _) fun _ => hm _
  have h4 : ∀ r w, h (w * gn (ta c) (tb c) r) = h w + m r w := by
    rintro ⟨i, _ | _⟩ w
    exacts [(h3 i w).1, (h3 i w).2]
  have hn : (ClosedNormalSubgroupData.N : Subgroup c.F).Normal := ClosedNormalSubgroupData.nrm
  have h5 : ∀ n ∈ (ClosedNormalSubgroupData.N : Subgroup c.F), ∀ w u, h (w * n * u) - h (w * n) = h (w * u) - h w := fun n hn' w u =>
    mem_of_isClosed_of_mul_generator_mem hc {u | h (w * n * u) - h (w * n) = h (w * u) - h w}
      (isClosed_eq ((h1.comp (continuous_const_mul _)).sub continuous_const)
        ((h1.comp (continuous_const_mul _)).sub continuous_const)) (by simp) (fun v hv r => by
        simp only [Set.mem_ofPred_eq] at hv ⊢
        have := hk r (w * v) (v⁻¹ * n * v) (by simpa using hn.conj_mem n hn' v⁻¹)
        rw [show w * v * (v⁻¹ * n * v) = w * n * v by group] at this
        rw [← mul_assoc, ← mul_assoc, h4, h4, this]
        linear_combination hv) u
  let S : Subgroup c.F :=
    { carrier := {r | r ∈ (ClosedNormalSubgroupData.N : Subgroup c.F) ∧ ∀ y, h (y * r) = h y}
      one_mem' := ⟨one_mem _, fun y => by rw [mul_one]⟩
      mul_mem' := fun {r s} hr hs => ⟨mul_mem hr.1 hs.1, fun y => by rw [← mul_assoc, hs.2, hr.2]⟩
      inv_mem' := fun {r} hr => ⟨inv_mem hr.1, fun y => by rw [← hr.2 (y * r⁻¹), inv_mul_cancel_right]⟩ }
  have hS : S.Normal := ⟨fun r hr u => ⟨hn.conj_mem r hr.1 u, fun y => by
    have := h5 r hr.1 (y * u) u⁻¹
    rw [hr.2, mul_inv_cancel_right] at this
    rw [← mul_assoc, ← mul_assoc]
    linear_combination this⟩⟩
  have hle : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ S :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by
      rintro _ ⟨i, rfl⟩
      refine ⟨cusp_mem_cuspNormalSubgroup i, fun y => ?_⟩
      have := fox_eq_sub_of_generator_differences _ _ m h h4 (y * c.x i)
      rw [hf, mul_assoc, mul_eq_one_comm.1 (relatorPrefix_mul_cusp_eq_one hc i), mul_one] at this
      linear_combination this)) (ClosedNormalSubgroupData.cls.inter (by
        show IsClosed {r | ∀ y, h (y * r) = h y}
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun y => isClosed_eq (h1.comp (continuous_const_mul y)) continuous_const))
  exact ⟨h, h1, h2, fun y r hr => (hle hr).2 y, h4⟩

theorem exists_continuous_extension_over_cosets {F K : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace K] [ClosedNormalSubgroupData F]
    {V : Subgroup F} (hV : IsOpenNormalOverN V) (g : V → K) (hg : Continuous g)
    (hk : ∀ v n : V, (n : F) ∈ (ClosedNormalSubgroupData.N : Subgroup F) → g (v * n) = g v) :
    ∃ f : F → K, Continuous f ∧ FactorsThroughCuspQuotient f ∧ (∀ v : V, f v = g v) ∧ ∀ y : F, ∃ v0 : V, ∀ v : V, f (v * y) = g (v * v0) := by
  classical
  have := hV.1
  have : DiscreteTopology (F ⧸ V) := QuotientGroup.discreteTopology hV.2.1
  let τ : F ⧸ V → F := fun a => if a = 1 then 1 else a.out
  have hτ : ∀ a, (τ a : F ⧸ V) = a := fun a => by
    simp only [τ]
    split_ifs with h
    exacts [h.symm, a.out_eq]
  have hm : ∀ y : F, y * (τ y)⁻¹ ∈ V := fun y =>
    (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hτ, mul_inv_cancel])
  have hl : ∀ v ∈ V, ∀ y : F, ((v * y : F) : F ⧸ V) = y := fun v hv y => by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff v).2 hv, one_mul]
  have hr : ∀ v ∈ V, ∀ y : F, ((y * v : F) : F ⧸ V) = y := fun v hv y => by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff v).2 hv, mul_one]
  refine ⟨fun y => g ⟨y * (τ y)⁻¹, hm y⟩, hg.comp ((continuous_id.mul
    ((continuous_of_discreteTopology (f := τ)).comp QuotientGroup.continuous_mk).inv).subtype_mk _),
    fun y n hn => ?_, fun v => congrArg g (Subtype.ext ?_), fun y => ⟨⟨_, hm y⟩, fun v => congrArg g (Subtype.ext ?_)⟩⟩
  · have h1 := ClosedNormalSubgroupData.nrm.conj_mem n hn (τ y)
    refine (congrArg g (Subtype.ext ?_)).trans (hk ⟨_, hm y⟩ ⟨_, hV.2.2 h1⟩ h1)
    simp only [Subgroup.coe_mul, hr n (hV.2.2 hn)]
    group
  · simp [τ, (QuotientGroup.eq_one_iff (v : F)).2 v.2]
  · simp only [Subgroup.coe_mul, hl v v.2, mul_assoc]
end
end AbsoluteGrothendieck.DepthThreeToAllJets.GeneratorDifferences
