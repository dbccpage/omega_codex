import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.SurfaceGroupHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.ProPAutomorphisms.Continuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.ProPCompletion.Main

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem map_commutator_product {G H : Type} [Group G] [Group H] (f : G →* H) {g : ℕ}
    (v : Fin g × Fin 2 → G) : f (w21_x v) = w21_x (fun s => f (v s)) := by
  rw [w21_x, w21_x, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, map_mul, map_inv]

section
variable {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
  [T2Space Ph] [TotallyDisconnectedSpace Ph] {g : ℕ} (gen : Fin g × Fin 2 → Ph)

theorem zmod_hom_eq_one_of_mem_relatorSubgroup (t : Ph →* Multiplicative (ZMod p)) (ht : IsLocallyConstant t) :
    ∀ r ∈ surfaceRelatorClosure gen, t r = 1 := by
  have hK : IsClosed ((t.ker : Subgroup Ph) : Set Ph) := by
    refine Subgroup.isClosed_of_isOpen _ ?_
    rw [MonoidHom.coe_ker]
    exact ht.isOpen_fiber 1
  have hc : ∀ x y : Multiplicative (ZMod p), x * y * x⁻¹ * y⁻¹ = 1 := fun x y => by
    rw [mul_comm x y, mul_inv_cancel_right, mul_inv_cancel]
  have hx : w21_x gen ∈ t.ker := by
    rw [MonoidHom.mem_ker, map_commutator_product, w21_x]
    apply List.prod_eq_one
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
    exact hc _ _
  have hle : surfaceRelatorClosure gen ≤ t.ker := by
    rw [surfaceRelatorClosure]
    apply Subgroup.topologicalClosure_minimal _ _ hK
    exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hx)
  exact fun r hr => hle hr

theorem universal_property_of_freeSys (hF : FreeSys p (⊤ : Subgroup Ph) (g * 2) (surfaceBasisTop gen)) :
    oneRelatorUniversal p Ph gen (1 : FreeGroup (Fin g × Fin 2)) := by
  intro P _ _ hPg z _
  obtain ⟨t, ⟨htl, hte⟩, huniq⟩ := hF P hPg (fun j => z (finProdFinEquiv.symm j))
  let ι0 : Ph →* (⊤ : Subgroup Ph) :=
    { toFun := fun v => ⟨v, Subgroup.mem_top v⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine ⟨t.comp ι0, ⟨htl.comp_continuous (continuous_id.subtype_mk _), fun k => ?_⟩, ?_⟩
  · have h := hte (finProdFinEquiv k)
    simp only [surfaceBasisTop, Equiv.symm_apply_apply] at h
    exact h
  · rintro T ⟨hTl, hTe⟩
    have h := huniq (T.comp (⊤ : Subgroup Ph).subtype)
      ⟨hTl.comp_continuous continuous_subtype_val, fun j => hTe _⟩
    ext v
    rw [← h]
    rfl

variable (hP : ProP p Ph) (hU : oneRelatorUniversal p Ph gen (1 : FreeGroup (Fin g × Fin 2)))

def endOfBasisImages (u : Fin g × Fin 2 → Ph) : Ph →* Ph :=
  (dbl_lim p gen 1 hU Ph hP u (map_one _)).choose

theorem endOfBasisImages_cont (u : Fin g × Fin 2 → Ph) : Continuous (endOfBasisImages p gen hP hU u) :=
  (dbl_lim p gen 1 hU Ph hP u (map_one _)).choose_spec.1

theorem endOfBasisImages_gen (u : Fin g × Fin 2 → Ph) (s : Fin g × Fin 2) :
    endOfBasisImages p gen hP hU u (gen s) = u s :=
  (dbl_lim p gen 1 hU Ph hP u (map_one _)).choose_spec.2 s

theorem endOfBasisImages_uniq (u : Fin g × Fin 2 → Ph) (f : Ph →* Ph) (hf : Continuous f)
    (h : ∀ s, f (gen s) = u s) : f = endOfBasisImages p gen hP hU u :=
  dbl_uniq p gen 1 hU (map_one _) Ph hP f _ hf (endOfBasisImages_cont p gen hP hU u)
    (fun s => by rw [h s, endOfBasisImages_gen])

theorem endOfBasisImages_x (u : Fin g × Fin 2 → Ph) : endOfBasisImages p gen hP hU u (w21_x gen) = w21_x u := by
  rw [map_commutator_product]
  congr 1
  funext s
  exact endOfBasisImages_gen p gen hP hU u s

theorem continuous_endOfBasisImages_eval :
    Continuous fun q : (Fin g × Fin 2 → Ph) × Ph => endOfBasisImages p gen hP hU q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u0, v0⟩
  intro W hW
  have h1 : (fun n => endOfBasisImages p gen hP hU u0 v0 * n) ⁻¹' W ∈ 𝓝 (1 : Ph) := by
    apply (continuous_const.mul continuous_id).continuousAt
    simpa using hW
  obtain ⟨N, hNo, hNn, hNW⟩ := exists_open_normal_subset_of_mem_nhds _ h1
  have := hNn
  obtain ⟨hfin, hpg⟩ := proP_quotient_finite_and_isPGroup p hP N hNo
  have hA1 : ∀ᶠ q : (Fin g × Fin 2 → Ph) × Ph in 𝓝 (u0, v0), ∀ s, (u0 s)⁻¹ * q.1 s ∈ N := by
    rw [Filter.eventually_all]
    intro s
    have hc : Continuous fun q : (Fin g × Fin 2 → Ph) × Ph => (u0 s)⁻¹ * q.1 s :=
      continuous_const.mul ((continuous_apply s).comp continuous_fst)
    exact hc.continuousAt.eventually_mem (hNo.mem_nhds (by simp [N.one_mem]))
  have hA2 : ∀ᶠ q : (Fin g × Fin 2 → Ph) × Ph in 𝓝 (u0, v0),
      (endOfBasisImages p gen hP hU u0 v0)⁻¹ * endOfBasisImages p gen hP hU u0 q.2 ∈ N := by
    have hc : Continuous fun q : (Fin g × Fin 2 → Ph) × Ph =>
        (endOfBasisImages p gen hP hU u0 v0)⁻¹ * endOfBasisImages p gen hP hU u0 q.2 :=
      continuous_const.mul ((endOfBasisImages_cont p gen hP hU u0).comp continuous_snd)
    exact hc.continuousAt.eventually_mem (hNo.mem_nhds (by simp [N.one_mem]))
  rw [Filter.mem_map]
  filter_upwards [hA1, hA2] with q hq1 hq2
  have hu := (hU (Ph ⧸ N) hpg (fun s => ((u0 s : Ph) : Ph ⧸ N)) (map_one _)).unique
    (y₁ := (QuotientGroup.mk' N).comp (endOfBasisImages p gen hP hU q.1))
    (y₂ := (QuotientGroup.mk' N).comp (endOfBasisImages p gen hP hU u0))
    ⟨(isLocallyConstant_quotientGroup_mk N hNo).comp_continuous (endOfBasisImages_cont p gen hP hU q.1), fun s => by
      rw [MonoidHom.comp_apply, endOfBasisImages_gen]
      exact (QuotientGroup.eq.2 (hq1 s)).symm⟩
    ⟨(isLocallyConstant_quotientGroup_mk N hNo).comp_continuous (endOfBasisImages_cont p gen hP hU u0), fun s => by
      rw [MonoidHom.comp_apply, endOfBasisImages_gen]
      rfl⟩
  have h3 : ((endOfBasisImages p gen hP hU q.1 q.2 : Ph) : Ph ⧸ N) = (endOfBasisImages p gen hP hU u0 q.2 : Ph) :=
    DFunLike.congr_fun hu q.2
  have h4 : ((endOfBasisImages p gen hP hU u0 v0 : Ph) : Ph ⧸ N) = (endOfBasisImages p gen hP hU q.1 q.2 : Ph) :=
    (QuotientGroup.eq.2 hq2).trans h3.symm
  have h5 := hNW (QuotientGroup.eq.1 h4)
  simpa using h5

theorem hopf_endOfBasisImages_injective_of_surjective (u : Fin g × Fin 2 → Ph) (hs : Function.Surjective (endOfBasisImages p gen hP hU u)) :
    Function.Injective (endOfBasisImages p gen hP hU u) := by
  have hαc := endOfBasisImages_cont p gen hP hU u
  rw [injective_iff_map_eq_one]
  intro v hv
  apply eq_one_of_mem_all_open_normal₂
  intro N hNo hNn
  have := hNn
  obtain ⟨hfin, hpg⟩ := proP_quotient_finite_and_isPGroup p hP N hNo
  let T : (Fin g × Fin 2 → Ph ⧸ N) → (Ph →* Ph ⧸ N) :=
    fun β => (hU (Ph ⧸ N) hpg β (map_one _)).choose
  have hT : ∀ β, IsLocallyConstant (T β) ∧ ∀ k, T β (gen k) = β k :=
    fun β => (hU (Ph ⧸ N) hpg β (map_one _)).choose_spec.1
  let Ψ : (Fin g × Fin 2 → Ph ⧸ N) → (Fin g × Fin 2 → Ph ⧸ N) :=
    fun β k => T β (endOfBasisImages p gen hP hU u (gen k))
  have hinj : Function.Injective Ψ := by
    intro β β' h
    have h1 : (T β).comp (endOfBasisImages p gen hP hU u) = (T β').comp (endOfBasisImages p gen hP hU u) :=
      (hU (Ph ⧸ N) hpg (Ψ β) (map_one _)).unique
        ⟨(hT β).1.comp_continuous hαc, fun k => rfl⟩
        ⟨(hT β').1.comp_continuous hαc, fun k => (congrFun h k).symm⟩
    funext k
    obtain ⟨w, hw⟩ := hs (gen k)
    have h2 := DFunLike.congr_fun h1 w
    simp only [MonoidHom.comp_apply, hw] at h2
    rw [← (hT β).2 k, ← (hT β').2 k]
    exact h2
  obtain ⟨β, hβ⟩ := (Finite.injective_iff_surjective.1 hinj) (fun k => ((gen k : Ph) : Ph ⧸ N))
  have h2 : (T β).comp (endOfBasisImages p gen hP hU u) = QuotientGroup.mk' N :=
    (hU (Ph ⧸ N) hpg (fun k => ((gen k : Ph) : Ph ⧸ N)) (map_one _)).unique
      ⟨(hT β).1.comp_continuous hαc, fun k => congrFun hβ k⟩ ⟨isLocallyConstant_quotientGroup_mk N hNo, fun k => rfl⟩
  have h3 := DFunLike.congr_fun h2 v
  simp only [MonoidHom.comp_apply, hv, map_one] at h3
  exact (QuotientGroup.eq_one_iff v).1 h3.symm
end

structure SurfaceFreeCoverData {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
    {g : ℕ} (gen : Fin g × Fin 2 → Ph) (pr : Ph →* F) (e : Multiplicative ℤ_[p] →* Ph) : Prop where
  proP : ProP p Ph
  free : FreeSys p (⊤ : Subgroup Ph) (g * 2) (surfaceBasisTop gen)
  projectionProperty : Continuous pr
  projectionDatum : Function.Surjective pr
  ker : ∀ v : Ph, pr v = 1 ↔ v ∈ surfaceRelatorClosure gen
  act : isJointlyContinuousAction p H0 F ρ
  ec : Continuous e
  e1 : e (Multiplicative.ofAdd 1) = w21_x gen
  onto : ∀ σ : H0, ∃ u : Fin g × Fin 2 → Ph, (∀ s, pr (u s) = ρ σ (pr (gen s))) ∧
    w21_x u * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))⁻¹ ∈
      (⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup Ph).topologicalClosure
end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
