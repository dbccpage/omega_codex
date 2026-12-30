import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly.FixedHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.NodeFamilyGraph

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.Top
open AbsoluteGrothendieck.TruncatedMagnusSeries (Coc Der KK Tr TwistActsByCharacterPower Near)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section res
variable {H H1 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]

def ht_res (h : H ≤ H1) (ρ : H1 →* MulAut V) : H →* MulAut V := ρ.comp (Subgroup.inclusion h)

theorem ht_res_apply (h : H ≤ H1) (ρ : H1 →* MulAut V) (σ : H) (v : V) :
    ht_res p h ρ σ v = ρ ⟨σ, h σ.2⟩ v := rfl

theorem ht_act_res (h : H ≤ H1) {ρ : H1 →* MulAut V} (hA : isJointlyContinuousAction p H1 V ρ) :
    isJointlyContinuousAction p H V (ht_res p h ρ) :=
  hA.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk fun q : H × V => h q.1.2).prodMk
    continuous_snd)

theorem basis_hypothesis_restrict (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (h : H ≤ H1) {ρ : H1 →* MulAut V} {R : ℕ}
    {b : Fin R → (⊤ : Subgroup V)} (hB : IsFreeProPContinuousAction p H1 V ρ b) : IsFreeProPContinuousAction p H V (ht_res p h ρ) b :=
  ⟨hB.1, hH, hB.2.2.1, hB.2.2.2.1, ht_act_res p h hB.2.2.2.2⟩

theorem ht_der_up (h : H ≤ H1) {ρ : H1 →* MulAut V} {R : ℕ} {μ : V → List (Fin R) → ℤ_[p]} {n : ℕ}
    {f f' : H1 → V} {Θ : AbsoluteGrothendieck.TruncatedMagnusSeries.W0 R n → AbsoluteGrothendieck.TruncatedMagnusSeries.W0 R n → ℂ_[p]}
    (hD : Der p (ht_res p h ρ) μ n (fun σ => f ⟨σ, h σ.2⟩) (fun σ => f' ⟨σ, h σ.2⟩) Θ) :
    Der p ρ μ n f f' Θ := by
  obtain ⟨H2, B, ho, hle, hB, hr, hd⟩ := hD
  exact ⟨H2, B, ho, hle.trans h, fun σ hσ v w => hB ⟨σ, hle hσ⟩ hσ v w, hr, hd⟩

theorem ht_tr_res (h : H ≤ H1) {ρ : H1 →* MulAut V} {R : ℕ} {μ : V → List (Fin R) → ℤ_[p]}
    {K : Submodule ℂ_[p] (Fin R → ℂ_[p])} {f : H1 → V} {g : V} (hT : Tr p ρ μ K f g) :
    Tr p (ht_res p h ρ) μ K (fun σ => f ⟨σ, h σ.2⟩) g :=
  fun Θ hΘ => hT Θ (ht_der_up p h (f' := fun _ => 1) hΘ)

theorem ht_ht2_up (h : H ≤ H1) {ρ : H1 →* MulAut V} (hT : isHodgeTateAugmentationModCube p H V (ht_res p h ρ)) :
    isHodgeTateAugmentationModCube p H1 V ρ := by
  obtain ⟨H2, ho, hle, hf⟩ := hT
  refine ⟨H2, ho, hle.trans h, fun f hp => ?_⟩
  obtain ⟨n, c, ψ, k, hψ, hs⟩ := hf f hp
  exact ⟨n, c, ψ, k, fun i => ⟨(hψ i).1, fun σ hσ v => (hψ i).2 ⟨σ, hle hσ⟩ hσ v⟩, hs⟩

theorem ht_tw (ρ : H →* MulAut V) (c : H → V) (hc : ∀ σ τ, c (σ * τ) = c σ * ρ σ (c τ)) :
    ∃ ρ' : H →* MulAut V, ∀ σ z, ρ' σ z = c σ * ρ σ z * (c σ)⁻¹ := by
  refine ⟨MonoidHom.mk' (fun σ => MulAut.conj (c σ) * ρ σ) fun σ τ => ?_, fun σ z => rfl⟩
  ext z
  show c (σ * τ) * ρ (σ * τ) z * (c (σ * τ))⁻¹ = c σ * ρ σ (c τ * ρ τ z * (c τ)⁻¹) * (c σ)⁻¹
  simp only [hc, map_mul, MulAut.mul_apply, map_inv, mul_inv_rev, mul_assoc]
end res

section cyc
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem ht_cyc_chi (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (σ : padicInertiaSubgroup p) :
    Cyc (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ))) = Cyc (e (Multiplicative.ofAdd 1)) := by
  refine le_antisymm (cyc_le_cyc_of_mem ?_) (cyc_le_cyc_of_mem ?_)
  · have := padicPower_mul_mem_cyc p e he 1 (inertiaCyclotomicCharVal p σ)
    rwa [mul_one] at this
  · have hu : IsUnit (inertiaCyclotomicCharVal p σ : ℤ_[p]) := by
      unfold inertiaCyclotomicCharVal; exact Units.isUnit _
    obtain ⟨u, hu⟩ := hu
    have := padicPower_mul_mem_cyc p e he u (u⁻¹ : ℤ_[p]ˣ)
    rwa [Units.inv_mul, hu] at this

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem ht_norm {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    {z : F} (hz : MaxCyc z) {s t : F} (h : Cyc (s * z * s⁻¹) = Cyc (t * z * t⁻¹)) :
    t⁻¹ * s ∈ Cyc z := by
  have h3 := cyc_conj_eq_cyc_conj t⁻¹ h
  rw [show t⁻¹ * (t * z * t⁻¹) * t⁻¹⁻¹ = z by group,
    show t⁻¹ * (s * z * s⁻¹) * t⁻¹⁻¹ = (t⁻¹ * s) * z * (t⁻¹ * s)⁻¹ by group] at h3
  exact (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).2.2.2.1 F g a b hP hS z _ hz h3.le

theorem ht_cyc_le {D : Subgroup F} (hD : IsClosed (D : Set F)) {x : F} (hx : x ∈ D) : Cyc x ≤ D :=
  Subgroup.topologicalClosure_minimal _ (by rwa [Subgroup.zpowers_le]) hD
end cyc
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
