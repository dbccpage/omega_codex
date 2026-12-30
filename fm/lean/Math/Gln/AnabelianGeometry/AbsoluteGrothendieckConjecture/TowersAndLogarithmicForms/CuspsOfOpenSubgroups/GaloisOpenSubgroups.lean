import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.PrescribedValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.TateBound

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MulAction Topology Filter

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_openSubgroup_forall_of_eventually_nhds_one (G1 : Subgroup (padicAbsGaloisGroup p)) (hG1 : IsOpen (G1 : Set (padicAbsGaloisGroup p))) (P : G1 → Prop)
    (hP : ∀ᶠ σ in 𝓝 (1 : G1), P σ) :
    ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ U → P σ := by
  obtain ⟨t, htP, hto, ht1⟩ := eventually_nhds_iff.1 hP
  have ho : IsOpen (Subtype.val '' t : Set (padicAbsGaloisGroup p)) := hG1.isOpenMap_subtype_val t hto
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho ⟨1, ht1, rfl⟩
  refine ⟨H.toOpenSubgroup, fun σ hσ => ?_⟩
  obtain ⟨y, hy, hyσ⟩ := hH hσ
  rw [Subtype.ext hyσ] at hy
  exact htP σ hy

theorem exists_openSubgroup_norm_cyclotomicChar_sub_one_lt : ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ ∈ U,
    ‖((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ < 1 := by
  have ho : IsOpen {σ : padicAbsGaloisGroup p | ‖((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ < 1} :=
    isOpen_lt ((padicCyclotomicChar_cont.sub continuous_const).norm) continuous_const
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho (by simp)
  exact ⟨H.toOpenSubgroup, fun σ hσ => hH hσ⟩

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_openSubgroup_action_mapsTo_open {G1 : Subgroup (padicAbsGaloisGroup p)} (hG1 : IsOpen (G1 : Set (padicAbsGaloisGroup p))) (ρ1 : G1 →* MulAut F)
    (hc : Continuous fun q : G1 × F => ρ1 q.1 q.2) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ V, ρ1 σ v ∈ V := by
  apply exists_openSubgroup_forall_of_eventually_nhds_one p G1 hG1
  have hK : IsCompact (V : Set F) := (V.isClosed_of_isOpen hV).isCompact
  refine hK.eventually_forall_of_forall_eventually (P := fun σ v => ρ1 σ v ∈ V) fun y hy => ?_
  have h1 : (fun q : G1 × F => ρ1 q.1 q.2) (1, y) ∈ V := by simpa using hy
  exact hc.continuousAt.preimage_mem_nhds (hV.mem_nhds h1)

theorem continuous_hom_padicInt_linear_on_line (V : Subgroup F) (hV : IsOpen (V : Set F)) (E : Multiplicative ℤ_[p] →* F)
    (hE : Continuous E) (b0 : ℤ_[p]) (hb0 : E (Multiplicative.ofAdd b0) ∈ V) (ψ : F → ℂ_[p])
    (hψc : ContinuousOn ψ V) (hψa : ∀ u ∈ V, ∀ u' ∈ V, ψ (u * u') = ψ u + ψ u') (a : ℤ_[p]) :
    E (Multiplicative.ofAdd (a * b0)) ∈ V ∧
      ψ (E (Multiplicative.ofAdd (a * b0))) = AbsoluteGrothendieck.GaussFieldAbelConverse.zc p a * ψ (E (Multiplicative.ofAdd b0)) := by
  have hVc : IsClosed (V : Set F) := V.isClosed_of_isOpen hV
  let E' : ℤ_[p] → F := fun a => E (Multiplicative.ofAdd (a * b0))
  have hE' : Continuous E' := hE.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const))
  have hint : ∀ k : ℤ, E' k = E (Multiplicative.ofAdd b0) ^ k := by
    intro k
    simp only [E', ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul]
  have hmem : ∀ a, E' a ∈ V := by
    intro a
    have hcl : IsClosed {a : ℤ_[p] | E' a ∈ V} := hVc.preimage hE'
    have hd := PadicInt.denseRange_intCast (p := p)
    have : ∀ k : ℤ, (k : ℤ_[p]) ∈ {a : ℤ_[p] | E' a ∈ V} := fun k => by
      show E' k ∈ V; rw [hint]; exact V.zpow_mem hb0 k
    exact hd.induction_on (p := fun a => E' a ∈ V) a hcl this
  refine ⟨hmem a, ?_⟩
  let f : ℤ_[p] → ℂ_[p] := fun a => ψ (E' a)
  have hf : Continuous f := hψc.comp_continuous hE' hmem
  have hadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    simp only [f, E', add_mul, ofAdd_add, map_mul]
    exact hψa _ (hmem a) _ (hmem b)
  have hzc : Continuous (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) := by
    have : Isometry (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) := AddMonoidHomClass.isometry_of_norm _ (fun a => AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.b_iota_norm a)
    exact this.continuous
  have hint2 : ∀ k : ℤ, f k = AbsoluteGrothendieck.GaussFieldAbelConverse.zc p k * f 1 := by
    intro k
    let F' : ℤ_[p] →+ ℂ_[p] := AddMonoidHom.mk' f hadd
    have h1 : F' ((k : ℤ) • (1 : ℤ_[p])) = k • F' 1 := map_zsmul F' k 1
    rw [zsmul_one] at h1
    show F' (k : ℤ_[p]) = _
    rw [h1, zsmul_eq_mul, map_intCast]
    rfl
  have hd := PadicInt.denseRange_intCast (p := p)
  have hcl : IsClosed {a : ℤ_[p] | f a = AbsoluteGrothendieck.GaussFieldAbelConverse.zc p a * f 1} :=
    isClosed_eq hf (hzc.mul continuous_const)
  have := hd.induction_on (p := fun a => f a = AbsoluteGrothendieck.GaussFieldAbelConverse.zc p a * f 1) a hcl hint2
  simpa [f, E'] using this

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CP
