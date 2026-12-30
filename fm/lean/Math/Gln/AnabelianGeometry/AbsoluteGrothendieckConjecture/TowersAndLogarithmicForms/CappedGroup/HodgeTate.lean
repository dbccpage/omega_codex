import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.SemilinearEigenfunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.Basic

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hodgeTate_of_surjective_equivariant₂ {G1 : Subgroup (padicAbsGaloisGroup p)} (hG : IsOpen (G1 : Set (padicAbsGaloisGroup p))) {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {E : Type} [Group E] [TopologicalSpace E]
    [T2Space E] (ρ : G1 →* MulAut F) (ρ' : G1 →* MulAut E) (π : F →* E) (hπ : Continuous π)
    (hs : Function.Surjective π) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z)) (hp : p ≠ 2)
    (hHT : HasHodgeTateHomology ρ) : HasHodgeTateHomology ρ' := by
  classical
  intro U' hU' φ hφ
  have hUo : IsOpen ((U'.comap π : Subgroup F) : Set F) := hU'.preimage hπ
  have hφ0 : isContinuousHomToCp p (U'.comap π) (fun u => φ ⟨π u, u.2⟩) :=
    ⟨hφ.1.comp ((hπ.comp continuous_subtype_val).subtype_mk _), fun u v => by
      have e : (⟨π ((u * v : U'.comap π) : F), (u * v).2⟩ : U') = ⟨π u, u.2⟩ * ⟨π v, v.2⟩ :=
        Subtype.ext (map_mul π _ _)
      exact (congrArg φ e).trans (hφ.2 _ _)⟩
  obtain ⟨n, c, ψ0, hφψ0⟩ := Submodule.mem_span_set'.1 (hHT _ hUo _ hφ0)
  have hψ0 := fun i => (ψ0 i).2.2
  choose k Hi hHio hHi using hψ0
  let ψ : Fin n → U'.comap π → ℂ_[p] := fun i => (ψ0 i).1
  have hψh : ∀ i, isContinuousHomToCp p _ (ψ i) := fun i => (ψ0 i).2.1
  have hφψ : ∀ u : U'.comap π, φ ⟨π u, u.2⟩ = ∑ i, c i * ψ i u := by
    intro u
    have := congrFun hφψ0 u
    rw [Finset.sum_apply] at this
    exact this.symm
  have hsur : ∀ u' : U', ∃ u : U'.comap π, u' = ⟨π u, u.2⟩ := by
    intro u'
    obtain ⟨u, hu⟩ := hs u'
    exact ⟨⟨u, by rw [Subgroup.mem_comap, hu]; exact u'.2⟩, Subtype.ext hu.symm⟩
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i1⟩⟩
  · have : φ = 0 := by
      funext u'
      obtain ⟨u, rfl⟩ := hsur u'
      rw [hφψ, Finset.univ_eq_empty, Finset.sum_empty]
      rfl
    rw [this]
    exact Submodule.zero_mem _
  let H : Subgroup (padicAbsGaloisGroup p) := G1 ⊓ ⨅ i, Hi i
  have hHo : IsOpen (H : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hG.inter (isOpen_iInter_of_finite hHio)
  have hE : ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ H → ∀ (u : U'.comap π) (hu : ρ σ (u : F) ∈ U'.comap π) (i : Fin n),
      ψ i ⟨ρ σ (u : F), hu⟩ = chi p σ ^ (k i) * (σ : padicAbsGaloisGroup p) • ψ i u := fun σ hσ u _ i =>
    (hHi i σ (Subgroup.mem_iInf.1 hσ.2 i) u).2
  have hK : ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ H → ∀ u : U'.comap π, ρ σ (u : F) ∈ U'.comap π := fun σ hσ u =>
    (hHi i1 σ (Subgroup.mem_iInf.1 hσ.2 i1) u).1
  have hcore := relation_mem_span_invariant_relations hp H hHo (X := {u : U'.comap π // π u = 1}) k (fun i x => ψ i x.1)
    (by
      intro σ hσ x
      have hu := hK ⟨σ, hσ.1⟩ hσ x.1
      refine ⟨⟨⟨_, hu⟩, ?_⟩, fun i => hE ⟨σ, hσ.1⟩ hσ x.1 hu i⟩
      show π (ρ ⟨σ, hσ.1⟩ (x.1 : F)) = 1
      rw [he, x.2, map_one]) _ c le_rfl
    (by
      intro x
      rw [← hφψ x.1]
      have h2 : (⟨π x.1, x.1.2⟩ : U') = 1 := Subtype.ext x.2
      rw [h2]
      have h3 := hφ.2 1 1
      rw [mul_one] at h3
      exact left_eq_add.1 h3)
  obtain ⟨m, f, gg, hsum⟩ := Submodule.mem_span_set'.1 hcore
  have hΨ : ∀ j : Fin m, isContinuousHomToCp p (U'.comap π) (fun u => ∑ i, (gg j).1 i * ψ i u) := by
    intro j
    refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hψh i).1, fun u v => ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hψh i).2, mul_add]
  have hdesc := fun j : Fin m => AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.exists_isHom_descend_of_vanishes_on_ker π hπ hs U' hU' _ (hΨ j)
    (fun u hu => (gg j).2.1 ⟨u, hu⟩)
  choose ψ' hψ'1 hψ'2 using hdesc
  have hk0 := fun j : Fin m => (gg j).2.2
  choose k0 hk01 hk02 using hk0
  have hφs : φ = ∑ j, f j • ψ' j := by
    funext u'
    obtain ⟨u, rfl⟩ := hsur u'
    rw [hφψ, Finset.sum_apply]
    have h3 : ∀ i, c i = ∑ j, f j * (gg j).1 i := by
      intro i
      rw [← hsum, Finset.sum_apply]
      rfl
    simp only [h3, Pi.smul_apply, smul_eq_mul, hψ'2, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hφs]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨hψ'1 j, k0 j, H, hHo, fun σ hσ u' => ?_⟩)
  obtain ⟨u, rfl⟩ := hsur u'
  have hρu := hK σ hσ u
  have h : ρ' σ (π u) ∈ U' := by rw [← he]; exact hρu
  refine ⟨h, ?_⟩
  have e1 : (⟨ρ' σ (π u), h⟩ : U') = ⟨π ((⟨ρ σ u, hρu⟩ : U'.comap π) : F), hρu⟩ :=
    Subtype.ext (he σ u).symm
  show ψ' j ⟨ρ' σ (π u), h⟩ = _
  rw [e1, hψ'2 j ⟨ρ σ u, hρu⟩, hψ'2 j u, absGalois_smul_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [absGalois_smul_mul₂, hk02 j σ hσ i, hE σ hσ u hρu i]
  by_cases hi : (gg j).1 i = 0
  · rw [hi, zero_mul, zero_mul, mul_zero]
  · rw [hk01 j i hi]
    ring

theorem hodgeTate_restrict_openSubgroup {G1 G2 : Subgroup (padicAbsGaloisGroup p)} (h : G2 ≤ G1) {F : Type} [Group F] [TopologicalSpace F]
    (U : Subgroup F) (hU : IsOpen (U : Set F)) (ρ : G1 →* MulAut F) (ρ' : G2 →* MulAut U)
    (he : ∀ (σ : G2) (u : U), ((ρ' σ u : U) : F) = ρ (Subgroup.inclusion h σ) u) (hHT : HasHodgeTateHomology ρ) : HasHodgeTateHomology ρ' := by
  intro V hV φ hφ
  have hVo : IsOpen ((V.map U.subtype : Subgroup F) : Set F) := by
    rw [Subgroup.coe_map]
    exact hU.isOpenMap_subtype_val _ hV
  have hm : ∀ v : V.map U.subtype, ∃ hu : (v : F) ∈ U, (⟨v, hu⟩ : U) ∈ V := by
    rintro ⟨_, w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  let b : V.map U.subtype → V := fun v => ⟨⟨v, (hm v).1⟩, (hm v).2⟩
  let a : V → V.map U.subtype := fun v => ⟨(v : U), ⟨v, v.2, rfl⟩⟩
  have hb : Continuous b := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have ha : Continuous a := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have h0 := hHT _ hVo (φ ∘ b) ⟨hφ.1.comp hb, fun u v => hφ.2 (b u) (b v)⟩
  have h1 := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] a) h0
  rw [Submodule.map_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨ψ, ⟨hψ, k, H, hH, hE⟩, rfl⟩
  refine ⟨⟨hψ.1.comp ha, fun u v => hψ.2 (a u) (a v)⟩, k, H, hH, fun σ hσ u => ?_⟩
  obtain ⟨hu, e⟩ := hE (Subgroup.inclusion h σ) hσ (a u)
  have hu' : ρ' σ (u : U) ∈ V := by
    obtain ⟨w, hw, hwe⟩ := hu
    have : w = ρ' σ (u : U) := Subtype.ext (hwe.trans (he σ u).symm)
    exact this ▸ hw
  refine ⟨hu', ?_⟩
  have e2 : a ⟨ρ' σ (u : U), hu'⟩ = ⟨_, hu⟩ := Subtype.ext (he σ u)
  show ψ (a ⟨ρ' σ (u : U), hu'⟩) = _
  rw [e2]
  exact e

end
end AbsoluteGrothendieck.CrossedProductTowers.GM
