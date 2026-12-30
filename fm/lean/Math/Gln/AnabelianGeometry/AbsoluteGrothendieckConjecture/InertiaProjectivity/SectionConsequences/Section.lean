import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem proP_ind {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Group K] [TopologicalSpace K]
    (j : K →* G) (hj : Topology.IsInducing j) (hP : ProP p G) : ProP p K := by
  intro N hNo _
  obtain ⟨t, ht, htN⟩ := hj.isOpen_iff.mp hNo
  have h1 : (1 : G) ∈ t := by
    have : (1 : K) ∈ (j ⁻¹' t) := by rw [htN]; exact N.one_mem
    simpa using this
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ht h1
  obtain ⟨n, hn⟩ := hP (M : Subgroup G) M.isOpen' M.isNormal'
  have hle : (M : Subgroup G).comap j ≤ N := by
    intro x hx
    have : x ∈ j ⁻¹' t := hM hx
    rwa [htN] at this
  have hd1 : N.index ∣ ((M : Subgroup G).comap j).index := Subgroup.index_dvd_of_le hle
  have hd2 : ((M : Subgroup G).comap j).index ∣ (M : Subgroup G).index := by
    rw [Subgroup.index_comap]
    have := M.isNormal'
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (hn ▸ hd1.trans hd2)
  exact ⟨m, hm⟩

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E]

theorem conj_padicPower_eq_padicPower_chi_mul (π : E →* H0) (z : E) (ee : Multiplicative ℤ_[p] →* E)
    (hee : Continuous ee) (h1 : ee (Multiplicative.ofAdd 1) = z) (g : E)
    (hg : g * z * g⁻¹ = ee (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (π g : padicInertiaSubgroup p)))) (a : ℤ_[p]) :
    g * ee (Multiplicative.ofAdd a) * g⁻¹ =
      ee (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (π g : padicInertiaSubgroup p) * a)) := by
  have hc : Continuous (MulAut.conj g) := by
    have : ⇑(MulAut.conj g) = fun y => g * y * g⁻¹ := by funext y; simp
    rw [this]; exact (continuous_const.mul continuous_id).mul continuous_const
  have h := grp_loc_ext p (MulAut.conj g) hc ee hee (inertiaCyclotomicCharVal p (π g : padicInertiaSubgroup p)) 1 (by
    rw [MulAut.conj_apply, h1, hg]; group) a
  rw [MulAut.conj_apply] at h
  rw [h]; group

def cyclotomicNormalizer (π : E →* H0) (z : E) (ee : Multiplicative ℤ_[p] →* E)
    (hee : Continuous ee) (h1 : ee (Multiplicative.ofAdd 1) = z) : Subgroup E where
  carrier := {g | g * z * g⁻¹ = ee (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (π g : padicInertiaSubgroup p)))}
  one_mem' := by
    show 1 * z * 1⁻¹ = ee (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (π 1 : padicInertiaSubgroup p)))
    rw [map_one, grp_loc_chi_one, h1]; group
  mul_mem' := by
    intro g h hg hh
    show g * h * z * (g * h)⁻¹ = ee (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (π (g * h) : padicInertiaSubgroup p)))
    have e1 : g * h * z * (g * h)⁻¹ = g * (h * z * h⁻¹) * g⁻¹ := by group
    rw [e1, hh, conj_padicPower_eq_padicPower_chi_mul p π z ee hee h1 g hg, map_mul π g h, grp_loc_chi_mul]
  inv_mem' := by
    intro g hg
    show g⁻¹ * z * g⁻¹⁻¹ = ee (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (π g⁻¹ : padicInertiaSubgroup p)))
    have h2 := conj_padicPower_eq_padicPower_chi_mul p π z ee hee h1 g hg (inertiaCyclotomicCharVal p (π g⁻¹ : padicInertiaSubgroup p))
    rw [map_inv, grp_loc_chi_inv, h1] at h2
    rw [map_inv, ← h2]; group
end

theorem twistedActionsComparison_of_inertiaProjectiveProP (hP : InertiaProjectiveProP p) : SecAuxiliaryStatement p := by
  intro H0 E _ _ _ _ _ _ π n x hH0 hπ hsurj hPk hM c
  obtain ⟨e, he, he1, hconj⟩ := hM c
  let ee : Multiplicative ℤ_[p] →* E := π.ker.subtype.comp e
  have hee : Continuous ee := continuous_subtype_val.comp he
  have hee1 : ee (Multiplicative.ofAdd 1) = (x c : E) := by
    show ((e (Multiplicative.ofAdd 1) : π.ker) : E) = _
    rw [he1]
  let Ec := cyclotomicNormalizer p π (x c : E) ee hee hee1
  have hchi : Continuous fun g : E => inertiaCyclotomicCharVal p (π g : padicInertiaSubgroup p) :=
    (inertiaCyclotomicChar_cont (p := p)).comp (continuous_subtype_val.comp hπ)
  have hcl : IsClosed (Ec : Set E) :=
    isClosed_eq ((continuous_id.mul continuous_const).mul continuous_inv)
      (hee.comp (continuous_ofAdd.comp hchi))
  have : CompactSpace Ec := isCompact_iff_compactSpace.mp hcl.isCompact
  let πc : Ec →* H0 := π.comp Ec.subtype
  have hπc : Continuous πc := hπ.comp continuous_subtype_val
  have hsc : Function.Surjective πc := by
    intro σ
    obtain ⟨g, rfl⟩ := hsurj σ
    obtain ⟨f, hf⟩ := hconj g
    have hfk : π (f : E) = 1 := f.2
    have hpg : π ((f : E)⁻¹ * g) = π g := by rw [map_mul, map_inv, hfk, inv_one, one_mul]
    refine ⟨⟨(f : E)⁻¹ * g, ?_⟩, hpg⟩
    show (f : E)⁻¹ * g * (x c : E) * ((f : E)⁻¹ * g)⁻¹ =
      ee (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (π ((f : E)⁻¹ * g) : padicInertiaSubgroup p)))
    rw [hpg]
    have e2 : (f : E)⁻¹ * g * (x c : E) * ((f : E)⁻¹ * g)⁻¹ =
        (f : E)⁻¹ * (g * (x c : E) * g⁻¹) * f := by group
    rw [e2, hf]
    show _ = ((e _ : π.ker) : E)
    group
  let j : πc.ker →* π.ker := (Ec.subtype.comp πc.ker.subtype).codRestrict π.ker (fun g => g.2)
  have hj : Topology.IsInducing j := by
    refine (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).mp ?_
    have h2 : Topology.IsInducing ((Subtype.val : Ec → E) ∘ (Subtype.val : πc.ker → Ec)) :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    exact h2
  have hkc : IsClosed (π.ker : Set E) := isClosed_singleton.preimage hπ
  have : CompactSpace π.ker := isCompact_iff_compactSpace.mp hkc.isCompact
  obtain ⟨s0, hs0c, hs0⟩ := hP H0 Ec πc hH0 hπc hsc (proP_ind p j hj hPk)
  let s : H0 →* E := Ec.subtype.comp s0
  have hsc' : Continuous s := continuous_subtype_val.comp hs0c
  have hs : ∀ σ, π (s σ) = σ := hs0
  let ρ : H0 →* MulAut π.ker := MulAut.conjNormal.comp s
  have hρ : ∀ σ (f : π.ker), ((ρ σ f : π.ker) : E) = s σ * f * (s σ)⁻¹ := fun σ f =>
    MulAut.conjNormal_apply _ _
  refine ⟨ρ, ⟨s, hsc', hs, hρ⟩, ?_, ?_, ?_⟩
  · show Continuous fun q : H0 × π.ker => ρ q.1 q.2
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ fun q : H0 × π.ker => ρ q.1 q.2) =
        fun q => s q.1 * q.2 * (s q.1)⁻¹ := by
      funext q; exact hρ q.1 q.2
    rw [this]
    exact ((hsc'.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
      (hsc'.comp continuous_fst).inv
  · intro c'
    obtain ⟨e', he', he'1, hc'⟩ := hM c'
    refine ⟨e', he', he'1, fun σ => ?_⟩
    obtain ⟨f, hf⟩ := hc' (s σ)
    refine ⟨f, Subtype.ext ?_⟩
    rw [hρ, hf, hs]
    simp
  · refine ⟨e, he, he1, fun σ => Subtype.ext ?_⟩
    rw [hρ]
    have h : s σ * (x c : E) * (s σ)⁻¹ =
        ee (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (π (s σ) : padicInertiaSubgroup p))) := (s0 σ).2
    rw [hs] at h
    exact h

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences
