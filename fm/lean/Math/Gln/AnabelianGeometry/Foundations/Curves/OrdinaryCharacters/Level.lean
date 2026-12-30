import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.Statement
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.Reduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

variable {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]

theorem mem_levelStabilizer_iff (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X) (J : Set X) (g : G) :
    g ∈ Sab d ρ J ↔ d g = 1 ∧ ∀ x ∈ J, ρ g x = x := by
  simp only [Sab, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.mem_ker,
    MulAction.mem_stabilizer_iff]
  rfl

theorem ringAut_hom_mul_apply (ρ : G →* RingAut X) (a b : G) (y : X) : ρ (a * b) y = ρ a (ρ b y) := by
  rw [map_mul]; rfl

end PadicSections.G.Mv

namespace PadicSections.G.Mv

theorem finite_orbit_range {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]
    (l : ℕ) (hl : l ≠ 0) (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X) (y : X)
    (hidx : ∃ a : ℕ, (Sab d ρ (({y} : Finset X) : Set X)).relIndex d.ker = l ^ a)
    (hK : ∃ K₁ : IntermediateField K k, FiniteDimensional K K₁ ∧
      ∀ σ : k ≃ₐ[K] k, (∀ c ∈ K₁, σ c = c) → ∃ g : G, d g = σ ∧ ∀ x ∈ ({y} : Finset X), ρ g x = x) :
    (Set.range (fun g : G => ρ g y)).Finite := by
  obtain ⟨a, ha⟩ := hidx
  obtain ⟨K₁, hfd, hs⟩ := hK
  set H := Sab d ρ (({y} : Finset X) : Set X) with hH
  have hfi : (H.subgroupOf d.ker).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff]
    have : H.relIndex d.ker ≠ 0 := by rw [ha]; exact pow_ne_zero _ hl
    exact this
  let res : G → (K₁ →ₐ[K] k) := fun g => ((d g : k ≃ₐ[K] k) : k →ₐ[K] k).comp K₁.val
  let F : (K₁ →ₐ[K] k) × (d.ker ⧸ H.subgroupOf d.ker) → X := fun eq =>
    if h : ∃ g, res g = eq.1 then ρ (Classical.choose h) (ρ ((eq.2.out : d.ker) : G) y) else y
  apply Set.Finite.subset (Set.finite_range F)
  rintro _ ⟨g, rfl⟩
  have hex : ∃ g', res g' = res g := ⟨g, rfl⟩
  set g₀ := Classical.choose hex with hg₀
  have hg₀r : res g₀ = res g := Classical.choose_spec hex
  have hfix : ∀ c ∈ K₁, (d (g₀⁻¹ * g)) c = c := by
    intro c hc
    have h1 := congrArg (fun f : K₁ →ₐ[K] k => f ⟨c, hc⟩) hg₀r
    simp only [res, AlgHom.comp_apply, IntermediateField.val_mk, AlgEquiv.coe_toAlgHom] at h1
    rw [map_mul, map_inv, AlgEquiv.mul_apply, ← h1]
    exact AlgEquiv.symm_apply_apply _ _
  obtain ⟨g', hg'd, hg'y⟩ := hs _ hfix
  have hg'y' : ρ g' y = y := hg'y y (by simp)
  set n := g₀⁻¹ * g * g'⁻¹ with hn
  have hnk : n ∈ d.ker := by
    rw [MonoidHom.mem_ker, hn, map_mul, map_inv, hg'd]; group
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf d.ker) (⟨n, hnk⟩ : d.ker)
  have hhH : ((h : d.ker) : G) ∈ H := Subgroup.mem_subgroupOf.mp h.2
  have hhy : ρ ((h : d.ker) : G) y = y := ((mem_levelStabilizer_iff d ρ _ _).mp hhH).2 y (by simp)
  refine ⟨(res g, ((⟨n, hnk⟩ : d.ker) : d.ker ⧸ H.subgroupOf d.ker)), ?_⟩
  simp only [F, dif_pos hex]
  rw [← hg₀, hh]
  have hg : g = g₀ * n * g' := by rw [hn]; group
  conv_rhs => rw [hg, ringAut_hom_mul_apply, hg'y', ringAut_hom_mul_apply]
  simp only [Subgroup.coe_mul, ringAut_hom_mul_apply, hhy]

end PadicSections.G.Mv

namespace PadicSections.G.Mv

theorem normalLevelBelowFiniteSet_holds : NormalLevelBelowFiniteSet := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK J₀
  have hT := hOK.2.1
  have hfin : ∀ y : 𝒯.T', (Set.range fun g : 𝒯.Pg => 𝒯.ρ' g y).Finite := fun y => by
    obtain ⟨_, hidx, _, _, hK⟩ := hT.2 {y}
    exact finite_orbit_range l (Fact.out : l.Prime).ne_zero _ _ y hidx hK
  let J : Finset 𝒯.T' := J₀.biUnion (fun y => (hfin y).toFinset)
  have hsub : (J₀ : Set 𝒯.T') ⊆ (J : Set 𝒯.T') := by
    intro y hy
    simp only [Finset.mem_coe] at hy ⊢
    exact Finset.mem_biUnion.mpr ⟨y, hy, (Set.Finite.mem_toFinset _).mpr ⟨1, by simp⟩⟩
  refine ⟨Sab 𝒯.d 𝒯.ρ' (J : Set 𝒯.T'), ⟨J, rfl⟩, levelStabilizer_antitone _ _ hsub, ⟨fun n hn h => ?_⟩⟩
  rw [mem_levelStabilizer_iff] at hn ⊢
  refine ⟨by simp [map_mul, hn.1], fun x hx => ?_⟩
  simp only [Finset.mem_coe, J, Finset.mem_biUnion, Set.Finite.mem_toFinset] at hx
  obtain ⟨y, hy, g₀, rfl⟩ := hx
  have hmem : 𝒯.ρ' (h⁻¹ * g₀) y ∈ (J : Set 𝒯.T') := by
    simp only [Finset.mem_coe, J, Finset.mem_biUnion, Set.Finite.mem_toFinset]
    exact ⟨y, hy, h⁻¹ * g₀, rfl⟩
  have h2 := hn.2 _ hmem
  rw [ringAut_hom_mul_apply, ringAut_hom_mul_apply, ← ringAut_hom_mul_apply 𝒯.ρ' h⁻¹ g₀, h2,
    ← ringAut_hom_mul_apply, mul_inv_cancel_left]

end PadicSections.G.Mv
