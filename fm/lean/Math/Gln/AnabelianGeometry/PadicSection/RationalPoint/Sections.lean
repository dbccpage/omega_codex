import Gln.AnabelianGeometry.PadicSection.RationalPoint.Statements
import Gln.AnabelianGeometry.PadicSection.Basic.Sections

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {B : Constants X} {S : X.Cover} {σ τ : X.Galois}
  {w : ValuationSubring X.Ω}

namespace Sections

theorem exists_descent {A H E : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group H]
    [TopologicalSpace H] [T2Space H] [Group E] [TopologicalSpace E] (r : A →* H) (f : A →* E)
    (hr : Continuous r) (hs : Function.Surjective r) (hf : Continuous f) (h : r.ker ≤ f.ker) :
    ∃ t : H →* E, Continuous t ∧ ∀ a, t (r a) = f a := by
  have ht (a : A) : r.liftOfSurjective hs ⟨f, h⟩ (r a) = f a := by simp
  exact ⟨_, (hr.isClosedMap.isQuotientMap hr hs).continuous_iff.2 (hf.congr fun a => (ht a).symm), ht⟩

theorem res_eq (h : ∀ a : X.Ω, IsAlgebraic X.k a → σ a = τ a) : B.res σ = B.res τ :=
  Subtype.ext <| AlgEquiv.ext fun a => B.ι.injective <| by
    rw [B.ι_res, B.ι_res, h _ ((B.isAlgebraic_iff _).2 ⟨a, rfl⟩)]

theorem exists_res_eq (hS : X.IsSection S) (γ : B.Γ) : ∃ σ ∈ S.fixingSubgroup, B.res σ = γ := by
  obtain ⟨τ, rfl⟩ := B.surjective γ
  exact (hS.exists_eqOn τ).imp fun σ h => ⟨h.1, res_eq h.2⟩

variable (G : FundamentalGroup B)

theorem proj_of_inertial (hw : IsPlace X.k w) (h : Inertial w σ) : G.proj σ = 1 :=
  G.ker.ge ⟨⟨σ, ((inertial_iff hw).1 h).2⟩, subset_proPKernel _ ⟨w, Set.notMem_empty w, hw, h⟩, rfl⟩

theorem proj_of_smul_eq (hw : IsPlace X.k w) (h : σ • w = w) (hσ : B.res σ = 1) : G.proj σ = 1 :=
  proj_of_inertial G hw ((inertial_iff hw).2 ⟨h, B.ker.le hσ⟩)

theorem fixingSubgroup_le_ker : X.universalCover.fixingSubgroup ≤ G.proj.ker := by
  have h := InfiniteGalois.fixingSubgroup_fixedField
    ⟨G.proj.ker, isClosed_singleton.preimage G.continuous⟩
  exact (le_iff_fixingSubgroup_le.1 (le_universalCover_iff.2 fun w σ hw hσ =>
    h.ge (proj_of_inertial G hw hσ))).trans h.le

theorem exists_section (hS : X.IsSection S) : ∃ s : B.Γ →* G.E, Continuous s ∧
    (∀ γ, G.M.π (s γ) = γ) ∧ ∀ σ ∈ S.fixingSubgroup, s (B.res σ) = G.proj σ := by
  have : CompactSpace S.fixingSubgroup :=
    isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed S).isCompact
  have hr : Function.Surjective (B.res.comp S.fixingSubgroup.subtype) := fun γ =>
    let ⟨σ, hσ, h⟩ := exists_res_eq hS γ; ⟨⟨σ, hσ⟩, h⟩
  obtain ⟨s, hs, h⟩ := exists_descent _ (G.proj.comp S.fixingSubgroup.subtype)
    (B.continuous.comp continuous_subtype_val) hr (G.continuous.comp continuous_subtype_val)
    fun σ hσ => fixingSubgroup_le_ker G (hS.sup ▸ mem_fixingSubgroup_sup.2 ⟨σ.2, B.ker.le hσ⟩)
  exact ⟨s, hs, hr.forall.2 fun σ => (congrArg G.M.π (h σ)).trans (G.π_proj σ), fun σ hσ => h ⟨σ, hσ⟩⟩

theorem isProPoint_iff : IsProPoint X S w ↔
    IsPlace X.k w ∧ ∀ σ ∈ S.fixingSubgroup, G.proj σ ∈ (decomposition X w).map G.proj := by
  have h (σ : X.Galois) : G.proj σ ∈ (decomposition X w).map G.proj ↔
      ∃ τ : X.Galois, τ • w = w ∧ τ⁻¹ * σ ∈ proKernel X ∅ := by
    simp only [← G.ker, Subgroup.mem_map, MulAction.mem_stabilizer_iff, MonoidHom.mem_ker, map_mul,
      map_inv, inv_mul_eq_one]
  simp only [h]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem decomposition_eq (hS : X.IsSection S) (h : IsProPoint X S w) :
    (∀ γ, ∃ τ : X.Galois, τ • w = w ∧ B.res τ = γ) ∧
      (decomposition X w).map G.proj = S.fixingSubgroup.map G.proj := by
  obtain ⟨hw, h⟩ := (isProPoint_iff G).1 h
  have key (γ : B.Γ) :
      ∃ τ ∈ decomposition X w, B.res τ = γ ∧ G.proj τ ∈ S.fixingSubgroup.map G.proj := by
    obtain ⟨σ, hσ, rfl⟩ := exists_res_eq hS γ
    obtain ⟨τ, hτ, e⟩ := h σ hσ
    exact ⟨τ, hτ, by rw [← G.π_proj, e, G.π_proj], σ, hσ, e.symm⟩
  refine ⟨fun γ => (key γ).imp fun τ h => ⟨h.1, h.2.1⟩, le_antisymm ?_ (Subgroup.map_le_iff_le_comap.2 h)⟩
  rintro _ ⟨δ, hδ, rfl⟩
  obtain ⟨τ, hτ, e, hm⟩ := key (B.res δ)
  have := proj_of_smul_eq G hw ((decomposition X w).mul_mem (inv_mem hτ) hδ) (by simp [e])
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this ▸ hm

theorem exists_neighbourhood {s : B.Γ →* G.E} (hs : Continuous s)
    (hsS : ∀ σ ∈ S.fixingSubgroup, s (B.res σ) = G.proj σ) (N : Subgroup G.E) [N.Normal]
    (hN : IsOpen (N : Set G.E)) :
    ∃ Y ≤ S, FiniteDimensional X.F Y ∧ ∀ σ ∈ Y.fixingSubgroup, (s (B.res σ))⁻¹ * G.proj σ ∈ N := by
  let W := ((QuotientGroup.mk' N).comp (s.comp B.res)).eqLocus ((QuotientGroup.mk' N).comp G.proj)
  have hW (σ : X.Galois) : σ ∈ W ↔ (s (B.res σ))⁻¹ * G.proj σ ∈ N := QuotientGroup.eq
  have ho : IsOpen (W : Set X.Galois) := by
    convert hN.preimage ((hs.comp B.continuous).inv.mul G.continuous) using 1
    exact Set.ext hW
  have h : (IntermediateField.fixedField W).fixingSubgroup = W :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨W, W.isClosed_of_isOpen ho⟩
  refine ⟨.fixedField W, le_iff_fixingSubgroup_le.2 fun σ hσ => h.ge ((hW σ).2 ?_),
    (InfiniteGalois.isOpen_iff_finite _).1 (by rwa [h]), fun σ hσ => (hW σ).1 (h.le hσ)⟩
  simp [hsS σ hσ]

theorem exists_tame_section {Y : X.Cover} (hY : Y ⊓ X.geometric = ⊥) (h : X.IndexPrimeTo p Y) :
    ∃ (H : Subgroup B.Γ) (t : H →* G.E) (z : ValuationSubring X.Ω), IsOpen (H : Set B.Γ) ∧
      ¬ p ∣ H.index ∧ Continuous t ∧ IsPlace X.k z ∧
      ∀ γ : H, ∃ δ ∈ Y.fixingSubgroup, δ • z = z ∧ B.res δ = γ ∧ G.proj δ = t γ := by
  obtain ⟨K, hK, hp, z, hz⟩ := h
  let A := Y.fixingSubgroup ⊓ decomposition X z
  have hA : IsCompact (A : Set X.Galois) :=
    ((InfiniteGalois.fixingSubgroup_isClosed Y).inter (isClosed_stabilizer z)).isCompact
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hle : K.fixingSubgroup ≤ (A.map B.res).comap B.res := fun σ hσ => by
    obtain ⟨δ, hδ, h₁, h₂⟩ := hz.exists_smul_eq (σ := σ) (by rwa [sup_inf_normal hK, hY, bot_sup_eq])
    exact ⟨δ, ⟨(mem_fixingSubgroup_sup.1 hδ).1, h₁⟩, res_eq h₂⟩
  have hi : ¬ p ∣ (A.map B.res).index := fun h => hp <| h.trans <| by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      ← Subgroup.index_comap_of_surjective _ B.surjective]
    exact Subgroup.index_dvd_of_le hle
  have : (A.map B.res).FiniteIndex := ⟨fun h => hi (h ▸ dvd_zero p)⟩
  obtain ⟨t, ht, h⟩ := exists_descent (B.res.subgroupMap A) (G.proj.comp A.subtype)
    ((B.continuous.comp continuous_subtype_val).subtype_mk _) (B.res.subgroupMap_surjective A)
    (G.continuous.comp continuous_subtype_val)
    fun δ hδ => proj_of_smul_eq G hz.isPlace δ.2.2 (congrArg Subtype.val hδ)
  exact ⟨_, t, z, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (hA.image B.continuous).isClosed, hi,
    ht, hz.isPlace, (B.res.subgroupMap_surjective A).forall.2 fun δ =>
      ⟨δ, δ.2.1, δ.2.2, rfl, (h δ).symm⟩⟩

theorem isHodgeTateOver_range (hT : TameLimitStep) (hp : p ≠ 2) (C : ConfigurationGroup G)
    (hS : X.IsSection S) (h : X.NeighbourhoodsPrimeTo p S) {s : B.Γ →* G.E} (hs : Continuous s)
    (hπ : ∀ γ, G.M.π (s γ) = γ) (hsS : ∀ σ ∈ S.fixingSubgroup, s (B.res σ) = G.proj σ) :
    IsHodgeTateOver C.U s.range := by
  refine hT p _ _ _ _ _ _ G.M C.U s hp G.two_le B.isOpen hs hπ fun N _ hN => ?_
  obtain ⟨Y, hYS, hY, hYN⟩ := exists_neighbourhood G hs hsS N hN
  obtain ⟨H, t, z, hH, hi, ht, hz, hδ⟩ := exists_tame_section G (hS.inf_eq_bot hYS) (h Y hYS hY)
  choose δ hδY hδz hres hproj using hδ
  refine ⟨H, t, hH, hi, ht, fun γ => by rw [← hproj, G.π_proj, hres], fun γ => ?_,
    fun V hV φ hφ => Submodule.span_mono ?_ (C.isHodgeTateOver z hz V hV φ hφ)⟩
  · rw [← hproj, ← hres]
    exact hYN _ (hδY γ)
  · rintro ψ ⟨hψ, k, O, hk, hO, hψO⟩
    exact ⟨hψ, k, O, hk, hO, fun e he ⟨γ, hγ⟩ => hψO e he ⟨δ γ, hδz γ, (hproj γ).trans hγ⟩⟩

end Sections
end MainClauses.AnabelianReciprocity.PadicSection.Point
