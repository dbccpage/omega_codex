import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.ProPCompletion.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.FreeProPProduct
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}

theorem freeProduct_upf (hF : IsFreeProPBasis p ⊤ R b) : oneRelatorUniversal p (⊤ : Subgroup V) b 1 := by
  intro Q _ _ hQ z _
  exact hF Q hQ z

theorem freeProP_exists_hom_of_basis (hF : IsFreeProPBasis p ⊤ R b)
    (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (hP : ProP p P) (z : Fin R → P) :
    ∃ t : V →* P, Continuous t ∧ ∀ i, t (b i) = z i := by
  obtain ⟨t, ht, hk⟩ := dbl_lim p _ _ (freeProduct_upf p hF) P hP z (map_one _)
  exact ⟨dbl_ofTop t, ht.comp (continuous_id.subtype_mk _), fun i => by
    rw [dbl_ofTop_apply]; exact hk i⟩

theorem freeProP_hom_ext_of_basis (hF : IsFreeProPBasis p ⊤ R b)
    (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (hP : ProP p P) (t₁ t₂ : V →* P) (h₁ : Continuous t₁)
    (h₂ : Continuous t₂) (he : ∀ i, t₁ (b i) = t₂ (b i)) : t₁ = t₂ := by
  have h := dbl_uniq p _ _ (freeProduct_upf p hF) (map_one _) P hP (t₁.comp (⊤ : Subgroup V).subtype)
    (t₂.comp (⊤ : Subgroup V).subtype) (h₁.comp continuous_subtype_val)
    (h₂.comp continuous_subtype_val) (fun i => he i)
  ext d
  exact DFunLike.congr_fun h ⟨d, Subgroup.mem_top d⟩

theorem freeProP_hom_ext_quotient_of_basis (hF : IsFreeProPBasis p ⊤ R b) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : ProP p G) (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G))
    (t₁ t₂ : V →* G) (h₁ : Continuous t₁) (h₂ : Continuous t₂)
    (he : ∀ i, (t₁ (b i) : G ⧸ N) = t₂ (b i)) (v : V) : (t₁ v : G ⧸ N) = t₂ v := by
  have := (proP_quotient_finite_and_isPGroup p hG N hN).1
  have hu := (hF (G ⧸ N) (proP_quotient_finite_and_isPGroup p hG N hN).2 (fun i => (t₂ (b i) : G ⧸ N))).unique
    (y₁ := (QuotientGroup.mk' N).comp (t₁.comp (⊤ : Subgroup V).subtype))
    (y₂ := (QuotientGroup.mk' N).comp (t₂.comp (⊤ : Subgroup V).subtype))
    ⟨isLocallyConstant_mk_comp_of_continuous N hN t₁ h₁, fun i => he i⟩ ⟨isLocallyConstant_mk_comp_of_continuous N hN t₂ h₂, fun i => rfl⟩
  exact DFunLike.congr_fun hu ⟨v, Subgroup.mem_top v⟩

theorem freeProP_continuous_uncurry_of_basis {X : Type} [TopologicalSpace X] (hF : IsFreeProPBasis p ⊤ R b) {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : ProP p G) (E : X → V →* G) (hE : ∀ x, Continuous (E x))
    (hb : ∀ i, Continuous fun x => E x (b i)) : Continuous fun q : X × V => E q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x0, v0⟩ U hU
  have hV : {w : G | E x0 v0 * w ∈ U} ∈ 𝓝 (1 : G) :=
    (continuous_const_mul (E x0 v0)).continuousAt.preimage_mem_nhds (by rw [mul_one]; exact hU)
  obtain ⟨N, hNo, hNn, hNU⟩ := exists_open_normal_subset_of_mem_nhds _ hV
  have hlc := isLocallyConstant_quotientGroup_mk N hNo
  have hA : ∀ i, ∀ᶠ x in 𝓝 x0, (E x (b i) : G ⧸ N) = E x0 (b i) := fun i =>
    ((hlc.comp_continuous (hb i)).isOpen_fiber _).mem_nhds rfl
  have hA' : {x | ∀ i, (E x (b i) : G ⧸ N) = E x0 (b i)} ∈ 𝓝 x0 := Filter.eventually_all.2 hA
  have hB : {v | (E x0 v : G ⧸ N) = E x0 v0} ∈ 𝓝 v0 :=
    ((hlc.comp_continuous (hE x0)).isOpen_fiber _).mem_nhds rfl
  refine Filter.mem_map.2 (Filter.mem_of_superset (prod_mem_nhds hA' hB) ?_)
  rintro ⟨x, v⟩ ⟨hx, hv⟩
  have h1 : (E x v : G ⧸ N) = E x0 v0 :=
    (freeProP_hom_ext_quotient_of_basis p hF hG N hNo (E x) (E x0) (hE x) (hE x0) hx v).trans hv
  have h2 := hNU (QuotientGroup.eq.1 h1.symm)
  simp only [Set.mem_ofPred_eq, mul_inv_cancel_left] at h2
  exact h2
end

def mulAutHomOfEndFamily {H G : Type} [Group H] [Group G] (E : H → G →* G) (h1 : E 1 = MonoidHom.id G)
    (hm : ∀ σ τ, E (σ * τ) = (E σ).comp (E τ)) : H →* MulAut G where
  toFun σ :=
    { toFun := E σ
      invFun := E σ⁻¹
      left_inv := fun v => by
        have := DFunLike.congr_fun (hm σ⁻¹ σ) v
        rw [inv_mul_cancel, h1] at this
        exact this.symm
      right_inv := fun v => by
        have := DFunLike.congr_fun (hm σ σ⁻¹) v
        rw [mul_inv_cancel, h1] at this
        exact this.symm
      map_mul' := map_mul (E σ) }
  map_one' := by
    ext v
    exact DFunLike.congr_fun h1 v
  map_mul' σ τ := by
    ext v
    exact DFunLike.congr_fun (hm σ τ) v

theorem mulAutHomOfEndFamily_apply {H G : Type} [Group H] [Group G] (E : H → G →* G) (h1 : E 1 = MonoidHom.id G)
    (hm : ∀ σ τ, E (σ * τ) = (E σ).comp (E τ)) (σ : H) (v : G) : mulAutHomOfEndFamily E h1 hm σ v = E σ v := rfl

theorem fin_add_succ_castAdd_or_natAdd_or_last {R1 R2 : ℕ} (k : Fin (R1 + R2 + 1)) :
    (∃ i, k = Fin.castSucc (Fin.castAdd R2 i)) ∨ (∃ i, k = Fin.castSucc (Fin.natAdd R1 i)) ∨
      k = Fin.last _ := by
  induction k using Fin.lastCases with
  | last => exact Or.inr (Or.inr rfl)
  | cast k =>
    induction k using Fin.addCases with
    | left i => exact Or.inl ⟨i, rfl⟩
    | right i => exact Or.inr (Or.inl ⟨i, rfl⟩)

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.FreeProPProduct
