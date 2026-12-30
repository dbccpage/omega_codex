import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.Existence

namespace AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {m : ℕ} {y : Fin m → K}
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {π : Geo K Ω →* F}

theorem as_prod (hc : Continuous π) (ho : ∀ δ : Geo K Ω, Out K y (δ : Ω ≃ₐ[RatFunc K] Ω) → π δ = 1)
    {δ : Fin (m + 1) → Geo K Ω} (h : IsInertiaGeneratingTuple K y δ) : (List.ofFn fun c : Fin (m + 1) => π (δ c)).prod = 1 := by
  have := as_kill π hc ho _ fun V hV => (h.2.2 V hV).1
  rwa [map_list_prod, List.map_ofFn] at this

theorem as_gen (hc : Continuous π) (hs : Function.Surjective π)
    (ho : ∀ δ : Geo K Ω, Out K y (δ : Ω ≃ₐ[RatFunc K] Ω) → π δ = 1)
    {δ : Fin (m + 1) → Geo K Ω} (h : IsInertiaGeneratingTuple K y δ) :
    (Subgroup.closure (Set.range fun c : Fin m => π (δ c.castSucc))).topologicalClosure = ⊤ := by
  refine as_dense _ fun N h1 h2 => ?_
  have h3 := (h.2.2 _ (as_adm π hc ho N h1 h2)).2
  have h4 := as_prod hc ho h
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at h4
  set H := Subgroup.closure (Set.range fun c : Fin m => π (δ c.castSucc))
  have h5 : ∀ c, π (δ c) ∈ H := fun c => by
    induction c using Fin.lastCases with
    | cast c => exact Subgroup.subset_closure ⟨c, rfl⟩
    | last =>
      rw [eq_inv_of_mul_eq_one_right h4]
      refine H.inv_mem (H.list_prod_mem fun a ha => ?_)
      obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).1 ha
      exact Subgroup.subset_closure ⟨c, rfl⟩
  have h6 : (⊤ : Subgroup (Geo K Ω)) ≤ (H ⊔ N).comap π := by
    rw [← h3]
    refine sup_le ((Subgroup.closure_le _).2 ?_) (Subgroup.comap_mono le_sup_right)
    rintro _ ⟨c, rfl⟩
    exact Subgroup.mem_sup_left (h5 c)
  refine top_unique fun f _ => ?_
  obtain ⟨γ, rfl⟩ := hs f
  exact h6 trivial

theorem as_lc {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group P] (q : G →* P)
    (h : IsOpen (q.ker : Set G)) : IsLocallyConstant q := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h1 : IsOpen ((fun u : G => x⁻¹ * u) ⁻¹' (q.ker : Set G)) := h.preimage (by fun_prop)
  filter_upwards [h1.mem_nhds (show x⁻¹ * x ∈ q.ker by rw [inv_mul_cancel]; exact one_mem _)] with u hu
  have h2 : q (x⁻¹ * u) = 1 := hu
  rw [map_mul, map_inv, inv_mul_eq_one] at h2
  exact h2.symm

theorem freeAll_castSucc_of_tup (hC : Cnt_Cut) (hG : Grp K y π) {δ : Fin (m + 1) → Geo K Ω} (h : IsInertiaGeneratingTuple K y δ) (hQ : Quo K Ω y) :
    ProfiniteSurfaceGroupLocal.FreeAll fun c : Fin m => π (δ c.castSucc) := by
  have := as_cpt (K := K) (Ω := Ω)
  refine hC F m _ (as_gen hG.1 hG.2.1 (fun δ h => (hG.2.2 δ).2 (as_out h)) h) fun G _ _ g hg => ?_
  obtain ⟨q, q1, q2⟩ := hQ G g hg
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨q', c1, c2⟩ := ge_fac π q hG.1 hG.2.1 (as_lc q q2.2.1).continuous fun γ hγ =>
    (fixesMaximalUnramifiedOutside_iff_mem_admissible γ).1 ((hG.2.2 γ).1 hγ) _ q2
  refine ⟨q', (IsLocallyConstant.iff_continuous _).2 c1, fun a => ?_⟩
  obtain ⟨γ, rfl⟩ := q1 a
  exact ⟨π γ, c2 γ⟩

theorem as_free (hC : Cnt_Cut) (hT : GeneratorsAndQuotients) : FreenessStatement := by
  intro K _ _ Ω _ _ _ _ _ m y F _ _ _ _ _ _ π hK hy hG
  obtain ⟨⟨δ, h⟩, hQ⟩ := hT K Ω m y hK hy
  exact ⟨fun c => δ c.castSucc, h.1, freeAll_castSucc_of_tup hC hG h hQ⟩

theorem as_mark (hC : Cnt_Cut) (hT : GeneratorsAndQuotients) (hN : Nu_Cut) : MarkingTheorem := by
  intro K _ _ Ω _ _ _ _ _ m y F _ _ _ _ _ _ π hK hy hG
  obtain ⟨⟨δ, h⟩, hQ⟩ := hT K Ω m y hK hy
  obtain ⟨ζ, ν, h1, h2, h3⟩ := hN K Ω m y δ hy h
  exact ⟨ζ, ν, h1, h3, as_pre _ (as_prod hG.1 (fun δ h => (hG.2.2 δ).2 (as_out h)) h2) (freeAll_castSucc_of_tup hC hG h2 hQ)⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
