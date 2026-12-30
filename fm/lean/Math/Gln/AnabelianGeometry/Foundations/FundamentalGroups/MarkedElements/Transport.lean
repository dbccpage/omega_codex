import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace TypeZeroMarkedElements

open NrLE

theorem tr_s1 {D D' : Type} [Group D] [TopologicalSpace D] [Group D'] [TopologicalSpace D']
    (e : D ≃ₜ* D') (y : D') : e.symm.toMulEquiv.toMonoidHom y = e.symm y := rfl

theorem tr_s2 {D D' : Type} [Group D] [TopologicalSpace D] [Group D'] [TopologicalSpace D']
    (e : D ≃ₜ* D') (y : D) : e.toMulEquiv.toMonoidHom y = e y := rfl

theorem map_mem_topologicalClosure_of_map_le {D D' : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] (f : D →* D') (hf : Continuous f)
    (H : Subgroup D) (K : Subgroup D') (hHK : H.map f ≤ K) {y : D} (hy : y ∈ H.topologicalClosure) :
    f y ∈ K.topologicalClosure := by
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at hy ⊢
  exact map_mem_closure hf hy (fun z hz => hHK ⟨z, hz, rfl⟩)

theorem map_mem_Ga {D D' : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] (f : D →* D') (hf : Continuous f)
    {j : ℕ} {y : D} (hy : y ∈ ClosedLowerCentralTerm D j) : f y ∈ ClosedLowerCentralTerm D' j :=
  map_mem_topologicalClosure_of_map_le f hf _ _ (Subgroup.lowerCentralSeries.map f (j - 1)) hy

theorem mem_Ga_iff_symm_mem {D D' : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] (e : D ≃ₜ* D') (j : ℕ) (y : D') :
    y ∈ ClosedLowerCentralTerm D' j ↔ e.symm y ∈ ClosedLowerCentralTerm D j := by
  constructor
  · intro h; exact map_mem_Ga e.symm.toMulEquiv.toMonoidHom e.symm.continuous h
  · intro h
    have := map_mem_Ga e.toMulEquiv.toMonoidHom e.continuous h
    rwa [tr_s2, e.apply_symm_apply] at this

theorem tr_holds : HypothesesTransportAlongIso := by
  intro l _ D D' _ _ _ _ _ _ I _ x ch e h
  obtain ⟨h1, h2, hG, hC, hS, ⟨hc, hv, hg2⟩, hT, hO⟩ := h
  have hcs : Continuous (e.symm.toMulEquiv.toMonoidHom) := e.symm.continuous
  have hce : Continuous (e.toMulEquiv.toMonoidHom) := e.continuous
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    have hy' : e.symm y ≠ 1 := fun h0 => hy (by rw [← e.apply_symm_apply y, h0, map_one])
    obtain ⟨V, hV⟩ := h1 _ hy'
    refine ⟨⟨OpenSubgroup.comap e.symm.toMulEquiv.toMonoidHom hcs V.toOpenSubgroup,
      Subgroup.Normal.comap V.isNormal' _⟩, ?_⟩
    exact hV
  · intro V
    obtain ⟨k, hk⟩ := h2 ⟨OpenSubgroup.comap e.toMulEquiv.toMonoidHom hce V.toOpenSubgroup,
      Subgroup.Normal.comap V.isNormal' _⟩
    refine ⟨k, ?_⟩
    have := Subgroup.index_comap_of_surjective (V : Subgroup D') (f := e.toMulEquiv.toMonoidHom) e.surjective
    show Subgroup.index _ = _
    rw [← this]; exact hk
  · show (Subgroup.closure _).topologicalClosure = ⊤
    rw [eq_top_iff]
    intro y _
    have hy : e.symm y ∈ (Subgroup.closure (Set.range x)).topologicalClosure := by rw [hG]; trivial
    have := map_mem_topologicalClosure_of_map_le e.toMulEquiv.toMonoidHom hce _ (Subgroup.closure (Set.range fun i => e (x i))) ?_ hy
    · rwa [tr_s2, e.apply_symm_apply] at this
    · rw [MonoidHom.map_closure]
      apply Subgroup.closure_mono
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  · intro i z hz
    have hz' : e.symm z ∈ Subgroup.centralizer {x i} := by
      rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
      have := congrArg e.symm hz
      rwa [map_mul, map_mul, e.symm_apply_apply] at this
    have := map_mem_topologicalClosure_of_map_le e.toMulEquiv.toMonoidHom hce _ (Subgroup.zpowers (e (x i))) ?_ (hC i hz')
    · show z ∈ (Subgroup.zpowers _).topologicalClosure
      rwa [tr_s2, e.apply_symm_apply] at this
    · rw [MonoidHom.map_zpowers]; rfl
  · intro y hy
    have := hS (e.symm y) (fun j => (mem_Ga_iff_symm_mem e j y).1 (hy j))
    rw [← e.apply_symm_apply y, this, map_one]
  · intro i; exact (hc i).comp hcs
  · intro i m
    simp only [MonoidHom.comp_apply, tr_s1, e.symm_apply_apply]
    exact hv i m
  · intro y
    rw [mem_Ga_iff_symm_mem e 2 y, hg2]
    simp only [MonoidHom.comp_apply, tr_s1]
  · intro j hj y hy N hN hyN
    rw [mem_Ga_iff_symm_mem e] at hy hyN ⊢
    exact hT j hj _ hy N hN (by rw [map_pow] at hyN; exact hyN)
  · intro i V
    obtain ⟨k, hk⟩ := hO i ⟨OpenSubgroup.comap e.toMulEquiv.toMonoidHom hce V.toOpenSubgroup,
      Subgroup.Normal.comap V.isNormal' _⟩
    refine ⟨k, ?_⟩
    have : e (x i ^ l ^ k) ∈ (V : Subgroup D') := hk
    rwa [map_pow] at this

end TypeZeroMarkedElements
end G
end PadicSections
