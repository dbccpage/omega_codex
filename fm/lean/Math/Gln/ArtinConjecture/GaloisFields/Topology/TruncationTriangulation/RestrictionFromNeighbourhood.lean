import Gln.ArtinConjecture.GaloisFields.Topology.TruncationTriangulation.OrbitRepresentatives
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TriangulationFreenessSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

omit [NumberField K] in
theorem inv_mulVec_mulVec_self (g : GL (Fin N) K) (v : Fin N → K) : (g⁻¹).val *ᵥ (g.val *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

omit [NumberField K] in
theorem mulVec_inv_mulVec_self (g : GL (Fin N) K) (v : Fin N → K) : g.val *ᵥ ((g⁻¹).val *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem short_vertexAction_iff (X : Setup K N) (hstd : X.Std) (c : ℝ) (g : GL (Fin N) K) (z : X.Z) :
    X.Short c (X.vertexAction₂ g z) ↔ X.Short c z := by
  constructor
  · rintro ⟨v, hv0, hvl, hvn⟩
    refine ⟨(g⁻¹).val *ᵥ v, fun h => hv0 (by rw [← mulVec_inv_mulVec_self g v, h, Matrix.mulVec_zero]), ?_, ?_⟩
    · have h1 := ArtinGaloisProofs.z4trunc.inLat_smul (X := X) hstd g⁻¹ hvl
      have h2 : (((X.vertexAction₂ g z).2.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = iK K N g • z.2 := QuotientGroup.out_eq' _
      rw [h2, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at h1
      exact h1
    · rw [← scaleFreeLength_vact]; exact hvn
  · rintro ⟨w, hw0, hwl, hwn⟩
    refine ⟨g.val *ᵥ w, fun h => hw0 (by rw [← inv_mulVec_mulVec_self g w, h, Matrix.mulVec_zero]), ?_, ?_⟩
    · have h1 := ArtinGaloisProofs.z4trunc.inLat_smul (X := X) hstd g hwl
      rw [QuotientGroup.out_eq'] at h1
      exact h1
    · rw [scaleFreeLength_vact, inv_mulVec_mulVec_self]; exact hwn

theorem meets_tr (X : Setup K N) (hstd : X.Std) (c : ℝ) {d : ℕ} (g : GL (Fin N) K) {σ : Fin d → X.Z}
    (h : MeetsT X c σ) : MeetsT X c (tr X g σ) := by
  obtain ⟨t, ht0, i, hti, hS⟩ := h
  refine ⟨t, ht0, i, hti, ?_⟩
  have e : (∑ j, t j • (tr X g σ j).1, (tr X g σ i).2) = X.vertexAction₂ g (∑ j, t j • (σ j).1, (σ i).2) := by
    refine Prod.ext ?_ rfl
    show ∑ j, t j • X.act g (σ j).1 = X.act g (∑ j, t j • (σ j).1)
    simp only [← ArtinGaloisProofs.z6quo.coneActionLinear_apply, map_sum, map_smul]
  rw [e, short_vertexAction_iff X hstd]
  exact hS

theorem meets_tr_iff (X : Setup K N) (hstd : X.Std) (c : ℝ) {d : ℕ} (g : GL (Fin N) K) (σ : Fin d → X.Z) :
    MeetsT X c (tr X g σ) ↔ MeetsT X c σ := by
  refine ⟨fun h => ?_, meets_tr X hstd c g⟩
  have := meets_tr X hstd c g⁻¹ h
  rwa [tr_tr, inv_mul_cancel, tr_one] at this

theorem meets_face (X : Setup K N) (c : ℝ) {d n : ℕ} (e : d = n + 1) (σ : Fin d → X.Z) (k : Fin (n + 1))
    (h : MeetsT X c (fun a => σ (e ▸ k.succAbove a))) : MeetsT X c σ := by
  subst e
  obtain ⟨t, ht0, i, hti, hS⟩ := h
  refine ⟨Fin.insertNth k 0 t, fun j => ?_, k.succAbove i, by simpa using hti, ?_⟩
  · induction j using Fin.succAboveCases k with
    | x => simp
    | p j => simpa using ht0 j
  · rw [Fin.sum_univ_succAbove _ k]
    simpa using hS

theorem representativeTriangulation_of_nhdsTriangulation : NeighbourhoodTriangulationExists → RepresentativeTriangulationExists := by
  intro hG hT K _ _ N X o hstd
  obtain ⟨c₀, hc₀, h⟩ := hG hT K N X o hstd
  refine ⟨c₀, hc₀, fun c hc hcc => ?_⟩
  obtain ⟨c', hc', hcc', R₀, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h c hc hcc
  have hp := card_pos X
  refine ⟨R₀.filter fun ρ => MeetsT X c' ρ, ?_⟩
  have horb : ∀ σ, σ ∈ orb X (R₀.filter fun ρ => MeetsT X c' ρ) ↔ σ ∈ orb X R₀ ∧ MeetsT X c' σ := by
    intro σ
    constructor
    · rintro ⟨g, ρ, hρ, rfl⟩
      rw [Finset.mem_filter] at hρ
      exact ⟨⟨g, ρ, hρ.1, rfl⟩, meets_tr X hstd c' g hρ.2⟩
    · rintro ⟨⟨g, ρ, hρ, rfl⟩, hm⟩
      exact ⟨g, ρ, Finset.mem_filter.2 ⟨hρ, (meets_tr_iff X hstd c' g ρ).1 hm⟩, rfl⟩
  have hsub : ∀ σ, σ ∈ orb X (R₀.filter fun ρ => MeetsT X c' ρ) → σ ∈ orb X R₀ := fun σ hσ => ((horb σ).1 hσ).1
  have hcov : ∀ z : X.Z, ¬ X.Short c' z →
      covers X (orb X (R₀.filter fun ρ => MeetsT X c' ρ)) z = covers X (orb X R₀) z := by
    intro z hz
    ext σ
    constructor
    · rintro ⟨hσ, hl, ht⟩; exact ⟨hsub σ hσ, hl, ht⟩
    · rintro ⟨hσ, hl, ht⟩
      refine ⟨(horb σ).2 ⟨hσ, ?_⟩, hl, ht⟩
      obtain ⟨t, htp, hy⟩ := hl
      refine ⟨t, fun i => (htp i).le, ⟨0, hp⟩, htp _, ?_⟩
      have ez : (∑ j, t j • (σ j).1, (σ ⟨0, hp⟩).2) = z := by
        refine Prod.ext hy.symm ?_
        rw [ht, Setup.tag, dif_pos hp]
      rw [ez]; exact hz
  refine ⟨fun ρ hρ ρ' hρ' g hg => h1 ρ (Finset.mem_filter.1 hρ).1 ρ' (Finset.mem_filter.1 hρ').1 g hg,
    fun ρ hρ => h2 ρ (Finset.mem_filter.1 hρ).1, fun ρ hρ => h3 ρ (Finset.mem_filter.1 hρ).1,
    fun ρ hρ => h4 ρ (Finset.mem_filter.1 hρ).1, ?_, ?_, ?_⟩
  · intro z hz
    refine (h5 z hz).subset ?_
    rintro σ ⟨hσ, hl, ht⟩
    exact ⟨hsub σ hσ, hl, ht⟩
  · filter_upwards [h6] with z hz hzc hzs
    have hzs' : ¬ X.Short c' z := fun ⟨v, hv0, hvl, hvn⟩ => hzs ⟨v, hv0, hvl, lt_of_lt_of_le hvn hcc'⟩
    rw [hcov z hzs']
    exact hz hzc hzs'
  · intro e τ hb
    by_cases hm : MeetsT X c' τ
    · have hset : {σ | σ ∈ orb X (R₀.filter fun ρ => MeetsT X c' ρ) ∧
            ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ} =
          {σ | σ ∈ orb X R₀ ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ} := by
        ext σ
        constructor
        · rintro ⟨hσ, hk⟩; exact ⟨hsub σ hσ, hk⟩
        · rintro ⟨hσ, k, hk⟩
          refine ⟨(horb σ).2 ⟨hσ, meets_face X c' e σ k ?_⟩, k, hk⟩
          rw [hk]; exact hm
      rw [hset]
      exact h7 e τ hm
    · have hset : {σ | σ ∈ orb X (R₀.filter fun ρ => MeetsT X c' ρ) ∧
            ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ} = ∅ := by
        ext σ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hσ, k, hk⟩
        apply hb
        have := h8 σ (hsub σ hσ) e k (by rw [hk]; exact hm)
        rwa [hk] at this
      rw [hset]
      exact ⟨Set.finite_empty, finsum_mem_empty⟩

theorem triangulation_of_nhdsTriangulation (h : NeighbourhoodTriangulationExists) : Geo := triangulation_of_representativeTriangulation (representativeTriangulation_of_nhdsTriangulation h)

end ArtinGaloisProofs.TriangulationFreenessSplit
