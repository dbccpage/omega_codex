import Gln.ArtinConjecture.GaloisFields.Topology.RelativeChains.ChainSums
import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.FaceOrbitSplitting
import Gln.ArtinConjecture.GaloisFields.Lattices.BumpFunction.Main
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.IntegralFunctional
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.IntegralInvariance
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.IntegralCocycle
import Gln.ArtinConjecture.GaloisFields.Topology.CyclesOfLists.ActionOnCone
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.v6_join
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.RelativeCycleDegree ArtinSoluble ArtinGalois.SmallRelativeCycleSubdivision

theorem main (hTF : FineFanForAllSetups) (hPN : PrismSorting) (hVM : LargestWeightVertexMap) (hSub : FineSubdivisionExists) (hSc : Scale) (hBump : Bump) (hDeg : Deg) :
    RelZero6 := by
  intro K _ _ N X o c D hStd hc hc2 hSm hRel hIZ
  by_cases hn : Fintype.card X.ι = 0
  · refine ⟨0, D, fun τ hτ => by simp at hτ, fun σ _ => ⟨fun i => absurd i.2 (by omega),
      fun i => absurd i.2 (by omega), fun i => absurd i.2 (by omega), fun i => absurd i.2 (by omega)⟩, ?_⟩
    intro f _
    show cs D f = bs 0 f + cs D f
    rw [boundarySum_zero, zero_add]
  have e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1 := by omega
  obtain ⟨B, hB, hBeq⟩ := ArtinGalois.FactorFourRefinement.faceSplit_holds K N X c D hStd hc hc2 hSm hRel e
  have hfsB : ∀ f, IsInvariantCochain₂ X.vertexAction₂ f → fs e D f = cs B f := fun f hf => hBeq f hf
  set c'' : ℝ := (c + 1 / (2 * N)) / 2 with hc''
  have hcc : c < c'' := by rw [hc'']; linarith
  have hc''2 : c'' < 1 / (2 * N) := by rw [hc'']; linarith
  obtain ⟨ε, hε, hS1, hS2, hS3, hS4, hS5⟩ := hSc K N X c c'' hStd hc hcc
  obtain ⟨T, hT⟩ := hTF K N X o hStd ε hε
  obtain ⟨φ, ty, hφeq, hty, hφloc⟩ := hVM K N X o ε T (by omega) hT
  have hloc' : ∀ z : X.Z, ∃ V : Set X.H, z.1 ∈ X.cone → V ∈ nhds z.1 ∧
      ∃ σ ∈ T, InC X σ z ∧ ∀ y ∈ V, φ (y, z.2) ∈ Set.range σ := by
    intro z
    by_cases hz : z.1 ∈ X.cone
    · obtain ⟨V, hV, σ, hσ, hC, hy⟩ := hφloc z hz
      exact ⟨V, fun _ => ⟨hV, σ, hσ, hC, hy⟩⟩
    · exact ⟨Set.univ, fun h => absurd h hz⟩
  choose V hV using hloc'
  obtain ⟨U, hU, hUV, hUc⟩ : ∃ U : X.Z → Set X.H, (∀ z : X.Z, z.1 ∈ X.cone → U z ∈ nhds z.1) ∧
      (∀ z y, y ∈ U z → y ∈ V z) ∧ (∀ z y, y ∈ U z → y ∈ X.cone ∧ ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 y) :=
    ⟨fun z => V z ∩ {y | y ∈ X.cone ∧ ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 y},
      fun z hz => Filter.inter_mem (hV z hz).1 (hS1 z.1 hz), fun _ _ hy => hy.1, fun _ _ hy => hy.2⟩
  have hvert : ∀ z : X.Z, z.1 ∈ X.cone → ∀ w : X.Z, w.2 = z.2 → w.1 ∈ U z →
      (w.1 ∈ X.cone ∧ w.2 = z.2 ∧ ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 w.1) ∧
      ((φ w).1 ∈ X.cone ∧ (φ w).2 = z.2 ∧ ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 (φ w).1) ∧
      ∃ σ ∈ T, φ w ∈ Set.range σ := by
    intro z hz w hw2 hwU
    obtain ⟨σ, hσT, hC, hφσ⟩ := (hV z hz).2
    obtain ⟨j, hj⟩ := hφσ w.1 (hUV z w.1 hwU)
    have hφw : φ w = σ j := by rw [hj]; exact congrArg φ (Prod.ext rfl hw2)
    obtain ⟨hfc, _, _⟩ := hT.fine σ hσT
    refine ⟨⟨(hUc z w.1 hwU).1, hw2, (hUc z w.1 hwU).2⟩, ?_, σ, hσT, j, hφw.symm⟩
    rw [hφw]
    exact ⟨hfc j, hC.1 j, hS2 _ σ z (hT.fine σ hσT) hz hC j⟩
  have hDok : ∀ σ ∈ D.support, Ok X σ := fun σ hσ => ⟨(hSm σ hσ).1, (hSm σ hσ).2.1⟩
  obtain ⟨D', B', Q, R₀, hD', hB', hQ, hR₀, hfs', hcs⟩ := hSub K N X e U D B hU hDok
    (fun τ hτ => ⟨(hB τ hτ).1, (hB τ hτ).2.1⟩) hfsB
  have htiny : ∀ {d : ℕ} (σ' : Fin d → X.Z), Tiny X U σ' → 0 < d → ∃ z : X.Z, z.1 ∈ X.cone ∧ ∀ i,
      ((σ' i).1 ∈ X.cone ∧ (σ' i).2 = z.2 ∧ ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 (σ' i).1) ∧
      ((φ (σ' i)).1 ∈ X.cone ∧ (φ (σ' i)).2 = z.2 ∧ ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 (φ (σ' i)).1) ∧
      ∃ σ ∈ T, φ (σ' i) ∈ Set.range σ := by
    intro d σ' h hd
    rcases h with h0 | ⟨z, hz, h⟩
    · omega
    · exact ⟨z, hz, fun i => hvert z hz (σ' i) (h i).1 (h i).2⟩
  have hTne : ∃ σ, σ ∈ T := by
    obtain ⟨σ, hσ, _⟩ := hT.cov ((ArtinGaloisProofs.ListUniversalCoefficients.x0 X, QuotientGroup.mk 1) : X.Z) (ArtinGaloisProofs.ListUniversalCoefficients.x0_cone X)
    exact ⟨σ, hσ⟩
  have hcn : 0 < Fintype.card X.ι := by omega
  have hD'T : ∀ σ' ∈ D'.support, ∃ σ ∈ T, ∀ i, φ (σ' i) ∈ Set.range σ := by
    intro σ' hσ'
    rcases (hD' σ' hσ').2 with h0 | ⟨z, hz, h⟩
    · omega
    · obtain ⟨σ, hσT, hC, hφσ⟩ := (hV z hz).2
      refine ⟨σ, hσT, fun i => ?_⟩
      have : σ' i = ((σ' i).1, z.2) := Prod.ext rfl (h i).1
      rw [this]
      exact hφσ _ (hUV z _ (h i).2)
  have hB'T : ∀ τ' ∈ B'.support, ∃ σ ∈ T, ∀ i, φ (τ' i) ∈ Set.range σ := by
    intro τ' hτ'
    rcases (hB' τ' hτ').2.1 with h0 | ⟨z, hz, h⟩
    · obtain ⟨σ, hσ⟩ := hTne
      exact ⟨σ, hσ, fun i => absurd i.2 (by omega)⟩
    · obtain ⟨σ, hσT, hC, hφσ⟩ := (hV z hz).2
      refine ⟨σ, hσT, fun i => ?_⟩
      have : τ' i = ((τ' i).1, z.2) := Prod.ext rfl (h i).1
      rw [this]
      exact hφσ _ (hUV z _ (h i).2)
  have hinv : ∀ g : GL (Fin N) K, ∃ g' : GL (Fin N) K, ∀ z, X.vertexAction₂ g' (X.vertexAction₂ g z) = z :=
    fun g => ⟨g⁻¹, fun z => vertexAction_inv_vertexAction₂ X g z⟩
  obtain ⟨a, P', Rp, ha, hP', hRp, hcs2⟩ := hPN X.Z (GL (Fin N) K) X.vertexAction₂ (Fintype.card X.ι) e T φ ty D' B'
    hφeq (fun g σ hσ => hT.inv g σ hσ) hty hinv hD'T hB'T hfs'
  have hcarry : ∀ {d d' : ℕ} (σ' : Fin d → X.Z) (ρ : Fin d' → X.Z) (z : X.Z),
      (∀ i, ((σ' i).1 ∈ X.cone ∧ (σ' i).2 = z.2 ∧ ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 (σ' i).1) ∧
        ((φ (σ' i)).1 ∈ X.cone ∧ (φ (σ' i)).2 = z.2 ∧ ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 (φ (σ' i)).1) ∧
        ∃ σ ∈ T, φ (σ' i) ∈ Set.range σ) →
      (∀ i, ρ i ∈ Set.range σ' ∪ Set.range (φ ∘ σ')) →
      ∀ i, (ρ i).1 ∈ X.cone ∧ (ρ i).2 = z.2 ∧ ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 (ρ i).1 := by
    intro d d' σ' ρ z h hρ i
    rcases hρ i with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [← hj]; exact (h j).1
    · rw [← hj]; exact (h j).2.1
  have hPok : ∀ τ ∈ (Q + P').support, Ok X τ := by
    intro τ hτ
    rcases mem_add hτ with h | h
    · exact hQ τ h
    · obtain ⟨σ', hσ', hτσ⟩ := hP' τ h
      obtain ⟨z, _, hzv⟩ := htiny σ' (hD' σ' hσ').2 hcn
      have hg := hcarry σ' τ z hzv hτσ
      exact ⟨fun i => (hg i).1, fun i j => by rw [(hg i).2.1, (hg j).2.1]⟩
  have hB1 : ∀ {d : ℕ} (τ : Fin (Fintype.card X.ι - 1) → X.Z) (ρ : Fin d → X.Z), 0 < d → VerticesInHull X τ ρ →
      0 < Fintype.card X.ι - 1 := by
    intro d τ ρ hd h
    by_contra h0
    have h0' : Fintype.card X.ι - 1 = 0 := by omega
    have hr : (Set.range fun j => (τ j).1) = ∅ := by
      rw [Set.range_eq_empty_iff, h0']; infer_instance
    have := (h ⟨0, hd⟩).2
    rw [hr, convexHull_empty] at this
    exact this
  have hRg : ∀ ρ ∈ (R₀ + Rp).support, Ok X ρ ∧ X.Bdc c'' (Finset.univ.image ρ) ∧ ArtinGalois.FactorFourRemainder.Small4 X ρ ∧
      ∀ i, X.Short c'' (ρ i) := by
    intro ρ hρ
    rcases mem_add hρ with h | h
    · obtain ⟨hok, τ, hτ, hH⟩ := hR₀ ρ h
      obtain ⟨hτc, hτ2, hτs, hτb⟩ := hB τ hτ
      obtain ⟨hb, hs4, hsh⟩ := hS5 _ _ τ ρ (hB1 τ ρ hcn hH) ⟨hτc, hτ2⟩ hτs hτb hH
      exact ⟨hok, boundaryCondition_mono₂ X hcc.le hb, hs4, fun i => short_mono X hcc.le (hsh i)⟩
    · obtain ⟨τ', hτ', hρτ⟩ := hRp ρ h
      obtain ⟨-, htn, τ, hτ, hH⟩ := hB' τ' hτ'
      have hj : ∃ j : Fin (Fintype.card X.ι - 1), True := by
        rcases hρτ ⟨0, hcn⟩ with ⟨j, _⟩ | ⟨j, _⟩ <;> exact ⟨j, trivial⟩
      obtain ⟨j, -⟩ := hj
      have hpos : 0 < Fintype.card X.ι - 1 := by have := j.2; omega
      obtain ⟨z, hz, hzv⟩ := htiny τ' htn hpos
      have hg := hcarry τ' ρ z hzv hρτ
      obtain ⟨hτc, hτ2, hτs, hτb⟩ := hB τ hτ
      obtain ⟨-, -, hsh⟩ := hS5 _ _ τ τ' (hB1 τ τ' hpos hH) ⟨hτc, hτ2⟩ hτs hτb hH
      obtain ⟨v, hv, hl, hlen⟩ := hsh j
      have hj2 : (τ' j).2 = z.2 := (hzv j).1.2.1
      have hτj : τ' j = ((τ' j).1, z.2) := Prod.ext rfl hj2
      rw [hj2] at hl
      rw [hτj] at hlen
      obtain ⟨hb, hs4, hsh''⟩ := hS3 _ ρ z (τ' j).1 v hz (hzv j).1.1 (hzv j).1.2.2 hv hl hlen
        (fun i => ⟨(hg i).1, (hg i).2.1, (hg i).2.2⟩)
      exact ⟨⟨fun i => (hg i).1, fun i k => by rw [(hg i).2.1, (hg k).2.1]⟩, hb, hs4, hsh''⟩
  have hEq : ∀ f, IsInvariantCochain₂ X.vertexAction₂ f → cs D f = cs a f + bs (Q + P') f + cs (R₀ + Rp) f := by
    intro f hf
    rw [hcs f hf, hcs2 f hf, boundarySum_add, cs_add]; ring
  obtain ⟨D₀, hD₀, -⟩ := ArtinGalois.ConeIntegralRelativeDegree.bumpEx_holds K N X c hStd hc hc2
  have hIF : ArtinGalois.ConeIntegralRelativeDegree.IntFun := ArtinGaloisProofs.RelativeBoundarySplit.intFun_of ArtinGaloisProofs.RelativeBoundarySplit.intInv ArtinGaloisProofs.RelativeBoundarySplit.intCoc
  obtain ⟨a', ha', haa⟩ := hDeg hIF hBump K N X o ε c c'' (1 / (2 * (N : ℝ))) T D a (R₀ + Rp) (Q + P') hStd hc
    hcc.le hc''2 ⟨D₀, hD₀⟩ hT hDok hIZ ha hPok (fun ρ hρ => ⟨(hRg ρ hρ).1, (hRg ρ hρ).2.1⟩) hEq
  refine ⟨Q + P', R₀ + Rp + a', fun τ hτ => ?_, fun σ hσ => ?_, fun f hf => ?_⟩
  · obtain ⟨h1, h2⟩ := hPok τ hτ
    exact ⟨h1, h2⟩
  · rcases mem_add hσ with h | h
    · obtain ⟨⟨h1, h2⟩, -, h4, h5⟩ := hRg σ h
      exact ⟨h1, h2, h4, fun i => short_mono X hc''2.le (h5 i)⟩
    · obtain ⟨hσT, hsh⟩ := ha' σ h
      obtain ⟨h1, h2, -⟩ := hT.fine σ hσT
      exact ⟨h1, h2, hS4 _ σ (hT.fine σ hσT), hsh⟩
  · have hf' : IsInvariantCochain₂ X.vertexAction₂ f := fun g σ => hf g σ
    show cs D f = bs (Q + P') f + cs (R₀ + Rp + a') f
    rw [cs_add, ← haa f hf', hEq f hf']
    ring

end ArtinGaloisProofs.v6_join

theorem ArtinGalois.SmallRelativeCycleSubdivision.relZero6J_holds : ArtinGalois.SmallRelativeCycleSubdivision.RelZero6J := by
  unfold ArtinGalois.SmallRelativeCycleSubdivision.RelZero6J
  intro hTF hPN hVM hSub hSc hBump hDeg
  exact ArtinGaloisProofs.v6_join.main hTF hPN hVM hSub hSc hBump hDeg
