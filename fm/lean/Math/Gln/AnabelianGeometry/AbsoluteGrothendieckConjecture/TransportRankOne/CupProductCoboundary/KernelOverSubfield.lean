import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.ConnectionJetMap

namespace AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
noncomputable section

variable {CC : Type} [Field CC]

theorem matrix_ext_of_mulVec₂ {α β : Type} [Fintype β] [DecidableEq β] {M N : Matrix α β CC}
    (h : ∀ v, M.mulVec v = N.mulVec v) : M = N := by
  ext a j
  have := congrFun (h (Pi.single j 1)) a
  simpa [Matrix.mulVec_single] using this

theorem exists_kernel_basis_over_subfield {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (K : Subfield CC) (A : Matrix (Fin m) ι CC)
    (hA : ∀ i j, A i j ∈ K) :
    ∃ (d : ℕ) (Bm : Matrix ι (Fin d) CC) (Pm : Matrix (Fin d) ι CC), (∀ i j, Bm i j ∈ K) ∧
      (∀ i j, Pm i j ∈ K) ∧ Pm * Bm = 1 ∧ A * Bm = 0 ∧ ∀ u, A.mulVec u = 0 → Bm.mulVec (Pm.mulVec u) = u := by
  classical
  let AK : Matrix (Fin m) ι K := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have hAK : AK.map K.subtype = A := by ext i j; rfl
  let W := LinearMap.ker AK.mulVecLin
  let bW := Module.finBasisOfFinrankEq K W rfl
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  let Q : (ι → K) →ₗ[K] (Fin (Module.finrank K W) → K) := bW.equivFun.toLinearMap ∘ₗ g
  let BK : Matrix ι (Fin (Module.finrank K W)) K := Matrix.of fun i j => (bW j : ι → K) i
  let PK := LinearMap.toMatrix' Q
  have hgW : ∀ w : W, g w = w := fun w => LinearMap.congr_fun hg w
  have hBK : ∀ c, BK.mulVec c = ((bW.equivFun.symm c : W) : ι → K) := by
    intro c
    funext i
    simp [BK, Matrix.mulVec, dotProduct, Module.Basis.equivFun_symm_apply, Finset.sum_apply, mul_comm]
  have hBP : ∀ w ∈ W, BK.mulVec (PK.mulVec w) = w := by
    intro w hw
    rw [LinearMap.toMatrix'_mulVec, hBK]
    have : g w = ⟨w, hw⟩ := hgW ⟨w, hw⟩
    simp [Q, this]
  have hPB : PK * BK = 1 := matrix_ext_of_mulVec₂ fun c => by
    rw [← Matrix.mulVec_mulVec, hBK, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
    simp [Q, hgW]
    ext j
    simp [Finset.sum_apply, Finsupp.single_apply]
  have hAB : AK * BK = 0 := matrix_ext_of_mulVec₂ fun c => by
    rw [← Matrix.mulVec_mulVec, hBK, Matrix.zero_mulVec]
    exact (bW.equivFun.symm c).2
  refine ⟨Module.finrank K W, BK.map K.subtype, PK.map K.subtype, fun i j => (BK i j).2, fun i j => (PK i j).2,
    by rw [← Matrix.map_mul, hPB, Matrix.map_one _ (map_zero _) (map_one _)],
    by rw [← hAK, ← Matrix.map_mul, hAB, Matrix.map_zero _ (map_zero _)], fun u hu => ?_⟩
  let ω := Module.Basis.ofVectorSpace K CC
  let S : Finset _ := Finset.univ.biUnion fun i => (ω.repr (u i)).support
  let v : _ → ι → K := fun α i => ω.repr (u i) α
  have hv : ∀ α, v α ∈ W := by
    intro α
    show AK.mulVecLin (v α) = 0
    funext k
    have h0 := congrFun hu k
    have h1 := congrArg (fun x => ω.repr x α) h0
    simp only [Matrix.mulVec, dotProduct, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    have e : ∀ i, A k i * u i = (AK k i) • u i := fun i => by rw [Algebra.smul_def]; rfl
    simp only [e, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul] at h1
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, v] using h1
  have hu' : u = ∑ α ∈ S, (ω α) • fun i => ((v α i : K) : CC) := by
    funext i
    have h := ω.linearCombination_repr (u i)
    have hsub : (ω.repr (u i)).support ⊆ S := fun α hα => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hα⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub (fun α c => c • ω α)
      (fun _ _ => zero_smul _ _)] at h
    rw [Finset.sum_apply]
    conv_lhs => rw [← h]
    exact Finset.sum_congr rfl fun α _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, v]
      exact mul_comm _ _
  have hmap : ∀ α, (BK.map K.subtype).mulVec ((PK.map K.subtype).mulVec fun i => ((v α i : K) : CC)) =
      fun i => ((v α i : K) : CC) := by
    intro α
    have e1 : (PK.map K.subtype).mulVec (fun i => ((v α i : K) : CC)) = fun j => ((PK.mulVec (v α) j : K) : CC) :=
      funext fun j => (RingHom.map_mulVec K.subtype PK (v α) j).symm
    rw [e1]
    funext i
    have := (RingHom.map_mulVec K.subtype BK (PK.mulVec (v α)) i).symm
    rw [hBP _ (hv α)] at this
    exact this
  rw [hu', Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hmap]

end
end AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
