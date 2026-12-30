import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CoboundaryInflation.Diagonalisation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CoboundaryInflationAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFieldsProofs.TwoBlockLinking Matrix
variable {n : ℕ} {k : Type} [Field k] (C : Cut n) {G : Type} [Group G] (X : G →* MatrixVectorAlgebra n k)

theorem adH_mem_hMod (g : G) {q : MatrixVectorAlgebra n k × k} (hq : q ∈ hMod C k) : adH (X g) q ∈ hMod C k := by
  rw [adH_eq_adL_inv, ← MonoidHom.coe_toHomUnits X g⁻¹]
  exact adL_mem_hMod C _ hq

theorem cob_core {p : ℕ} [Fact p.Prime] [CharP k p] (hspan : Submodule.span k (Set.range X) = ⊤) (g₀ : G)
    (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X g₀).y i i ^ a i ≠ ∏ i, (X g₀).y i i ^ b i)
    (y : G → IxH C → k) (hy : ∀ g h, y (g * h) = y g + (hMat C (X g⁻¹))ᵀ *ᵥ y h)
    (hinv : ∀ g, (toMat 0 (X g).y).charpoly.Separable → ∀ a, hMat C (X g) *ᵥ a = a → y g ⬝ᵥ a = 0) :
    ∃ m : IxH C → k, ∀ g, y g = (hMat C (X g⁻¹))ᵀ *ᵥ m - m := by
  obtain ⟨c, hc1, hc2⟩ := exists_diag (p := p) (X g₀) fun i l e => by
    by_contra hne
    refine hind (Pi.single i 1) (Pi.single l 1) (fun e' => hne ?_) (by simpa [Pi.single_apply, pow_ite] using e)
    by_contra hne'
    simpa [hne'] using congrFun e' i
  let X' : G →* MatrixVectorAlgebra n k :=
    { toFun := fun g => (↑c⁻¹ : MatrixVectorAlgebra n k) * X g * ↑c
      map_one' := by simp
      map_mul' := fun g g' => by simp [mul_assoc] }
  have hX' : ∀ g, X' g = (↑c⁻¹ : MatrixVectorAlgebra n k) * X g * ↑c := fun _ => rfl
  have hspan' : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X'), b.y = Y := by
    intro Y
    let L : MatrixVectorAlgebra n k →ₗ[k] MatrixVectorAlgebra n k := (LinearMap.mulLeft k (↑c⁻¹ : MatrixVectorAlgebra n k)).comp (LinearMap.mulRight k (↑c : MatrixVectorAlgebra n k))
    refine ⟨L ((c : MatrixVectorAlgebra n k) * MatrixVectorAlgebra.mk Y 0 * (↑c⁻¹ : MatrixVectorAlgebra n k)), ?_, ?_⟩
    · have := Submodule.mem_map_of_mem (f := L) (hspan.ge (Submodule.mem_top (x := (c : MatrixVectorAlgebra n k) * MatrixVectorAlgebra.mk Y 0 * (↑c⁻¹ : MatrixVectorAlgebra n k))))
      rw [Submodule.map_span, ← Set.range_comp] at this
      convert this using 3
      funext g
      simp [L, hX', mul_assoc]
    · simp [L, mul_assoc]
  let y' : G → MatrixVectorAlgebra n k × k →ₗ[k] k := fun g => (fn C (y g)).comp (adjointLinearMap₂ (c : MatrixVectorAlgebra n k))
  have key : ∀ g q, adL (c : MatrixVectorAlgebra n k) (adH (X' g) q) = adH (X g) (adL (c : MatrixVectorAlgebra n k) q) := fun g q => by
    simp only [adH, adL, inverse_rep]
    simp [hX', mul_assoc]
  have hy' : ∀ g h, ∀ a ∈ hMod C k, y' (g * h) a = y' g a + y' h (adH (X' g) a) := by
    intro g h a ha
    simp only [y', LinearMap.comp_apply, adLL_apply_eq_adL, fn_apply, key]
    rw [hy, add_dotProduct, dual_coord C X g _ (adL_mem_hMod C c ha)]
  have hinv' : ∀ g, (toMat 0 (X' g).y).charpoly.Separable → ∀ a ∈ hMod C k, adH (X' g) a = a → y' g a = 0 := by
    intro g hg a ha e
    simp only [y', LinearMap.comp_apply, adLL_apply_eq_adL, fn_apply]
    refine hinv g ?_ _ ?_
    · rw [charpoly_eq] at hg ⊢
      simpa [hX', diag_conj] using hg
    · rw [hMat_coordH C _ (adL_mem_hMod C c ha)]
      congr 1
      have e' : adH (X g) (adL (c : MatrixVectorAlgebra n k) a) = adL (c : MatrixVectorAlgebra n k) a := by rw [← key, e]
      conv_lhs => rw [← e']
      simp [adH, adL, inverse_rep, ← mul_assoc, ← map_mul]
      simp [mul_assoc, ← map_mul]
  obtain ⟨φ, hφ⟩ := lemma10 (C := C) X' (isUnit_rep X') hspan' (g₀ ^ p)
    (fun i l hil => by rw [hX', map_pow]; exact hc1 i l hil) (fun j => by rw [hX', map_pow]; exact hc2 j)
    (fun a b hab e => by
      refine hind a b hab (pow_inj (k := k) (p := p) 1 ?_)
      simp only [hX', map_pow, diag_conj, pow_diag, ← pow_mul] at e
      simpa only [pow_one, ← Finset.prod_pow, ← pow_mul, mul_comm p] using e)
    y' hy' hinv'
  refine ⟨fun b => φ (adL (↑c⁻¹ : MatrixVectorAlgebra n k) (basisH C b)), fun g => dual_ext C fun q hq => ?_⟩
  have hm : ∀ q ∈ hMod C k, (fun b => φ (adL (↑c⁻¹ : MatrixVectorAlgebra n k) (basisH C b))) ⬝ᵥ coordH C q = φ (adL (↑c⁻¹ : MatrixVectorAlgebra n k) q) := by
    intro q hq
    conv_rhs => rw [eq_expand C hq, ← adLL_apply_eq_adL, map_sum, map_sum]
    simp [dotProduct, mul_comm]
  have hcc : ∀ q, adL (c : MatrixVectorAlgebra n k) (adL (↑c⁻¹ : MatrixVectorAlgebra n k) q) = q := fun q => by simp [adL, ← mul_assoc]
  have := hφ g _ (adL_mem_hMod C c⁻¹ hq)
  simp only [y', LinearMap.comp_apply, adLL_apply_eq_adL, fn_apply, hcc] at this
  rw [this, sub_dotProduct, dual_coord C X g _ hq, hm _ hq, hm _ (adH_mem_hMod C X g hq)]
  congr 2
  simp only [adH, adL, inverse_rep]
  simp [hX', mul_assoc]

theorem inv_core (hspan : Submodule.span k (Set.range X) = ⊤) (v : IxH C → k)
    (hv : ∀ g, (hMat C (X g⁻¹))ᵀ *ᵥ v = v) : v = v (.inr (.inr ())) • Pi.single (.inr (.inr ())) 1 := by
  have hf : ∀ a : MatrixVectorAlgebra n k, HasZeroBlockPart C a → ∀ x : MatrixVectorAlgebra n k, v ⬝ᵥ coordH C (x * a - a * x, (0 : k)) = 0 := by
    intro a ha x
    have hx : x ∈ Submodule.span k (Set.range X) := hspan ▸ Submodule.mem_top
    let f : MatrixVectorAlgebra n k →ₗ[k] k :=
      (fn C v).comp ((LinearMap.inl k (MatrixVectorAlgebra n k) k).comp (LinearMap.mulRight k a - LinearMap.mulLeft k a))
    have : Submodule.span k (Set.range X) ≤ LinearMap.ker f := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, rfl⟩
      have hm : (X g * a, (0 : k)) ∈ hMod C k := (mem_hMod_iff_hasZeroBlockPart C).2 (ha.mul (X g)).1
      have := dual_coord C X g v hm
      rw [hv g] at this
      have e : adH (X g) (X g * a, (0 : k)) = (a * X g, 0) := by
        simp [adH, inverse_rep, ← mul_assoc, ← map_mul]
      rw [e] at this
      have e' : ((X g * a - a * X g, (0 : k)) : MatrixVectorAlgebra n k × k) = (X g * a, 0) - (a * X g, 0) := by simp
      show v ⬝ᵥ coordH C (X g * a - a * X g, (0 : k)) = 0
      rw [e', ← coordL_apply, map_sub, dotProduct_sub, coordL_apply, coordL_apply, this, sub_self]
    exact this hx
  funext b
  rcases b with il | u | u
  · have hne : il.1.2 ≠ il.1.1 := fun e => il.2 (by rw [e])
    have := hf _ (hasZeroBlockPart_e C il.2) (MatrixVectorAlgebra.e il.1.1 il.1.1)
    rw [MatrixVectorAlgebra.e_left, MatrixVectorAlgebra.e_mul_ne hne, sub_zero,
      show ((MatrixVectorAlgebra.e il.1.1 il.1.2, (0 : k)) : MatrixVectorAlgebra n k × k) = basisH C (.inl il) from rfl, coordH_basisH] at this
    simpa using this
  · have := hf _ (hasZeroBlockPart_e C (not_side_edge C)) (MatrixVectorAlgebra.e (edgeIndex C).succ (edgeIndex C).castSucc)
    rw [← MatrixVectorAlgebra.z_eq, show ((MatrixVectorAlgebra.z (edgeIndex C), (0 : k)) : MatrixVectorAlgebra n k × k) = basisH C (.inr (.inl ())) from rfl, coordH_basisH] at this
    simpa using this
  · simp

end ArtinAllFieldsProofs.CoboundaryInflationAlgebra
