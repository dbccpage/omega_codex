import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinTrick.BlockRanges
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinTrick.InclusionsAndProjections

noncomputable section

open Classical

namespace PadicSections.G.ZarhinTrickAssembly

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians Matrix PadicSections.G.BlockMatrixPairing PadicSections.G.EightfoldBlockMatrices PadicSections.G.ZarhinTrickSubspace PadicSections.G.ProductProjectionMatrices

theorem zKa_of (hZKm : ZKm) (hTlE : ExistsTorsionBasisWithWeilPairing) (hGs : AutomorphismMatrixIsSimilitude) (hHn : AdjointClosedUnderOperations) (hTk : ExistsTransposeMulEqNegOne) (hTk2 : ZarhinTrickStatement) (productStatement₂ : ThetaProductStatement) :
    ZKa := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hfg l _ ζ n _ ι Ψ hlp hζ hTl W hW
  have hT2 : (T.prod T).IsThetaVariety p k (h + h) := productStatement₂ p K k Ω hp hU h h T T hT hT
  have hT4 : ((T.prod T).prod (T.prod T)).IsThetaVariety p k (h + h + (h + h)) :=
    productStatement₂ p K k Ω hp hU _ _ _ _ hT2 hT2
  have hT8 : (((T.prod T).prod (T.prod T)).prod ((T.prod T).prod (T.prod T))).IsThetaVariety p k
      (h + h + (h + h) + (h + h + (h + h))) := productStatement₂ p K k Ω hp hU _ _ _ _ hT4 hT4
  have hTl2 := (hTlE p K k Ω hp hU h h T T hT hT l ζ hlp hζ).2 n n ι ι Ψ Ψ hTl hTl
  have hTl4 := (hTlE p K k Ω hp hU _ _ _ _ hT2 hT2 l ζ hlp hζ).2 _ _ _ _ _ _ hTl2 hTl2
  have hTl8 := (hTlE p K k Ω hp hU _ _ _ _ hT4 hT4 l ζ hlp hζ).2 _ _ _ _ _ _ hTl4 hTl4
  have hΨ8 : Ψq (Matrix.fromBlocks (Matrix.fromBlocks (Matrix.fromBlocks Ψ 0 0 Ψ) 0 0
      (Matrix.fromBlocks Ψ 0 0 Ψ)) 0 0 (Matrix.fromBlocks (Matrix.fromBlocks Ψ 0 0 Ψ) 0 0
      (Matrix.fromBlocks Ψ 0 0 Ψ))) = eightfoldBlock (Ψq Ψ) := by
    rw [padicMatrix_fromBlocks, padicMatrix_fromBlocks, padicMatrix_fromBlocks]; rfl
  obtain ⟨I, hI⟩ := hTk l
  have hdet : IsUnit (Ψq Ψ).det := by
    have h1 := hTl.2.2.1.map (PadicInt.Coe.ringHom (p := l))
    rw [RingHom.map_det] at h1
    exact h1
  have hskew : (Ψq Ψ).transpose = -Ψq Ψ := by
    ext i j
    have h1 := congrFun (congrFun hTl.2.2.2.1 i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
    simp only [Ψq, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply, h1, PadicInt.coe_neg]
  let act : Matrix (Fin 4) (Fin 4) ℚ_[l] → (Fin 4 → n → ℚ_[l]) → Fin 4 → n → ℚ_[l] :=
    fun M x i => ∑ a, M i a • x a
  let Wp : Set (n → ℚ_[l]) := {y | ∀ x ∈ W, x ⬝ᵥ (Ψq Ψ).mulVec y = 0}
  let W4 : Set (Fin 4 → n → ℚ_[l]) := {x | ∀ i, x i ∈ W}
  let Wp4 : Set (Fin 4 → n → ℚ_[l]) := {y | ∀ i, y i ∈ Wp}
  let W' : Set ((Fin 4 → n → ℚ_[l]) × (Fin 4 → n → ℚ_[l])) :=
    {z | ∃ x ∈ W4, ∃ y ∈ Wp4, z = (x + y, act I (x - y))}
  let B : (Fin 4 → n → ℚ_[l]) × (Fin 4 → n → ℚ_[l]) → (Fin 4 → n → ℚ_[l]) × (Fin 4 → n → ℚ_[l]) → ℚ_[l] :=
    fun z z' => ∑ i, (z.1 i ⬝ᵥ (Ψq Ψ).mulVec (z'.1 i) + z.2 i ⬝ᵥ (Ψq Ψ).mulVec (z'.2 i))
  have H : {z | ∀ z' ∈ W', B z' z = 0} = W' ∧
      Module.finrank ℚ_[l] (Submodule.span ℚ_[l] W') = 4 * Fintype.card n ∧
      (∀ (g : Matrix n n ℚ_[l]) (a : ℚ_[l]), a ≠ 0 → W.map (Matrix.toLin' g) = W →
        g.transpose * Ψq Ψ * g = a • Ψq Ψ →
        ∀ z ∈ W', ((fun i => g.mulVec (z.1 i), fun i => g.mulVec (z.2 i)) :
          (Fin 4 → n → ℚ_[l]) × (Fin 4 → n → ℚ_[l])) ∈ W') ∧
      (fun z : (Fin 4 → n → ℚ_[l]) × (Fin 4 → n → ℚ_[l]) => z.1 - act I.transpose z.2) '' W' = W4 :=
    hTk2 ℚ_[l] n (Ψq Ψ) I W hdet hskew hI
  have memW' : ∀ z, z ∈ W' ↔ ∀ z' ∈ W', B z' z = 0 := fun z => (Set.ext_iff.1 H.1 z).symm
  have hBe : ∀ x y : N8 n → ℚ_[l], B (eF x) (eF y) = x ⬝ᵥ (eightfoldBlock (Ψq Ψ) *ᵥ y) := fun x y => sum_dotProduct_eq_dotProduct_eightfoldBlock _ x y
  let W8 : Submodule ℚ_[l] (N8 n → ℚ_[l]) :=
    { carrier := {y | ∀ x, eF x ∈ W' → x ⬝ᵥ (eightfoldBlock (Ψq Ψ) *ᵥ y) = 0}
      add_mem' := by
        intro y y' hy hy' x hx
        rw [Matrix.mulVec_add, dotProduct_add, hy x hx, hy' x hx, add_zero]
      zero_mem' := by
        intro x _
        rw [Matrix.mulVec_zero, dotProduct_zero]
      smul_mem' := by
        intro c y hy x hx
        rw [Matrix.mulVec_smul, dotProduct_smul, hy x hx, smul_zero] }
  have memW8' : ∀ y, y ∈ W8 ↔ ∀ x, eF x ∈ W' → x ⬝ᵥ (eightfoldBlock (Ψq Ψ) *ᵥ y) = 0 := fun y => Iff.rfl
  have memW8 : ∀ y, y ∈ W8 ↔ eF y ∈ W' := by
    intro y
    rw [memW8']
    constructor
    · intro hy
      rw [memW']
      intro z' hz'
      rw [← e_eInv z'] at hz' ⊢
      rw [hBe]
      exact hy _ hz'
    · intro hy x hx
      rw [← hBe]
      exact (memW' _).1 hy _ hx
  have hiso : ∀ y, y ∈ W8 ↔ ∀ x ∈ W8, x ⬝ᵥ (Ψq (Matrix.fromBlocks (Matrix.fromBlocks (Matrix.fromBlocks Ψ 0 0 Ψ) 0 0
      (Matrix.fromBlocks Ψ 0 0 Ψ)) 0 0 (Matrix.fromBlocks (Matrix.fromBlocks Ψ 0 0 Ψ) 0 0
      (Matrix.fromBlocks Ψ 0 0 Ψ))) *ᵥ y) = 0 := by
    intro y
    rw [hΨ8, memW8']
    constructor
    · intro hy x hx
      exact hy x ((memW8 x).1 hx)
    · intro hy x hx
      exact hy x ((memW8 x).2 hx)
  have hgal : ∀ g8, IsAutomorphismMatrix (tlP (tlP (tlP ι ι) (tlP ι ι)) (tlP (tlP ι ι) (tlP ι ι))) g8 →
      W8.map g8.mulVecLin ≤ W8 := by
    rintro g8 ⟨σ, hσ⟩ _ ⟨x, hx, rfl⟩
    obtain ⟨g, hgS, hgU, a, ha0, hga⟩ := hGs p K k Ω hp hU h T hT l ζ n ι Ψ hlp hζ hTl σ
    have hg2 := PadicSections.G.ProductTateModule.GlS_tlP_fromBlocks ι ι σ g g hgS hgS
    have hg4 := PadicSections.G.ProductTateModule.GlS_tlP_fromBlocks _ _ σ _ _ hg2 hg2
    have hg8 := PadicSections.G.ProductTateModule.GlS_tlP_fromBlocks _ _ σ _ _ hg4 hg4
    have heq : g8 = eightfoldBlock g := galois_matrix_unique hTl8.1 hσ hg8
    have hWle : W.map g.mulVecLin ≤ W := hW g ⟨σ, hgS⟩
    have hinj : Function.Injective g.mulVecLin := Matrix.mulVec_injective_iff_isUnit.2 hgU
    have hWg : W.map (Matrix.toLin' g) = W := by
      have e1 : (Matrix.toLin' g : (n → ℚ_[l]) →ₗ[ℚ_[l]] (n → ℚ_[l])) = g.mulVecLin := rfl
      rw [e1]
      exact Submodule.eq_of_le_of_finrank_eq hWle
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective g.mulVecLin hinj W)).symm
    rw [memW8, Matrix.mulVecLin_apply, heq, e_blk]
    exact H.2.2.1 g a ha0 hWg hga (eF x) ((memW8 x).1 hx)
  obtain ⟨a, ha, hra⟩ := hZKm p K k Ω hp hU _ _ hT8 hfg l ζ (N8 n) _ _ hlp hζ hTl8 W8 hiso hgal
  let P : Matrix n (N8 n) ℚ_[l] := BlockProjectionDifference fun j => I.transpose 0 j
  let Pa : Matrix n (N8 n) ℚ_[l] := P * a
  refine ⟨Set.range fun b : Bool × Bool × Bool => (Pa * inc b.1 b.2.1 b.2.2 : Matrix n n ℚ_[l]), ?_, ?_⟩
  · have hsel : ∀ b1 b2 b3 : Bool, ∃ u ∈ HomsWithAdjoint k (((T.prod T).prod (T.prod T)).prod ((T.prod T).prod (T.prod T))) T,
        Mx (tlP (tlP (tlP ι ι) (tlP ι ι)) (tlP (tlP ι ι) (tlP ι ι))) ι u (pr b1 b2 b3 : Matrix n (N8 n) ℚ_[l]) :=
      fun b1 b2 b3 => ⟨(squareProjection T b1).comp ((squareProjection (T.prod T) b2).comp (squareProjection ((T.prod T).prod (T.prod T)) b3)),
        hs_comp hHn hp hU hT8 hT2 hT (hs_comp hHn hp hU hT8 hT4 hT2 (hs_squareProjection hHn hp hU hT4 hT8 b3)
          (hs_squareProjection hHn hp hU hT2 hT4 b2)) (hs_squareProjection hHn hp hU hT hT2 b1),
        hasMatrix_comp (hasMatrix_comp (hasMatrix_squareProjection _ b3) (hasMatrix_squareProjection _ b2)) (hasMatrix_squareProjection ι b1)⟩
    have hins : ∀ c1 c2 c3 : Bool, ∃ v ∈ HomsWithAdjoint k T (((T.prod T).prod (T.prod T)).prod ((T.prod T).prod (T.prod T))),
        Mx ι (tlP (tlP (tlP ι ι) (tlP ι ι)) (tlP (tlP ι ι) (tlP ι ι))) v (inc c1 c2 c3 : Matrix (N8 n) n ℚ_[l]) :=
      fun c1 c2 c3 => ⟨(squareInclusion ((T.prod T).prod (T.prod T)) c3).comp ((squareInclusion (T.prod T) c2).comp (squareInclusion T c1)),
        hs_comp hHn hp hU hT hT4 hT8 (hs_comp hHn hp hU hT hT2 hT4 (hs_squareInclusion hHn hp hU hT c1)
          (hs_squareInclusion hHn hp hU hT2 c2)) (hs_squareInclusion hHn hp hU hT4 c3),
        hasMatrix_comp (hasMatrix_comp (hasMatrix_squareInclusion ι c1) (hasMatrix_squareInclusion _ c2)) (hasMatrix_squareInclusion _ c3)⟩
    have hE : ∀ M ∈ MatricesOfMapsWithAdjoint k (tlP (tlP (tlP ι ι) (tlP ι ι)) (tlP (tlP ι ι) (tlP ι ι)))
        (tlP (tlP (tlP ι ι) (tlP ι ι)) (tlP (tlP ι ι) (tlP ι ι))), ∀ b1 b2 b3 c1 c2 c3 : Bool,
        ((pr b1 b2 b3 : Matrix n (N8 n) ℚ_[l]) * (M * (inc c1 c2 c3 : Matrix (N8 n) n ℚ_[l]) : Matrix (N8 n) n ℚ_[l]) : Matrix n n ℚ_[l]) ∈
          MatricesOfMapsWithAdjoint k ι ι := by
      rintro M ⟨u, hu, hMx⟩ b1 b2 b3 c1 c2 c3
      obtain ⟨w, hw, hwM⟩ := hsel b1 b2 b3
      obtain ⟨v, hv, hvM⟩ := hins c1 c2 c3
      exact ⟨w.comp (u.comp v), hs_comp hHn hp hU hT hT8 hT (hs_comp hHn hp hU hT hT8 hT8 hv hu) hw,
        hasMatrix_comp (hasMatrix_comp hvM hMx) hwM⟩
    rintro _ ⟨⟨c1, c2, c3⟩, rfl⟩
    have key : ∀ M ∈ Submodule.span ℚ_[l] (MatricesOfMapsWithAdjoint k (tlP (tlP (tlP ι ι) (tlP ι ι)) (tlP (tlP ι ι) (tlP ι ι)))
        (tlP (tlP (tlP ι ι) (tlP ι ι)) (tlP (tlP ι ι) (tlP ι ι)))),
        ((P * M : Matrix n (N8 n) ℚ_[l]) * (inc c1 c2 c3 : Matrix (N8 n) n ℚ_[l]) : Matrix n n ℚ_[l]) ∈ Submodule.span ℚ_[l] (MatricesOfMapsWithAdjoint k ι ι) := by
      intro M hM
      induction hM using Submodule.span_induction with
      | mem M hM =>
        have e : ((P * M : Matrix n (N8 n) ℚ_[l]) * (inc c1 c2 c3 : Matrix (N8 n) n ℚ_[l]) : Matrix n n ℚ_[l]) =
            ((pr (q 0).1 (q 0).2 false : Matrix n (N8 n) ℚ_[l]) * (M * (inc c1 c2 c3 : Matrix (N8 n) n ℚ_[l]) : Matrix (N8 n) n ℚ_[l]) : Matrix n n ℚ_[l]) -
              ∑ j : Fin 4, I.transpose 0 j • ((pr (q j).1 (q j).2 true : Matrix n (N8 n) ℚ_[l]) *
                (M * (inc c1 c2 c3 : Matrix (N8 n) n ℚ_[l]) : Matrix (N8 n) n ℚ_[l]) : Matrix n n ℚ_[l]) := by
          simp only [P, BlockProjectionDifference, Matrix.sub_mul, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc]
        rw [e]
        exact Submodule.sub_mem _ (Submodule.subset_span (hE M hM _ _ _ _ _ _))
          (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (hE M hM _ _ _ _ _ _)))
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [Matrix.mul_add, Matrix.add_mul]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        simp only [Matrix.mul_smul, Matrix.smul_mul]
        exact Submodule.smul_mem _ c hx
    exact key a ha
  · rw [iSup_range]
    beta_reduce
    have hR : (⨆ b : Bool × Bool × Bool, LinearMap.range (Pa * inc b.1 b.2.1 b.2.2 : Matrix n n ℚ_[l]).mulVecLin) =
        LinearMap.range Pa.mulVecLin := by
      apply le_antisymm
      · refine iSup_le fun b => ?_
        rintro _ ⟨x, rfl⟩
        exact ⟨inc b.1 b.2.1 b.2.2 *ᵥ x, Matrix.mulVec_mulVec _ _ _⟩
      · rintro _ ⟨x, rfl⟩
        rw [Matrix.mulVecLin_apply, ← split8 x]
        simp only [Matrix.mulVec_sum]
        refine Submodule.sum_mem _ fun b3 _ => Submodule.sum_mem _ fun b2 _ => Submodule.sum_mem _ fun b1 _ => ?_
        refine Submodule.mem_iSup_of_mem (b1, b2, b3) ⟨(pr b1 b2 b3 : Matrix n (N8 n) ℚ_[l]) *ᵥ x, ?_⟩
        exact (Matrix.mulVec_mulVec _ _ _).symm
    rw [hR]
    have hPa : Pa.mulVecLin = P.mulVecLin ∘ₗ a.mulVecLin := Matrix.mulVecLin_mul P a
    rw [hPa, LinearMap.range_comp, hra]
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : (eF y).1 - act I.transpose (eF y).2 ∈ W4 := by
        rw [← H.2.2.2]
        exact ⟨eF y, (memW8 y).1 hy, rfl⟩
      have h2 := h1 0
      rw [Matrix.mulVecLin_apply, blockProjectionDifference_mulVec]
      exact h2
    · intro hw
      have h1 : (fun _ : Fin 4 => w) ∈ W4 := fun _ => hw
      rw [← H.2.2.2] at h1
      obtain ⟨z, hz, hz1⟩ := h1
      refine ⟨eInv z, (memW8 _).2 (by rw [e_eInv]; exact hz), ?_⟩
      rw [Matrix.mulVecLin_apply, blockProjectionDifference_mulVec, e_eInv]
      exact congrFun hz1 0

end PadicSections.G.ZarhinTrickAssembly
