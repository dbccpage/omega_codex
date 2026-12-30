import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.LabelsReduction
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.Leibniz
import Gln.ArtinConjecture.GaloisFields.Topology.TruncationTriangulation.OrbitRepresentatives
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelHadamardSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.LabelledCapChange ArtinSoluble

def Prism : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (L : X.Z → GL (Fin N) K) (ϑ : X.ValuedDifferentialForm X.q), X.Std → IsLabelling₂ X L → X.Closed false ϑ →
  ∃ P : FiniteAdelicGeneralLinear₂ K N → (Fin X.q → X.Z) → X.δ → ℂ,
    (∀ (g : GL (Fin N) K) (a u : FiniteAdelicGeneralLinear₂ K N), u ∈ X.U → ∀ τ : Fin X.q → X.Z, (∀ i, (τ i).1 ∈ X.cone) →
      P (iK K N g * a * u) (ArtinGalois.SmallTriangulationOrientation.tr X g τ) = X.ρ false g *ᵥ P a τ) ∧
    (X.q = 0 → ∀ a τ, P a τ = 0) ∧
    ∀ (a : FiniteAdelicGeneralLinear₂ K N) (τ : Fin (X.q + 1) → X.Z), (∀ i, (τ i).1 ∈ X.cone) →
      X.straightSimplexDeRhamMap ϑ a (fun i => ptγ X (L (τ i))) - X.straightSimplexDeRhamMap ϑ a (fun i => (τ i).1) =
        ∑ k : Fin (X.q + 1), ((-1 : ℂ) ^ k.val) • P a (fun i => τ (k.succAbove i))

def LabelHadamard : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (c : ℝ) (L : X.Z → GL (Fin N) K) (d : ℕ) (t : Fin d → X.Z), X.Std → 0 < c → c < 1 / (2 * N) → IsLabelling₂ X L →
  (∀ i, (t i).1 ∈ X.cone) → (∀ i j, (t i).2 = (t j).2) → ArtinGalois.SmallTriangulationOrientation.Small X t → X.Bdc c (Finset.univ.image t) →
  ¬ ArtinSoluble.L.Op.Spans (List.ofFn fun i => L (t i))

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem vectorChainEval_zero (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ) : evV X F 0 = 0 :=
  Finsupp.sum_zero_index

theorem vectorChainEval_single (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ) (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N)
    (v : X.δ → ℂ) : evV X F (Finsupp.single x v) = F x.1 x.2 v :=
  Finsupp.sum_single_index (map_zero _)

theorem vectorChainEval_sum (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ) {ι : Type} (s : Finset ι)
    (z : ι → VCh X) : evV X F (∑ i ∈ s, z i) = ∑ i ∈ s, evV X F (z i) := by
  induction s using Finset.induction_on with
  | empty => simp [vectorChainEval_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, vectorChainEval_add, ih]

theorem vectorChainBoundary_zero : bdV X 0 = 0 := Finsupp.sum_zero_index

theorem vectorChainBoundary_sum {ι : Type} (s : Finset ι) (z : ι → VCh X) : bdV X (∑ i ∈ s, z i) = ∑ i ∈ s, bdV X (z i) := by
  induction s using Finset.induction_on with
  | empty => simp [vectorChainBoundary_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, vectorChainBoundary_add, ih]

theorem vectorChainBoundary_single (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) :
    bdV X (Finsupp.single x v) =
      ∑ k ∈ Finset.range x.1.length, Finsupp.single (x.1.eraseIdx k, x.2) (((-1 : ℂ) ^ k) • v) :=
  Finsupp.sum_single_index (by simp)

theorem spans_map (g : GL (Fin N) K) (l : List (GL (Fin N) K)) :
    ArtinSoluble.L.Op.Spans (l.map (g * ·)) ↔ ArtinSoluble.L.Op.Spans l := by
  unfold ArtinSoluble.L.Op.Spans
  constructor
  · intro h x hx
    have h1 := h (x ᵥ* (g⁻¹).val) fun γ hγ i hi => by
      obtain ⟨γ', hγ', rfl⟩ := List.mem_map.1 hγ
      rw [Units.val_mul, ← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul (x) ((g⁻¹).val) g.val, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
      exact hx γ' hγ' i hi
    have h2 := congrArg (fun y => y ᵥ* g.val) h1
    simpa [Matrix.vecMul_vecMul, ← Units.val_mul] using h2
  · intro h x hx
    have h1 := h (x ᵥ* g.val) fun γ hγ i hi => by
      have := hx (g * γ) (List.mem_map.2 ⟨γ, hγ, rfl⟩) i hi
      rwa [Units.val_mul, ← Matrix.vecMul_vecMul] at this
    have h2 := congrArg (fun y => y ᵥ* (g⁻¹).val) h1
    simpa [Matrix.vecMul_vecMul, ← Units.val_mul] using h2

theorem not_spans_of_subset {l l' : List (GL (Fin N) K)} (hs : ∀ γ ∈ l, γ ∈ l') (h : ¬ ArtinSoluble.L.Op.Spans l') :
    ¬ ArtinSoluble.L.Op.Spans l := fun hl => h fun x hx => hl x fun γ hγ => hx γ (hs γ hγ)

end
open ArtinGaloisProofs.CapProductCycle in
theorem leibniz_alternating_sum_eraseIdx (W : List ℕ → ℕ → ℂ) (p q' : ℕ) (hW : ∀ s k, p + 1 ≤ k → W s k = W s (p + 1)) :
    ∑ k ∈ Finset.range (p + 2), (-1 : ℂ) ^ k * W (List.range' (p + 1) (q' + 1)) k =
    ∑ k ∈ Finset.range (p + 1 + (q' + 1)), (-1 : ℂ) ^ k * W ((List.range' p (q' + 1)).map (sk k)) k +
    (-1 : ℂ) ^ (p + 1) * ∑ j ∈ Finset.range (q' + 2), (-1 : ℂ) ^ j * W ((List.range' p (q' + 2)).eraseIdx j) (p + 1) := by
  have h1 : ∀ k ∈ Finset.range (p + 1), (List.range' p (q' + 1)).map (sk k) = List.range' (p + 1) (q' + 1) := by
    intro k hk
    have := Finset.mem_range.1 hk
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range', sk]
    rw [if_neg (by omega)]
    omega
  have h2 : ∀ j ∈ Finset.range (q' + 1), (List.range' p (q' + 1)).map (sk (p + 1 + j)) =
      (List.range' p (q' + 2)).eraseIdx (j + 1) := by
    intro j hj
    have := Finset.mem_range.1 hj
    refine List.ext_getElem (by simp only [List.length_map, List.length_range', List.length_eraseIdx]; split_ifs <;> omega) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range', sk, List.getElem_eraseIdx]
    split_ifs <;> omega
  have h3 : (List.range' p (q' + 2)).eraseIdx 0 = List.range' (p + 1) (q' + 1) := by
    refine List.ext_getElem (by simp only [List.length_range', List.length_eraseIdx]; split_ifs <;> omega) fun i h₁ h₂ => ?_
    simp only [List.getElem_range', List.getElem_eraseIdx]
    split_ifs <;> omega
  rw [Finset.sum_range_add (fun k => (-1 : ℂ) ^ k * W ((List.range' p (q' + 1)).map (sk k)) k),
    Finset.sum_range_succ' (fun j => (-1 : ℂ) ^ j * W ((List.range' p (q' + 2)).eraseIdx j) (p + 1)),
    Finset.sum_range_succ (fun k => (-1 : ℂ) ^ k * W (List.range' (p + 1) (q' + 1)) k),
    (Finset.sum_congr rfl fun k hk => by rw [h1 k hk] : ∑ k ∈ Finset.range (p + 1), (-1 : ℂ) ^ k * W ((List.range' p (q' + 1)).map (sk k)) k = ∑ k ∈ Finset.range (p + 1), (-1 : ℂ) ^ k * W (List.range' (p + 1) (q' + 1)) k)]
  rw [h3, mul_add, Finset.mul_sum]
  have h4 : ∑ j ∈ Finset.range (q' + 1), (-1 : ℂ) ^ (p + 1 + j) * W ((List.range' p (q' + 1)).map (sk (p + 1 + j))) (p + 1 + j)
      + ∑ j ∈ Finset.range (q' + 1), (-1 : ℂ) ^ (p + 1) * ((-1 : ℂ) ^ (j + 1) * W ((List.range' p (q' + 2)).eraseIdx (j + 1)) (p + 1)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [h2 j hj, hW _ _ (by omega), pow_add, pow_add, pow_succ]
    ring
  linear_combination -h4

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def gW {D : ℕ} (hD : X.q + X.q' = D) (hq : 0 < X.q) (L : X.Z → GL (Fin N) K) (P : FiniteAdelicGeneralLinear₂ K N → (Fin X.q → X.Z) → X.δ → ℂ)
    (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ) (t : Fin D → X.Z) : ℂ :=
  if (∀ i, (t i).1 ∈ X.cone) ∧ (∀ i j, (t i).2 = (t j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X t then
    F (List.ofFn fun b : Fin (X.q' + 1) => L (t ⟨X.q - 1 + b.val, by have := b.isLt; omega⟩)) (t ⟨0, by omega⟩).2.out
      (P (t ⟨0, by omega⟩).2.out fun i : Fin X.q => t ⟨i.val, by have := i.isLt; omega⟩)
  else 0

theorem gW_tr_eq {D : ℕ} (hD : X.q + X.q' = D) (hq : 0 < X.q) {L : X.Z → GL (Fin N) K}
    {P : FiniteAdelicGeneralLinear₂ K N → (Fin X.q → X.Z) → X.δ → ℂ} {F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) →ₗ[ℂ] ℂ}
    (hL : IsLabelling₂ X L) (hF : Inv X F)
    (hP : ∀ (g : GL (Fin N) K) (a u : FiniteAdelicGeneralLinear₂ K N), u ∈ X.U → ∀ τ : Fin X.q → X.Z, (∀ i, (τ i).1 ∈ X.cone) →
      P (iK K N g * a * u) (ArtinGalois.SmallTriangulationOrientation.tr X g τ) = X.ρ false g *ᵥ P a τ)
    (g : GL (Fin N) K) (t : Fin D → X.Z) :
    gW X hD hq L P F (ArtinGalois.SmallTriangulationOrientation.tr X g t) = gW X hD hq L P F t := by
  have htr : ArtinGalois.SmallTriangulationOrientation.tr X g⁻¹ (ArtinGalois.SmallTriangulationOrientation.tr X g t) = t := by
    rw [ArtinGaloisProofs.TriangulationFreenessSplit.tr_tr, inv_mul_cancel, ArtinGaloisProofs.TriangulationFreenessSplit.tr_one]
  have hc : ((∀ i, (ArtinGalois.SmallTriangulationOrientation.tr X g t i).1 ∈ X.cone) ∧ (∀ i j, (ArtinGalois.SmallTriangulationOrientation.tr X g t i).2 = (ArtinGalois.SmallTriangulationOrientation.tr X g t j).2) ∧
      ArtinGalois.SmallTriangulationOrientation.Small X (ArtinGalois.SmallTriangulationOrientation.tr X g t)) ↔ ((∀ i, (t i).1 ∈ X.cone) ∧ (∀ i j, (t i).2 = (t j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X t) := by
    have hs : ArtinGalois.SmallTriangulationOrientation.Small X (ArtinGalois.SmallTriangulationOrientation.tr X g t) ↔ ArtinGalois.SmallTriangulationOrientation.Small X t :=
      ⟨fun h => htr ▸ ArtinGaloisProofs.TriangulationFreenessSplit.small_tr X g⁻¹ h, fun h => ArtinGaloisProofs.TriangulationFreenessSplit.small_tr X g h⟩
    rw [hs]
    simp only [ArtinGalois.SmallTriangulationOrientation.tr, Setup.vertexAction₂, ArtinGaloisProofs.StabilizerFiniteness.act_cone_iff, smul_left_cancel_iff]
  unfold gW
  by_cases h : (∀ i, (t i).1 ∈ X.cone) ∧ (∀ i j, (t i).2 = (t j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X t
  · rw [if_pos h, if_pos (hc.2 h)]
    have e : (ArtinGalois.SmallTriangulationOrientation.tr X g t ⟨0, by omega⟩).2 = QuotientGroup.mk (iK K N g * (t ⟨0, by omega⟩).2.out) := by
      simp only [ArtinGalois.SmallTriangulationOrientation.tr, Setup.vertexAction₂]
      conv_lhs => rw [← QuotientGroup.out_eq' (t ⟨0, by omega⟩).2]
      rfl
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * (t ⟨0, by omega⟩).2.out)
    have hl : (List.ofFn fun b : Fin (X.q' + 1) => L (ArtinGalois.SmallTriangulationOrientation.tr X g t ⟨X.q - 1 + b.val, by have := b.isLt; omega⟩)) =
        (List.ofFn fun b : Fin (X.q' + 1) => L (t ⟨X.q - 1 + b.val, by have := b.isLt; omega⟩)).map (g * ·) := by
      rw [List.map_ofFn]
      congr 1
      funext b
      exact hL.1 g _ (h.1 _)
    have hp := hP g (t ⟨0, by omega⟩).2.out u u.2 (fun i : Fin X.q => t ⟨i.val, by have := i.isLt; omega⟩) fun i => h.1 _
    have hp' : P (iK K N g * (t ⟨0, by omega⟩).2.out * u) (fun i : Fin X.q => X.vertexAction₂ g (t ⟨i.val, by have := i.isLt; omega⟩)) =
        X.ρ false g *ᵥ P (t ⟨0, by omega⟩).2.out (fun i : Fin X.q => t ⟨i.val, by have := i.isLt; omega⟩) := hp
    rw [e, hu, hl, hF.2 u u.2, hF.1]
    simp only [ArtinGalois.SmallTriangulationOrientation.tr]
    rw [hp', LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    have h1 : (X.ρ true g)ᵀ * X.ρ false g = 1 := by
      simp only [Setup.ρ, if_true, Bool.false_eq_true, if_false, Matrix.transpose_transpose]
      exact ArtinGaloisProofs.CapProductCycle.tensorRep_inv_mul X g
    rw [h1, Matrix.one_mulVec]
  · rw [if_neg h, if_neg (fun hh => h (hc.1 hh))]

theorem ofFn_label_translate {L : X.Z → GL (Fin N) K} (hL : IsLabelling₂ X L) (g : GL (Fin N) K) {D : ℕ} (t : Fin D → X.Z)
    (h : ∀ i, (t i).1 ∈ X.cone) :
    (List.ofFn fun i => L (ArtinGalois.SmallTriangulationOrientation.tr X g t i)) = (List.ofFn fun i => L (t i)).map (g * ·) := by
  rw [List.map_ofFn]
  congr 1
  funext b
  exact hL.1 g _ (h _)
end

end ArtinGaloisProofs.LabelHadamardSplit
