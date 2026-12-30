import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.WeightedKernels
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.PointwiseOperators
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.DiagonalBlockSum
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.BoundedOperators
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
abbrev rI (l : AlgebraicWeight₂ (A0 E n)) : ℕ := Fintype.card (IxC E n (fun i => Fin (l.d i) × Fin (l.d i)))
def eI (l : AlgebraicWeight₂ (A0 E n)) : IxC E n (fun i => Fin (l.d i) × Fin (l.d i)) ≃ Fin (rI l) := Fintype.equivFin _
abbrev VectorValuedL2Domain (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) : Type := L2 d.g.H (d.g.μ.restrict d.g.D) (rI l)
def CochainToL2Isometry (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →ₗᵢ[ℂ] VectorValuedL2Domain d l :=
  VectorValuedFunctions.Phi (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (eI l)
def inverseHeightPowerWeight (d : LatticeDatumChoices E n) (M : ℕ) (a : d.g.H) : ℝ := (htG d a ^ M)⁻¹
def cochainIndexedFunction (l : AlgebraicWeight₂ (A0 E n)) {X : Type} (G : X → EuclideanSpace ℂ (Fin (rI l))) (a : X)
    (p : IxC E n (fun i => Fin (l.d i) × Fin (l.d i))) : ℂ := G a (eI l p)
def T3 (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
    (μ : Measure (GC (n + 1))) (Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (j : (V × Fin (n + 1)) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2))))
    (G : d.g.H → EuclideanSpace ℂ (Fin (rI l))) (a : d.g.H) : EuclideanSpace ℂ (Fin (rI l)) :=
  WithLp.toLp 2 fun k => PointwiseOperatorFamily d l J V μ Q zQ j (cochainIndexedFunction l G) a ((eI l).symm k)
def PlaceOperatorProduct₂ (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
    (Kq : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) :
    GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) :=
  (Finset.univ.toList.map Kq).prod
end S
def S.InvSub3 : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J →
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ Q zQ, S.CoefficientKernelHypotheses l μ Q zQ → ∀ Kq Kz, S.IsGelfandKernelOperatorPair d l μ Q zQ Kq Kz →
  ∃ 𝒞 : Submodule ℂ (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))), (∀ u, u ∈ 𝒞 ↔ S.IsNoncuspidalInvariantCochain d l J u) ∧
    IsClosed (𝒞 : Set (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))) ∧
    (∀ i j, ∀ c ∈ 𝒞, S.HeckeKernelFamily d l J V Kq Kz i (S.HeckeKernelFamily d l J V Kq Kz j c) =
        S.HeckeKernelFamily d l J V Kq Kz j (S.HeckeKernelFamily d l J V Kq Kz i c) ∧
      S.HeckeKernelFamily d l J V Kq Kz i (star (S.HeckeKernelFamily d l J V Kq Kz j) c) =
        star (S.HeckeKernelFamily d l J V Kq Kz j) (S.HeckeKernelFamily d l J V Kq Kz i c)) ∧
    (∀ i, ∀ c ∈ 𝒞, S.HeckeKernelFamily d l J V Kq Kz i c ∈ 𝒞) ∧ (∀ i, ∀ c ∈ 𝒞, star (S.HeckeKernelFamily d l J V Kq Kz i) c ∈ 𝒞)
def S.ProdFam : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (ι : Type) [Fintype ι]
  (K : ι → W →L[ℂ] W) (𝒞 : Submodule ℂ W),
  (∀ i j, ∀ c ∈ 𝒞, K i (K j c) = K j (K i c) ∧ K i (star (K j) c) = star (K j) (K i c)) →
  (∀ i, ∀ c ∈ 𝒞, K i c ∈ 𝒞) → (∀ i, ∀ c ∈ 𝒞, star (K i) c ∈ 𝒞) →
  ∀ (L : List ι), 
    (∀ c ∈ 𝒞, (L.map K).prod c ∈ 𝒞 ∧ star (L.map K).prod c ∈ 𝒞 ∧
      (L.map K).prod (star (L.map K).prod c) = star (L.map K).prod ((L.map K).prod c)) ∧
    (∀ j, ∀ c ∈ 𝒞, K j ((L.map K).prod c) = (L.map K).prod (K j c) ∧
      K j (star (L.map K).prod c) = star (L.map K).prod (K j c) ∧
      (L.map K).prod (star (K j) c) = star (K j) ((L.map K).prod c)) ∧
    ∀ x : ι → ℂ, (∀ ε > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ j, ‖K j v - x j • v‖ < ε) →
      ∀ ε > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ j, ‖K j v - x j • v‖ < ε ∧ ‖(L.map K).prod v - (L.map x).prod • v‖ < ε
def S.OperatorFamilyPointwiseRealisation : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J →
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ Q zQ, S.CoefficientKernelHypotheses l μ Q zQ → ∀ Kq Kz, S.IsGelfandKernelOperatorPair d l μ Q zQ Kq Kz → ∀ j,
    (∀ G G', G =ᵐ[d.g.μ] G' → S.T3 d l J V μ Q zQ j G =ᵐ[d.g.μ.restrict d.g.D] S.T3 d l J V μ Q zQ j G') ∧
    (∀ c, (S.CochainToL2Isometry d l (S.HeckeKernelFamily d l J V Kq Kz j c) : d.g.H → EuclideanSpace ℂ (Fin (S.rI l))) =ᵐ[d.g.μ.restrict d.g.D]
      S.T3 d l J V μ Q zQ j (E4.per d.g.Γ d.g.D (S.CochainToL2Isometry d l c))) ∧
    ∀ M : ℕ, ∃ B : S.VectorValuedL2Domain d l →L[ℂ] S.VectorValuedL2Domain d l, ∀ u, (B u : d.g.H → EuclideanSpace ℂ (Fin (S.rI l))) =ᵐ[d.g.μ.restrict d.g.D]
      fun y => S.inverseHeightPowerWeight d M y • S.T3 d l J V μ Q zQ j (E8.gu d.g.Γ d.g.D (S.inverseHeightPowerWeight d M) u) y
def S.ProductKernelHilbertSchmidt : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J →
  ∀ Q zQ, S.CoefficientKernelHypotheses l μ Q zQ → ∀ Kq, (∀ i c, Kq i c = placeKernelOperator d μ i (Q i) c) →
  ∀ 𝒞 : Submodule ℂ (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))), (∀ u, u ∈ 𝒞 ↔ S.IsNoncuspidalInvariantCochain d l J u) →
  ∃ (M : ℕ) (K0 : S.VectorValuedL2Domain d l →L[ℂ] S.VectorValuedL2Domain d l) (a₀ : d.g.H → d.g.H → Fin (S.rI l) → Fin (S.rI l) → ℂ)
    (T₀ : (d.g.H → EuclideanSpace ℂ (Fin (S.rI l))) → d.g.H → EuclideanSpace ℂ (Fin (S.rI l))),
    S.HasKer K0 a₀ ∧ (Measurable fun p : d.g.H × d.g.H => a₀ p.1 p.2) ∧
    Integrable (fun p : d.g.H × d.g.H => S.inverseHeightPowerWeight d M p.1 ^ 2 * ∑ k, ∑ m, ‖a₀ p.1 p.2 k m‖ ^ 2)
      ((d.g.μ.restrict d.g.D).prod (d.g.μ.restrict d.g.D)) ∧
    (∀ c ∈ 𝒞, K0 (S.CochainToL2Isometry d l c) = S.CochainToL2Isometry d l (S.PlaceOperatorProduct₂ d l Kq c)) ∧
    (∀ G G', G =ᵐ[d.g.μ] G' → T₀ G =ᵐ[d.g.μ.restrict d.g.D] T₀ G') ∧
    (∀ c ∈ 𝒞, (S.CochainToL2Isometry d l (S.PlaceOperatorProduct₂ d l Kq c) : d.g.H → EuclideanSpace ℂ (Fin (S.rI l))) =ᵐ[d.g.μ.restrict d.g.D]
      T₀ (E4.per d.g.Γ d.g.D (S.CochainToL2Isometry d l c))) ∧
    ∃ B : S.VectorValuedL2Domain d l →L[ℂ] S.VectorValuedL2Domain d l, ∀ u, (B u : d.g.H → EuclideanSpace ℂ (Fin (S.rI l))) =ᵐ[d.g.μ.restrict d.g.D]
      fun y => S.inverseHeightPowerWeight d M y • T₀ (E8.gu d.g.Γ d.g.D (S.inverseHeightPowerWeight d M) u) y
def S.EigencochainOfPeriodicEigenfunction : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), TwistedTraceFormula.IsLevel J →
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ Q zQ, S.CoefficientKernelHypotheses l μ Q zQ →
  ∀ 𝒞 : Submodule ℂ (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))), (∀ u, u ∈ 𝒞 ↔ S.IsNoncuspidalInvariantCochain d l J u) →
  ∀ (M : ℕ) (x' : (V × Fin (n + 1)) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2))) → ℂ)
    (G : d.g.H → EuclideanSpace ℂ (Fin (S.rI l))), AEStronglyMeasurable G d.g.μ →
    (∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a) → ¬ (G =ᵐ[d.g.μ.restrict d.g.D] 0) →
    ∫⁻ y in d.g.D, ‖S.inverseHeightPowerWeight d M y • G y‖ₑ ^ 2 ∂d.g.μ ≠ ⊤ →
    (∀ j, S.T3 d l J V μ Q zQ j G =ᵐ[d.g.μ.restrict d.g.D] fun y => x' j • G y) →
    (∀ g : S.VectorValuedL2Domain d l, (∀ c ∈ 𝒞, ⟪S.CochainToL2Isometry d l c, g⟫_ℂ = 0) →
      MemLp (fun y => (S.inverseHeightPowerWeight d M y)⁻¹ • (g : d.g.H → EuclideanSpace ℂ (Fin (S.rI l))) y) 2 (d.g.μ.restrict d.g.D) →
      ∫ y in d.g.D, ⟪G y, (g : d.g.H → EuclideanSpace ℂ (Fin (S.rI l))) y⟫_ℂ ∂d.g.μ = 0) →
    ∃ G', S.GeneralizedEigenCochain d l J V μ Q zQ x' G'
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace OperatorFamilyProduct
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
theorem ht_meas : Measurable (htG d) := by
  have h := C.FundamentalDomainFolding.measurable_polygonVector (E := E) (N := n + 1) C.deg1 C.deg2
  unfold htG
  exact measurable_const.add (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp h)
theorem heightWeight_pos (M : ℕ) (y : d.g.H) : 0 < inverseHeightPowerWeight d M y := inv_pos.2 (pow_pos (HeightPositivity.ht_pos d y) M)
theorem measurable_wM (M : ℕ) : Measurable (inverseHeightPowerWeight d M) := ((ht_meas d).pow_const M).inv
theorem wM_mul_left_of_mem (M : ℕ) {γ : d.g.H} (hγ : γ ∈ d.g.Γ) (a : d.g.H) : inverseHeightPowerWeight d M (γ * a) = inverseHeightPowerWeight d M a := by
  simp only [inverseHeightPowerWeight, HeightPositivity.ht_gam d hγ]
theorem prodFam' (h : S.ProdFam) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {ι : Type}
    [Fintype ι] (K : ι → W →L[ℂ] W) (𝒞 : Submodule ℂ W)
    (c1 : ∀ i j, ∀ c ∈ 𝒞, K i (K j c) = K j (K i c) ∧ K i (star (K j) c) = star (K j) (K i c))
    (c2 : ∀ i, ∀ c ∈ 𝒞, K i c ∈ 𝒞) (c3 : ∀ i, ∀ c ∈ 𝒞, star (K i) c ∈ 𝒞) (L : List ι) (P : W →L[ℂ] W)
    (hP : (L.map K).prod = P) :
    (∀ c ∈ 𝒞, P c ∈ 𝒞 ∧ star P c ∈ 𝒞 ∧ P (star P c) = star P (P c)) ∧
    (∀ j, ∀ c ∈ 𝒞, K j (P c) = P (K j c) ∧ K j (star P c) = star P (K j c) ∧ P (star (K j) c) = star (K j) (P c)) ∧
    ∀ x : ι → ℂ, (∀ ε > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ j, ‖K j v - x j • v‖ < ε) →
      ∀ ε > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ j, ‖K j v - x j • v‖ < ε ∧ ‖P v - (L.map x).prod • v‖ < ε := by
  subst hP
  exact h W ι K 𝒞 c1 c2 c3 L
variable {l : AlgebraicWeight₂ (A0 E n)} {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {V : Finset (Pl E)}
theorem prod_map_operatorFamily_eq (Kq : (A0 E n).I → GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))
    (Kz : (A0 E n).I × Bool × Fin (n + 2) →
      GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) :
    ((Finset.univ.toList.map fun i => (Sum.inr (Sum.inl i) :
      (V × Fin (n + 1)) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2))))).map (S.HeckeKernelFamily d l J V Kq Kz)).prod =
      S.PlaceOperatorProduct₂ d l Kq := by
  rw [List.map_map]
  rfl
end OperatorFamilyProduct
end S
theorem S.eigenCochainExists_of (h3 : S.InvSub3) (hPF : S.ProdFam) (hT : S.OperatorFamilyPointwiseRealisation) (hH : S.ProductKernelHilbertSchmidt) (hX : S.EigencochainOfPeriodicEigenfunction) (hg : S.GenEig) :
    S.EigenCochainExists := by
  intro E _ _ n d l μ hμ hU J hJ Q zQ hQ V hV1 hV2 Kq Kz hK x hx hx0 ε hε
  have hf3 := h3 E n d l μ hμ hU J hJ V hV1 hV2 Q zQ hQ Kq Kz hK
  obtain ⟨𝒞, hmem, hcl, hcm, hinv, hinv'⟩ := hf3
  let L : List ((V × Fin (n + 1)) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2)))) :=
    Finset.univ.toList.map fun i => Sum.inr (Sum.inl i)
  have hfP := OperatorFamilyProduct.prodFam' hPF (S.HeckeKernelFamily d l J V Kq Kz) 𝒞 hcm hinv hinv' L (S.PlaceOperatorProduct₂ d l Kq) (OperatorFamilyProduct.prod_map_operatorFamily_eq d Kq Kz)
  obtain ⟨p1, p2, p3⟩ := hfP
  have hfH := hH E n d l μ hμ hU J hJ Q zQ hQ Kq hK.1 𝒞 hmem
  obtain ⟨M, K0, a₀, T₀, k1, k2, k3, k4, k5, k6, hB0⟩ := hfH
  have hfin : IsFiniteMeasure (d.g.μ.restrict d.g.D) := ⟨by rw [Measure.restrict_apply_univ]; exact d.g.vol⟩
  have hx0' : (L.map x).prod ≠ 0 := by
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨j, hj, hj0⟩ := List.mem_map.1 h0
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
    exact hx0 i hj0
  have hT' := hT E n d l μ hμ hU J hJ V hV1 hV2 Q zQ hQ Kq Kz hK
  have hfA := WeightedKernelBound.absOpt (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (eI l) hg d.g.hD 𝒞 hcl
    (S.HeckeKernelFamily d l J V Kq Kz) (S.PlaceOperatorProduct₂ d l Kq) hcm hinv hinv' p1 p2
    (OperatorFamilyProduct.heightWeight_pos d M) (OperatorFamilyProduct.measurable_wM d M) (fun γ hγ a => OperatorFamilyProduct.wM_mul_left_of_mem d M hγ a)
    (S.T3 d l J V μ Q zQ) T₀ (fun j => (hT' j).1) k5 (fun j => (hT' j).2.1) k6 (fun j => (hT' j).2.2 M) hB0
    K0 a₀ k1 k4 k2 k3 x (L.map x).prod
    (p3 x fun ε' hε' => by
      obtain ⟨v, hv, h1, h2⟩ := hx ε' hε'
      exact ⟨v, (hmem v).2 hv, h1, h2⟩) hx0' ε hε
  obtain ⟨x', hx', hxx, G, g1, g2, g3, g4, g5, g6⟩ := hfA
  have hG := hX E n d l μ hμ hU J hJ V hV1 hV2 Q zQ hQ 𝒞 hmem M x' G g1 g2 g3 g4 g5 g6
  have hJS : x' ∈ S.JointApproxPointSpectrum (S.IsNoncuspidalInvariantCochain d l J) (S.HeckeKernelFamily d l J V Kq Kz) := by
    intro δ hδ
    have hu' := hx' δ hδ
    obtain ⟨u, hu, h1, h2⟩ := hu'
    exact ⟨u, (hmem u).1 hu, h1, h2⟩
  exact ⟨x', hJS, hxx, hG⟩
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate ENNReal NNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace WeightRatios
open E4 E8 VectorValuedFunctions MatrixUnitOperators
section sums
variable {P ι' M : Type} [Fintype P] [Fintype ι'] [DecidableEq ι'] {r : ℕ} [AddCommMonoid M] [Module ℂ M]
theorem mat_sum (e : ι' ≃ Fin r) (u : P → ι') (c : P → ℂ) (f : Fin r → M) :
    ∑ m, (∑ q, if e.symm m = u q then c q else 0) • f m = ∑ q, c q • f (e (u q)) := by
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single (e (u q))]
  · simp
  · intro m _ hm
    have : e.symm m ≠ u q := fun h => hm (by rw [← h]; simp)
    simp [this]
  · simp
end sums
theorem ratio_real {c a b : ℝ} (hc : 1 ≤ c) (ha : 0 < a) (hb : 0 < b) (h : b ≤ c * a) (M : ℕ) :
    (a ^ M)⁻¹ ≤ c ^ M * (b ^ M)⁻¹ := by
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ hb.le h M
theorem exists_wM_le_mul_of_isCompact {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {Ω : Set d.g.H} (hΩ : IsCompact Ω) (M : ℕ) :
    ∃ Cw : ℝ≥0, ∀ z ∈ Ω, ∀ y, inverseHeightPowerWeight d M y ≤ Cw * inverseHeightPowerWeight d M (y * z) := by
  obtain ⟨c, hc, h⟩ := HeightPositivity.ht_ratio d hΩ
  have hc0 : 0 ≤ c ^ M := by positivity
  refine ⟨⟨c ^ M, hc0⟩, fun z hz y => ?_⟩
  exact ratio_real hc (HeightPositivity.ht_pos d y) (HeightPositivity.ht_pos d _) (h z hz y).2 M
end WeightRatios
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate ENNReal NNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace PlaceKernelPeriodization
open E4 E8 VectorValuedFunctions MatrixUnitOperators WeightRatios
theorem integrable_smul_of_norm_eq_const {X F : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {l : Measure X} {φ : X → ℂ} (hφ : Integrable φ l) {f : X → F}
    (hf : Continuous f) {C : ℝ} (hn : ∀ x, ‖f x‖ = C) : Integrable (fun x => φ x • f x) l :=
  (hφ.norm.mul_const C).mono' (hφ.1.smul hf.aestronglyMeasurable) (ae_of_all _ fun x => by rw [norm_smul, hn])
theorem toLp_c {r : ℕ} (f : Fin r → ℂ) (k : Fin r) : (WithLp.toLp 2 f : EuclideanSpace ℂ (Fin r)) k = f k := rfl
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
def bP (i : (A0 E n).I) (B : GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) (k m : Fin (rI l))
    (x : GC (n + 1)) : ℂ :=
  ∑ q : CochainIndex (n + 1) (Fin (l.d i) × Fin (l.d i)), if (eI l).symm m = Function.update ((eI l).symm k) i q then
    B x (((eI l).symm k) i) q else 0
variable {l} {μ : Measure (GC (n + 1))} {i : (A0 E n).I} {B : GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))}
theorem B_cont (hB : Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) B) (P Q) : Continuous fun x => B x P Q :=
  continuous_iff_continuousAt.2 fun x => by
    obtain ⟨F, hF, e⟩ := hB.sm P Q x
    have : ContinuousAt (fun y : GC (n + 1) => F (y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) x :=
      (hF.continuous.comp Units.continuous_val).continuousAt
    exact this.congr (e.mono fun y hy => hy.symm)
theorem measurable_placeKernelEntry (hB : Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) B) (k m) : Measurable (bP l i B k m) := by
  refine Finset.measurable_sum _ fun q _ => ?_
  by_cases h : (eI l).symm m = Function.update ((eI l).symm k) i q
  · simpa only [h, if_true] using (B_cont hB _ _).measurable
  · simpa only [h, if_false] using measurable_const
theorem integrable_bP (hB : Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) B) {μ : Measure (GC (n + 1))} (hμ : μ.IsHaarMeasure) (k m) :
    Integrable (bP l i B k m) μ := by
  refine integrable_finset_sum _ fun q _ => ?_
  by_cases h : (eI l).symm m = Function.update ((eI l).symm k) i q
  · simpa only [h, if_true] using S.ker_int hB hμ _ _
  · simp only [h, if_false]
    exact integrable_zero _ _ _
theorem ne_zero_of_bP_ne_zero {k m x} (h : bP l i B k m x ≠ 0) : B x ≠ 0 := by
  intro h0
  refine h (Finset.sum_eq_zero fun q _ => ?_)
  split_ifs
  · simp [h0]
  · rfl
variable (l)
def PlaceKernelVectorOperator (μ : Measure (GC (n + 1))) (i : (A0 E n).I) (B : GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (G : d.g.H → EuclideanSpace ℂ (Fin (rI l))) (a : d.g.H) : EuclideanSpace ℂ (Fin (rI l)) :=
  WithLp.toLp 2 fun k => placeKernelPointwise d μ i B (cochainIndexedFunction l G) a ((eI l).symm k)
variable {l}
theorem row (x : GC (n + 1)) (k : Fin (rI l)) (f : Fin (rI l) → ℂ) :
    ∑ q, B x (((eI l).symm k) i) q * f (eI l (Function.update ((eI l).symm k) i q)) = ∑ m, bP l i B k m x * f m := by
  have := mat_sum (eI l) (fun q => Function.update ((eI l).symm k) i q) (fun q => B x (((eI l).symm k) i) q) f
  simp only [smul_eq_mul] at this
  unfold bP
  exact this.symm
theorem placeKernelVectorOperator_apply (μ : Measure (GC (n + 1))) (G : d.g.H → EuclideanSpace ℂ (Fin (rI l))) (y : d.g.H) (k) :
    PlaceKernelVectorOperator d l μ i B G y k = ∫ x, ∑ m, bP l i B k m x * G (y * jP d i x) m ∂μ := by
  unfold PlaceKernelVectorOperator
  rw [toLp_c]
  unfold placeKernelPointwise cochainIndexedFunction
  exact integral_congr_ae (ae_of_all _ fun x => row x k fun m => G (y * jP d i x) m)
theorem cochain_placeOperator_of_integrable (c : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) (k : Fin (rI l))
    (hi : ∀ m, Integrable (fun x => bP l i B k m x •
      π0 (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (jP d i x) (c.ofLp ((eI l).symm m))) μ) :
    (placeKernelOperator d μ i B c).ofLp ((eI l).symm k) = ∑ m, ∫ x, bP l i B k m x •
      π0 (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (jP d i x) (c.ofLp ((eI l).symm m)) ∂μ := by
  have e1 : (placeKernelOperator d μ i B c).ofLp ((eI l).symm k) = ∫ x, ∑ q : CochainIndex (n + 1) (Fin (l.d i) × Fin (l.d i)),
      B x (((eI l).symm k) i) q • π0 (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (jP d i x)
        (c.ofLp (Function.update ((eI l).symm k) i q)) ∂μ := rfl
  refine e1.trans ((integral_congr_ae (ae_of_all _ fun x => ?_)).trans (integral_finsetSum _ fun m _ => hi m))
  have h2 := mat_sum (eI l) (fun q => Function.update ((eI l).symm k) i q) (fun q => B x (((eI l).symm k) i) q)
    (fun m => π0 (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (jP d i x) (c.ofLp ((eI l).symm m)))
  simp only [Equiv.symm_apply_apply] at h2
  exact h2.symm
theorem plT (hμ : μ.IsHaarMeasure) (hB : Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) B)
    (K : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))
    (hK : ∀ c, K c = placeKernelOperator d μ i B c) (M : ℕ) :
    (∀ G G', G =ᵐ[d.g.μ] G' → PlaceKernelVectorOperator d l μ i B G =ᵐ[d.g.μ.restrict d.g.D] PlaceKernelVectorOperator d l μ i B G') ∧
    (∀ c, (CochainToL2Isometry d l (K c) : d.g.H → EuclideanSpace ℂ (Fin (rI l))) =ᵐ[d.g.μ.restrict d.g.D]
      PlaceKernelVectorOperator d l μ i B (per d.g.Γ d.g.D (CochainToL2Isometry d l c))) ∧
    ∃ B' : VectorValuedL2Domain d l →L[ℂ] VectorValuedL2Domain d l, ∀ u, (B' u : d.g.H → EuclideanSpace ℂ (Fin (rI l))) =ᵐ[d.g.μ.restrict d.g.D]
      fun y => inverseHeightPowerWeight d M y • PlaceKernelVectorOperator d l μ i B (gu d.g.Γ d.g.D (inverseHeightPowerWeight d M) u) y := by
  have hfin : IsFiniteMeasure (d.g.μ.restrict d.g.D) := ⟨by rw [Measure.restrict_apply_univ]; exact d.g.vol⟩
  have hΩ : IsCompact ((jP d i) '' tsupport B) := hB.cs.isCompact.image (continuous_jP d i)
  have hw := exists_wM_le_mul_of_isCompact d hΩ M
  obtain ⟨Cw, hCw⟩ := hw
  have hi : ∀ (c : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) k m, Integrable (fun x => bP l i B k m x •
      π0 (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (jP d i x) (c.ofLp ((eI l).symm m))) μ := fun c k m =>
    integrable_smul_of_norm_eq_const (integrable_bP hB hμ k m) (((L2A d).cont _).comp (continuous_jP d i))
      (fun x => π0_norm (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) d.g.hD _ _)
  refine pack (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (eI l) d.g.hD (continuous_jP d i).measurable (measurable_placeKernelEntry hB) (integrable_bP hB hμ)
    (Ω := (jP d i) '' tsupport B) (fun x k m h => ⟨x, subset_tsupport _ (ne_zero_of_bP_ne_zero h), rfl⟩)
    (OperatorFamilyProduct.heightWeight_pos d M) (OperatorFamilyProduct.measurable_wM d M) (fun γ hγ a => OperatorFamilyProduct.wM_mul_left_of_mem d M hγ a) hCw (PlaceKernelVectorOperator d l μ i B) (placeKernelVectorOperator_apply d μ) K
    hi fun c k => (congrArg (fun u : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) => u.ofLp ((eI l).symm k)) (hK c)).trans
      (cochain_placeOperator_of_integrable d c k (hi c k))
end PlaceKernelPeriodization
end S
end TwistedTraceFormula
end
end
