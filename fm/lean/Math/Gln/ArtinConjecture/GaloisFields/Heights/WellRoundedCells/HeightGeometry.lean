import Gln.ArtinConjecture.GaloisFields.Heights.WellRoundedCells.CosetHeights
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
set_option autoImplicit false
open NumberField Matrix
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC finiteLatticeHeight IsTorsionFreeLevel)
open UnitaryCusps.UnitarySymmetricSpace₂ (congruenceByInverse archimedeanHeight archimedeanDetNormSq detF rationalToFiniteAdelic PosDefHermitianCell normalizedHeightGL actionNormalisingFactor)
open ArtinGalois.RCt (nrmA_pos facG_pos HtAll NorthcottLocalFiniteness₂ PropAll CountableCosetsGL CellStatementGL OrientationGL SmallG ConvG CoreG)
open scoped ComplexOrder
open scoped LinearAlgebra.Projectivization
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.t6_geo
theorem starHull_of {D : Type} [TopologicalSpace D] {r : ℕ} (ψ : D → Fin r → ℝ) (hψ : Topology.IsEmbedding ψ)
    (U : Set D) (hU : Convex ℝ (ψ '' U)) (x0 : D) (hx0 : x0 ∈ U) (C : Set D) (hC : IsCompact C) (hCU : C ⊆ U) :
    ArithmeticGroupCohomology.Top.StarHull U C :=
  ArithmeticGroupCohomology.MinimalHeightLines.starLem ψ hψ U C hC x0 hx0 fun c hc => hU.segment_subset ⟨x0, hx0, rfl⟩ ⟨c, hCU hc, rfl⟩
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
theorem rep_mem_span_lines {N : ℕ} (A : Set (IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N)))) (ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N))) (hℓ : ℓ ∈ A) :
    (ℓ : ℙ E (Fin N → E)).rep ∈ IntegralDuality.spn A := by
  refine (le_iSup₂ (f := fun ℓ (_ : ℓ ∈ A) => IntegralDuality.RepresentationLines.sub ℓ) ℓ hℓ) ?_
  rw [IntegralDuality.RepresentationLines.sub]
  exact (Projectivization.submodule_eq (K := E) (V := Fin N → E) ℓ).symm ▸ Submodule.mem_span_singleton_self _
def htFac {N : ℕ} {K : Subgroup (GLa E N)} (γ : GLq E N) (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) : ℝ :=
  finiteLatticeHeight (rationalToFiniteAdelic γ * Quotient.out (s := QuotientGroup.leftRel K) σ) (γ.val *ᵥ ℓ.rep) *
    detF (rationalToFiniteAdelic γ * Quotient.out (s := QuotientGroup.leftRel K) σ) ^ (N : ℝ)⁻¹
variable (hH : HtAll) {N : ℕ} {K : Subgroup (GLa E N)}
include hH
theorem htFac_pos (γ : GLq E N) (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) : 0 < htFac γ ℓ σ :=
  mul_pos ((hH E (Fin N)).2.1 _ _ (mulVec_ne γ ℓ.rep_nonzero)) (Real.rpow_pos_of_pos (finiteDetNorm_pos_of_heights hH _) _)
theorem htCos_via (γ : GLq E N) (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) :
    htCos K ℓ σ x = archimedeanHeight (γ • x).1 (γ.val *ᵥ ℓ.rep) * htFac γ ℓ σ := by
  rw [htCos, ← normalizedHeightGL_act hH γ x]
  simp only [normalizedHeightGL, htFac, mul_assoc]
theorem htCos_via' (γ : GLq E N) (ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N))) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) :
    htCos K ℓ σ x = archimedeanHeight (γ • x).1 (γ.val *ᵥ (ℓ : ℙ E (Fin N → E)).rep) * htFac γ ℓ σ := htCos_via hH γ ℓ σ x
theorem htCos_meet (hC : ConvG) {n : ℕ} {K : Subgroup (GLa E (n + 1))} (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E (n + 1)) K) (ε : ℝ)
    (hε : 0 < ε) (A : Finset (IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin (n + 1))))) (hA : IntegralDuality.spn (↑A : Set (IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin (n + 1))))) ≠ ⊤) :
    ∃ x : PosDefHermitianCell E (n + 1), ∀ ℓ ∈ A, htCos K ℓ σ x < ε := by
  classical
  obtain ⟨γ, hγ⟩ := move_last _ hA
  obtain ⟨r, φ, -, hφ⟩ := hC E n
  have hs : 0 ≤ ∑ ℓ ∈ A, htFac γ ℓ σ := Finset.sum_nonneg fun ℓ _ => (htFac_pos hH γ ℓ σ).le
  have hc : 0 < ε / (1 + ∑ ℓ ∈ A, htFac γ ℓ σ) := div_pos hε (by linarith)
  obtain ⟨Q, hQ⟩ := (hφ _ hc).2 (A.image fun ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin (n + 1))) => γ.val *ᵥ (ℓ : ℙ E (Fin (n + 1) → E)).rep) (by
    simp only [Finset.mem_image]; rintro _ ⟨ℓ, hℓ, rfl⟩; exact hγ _ (rep_mem_span_lines _ ℓ hℓ))
  refine ⟨γ⁻¹ • Q, fun ℓ hℓ => ?_⟩
  rw [htCos_via' hH γ, smul_inv_smul]
  have h1 := hQ _ (Finset.mem_image_of_mem _ hℓ)
  have h2 : htFac γ ℓ σ ≤ 1 + ∑ ℓ ∈ A, htFac γ ℓ σ := by
    have := Finset.single_le_sum (f := fun ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin (n + 1))) => htFac γ ℓ σ) (fun ℓ _ => (htFac_pos hH γ ℓ σ).le) hℓ
    linarith
  calc archimedeanHeight Q.1 _ * htFac γ ℓ σ < ε / (1 + ∑ ℓ ∈ A, htFac γ ℓ σ) * htFac γ ℓ σ := mul_lt_mul_of_pos_right h1 (htFac_pos hH γ ℓ σ)
    _ ≤ ε / (1 + ∑ ℓ ∈ A, htFac γ ℓ σ) * (1 + ∑ ℓ ∈ A, htFac γ ℓ σ) := mul_le_mul_of_nonneg_left h2 hc.le
    _ = ε := div_mul_cancel₀ _ (by linarith)
theorem htCos_conv (hC : ConvG) (hO : OrientationGL) {n : ℕ} {K : Subgroup (GLa E (n + 1))} (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E (n + 1)) K)
    (ε : ℝ) (hε : 0 < ε) (A : Finset (IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin (n + 1))))) (hA0 : A.Nonempty)
    (hA : IntegralDuality.spn (↑A : Set (IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin (n + 1))))) ≠ ⊤) (C : Set (PosDefHermitianCell E (n + 1))) (hCc : IsCompact C)
    (hCU : C ⊆ {x | ∀ ℓ ∈ A, htCos K ℓ σ x < ε}) : ArithmeticGroupCohomology.Top.StarHull {x | ∀ ℓ ∈ A, htCos K ℓ σ x < ε} C := by
  have := (hO E (n + 1)).1
  obtain ⟨γ, hγ⟩ := move_last _ hA
  obtain ⟨r, φ, hφe, hφ⟩ := hC E n
  obtain ⟨x0, hx0⟩ := htCos_meet hH hC σ ε hε A hA
  have hS : ∀ ℓ ∈ A, Convex ℝ (φ '' {Q | archimedeanHeight Q.1 (γ.val *ᵥ (ℓ : ℙ E (Fin (n + 1) → E)).rep) < ε / htFac γ ℓ σ}) :=
    fun ℓ hℓ => (hφ _ (div_pos hε (htFac_pos hH γ ℓ σ))).1 _ (hγ _ (rep_mem_span_lines _ ℓ hℓ))
  have hmem : ∀ x, (∀ ℓ ∈ A, htCos K ℓ σ x < ε) ↔
      ∀ ℓ ∈ A, archimedeanHeight (γ • x).1 (γ.val *ᵥ (ℓ : ℙ E (Fin (n + 1) → E)).rep) < ε / htFac γ ℓ σ :=
    fun x => forall₂_congr fun ℓ _ => by rw [htCos_via' hH γ, lt_div_iff₀ (htFac_pos hH γ ℓ σ)]
  refine starHull_of (φ ∘ (γ • ·)) (hφe.comp (Homeomorph.smul γ).isEmbedding) {x | ∀ ℓ ∈ A, htCos K ℓ σ x < ε} ?_ x0 hx0
    C hCc hCU
  obtain ⟨ℓ0, hℓ0⟩ := hA0
  intro p hp q hq a b ha hb hab
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hq
  have hz : ∀ ℓ ∈ A, ∃ R ∈ {Q : PosDefHermitianCell E (n + 1) | archimedeanHeight Q.1 (γ.val *ᵥ (ℓ : ℙ E (Fin (n + 1) → E)).rep) < ε / htFac γ ℓ σ},
      φ R = a • φ (γ • x) + b • φ (γ • y) := fun ℓ hℓ =>
    hS ℓ hℓ ⟨γ • x, (hmem x).1 hx ℓ hℓ, rfl⟩ ⟨γ • y, (hmem y).1 hy ℓ hℓ, rfl⟩ ha hb hab
  obtain ⟨R, -, hR⟩ := hz ℓ0 hℓ0
  refine ⟨γ⁻¹ • R, (hmem _).2 fun ℓ hℓ => ?_, by simp [hR]⟩
  obtain ⟨R', hR', e⟩ := hz ℓ hℓ
  rw [smul_inv_smul, ← hφe.injective (e.trans hR.symm)]
  exact hR'
def heightGeometricDatum (hH : HtAll) (hL : NorthcottLocalFiniteness₂) (hP : PropAll) (hCt : CountableCosetsGL) (hCe : CellStatementGL) (hO : OrientationGL) (hS : SmallG)
    (hC : ConvG) (hCo : CoreG) {n : ℕ} (K : Subgroup (GLa E (n + 1))) (hK : IntegralDuality.IsGeneralLinearLevel K) (hNt : IsTorsionFreeLevel (rationalToAdelicGL₅ E (n + 1)) K) :
    IntegralDuality.HoroballGeometricDatum (ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E (n + 1)) K) (IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep E (Fin (n + 1)))).spanDownwardFamily
      (Fintype.card (AutomorphicRepresentationsGL.CP E) * (n + 1) ^ 2 - 1) where
  D := PosDefHermitianCell E (n + 1)
  nice :=
    { cts := (hO E (n + 1)).1
      cell := hCe E (n + 1) n.succ_pos
      ori := (hO E (n + 1)).2
      cnt := hCt E (n + 1) K hK
      prop := finite_smul_mem_compact_and_smul_coset hH hP hK.1
      free := eq_one_of_neat_of_fixed hH hP hK.1 hNt }
  ne := ⟨Projectivization.mk E (Pi.single (0 : Fin (n + 1)) (1 : E)) fun h => by simpa using congrFun h 0⟩
  ht := htCos K
  pos := htCos_pos hH
  cont := htCos_cont hH
  inv := htCos_inv hH hK.1
  locallyFiniteHeight := finite_lines_cosetHeight_lt_one hH hL
  small σ x := htCos_small hH hS n.succ_pos σ x
  meet σ ε hε A hA := htCos_meet hH hC σ ε hε A hA
  conv σ ε hε A hA0 hA C hC' hCU := htCos_conv hH hC hO σ ε hε A hA0 hA C hC' hCU
  core ε hε := exists_compact_of_le_cosetHeight hH hCo hK.1 n.succ_pos hK ε hε
end ArtinGaloisProofs.t6_geo
open ArtinGaloisProofs.t6_geo in
theorem ArtinGalois.RCt.geoOf_holds : ArtinGalois.RCt.GeoOf := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 E _ _ _ N K hN hK hNt
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact ⟨heightGeometricDatum h1 h2 h3 h4 h5 h6 h7 h8 h9 K hK hNt, fun h => htCos_shift h1 hK.1 h⟩
end
