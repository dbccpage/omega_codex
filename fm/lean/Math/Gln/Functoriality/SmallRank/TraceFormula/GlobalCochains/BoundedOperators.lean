import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.HilbertSpace
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
def PlaceIso2R : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (δ : (A0 E n).I → Type)
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (μ : Measure (GC (n + 1))),
  μ.IsHaarMeasure → ∀ i : (A0 E n).I, ∃ (π : UnitaryContinuousRep (GC (n + 1))) (e : GlobalCochainSpace d δ ≃ₗᵢ[ℂ] CH π (δ i)),
  (∀ (B : GC (n + 1) → CochainMatrix (n + 1) (δ i)), (∀ P Q, Integrable (fun x => B x P Q) μ) →
    ∀ c, e (placeKernelOperator d μ i B c) = opF μ π B (e c)) ∧
  (∀ c : GlobalCochainSpace d δ, (∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ p, ∑ q : CochainIndex (n + 1) (δ i), kA (w i) g (p i) q •
      (L2A d).ρ (jP d i g) (c (Function.update p i q)) = c p) ↔ e c ∈ CoK (w i) π) ∧
  (∀ j, j ≠ i → ∀ B : GC (n + 1) → CochainMatrix (n + 1) (δ j), Ker (w j) B → ∃ A : π.E →L[ℂ] π.E,
      (∀ g v, A (π.ρ g v) = π.ρ g (A v)) ∧ ∀ c, e (placeKernelOperator d μ j B c) = cwL (CochainIndex (n + 1) (δ i)) A (e c)) ∧
  ∀ φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ, ∃ A : π.E →L[ℂ] π.E,
      (∀ g v, A (π.ρ g v) = π.ρ g (A v)) ∧ ∀ c, e (opFin d δ φ c) = cwL (CochainIndex (n + 1) (δ i)) A (e c)
namespace S
theorem ker_int {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {k : GC N → CochainMatrix N δ} (h : Ker w k)
    {μ : Measure (GC N)} (hμ : μ.IsHaarMeasure) (P Q) : Integrable (fun x => k x P Q) μ := by
  have hc : Continuous fun x => k x P Q := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨F, hF, e⟩ := h.sm P Q x
    have : ContinuousAt (fun y : GC N => F (y : Matrix (Fin N) (Fin N) ℂ)) x :=
      (hF.continuous.comp Units.continuous_val).continuousAt
    exact this.congr (e.mono fun y hy => hy.symm)
  have hs : HasCompactSupport fun x => k x P Q :=
    h.cs.comp_left (g := fun M : CochainMatrix N δ => M P Q) rfl
  exact hc.integrable_of_hasCompactSupport hs
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem continuous_jP (d : LatticeDatumChoices E n) (i) : Continuous (jP d i) := by
  unfold jP
  simp only [MonoidHom.coe_comp]
  exact (d.g.e.symm.continuous.comp (continuous_id.prodMk continuous_const)).comp
    (continuous_mulSingle (A := fun _ : (A0 E n).I => GC (n + 1)) i)
theorem map_mulSingle_comm {I K G : Type} [DecidableEq I] [Group K] [Group G] (f : (I → K) →* G) {i j : I} (h : j ≠ i) (x g : K) :
    f (Pi.mulSingle j x) * f (Pi.mulSingle i g) = f (Pi.mulSingle i g) * f (Pi.mulSingle j x) := by
  rw [← map_mul, ← map_mul]
  exact congrArg f (Pi.mulSingle_commute (f := fun _ : I => K) h x g).eq
theorem jP_comm_of_ne (d : LatticeDatumChoices E n) {i j} (h : j ≠ i) (x g) : jP d j x * jP d i g = jP d i g * jP d j x :=
  map_mulSingle_comm (I := (A0 E n).I) (K := GC (n + 1)) d.g.j1 h x g
theorem j2_comm (d : LatticeDatumChoices E n) (x) (a) : Glob.j2 d.g x * d.g.j1 a = d.g.j1 a * Glob.j2 d.g x := by
  show d.g.e.symm _ * d.g.e.symm _ = d.g.e.symm _ * d.g.e.symm _
  rw [← map_mul, ← map_mul]
  simp
end S
section
open S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (δ : (A0 E n).I → Type)
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (i : (A0 E n).I)
theorem placeKernelOperator_eq (μ : Measure (GC (n + 1))) (i) (B : GC (n + 1) → CochainMatrix (n + 1) (δ i)) (c : GlobalCochainSpace d δ) :
    placeKernelOperator d μ i B c = PI.opG (D := fun j => CochainIndex (n + 1) (δ j)) (L2A d) (jP d) μ i B c := rfl
abbrev piP : UnitaryContinuousRep (GC (n + 1)) := PI.tau (D := fun j => CochainIndex (n + 1) (δ j)) (L2A d) (jP d) i (continuous_jP d i)
abbrev eP : GlobalCochainSpace d δ ≃ₗᵢ[ℂ] CH (piP d δ i) (δ i) := PI.eI (D := fun j => CochainIndex (n + 1) (δ j)) (L2A d) (jP d) i (continuous_jP d i)
theorem c1 (μ : Measure (GC (n + 1))) (B : GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hB : ∀ P Q, Integrable (fun x => B x P Q) μ)
    (c : GlobalCochainSpace d δ) : eP d δ i (placeKernelOperator d μ i B c) = opF μ (piP d δ i) B (eP d δ i c) :=
  PI.cl1 (D := fun j => CochainIndex (n + 1) (δ j)) (σ := L2A d) (jj := jP d) (i := i) (hc := continuous_jP d i) (μ := μ) B hB c
theorem c2 (w : (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (c : GlobalCochainSpace d δ) :
    (∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ p, ∑ q : CochainIndex (n + 1) (δ i), kA w g (p i) q •
      (L2A d).ρ (jP d i g) (c (Function.update p i q)) = c p) ↔ eP d δ i c ∈ CoK w (piP d δ i) :=
  PI.cl2 (D := fun j => CochainIndex (n + 1) (δ j)) (σ := L2A d) (jj := jP d) (i := i) (hc := continuous_jP d i) (kA w)
    ((SymmetricComplexGL (n + 1)).K : Set _) c
theorem c3 (μ : Measure (GC (n + 1))) (hμ : μ.IsHaarMeasure) {j} (hj : j ≠ i) (w : (SymmetricComplexGL (n + 1)).CoefficientSystem (δ j))
    (B : GC (n + 1) → CochainMatrix (n + 1) (δ j)) (hk : Ker w B) : ∃ A : (piP d δ i).E →L[ℂ] (piP d δ i).E,
      (∀ g v, A ((piP d δ i).ρ g v) = (piP d δ i).ρ g (A v)) ∧
      ∀ c, eP d δ i (placeKernelOperator d μ j B c) = cwL (CochainIndex (n + 1) (δ i)) A (eP d δ i c) :=
  ⟨PI.KernelOnMultiplicity (D := fun j => CochainIndex (n + 1) (δ j)) (L2A d) (jP d) μ i (continuous_jP d i) hj (continuous_jP d j) B,
    fun g v => PI.kernelOnMultiplicity_comm (D := fun j => CochainIndex (n + 1) (δ j)) (σ := L2A d) (jj := jP d) (i := i) (hc := continuous_jP d i)
      (fun x g => jP_comm_of_ne d hj x g) g v,
    fun c => PI.cl3 (D := fun j => CochainIndex (n + 1) (δ j)) (σ := L2A d) (jj := jP d) (i := i) (hc := continuous_jP d i)
      (hj := hj) (hcj := continuous_jP d j) (ker_int hk hμ) c⟩
theorem c4 (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) : ∃ A : (piP d δ i).E →L[ℂ] (piP d δ i).E,
      (∀ g v, A ((piP d δ i).ρ g v) = (piP d δ i).ρ g (A v)) ∧
      ∀ c, eP d δ i (opFin d δ φ c) = cwL (CochainIndex (n + 1) (δ i)) A (eP d δ i c) :=
  ⟨PI.CoordinatewiseOperator (D := fun j => CochainIndex (n + 1) (δ j)) (L2A d) (jP d) i (continuous_jP d i) (SimpleTraceFormula.Op (L2f d) d.μf φ),
    fun g v => PI.Ac_comm (D := fun j => CochainIndex (n + 1) (δ j)) (σ := L2A d) (jj := jP d) (i := i) (hc := continuous_jP d i)
      (fun g v => PI.op_comm (L2A d) (Glob.j2 d.g) _ d.μf φ (jP d i g) (fun x => j2_comm d x _) v) g v,
    fun c => PI.cl4 (D := fun j => CochainIndex (n + 1) (δ j)) (σ := L2A d) (jj := jP d) (i := i) (hc := continuous_jP d i) _ c⟩
end
theorem placeIso2R : PlaceIso2R := fun E _ _ n d δ _ _ w μ hμ i => ⟨piP d δ i, eP d δ i,
  fun B hB c => c1 d δ i μ B hB c, fun c => c2 d δ i (w i) c,
  fun j hj B hk => c3 d δ i μ hμ hj (w j) B hk, fun φ => c4 d δ i φ⟩
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
namespace S
namespace KernelIntegratedOperator
theorem exists_clm_of_integrated_coefficients {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [SecondCountableTopology G] (π : UnitaryContinuousRep G) (μ : Measure G) {I J : Type} [Fintype I] [Fintype J]
    (b : I → J → G → ℂ) (hb : ∀ p q, Integrable (b p q) μ) (u : I → J → I) :
    ∃ K : PiLp 2 (fun _ : I => π.E) →L[ℂ] PiLp 2 (fun _ : I => π.E), ∀ c,
      K c = (WithLp.equiv 2 _).symm fun p => ∫ x, ∑ q, b p q x • π.ρ x (c (u p q)) ∂μ := by
  let L : PiLp 2 (fun _ : I => π.E) →L[ℂ] (I → π.E) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => π.E)).toContinuousLinearMap
  let T : PiLp 2 (fun _ : I => π.E) →L[ℂ] (I → π.E) := ContinuousLinearMap.pi fun p =>
    ∑ q : J, (π.op μ (hb p q)).comp ((ContinuousLinearMap.proj (u p q)).comp L)
  refine ⟨(PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => π.E)).symm.toContinuousLinearMap.comp T, fun c => ?_⟩
  ext p
  have key : ∫ x, ∑ q, b p q x • π.ρ x (c (u p q)) ∂μ = ∑ q, ∫ x, b p q x • π.ρ x (c (u p q)) ∂μ :=
    integral_finsetSum _ fun q _ => π.op_int (hb p q) (c (u p q))
  change (T c) p = ∫ x, ∑ q, b p q x • π.ρ x (c (u p q)) ∂μ
  rw [key]
  simp only [T, ContinuousLinearMap.pi_apply]
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun q _ => rfl
theorem gen {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [SecondCountableTopology G] [Group H] [TopologicalSpace H] (σ : UnitaryContinuousRep H) (j : G →* H) (hj : Continuous j)
    (μ : Measure G) {I J : Type} [Fintype I] [Fintype J]
    (b : I → J → G → ℂ) (hb : ∀ p q, Integrable (b p q) μ) (u : I → J → I) :
    ∃ K : PiLp 2 (fun _ : I => σ.E) →L[ℂ] PiLp 2 (fun _ : I => σ.E), ∀ c,
      K c = (WithLp.equiv 2 _).symm fun p => ∫ x, ∑ q, b p q x • σ.ρ (j x) (c (u p q)) ∂μ :=
  exists_clm_of_integrated_coefficients (restrictUnitaryRep σ j hj) μ b hb u
theorem exists_clm_eq_placeKernelOperator (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (δ : (A0 E n).I → Type)
    [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (μ : Measure (GC (n + 1))) (hμ : μ.IsHaarMeasure)
    (i : (A0 E n).I) (B : GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hB : ∀ P Q, Integrable (fun x => B x P Q) μ) :
    ∃ K : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ, ∀ c, K c = placeKernelOperator d μ i B c := by
  have h1 := gen (L2A d) (jP d i) (continuous_jP d i) μ (I := IxC E n δ) (J := CochainIndex (n + 1) (δ i)) (fun p q x => B x (p i) q) (fun p q => hB (p i) q)
    (fun p q => Function.update p i q)
  obtain ⟨K, hK⟩ := h1
  refine ⟨K, fun c => ?_⟩
  rw [hK c]
  rfl
end KernelIntegratedOperator
end S
end TwistedTraceFormula
end
end
