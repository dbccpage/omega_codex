import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LocalDuality
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConvergence.FourierTransformSchwartz
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical Topology
noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace
namespace ArtinGaloisProofs.MatrixDoubleTransform
open ArtinGaloisProofs.LaurentPolynomialValue (P mu tr tr_eq localFieldBorelSpace borelSpaceGroup)
variable {x : LF} {n : ℕ}

def en (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv

def unflattenHomeomorph (e : Fin n × Fin n ≃ Fin (n * n)) : (Fin (n * n) → x.K) ≃ₜ P x n where
  toFun a i j := a (e (i, j))
  invFun φ k := φ (e.symm k).1 (e.symm k).2
  left_inv a := by funext k; simp
  right_inv φ := by funext i j; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem unflattenHomeomorph_mp (D : Ms x) (e : Fin n × Fin n ≃ Fin (n * n)) :
    MeasurePreserving (unflattenHomeomorph (x := x) e) (Measure.pi fun _ => D.dx) (mu D n) := by
  have := D.haar
  have hs : SigmaFinite D.dx := inferInstance
  have hU : Measurable (unflattenHomeomorph (x := x) e) := CompatibilityTheory.measurable_pi_lambda _ fun i => CompatibilityTheory.measurable_pi_lambda _ fun j => measurable_pi_apply (e (i, j))
  refine ⟨hU, ?_⟩
  refine (Measure.pi_eq_generateFrom (C := fun _ : Fin n => Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin n => {s : Set x.K | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => D.dx.toFiniteSpanningSetsIn) fun s hs => ?_).symm
  choose t ht he using hs
  have hm : ∀ i, MeasurableSet (s i) := fun i => by
    rw [← he i]; exact MeasurableSet.univ_pi fun j => ht i j trivial
  rw [Measure.map_apply hU (MeasurableSet.univ_pi hm)]
  have : unflattenHomeomorph (x := x) e ⁻¹' Set.univ.pi s = Set.univ.pi fun k => t (e.symm k).1 (e.symm k).2 := by
    ext a
    simp only [Set.mem_preimage, Set.mem_univ_pi, ← he]
    exact ⟨fun h k => by have := h (e.symm k).1 (e.symm k).2; simpa [unflattenHomeomorph] using this,
      fun h i j => by have := h (e (i, j)); simpa [unflattenHomeomorph] using this⟩
  rw [this, Measure.pi_pi, ← e.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← he i, Measure.pi_pi]
  simp

theorem hat_hat (D : Ms x) (hd : LocalCorrespondence.DualWhittakerAndFourierClosed) {φ : Fn x n} (hφ : IsSchwartzVanishingIf false φ) (u : P x n) :
    godementJacquetFourier D (godementJacquetFourier D φ) u = φ (-u) := by
  let G := unflattenHomeomorph (x := x) (en n)
  let F := unflattenHomeomorph (x := x) ((Equiv.prodComm _ _).trans (en n))
  let φ' : (Fin (n * n) → x.K) → ℂ := fun a => (φ : P x n → ℂ) (G a)
  have h1 : IsLocallyConstant φ' := hφ.1.1.comp_continuous G.continuous
  have h2 : HasCompactSupport φ' := hφ.1.2.comp_homeomorph G
  have hh := ((hd x).2 D (n * n) φ' h1 h2).2.2.2
  have key : ∀ c, godementJacquetFourier D φ (F c) = LocalCorrespondence.hat D φ' c := fun c => by
    unfold godementJacquetFourier LocalCorrespondence.hat
    rw [← (unflattenHomeomorph_mp D (en n)).integral_comp G.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    show φ' a * (D.ψ (tr (F c) (G a)) : ℂ) = φ' a * _
    congr 3
    rw [tr_eq, Finset.sum_comm]
    simp only [dotProduct, ← (en n).sum_comp, Fintype.sum_prod_type]
    simp [F, G, unflattenHomeomorph, mul_comm]
  let b : Fin (n * n) → x.K := fun k => u ((en n).symm k).1 ((en n).symm k).2
  calc godementJacquetFourier D (godementJacquetFourier D φ) u = LocalCorrespondence.hat D (LocalCorrespondence.hat D φ') b := by
        show (∫ l : P x n, godementJacquetFourier D φ l * (D.ψ (tr u l) : ℂ) ∂mu D n) = _
        rw [← (unflattenHomeomorph_mp D ((Equiv.prodComm _ _).trans (en n))).integral_comp F.measurableEmbedding]
        refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
        show godementJacquetFourier D φ (F a) * _ = LocalCorrespondence.hat D φ' a * _
        rw [key]
        congr 3
        rw [tr_eq]
        simp only [dotProduct, ← (en n).sum_comp, Fintype.sum_prod_type]
        simp [b, unflattenHomeomorph, mul_comm]
    _ = φ (-u) := by
        rw [hh]
        show (φ : P x n → ℂ) (G (-b)) = _
        congr 1
        funext i j
        simp [G, b, unflattenHomeomorph]

end ArtinGaloisProofs.MatrixDoubleTransform
