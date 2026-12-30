import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitIntegrability
import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaIntegrand.EquivarianceAlgebra
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.RightTranslates
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

instance isAddHaarMeasureExtensionField : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
instance isAddHaarMeasure_base_dx_inst : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
instance sfx (ι : Type) [Fintype ι] : SigmaFinite (Measure.pi fun _ : ι => Q.Dx.dx) := inferInstance
instance sigmaFinitePiBaseMeasure (ι : Type) [Fintype ι] : SigmaFinite (Measure.pi fun _ : ι => Q.Dy.dx) := inferInstance
instance sfm (n r j : ℕ) : SigmaFinite (Q.muJ n r j) := by unfold ArtinGalois.EllipticWhittakerLocal.QL.muJ; infer_instance

def LowerUnipotentRowPart (n r j : ℕ) (v : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if h : i.val + 1 = j ∧ c.val < r then v ⟨c.val, h.2⟩ else 0

theorem nRow_eq {n r j : ℕ} (hrj : r < j) (v : Fin r → Q.x.K) : Q.nRow n r j v = 1 + LowerUnipotentRowPart Q n r j v := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.nRow, LowerUnipotentRowPart, of_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases h : i = c
  · subst h; split_ifs with h1 <;> first | (exfalso; omega) | simp
  · simp [h]

theorem Rm_mul_Rm_eq_zero {n r j : ℕ} (hrj : r < j) (v w : Fin r → Q.x.K) : LowerUnipotentRowPart Q n r j v * LowerUnipotentRowPart Q n r j w = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [LowerUnipotentRowPart, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem Rm_neg_eq_neg_Rm {n r j : ℕ} (v : Fin r → Q.x.K) : LowerUnipotentRowPart Q n r j (-v) = -LowerUnipotentRowPart Q n r j v := by
  refine Matrix.ext fun a b => ?_
  simp only [LowerUnipotentRowPart, of_apply, Matrix.neg_apply, Pi.neg_apply]
  split_ifs <;> simp

theorem nRow_inv {n r j : ℕ} (hrj : r < j) (v : Fin r → Q.x.K) : Q.nRow n r j v * Q.nRow n r j (-v) = 1 := by
  rw [nRow_eq Q hrj, nRow_eq Q hrj, Rm_neg_eq_neg_Rm, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Rm_mul_Rm_eq_zero Q hrj]
  abel

theorem ul_mul_ul_inv_eq_one {n r : ℕ} (hr : r ≤ n) (g : Q.x.G r) : Q.ul n g.val * Q.ul n (g⁻¹).val = 1 := by
  rw [← ArtinGaloisProofs.RowSubstitution.upperLeftEmbedding_mul₂ Q hr, ← Units.val_mul, mul_inv_cancel, Units.val_one, ArtinGaloisProofs.RowSubstitution.upperLeftEmbedding_one₂]

theorem nonsplitUnitriangular_rank_one (U : QL.Tri 1 → Q.y.K) : Q.unipotentQuotientRepresentative U = 1 := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.unipotentQuotientRepresentative, of_apply, Matrix.one_apply]
  have : i = c := Subsingleton.elim _ _
  simp [this]

theorem upperLeftEmbed_one (r : ℕ) : Q.upperLeftEmbed 1 r (1 : Matrix (Fin 1) (Fin 1) Q.x.K) = 1 := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.upperLeftEmbed, of_apply, Matrix.one_apply]
  split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; apply h2; ext; omega) | (exfalso; apply h3; ext; omega)

theorem unipotentCharacter_rank_one (U : QL.Tri 1 → Q.y.K) : Q.inertBaseUnipotentCharacter U = 1 := by
  have : IsEmpty (QL.Tri 1) := ⟨fun p => by have := p.2; simp [Fin.lt_def] at this⟩
  simp [QL.inertBaseUnipotentCharacter]

theorem integrable_left_of_inertOrbitalJointIntegrable (hJ : InertOrbitalJointIntegrable (F := F) (k := k)) {m r' : ℕ} (h2r : 2 * (r' + 1) < m + 1) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) {j : ℕ} (hj : r' + 1 < j)
    (hjn : j + (r' + 1) ≤ m + 1) (x : Fin (r' + 1) → Q.x.K) (g : Q.x.G (r' + 1)) :
    Integrable (fun p => Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) (j - 1)))
      (Q.uP (m + 1) (r' + 1) (j - 1) p * Q.nRow (m + 1) (r' + 1) j x * Q.ul (m + 1) g.val)) *
      conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) p))) (Q.muJ (m + 1) (r' + 1) (j - 1)) := by
  have hr : r' + 1 ≤ m + 1 := by omega
  set N := Q.ul (m + 1) (g⁻¹).val * Q.nRow (m + 1) (r' + 1) j x * Q.ul (m + 1) g.val with hNdef
  have hNu : IsUnit N.det := by
    refine Matrix.isUnit_det_of_right_inverse (B := Q.ul (m + 1) (g⁻¹).val * Q.nRow (m + 1) (r' + 1) j (-x) *
      Q.ul (m + 1) g.val) ?_
    have e1 : Q.ul (m + 1) g.val * Q.ul (m + 1) (g⁻¹).val = 1 := ul_mul_ul_inv_eq_one Q hr g
    simp only [hNdef, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q.ul (m + 1) g.val) (Q.ul (m + 1) (g⁻¹).val), e1, Matrix.one_mul,
      ← Matrix.mul_assoc (Q.nRow (m + 1) (r' + 1) j x), nRow_inv Q hj, Matrix.one_mul]
    have e2 : Q.ul (m + 1) (g⁻¹).val * Q.ul (m + 1) g.val = 1 := by
      have := ul_mul_ul_inv_eq_one Q hr g⁻¹
      rwa [inv_inv] at this
    exact e2
  have hT := test_tr Q hΦ N hNu
  have H := hJ G m r' h2r Q ω _ hT (j - 1) (by omega) (by omega) g
  revert H
  generalize hL : j - 1 + (r' + 1) - (m + 1) + 1 = L
  obtain rfl : L = 1 := by omega
  intro H
  have hE : IsEmpty (QL.Tri 1) := ⟨fun p => by have := p.2; simp [Fin.lt_def] at this⟩
  set u0 : QL.Tri 1 → Q.y.K := fun _ => 0
  rw [Measure.pi_of_empty (x := u0), Measure.dirac_prod,
    (measurableEmbedding_prodMk_left u0).integrable_map_iff] at H
  refine H.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Function.comp, nonsplitUnitriangular_rank_one, upperLeftEmbed_one, Matrix.one_mul, unipotentCharacter_rank_one, map_one, mul_one]
  congr 1
  rw [act_act]
  congr 2
  simp only [hNdef, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (Q.ul (m + 1) g.val) (Q.ul (m + 1) (g⁻¹).val), ul_mul_ul_inv_eq_one Q hr g, Matrix.mul_one]
  rfl

end ArtinGaloisProofs.QuadraticExtensionCoordinates
