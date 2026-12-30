import Gln.AbelianVarieties.MumfordTate.ThetaModels.PointTateTensors
import Gln.AbelianVarieties.MumfordTate.ThetaModels.SpecialPointGaloisLaw
import Gln.AbelianVarieties.MumfordTate.ThetaModels.SpecialPointInertia
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.ComplexMultiplication.TateIffHodge
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.FieldExtension

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

theorem periodMatrix_mul_left_cancel {Ω : Mat ℂ g} (h : Sieg Ω) {M M' : Mat ℝ (g + g)}
    (e : NormalizedPeriodMatrix Ω * cx M = NormalizedPeriodMatrix Ω * cx M') : M = M' := by
  ext i j
  have : (fun a => M a j) = fun a => M' a j :=
    h.mulVec_bijective.1 (funext fun r => congrFun (congrFun e r) j)
  exact congrFun this i

theorem isHodgeMatrix_periodMatrix_iff {Ω : Mat ℂ g} {z : ℂ} {M : Mat ℝ (g + g)} :
    IsHodgeMatrix (fun i r => NormalizedPeriodMatrix Ω r i) z M ↔ NormalizedPeriodMatrix Ω * cx M = z • NormalizedPeriodMatrix Ω := by
  constructor
  · intro h
    ext r j
    have := congrFun (h j) r
    simp only [Finset.sum_apply, Pi.smul_apply, real_smul, smul_eq_mul] at this
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, this, cx, Matrix.map_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro h j
    ext r
    have := congrFun (congrFun h r) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, cx, Matrix.map_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, real_smul, smul_eq_mul, ← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem complexify_standardSymplectic : cx (StandardAlternatingMatrix₂ ℝ g) = StandardAlternatingMatrix₂ ℂ g := symplecticForm_map ofRealHom

theorem cspecial_factor {Q : Matrix (Fin g) (Fin (g + g)) ℂ} (h : Q * StandardAlternatingMatrix₂ ℂ g = I • Q) :
    Q = Q.submatrix id (Fin.natAdd g) * NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) := by
  ext r j
  induction j using Fin.addCases with
  | left i =>
    have := congrFun (congrFun h r) (Fin.natAdd g i)
    simp only [Matrix.mul_apply, StandardAlternatingMatrix₂, Fin.sum_univ_add, reindex_apply, submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂,
      fromBlocks_apply₂₂, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Matrix.zero_apply, Finset.sum_const_zero, add_zero, Matrix.smul_apply,
      smul_eq_mul] at this
    simp only [Matrix.mul_apply, NormalizedPeriodMatrix, of_apply, Fin.append_left, submatrix_apply, id, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, this]
    exact mul_comm _ _
  | right i =>
    simp only [Matrix.mul_apply, NormalizedPeriodMatrix, of_apply, Fin.append_right, submatrix_apply, id, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem exists_analyticRepresentation_of_commute {k M : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) (h : M * FrameComplexStructure₅ k = FrameComplexStructure₅ k * M) :
    ∃ a : Mat ℂ g, a * NormalizedPeriodMatrix (per (cx k)) = NormalizedPeriodMatrix (per (cx k)) * cx M := by
  have u : InU (cx k) := ⟨k, hk, Sim.refl _⟩
  obtain ⟨A, -, e⟩ := u.factor
  have d := (isUnit_iff_isUnit_det _).1 hk.isUnit
  have e₁ : M * k⁻¹ * StandardAlternatingMatrix₂ ℝ g = FrameComplexStructure₅ k * (M * k⁻¹) := by
    rw [← Matrix.mul_assoc, ← h, FrameComplexStructure₅]
    simp only [Matrix.mul_assoc, mul_nonsing_inv _ d, Matrix.mul_one]
  have e₂ : NormalizedPeriodMatrix (per (cx k)) * cx (M * k⁻¹) * StandardAlternatingMatrix₂ ℂ g = I • (NormalizedPeriodMatrix (per (cx k)) * cx (M * k⁻¹)) := by
    rw [Matrix.mul_assoc, ← complexify_standardSymplectic, ← complexifyMatrix_mul₂, e₁, complexifyMatrix_mul₂ (FrameComplexStructure₅ k), ← Matrix.mul_assoc,
      periodMatrix_mul_complexStructure hk, Matrix.smul_mul]
  refine ⟨(NormalizedPeriodMatrix (per (cx k)) * cx (M * k⁻¹)).submatrix id (Fin.natAdd g) * A, ?_⟩
  rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, ← cspecial_factor e₂, Matrix.mul_assoc, ← complexifyMatrix_mul₂,
    Matrix.mul_assoc, nonsing_inv_mul _ d, Matrix.mul_one]

theorem symplecticSimilitude_normSq_of_hodgeMatrix {k M : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) {z : ℂ}
    (h : NormalizedPeriodMatrix (per (cx k)) * cx M = z • NormalizedPeriodMatrix (per (cx k))) :
    Mᵀ * StandardAlternatingMatrix₂ ℝ g * M = Complex.normSq z • StandardAlternatingMatrix₂ ℝ g := by
  have u : InU (cx k) := ⟨k, hk, Sim.refl _⟩
  have d := (isUnit_iff_isUnit_det _).1 hk.isUnit
  have c : cx (z.re • (1 : Mat ℝ (g + g)) + z.im • FrameComplexStructure₅ k) = (z.re : ℂ) • 1 + (z.im : ℂ) • cx (FrameComplexStructure₅ k) := by
    ext i j
    simp only [cx, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> simp
  obtain rfl : M = z.re • 1 + z.im • FrameComplexStructure₅ k := periodMatrix_mul_left_cancel u.sieg (by
    rw [h, c, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, periodMatrix_mul_complexStructure hk,
      smul_smul, ← add_smul, re_add_im])
  have s₁ : (FrameComplexStructure₅ k)ᵀ * StandardAlternatingMatrix₂ ℝ g * FrameComplexStructure₅ k = StandardAlternatingMatrix₂ ℝ g := (hk.inv.mul isSymplectic_symplecticForm).mul hk
  have s₀ : IsInSymplecticLieAlgebra (StandardAlternatingMatrix₂ ℝ g) := by rw [IsInSymplecticLieAlgebra, symplecticForm_transpose, Matrix.neg_mul, neg_add_cancel]
  have s₂ : (FrameComplexStructure₅ k)ᵀ * StandardAlternatingMatrix₂ ℝ g = -(StandardAlternatingMatrix₂ ℝ g * FrameComplexStructure₅ k) := by
    have := s₀.conj hk.inv
    rw [nonsing_inv_nonsing_inv _ d] at this
    exact eq_neg_of_add_eq_zero_left this
  simp only [transpose_add, transpose_smul, transpose_one, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, s₁, normSq_apply]
  rw [s₂]
  module

theorem special_pt' {J : Type} [Fintype J] [DecidableEq J] (hg : 0 < g) {k : Mat ℝ (g + g)}
    (hk : IsSymplecticMatrix k) (h : Special k) : ∃ (P : Pt g) (p : ℕ), P.k = k ∧ p.Prime ∧
      ∀ (j : ℕ) (w : Ten ℤ J (g + g)), TateAt P.X p j w ↔ IsHodgeTensor (FrameComplexStructure₅ k) j w := by
  obtain ⟨α, sep, hα, law⟩ := thetaGaloisLaw_of_special hg hk h
  obtain ⟨P, rfl, hP⟩ := exists_pt hg hk law
  have u : InU (cx P.k) := ⟨_, hk, Sim.refl _⟩
  have := P.fin
  obtain ⟨a, ha⟩ := exists_analyticRepresentation_of_commute hk hα
  have ca : cx (qr (zq α)) = α.map (↑) := by
    ext i j
    simp [cx, qr, zq]
  rw [ca] at ha
  have comm : ∀ N : ℕ, N ≠ 0 → ∀ γ, P.X.r N γ * α.map (↑) = α.map (↑) * P.X.r N γ := fun N hN γ => by
    obtain ⟨U, hU, e⟩ := hP γ N hN
    rw [← e]
    ext i j
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2
      ((Int.natCast_dvd_natCast.2 (dvd_mul_left N 4)).trans (hU i j))
    simpa [Matrix.mul_apply, sub_eq_zero] using z
  obtain ⟨m₀, loc, unr⟩ := P.loc ha comm
  let D : CMRep P.X fun i r => NormalizedPeriodMatrix (per (cx P.k)) r i :=
    { span := by
        refine eq_top_iff.2 fun z _ => ?_
        obtain ⟨x, rfl⟩ := u.sieg.mulVec_bijective.2 z
        refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨x, ?_⟩
        ext r
        simp only [Finset.sum_apply, Pi.smul_apply, real_smul, mulVec, dotProduct, rc]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      cont := P.cont
      a := a
      α := α
      ha := fun j => by
        ext r
        refine (congrFun (congrFun ha r) j).trans ?_
        simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      sep := sep
      comm := comm
      hodge := fun z M hM => symplecticSimilitude_normSq_of_hodgeMatrix hk (isHodgeMatrix_periodMatrix_iff.1 hM)
      tate := fun N hN γ => P.similitude hN γ
      m₀ := m₀
      loc := loc
      unr := unr }
  obtain ⟨p, hp, k⟩ := D.exists_prime (J := J) (isHodgeMatrix_periodMatrix_iff.2 (periodMatrix_mul_complexStructure hk))
  exact ⟨P, p, rfl, hp, k⟩

end MumfordTateTateForms
