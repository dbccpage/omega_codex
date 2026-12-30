import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ConjugateFamilies.DiagonalConjugateFamily
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ConjugateFamilies.SmithNormalForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalConjugationBounds
open Matrix

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def DiagonalOfUnits (d : Fin n → (PadicAlgCl p)ˣ) : GL (Fin n) (PadicAlgCl p) :=
  ⟨diagonal fun i => (d i : PadicAlgCl p), diagonal fun i => (((d i)⁻¹ : (PadicAlgCl p)ˣ) : PadicAlgCl p),
    by rw [diagonal_mul_diagonal]; simp, by rw [diagonal_mul_diagonal]; simp⟩

theorem diagPow_eq_diagUnit (a : Fin n → ℕ) (c : (PadicAlgCl p)ˣ) : dT a c = DiagonalOfUnits fun i => c ^ a i := Units.ext rfl

theorem diagUnit_mul (d e : Fin n → (PadicAlgCl p)ˣ) : DiagonalOfUnits d * DiagonalOfUnits e = DiagonalOfUnits (d * e) := by
  refine Units.ext ?_
  show diagonal _ * diagonal _ = diagonal _
  rw [diagonal_mul_diagonal]
  simp

theorem diagUnit_conj_apply (d : Fin n → (PadicAlgCl p)ˣ) (M : GL (Fin n) (PadicAlgCl p)) (i j : Fin n) :
    ((DiagonalOfUnits d * M * (DiagonalOfUnits d)⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j =
      (d i : PadicAlgCl p) * (M : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j * (d j : PadicAlgCl p)⁻¹ := by
  simp [DiagonalOfUnits, Matrix.mul_apply, diagonal, Units.val_inv_eq_inv_val]

theorem diagUnit_conj_sub_one_apply (d : Fin n → (PadicAlgCl p)ˣ) (M : GL (Fin n) (PadicAlgCl p)) (i j : Fin n) :
    (((DiagonalOfUnits d * M * (DiagonalOfUnits d)⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1) i j =
      (d i : PadicAlgCl p) * (((M : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1) i j) * (d j : PadicAlgCl p)⁻¹ := by
  rw [Matrix.sub_apply, Matrix.sub_apply, diagUnit_conj_apply]
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply_eq, mul_sub, sub_mul, mul_one, mul_inv_cancel₀ (d i).ne_zero]
  · rw [Matrix.one_apply_ne h, sub_zero, sub_zero]

theorem norm_diagonal_conj_sub_one_entry (d : Fin n → (PadicAlgCl p)ˣ) (M : GL (Fin n) (PadicAlgCl p)) (i j : Fin n) :
    ‖(((DiagonalOfUnits d * M * (DiagonalOfUnits d)⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1) i j‖ =
      ‖(d i : PadicAlgCl p)‖ * ‖((M : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1) i j‖ * ‖(d j : PadicAlgCl p)‖⁻¹ := by
  rw [diagUnit_conj_sub_one_apply, norm_mul, norm_mul, norm_inv]

theorem diagUnit_conj_scale_eq (d : Fin n → (PadicAlgCl p)ˣ) (u : (PadicAlgCl p)ˣ) (M : GL (Fin n) (PadicAlgCl p)) :
    DiagonalOfUnits (fun i => d i * u) * M * (DiagonalOfUnits fun i => d i * u)⁻¹ = DiagonalOfUnits d * M * (DiagonalOfUnits d)⁻¹ := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [diagUnit_conj_apply, diagUnit_conj_apply]
  simp only [Units.val_mul]
  field_simp [(d i).ne_zero, (d j).ne_zero, u.ne_zero]

theorem conj_mul (A B M : GL (Fin n) (PadicAlgCl p)) : A * B * M * (A * B)⁻¹ = A * (B * M * B⁻¹) * A⁻¹ := by
  group

theorem ub (H : Subgroup (PadicHodge.Γ p)) (hH : IsOpen (H : Set (PadicHodge.Γ p))) (ρ : PadicHodge.LRep p n)
    (hc : ContinuousOn (fun g => (ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p))) H)
    (hr : ∀ g ∈ H, ∀ i j, ‖((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ < 1) :
    ∃ c₀ : ℝ, c₀ < 1 ∧ 0 ≤ c₀ ∧ ∀ g ∈ H, ∀ i j, ‖((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ ≤ c₀ := by
  have hK : IsCompact (H : Set (PadicHodge.Γ p)) := (Subgroup.isClosed_of_isOpen H hH).isCompact
  have key : ∀ i j : Fin n, ∃ c < (1 : ℝ), ∀ g ∈ H, ‖((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ ≤ c := by
    intro i j
    have hf : ContinuousOn (fun g => ‖((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖) H :=
      (continuous_norm.comp ((continuous_id.sub continuous_const).matrix_elem i j)).comp_continuousOn hc
    obtain ⟨g₀, hg₀, hmax⟩ := hK.exists_isMaxOn ⟨1, one_mem H⟩ hf
    exact ⟨_, hr g₀ hg₀ i j, fun g hg => hmax hg⟩
  choose c hc1 hc2 using key
  refine ⟨(Finset.univ : Finset (Fin n × Fin n)).fold max 0 (fun ij => c ij.1 ij.2), ?_, ?_, ?_⟩
  · rw [Finset.fold_max_lt]
    exact ⟨zero_lt_one, fun ij _ => hc1 ij.1 ij.2⟩
  · rw [Finset.le_fold_max]; exact Or.inl le_rfl
  · intro g hg i j
    refine (hc2 i j g hg).trans ?_
    rw [Finset.le_fold_max]
    exact Or.inr ⟨(i, j), Finset.mem_univ _, le_rfl⟩

theorem conj_bound (A M : GL (Fin n) (PadicAlgCl p)) (hA : IsIntegralMatrix₉ (A : Matrix (Fin n) (Fin n) (PadicAlgCl p)))
    (hA' : IsIntegralMatrix₉ ((A⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p))) (c₀ : ℝ) (h0 : 0 ≤ c₀)
    (hM : ∀ i j, ‖((M : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1) i j‖ ≤ c₀) (i j : Fin n) :
    ‖(((A * M * A⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1) i j‖ ≤ c₀ := by
  have e : ((A * M * A⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1 =
      (A : Matrix (Fin n) (Fin n) (PadicAlgCl p)) * ((M : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1) *
        ((A⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp [Units.val_mul]
  rw [e, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l _ => ?_
  rw [Matrix.mul_apply, norm_mul]
  refine (mul_le_mul_of_nonneg_left (hA' l j) (norm_nonneg _)).trans ?_
  rw [mul_one]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun k _ => ?_
  rw [norm_mul]
  calc ‖(A : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i k‖ * ‖((M : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1) k l‖
      ≤ 1 * c₀ := mul_le_mul (hA i k) (hM k l) (norm_nonneg _) zero_le_one
    _ = c₀ := one_mul _

theorem smithGL (X : GL (Fin n) (PadicAlgCl p)) : ∃ (A B : GL (Fin n) (PadicAlgCl p)) (d : Fin n → (PadicAlgCl p)ˣ),
    IsIntegralMatrix₉ (A : Matrix (Fin n) (Fin n) (PadicAlgCl p)) ∧
    IsIntegralMatrix₉ ((A⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) ∧
    IsIntegralMatrix₉ (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)) ∧
    IsIntegralMatrix₉ ((B⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) ∧ X = A * DiagonalOfUnits d * B := by
  have hdet : (X : Matrix (Fin n) (Fin n) (PadicAlgCl p)).det ≠ 0 := (Matrix.isUnits_det_units X).ne_zero
  obtain ⟨A, B, d, hA, hB, hd, e⟩ := smith_aux (Fintype.card (Fin n)) (Fin n) rfl _ hdet
  obtain ⟨A', hA', eA, eA'⟩ := hA.inv_mul
  obtain ⟨B', hB', eB, eB'⟩ := hB.inv_mul
  refine ⟨⟨A, A', eA, eA'⟩, ⟨B, B', eB, eB'⟩, fun i => Units.mk0 (d i) (hd i), hA.1, hA', hB.1, hB', ?_⟩
  refine Units.ext ?_
  rw [e]
  rfl

theorem mem_padicAlgClIntegers_iff_norm_le_one (x : PadicAlgCl p) : x ∈ AutomorphyLiftingStatement.Ol p ↔ ‖x‖ ≤ 1 := by
  simp [AutomorphyLiftingStatement.Ol]
  exact ge_iff_le

theorem liftGL (A : GL (Fin n) (PadicAlgCl p)) (hA : IsIntegralMatrix₉ (A : Matrix (Fin n) (Fin n) (PadicAlgCl p)))
    (hA' : IsIntegralMatrix₉ ((A⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p))) :
    ∃ B : GL (Fin n) (AutomorphyLiftingStatement.Ol p), Matrix.GeneralLinearGroup.map (algebraMap (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p)) B = A := by
  let f : AutomorphyLiftingStatement.Ol p →+* PadicAlgCl p := algebraMap (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p)
  have hf : Function.Injective f := Subtype.val_injective
  let M : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ol p) := of fun i j => ⟨(A : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j,
    (mem_padicAlgClIntegers_iff_norm_le_one _).2 (hA i j)⟩
  let M' : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ol p) := of fun i j =>
    ⟨((A⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j, (mem_padicAlgClIntegers_iff_norm_le_one _).2 (hA' i j)⟩
  have hM : (f.mapMatrix : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ol p) →+* Matrix (Fin n) (Fin n) (PadicAlgCl p)) M = A := by ext i j; rfl
  have hM' : (f.mapMatrix : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ol p) →+* Matrix (Fin n) (Fin n) (PadicAlgCl p)) M' = ((A⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) := by
    ext i j; rfl
  have inj : Function.Injective (f.mapMatrix : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ol p) →+* Matrix (Fin n) (Fin n) (PadicAlgCl p)) := fun X Y h =>
    Matrix.ext fun i j => hf (congrFun (congrFun h i) j)
  have e1 : M * M' = 1 := inj (by rw [map_mul, hM, hM', map_one]; simp)
  have e2 : M' * M = 1 := inj (by rw [map_mul, hM, hM', map_one]; simp)
  refine ⟨⟨M, M', e1, e2⟩, Units.ext ?_⟩
  exact hM

theorem genericFibre_conj (B : GL (Fin n) (AutomorphyLiftingStatement.Ol p)) (σ : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (g : CharactersWithLocalConditions.G) :
    AutomorphyLiftingStatement.gen (LocalLiftingRing.cj B σ) g = Matrix.GeneralLinearGroup.map (algebraMap (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p)) B * AutomorphyLiftingStatement.gen σ g *
      (Matrix.GeneralLinearGroup.map (algebraMap (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p)) B)⁻¹ := by
  simp [AutomorphyLiftingStatement.gen, LocalLiftingRing.cj, map_mul, map_inv]

theorem conj_inv_conj₂ (B : GL (Fin n) (AutomorphyLiftingStatement.Ol p)) (σ : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) : LocalLiftingRing.cj B⁻¹ (LocalLiftingRing.cj B σ) = σ := by
  funext g
  simp [LocalLiftingRing.cj]
  group

end ArtinAllFieldsProofs.DiagonalConjugationBounds
