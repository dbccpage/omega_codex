import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Complex Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCharacterOfForm
section gen
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
theorem scalarMatrix_val (t : Aˣ) : (blockScalarDiagonal n t : GL (Fin n) A).val = (t : A) • (1 : Matrix (Fin n) (Fin n) A) := by
  ext a b
  by_cases h : a = b
  · subst h; simp [blockScalarDiagonal]
  · simp [blockScalarDiagonal, h]
theorem diagonalUnit_one₃ : (blockScalarDiagonal n (1 : Aˣ) : GL (Fin n) A) = 1 := Units.ext (by rw [scalarMatrix_val]; simp)
theorem diagonalUnit_mul₄ (s t : Aˣ) : (blockScalarDiagonal n (s * t) : GL (Fin n) A) = blockScalarDiagonal n s * blockScalarDiagonal n t :=
  Units.ext (by simp only [Units.val_mul, scalarMatrix_val]; simp [smul_smul, mul_comm])
theorem scalarMatrix_mul_comm₆ (t : Aˣ) (g : GL (Fin n) A) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t :=
  Units.ext (by simp only [Units.val_mul, scalarMatrix_val]; simp)
theorem diagonalUnit_zero (t : Aˣ) : (blockScalarDiagonal 0 t : GL (Fin n) A) = 1 := Units.ext (by simp [blockScalarDiagonal])
theorem det_diagonalUnit_fin_one (t : Aˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 t : GL (Fin 1) A) = t :=
  Units.ext (by simp [blockScalarDiagonal, GeneralLinearGroup.det])
theorem gl1 (g : GL (Fin 1) A) : g = blockScalarDiagonal 1 (GeneralLinearGroup.det g) := by
  refine Units.ext ?_
  ext a b
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain rfl : b = 0 := Subsingleton.elim _ _
  simp [blockScalarDiagonal, GeneralLinearGroup.det]
theorem map_diagonalUnit (f : A →+* B) (t : Aˣ) :
    GeneralLinearGroup.map f (blockScalarDiagonal n t : GL (Fin n) A) = blockScalarDiagonal n (Units.map (f : A →* B) t) := by
  refine Units.ext ?_
  ext a b
  by_cases h : a = b
  · subst h; simp [blockScalarDiagonal]
  · simp [blockScalarDiagonal, h]
def uu (ι : A →ₙ+* B) (x : Aˣ) : Bˣ := GeneralLinearGroup.det (emb (n := 1) ι (blockScalarDiagonal 1 x))
theorem nonUnitalUnitsMap_val (ι : A →ₙ+* B) (x : Aˣ) : ((uu ι x : Bˣ) : B) = 1 + ι (x - 1) := by
  simp [uu, emb, blockScalarDiagonal, GeneralLinearGroup.det]
theorem continuous_diagonalUnit [TopologicalSpace B] [IsTopologicalRing B] :
    Continuous (fun z : Bˣ => (blockScalarDiagonal n z : GL (Fin n) B)) := by
  have e : ∀ z : Bˣ, ((blockScalarDiagonal n z : GL (Fin n) B))⁻¹ = blockScalarDiagonal n z⁻¹ := fun z =>
    inv_eq_of_mul_eq_one_right (by rw [← diagonalUnit_mul₄, mul_inv_cancel, diagonalUnit_one₃])
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun a b => ?_
    simp only [Function.comp, scalarMatrix_val, Matrix.smul_apply, smul_eq_mul]
    exact Units.continuous_val.mul continuous_const
  · simp only [e]
    refine continuous_matrix fun a b => ?_
    simp only [scalarMatrix_val, Matrix.smul_apply, smul_eq_mul]
    exact Units.continuous_coe_inv.mul continuous_const
end gen
variable {F : Type} [Field F] [NumberField F]
def uF (v : Pl F) (x : (v.adicCompletion F)ˣ) : (Ad F)ˣ := GeneralLinearGroup.det (finitePlaceEmbedding (n := 1) v (blockScalarDiagonal 1 x))
theorem hecke_cen {n : ℕ} (v : Pl F) (t : GL (Fin n) (v.adicCompletion F)) (ht : ∀ k, t * k = k * t) (φ : G F n → ℂ)
    (hk : ∀ k ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) (g : G F n) : hecke v t φ g = φ (g * finitePlaceEmbedding v t) := by
  have e : MulAction.orbit (KO v n) (t : _ ⧸ KO v n) = {(t : _ ⧸ KO v n)} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * t : GL (Fin n) (v.adicCompletion F)) : _ ⧸ KO v n) = _
      rw [← ht k.1]
      exact (QuotientGroup.mk_mul_of_mem t k.2)
    · rintro rfl; exact MulAction.mem_orbit_self _
  simp only [hecke]
  rw [e, finsum_mem_singleton]
  obtain ⟨k, hk'⟩ := QuotientGroup.mk_out_eq_mul (KO v n) t
  rw [hk', map_mul, ← mul_assoc]
  exact hk _ k.2 _
theorem bound_one {x C : ℝ} (h : ∀ k : ℕ, x ^ k ≤ C) : x ≤ 1 := by
  by_contra hx
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (not_le.1 hx)
  linarith [h k]
theorem char_of_form {φ : G F 1 → ℂ} (hφ : IsCuspForm φ) : ∃ c : (Ad F)ˣ →* ℂ, Continuous c ∧
    (∀ z, ‖c z‖ = 1) ∧ (∀ a : Fˣ, c (Units.map (algebraMap F (Ad F) : F →* Ad F) a) = 1) ∧
    ∀ g, φ g = φ 1 * c (GeneralLinearGroup.det g) := by
  obtain ⟨C, hC⟩ := hφ.bdd
  have key : ∀ z g, φ (blockScalarDiagonal 1 z * g) * φ 1 = φ (blockScalarDiagonal 1 z) * φ g := fun z g => by
    obtain ⟨c, hc⟩ := hφ.cen z
    have := hc 1
    rw [mul_one] at this
    rw [hc, this]; ring
  have h1 : φ 1 ≠ 0 := fun e => hφ.ne (funext fun g => by
    obtain ⟨c, hc⟩ := hφ.cen (GeneralLinearGroup.det g)
    have := hc 1
    rw [mul_one, ← gl1 g, e, mul_zero] at this
    exact this)
  let c : (Ad F)ˣ →* ℂ :=
    { toFun := fun z => φ (blockScalarDiagonal 1 z) / φ 1
      map_one' := by simp only [diagonalUnit_one₃]; exact div_self h1
      map_mul' := fun x y => by
        simp only [diagonalUnit_mul₄]
        field_simp
        linear_combination key x (blockScalarDiagonal 1 y) }
  have hv : ∀ z, φ (blockScalarDiagonal 1 z) = φ 1 * c z := fun z => (mul_div_cancel₀ _ h1).symm
  have up : ∀ z, ‖c z‖ ≤ 1 := fun z => bound_one (C := C / ‖φ 1‖) fun k => by
    have := hC (blockScalarDiagonal 1 (z ^ k))
    rw [hv, norm_mul, map_pow, norm_pow] at this
    rwa [le_div_iff₀ (norm_pos_iff.2 h1), mul_comm]
  refine ⟨c, ?_, fun z => le_antisymm (up z) ?_, fun a => ?_, fun g => ?_⟩
  · exact (hφ.cont.comp continuous_diagonalUnit).div_const _
  · have h3 : ‖c z⁻¹‖ * ‖c z‖ = 1 := by rw [← norm_mul, ← map_mul, inv_mul_cancel, map_one, norm_one]
    nlinarith [norm_nonneg (c z), norm_nonneg (c z⁻¹), up z⁻¹]
  · have := hφ.inv (blockScalarDiagonal 1 a) 1
    rw [map_diagonalUnit, mul_one, hv] at this
    exact mul_left_cancel₀ h1 (this.trans (mul_one _).symm)
  · rw [← hv, ← gl1 g]
end ArtinGaloisProofs.HeckeCharacterOfForm
