import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Full
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Filtration
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine.Parts
open Matrix Family ProP.Count

variable {g r p e : ℕ} [Fact p.Prime] {Ω : Mat g ℂ} {σ τ : ℂ ≃+* ℂ} {B : Type} [CommRing B]

theorem commute_of_mem_span {n : ℕ} {S : Set (Mat n ℤ)} (κ : ℂ →+* B) {M : Mat n B}
    {J : Matrix (Fin n) (Fin r) B}
    (h : ∀ φ ∈ S, M * φ.map (Int.cast : ℤ → B) * J = φ.map (Int.cast : ℤ → B) * M * J) {X : Mat n ℂ}
    (hX : X ∈ Submodule.span ℂ ((Matrix.map · (Int.cast : ℤ → ℂ)) '' S)) :
    M * X.map κ * J = X.map κ * M * J := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨φ, hφ, rfl⟩ := hX
    simpa [Function.comp_def] using h φ hφ
  | zero => simp
  | add X Y _ _ hX hY => simp only [Matrix.map_add κ κ.map_add, Matrix.mul_add, Matrix.add_mul, hX, hY]
  | smul c X _ hX =>
    have : (c • X).map κ = κ c • X.map κ := Matrix.ext fun _ _ => κ.map_mul _ _
    simp only [this, Matrix.mul_smul, Matrix.smul_mul, hX]

theorem exists_finset (R : Summand Ω r) : ∃ S : Finset (Mat (g + g) ℤ), (∀ φ ∈ S, IsHom Ω Ω φ) ∧
    R.incl * R.proj ∈ Submodule.span ℂ ((Matrix.map · (Int.cast : ℤ → ℂ)) '' (S : Set _)) := by
  classical
  obtain ⟨T, hT, h⟩ := Submodule.mem_span_finite_of_mem_span R.mem_span
  obtain ⟨S, hS, rfl⟩ := Finset.subset_set_image_iff.1 hT
  exact ⟨S, hS, by rwa [Finset.coe_image] at h⟩

variable (ι : ℂ ≃+* ℂ_[p]) (R : Summand Ω r)

def dual : Matrix (Fin (g + g)) (Fin r) ℂ_[p] := riemannForm ℂ_[p] g * (R.proj.map ι)ᵀ

theorem dual_pairing : (dual ι R)ᵀ * riemannForm ℂ_[p] g * R.incl.map ι = 1 := by
  rw [dual, transpose_mul, transpose_transpose, Matrix.mul_assoc (R.proj.map ι),
    transpose_riemannForm_mul, Matrix.mul_one, R.map_proj_mul_map_incl]

theorem rep_eq : R.rep ι σ = R.proj.map ι * action p Ω σ * R.incl.map ι := rfl

theorem action_eq :
    action p Ω σ = (tate p Ω σ).map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom) := rfl

variable (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω)
include hp hΩ

section galois
variable (hσ : IsConjugate σ Ω Ω)
include hσ

theorem action_similitude : ∃ c : ℂ_[p], c ≠ 0 ∧
    (action p Ω σ)ᵀ * riemannForm ℂ_[p] g * action p Ω σ = c • riemannForm ℂ_[p] g := by
  rw [action_eq]
  generalize (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom = κ
  refine ⟨_, ((cyclotomicCharacter ℂ p σ).isUnit.map κ).ne_zero, ?_⟩
  rw [← map_riemannForm κ, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
    Varieties.multiplier_of_isTateMatrix hp hΩ hΩ hσ (Varieties.isTateMatrix_tate p hΩ hσ)]
  exact Matrix.ext fun _ _ => κ.map_mul _ _

theorem action_commute : action p Ω σ * (R.incl.map ι * R.proj.map ι) =
    R.incl.map ι * R.proj.map ι * action p Ω σ := by
  rw [action_eq]
  generalize (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom = κ
  have comm (φ) (hφ : IsHom Ω Ω φ) : (tate p Ω σ).map κ * φ.map (Int.cast : ℤ → ℂ_[p]) * 1 =
      φ.map (Int.cast : ℤ → ℂ_[p]) * (tate p Ω σ).map κ * 1 := by
    have : (φ.map (Int.cast : ℤ → ℤ_[p])).map κ = φ.map (Int.cast : ℤ → ℂ_[p]) :=
      Matrix.ext fun _ _ => _root_.map_intCast κ _
    rw [← this, ← Matrix.map_mul, ← Matrix.map_mul, Varieties.tate_mul_hom hp hΩ hΩ hσ hσ hφ]
  have := commute_of_mem_span (S := {φ | IsHom Ω Ω φ}) (ι : ℂ →+* ℂ_[p]) comm R.mem_span
  rwa [mul_one, mul_one, Matrix.map_mul] at this

theorem incl_mul_rep : R.incl.map ι * R.rep ι σ = action p Ω σ * R.incl.map ι := by
  simpa only [rep_eq, Matrix.mul_assoc, R.map_proj_mul_map_incl, Matrix.mul_one] using
    congrArg (· * R.incl.map ι) (action_commute ι R hp hΩ hσ).symm

theorem rep_mul_proj : R.rep ι σ * R.proj.map ι = R.proj.map ι * action p Ω σ := by
  simpa only [rep_eq, ← Matrix.mul_assoc, R.map_proj_mul_map_incl, Matrix.one_mul] using
    congrArg (R.proj.map ι * ·) (action_commute ι R hp hΩ hσ)

theorem isUnit_rep : IsUnit (R.rep ι σ).det := by
  obtain ⟨c, hc, h⟩ := action_similitude hp hΩ hσ
  obtain ⟨γ, hγ⟩ : ∃ γ, γ * action p Ω σ = 1 := ⟨_, adjoint_mul_similitude hc h⟩
  refine isUnit_det_of_left_inverse (B := R.proj.map ι * γ * R.incl.map ι) ?_
  rw [Matrix.mul_assoc, incl_mul_rep ι R hp hΩ hσ, Matrix.mul_assoc, ← Matrix.mul_assoc γ, hγ,
    Matrix.one_mul, R.map_proj_mul_map_incl]

theorem dual_mul_contragredient :
    ∃ c : ℂ_[p], dual ι R * (R.rep ι σ)⁻¹ᵀ = c • (action p Ω σ * dual ι R) := by
  obtain ⟨c, hc, h⟩ := action_similitude hp hΩ hσ
  have : c • dual ι R = action p Ω σ * dual ι R * (R.rep ι σ)ᵀ := by
    rw [dual, ← Matrix.smul_mul, ← similitude_transpose hc h]
    simp only [Matrix.mul_assoc, ← transpose_mul, rep_mul_proj ι R hp hΩ hσ]
  refine ⟨c⁻¹, (eq_inv_smul_iff₀ hc).2 ?_⟩
  rw [← Matrix.smul_mul, this, Matrix.mul_assoc, ← transpose_mul,
    nonsing_inv_mul _ (isUnit_rep ι R hp hΩ hσ), transpose_one, Matrix.mul_one]

end galois

variable {ι} [Algebra ℂ_[p] B] {H : Subgroup (ℂ ≃+* ℂ)} {P : PeriodAlgebra p H τ B}
  {f : ℕ → Mat (g + g) ℂ} {S : Finset (Mat (g + g) ℤ)} {W : Submodule ℂ_[p] (Fin (g + g) → ℂ_[p])}
  {M : Mat (g + g) B}

theorem exists_arePeriods [Nontrivial (Fin r)] (h : IsPeriodMatrixOn ι Ω e f P S W M)
    (hH : (H : Set (ℂ ≃+* ℂ)) ∈ decomposition ι)
    (hf : ∀ k ≤ e, ∃ c : ℂ_[p], c ≠ 0 ∧
      ((f k).map ι)ᵀ * riemannForm ℂ_[p] g * (f k).map ι = c • riemannForm ℂ_[p] g)
    (hR : IsFull (decomposition ι) (R.rep ι))
    (hS : R.incl * R.proj ∈ Submodule.span ℂ ((Matrix.map · (Int.cast : ℤ → ℂ)) '' (S : Set _))) :
    ∃ A A', ArePeriods P (R.rep ι) (fun k => (firstKind (f k)).map ι * R.incl.map ι) (Set.Iic e) A A' := by
  have unit (σ) (hσ : σ ∈ H) := isUnit_rep ι R hp hΩ (h.isConjugate σ hσ)
  have incl_mem : ∀ v, R.incl.map ι *ᵥ v ∈ W := mulVec_mem hR hH unit h.action_mem h.commutator_mem
    fun σ hσ => ⟨1, by rw [one_smul, incl_mul_rep ι R hp hΩ (h.isConjugate σ hσ)]⟩
  have dual_mem : ∀ v, dual ι R *ᵥ v ∈ W := mulVec_mem (isFull_contragredient hR hH unit) hH
    (fun σ hσ => isUnit_det_transpose _ (isUnit_nonsing_inv_det _ (unit σ hσ))) h.action_mem
    h.commutator_mem fun σ hσ => dual_mul_contragredient ι R hp hΩ (h.isConjugate σ hσ)
  have col {D : Matrix (Fin (g + g)) (Fin r) ℂ_[p]} (hD : ∀ v, D *ᵥ v ∈ W) (a) : D.col a ∈ W :=
    mulVec_single_one D a ▸ hD _
  have restrict {X Y : Mat (g + g) B} (hX : ∀ v ∈ W, (X - Y) *ᵥ algebraMap ℂ_[p] B ∘ v = 0) :
      X * const B (R.incl.map ι) = Y * const B (R.incl.map ι) := by
    rw [← sub_eq_zero, ← Matrix.sub_mul]
    exact Matrix.ext fun a b => congrFun (hX _ (col incl_mem b)) a
  set A := const B (R.proj.map ι) * (M * const B (R.incl.map ι)) with hA
  have stable : const B (R.incl.map ι) * A = M * const B (R.incl.map ι) := by
    have := commute_of_mem_span ((algebraMap ℂ_[p] B).comp (ι : ℂ →+* ℂ_[p]))
      (fun φ hφ => restrict (h.natural φ hφ)) hS
    rw [show (R.incl * R.proj).map ((algebraMap ℂ_[p] B).comp (ι : ℂ →+* ℂ_[p])) =
      const B (R.incl.map ι) * const B (R.proj.map ι) from Matrix.map_mul] at this
    simpa only [Matrix.mul_assoc, ← const_mul (R.proj.map ι), R.map_proj_mul_map_incl, const_one,
      Matrix.mul_one] using this.symm
  obtain ⟨c, hc, legendre⟩ := h.legendre
  refine ⟨A, c⁻¹ • (const B (dual ι R)ᵀ * Mᵀ * const B (riemannForm ℂ_[p] g) * const B (R.incl.map ι)),
    ?_, unit, fun σ hσ => ?_, fun k hk => ?_, fun k hk v hv => ?_⟩
  · have : const B (dual ι R)ᵀ *
        ((Mᵀ * riemannForm B g * M - (c • P.t) • riemannForm B g) * const B (R.incl.map ι)) = 0 :=
      Matrix.ext fun a b => legendre _ (col dual_mem a) _ (col incl_mem b)
    rw [← map_riemannForm (algebraMap ℂ_[p] B), ← const_eq, Matrix.sub_mul, Matrix.mul_sub, sub_eq_zero,
      Matrix.smul_mul, Matrix.mul_smul, ← const_mul, ← const_mul, ← Matrix.mul_assoc (dual ι R)ᵀ,
      dual_pairing, const_one, smul_assoc] at this
    rw [smul_mul_assoc, inv_smul_eq_iff₀ hc, ← this]
    simp only [Matrix.mul_assoc, stable]
  · simp only [hA, map_product, map_const, restrict (h.gal σ hσ), ← const_eq, Matrix.mul_assoc,
      ← const_mul, incl_mul_rep ι R hp hΩ (h.isConjugate σ hσ)]
  · have := congrArg (fun X => (Matrix.map X (P.gal (τ ^ k))).map P.θ) stable
    simp only [map_product, map_const, const_self] at this
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc]
    exact Matrix.ext fun a b => congrFun (h.hodge k hk _ (col incl_mem b)) a
  · obtain ⟨d, hd, symplectic⟩ := hf k hk
    simp only [map_const_smul, map_product, map_const, const_self, transpose_map]
    rw [smul_mulVec, ← transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    refine smul_eq_zero_of_right _ (funext fun a => ?_)
    have ha := h.hodge k hk _ (col dual_mem a)
    rw [← mulVec_mulVec, firstKind, ← submatrix_map] at ha hv
    exact (lagrangian hd symplectic ha hv :)

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine.Parts
