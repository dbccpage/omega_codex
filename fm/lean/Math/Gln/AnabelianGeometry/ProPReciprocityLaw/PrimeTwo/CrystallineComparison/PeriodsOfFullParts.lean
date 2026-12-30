import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.Statements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.PeriodMatrixExtension
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Parts
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Frames

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open Matrix ProP.Family ProP.Count ProP.Comparison.Fontaine
open ProP.Comparison.Fontaine.Parts hiding action_similitude action_commute incl_mul_rep rep_mul_proj
  isUnit_rep dual_mul_contragredient exists_arePeriods

variable {g r e : ℕ} {Ω : Mat g ℂ} {σ τ : ℂ ≃+* ℂ} {B : Type} [CommRing B] (ι : ℂ ≃+* ℂ_[2]) (R : Summand Ω r)
variable (hT : TateRespectsStructure) (hΩ : IsPeriodMatrix Ω)
include hT hΩ

section galois
variable (hσ : IsConjugate σ Ω Ω)
include hσ

theorem action_similitude : ∃ c : ℂ_[2], c ≠ 0 ∧
    (action 2 Ω σ)ᵀ * riemannForm ℂ_[2] g * action 2 Ω σ = c • riemannForm ℂ_[2] g := by
  rw [action_eq]
  generalize (algebraMap ℚ_[2] ℂ_[2]).comp PadicInt.Coe.ringHom = κ
  obtain ⟨c, hc, multiplier⟩ := (hT g Ω σ hΩ hσ).1
  refine ⟨_, (hc.map κ).ne_zero, ?_⟩
  rw [← map_riemannForm κ, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, multiplier]
  exact Matrix.ext fun _ _ => κ.map_mul _ _

theorem action_commute : action 2 Ω σ * (R.incl.map ι * R.proj.map ι) =
    R.incl.map ι * R.proj.map ι * action 2 Ω σ := by
  rw [action_eq]
  generalize (algebraMap ℚ_[2] ℂ_[2]).comp PadicInt.Coe.ringHom = κ
  have comm (φ) (hφ : IsHom Ω Ω φ) : (tate 2 Ω σ).map κ * φ.map (Int.cast : ℤ → ℂ_[2]) * 1 =
      φ.map (Int.cast : ℤ → ℂ_[2]) * (tate 2 Ω σ).map κ * 1 := by
    have : (φ.map (Int.cast : ℤ → ℤ_[2])).map κ = φ.map (Int.cast : ℤ → ℂ_[2]) :=
      Matrix.ext fun _ _ => _root_.map_intCast κ _
    rw [← this, ← Matrix.map_mul, ← Matrix.map_mul, ((hT g Ω σ hΩ hσ).2 φ hφ).eq]
  have := commute_of_mem_span (S := {φ | IsHom Ω Ω φ}) (ι : ℂ →+* ℂ_[2]) comm R.mem_span
  rwa [mul_one, mul_one, Matrix.map_mul] at this

theorem incl_mul_rep : R.incl.map ι * R.rep ι σ = action 2 Ω σ * R.incl.map ι := by
  simpa only [rep_eq, Matrix.mul_assoc, R.map_proj_mul_map_incl, Matrix.mul_one] using
    congrArg (· * R.incl.map ι) (action_commute ι R hT hΩ hσ).symm

theorem rep_mul_proj : R.rep ι σ * R.proj.map ι = R.proj.map ι * action 2 Ω σ := by
  simpa only [rep_eq, ← Matrix.mul_assoc, R.map_proj_mul_map_incl, Matrix.one_mul] using
    congrArg (R.proj.map ι * ·) (action_commute ι R hT hΩ hσ)

theorem isUnit_rep : IsUnit (R.rep ι σ).det := by
  obtain ⟨c, hc, h⟩ := action_similitude hT hΩ hσ
  obtain ⟨γ, hγ⟩ : ∃ γ, γ * action 2 Ω σ = 1 := ⟨_, adjoint_mul_similitude hc h⟩
  refine isUnit_det_of_left_inverse (B := R.proj.map ι * γ * R.incl.map ι) ?_
  rw [Matrix.mul_assoc, incl_mul_rep ι R hT hΩ hσ, Matrix.mul_assoc, ← Matrix.mul_assoc γ, hγ,
    Matrix.one_mul, R.map_proj_mul_map_incl]

theorem dual_mul_contragredient :
    ∃ c : ℂ_[2], dual ι R * (R.rep ι σ)⁻¹ᵀ = c • (action 2 Ω σ * dual ι R) := by
  obtain ⟨c, hc, h⟩ := action_similitude hT hΩ hσ
  have : c • dual ι R = action 2 Ω σ * dual ι R * (R.rep ι σ)ᵀ := by
    rw [dual, ← Matrix.smul_mul, ← similitude_transpose hc h]
    simp only [Matrix.mul_assoc, ← transpose_mul, rep_mul_proj ι R hT hΩ hσ]
  refine ⟨c⁻¹, (eq_inv_smul_iff₀ hc).2 ?_⟩
  rw [← Matrix.smul_mul, this, Matrix.mul_assoc, ← transpose_mul,
    nonsing_inv_mul _ (isUnit_rep ι R hT hΩ hσ), transpose_one, Matrix.mul_one]

end galois

variable {ι} [Algebra ℂ_[2] B] {H : Subgroup (ℂ ≃+* ℂ)} {P : PeriodAlgebra 2 H τ B}
  {f : ℕ → Mat (g + g) ℂ} {S : Finset (Mat (g + g) ℤ)} {W : Submodule ℂ_[2] (Fin (g + g) → ℂ_[2])}
  {M : Mat (g + g) B}

theorem exists_arePeriods [Nontrivial (Fin r)] (h : IsPeriodMatrixOn ι Ω e f P S W M)
    (hH : (H : Set (ℂ ≃+* ℂ)) ∈ decomposition ι)
    (hf : ∀ k ≤ e, ∃ F T : Mat (g + g) ℂ_[2], IsSimilitude F ∧ (f k).map ι = F * T ∧
      Kills (Varieties.rosati T * T - 1) W M)
    (hR : IsFull (decomposition ι) (R.rep ι))
    (hS : R.incl * R.proj ∈ Submodule.span ℂ ((Matrix.map · (Int.cast : ℤ → ℂ)) '' (S : Set _))) :
    (∀ N, Kills N W M → N * R.incl.map ι = 0) ∧
    ∃ A A', ArePeriods P (R.rep ι) (fun k => (firstKind (f k)).map ι * R.incl.map ι) (Set.Iic e) A A' := by
  have unit (σ) (hσ : σ ∈ H) := isUnit_rep ι R hT hΩ (h.isConjugate σ hσ)
  have incl_mem : ∀ v, R.incl.map ι *ᵥ v ∈ W := mulVec_mem hR hH unit h.action_mem h.commutator_mem
    fun σ hσ => ⟨1, by rw [one_smul, incl_mul_rep ι R hT hΩ (h.isConjugate σ hσ)]⟩
  have dual_mem : ∀ v, dual ι R *ᵥ v ∈ W := mulVec_mem (isFull_contragredient hR hH unit) hH
    (fun σ hσ => isUnit_det_transpose _ (isUnit_nonsing_inv_det _ (unit σ hσ))) h.action_mem
    h.commutator_mem fun σ hσ => dual_mul_contragredient ι R hT hΩ (h.isConjugate σ hσ)
  have col {D : Matrix (Fin (g + g)) (Fin r) ℂ_[2]} (hD : ∀ v, D *ᵥ v ∈ W) (a) : D.col a ∈ W :=
    mulVec_single_one D a ▸ hD _
  have restrict {X Y : Mat (g + g) B} (hX : ∀ v ∈ W, (X - Y) *ᵥ algebraMap ℂ_[2] B ∘ v = 0) :
      X * const B (R.incl.map ι) = Y * const B (R.incl.map ι) := by
    rw [← sub_eq_zero, ← Matrix.sub_mul]
    exact Matrix.ext fun a b => congrFun (hX _ (col incl_mem b)) a
  set A := const B (R.proj.map ι) * (M * const B (R.incl.map ι)) with hA
  have stable : const B (R.incl.map ι) * A = M * const B (R.incl.map ι) := by
    have := commute_of_mem_span ((algebraMap ℂ_[2] B).comp (ι : ℂ →+* ℂ_[2]))
      (fun φ hφ => restrict (h.natural φ hφ)) hS
    rw [show (R.incl * R.proj).map ((algebraMap ℂ_[2] B).comp (ι : ℂ →+* ℂ_[2])) =
      const B (R.incl.map ι) * const B (R.proj.map ι) from Matrix.map_mul] at this
    simpa only [Matrix.mul_assoc, ← const_mul (R.proj.map ι), R.map_proj_mul_map_incl, const_one,
      Matrix.mul_one] using this.symm
  obtain ⟨c, hc, legendre⟩ := h.legendre
  have adjoint : c⁻¹ • (const B (dual ι R)ᵀ * Mᵀ * const B (riemannForm ℂ_[2] g) *
      const B (R.incl.map ι)) * A = P.t • 1 := by
    have : const B (dual ι R)ᵀ *
        ((Mᵀ * riemannForm B g * M - (c • P.t) • riemannForm B g) * const B (R.incl.map ι)) = 0 :=
      Matrix.ext fun a b => legendre _ (col dual_mem a) _ (col incl_mem b)
    rw [← map_riemannForm (algebraMap ℂ_[2] B), ← const_eq, Matrix.sub_mul, Matrix.mul_sub, sub_eq_zero,
      Matrix.smul_mul, Matrix.mul_smul, ← const_mul, ← const_mul, ← Matrix.mul_assoc (dual ι R)ᵀ,
      dual_pairing, const_one, smul_assoc] at this
    rw [smul_mul_assoc, inv_smul_eq_iff₀ hc, ← this]
    simp only [Matrix.mul_assoc, stable]
  have vanish (N) (hN : Kills N W M) : N * R.incl.map ι = 0 := by
    have : Nontrivial B := P.θ.toRingHom.domain_nontrivial
    have regular : IsRegular A.det := by
      have := congrArg det adjoint
      rw [det_mul, det_smul (1 : Mat r B), det_one, mul_one] at this
      exact (isRegular_mul_iff.1 (this ▸ P.isRegular_t.pow _)).2
    have zero : const B N * M * const B (R.incl.map ι) = 0 :=
      Matrix.ext fun a b => congrFun (hN _ (col incl_mem b)) a
    rw [Matrix.mul_assoc, ← stable, ← Matrix.mul_assoc, ← const_mul] at zero
    replace zero := congrArg (· * A.adjugate) zero
    simp only [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.zero_mul] at zero
    refine const_injective (B := B) (Matrix.ext fun a b => regular.left ?_)
    simpa using congrFun₂ zero a b
  refine ⟨vanish, A, _, adjoint, unit, fun σ hσ => ?_, fun k hk => ?_, fun k hk v hv => ?_⟩
  · simp only [hA, map_product, Parts.map_const, restrict (h.gal σ hσ), ← const_eq, Matrix.mul_assoc,
      ← const_mul, incl_mul_rep ι R hT hΩ (h.isConjugate σ hσ)]
  · have := congrArg (fun X => (Matrix.map X (P.gal (τ ^ k))).map P.θ) stable
    simp only [map_product, Parts.map_const, const_self] at this
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc]
    exact Matrix.ext fun a b => congrFun (h.hodge k hk _ (col incl_mem b)) a
  · obtain ⟨F, T, ⟨d, hd, symplectic⟩, frame, kills⟩ := hf k hk
    simp only [map_const_smul, map_product, Parts.map_const, const_self, transpose_map]
    rw [smul_mulVec, ← transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    refine smul_eq_zero_of_right _ (funext fun a => ?_)
    have ha := h.hodge k hk _ (col dual_mem a)
    rw [← mulVec_mulVec, firstKind, ← submatrix_map] at ha hv
    have split (x) : ((f k).map ι).submatrix (Fin.castAdd g) id *ᵥ x =
        F.submatrix (Fin.castAdd g) id *ᵥ T *ᵥ x := by
      rw [frame, mulVec_mulVec]
      rfl
    have fixed := vanish _ kills
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at fixed
    have pairing (x) : x ⬝ᵥ riemannForm ℂ_[2] g *ᵥ R.incl.map ι *ᵥ v =
        T *ᵥ x ⬝ᵥ riemannForm ℂ_[2] g *ᵥ T *ᵥ R.incl.map ι *ᵥ v := by
      conv_lhs => rw [← fixed]
      rw [← vecMul_transpose T x, ← dotProduct_mulVec]
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, Varieties.riemannForm_mul_rosati]
    rw [split] at ha hv
    exact ((pairing _).trans (lagrangian hd symplectic ha hv) :)

end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
