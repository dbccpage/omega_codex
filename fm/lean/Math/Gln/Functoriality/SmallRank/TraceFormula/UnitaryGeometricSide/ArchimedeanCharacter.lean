import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.CharacteristicPolynomial
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModules
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.CoefficientContinuity
section
open scoped TensorProduct
open Matrix Polynomial NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : UnitaryBaseChange.Arc (E := E) 𝔅 N)
theorem cls_conj {T : Type} [Group T] (f : T → ℂ) (hf : ∀ x y, f (x * y) = f (y * x)) (q x : T) :
    f (q * x * q⁻¹) = f x := by rw [hf, ← mul_assoc, inv_mul_cancel, one_mul]
theorem cls_charpoly (f : GL (Fin N) ℂ → ℂ) (hf : ∀ x y, f (x * y) = f (y * x)) (x x' : GL (Fin N) ℂ)
    (hs : x.val.charpoly.Separable) (h : x.val.charpoly = x'.val.charpoly) : f x = f x' := by
  obtain ⟨Q, hQ, e⟩ := conj_of_charpoly _ _ hs h
  let q : GL (Fin N) ℂ := Matrix.GeneralLinearGroup.mk'' Q hQ
  have : x' = q * x * q⁻¹ := by
    apply Units.ext
    simp only [Units.val_mul]
    rw [show (q⁻¹ : GL (Fin N) ℂ).val = Q⁻¹ from rfl, show q.val = Q from rfl, ← e, Matrix.mul_assoc,
      mul_nonsing_inv _ hQ, Matrix.mul_one]
  rw [this, cls_conj f hf]
theorem chi_eq (hN : 0 < N) (t : A.I → GL (Fin N) ℂ → ℂ) (hcls : ∀ i x y, t i (x * y) = t i (y * x))
    (γ : 𝔅ˣ) (hs : (minpoly E γ.val).Separable) (hd : (minpoly E γ.val).natDegree = N) :
    A.chi t (minpoly E γ.val) = ∏ i, t i (A.gl i γ) := by
  have h : ∃ γ' : 𝔅ˣ, minpoly E γ'.val = minpoly E γ.val := ⟨γ, rfl⟩
  rw [UnitaryBaseChange.Arc.chi, dif_pos h]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e := h.choose_spec
  have c1 : (A.gl i h.choose).val.charpoly = (minpoly E γ.val).map (A.φ i) := by
    have := charpoly_psi A hN i h.choose.val (by rw [e]; exact hd)
    rw [e] at this; exact this
  have c2 : (A.gl i γ).val.charpoly = (minpoly E γ.val).map (A.φ i) := charpoly_psi A hN i _ hd
  refine cls_charpoly (t i) (hcls i) _ _ ?_ (c1.trans c2.symm)
  rw [c1]; exact hs.map
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : UnitaryBaseChange.Arc (E := E) 𝔅 N)
theorem unit_inv_H {k : Matrix (Fin N) (Fin N) ℂ} (h : kᴴ * k = 1) : (kᴴ)⁻¹ = k :=
  inv_eq_left_inv (mul_eq_one_comm.mp h)
theorem archH {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)}
    {S : UnitaryBaseChange.Sym A.ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : A.ArchimedeanGLProduct} {t : A.I → GL (Fin N) ℂ → ℂ} (hS : UnitaryBaseChange.TwistedSetting A g S w s₀ t)
    (hN : 0 < N) (X : A.ArchimedeanGLProduct) (γ : 𝔅ˣ) (hR : UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N γ) (hE : A.EllI γ)
    (hX : ∀ i, ((X i).valᴴ)⁻¹ * (X i).val = A.ψ i γ.val) :
    ∃ y k, (S.θ y)⁻¹ * X * y = k ∧ S.Ell k ∧ (w.I * w.W k).trace = ∏ i, t i (A.gl i γ) := by
  have hcp : ∀ i, (A.ψ i γ.val).charpoly = (minpoly E γ.val).map (A.φ i) := fun i =>
    charpoly_psi A hN i _ hR.2
  have hsep : ∀ i, (A.ψ i γ.val).charpoly.Separable := fun i => by rw [hcp]; exact hR.1.map
  have hc : ∀ i, ∃ y : Matrix (Fin N) (Fin N) ℂ, IsUnit y.det ∧ (yᴴ * (X i).val * y)ᴴ * (yᴴ * (X i).val * y) = 1 :=
    fun i => cong (X i).val ((Matrix.isUnit_iff_isUnit_det _).mp (X i).isUnit) (by rw [hX]; exact hsep i)
        (fun z hz => hE i z (by rw [hX] at hz; exact hz))
  choose ym hym hyu using hc
  let y : A.ArchimedeanGLProduct := fun i => Matrix.GeneralLinearGroup.mk'' (ym i) (hym i)
  have hyv : ∀ i, (y i).val = ym i := fun i => rfl
  have hth : ∀ i, ((S.θ y)⁻¹ i).val = (ym i)ᴴ := fun i => by
    rw [Pi.inv_apply, Matrix.coe_units_inv, hS.θ, Matrix.coe_units_inv, hyv, conjTranspose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ (by rw [det_conjTranspose]; exact (hym i).star)]
  refine ⟨y, (S.θ y)⁻¹ * X * y, rfl, ?_⟩
  set k := (S.θ y)⁻¹ * X * y with hk
  have hkv : ∀ i, (k i).val = (ym i)ᴴ * (X i).val * ym i := fun i => by
    rw [hk]; simp only [Pi.mul_apply, Units.val_mul, hth, hyv]
  have hkU : ∀ i, (k i).valᴴ * (k i).val = 1 := fun i => by rw [hkv]; exact hyu i
  have hkK : k ∈ S.K := (hS.K k).2 hkU
  have hsq : ∀ i, ym i * ((k i).val * (k i).val) = A.ψ i γ.val * ym i := fun i => by
    have hXH : IsUnit (X i).valᴴ.det := by
      rw [det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp (X i).isUnit).star
    have hym' : IsUnit (ym i)ᴴ.det := by rw [det_conjTranspose]; exact (hym i).star
    rw [← hX]
    have e1 : (X i).val * ym i = ((ym i)ᴴ)⁻¹ * (k i).val := by
      rw [hkv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hym', Matrix.one_mul]
    have e2 : (X i).valᴴ * ym i = ((ym i)ᴴ)⁻¹ * (k i).valᴴ := by
      rw [hkv, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, nonsing_inv_mul _ hym', Matrix.one_mul]
    calc ym i * ((k i).val * (k i).val)
        = ((X i).valᴴ)⁻¹ * ((X i).valᴴ * ym i) * ((k i).val * (k i).val) := by
          rw [← Matrix.mul_assoc ((X i).valᴴ)⁻¹, nonsing_inv_mul _ hXH, Matrix.one_mul]
      _ = ((X i).valᴴ)⁻¹ * (((ym i)ᴴ)⁻¹ * (((k i).valᴴ * (k i).val) * (k i).val)) := by
          rw [e2]; simp only [Matrix.mul_assoc]
      _ = ((X i).valᴴ)⁻¹ * ((X i).val * ym i) := by rw [hkU, Matrix.one_mul, e1]
      _ = _ := by rw [Matrix.mul_assoc]
  have hcpk : ∀ i, ((k i).val * (k i).val).charpoly = (A.ψ i γ.val).charpoly := fun i => by
    have : (k i).val * (k i).val = (ym i)⁻¹ * A.ψ i γ.val * ym i := by
      rw [Matrix.mul_assoc, ← hsq, ← Matrix.mul_assoc, nonsing_inv_mul _ (hym i), Matrix.one_mul]
    rw [this]
    exact charpoly_units_conj' (y i) _
  refine ⟨hS.ell k hkK fun i => by rw [Units.val_mul, hcpk]; exact hsep i, ?_⟩
  rw [hS.tr]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hθk : S.θ k i = k i := Units.ext (by
    rw [hS.θ, Matrix.coe_units_inv, conjTranspose_nonsing_inv, unit_inv_H (hkU i)])
  rw [hθk]
  exact cls_charpoly (t i) (hS.cls i) _ _ (by rw [Units.val_mul, hcpk]; exact hsep i)
    (by rw [Units.val_mul, hcpk]; rfl)
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : UnitaryBaseChange.Arc (E := E) 𝔅 N)
theorem archU {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {g : UnitaryBaseChange.Glob A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)}
    {S : UnitaryBaseChange.Sym A.ArchimedeanUnitaryProduct A' ι κ} {w : S.CoefficientSystem δ} {t : A.I → GL (Fin N) ℂ → ℂ} (hS : UnitaryBaseChange.UnitarySetting A g S w t)
    (hN : 0 < N) (X : A.ArchimedeanUnitaryProduct) (γ : 𝔅ˣ) (hR : UnitaryBaseChange.IsRegularSemisimpleUnit (E := E) N γ) (hE : A.EllI γ)
    (hX : ∀ i, (X i).1.val = A.ψ i γ.val) :
    ∃ y k, (S.θ y)⁻¹ * X * y = k ∧ S.Ell k ∧ (w.I * w.W k).trace = ∏ i, t i (A.gl i γ) := by
  have hcp : ∀ i, (A.ψ i γ.val).charpoly = (minpoly E γ.val).map (A.φ i) := fun i =>
    charpoly_psi A hN i _ hR.2
  have hsep : ∀ i, (A.ψ i γ.val).charpoly.Separable := fun i => by rw [hcp]; exact hR.1.map
  have hc := fun i => exists_unitary_diagonalisation_sgM (A.sg i) (X i).1.val (X i).2 (by rw [hX]; exact hsep i)
    (fun z hz => hE i z (by rw [hX] at hz; exact hz))
  choose ym hym hyS l hl _ hXy using hc
  let y : A.ArchimedeanUnitaryProduct := fun i => ⟨Matrix.GeneralLinearGroup.mk'' (ym i) (hym i), hyS i⟩
  have hyv : ∀ i, (y i).1.val = ym i := fun i => rfl
  refine ⟨y, y⁻¹ * X * y, by rw [hS.θ], ?_⟩
  set k := y⁻¹ * X * y with hk
  have hkv : ∀ i, (k i).1.val = diagonal (l i) := fun i => by
    have : (k i).1.val = (ym i)⁻¹ * (X i).1.val * ym i := by
      rw [hk]; simp only [Pi.mul_apply, Pi.inv_apply, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
        Matrix.coe_units_inv, hyv]
    rw [this, Matrix.mul_assoc, hXy, ← Matrix.mul_assoc, nonsing_inv_mul _ (hym i), Matrix.one_mul]
  have hkcp : ∀ i, (k i).1.val.charpoly = (A.ψ i γ.val).charpoly := fun i => by
    have : (k i).1.val = ((y i).1)⁻¹.val * (X i).1.val * (y i).1.val := by
      rw [hk]; simp only [Pi.mul_apply, Pi.inv_apply, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    rw [this, hX, Matrix.coe_units_inv]
    exact charpoly_units_conj' (y i).1 _
  have hkK : k ∈ S.K := (hS.K k).2 fun i => by
    rw [hkv, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j
    simp only [Pi.star_apply, RCLike.star_def]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hl i j]; norm_num
  refine ⟨hS.ell k hkK fun i => by rw [hkcp]; exact hsep i, ?_⟩
  rw [hS.tr]
  exact Finset.prod_congr rfl fun i _ => cls_charpoly (t i) (hS.cls i) _ _ (by rw [hkcp]; exact hsep i)
    (by rw [hkcp]; rfl)
end UnitaryBaseChange.UnitaryGeometricSide
end
end
