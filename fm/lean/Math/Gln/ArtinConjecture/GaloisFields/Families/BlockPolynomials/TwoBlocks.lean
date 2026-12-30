import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.CharacterSumParameters
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.Line
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.LFactorZero
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_blocks
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (WD)
variable {B : Base} {D : Datum B}

section gen
variable {x : LocalCorrespondence.LF} {n : ℕ}

def weilCharacterValue (U : WD x 1) (g : x.W) : ℂ := U.ρ g 0 0

theorem weilCharacterValue_mul (U : WD x 1) (g h : x.W) : weilCharacterValue U (g * h) = weilCharacterValue U g * weilCharacterValue U h := by
  simp [weilCharacterValue, Matrix.mul_apply]

theorem weilCharacterValue_one (U : WD x 1) : weilCharacterValue U 1 = 1 := by simp [weilCharacterValue]

theorem weilCharacterValue_ne_zero (U : WD x 1) (g : x.W) : weilCharacterValue U g ≠ 0 := fun h => by
  have := weilCharacterValue_mul U g g⁻¹
  rw [mul_inv_cancel, weilCharacterValue_one, h, zero_mul] at this
  exact one_ne_zero this

theorem weilCharacterValue_inv (U : WD x 1) (g : x.W) : weilCharacterValue U g⁻¹ = (weilCharacterValue U g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← weilCharacterValue_mul, inv_mul_cancel, weilCharacterValue_one]

theorem deg_mul (g h : x.W) : LocalCorrespondence.LF.deg (g * h) = LocalCorrespondence.LF.deg g + LocalCorrespondence.LF.deg h := rfl

theorem deg_inv (g : x.W) : LocalCorrespondence.LF.deg g⁻¹ = -LocalCorrespondence.LF.deg g := rfl

theorem isSum_of_diagonalizing_matrix {U : Fin n → WD x 1} {V : WD x n} {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsUnit J)
    (h : ∀ w, V.ρ w * J = J * Matrix.diagonal fun k => weilCharacterValue (U k) w) (hN : V.N = 0) : WD.IsSum U 0 V := by
  refine ⟨by simp, fun k => Matrix.of fun a _ => J a k, ?_, fun k => ⟨?_, fun w => ?_⟩⟩
  · rw [eq_top_iff]
    intro b _
    obtain ⟨z, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hJ b
    have : J *ᵥ z = ∑ k, (Matrix.of fun a (_ : Fin 1) => J a k) *ᵥ fun _ => z k := by
      funext a
      simp [Matrix.mulVec, dotProduct]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k ⟨fun _ => z k, rfl⟩
  · rw [hN, ArtinGaloisProofs.F8B_tor.nil_one]; simp
  · rw [Pi.zero_apply, ArtinGaloisProofs.f42.nrm_zero, one_smul]
    ext a b
    have e := congrFun (congrFun (h w) a) k
    rw [Matrix.mul_diagonal] at e
    rw [Matrix.mul_apply] at e ⊢
    simp only [Matrix.of_apply, Fin.eq_zero b]
    rw [Matrix.mul_apply]
    simpa [weilCharacterValue] using e

theorem sum_match {U U' : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) (h' : WD.IsSum U' 0 V) (a : Fin n) :
    ∃ b, ∀ w, weilCharacterValue (U' a) w = weilCharacterValue (U b) w := by
  obtain ⟨J, hJ, h1, -⟩ := ArtinGaloisProofs.f42.sum_mat h
  obtain ⟨J', hJ', h1', -⟩ := ArtinGaloisProofs.f42.sum_mat h'
  obtain ⟨u, rfl⟩ := hJ
  obtain ⟨u', rfl⟩ := hJ'
  let M : Matrix (Fin n) (Fin n) ℂ := u⁻¹.val * u'.val
  have e : ∀ w, Matrix.diagonal (fun k => weilCharacterValue (U k) w) * M = M * Matrix.diagonal (fun k => weilCharacterValue (U' k) w) := fun w => by
    have ha : V.ρ w = u.val * Matrix.diagonal (fun k => weilCharacterValue (U k) w) * u⁻¹.val := by
      show _ = _ * Matrix.diagonal (fun k => (U k).ρ w 0 0) * _
      rw [← h1 w, mul_assoc, Units.mul_inv, mul_one]
    have hb : V.ρ w * u'.val = u'.val * Matrix.diagonal (fun k => weilCharacterValue (U' k) w) := h1' w
    rw [ha] at hb
    have := congrArg (fun A => u⁻¹.val * A) hb
    simpa [M, ← mul_assoc] using this
  obtain ⟨b, hb⟩ : ∃ b, M b a ≠ 0 := by
    by_contra hc
    push Not at hc
    have hM : IsUnit M := (u⁻¹ * u').isUnit
    have h0 : M *ᵥ Pi.single a 1 = M *ᵥ 0 := by
      funext b
      simp [hc b]
    simpa using congrFun (Matrix.mulVec_injective_iff_isUnit.2 hM h0) a
  refine ⟨b, fun w => ?_⟩
  have := congrFun (congrFun (e w) b) a
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (M b a)] at this
  exact (mul_right_cancel₀ hb this).symm

theorem dual_sum {U : Fin n → WD x 1} {V' V : WD x n} (h : WD.IsSum U 0 V') (hd : V'.IsDual V) :
    ∃ W : Fin n → WD x 1, WD.IsSum W 0 V ∧ ∀ k w, weilCharacterValue (W k) w = (weilCharacterValue (U k) w)⁻¹ := by
  have hV' : V'.N = 0 := ArtinGaloisProofs.f42.sum_N_zero h fun k => ArtinGaloisProofs.F8B_tor.nil_one _
  choose W hW using fun k => ArtinGaloisProofs.LocalParameterResInd.dual_ex (U k)
  have hWc : ∀ k w, weilCharacterValue (W k) w = (weilCharacterValue (U k) w)⁻¹ := fun k w => by
    obtain ⟨C, -, hC⟩ := hW k
    have := congrFun (congrFun (hC w) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply] at this
    have c0 : C.val 0 0 ≠ 0 := fun e => by
      have := congrFun (congrFun C.mul_inv 0) 0
      simp [Matrix.mul_apply, e] at this
    refine eq_inv_of_mul_eq_one_left ?_
    refine mul_right_cancel₀ c0 ?_
    show (W k).ρ w 0 0 * (U k).ρ w 0 0 * C.val 0 0 = _
    linear_combination this
  refine ⟨W, ?_, hWc⟩
  obtain ⟨C, hCN, hC⟩ := hd
  have hVN : V.N = 0 := by
    rw [hV', Matrix.transpose_zero, zero_mul, eq_comm, neg_eq_zero] at hCN
    exact (Units.mul_right_eq_zero C).1 hCN
  obtain ⟨J, hJ, h1, -⟩ := ArtinGaloisProofs.f42.sum_mat h
  obtain ⟨u, rfl⟩ := hJ
  have huT : IsUnit (u⁻¹.val)ᵀ := (Matrix.isUnit_transpose _).2 u⁻¹.isUnit
  refine isSum_of_diagonalizing_matrix (J := C⁻¹.val * (u⁻¹.val)ᵀ) (C⁻¹.isUnit.mul huT) (fun w => ?_) hVN
  have hD : Matrix.diagonal (fun k => weilCharacterValue (U k) w) * Matrix.diagonal (fun k => weilCharacterValue (W k) w) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun k => by rw [hWc, mul_inv_cancel₀ (weilCharacterValue_ne_zero _ _)])
  have ha : (V'.ρ w)ᵀ = (u⁻¹.val)ᵀ * Matrix.diagonal (fun k => weilCharacterValue (U k) w) * u.valᵀ := by
    have e : V'.ρ w = u.val * Matrix.diagonal (fun k => weilCharacterValue (U k) w) * u⁻¹.val := by
      show _ = _ * Matrix.diagonal (fun k => (U k).ρ w 0 0) * _
      rw [← h1 w, mul_assoc, Units.mul_inv, mul_one]
    rw [e, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, mul_assoc]
  have hu : u.valᵀ * (u⁻¹.val)ᵀ = 1 := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have hu' : (u⁻¹.val)ᵀ * u.valᵀ = 1 := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hVu : IsUnit (V'.ρ w)ᵀ := (Matrix.isUnit_transpose _).2 ((Group.isUnit w).map V'.ρ)
  refine (hVu.mul C.isUnit).mul_left_cancel ?_
  calc (V'.ρ w)ᵀ * C.val * (V.ρ w * (C⁻¹.val * (u⁻¹.val)ᵀ))
      = ((V'.ρ w)ᵀ * C.val * V.ρ w) * (C⁻¹.val * (u⁻¹.val)ᵀ) := by rw [mul_assoc _ (V.ρ w)]
    _ = (u⁻¹.val)ᵀ := by rw [hC w, ← mul_assoc, Units.mul_inv, one_mul]
    _ = (V'.ρ w)ᵀ * C.val * (C⁻¹.val * (u⁻¹.val)ᵀ * Matrix.diagonal fun k => weilCharacterValue (W k) w) := by
      rw [mul_assoc, ← mul_assoc C.val, ← mul_assoc C.val, Units.mul_inv, one_mul, ha,
        ← mul_assoc _ ((u⁻¹.val)ᵀ), mul_assoc _ u.valᵀ, hu, mul_one, mul_assoc, hD, mul_one]

end gen

theorem chv_eq_of_artin_eq {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {w : RamanujanSelberg.Pl D.K}
    (U : WD (LocalCorrespondence.lf w) 1) {g g' : (LocalCorrespondence.lf w).W} (h : ar (LocalCorrespondence.lf w) g = ar (LocalCorrespondence.lf w) g') : weilCharacterValue U g = weilCharacterValue U g' := by
  obtain ⟨σ, hσ⟩ := hL.2.2.surj _ 1 U
  obtain ⟨μ, -, -, -, hμ⟩ := ArtinGaloisProofs.l3b.one_of σ
  have e1 := ArtinGaloisProofs.l3b.par_chr hL hσ hμ g
  have e2 := ArtinGaloisProofs.l3b.par_chr hL hσ hμ g'
  unfold ArtinGaloisProofs.l3b.sc at e1 e2
  show U.ρ g 0 0 = U.ρ g' 0 0
  rw [e1, e2, h]

def secondBlockCharacterValue (χ : Arith D) (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (t : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ) : Ql B.p :=
  if PlaceLiesAbove w (D.qt i n) then χ.dl i n (Multiplicative.toAdd (D.lg i n t))
  else (χ.dl i n (Multiplicative.toAdd (D.lg i n t)))⁻¹

def Res (ar : LocalCorrespondence.ArtinMapFamily) (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (τ : (LocalCorrespondence.lf w).W)
    (t : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ) : Prop :=
  ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w), e.Over → ∃ y : 𝓞 D.F, (t : 𝓞 D.F ⧸ (D.q i n).asIdeal) = Ideal.Quotient.mk _ y ∧
    Valued.v (e.nm (ar (LocalCorrespondence.lf w) τ : (LocalCorrespondence.lf w).Kˣ) - algebraMap D.F ((D.q i n).adicCompletion D.F) (y : D.F)) < 1

def HasTwoBlockShape (ar : LocalCorrespondence.ArtinMapFamily) (χ : Arith D) (i : Fin D.r) (n : ℕ) {w : RamanujanSelberg.Pl D.K} (U : Fin D.N → WD (LocalCorrespondence.lf w) 1) : Prop :=
  ∀ j : Fin D.N, (j.val < B.b + 1 → ∀ τ, LocalCorrespondence.LF.deg τ = 0 → weilCharacterValue (U j) τ = 1) ∧
    (B.b + 1 ≤ j.val → ∀ τ t, LocalCorrespondence.LF.deg τ = 0 → Res ar i n w τ t → weilCharacterValue (U j) τ = B.iC (secondBlockCharacterValue χ i n w t)) ∧
    ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ‖B.iC.symm (weilCharacterValue (U j) Φ) - (if j.val < B.b + 1 then 1 else -1)‖ < 1

theorem res_ex (hC : LocalCorrespondence.LLC) {ar : LocalCorrespondence.ArtinMapFamily} (hA : LocalCorrespondence.IsArt ar) {i : Fin D.r} {n : ℕ} {w : RamanujanSelberg.Pl D.K}
    (h : PlaceLiesAbove w (D.q i n)) (τ : (LocalCorrespondence.lf w).W) (hτ : LocalCorrespondence.LF.deg τ = 0) : ∃ t, Res ar i n w τ t := by
  obtain ⟨t, y, hy, hv⟩ := res_unit hC h (v_deg0 hA τ hτ)
  exact ⟨t, fun e he => ⟨y, hy, hv e he⟩⟩

end ArtinGaloisProofs.F8_blocks
