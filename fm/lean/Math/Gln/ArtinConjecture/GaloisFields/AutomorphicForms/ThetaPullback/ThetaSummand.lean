import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.SingularMatrices
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.Pullback
set_option autoImplicit false
open NumberField Matrix Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6pull
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)

theorem frac_emb (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (k : Matrix (Fin N) (Fin N) K)
    (u : X.ι → ℂ) : X.frac P φ a a' v' v (emb X k) u =
      φ (a⁻¹.val * k.map (algebraMap K _) * a'.val) * (v' ⬝ᵥ (Matrix.of fun s t : X.δ => ∏ σ, P σ
        (if h : σ ∈ X.Φ then Matrix.of fun i j => u (⟨σ, h⟩, j, i) else k.map σ) (s σ) (t σ)) *ᵥ v) := by
  unfold Setup.frac
  rw [finsum_eq_single _ k]
  · rw [finsum_eq_if]; exact if_pos (fun i => rfl)
  · intro k' hk'
    rw [finsum_eq_if, if_neg]
    intro hc
    exact hk' (emb_inj X (funext hc)).symm

theorem frac_off (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (l u : X.ι → ℂ)
    (hl : l ∉ Set.range (emb X)) : X.frac P φ a a' v' v l u = 0 := by
  unfold Setup.frac
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  rw [finsum_eq_if, if_neg]
  intro hc
  exact hl ⟨k, (funext hc).symm⟩

theorem det_uM_ne_zero₂ (x x' : X.H) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (l : GL (Fin N) K) (σ : X.Φ) :
    (uM X x x' l.val σ).det ≠ 0 := by
  have h1 : IsUnit (hm (x' σ)).det := (hx' σ).isUnit.map Matrix.detMonoidHom
  have h2 : IsUnit ((hm (x σ))⁻¹).det := Matrix.isUnit_nonsing_inv_det _ ((hx σ).isUnit.map Matrix.detMonoidHom)
  have h3 : IsUnit ((l.val.map σ.1)ᴴ).det := by
    have e : (l.val.map σ.1).det = σ.1 l.val.det := by rw [RingHom.map_det]; rfl
    rw [Matrix.det_conjTranspose, e]
    exact ((l.isUnit.map Matrix.detMonoidHom).map σ.1).star
  rw [uM, Matrix.det_mul, Matrix.det_mul]
  exact ((h1.mul h3).mul h2).ne_zero

theorem prod_dite_phi (f : X.Φ → ℂ) :
    ∏ σ : K →+* ℂ, (if h : σ ∈ X.Φ then f ⟨σ, h⟩ else 1) = ∏ σ : X.Φ, f σ := by
  rw [← Finset.prod_subset (Finset.subset_univ X.Φ) (fun σ _ h => dif_neg h), ← Finset.prod_coe_sort X.Φ]
  exact Finset.prod_congr rfl fun σ _ => dif_pos σ.2

theorem Q_eq (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (hP : X.IsPol P)
    (x x' : X.H) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (l : GL (Fin N) K) :
    (Matrix.of fun s t : X.δ => ∏ σ, P σ (if h : σ ∈ X.Φ then uM X x x' l.val ⟨σ, h⟩ else l.val.map σ)
      (s σ) (t σ)) = X.Q x x' l := by
  ext s t
  simp only [Matrix.of_apply, Setup.Q, Matrix.smul_apply, smul_eq_mul, Setup.tensorRepMatrix, u_eq]
  have hc : ∀ σ, P σ (if h : σ ∈ X.Φ then uM X x x' l.val ⟨σ, h⟩ else l.val.map σ) (s σ) (t σ) =
      (if h : σ ∈ X.Φ then (uM X x x' l.val ⟨σ, h⟩).det ^ (-(N : ℤ)) else 1) *
      (if h : ((fun σ => if h : σ ∈ X.Φ then (uM X x x' l.val ⟨σ, h⟩)⁻¹ else l.val.map σ) σ).det ≠ 0 then
        X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ h) (s σ) (t σ) else 0) := by
    intro σ
    by_cases h : σ ∈ X.Φ
    · have hd := det_uM_ne_zero₂ X x x' hx hx' l ⟨σ, h⟩
      have hd' : ((uM X x x' l.val ⟨σ, h⟩)⁻¹).det ≠ 0 := by
        exact (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hd)).ne_zero
      simp only [dif_pos h]
      rw [dif_pos hd']
      have e1 : P σ (uM X x x' l.val ⟨σ, h⟩) = _ := (hP σ).2 (GeneralLinearGroup.mkOfDetNeZero _ hd)
      have e2 : (GeneralLinearGroup.mkOfDetNeZero _ hd)⁻¹ = GeneralLinearGroup.mkOfDetNeZero _ hd' :=
        Units.ext (Matrix.coe_units_inv _)
      rw [e1, if_pos h, Matrix.smul_apply, smul_eq_mul, e2]
      rfl
    · have hd : (l.val.map σ).det ≠ 0 := by
        have e : (l.val.map σ).det = σ l.val.det := by rw [RingHom.map_det]; rfl
        rw [e]; exact ((l.isUnit.map Matrix.detMonoidHom).map σ).ne_zero
      simp only [dif_neg h, one_mul]
      rw [dif_pos hd]
      have e1 : P σ (l.val.map σ) = _ := (hP σ).2 (GeneralLinearGroup.mkOfDetNeZero _ hd)
      rw [e1, if_neg h]
  rw [Finset.prod_congr rfl (fun σ _ => hc σ), Finset.prod_mul_distrib, prod_dite_phi X
    (fun σ => (uM X x x' l.val σ).det ^ (-(N : ℤ)))]
  rfl

def ThetaSummandAt (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (x x' : X.H) (w : X.ι → X.H × X.H)
    (l : X.ι → ℂ) : ℂ :=
  X.frac P φ a a' v' v l (Matrix.of (X.form x x') *ᵥ star l) * cexp (-ArtinSoluble.Z.K.herm (Matrix.of (X.form x x')) l l) *
    (Matrix.of fun i => Matrix.of (X.formDerivative x x' (w i)) *ᵥ star l).det

theorem theta_eq (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (x x' : X.H) (w : X.ι → X.H × X.H) :
    theta (X.frac P φ a a' v' v) (X.form x x') (fun i => X.formDerivative x x' (w i)) = ∑' l, ThetaSummandAt X P φ a a' v' v x x' w l :=
  rfl

theorem term_eq (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (hP : X.IsPol P)
    (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (x x' : X.H) (hx : x ∈ X.cone)
    (hx' : x' ∈ X.cone) (w : X.ι → X.H × X.H) (l : GL (Fin N) K) :
    φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
      (Matrix.of fun i j : X.ι => X.du x x' l (w i) j.1 j.2.1 j.2.2).det * (v' ⬝ᵥ X.Q x x' l *ᵥ v) =
    (-1) ^ (X.Φ.card * (N * (N - 1) / 2)) * ThetaSummandAt X P φ a a' v' v x x' w (emb X l.val) := by
  have hu : ∀ σ (h : σ ∈ X.Φ), (Matrix.of fun i j => (Matrix.of (X.form x x') *ᵥ star (emb X l.val)) (⟨σ, h⟩, j, i)) =
      uM X x x' l.val ⟨σ, h⟩ := by
    intro σ h; ext i j; simp only [Matrix.of_apply, form_vec]
  have hdet : (Matrix.of fun i => Matrix.of (X.formDerivative x x' (w i)) *ᵥ star (emb X l.val)) =
      (Matrix.of fun i j : X.ι => X.du x x' l (w i) j.1 j.2.1 j.2.2).submatrix id (tr X) := by
    ext i ⟨σ, a, b⟩
    simp only [Matrix.of_apply, dform_vec, Matrix.submatrix_apply, id, tr, Equiv.prodCongrRight_apply,
      Equiv.prodComm_apply, Prod.swap, du_eq_duM]
  have hε : ((-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2))) * (-1) ^ (X.Φ.card * (N * (N - 1) / 2)) = 1 := by
    rw [← mul_pow]; norm_num
  unfold ThetaSummandAt
  rw [frac_emb, herm_form, hdet, det_tr]
  simp only [hu]
  rw [Q_eq X P hP x x' hx hx' l]
  have hφ : (a⁻¹ * iK K N l * a').val = a⁻¹.val * l.val.map (algebraMap K _) * a'.val := rfl
  simp only [u_eq, hφ]
  linear_combination (-(φ (a⁻¹.val * l.val.map (algebraMap K _) * a'.val) *
    cexp (-∑ σ : X.Φ, (uM X x x' l.val σ * l.val.map σ.1).trace) *
    (Matrix.of fun i j : X.ι => X.du x x' l (w i) j.1 j.2.1 j.2.2).det * (v' ⬝ᵥ X.Q x x' l *ᵥ v))) * hε
end ArtinGaloisProofs.z6pull
