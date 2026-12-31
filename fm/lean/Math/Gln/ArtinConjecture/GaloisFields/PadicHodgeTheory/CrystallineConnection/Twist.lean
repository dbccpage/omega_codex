import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.SymmetryRestriction
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.LinkedLattices
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.B3approx
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def castRank {m m' : ℕ} {R : Type} [CommRing R] (h : m = m') (A : Rep m R) : Rep m' R := h ▸ A

theorem castRank_val {m m' : ℕ} {R : Type} [CommRing R] (h : m = m') (A : Rep m R) (g : G) (i j : Fin m') :
    (castRank h A g).val i j = (A g).val (Fin.cast h.symm i) (Fin.cast h.symm j) := by
  subst h; rfl

theorem simB_castRank {k : Fld} {P : Ideal Zb} {m m' : ℕ} (h : m = m') {A B : Rep m (Ol p)}
    (s : simB PadicHodge.D m p k P A B) : simB PadicHodge.D m' p k P (castRank h A) (castRank h B) := by
  subst h; exact s

theorem castRank_tn_eq_tw (ρ : Rep n (Ol p)) (c : Rep 1 (Ol p)) (g : G) :
    castRank (Nat.mul_one n) (PolarisedDeformation.tn ρ c) g =
      TensorProductLifting.tw ρ (fun g => Matrix.GeneralLinearGroup.det (c g)) g := by
  ext i j
  have hd : ∀ x : Fin n, (Fin.cast (Nat.mul_one n).symm x).divNat = x := fun x =>
    Fin.ext (by simp [Fin.divNat])
  have hm : ∀ x : Fin n, (Fin.cast (Nat.mul_one n).symm x).modNat = 0 := fun _ => Subsingleton.elim _ _
  rw [castRank_val, PolarisedDeformation.kf.tensorRep_val_eq_kronecker₂]
  simp [hd, hm, PadicHodge.W.kr, TensorProductLifting.tw, TensorProductLifting.dg, Matrix.det_unique, Matrix.diagonal_mul, mul_comm]

theorem lat_tw {k : Fld} {P : Ideal Zb} {U : Rep n (Ql p)} {χ : G → (Ql p)ˣ} {ρ : Rep n (Ol p)}
    {c : Rep 1 (Ol p)} (l : ArtinGalois.Loc.Lat k P U ρ) (m : ArtinGalois.Loc.Lat k P (TensorProductLifting.dg fun _ : Fin 1 => χ) c) :
    ArtinGalois.Loc.Lat k P (TensorProductLifting.tw U χ) (TensorProductLifting.tw ρ fun g => Matrix.GeneralLinearGroup.det (c g)) := by
  obtain ⟨X, e⟩ := l
  obtain ⟨Y, f⟩ := m
  refine ⟨X, fun g hg => ?_⟩
  have h1 : Matrix.GeneralLinearGroup.det (gen c g) =
      Matrix.GeneralLinearGroup.det (TensorProductLifting.dg (fun _ : Fin 1 => χ) g) := by
    rw [f g hg, map_mul, map_mul, map_inv]; exact mul_inv_cancel_comm _ _
  have key : (((Matrix.GeneralLinearGroup.det (c g) : (Ol p)ˣ) : Ol p) : Ql p) = (χ g : Ql p) := by
    have h2 := congrArg (fun u : (Ql p)ˣ => (u : Ql p)) h1
    simpa [Matrix.det_unique, gen, TensorProductLifting.dg] using h2
  have hD : ∀ (R : Type) [CommRing R] (θ : G → Rˣ), (TensorProductLifting.dg (fun _ : Fin n => θ) g).val =
      (θ g : R) • (1 : Matrix (Fin n) (Fin n) R) := fun R _ θ => by
    ext a b; by_cases h : a = b <;> simp [TensorProductLifting.dg, h]
  apply Units.ext
  have hR : (X * TensorProductLifting.tw U χ g * X⁻¹).val = (χ g : Ql p) • (X * U g * X⁻¹).val := by
    simp only [TensorProductLifting.tw, Units.val_mul, hD, smul_mul_assoc, one_mul, mul_smul_comm]
  have hL : (gen (TensorProductLifting.tw ρ fun g => Matrix.GeneralLinearGroup.det (c g)) g).val =
      (((Matrix.GeneralLinearGroup.det (c g) : (Ol p)ˣ) : Ol p) : Ql p) • (gen ρ g).val := by
    ext a b
    simp [gen, TensorProductLifting.tw, TensorProductLifting.dg, Matrix.mul_apply, Matrix.diagonal_apply, apply_ite (fun x : Ol p => (x : Ql p)),
      ite_mul, Finset.sum_ite_eq]
  rw [hL, hR, ← e g hg, key]

open ArtinGalois.Loc in
theorem approx_twist {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {U U' : Rep n (Ql p)}
    {χ χ' : G → (Ql p)ˣ} (a : Approx k P U U')
    (b : Approx k P (TensorProductLifting.dg fun _ : Fin 1 => χ) (TensorProductLifting.dg fun _ : Fin 1 => χ')) :
    Approx k P (TensorProductLifting.tw U χ) (TensorProductLifting.tw U' χ') := by
  obtain ⟨k₁, le₁, f₁, ρ, ρ', l₁, l₂, s₁, -, -⟩ := exists_simB_of_approx t a
  obtain ⟨k₂, le₂, f₂, c, c', m₁, m₂, s₂, -, -⟩ := exists_simB_of_approx t b
  have f₃ := fd_sup f₁ f₂
  have e₁ : loc (k₁ ⊔ k₂) P ≤ loc k₁ P := loc_mono le_sup_left
  have e₂ : loc (k₁ ⊔ k₂) P ≤ loc k₂ P := loc_mono le_sup_right
  have s₁' := simB_restrict f₃ e₁ s₁
  have s₂' := simB_restrict f₃ e₂ s₂
  have s := (PolarisedDeformation.K.sim p n 1 (k₁ ⊔ k₂) P ρ c ⟨f₃, t.2⟩ s₁'.2.2.1 s₂'.2.2.1).2.2.2.1 ρ' c' s₁' s₂'
  have s' := padicHodge_properties.res f₃ le_rfl (σ := TensorProductLifting.tw ρ fun g => Matrix.GeneralLinearGroup.det (c g))
    (σ' := TensorProductLifting.tw ρ' fun g => Matrix.GeneralLinearGroup.det (c' g))
    ⟨1, fun g _ => by simp [castRank_tn_eq_tw]⟩ ⟨1, fun g _ => by simp [castRank_tn_eq_tw]⟩ (simB_castRank (Nat.mul_one n) s)
  exact approx_of_simB t (le₁.trans le_sup_left) f₃ (lat_tw (l₁.mono e₁) (m₁.mono e₂))
    (lat_tw (l₂.mono e₁) (m₂.mono e₂)) s'

end ArtinGaloisProofs.B3approx
