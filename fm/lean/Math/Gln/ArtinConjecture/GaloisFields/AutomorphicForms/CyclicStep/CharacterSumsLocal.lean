import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.SumOfCharacters
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.CyclicMultiplicity
import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.Families
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CharacterMultiplicities.RankArgument
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.step2c2
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

variable {x y : LocalCorrespondence.LF} {n : ℕ}

def zN (V : WD x n) : WD x n where
  ρ := V.ρ
  N := 0
  smooth := V.smooth
  nil := IsNilpotent.zero
  rel := fun w => by simp
  ss := V.ss

theorem mult_forgetMonodromy (V : WD x n) (μ : x.W →* ℂˣ) : mult (zN V) μ = mult V μ := rfl

theorem chr_open (V : WD x n) (χ : Fin n → (x.W →* ℂˣ)) (Y : GL (Fin n) ℂ)
    (hY : ∀ w, V.ρ w * Y.val = Y.val * Matrix.diagonal fun a => ((χ a w : ℂˣ) : ℂ)) (a : Fin n) :
    IsOpen {g | χ a g = 1} := by
  have hk : {g | χ a g = 1} = ((χ a).ker : Set x.W) := by
    ext g; simp [MonoidHom.mem_ker]
  have hk' : {g | V.ρ g = 1} = (V.ρ.ker : Set x.W) := by
    ext g; simp [MonoidHom.mem_ker]
  rw [hk]
  refine Subgroup.isOpen_mono (H₁ := V.ρ.ker) (fun g hg => ?_) (by rw [← hk']; exact V.smooth)
  rw [MonoidHom.mem_ker] at hg ⊢
  have h1 := hY g
  rw [hg, Matrix.one_mul] at h1
  have h2 : Matrix.diagonal (fun b => ((χ b g : ℂˣ) : ℂ)) = 1 := by
    have := congrArg (fun M => (Y⁻¹).val * M) h1
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
    exact this.symm
  have h3 := congrFun (congrFun h2 a) a
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h3
  exact Units.ext h3

theorem isRes_forgetMonodromy_of_iso {e : LocalCorrespondence.Ext x y} {V V₁ : WD x n} {U : WD y n} (hi : V.Iso V₁) (h : WD.IsRes e V U) :
    ∃ X : GL (Fin n) ℂ, ∀ w' w, e.Im w' w → U.ρ w' * X.val = X.val * V₁.ρ w := by
  obtain ⟨S, -, hS⟩ := hi
  obtain ⟨T, -, hT⟩ := h
  refine ⟨T * S⁻¹, fun w' w hw => ?_⟩
  have key : V.ρ w * (S⁻¹).val = (S⁻¹).val * V₁.ρ w := by
    have := congrArg (fun M => (S⁻¹).val * M * (S⁻¹).val) (hS w)
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
    exact this.symm
  rw [Units.val_mul, ← Matrix.mul_assoc, hT w' w hw, Matrix.mul_assoc, key, Matrix.mul_assoc]

theorem comm_of_conj {A B D E : LocalCorrespondence.Mat n} (Z : GL (Fin n) ℂ) (hA : A * Z.val = Z.val * D) (hB : B * Z.val = Z.val * E)
    (hDE : D * E = E * D) : A * B = B * A := by
  have h1 : A * B * Z.val = B * A * Z.val := by
    rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hDE, Matrix.mul_assoc B, hA,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]
  have := congrArg (fun M => M * (Z⁻¹).val) h1
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using this

theorem abel_res {e : LocalCorrespondence.Ext x y} (hs : ∀ w', ∃ w, e.Im w' w) {V : WD x n} {U : WD y n}
    (χ : Fin n → (x.W →* ℂˣ)) (Y : GL (Fin n) ℂ)
    (hY : ∀ w, V.ρ w * Y.val = Y.val * Matrix.diagonal fun a => ((χ a w : ℂˣ) : ℂ))
    (X : GL (Fin n) ℂ) (hX : ∀ w' w, e.Im w' w → U.ρ w' * X.val = X.val * V.ρ w) : Abel U := by
  intro g1 g2
  obtain ⟨h1, e1⟩ := hs g1
  obtain ⟨h2, e2⟩ := hs g2
  have conj : ∀ g' g, e.Im g' g → U.ρ g' * (X * Y).val = (X * Y).val * Matrix.diagonal fun a => ((χ a g : ℂˣ) : ℂ) :=
    fun g' g hg => by
      rw [Units.val_mul, ← Matrix.mul_assoc, hX g' g hg, Matrix.mul_assoc, hY g, ← Matrix.mul_assoc]
  refine comm_of_conj (X * Y) (conj g1 h1 e1) (conj g2 h2 e2) ?_
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  exact mul_comm _ _


theorem diag_cancel {m : ℕ} (Z : GL (Fin m) ℂ) {d e : Fin m → ℂ}
    (h : Z.val * Matrix.diagonal d = Z.val * Matrix.diagonal e) : d = e := by
  have := congrArg (fun M => (Z⁻¹).val * M) h
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
  exact Matrix.diagonal_injective this

theorem conj_res {e : LocalCorrespondence.Ext x y} {V : WD x n} {U : WD y n} (χ : Fin n → (x.W →* ℂˣ)) (Y : GL (Fin n) ℂ)
    (hY : ∀ w, V.ρ w * Y.val = Y.val * Matrix.diagonal fun a => ((χ a w : ℂˣ) : ℂ))
    (X : GL (Fin n) ℂ) (hX : ∀ w' w, e.Im w' w → U.ρ w' * X.val = X.val * V.ρ w) (g' : y.W) (g : x.W)
    (hg : e.Im g' g) : U.ρ g' * (X * Y).val = (X * Y).val * Matrix.diagonal fun a => ((χ a g : ℂˣ) : ℂ) := by
  rw [Units.val_mul, ← Matrix.mul_assoc, hX g' g hg, Matrix.mul_assoc, hY g, ← Matrix.mul_assoc]

theorem diag_mul {m : ℕ} (Z : GL (Fin m) ℂ) {A1 A2 : LocalCorrespondence.Mat m} {d1 d2 d12 : Fin m → ℂ}
    (h1 : A1 * Z.val = Z.val * Matrix.diagonal d1) (h2 : A2 * Z.val = Z.val * Matrix.diagonal d2)
    (h12 : A1 * A2 * Z.val = Z.val * Matrix.diagonal d12) : d12 = fun b => d1 b * d2 b := by
  apply diag_cancel Z
  rw [← h12, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]

section rc
variable {m : ℕ} (U : WD y m) (Z : GL (Fin m) ℂ)
  (hD : ∀ g', ∃ d : Fin m → ℂˣ, U.ρ g' * Z.val = Z.val * Matrix.diagonal fun a => (d a : ℂ))

def rc (a : Fin m) : y.W →* ℂˣ where
  toFun g' := (hD g').choose a
  map_one' := by
    have h : Z.val * Matrix.diagonal (fun b => ((hD 1).choose b : ℂ)) = Z.val * Matrix.diagonal (fun _ => (1 : ℂ)) := by
      rw [← (hD 1).choose_spec, map_one, Matrix.one_mul, Matrix.diagonal_one, Matrix.mul_one]
    exact Units.ext (by simpa using congrFun (diag_cancel Z h) a)
  map_mul' g1 g2 := by
    have h12 : U.ρ g1 * U.ρ g2 * Z.val = Z.val * Matrix.diagonal fun b => ((hD (g1 * g2)).choose b : ℂ) := by
      rw [← map_mul]; exact (hD (g1 * g2)).choose_spec
    have e := diag_mul Z (hD g1).choose_spec (hD g2).choose_spec h12
    refine Units.ext ?_
    simp only [Units.val_mul]
    exact congrFun e a

theorem rc_spec (g' : y.W) : U.ρ g' * Z.val = Z.val * Matrix.diagonal fun a => ((rc U Z hD a g' : ℂˣ) : ℂ) :=
  (hD g').choose_spec

theorem mult_all' (P : WD y m) (hP : ∀ a, mult P (rc U Z hD a) = mult U (rc U Z hD a)) (ν : y.W →* ℂˣ) :
    mult P ν = mult U ν := by
  classical
  set C : Finset (y.W →* ℂˣ) := Finset.univ.image fun a => rc U Z hD a
  have hsub : ∀ a, Z.val *ᵥ Pi.single a 1 ∈ ArtinGaloisProofs.LocalParameterComposite.eig U (rc U Z hD a) := by
    intro a
    rw [ArtinGaloisProofs.LocalParameterComposite.mem_eig]
    intro g'
    have e1 : Matrix.diagonal (fun b => ((rc U Z hD b g' : ℂˣ) : ℂ)) *ᵥ Pi.single a 1 =
        ((rc U Z hD a g' : ℂˣ) : ℂ) • Pi.single a 1 := by
      ext i
      rw [Matrix.mulVec_diagonal]
      by_cases h : i = a
      · subst h; simp
      · simp [h]
    rw [Matrix.mulVec_mulVec, rc_spec U Z hD g', ← Matrix.mulVec_mulVec, e1, Matrix.mulVec_smul]
  have key : ∀ u : Fin m → ℂ, ∑ a, u a • (Z.val *ᵥ Pi.single a 1) = Z.val *ᵥ u := by
    intro u
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have htop : (⊤ : Submodule ℂ (Fin m → ℂ)) ≤ ⨆ c ∈ C, ArtinGaloisProofs.LocalParameterComposite.eig U c := by
    intro v _
    have hv : v = Z.val *ᵥ ((Z⁻¹).val *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    rw [hv, ← key]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    exact (le_biSup (fun c => ArtinGaloisProofs.LocalParameterComposite.eig U c) (Finset.mem_image_of_mem _ (Finset.mem_univ a))) (hsub a)
  have hge : m ≤ ∑ c ∈ C, mult U c := by
    have h1 := Submodule.finrank_mono htop
    rw [finrank_top, Module.finrank_fin_fun] at h1
    exact h1.trans (ArtinGaloisProofs.LocalParameterComposite.finrank_iSup_le' C _)
  have hCeq : ∀ c ∈ C, mult P c = mult U c := by
    intro c hc
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
    exact hP a
  by_cases hν : ν ∈ C
  · exact hCeq ν hν
  · have hPs := ArtinGaloisProofs.LocalParameterComposite.sum_mult_le_n P (insert ν C)
    have hUs := ArtinGaloisProofs.LocalParameterComposite.sum_mult_le_n U (insert ν C)
    rw [Finset.sum_insert hν] at hPs hUs
    rw [Finset.sum_congr rfl hCeq] at hPs
    have hge' : m ≤ C.sum (mult U) := hge
    omega
end rc

end ArtinGaloisProofs.step2c2
