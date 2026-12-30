import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.Chart
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.GenericTraceLift
open ArtinGalois.Fam ArtinGaloisProofs.f7_74
open DworkFamily.St (Ql AbsGaloisRat Gal)
set_option maxHeartbeats 800000

variable {B : Base} {D : Datum B} {c : Coef B} {L : Type} [Field L] {H : Type} (C : Cx D c H)
  (y : bT D c →+* L) {A : Type} [CommRing A] (σ : bS D c →+* A) (yb : A →+* L) {r : ℕ → ℕ}
  (hrk : ∀ i, rankAtPoint y (fun n => C.rk n i) = r i)
  {β : ℕ} {rD : ℕ → ℕ} (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) A)
  (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) A) (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) A) (e : List (bT D c × A))

theorem chart_facts (hσ : y.comp (levelwiseAlgebraMap D c) = yb.comp σ) (hR : RanksAttained y C)
    (hlow : ∀ i < β, rD i = 0)
    (hfd : matrixFamilyInAlgebra σ (r β) (r (β + 1)) (fun n => C.d n β) * f β = f (β + 1) * dD β)
    (hgd : ∀ i, dD i * g i = g (i + 1) * matrixFamilyInAlgebra σ (r i) (r (i + 1)) (fun n => C.d n i))
    (hgf : ChainHomotopic dD (fun i => g i * f i) 1)
    (hfg : ChainHomotopic (fun i => matrixFamilyInAlgebra σ (r i) (r (i + 1)) (fun n => C.d n i)) (fun i => f i * g i) (C.opE σ r e))
    (hd0 : (dD β).map yb = 0)
    (hact : ∀ t : bT D c, (g β * matrixFamilyInAlgebra σ (r β) (r β) (fun n => C.opT n (t.at n) β) * f β).map yb =
      y t • (1 : Matrix (Fin (rD β)) (Fin (rD β)) L)) :
    let F := ((f β).map yb).submatrix (finCongr (hrk β)) id
    let G := ((g β).map yb).submatrix id (finCongr (hrk β))
    G * F = 1 ∧ (∀ x ∈ C.Bc y β, G *ᵥ x = 0) ∧ (∀ v, F *ᵥ v ∈ C.CyclesAtPoint y β) ∧
    (∀ x ∈ C.CyclesAtPoint y β, Eqv y C β (F *ᵥ (G *ᵥ x)) (Phi C y yb hrk (C.opE σ r e β) *ᵥ x)) ∧
    (∀ v, Eqv y C β (Phi C y yb hrk (C.opE σ r e β) *ᵥ (F *ᵥ v)) (F *ᵥ v)) ∧
    (∀ (t : bT D c) v, Eqv y C β (matrixFamilyAtPoint y (fun n => C.opT n (t.at n) β) *ᵥ (F *ᵥ v)) (y t • (F *ᵥ v))) := by
  intro F G
  have GF : G * F = 1 := by
    show _ * _ = _
    rw [Matrix.submatrix_mul_equiv, ← Matrix.map_mul, Matrix.submatrix_id_id]
    obtain ⟨hh', h0, h1⟩ := hgf
    have key : ((g β * f β - 1 : Matrix (Fin (rD β)) (Fin (rD β)) A)).map yb = 0 := by
      cases β with
      | zero =>
        change g 0 * f 0 - 1 = _ at h0
        rw [h0, Matrix.map_mul, hd0, Matrix.mul_zero]
      | succ j =>
        have hj := h1 j
        change g (j + 1) * f (j + 1) - 1 = _ at hj
        have : IsEmpty (Fin (rD j)) := by rw [hlow j (Nat.lt_succ_self j)]; infer_instance
        rw [hj, show dD j * hh' j = 0 from by ext a b; simp [Matrix.mul_apply],
          zero_add, Matrix.map_mul, hd0, Matrix.mul_zero]
    rw [Matrix.map_sub yb (map_sub yb), Matrix.map_one yb (map_zero yb) (map_one yb), sub_eq_zero] at key
    exact key
  have Gact : ∀ (M : ∀ n, Matrix (Fin (C.rk n β)) (Fin (C.rk n β)) (LevelWeightDiamondAlgebra D c n)),
      G * matrixFamilyAtPoint y M * F = (g β * matrixFamilyInAlgebra σ (r β) (r β) M * f β).map yb := by
    intro M
    rw [← phi_matS_eq_matY C y σ yb hrk hσ M]
    show _ * _ * _ = _
    simp only [Phi, F, G, Matrix.map_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have FG : Phi C y yb hrk (f β * g β) = F * G := by
    ext a b
    show yb _ = _
    simp only [Matrix.mul_apply, map_sum, map_mul]
    rfl
  have GB : ∀ x ∈ C.Bc y β, G *ᵥ x = 0 := by
    cases β with
    | zero =>
      intro x hx
      obtain rfl : x = 0 := hx
      exact mulVec_zero _
    | succ j =>
      rintro x ⟨z, rfl⟩
      have : IsEmpty (Fin (rD j)) := by rw [hlow j (Nat.lt_succ_self j)]; infer_instance
      rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← phi_matS_eq_matY C y σ yb hrk hσ]
      show (_ * _) *ᵥ z = 0
      rw [Phi, Matrix.submatrix_mul_equiv, ← Matrix.map_mul, ← hgd j]
      ext a
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have FZ : ∀ v, F *ᵥ v ∈ C.CyclesAtPoint y β := by
    intro v
    show matrixFamilyAtPoint y (fun n => C.d n β) *ᵥ (F *ᵥ v) = 0
    rw [mulVec_mulVec, ← phi_matS_eq_matY C y σ yb hrk hσ]
    show (_ * _) *ᵥ v = 0
    rw [Phi, Matrix.submatrix_mul_equiv, ← Matrix.map_mul, hfd, Matrix.map_mul, hd0, Matrix.mul_zero]
    ext a
    simp [Matrix.mulVec, dotProduct]
  have FGE : ∀ x ∈ C.CyclesAtPoint y β, Eqv y C β (F *ᵥ (G *ᵥ x)) (Phi C y yb hrk (C.opE σ r e β) *ᵥ x) := by
    intro x hx
    have hx' : matrixFamilyAtPoint y (fun n => C.d n β) *ᵥ x = 0 := hx
    obtain ⟨hh', h0, h1⟩ := hfg
    unfold Eqv
    rw [mulVec_mulVec, ← FG, ← sub_mulVec, ← Phi_sub]
    cases β with
    | zero =>
      rw [h0, Phi_mul, phi_matS_eq_matY C y σ yb hrk hσ, ← mulVec_mulVec, hx', mulVec_zero]
      exact Submodule.zero_mem _
    | succ j =>
      rw [h1 j, Phi_add, Phi_mul, Phi_mul, phi_matS_eq_matY C y σ yb hrk hσ, phi_matS_eq_matY C y σ yb hrk hσ, add_mulVec,
        ← mulVec_mulVec x (Phi C y yb hrk (hh' (j + 1))), hx', mulVec_zero, add_zero, ← mulVec_mulVec]
      exact ⟨_, rfl⟩
  have hEF : ∀ v, Eqv y C β (Phi C y yb hrk (C.opE σ r e β) *ᵥ (F *ᵥ v)) (F *ᵥ v) := by
    intro v
    have := FGE _ (FZ v)
    rw [mulVec_mulVec v G F, GF, one_mulVec] at this
    exact this.symm
  have TF : ∀ (t : bT D c) v, Eqv y C β (matrixFamilyAtPoint y (fun n => C.opT n (t.at n) β) *ᵥ (F *ᵥ v)) (y t • (F *ᵥ v)) := by
    intro t v
    have hT : IsChainMapFamily (C := C) fun n i => C.opT n (t.at n) i := fun n => C.opT_isChain n _
    have h1 := FGE _ (chainMap_mulVec_mem_cocycles hR hT (FZ v))
    rw [mulVec_mulVec _ (matrixFamilyAtPoint y fun n => C.opT n (t.at n) β) F, mulVec_mulVec _ G, ← Matrix.mul_assoc, Gact, hact,
      smul_mulVec, one_mulVec, mulVec_smul] at h1
    have h3 := (phi_opE_opT_comm_on_cohomology C y σ yb hrk hσ hR e t (FZ v)).trans (chain_Eqv hR hT (hEF v))
    rw [mulVec_mulVec _ (matrixFamilyAtPoint y fun n => C.opT n (t.at n) β) F] at h3
    rw [mulVec_mulVec]
    exact (h1.trans h3).symm
  exact ⟨GF, GB, FZ, FGE, hEF, TF⟩

end ArtinGaloisProofs.GenericTraceLift
end
