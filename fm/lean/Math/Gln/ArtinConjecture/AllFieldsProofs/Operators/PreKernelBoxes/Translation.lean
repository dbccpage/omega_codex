import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelBoxes.CutIndependence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open ArtinAllFields.EF.Op ArtinAllFields.Ch ArtinAllFields.Cx
theorem part_val' {K : Type} [Field K] [NumberField K] {B : Type} [Ring B] [Algebra (Af K) B] (T : Set (ArtinSoluble.Z.K.Pl K)) (g : Bˣ) :
  ((part T g : Bˣ) : B) = ArtinSoluble.Z.K.idem T • (g : B) + ArtinSoluble.Z.K.idem Tᶜ • (1 : B) := rfl
theorem move_tame {K : Type} [Field K] [NumberField K] {N : ℕ} (T : Set (ArtinSoluble.Z.K.Pl K)) (a b : GA K N) (y : Mat K N N) :
    ArtinSoluble.Z.K.idem T • ((a : Mat K N N) * y * (b : Mat K N N) - 1) + 1
      = ((part T a : GA K N) : Mat K N N) * (ArtinSoluble.Z.K.idem T • (y - 1) + 1) * ((part T b : GA K N) : Mat K N N) := by
  have h1 := ArtinAllFields.Kron.idem_mul_self T
  have h2 := ArtinAllFields.Kron.idem_mul_compl T
  have h3 := idem_add_compl T
  have h4 : ArtinSoluble.Z.K.idem Tᶜ * ArtinSoluble.Z.K.idem T = 0 := by rw [mul_comm]; exact h2
  have h5 : ArtinSoluble.Z.K.idem Tᶜ * ArtinSoluble.Z.K.idem Tᶜ = ArtinSoluble.Z.K.idem Tᶜ := ArtinAllFields.Kron.idem_mul_self Tᶜ
  have h6 : ArtinSoluble.Z.K.idem Tᶜ = 1 - ArtinSoluble.Z.K.idem T := by rw [← h3]; ring
  have hy : ArtinSoluble.Z.K.idem T • (y - 1) + 1 = ArtinSoluble.Z.K.idem T • y + ArtinSoluble.Z.K.idem Tᶜ • (1 : Mat K N N) := by
    rw [h6, smul_sub, sub_smul, one_smul]; abel
  rw [hy, part_val', part_val']
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, h1, h2, h4, h5, zero_smul, add_zero, zero_add]
  rw [smul_sub, h6, sub_smul, one_smul]
  abel

theorem move_univ' {K : Type} [Field K] [NumberField K] {N : ℕ} (γ : GeneralLinearOver K N × GeneralLinearOver K N) (y : Mat K N N) :
    move Set.univ γ y = ((rat γ.2 : GA K N) : Mat K N N) * y * ((rat γ.1⁻¹ : GA K N) : Mat K N N) := by
  have hu : ArtinSoluble.Z.K.idem (Set.univ : Set (ArtinSoluble.Z.K.Pl K)) = 1 := by
    have := idem_add_compl (Set.univ : Set (ArtinSoluble.Z.K.Pl K))
    have h0 : ArtinSoluble.Z.K.idem (Set.univ : Set (ArtinSoluble.Z.K.Pl K))ᶜ = 0 := by
      rw [Set.compl_univ]; exact idem_empty
    rwa [h0, add_zero] at this
  simp only [move, part_val', hu, one_smul, Set.compl_univ]
  rw [idem_empty, zero_smul, add_zero, add_zero]
