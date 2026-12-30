import Gln.ArtinConjecture.GaloisFields.LocalFields.CharacterFiniteness.FixedVectorsGL1
set_option autoImplicit false
open LocalCorrespondence Representation NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.RankOneCharacterFiniteness
variable {x : LocalCorrespondence.LF}

theorem exU (σ : LocalCorrespondence.Irr x 1) (h : Module.finrank ℂ σ.V = 1) (g : x.G 1) :
    ∃! c : ℂ, σ.π g = c • LinearMap.id :=
  LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h (σ.π g)

def sc (σ : LocalCorrespondence.Irr x 1) (h : Module.finrank ℂ σ.V = 1) (g : x.G 1) : ℂ := (exU σ h g).exists.choose

theorem sc_spec (σ : LocalCorrespondence.Irr x 1) (h : Module.finrank ℂ σ.V = 1) (g : x.G 1) :
    σ.π g = sc σ h g • LinearMap.id := (exU σ h g).exists.choose_spec

def scH (σ : LocalCorrespondence.Irr x 1) (h : Module.finrank ℂ σ.V = 1) : x.G 1 →* ℂ where
  toFun := sc σ h
  map_one' := (exU σ h 1).unique (sc_spec σ h 1) (by rw [map_one, one_smul]; rfl)
  map_mul' g k := (exU σ h (g * k)).unique (sc_spec σ h _) (by
    rw [map_mul, sc_spec σ h g, sc_spec σ h k]; ext v; simp [smul_smul, mul_comm])

def unitsToGLOne (x : LocalCorrespondence.LF) : x.Kˣ →* x.G 1 where
  toFun z := RamanujanSelberg.blockScalarDiagonal 1 z
  map_one' := by
    apply Matrix.GeneralLinearGroup.ext; intro i j
    rw [scalarMatrix_rankOne_val, Subsingleton.elim i j]; simp
  map_mul' z z' := by
    apply Matrix.GeneralLinearGroup.ext; intro i j
    rw [scalarMatrix_rankOne_val, Matrix.GeneralLinearGroup.coe_mul, matrix_fin_one_mul_apply₇, scalarMatrix_rankOne_val, scalarMatrix_rankOne_val, Units.val_mul]

def omega (σ : LocalCorrespondence.Irr x 1) (h : Module.finrank ℂ σ.V = 1) : x.Kˣ →* ℂˣ :=
  ((scH σ h).comp (unitsToGLOne x)).toHomUnits

theorem omega_val (σ : LocalCorrespondence.Irr x 1) (h : Module.finrank ℂ σ.V = 1) (z : x.Kˣ) :
    ((omega σ h z : ℂˣ) : ℂ) = sc σ h (RamanujanSelberg.blockScalarDiagonal 1 z) := rfl

theorem isCentralCharacter_omega (σ : LocalCorrespondence.Irr x 1) (h : Module.finrank ℂ σ.V = 1) : σ.IsCentralCharacter (omega σ h) := by
  intro z a
  rw [omega_val, sc_spec σ h (RamanujanSelberg.blockScalarDiagonal 1 z)]; rfl

theorem norm_le_one_iff (z : x.K) : ‖z‖ ≤ 1 ↔ Valued.v z ≤ 1 := Valued.toNormedField.norm_le_one_iff

theorem scalar_mem_maximalCompact_of_norm_eq_one (z : x.Kˣ) (hz : ‖(z : x.K)‖ = 1) : (RamanujanSelberg.blockScalarDiagonal 1 z : x.G 1) ∈ RamanujanSelberg.KO x.v 1 := by
  have h1 : (z : x.K) ∈ x.v.adicCompletionIntegers x.F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact (norm_le_one_iff _).mp hz.le
  have h2 : ((z⁻¹ : x.Kˣ) : x.K) ∈ x.v.adicCompletionIntegers x.F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]; apply (norm_le_one_iff _).mp
    rw [Units.val_inv_eq_inv_val, norm_inv, hz, inv_one]
  let u : (x.v.adicCompletionIntegers x.F)ˣ :=
    ⟨⟨z, h1⟩, ⟨_, h2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  refine ⟨RamanujanSelberg.blockScalarDiagonal 1 u, ?_⟩
  apply Matrix.GeneralLinearGroup.ext; intro i j
  rw [scalarMatrix_rankOne_val]
  simp [Matrix.GeneralLinearGroup.map, scalarMatrix_rankOne_val, u]

theorem norm_entry_eq_one_of_mem_maximalCompact (k : x.G 1) (hk : k ∈ RamanujanSelberg.KO x.v 1) : ‖k.val 0 0‖ = 1 := by
  obtain ⟨g, rfl⟩ := hk
  have e1 : (Matrix.GeneralLinearGroup.map (x.v.adicCompletionIntegers x.F).subtype g).val 0 0 =
      (g.val 0 0 : x.K) := by simp [Matrix.GeneralLinearGroup.map]
  rw [e1]
  have e0 : g.val 0 0 * (g⁻¹).val 0 0 = 1 := by
    rw [← matrix_fin_one_mul_apply₇, Units.mul_inv]; simp
  have e : (g.val 0 0 : x.K) * ((g⁻¹).val 0 0 : x.K) = 1 := by
    have := congrArg (fun t : x.v.adicCompletionIntegers x.F => (t : x.K)) e0
    simpa using this
  have ha : ‖(g.val 0 0 : x.K)‖ ≤ 1 :=
    (norm_le_one_iff _).mpr ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (g.val 0 0).2)
  have hb : ‖((g⁻¹).val 0 0 : x.K)‖ ≤ 1 :=
    (norm_le_one_iff _).mpr ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp ((g⁻¹).val 0 0).2)
  have hn := congrArg (‖·‖) e
  rw [norm_mul, norm_one] at hn
  have h3 := mul_le_mul_of_nonneg_left hb (norm_nonneg (g.val 0 0 : x.K))
  rw [hn, mul_one] at h3
  exact le_antisymm ha h3

end ArtinGaloisProofs.RankOneCharacterFiniteness
