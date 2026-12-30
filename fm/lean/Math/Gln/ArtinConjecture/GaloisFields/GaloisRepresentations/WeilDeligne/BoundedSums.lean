import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistedHom
set_option autoImplicit false
open LocalCorrespondence
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneUnramifiedTwist
open LocalCorrespondence.LF Matrix
variable {x : LocalCorrespondence.LF} {n m : ℕ}

def chrρ (μ : x.W →* ℂˣ) : x.W →* LocalCorrespondence.Mat 1 where
  toFun w := (μ w : ℂ) • (1 : LocalCorrespondence.Mat 1)
  map_one' := by simp
  map_mul' w w' := by rw [map_mul, Units.val_mul, smul_mul_smul_comm, Matrix.one_mul]

theorem chrρ_apply (μ : x.W →* ℂˣ) (w : x.W) : chrρ μ w = (μ w : ℂ) • (1 : LocalCorrespondence.Mat 1) := rfl

def chr (μ : x.W →* ℂˣ) (hμ : IsOpen {w | μ w = 1 ∨ deg w ≠ 0}) : WD x 1 where
  ρ := chrρ μ
  N := 0
  smooth := by
    have hH : IsOpen ((μ.ker ⊓ (weilDegreeHom₁₃ x).ker : Subgroup x.W) : Set x.W) := by
      have : ((μ.ker ⊓ (weilDegreeHom₁₃ x).ker : Subgroup x.W) : Set x.W) = {w | μ w = 1 ∨ deg w ≠ 0} ∩ {w | deg w = 0} := by
        ext w; simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_setOf_eq, deg_eq]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, by simp [h2]⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact ⟨h1, by simpa using h2⟩
          · exact absurd h2 h1
      rw [this]; exact hμ.inter isOpen_deg0
    have := Subgroup.isOpen_mono (H₂ := (chrρ μ).ker) (fun w hw => by
      simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hw
      simp [MonoidHom.mem_ker, chrρ_apply, hw.1]) hH
    exact this
  nil := IsNilpotent.zero
  rel w := by simp
  ss w := by
    rw [chrρ_apply, mulVecLin_smul', Matrix.mulVecLin_one]
    exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id

theorem chr_ρ (μ : x.W →* ℂˣ) (hμ) (w : x.W) : (chr μ hμ).ρ w = (μ w : ℂ) • (1 : LocalCorrespondence.Mat 1) := rfl

theorem part1 (μ : x.W →* ℂˣ) (hμ : IsOpen {w | μ w = 1 ∨ deg w ≠ 0}) :
    ∃ c : WD x 1, c.N = 0 ∧ c.tr = fun w => (μ w : ℂ) :=
  ⟨chr μ hμ, rfl, by funext w; simp [WD.tr, chr_ρ, Matrix.trace_fin_one]⟩

theorem rho_of_tr (c : WD x 1) (μ : x.W →* ℂˣ) (h : c.tr = fun w => (μ w : ℂ)) (w : x.W) :
    c.ρ w = (μ w : ℂ) • (1 : LocalCorrespondence.Mat 1) := by
  have := congrFun h w
  simp only [WD.tr, Matrix.trace_fin_one] at this
  ext i j
  fin_cases i; fin_cases j
  simpa using this

def colE : Matrix (Fin n) (Fin 1) ℂ ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun M := fun i => M i 0
  invFun v := Matrix.of fun i _ => v i
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp
  left_inv M := by ext i j; fin_cases j; simp
  right_inv v := by ext; simp

theorem part2 (V : WD x n) (c : WD x 1) (μ : x.W →* ℂˣ) (h : c.tr = fun w => (μ w : ℂ)) :
    ArtinGalois.Par.mult V μ = ArtinGalois.EL.hom V c := by
  unfold ArtinGalois.EL.hom ArtinGalois.Par.mult
  rw [← LinearEquiv.finrank_map_eq colE]
  suffices hh : Submodule.map ((colE (n := n)).toLinearMap) (ArtinGalois.EL.Hom V c) =
      ⨅ w, LinearMap.ker (V.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin by rw [← hh]
  ext v
  rw [Submodule.mem_map_equiv, Submodule.mem_iInf]
  refine forall_congr' fun w => ?_
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero]
  show V.ρ w * (Matrix.of fun i _ => v i) = (Matrix.of fun i _ => v i) * c.ρ w ↔ _
  rw [rho_of_tr c μ h w, Matrix.mul_smul, Matrix.mul_one]
  have e1 : ((μ w : ℂ) • (1 : LocalCorrespondence.Mat n)) *ᵥ v = (μ w : ℂ) • v := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [e1]
  constructor
  · intro e; ext i
    have := congrFun (congrFun e i) 0
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  · intro e; ext i j
    have := congrFun e i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

theorem part7 {k : ℕ} {d : Fin k → ℕ} (U : ∀ i, WD x (d i)) (V : WD x n) (h : WD.IsSum U 0 V) :
    ArtinGalois.ConverseMainTheoremsReduction.Bdd V ↔ ∀ i, ArtinGalois.ConverseMainTheoremsReduction.Bdd (U i) := by
  constructor
  · intro hb i
    obtain ⟨C, hC⟩ := bdd_piece_of_isSum h hb i
    exact ⟨C, fun w a b => by simpa [nrm_zero] using hC w a b⟩
  · intro hb
    refine bdd_of_isSum h fun i => ?_
    obtain ⟨C, hC⟩ := hb i
    exact ⟨C, fun w a b => by simpa [nrm_zero] using hC w a b⟩

end ArtinGaloisProofs.WeilDeligneUnramifiedTwist
