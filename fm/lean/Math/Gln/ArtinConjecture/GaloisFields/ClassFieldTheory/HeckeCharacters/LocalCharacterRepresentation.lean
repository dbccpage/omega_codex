import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.CentralSatakeParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
noncomputable section
namespace ArtinGaloisProofs.F8B_hk2
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.Aut
open LocalCorrespondence (lf)

section rep
variable {x : LocalCorrespondence.LF}

def detCharRep (ω : x.Kˣ →* ℂˣ) : Representation ℂ (x.G 1) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp (ω.comp GeneralLinearGroup.det))

theorem detCharRep_apply (ω : x.Kˣ →* ℂˣ) (g : x.G 1) (a : ℂ) :
    detCharRep ω g a = (ω (GeneralLinearGroup.det g) : ℂ) * a := by
  simp [detCharRep, Module.algebraMap_end_apply]

theorem cont_det : Continuous (GeneralLinearGroup.det : x.G 1 → x.Kˣ) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Units.continuous_val.matrix_det
  · have e : (fun g : x.G 1 => (((GeneralLinearGroup.det g)⁻¹ : x.Kˣ) : x.K)) = fun g => ((g⁻¹ : x.G 1) : Matrix (Fin 1) (Fin 1) x.K).det := by
      funext g; rw [← map_inv]; rfl
    rw [e]
    exact Units.continuous_coe_inv.matrix_det

def chRep (ω : x.Kˣ →* ℂˣ) (hω : IsOpen {z | ω z = 1}) : LocalCorrespondence.Irr x 1 where
  V := ℂ
  π := detCharRep ω
  smooth a := by
    show IsOpen {g : x.G 1 | detCharRep ω g a = a}
    by_cases ha : a = 0
    · subst ha
      have e : {g : x.G 1 | detCharRep ω g 0 = 0} = Set.univ := by ext g; simp [detCharRep_apply]
      rw [e]; exact isOpen_univ
    · have e : {g : x.G 1 | detCharRep ω g a = a} = GeneralLinearGroup.det ⁻¹' {z | ω z = 1} := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, detCharRep_apply]
        constructor
        · intro h
          have h' : (ω (GeneralLinearGroup.det g) : ℂ) = 1 := mul_right_cancel₀ ha (h.trans (one_mul a).symm)
          exact Units.ext h'
        · intro h; rw [h]; simp
      rw [e]; exact hω.preimage cont_det
  irr := by
    have : Nontrivial (Subrepresentation (detCharRep ω)) :=
      ⟨⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ ℂ) (congrArg Subrepresentation.toSubmodule h)⟩⟩
    exact ⟨fun W => (eq_bot_or_eq_top W.toSubmodule).imp
      (fun h => Subrepresentation.toSubmodule_injective h) (fun h => Subrepresentation.toSubmodule_injective h)⟩

theorem chRep_cc (ω : x.Kˣ →* ℂˣ) (hω : IsOpen {z | ω z = 1}) : (chRep ω hω).IsCentralCharacter ω := by
  intro z a
  exact (detCharRep_apply ω _ a).trans (by rw [ArtinGaloisProofs.HeckeCharacterOfForm.det_diagonalUnit_fin_one]; rfl)
end rep

section loc
variable {K : Type} [Field K] [NumberField K]

def om (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (w : RamanujanSelberg.Pl K) : (lf w).Kˣ →* ℂˣ := Circle.toUnits.comp (c.comp (localIdeleHom w))

theorem localCharacter_val₃ (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (w : RamanujanSelberg.Pl K) (z : (lf w).Kˣ) : ((om c w z : ℂˣ) : ℂ) = (c (uF w z) : ℂ) := rfl

theorem cusp_smul {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {y : ℂ} (hy : y ≠ 0) : RamanujanSelberg.IsCuspForm (y • φ) where
  cont := continuous_const.mul h.cont
  inv γ g := by simp [h.inv γ g]
  cen z := by
    obtain ⟨a, ha⟩ := h.cen z
    exact ⟨a, fun g => by simp [ha g]; ring⟩
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨‖y‖ * C, fun g => by simpa [norm_mul] using mul_le_mul_of_nonneg_left (hC g) (norm_nonneg y)⟩
  cusp i h0 h1 μ _ D hD g := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [MeasureTheory.integral_const_mul, h.cusp i h0 h1 μ D hD g, mul_zero]
  ne e := h.ne (funext fun g => by
    have := congrFun e g
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left hy)

theorem satake_smul_characterForm {c : (RamanujanSelberg.Ad K)ˣ →* Circle} {v : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v (toG c) a) (y : ℂ) :
    RamanujanSelberg.Sat v (y • toG c) a := by
  have hinv : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, (y • toG c) (g * RamanujanSelberg.finitePlaceEmbedding v k) = (y • toG c) g := fun k hk g => by
    simp [h.2.1 k hk g]
  refine ⟨h.1, hinv, fun ϖ hϖ i hi g => ?_⟩
  rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (fun k => gl_one_mul_comm₄ _ _) _ hinv g]
  have := h.2.2 ϖ hϖ i hi g
  rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (fun k => gl_one_mul_comm₄ _ _) _ h.2.1 g] at this
  simp only [Pi.smul_apply, smul_eq_mul, this]; ring

theorem localComponent_characterForm {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) (w : RamanujanSelberg.Pl K) (hω : IsOpen {z | om c w z = 1}) :
    Loc w (toG c) (chRep (om c w) hω) := by
  let T : ℂ →ₗ[ℂ] (RamanujanSelberg.G K 1 → ℂ) :=
    { toFun := fun y => y • toG c
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => by simp [smul_smul] }
  refine ⟨spherical_characterForm hk, T, fun h => (isCuspForm_characterForm hk).ne ?_, fun g (y : ℂ) x => ?_, fun (y : ℂ) hy => ?_⟩
  · have : T 1 = 0 := by rw [h]; rfl
    simpa [T] using this
  · show (detCharRep (om c w) g y) * toG c x = y * toG c (x * RamanujanSelberg.finitePlaceEmbedding w g)
    rw [detCharRep_apply, characterForm_mul, localCharacter_val₃]
    simp only [toG, det_jFin]; ring
  · have hy' : y ≠ 0 := fun e => hy (by rw [e]; exact map_zero T)
    exact ⟨cusp_smul (isCuspForm_characterForm hk) hy', Eventually.of_forall fun u a h => satake_smul_characterForm h y⟩

theorem finiteParameter_characterForm {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) (r : LocalCorrespondence.Rec) (w : RamanujanSelberg.Pl K) (hω : IsOpen {z | om c w z = 1}) :
    HasFiniteLocalParameter r w (toG c) (r (lf w) 1 (chRep (om c w) hω)) :=
  ⟨_, localComponent_characterForm hk w hω, ⟨1, by simp, fun _ => by simp⟩⟩

theorem det_iso {x : LocalCorrespondence.LF} {n : ℕ} {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (u : x.W) : (U.ρ u).det = (V.ρ u).det := by
  obtain ⟨X, -, hX⟩ := h
  have e := congrArg Matrix.det (hX u)
  rw [Matrix.det_mul, Matrix.det_mul] at e
  exact mul_right_cancel₀ (X.isUnit.map (Matrix.detMonoidHom)).ne_zero (e.trans (mul_comm _ _))
end loc
end ArtinGaloisProofs.F8B_hk2
