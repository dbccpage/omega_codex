import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ParameterComparison
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.CharacterOfGL1Form
set_option autoImplicit false
open NumberField Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompatibilityUnderTwist
variable {F : Type} [Field F] [NumberField F]

def chU (c : (RamanujanSelberg.Ad F)ˣ →* ℂ) (hc : ∀ z, ‖c z‖ = 1) : RamanujanSelberg.G F 1 →* ℂˣ where
  toFun g := Units.mk0 (c (GeneralLinearGroup.det g)) (fun e => by
    have := hc (GeneralLinearGroup.det g); rw [e, norm_zero] at this; exact zero_ne_one this)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

theorem phi_one {φ : RamanujanSelberg.G F 1 → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (c : (RamanujanSelberg.Ad F)ˣ →* ℂ)
    (hφc : ∀ g, φ g = φ 1 * c (GeneralLinearGroup.det g)) : φ 1 ≠ 0 := fun e =>
  hφ.ne (funext fun g => by rw [hφc g, e, zero_mul]; rfl)

theorem rank_one_eq_span_character_det (L : ArtinGalois.AutomorphicParameterComparison.Lent) {φ : RamanujanSelberg.G F 1 → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (π : AutomorphicRepresentation.Rep F 1)
    (hπ : π.Cuspidal) (hs : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v φ a ∧ π.HasSatakeParameters v a) :
    ∃ (c : (RamanujanSelberg.Ad F)ˣ →* ℂ) (hc : ∀ z, ‖c z‖ = 1), (∀ g, φ g = φ 1 * c (GeneralLinearGroup.det g)) ∧
      π.V = Submodule.span ℂ {fun g => ((chU c hc g : ℂˣ) : ℂ)} := by
  obtain ⟨c, -, hc, -, hφc⟩ := ArtinGaloisProofs.HeckeCharacterOfForm.char_of_form hφ
  refine ⟨c, hc, hφc, ?_⟩
  have h1 := phi_one hφ c hφc
  have hval : ∀ g, ((chU c hc g : ℂˣ) : ℂ) = φ g / φ 1 := fun g => by
    rw [hφc g, mul_div_cancel_left₀ _ h1]; rfl
  have hcont : Continuous (chU c hc) := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · have e : (fun g => ((chU c hc g : ℂˣ) : ℂ)) = fun g => φ g / φ 1 := funext hval
      change Continuous (fun g => ((chU c hc g : ℂˣ) : ℂ))
      rw [e]; exact hφ.cont.div_const _
    · have e : (fun g => (((chU c hc g)⁻¹ : ℂˣ) : ℂ)) = fun g => φ g⁻¹ / φ 1 := funext fun g => by
        rw [← map_inv, hval]
      change Continuous (fun g => (((chU c hc g)⁻¹ : ℂˣ) : ℂ))
      rw [e]; exact (hφ.cont.comp continuous_inv).div_const _
  have htriv : ∀ γ : GL (Fin 1) F, chU c hc (GeneralLinearGroup.map (algebraMap F (RamanujanSelberg.Ad F)) γ) = 1 := fun γ => by
    ext
    rw [hval, Units.val_one]
    have := hφ.inv γ 1
    rw [mul_one] at this
    rw [this, div_self h1]
  obtain ⟨π', hπ', hV⟩ := (L.ck.1.2.2.2 F).2 _ |>.2 ⟨chU c hc, hcont, htriv, rfl⟩
  have hmem : φ ∈ π'.V := by
    rw [hV]
    have e : φ = φ 1 • fun g => ((chU c hc g : ℂˣ) : ℂ) := funext fun g => by
      rw [Pi.smul_apply, hval, smul_eq_mul, mul_div_cancel₀ _ h1]
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hW : π'.W = ⊥ := hπ'.2.1
  rw [L.ck.1.2.2.1 F 1 π π' hπ hπ' (hs.mono fun v ⟨a, hsa, hpa⟩ => ⟨a, hpa, ?_⟩), hV]
  refine ⟨hsa.1, φ, hmem, ?_, ?_, ?_⟩
  · rw [hW]; exact fun e => hφ.ne ((Submodule.mem_bot ℂ).1 e)
  · intro k hk; funext g; exact hsa.2.1 k hk g
  · intro ϖ hϖ i hi
    rw [hW, Submodule.mem_bot, sub_eq_zero]
    funext g
    rw [hsa.2.2 ϖ hϖ i hi g]
    simp [Pi.smul_apply, smul_eq_mul]

theorem iso_det {x : LocalCorrespondence.LF} {n : ℕ} {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (w : x.W) : (U.ρ w).det = (V.ρ w).det := by
  obtain ⟨X, -, hX⟩ := h
  have e := congrArg Matrix.det (hX w)
  rw [Matrix.det_mul, Matrix.det_mul] at e
  have hX0 : X.val.det ≠ 0 := by
    have := congrArg Matrix.det X.mul_inv
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  exact mul_right_cancel₀ hX0 (e.trans (mul_comm _ _))

theorem loc_char {π : AutomorphicRepresentation.Rep F 1} (χ : RamanujanSelberg.G F 1 →* ℂˣ) (hV : π.V = Submodule.span ℂ {fun g => ((χ g : ℂˣ) : ℂ)})
    (hW : π.W = ⊥) (v : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) 1) (hl : π.Loc v σ.π) :
    ∀ g y, σ.π g y = ((χ (RamanujanSelberg.finitePlaceEmbedding v g) : ℂˣ) : ℂ) • y := by
  obtain ⟨T, ⟨y0, hy0⟩, hT⟩ := hl
  rw [hW] at hy0 hT
  let l : σ.V →ₗ[ℂ] ℂ := (LinearMap.proj (R := ℂ) (φ := fun _ : RamanujanSelberg.G F 1 => ℂ) 1).comp T
  have hTl : ∀ y, T y = l y • fun g => ((χ g : ℂˣ) : ℂ) := fun y => by
    have hm := (hT y).1
    rw [hV, Submodule.mem_span_singleton] at hm
    obtain ⟨c, hc⟩ := hm
    have e1 : l y = c := by
      show T y 1 = c
      rw [← hc]; simp
    rw [e1, hc]
  have hrel : ∀ g y, l (σ.π g y) = ((χ (RamanujanSelberg.finitePlaceEmbedding v g) : ℂˣ) : ℂ) * l y := fun g y => by
    have e := (Submodule.mem_bot ℂ).1 ((hT y).2 g)
    rw [sub_eq_zero] at e
    have e2 := congrFun e 1
    show T (σ.π g y) 1 = _
    rw [e2]
    show T y (1 * RamanujanSelberg.finitePlaceEmbedding v g) = _
    rw [hTl y, one_mul]
    simp [mul_comm]
  let S : Subrepresentation σ.π := ⟨LinearMap.ker l, fun g y hy => by
    rw [LinearMap.mem_ker] at hy ⊢; rw [hrel, hy, mul_zero]⟩
  have hS : S = ⊥ := by
    rcases σ.irr.eq_bot_or_eq_top S with h | h
    · exact h
    · exfalso
      have : y0 ∈ S := by rw [h]; trivial
      have hl0 : l y0 = 0 := this
      apply hy0
      rw [Submodule.mem_bot, hTl, hl0, zero_smul]
  have hinj : ∀ y, l y = 0 → y = 0 := fun y hy => by
    have : y ∈ S := hy
    rw [hS] at this
    exact this
  intro g y
  apply sub_eq_zero.1
  apply hinj
  rw [map_sub, map_smul, hrel, smul_eq_mul, sub_self]

def localCentralCharacter (χ : RamanujanSelberg.G F 1 →* ℂˣ) (v : RamanujanSelberg.Pl F) : (LocalCorrespondence.lf v).Kˣ →* ℂˣ where
  toFun z := χ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 z))
  map_one' := by rw [ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_one₃, map_one, map_one]
  map_mul' x y := by rw [ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_mul₄, map_mul, map_mul]

theorem one_fin (L : ArtinGalois.AutomorphicParameterComparison.Lent) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (χ : RamanujanSelberg.Form F)
    (c : ArtinGalois.Par.Fam F) (hn : χ.n = 1) (hc : ArtinGalois.Par.OfForm r χ c) (v : RamanujanSelberg.Pl F) (w : (LocalCorrespondence.lf v).W) (g : RamanujanSelberg.G F χ.n) :
    χ.φ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal χ.n (a (LocalCorrespondence.lf v) w))) = ((c.fin v).ρ w).det * χ.φ g := by
  obtain ⟨n, pos, φ, cu⟩ := χ
  change n = 1 at hn
  subst hn
  obtain ⟨m, fin, re, co, dR, dC, unr⟩ := c
  obtain ⟨h, π, ψ, ⟨hcu, -, hsat⟩, hrec, hX⟩ := hc
  change 1 = m at h
  subst h
  obtain ⟨c0, hc0, hφc, hV⟩ := rank_one_eq_span_character_det L cu π hcu hsat
  obtain ⟨σ, hσ, hiso⟩ := hrec.1 v
  have hact := loc_char (chU c0 hc0) hV hcu.2.1 v σ hσ
  have hcc : σ.IsCentralCharacter (localCentralCharacter (chU c0 hc0) v) := fun z y => hact _ y
  have e1 := hL.2.2.cc (LocalCorrespondence.lf v) 1 σ _ hcc w
  have e2 := iso_det hiso w
  have e3 : ((ψ.fin v).ρ w).det = ((fin v).ρ w).det := iso_det (hX.1 v) w
  change φ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 (a (LocalCorrespondence.lf v) w))) = ((fin v).ρ w).det * φ g
  rw [← e3, e2, e1]
  rw [hφc, hφc g, map_mul, mul_left_comm]
  congr 1
  simp [localCentralCharacter, chU, mul_comm]

end ArtinGaloisProofs.CompatibilityUnderTwist
