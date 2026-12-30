import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_tw
open ArtinGalois.Aut ArtinGalois.Pair

section alg
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}

theorem diagonal_det_fin_one (g : GL (Fin 1) A) : RamanujanSelberg.blockScalarDiagonal 1 (GeneralLinearGroup.det g) = g := by
  apply Units.ext; ext a b
  fin_cases a; fin_cases b
  simp [RamanujanSelberg.blockScalarDiagonal]

theorem det_diagonal_embedding (d : Aˣ) : GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal (n := 1) 1 d) = d := by
  apply Units.ext
  simp [RamanujanSelberg.blockScalarDiagonal]

theorem det_diagonal_dia_eq_pow {i : ℕ} (hi : i ≤ n) (d : Aˣ) :
    GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal (n := n) i d) = d ^ i := by
  apply Units.ext
  have h : (Finset.univ.filter fun a : Fin n => a.val < i).card = i := by
    rw [← Finset.card_map Fin.valEmbedding]
    convert Finset.card_range i using 2
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hx => ⟨⟨x, lt_of_lt_of_le hx hi⟩, hx, rfl⟩⟩
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.det_diagonal, Finset.prod_ite, h]

theorem diagonal_embedding_map (f : A →+* B) (d : Aˣ) :
    RamanujanSelberg.blockScalarDiagonal (n := 1) 1 (Units.map f.toMonoidHom d) = GeneralLinearGroup.map f (RamanujanSelberg.blockScalarDiagonal 1 d) := by
  apply Units.ext; ext a b
  fin_cases a; fin_cases b
  simp [RamanujanSelberg.blockScalarDiagonal]

theorem det_map' (f : A →+* B) (g : GL (Fin n) A) :
    GeneralLinearGroup.det (GeneralLinearGroup.map f g) = Units.map f.toMonoidHom (GeneralLinearGroup.det g) := by
  apply Units.ext
  simp [RingHom.map_det]

theorem det_uni {i : ℕ} (x : RamanujanSelberg.Blk n i → A) : GeneralLinearGroup.det (RamanujanSelberg.uni x) = 1 := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply]
  show (1 + RamanujanSelberg.blk x : Matrix (Fin n) (Fin n) A).det = 1
  have h : ∀ a b : Fin n, b ≤ a → RamanujanSelberg.blk x a b = 0 := by
    intro a b hab
    simp only [RamanujanSelberg.blk, Matrix.of_apply]
    rw [dif_neg]
    rintro ⟨h1, h2⟩
    have := Fin.le_def.1 hab
    omega
  rw [Matrix.det_of_upperTriangular (fun a b hab => by
    simp [h a b (le_of_lt hab), ne_of_gt (show b < a from hab)])]
  simp [fun a => h a a le_rfl]

def split (ι : A →ₙ+* B) : A × B →+* B where
  toFun p := ι p.1 + (1 - ι 1) * p.2
  map_one' := by simp
  map_zero' := by simp
  map_add' p q := by simp; ring
  map_mul' p q := by
    have h : ∀ a, ι a * ι 1 = ι a := fun a => by rw [← map_mul, mul_one]
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    linear_combination (p.2 * q.2) * (-h 1) + q.2 * h p.1 + p.2 * h q.1

theorem det_emb (ι : A →ₙ+* B) (g : GL (Fin n) A) :
    (GeneralLinearGroup.det (RamanujanSelberg.emb ι g) : B) = 1 + ι ((GeneralLinearGroup.det g : A) - 1) := by
  let M : Matrix (Fin n) (Fin n) (A × B) := fun a b => ((g : Matrix (Fin n) (Fin n) A) a b, (1 : Matrix (Fin n) (Fin n) B) a b)
  have h1 : (1 + ((g : Matrix (Fin n) (Fin n) A) - 1).map ι : Matrix (Fin n) (Fin n) B) = (split ι).mapMatrix M := by
    ext a b
    show _ = split ι (M a b)
    by_cases hab : a = b <;> simp [M, split, hab, Matrix.one_apply] <;> ring
  have h2 : M.det = ((g : Matrix (Fin n) (Fin n) A).det, (1 : B)) := by
    refine Prod.ext ?_ ?_
    · exact RingHom.map_det (RingHom.fst A B) M
    · exact (RingHom.map_det (RingHom.snd A B) M).trans (Matrix.det_one (R := B) (n := Fin n))
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply]
  show (1 + ((g : Matrix (Fin n) (Fin n) A) - 1).map ι : Matrix (Fin n) (Fin n) B).det = _
  rw [h1, ← RingHom.map_det, h2]
  simp [split]; ring

theorem continuous_dia₂ [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous fun g : GL (Fin n) A => RamanujanSelberg.blockScalarDiagonal (n := 1) 1 (GeneralLinearGroup.det g) := by
  rw [Units.continuous_iff]
  constructor
  · refine continuous_matrix fun a b => ?_
    fin_cases a; fin_cases b
    simpa [RamanujanSelberg.blockScalarDiagonal] using Units.continuous_val.matrix_det
  · refine continuous_matrix fun a b => ?_
    fin_cases a; fin_cases b
    have : Continuous fun g : GL (Fin n) A => ((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A).det :=
      Units.continuous_coe_inv.matrix_det
    refine this.congr fun g => ?_
    show _ = if (0 : Fin 1).val < 1 then ((GeneralLinearGroup.det g)⁻¹ : Aˣ).val else 1
    rw [if_pos (by decide), ← map_inv]; rfl

end alg

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

section char
variable {χ : RamanujanSelberg.G F 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ)
include hχ

theorem chi_mul (x g : RamanujanSelberg.G F 1) : χ (x * g) * χ 1 = χ x * χ g := by
  obtain ⟨c, hc⟩ := hχ.cen (GeneralLinearGroup.det x)
  have h1 := hc 1
  rw [diagonal_det_fin_one, mul_one] at h1
  have h2 := hc g
  rw [diagonal_det_fin_one] at h2
  rw [h2, h1]; ring

theorem chi_one : χ 1 ≠ 0 := by
  intro h
  apply hχ.ne
  funext g
  have := chi_mul hχ g 1
  simpa [h, mul_self_eq_zero] using chi_mul hχ g g

def chr : (RamanujanSelberg.Ad F)ˣ →* ℂ where
  toFun d := χ (RamanujanSelberg.blockScalarDiagonal 1 d) / χ 1
  map_one' := by
    have : RamanujanSelberg.blockScalarDiagonal (n := 1) 1 (1 : (RamanujanSelberg.Ad F)ˣ) = 1 := by
      have := diagonal_det_fin_one (1 : RamanujanSelberg.G F 1); rwa [map_one] at this
    rw [this, div_self (chi_one hχ)]
  map_mul' d e := by
    have : RamanujanSelberg.blockScalarDiagonal (n := 1) 1 (d * e) = RamanujanSelberg.blockScalarDiagonal 1 d * RamanujanSelberg.blockScalarDiagonal 1 e := by
      have := diagonal_det_fin_one (RamanujanSelberg.blockScalarDiagonal 1 d * RamanujanSelberg.blockScalarDiagonal 1 e : RamanujanSelberg.G F 1)
      rwa [map_mul, det_diagonal_embedding, det_diagonal_embedding] at this
    have h0 := chi_one hχ
    rw [this]
    field_simp
    linear_combination chi_mul hχ (RamanujanSelberg.blockScalarDiagonal 1 d) (RamanujanSelberg.blockScalarDiagonal 1 e)

theorem chr_det (g : RamanujanSelberg.G F 1) : chr hχ (GeneralLinearGroup.det g) = χ g / χ 1 := by
  show χ (RamanujanSelberg.blockScalarDiagonal 1 (GeneralLinearGroup.det g)) / χ 1 = _
  rw [diagonal_det_fin_one]

theorem chr_norm (d : (RamanujanSelberg.Ad F)ˣ) : ‖chr hχ d‖ = 1 := by
  obtain ⟨C, hC⟩ := hχ.bdd
  have hle : ∀ e : (RamanujanSelberg.Ad F)ˣ, ‖chr hχ e‖ ≤ 1 := by
    intro e
    by_contra hlt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖χ 1‖) (not_le.1 hlt)
    rw [← norm_pow, ← map_pow] at hm
    have : ‖chr hχ (e ^ m)‖ ≤ C / ‖χ 1‖ := by
      show ‖χ (RamanujanSelberg.blockScalarDiagonal 1 (e ^ m)) / χ 1‖ ≤ _
      rw [norm_div]; gcongr; exact hC _
    linarith
  have h : ‖chr hχ d‖ * ‖chr hχ d⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
  nlinarith [hle d, hle d⁻¹, norm_nonneg (chr hχ d)]

theorem chr_rat (d : Fˣ) : chr hχ (Units.map (algebraMap F (RamanujanSelberg.Ad F)).toMonoidHom d) = 1 := by
  show χ (RamanujanSelberg.blockScalarDiagonal 1 _) / χ 1 = 1
  rw [diagonal_embedding_map, ← mul_one (GeneralLinearGroup.map _ _), hχ.inv, div_self (chi_one hχ)]

def twist (φ : RamanujanSelberg.G F n → ℂ) : RamanujanSelberg.G F n → ℂ := fun g => φ g * chr hχ (GeneralLinearGroup.det g)

theorem cusp_twist {φ : RamanujanSelberg.G F n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) : RamanujanSelberg.IsCuspForm (twist hχ φ) where
  cont := hφ.cont.mul ((hχ.cont.comp continuous_dia₂).div_const _)
  inv γ g := by simp only [twist, hφ.inv, map_mul, det_map', chr_rat, one_mul]
  cen z := by
    obtain ⟨c, hc⟩ := hφ.cen z
    exact ⟨c * chr hχ (GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal (n := n) n z)), fun g => by
      simp only [twist, hc, map_mul]; ring⟩
  bdd := by
    obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun g => by simp [twist, chr_norm, hC g]⟩
  cusp i h0 h1 μ _ D hD g := by
    simp only [twist, map_mul, det_uni, map_one, one_mul]
    rw [MeasureTheory.integral_mul_const, hφ.cusp i h0 h1 μ D hD g, zero_mul]
  ne h := hφ.ne (funext fun g => by
    refine (mul_eq_zero.1 (congrFun h g)).resolve_right ?_
    intro e; simpa [e] using chr_norm hχ (GeneralLinearGroup.det g))

end char

theorem cusp_star {φ : RamanujanSelberg.G F n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) : RamanujanSelberg.IsCuspForm (star φ) where
  cont := Complex.continuous_conj.comp hφ.cont
  inv γ g := by simp [hφ.inv]
  cen z := by
    obtain ⟨c, hc⟩ := hφ.cen z
    exact ⟨star c, fun g => by simp [hc]⟩
  bdd := by
    obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun g => by simpa using hC g⟩
  cusp i h0 h1 μ _ D hD g := by
    show ∫ x in D, (starRingEnd ℂ) (φ (RamanujanSelberg.uni x * g)) ∂μ = 0
    rw [integral_conj, hφ.cusp i h0 h1 μ D hD g, map_zero]
  ne h := hφ.ne (star_eq_zero.1 h)

theorem cusp_one : RamanujanSelberg.IsCuspForm (fun _ : RamanujanSelberg.G F 1 => (1 : ℂ)) where
  cont := continuous_const
  inv _ _ := rfl
  cen _ := ⟨1, fun _ => (one_mul _).symm⟩
  bdd := ⟨1, fun _ => by simp⟩
  cusp i h0 h1 := absurd h1 (by omega)
  ne h := one_ne_zero (congrFun h 1)

end ArtinGaloisProofs.e_tw
