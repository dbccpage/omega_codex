import Mathlib
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.HeckeComplexPlaceExponents
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8B_hecke
variable {F : Type} [Field F] [NumberField F]

abbrev unitMatrixFinOne : Matrix (Fin 1) (Fin 1) ℂ := Matrix.single 0 0 1
abbrev ii1 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.single 0 0 Complex.I

theorem gam_split (X : Matrix (Fin 1) (Fin 1) ℂ) (t : ℝ) :
    gam X t = gam unitMatrixFinOne (t * (X 0 0).re) * gam ii1 (t * (X 0 0).im) := by
  apply Units.ext
  rw [Units.val_mul, exp_one, exp_one, exp_one]
  ext a b; fin_cases a; fin_cases b
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
    ← Complex.exp_add]
  congr 1
  simp only [unitMatrixFinOne, ii1, Matrix.single_apply_same, mul_one]
  push_cast
  rw [mul_assoc, ← mul_add, Complex.re_add_im]

theorem unit00 (k : GL (Fin 1) ℂ) : k.val 0 0 ≠ 0 := by
  have := (Matrix.isUnit_iff_isUnit_det _).1 k.isUnit
  rw [Matrix.det_fin_one] at this
  exact this.ne_zero

theorem k_split (k : GL (Fin 1) ℂ) :
    k = gam unitMatrixFinOne (Real.log ‖k.val 0 0‖) * gam ii1 (Complex.arg (k.val 0 0)) := by
  have h0 := unit00 k
  apply Units.ext
  rw [Units.val_mul, exp_one, exp_one]
  ext a b; fin_cases a; fin_cases b
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
  simp only [Fin.zero_eta, Fin.isValue, Matrix.single_apply_same, mul_one]
  rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h0), Complex.norm_mul_exp_arg_mul_I]

theorem complexCharacter_eq_exp_arg (kk : ℤ) {z : ℂ} (hz : z ≠ 0) :
    AutomorphicRepresentationsGL.chC (2 * kk) 0 z = Complex.exp (2 * kk * (Complex.arg z * Complex.I)) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have e : z / ‖z‖ = Complex.exp (Complex.arg z * Complex.I) := by
    rw [div_eq_iff hn, mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
  simp only [AutomorphicRepresentationsGL.chC, e, mul_zero, Complex.cpow_zero, mul_one]
  rw [← Complex.exp_int_mul]; push_cast; ring_nf

theorem conj_val (kk : ℤ) {z : ℂ} (hz : z ≠ 0) :
    (z / (starRingEnd ℂ) z) ^ kk = Complex.exp (2 * kk * (Complex.arg z * Complex.I)) := by
  have hz' := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have e : z / (starRingEnd ℂ) z = Complex.exp (2 * (Complex.arg z * Complex.I)) := by
    conv_lhs => rw [← hz']
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [mul_div_mul_left _ _ hn, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; ring
  rw [e, ← Complex.exp_int_mul]; ring_nf

theorem smooth_conj (kk : ℤ) : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun x : Fin 1 → Fin 1 → ℂ => (x 0 0 / (starRingEnd ℂ) (x 0 0)) ^ kk) {x | (Matrix.of x).det ≠ 0} := by
  intro x hx
  have h0 : x 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hx
  have h1 : (starRingEnd ℂ) (x 0 0) ≠ 0 := by simpa using h0
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => (starRingEnd ℂ) z) := Complex.conjCLE.contDiff
  have he : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin 1 → Fin 1 → ℂ => x 0 0) := by fun_prop
  apply ContDiffAt.contDiffWithinAt
  have hy : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin 1 → Fin 1 → ℂ => x 0 0 / (starRingEnd ℂ) (x 0 0)) x := by
    simp only [div_eq_mul_inv]
    exact he.contDiffAt.mul ((hc.contDiffAt.comp x he.contDiffAt).inv h1)
  rcases kk with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact hy.pow n
  · simp only [zpow_negSucc]
    exact (hy.pow (n + 1)).inv (pow_ne_zero _ (div_ne_zero h0 h1))

section
variable {c : (RamanujanSelberg.Ad F)ˣ →* ℂ} {j : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1} {kk : ℤ}

theorem Hc_val (h1s : ∀ t : ℝ, fX c j unitMatrixFinOne t = 1)
    (hIs : ∀ t : ℝ, fX c j ii1 t = Complex.exp (Complex.I * (2 * kk) * t)) (g : GL (Fin 1) ℂ) :
    c (GeneralLinearGroup.det (j g)) = Complex.exp (2 * kk * (Complex.arg (g.val 0 0) * Complex.I)) := by
  conv_lhs => rw [k_split g]
  rw [map_mul, map_mul, map_mul]
  have a := h1s (Real.log ‖g.val 0 0‖)
  have b := hIs (Complex.arg (g.val 0 0))
  simp only [fX] at a b
  rw [a, b, one_mul]; congr 1; ring

theorem Hc_gam (h1s : ∀ t : ℝ, fX c j unitMatrixFinOne t = 1)
    (hIs : ∀ t : ℝ, fX c j ii1 t = Complex.exp (Complex.I * (2 * kk) * t)) (X : Matrix (Fin 1) (Fin 1) ℂ) (t : ℝ) :
    c (GeneralLinearGroup.det (j (gam X t))) = Complex.exp (Complex.I * (2 * kk) * (X 0 0).im * t) := by
  rw [gam_split, map_mul, map_mul, map_mul]
  have a := h1s (t * (X 0 0).re)
  have b := hIs (t * (X 0 0).im)
  simp only [fX] at a b
  rw [a, b, one_mul]; congr 1; push_cast; ring

theorem hc_mem (h1s : ∀ t : ℝ, fX c j unitMatrixFinOne t = 1)
    (hIs : ∀ t : ℝ, fX c j ii1 t = Complex.exp (Complex.I * (2 * kk) * t)) :
    (fun g => c (GeneralLinearGroup.det (j g))) ∈ AutomorphicRepresentationsGL.principalSeriesKFinite (fun _ : Fin 1 => AutomorphicRepresentationsGL.chC (2 * kk) 0) := by
  refine ⟨⟨fun x => (x 0 0 / (starRingEnd ℂ) (x 0 0)) ^ kk, smooth_conj kk, fun g => ?_⟩, ?_, fun b g _ => ?_⟩
  · simp only
    rw [Hc_val h1s hIs, conj_val kk (unit00 g)]
  · refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {fun g => c (GeneralLinearGroup.det (j g))}) ?_
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, _, rfl⟩
    have e : SymplecticTransfer.rt k (fun g => c (GeneralLinearGroup.det (j g))) =
        c (GeneralLinearGroup.det (j k)) • fun g => c (GeneralLinearGroup.det (j g)) :=
      funext fun g => by simp [SymplecticTransfer.rt, mul_comm]
    show SymplecticTransfer.rt k (fun g => c (GeneralLinearGroup.det (j g))) ∈ _
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · simp [AutomorphicRepresentationsGL.rhoB]
    rw [Hc_val h1s hIs b, complexCharacter_eq_exp_arg kk (unit00 b)]
    exact Or.inl rfl
end

theorem complexParameter_of_character {φ : RamanujanSelberg.G F 1 → ℂ} {c : (RamanujanSelberg.Ad F)ˣ →* ℂ} (hφc : ∀ g, φ g = φ 1 * c (GeneralLinearGroup.det g))
    (hS : ArtinGalois.Aut.Sph φ) (hcusp : RamanujanSelberg.IsCuspForm φ) (j : GL (Fin 1) ℂ →* RamanujanSelberg.G F 1) (kk : ℤ)
    (h1s : ∀ t : ℝ, fX c j unitMatrixFinOne t = 1)
    (hIs : ∀ t : ℝ, fX c j ii1 t = Complex.exp (Complex.I * (2 * kk) * t)) :
    AutomorphicRepresentationsGL.HasComplexParameter j (ArtinGalois.Aut.SatakeSpan φ) {(2 * kk, 0)} := by
  refine ⟨fun _ => (2 * kk, 0), fun _ _ _ => le_rfl, by simp, ?_⟩
  have hP : ∀ f ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun _ : Fin 1 => AutomorphicRepresentationsGL.chC (2 * kk) 0), ∀ g,
      f g = c (GeneralLinearGroup.det (j g)) * f 1 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      intro g
      have := hf.2.2 g 1 (fun a b h => absurd h (by simp [Subsingleton.elim a b]))
      simp [AutomorphicRepresentationsGL.rhoB] at this
      rw [this, Hc_val h1s hIs g, complexCharacter_eq_exp_arg kk (unit00 g)]
    | zero => simp
    | add f g _ _ hf hg => intro x; simp [hf x, hg x]; ring
    | smul a f _ hf => intro x; simp [hf x]; ring
  let T : (GL (Fin 1) ℂ → ℂ) →ₗ[ℂ] (RamanujanSelberg.G F 1 → ℂ) :=
    { toFun := fun f x => f 1 * φ x
      map_add' := fun f g => funext fun x => by simp [add_mul]
      map_smul' := fun a f => funext fun x => by simp [mul_assoc] }
  have hmem : φ ∈ ArtinGalois.Aut.SatakeSpan φ := Submodule.subset_span ⟨hS, hcusp, Filter.Eventually.of_forall fun _ _ h => h⟩
  refine ⟨T, fun f hf => ⟨?_, fun k _ => ?_, fun X g => ?_⟩, _,
    Submodule.subset_span (hc_mem h1s hIs), ?_⟩
  · show (fun x => f 1 * φ x) ∈ ArtinGalois.Aut.SatakeSpan φ
    exact Submodule.smul_mem _ (f 1) hmem
  · funext x
    show f (1 * k) * φ x = f 1 * φ (x * j k)
    rw [one_mul, hP f hf k, phi_mul hφc]; ring
  · set α : ℂ := Complex.I * (2 * kk) * (X 0 0).im
    have he : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (α * s)) (Complex.exp (α * t) * α) t := fun t =>
      (((hasDerivAt_id (t : ℂ)).const_mul α).cexp.comp_ofReal).congr_deriv (by simp)
    have e1 : (fun t : ℝ => T f (g * j (AutomorphicRepresentationsGL.matrixExpGL X t))) = fun t : ℝ => f 1 * φ g * Complex.exp (α * t) := by
      funext t
      show f 1 * φ (g * j (gam X t)) = _
      rw [phi_mul hφc, Hc_gam h1s hIs]; simp only [α]; ring_nf
    have e2 : AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f 1 = α * f 1 := by
      unfold AutomorphicRepresentationsGL.lieDerivativeAlong
      have : (fun t : ℝ => f (1 * (MonoidHom.id _) (AutomorphicRepresentationsGL.matrixExpGL X t))) = fun t : ℝ => Complex.exp (α * t) * f 1 := by
        funext t
        show f (1 * gam X t) = _
        rw [one_mul, hP f hf, Hc_gam h1s hIs]
      rw [this, deriv_mul_const_field, (he 0).deriv]; simp
    show HasDerivAt _ (AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f 1 * φ g) 0
    rw [e1, e2]
    exact ((he 0).const_mul (f 1 * φ g)).congr_deriv (by simp; ring)
  · intro h
    apply hcusp.ne
    funext x
    have := congrFun h x
    simpa [T] using this

end ArtinGaloisProofs.F8B_hecke
