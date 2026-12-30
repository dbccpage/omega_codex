import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.CentralCharacterValues
noncomputable section
namespace ArtinSoluble.X.d9
open Matrix NumberField.InfinitePlace.Completion ArtinGalois.Fam.F8B_hk2
open AutomorphicRepresentationsGL (chC principalSeriesKFinite matrixExpGL lieDerivativeAlong rhoB)
namespace CenPar
open Complex
variable {n : ℕ}

def lin (x : ℂ) : ℤ × ℂ →+ ℂ := .mk' (fun a => a.1 * (x - x.re) + x.re * (2 * a.2)) fun _ _ => by simp; ring

theorem complexCharacter_exp (k u x) : chC k u (cexp x) = cexp (lin x (k, u)) := by
  rw [chC, norm_exp, cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_ne_zero _)), ← ofReal_log (Real.exp_nonneg _), Real.log_exp, ofReal_exp,
    ← Complex.exp_sub, ← exp_int_mul, ← Complex.exp_add]; rfl

theorem complexCharacter_mul (k u x y) : chC k u (x * y) = chC k u x * chC k u y := by
  simp only [chC, norm_mul, ofReal_mul, mul_div_mul_comm, mul_zpow, mul_cpow_ofReal_nonneg (norm_nonneg x) (norm_nonneg y)]; ring

theorem d_exp (c : ℂ) (s : ℝ) : HasDerivAt (fun t : ℝ => cexp (t * c)) (cexp (s * c) * c) s :=
  (hasDerivAt_mul_const (x := (s : ℂ)) c).cexp.comp_ofReal

theorem hasDerivAt_complexCharacter (k u x y) : HasDerivAt (fun t : ℝ => chC k u (cexp (t * x)) * y) (lin x (k, u) * y) 0 := by
  have : ∀ t : ℝ, lin (t * x) (k, u) = t * lin x (k, u) := fun t => by simp [lin]; ring
  simpa [complexCharacter_exp, this] using (d_exp (lin x (k, u)) 0).mul_const y

theorem contDiffAt_complexCharacter (k u) {z : ℂ} (h : z ≠ 0) {N} : ContDiffAt ℝ N (chC k u) z := by
  have r : ContDiff ℝ N fun x : ℂ => (x.re : ℂ) := (ofRealCLM.comp reCLM).contDiff
  have a : ContDiff ℝ N (lin · (k, u)) := (contDiff_const.mul (contDiff_id.sub r)).add (r.mul contDiff_const)
  have l : ContDiffAt ℂ N (fun y => log (y / z) + log z) z := ((contDiffAt_log (by simp [h])).comp z (contDiffAt_id.div_const z)).add contDiffAt_const
  refine (a.cexp.comp_contDiffAt z (l.restrict_scalars ℝ)).congr_of_eventuallyEq ((eventually_ne_nhds h).mono fun y n => ?_)
  simp [← complexCharacter_exp, Complex.exp_add, exp_log, h, n]

theorem scalar_val_eq_diagonal {A : Type} [CommRing A] (z : Aˣ) : (RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) A).val = diagonal fun _ => z.1 := by simp [RamanujanSelberg.blockScalarDiagonal]

theorem scalar_comm₃ {A : Type} [CommRing A] (z : Aˣ) (g : GL (Fin n) A) : g * RamanujanSelberg.blockScalarDiagonal n z = RamanujanSelberg.blockScalarDiagonal n z * g := by
  ext i j; simp [scalar_val_eq_diagonal, mul_comm]

theorem exp_scalar_diagonal (x : ℂ) (t : ℝ) : matrixExpGL (diagonal fun _ : Fin n => x) t = RamanujanSelberg.blockScalarDiagonal n (.mk0 (cexp (t * x)) (exp_ne_zero _)) := Units.ext (by
  rw [scalar_val_eq_diagonal, matrixExpGL, IsUnit.unit_spec, ← diagonal_smul, exp_diagonal, Pi.exp_def, ← exp_eq_exp_ℂ]; rfl)

theorem central {a : Fin n → ℤ × ℂ} {f} (h : f ∈ Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2)) (g) (z : ℂˣ) :
    f (g * RamanujanSelberg.blockScalarDiagonal n z) = chC (∑ i, a i).1 (∑ i, a i).2 z * f g := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => simp only [Pi.add_apply, a, b, mul_add]
  | smul _ _ _ a => simp only [Pi.smul_apply, a, mul_smul_comm]
  | mem f h =>
    have r : ∀ (m : ℕ) (c : ℂ), ∑ i : Fin m, (c - (i : ℕ)) = m * (c - (m - 1) / 2) := fun m c => by
      induction m with
      | zero => simp
      | succ m ih => simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, ih, Fin.val_last]; push_cast; ring
    rw [scalar_comm₃, h.2.2 _ _ (by rw [scalar_val_eq_diagonal]; exact blockTriangular_diagonal _)]
    simp only [scalar_val_eq_diagonal, diagonal_apply_eq, Finset.prod_mul_distrib, cpow_def_of_ne_zero (ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.ne_zero)),
      ← Complex.exp_sum, ← Finset.mul_sum, rhoB, r, sub_self, mul_zero, Complex.exp_zero, mul_one]
    rw [← exp_log z.ne_zero]
    simp only [complexCharacter_exp, Prod.mk.eta, map_sum, Complex.exp_sum]

theorem eq_sum {H : Type} [Group H] {j : GL (Fin n) ℂ →* H} {V P} (h : AutomorphicRepresentationsGL.HasComplexParameter j V P) {z : ℂˣ} {c : ℂ}
    (e : ∀ ψ ∈ V, ∀ g, ψ (g * j (RamanujanSelberg.blockScalarDiagonal n z)) = c * ψ g) : c = chC P.sum.1 P.sum.2 z := by
  obtain ⟨a, -, rfl, T, hT, f, m, ne⟩ := h
  obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨x, rfl⟩ : ∃ x, Units.mk0 _ (exp_ne_zero x) = z := ⟨_, Units.ext (exp_log z.ne_zero)⟩
  have l : lieDerivativeAlong (.id _) (diagonal fun _ => x) f = lin x (∑ i, a i) • f := funext fun g => by
    simp only [lieDerivativeAlong, MonoidHom.id_apply, exp_scalar_diagonal, central m]; exact (hasDerivAt_complexCharacter ..).deriv
  have d := (hT f m).2.2 (diagonal fun _ => x)
  rw [l, map_smul] at d
  rw [Units.val_mk0, complexCharacter_exp]
  change c = cexp (lin x (∑ i, a i))
  generalize lin x (∑ i, a i) = κ at d
  have k : ∀ s : ℝ, HasDerivAt (fun t : ℝ => cexp (t * -κ) * T f (g * j (matrixExpGL (diagonal fun _ => x) t))) 0 s := fun s => by
    have o : ∀ t, matrixExpGL (diagonal fun _ : Fin n => x) s * matrixExpGL (diagonal fun _ => x) (t - s) = matrixExpGL (diagonal fun _ => x) t := fun t =>
      Units.ext (by simp [exp_scalar_diagonal, scalar_val_eq_diagonal, ← Complex.exp_add, sub_mul])
    have d := d (g * j (matrixExpGL (diagonal fun _ => x) s))
    rw [← sub_self s] at d
    have d := d.comp_sub_const s s
    simp only [mul_assoc, ← map_mul, o] at d
    exact ((d_exp (-κ) s).mul d).congr_deriv (by simp; ring)
  have := is_const_of_deriv_eq_zero (fun s => (k s).differentiableAt) (fun s => (k s).deriv) 1 0
  rw [show matrixExpGL (diagonal fun _ : Fin n => x) 0 = 1 from Units.ext (by simp [matrixExpGL])] at this
  simp only [exp_scalar_diagonal, ofReal_one, ofReal_zero, one_mul, zero_mul, Complex.exp_zero, map_one, mul_one, e _ (hT f m).1, Complex.exp_neg] at this
  exact mul_right_cancel₀ ne ((inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)).1 this)

theorem rank_one {H : Type} [Group H] {j : GL (Fin 1) ℂ →* H} {V : Submodule ℂ (H → ℂ)} {k u ψ} (m : ψ ∈ V) (ne : ψ ≠ 0)
    (e : ∀ g (z : ℂˣ), ψ (g * j (RamanujanSelberg.blockScalarDiagonal 1 z)) = chC k u z * ψ g) : AutomorphicRepresentationsGL.HasComplexParameter j V {(k, u)} := by
  refine ⟨fun _ => (k, u), antitone_const, rfl, (LinearMap.proj 1 : (GL (Fin 1) ℂ → ℂ) →ₗ[ℂ] ℂ).smulRight ψ, fun f h => ?_, fun g => chC k u (g.val 0 0),
    Submodule.subset_span ⟨⟨fun x => chC k u (x 0 0), fun x h => ?_, fun _ => rfl⟩, ?_, fun b g _ => ?_⟩, by simpa [chC]⟩
  · have c : ∀ z : ℂˣ, f (RamanujanSelberg.blockScalarDiagonal 1 z) = chC k u z * f 1 := by simpa using central (a := fun _ => (k, u)) h 1
    refine ⟨V.smul_mem _ m, fun x _ => funext fun g => ?_, fun X g => ?_⟩
    · obtain ⟨z, rfl⟩ : ∃ z, RamanujanSelberg.blockScalarDiagonal 1 z = x := ⟨GeneralLinearGroup.det x, by ext i j; simp [scalar_val_eq_diagonal, Fin.eq_zero i, Fin.eq_zero j]⟩
      change f (1 * _) * ψ g = f 1 * ψ (g * _)
      rw [one_mul, c, e]; ring
    · obtain ⟨x, rfl⟩ : ∃ x, (diagonal fun _ => x) = X := ⟨X 0 0, by ext i j; simp [Fin.eq_zero i, Fin.eq_zero j]⟩
      simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, lieDerivativeAlong, MonoidHom.id_apply, one_mul, exp_scalar_diagonal, c, e,
        Units.val_mk0, (hasDerivAt_complexCharacter k u x _).deriv]
      exact ((hasDerivAt_complexCharacter k u x _).const_mul _).congr_deriv (by ring)
  · exact ((contDiffAt_complexCharacter k u (z := x 0 0) (by simpa using h)).comp x (contDiff_apply_apply ℝ ℂ (0 : Fin 1) (0 : Fin 1)).contDiffAt).contDiffWithinAt
  · refine Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ fun g : GL (Fin 1) ℂ => chC k u (g.val 0 0)) (Submodule.span_le.2 ?_)
    rintro _ ⟨x, -, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨chC k u (x.val 0 0), funext fun g => ?_⟩
    change _ = chC k u ((g * x).val 0 0)
    simp [Matrix.mul_apply, complexCharacter_mul, mul_comm]
  · simp [Matrix.mul_apply, complexCharacter_mul, rhoB]

end CenPar

theorem CenParC_holds : CenParC := fun K _ _ n φ c _ _ e w hw P h z => CenPar.eq_sum h fun ψ m g => by
  rw [← e ψ m, ← CenPar.scalar_comm₃]
  refine congrArg (fun x => ψ (g * x)) ?_
  first | exact ArtinGaloisProofs.F8B_hk2.emb_dia _ z | exact (ArtinGaloisProofs.F8B_hk2.emb_dia _ z).symm

theorem complexParameter_rank_one : HeckeCharComplexParameter := fun K _ _ c w hw k u h e =>
  CenPar.rank_one (ψ := toG c) (Submodule.subset_span ⟨ArtinGaloisProofs.F8B_hk2.spherical_characterForm h, ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm h, .of_forall fun _ _ => id⟩)
    (ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm h).ne fun g z => by rw [ArtinGaloisProofs.F8B_hk2.characterForm_mul, mul_comm, ← e]; rfl

end ArtinSoluble.X.d9
