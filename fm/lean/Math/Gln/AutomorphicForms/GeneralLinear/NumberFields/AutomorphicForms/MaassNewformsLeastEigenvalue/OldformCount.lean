import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Lemmas

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least.SphericalNewform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂ GeneralLinearForms.ClassicalForms
open GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.SphericalVectors (FxK)

variable {n e : ℕ} {L : List CharacterEntry} {s : GL (Fin n) ℝ → ℂ}

theorem fixedByCompact_iff_rotationInvariant {H : Type} [Group H] {j : GL (Fin n) ℝ →* H} {φ} : FxK j φ ↔ IsSpecialOrthogonalInvariant j φ := by simp [FxK, IsSpecialOrthogonalInvariant, IsUnitaryGL, dd]

theorem smul_mem_principalSeries (h : s ∈ NormalisedPrincipalSeries L) (c : ℂ) : c • s ∈ NormalisedPrincipalSeries L := by simpa [sub_smul] using (s_JacquetFunctionals_St_k1d ℝ n L _ _ h h).1 (c - 1)

theorem centre (h : s ∈ NormalisedPrincipalSeries L) (l : L.length = n) {t : ℝˣ} (t0 : 0 < t.val) (g) : s (g * blockScalarDiagonal n t) = (t.val : ℂ) ^ ((L : Multiset CharacterEntry).map Prod.snd).sum * s g := by
  have t1 : (t.val : ℂ) ≠ 0 := by simp
  have : ∑ i : Fin n, (((n : ℂ) - 1) / 2 - i.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range fun i => ((n : ℂ) - 1) / 2 - i, Finset.sum_sub_distrib, sub_eq_zero]
    clear * -
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ (fun i : ℕ => (i : ℂ)), ← ih (s := 0)]; simp; ring
  rw [show g * blockScalarDiagonal n t = 1 * dg (fun _ => t) * g from Units.ext (by ext; simp [blockScalarDiagonal, dg, mul_comm]), h.2 _ _ _ (by simp [Uni, one_apply]), Complex.cpow_def_of_ne_zero t1,
    ← Complex.ofReal_log t0.le]
  simp only [ArchimedeanWhittaker.ch, mp, md, cc, dd, Module.finrank_self, pow_one, Real.norm_of_nonneg t0.le, RCLike.re_to_real, RCLike.im_to_real, Complex.ofReal_zero, zero_mul, add_zero, div_self t1,
    _root_.one_zpow, one_mul, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_mul, this, Complex.exp_zero, mul_one]
  subst l
  simp [mul_comm]

theorem sph_rot (h : Sph L e s) (u : ∀ s' : GL (Fin n) ℝ → ℂ, Sph L e s' → s' = s) {o : GL (Fin n) ℝ} (ho : IsUnitaryGL o) (g) : s (g * o) = ((o.val.det : ℝ) : ℂ) ^ e * s g := by
  have d : ((o.val.det : ℝ) : ℂ) ^ e ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 o.det_ne_zero)
  have := u _ ⟨smul_mem_principalSeries ((s_JacquetFunctionals_St_k1d ℝ n L _ _ h.1 h.1).2.2.2.2 o) (((o.val.det : ℝ) : ℂ) ^ e)⁻¹, fun x hx => by
    rw [Pi.smul_apply, h.2 _ ((s_JacquetFunctionals_St_k2 ℝ n).2.1 _ _ hx ho).2.2]; simp only [Units.val_mul, det_mul, Complex.ofReal_mul, mul_pow, smul_eq_mul]; field_simp⟩
  rw [← congrFun this g, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ d]

theorem sph_line (h : Sph L e s) (u : ∀ s' : GL (Fin n) ℝ → ℂ, Sph L e s' → s' = s) {f} (hf : f ∈ NormalisedPrincipalSeries L) (x : FxK (MonoidHom.id _) f) : f = f 1 • s := by
  have := (s_SphericalVectors_St_spS n L _ ((s_JacquetFunctionals_St_k1d ℝ n L _ _ h.1 hf).1 (-f 1)) fun o a b g => by
    simpa [sph_rot h u a, b (by simp [dd])] using x o a b g).1 (by simp [h.2 1 (by simp [IsUnitaryGL])])
  rwa [_root_.neg_smul, neg_add_eq_zero, eq_comm] at this

theorem dn_pow {p : ℕ} (hp : p.Prime) (m j : ℕ) : dn (m + 1) (p ^ j) = (m + j).choose m := by
  induction m generalizing j with
  | zero => simp [dn, hp.ne_zero]
  | succ m ih =>
    induction j with
    | zero => simp only [HeckeSeriesBound.dn_zero, add_zero, Nat.choose_self]
    | succ j ih' => rw [HeckeSeriesBound.dn_succ _ _ _ hp, ih, ih', ← add_assoc (m + 1), Nat.choose_succ_succ', add_right_comm m 1 j, add_assoc]

theorem newforms_count_idl_eq_dn (m : ℕ) {N : ℕ} (h : N ≠ 0) : Newforms.count m (idealOfNat N) = dn (m + 1) N := by
  rw [dn, ArithmeticFunction.isMultiplicative_zeta.pow.multiplicative_factorization _ h]
  refine Finset.prod_bij (fun v _ => (pl.symm v : ℕ)) (fun v a => by simpa [idealOfNat] using a) (fun _ _ _ _ a => pl.symm.injective (Subtype.ext a))
    (fun p a => ⟨pl ⟨p, Nat.prime_of_mem_primeFactors a⟩, Finsupp.mem_support_iff.2 ((idl_pl_eq_factorization N _).trans_ne (Finsupp.mem_support_iff.1 a)),
      congrArg Subtype.val (pl.symm_apply_apply _)⟩) fun v _ => (dn_pow (pl.symm v).2 _ _).symm

theorem idealOfNat_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : idealOfNat (a * b) = idealOfNat a + idealOfNat b := by ext; simp [idealOfNat, Nat.factorization_mul ha hb]
theorem dvd_of_idl_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : idealOfNat a ≤ idealOfNat b) : a ∣ b :=
  (Nat.factorization_prime_le_iff_dvd ha hb).1 fun p x => (idl_pl_eq_factorization a ⟨p, x⟩).ge.trans ((h _).trans (idl_pl_eq_factorization b ⟨p, x⟩).le)

end GeneralLinearForms.Least.SphericalNewform
