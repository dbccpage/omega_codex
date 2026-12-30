import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Trace
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K}

theorem exists_conj_companion_of_charpoly_dvd (A : Matrix (Fin k) (Fin k) K) (h : ∀ p, aeval A p = 0 → A.charpoly ∣ p) :
    ∃ C : GL (Fin k) K, A * C.val = C.val * Matrix.of fun i j : Fin k => (Polynomial.X ^ (j.1 + 1) %ₘ A.charpoly).coeff i := by
  obtain ⟨v, hv⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator K[X] (Module.AEval' (Matrix.toLinAlgEquiv' A))
  obtain ⟨v, rfl⟩ := (Module.AEval'.of (Matrix.toLinAlgEquiv' A)).surjective v
  have e : ∀ (p : K[X]) w, p • Module.AEval'.of (Matrix.toLinAlgEquiv' A) w = 0 ↔ aeval A p *ᵥ w = 0 := fun p w => by
    rw [Module.AEval'.of, ← Module.AEval.of_aeval_smul, LinearEquiv.map_eq_zero_iff, aeval_algHom_apply]
    rfl
  have h1 : ∀ p, aeval A p *ᵥ v = 0 → A.charpoly ∣ p := fun p hp => h p (by
    have : p ∈ Module.annihilator K[X] (Module.AEval' (Matrix.toLinAlgEquiv' A)) := by
      rw [← hv]; exact (e p v).2 hp
    exact Matrix.toLin'.map_eq_zero_iff.1 (LinearMap.ext fun w => (e p w).1 (Module.mem_annihilator.1 this _)))
  have h2 : ∀ p : K[X], p.degree < k → (Matrix.of fun i j : Fin k => (A ^ j.1 *ᵥ v) i) *ᵥ (fun j => p.coeff j) = aeval A p *ᵥ v := by
    intro p hp
    rw [aeval_def, eval₂_eq_sum, ← sum_fin _ (by simp) hp, Matrix.sum_mulVec]
    ext i
    rw [Finset.sum_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Algebra.smul_def, Matrix.smul_mulVec]; exact mul_comm _ _
  have hd : A.charpoly.degree = k := by rw [charpoly_degree_eq_dim, Fintype.card_fin]
  obtain ⟨C, hC⟩ : IsUnit (Matrix.of fun i j : Fin k => (A ^ j.1 *ᵥ v) i) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := (degreeLTEquiv K k).surjective a
    have hp := mem_degreeLT.1 p.2
    have : p = 0 := Subtype.ext (eq_zero_of_dvd_of_degree_lt (h1 _ ((h2 _ hp).symm.trans ha)) (hd ▸ hp))
    rw [this, map_zero]
  refine ⟨C, ?_⟩
  rw [hC]
  ext i j
  have := congrFun (h2 _ (hd ▸ degree_modByMonic_lt (Polynomial.X ^ (j.1 + 1)) A.charpoly_monic)) i
  rw [← Matrix.pow_eq_aeval_mod_charpoly, pow_succ' A, ← mulVec_mulVec] at this
  exact this.symm

theorem exists_map_eq_of_map_twist_eq (hX : X.IsValidConstantExtension) {p : X.L[X]} (h : p.map (X.θ : X.L →+* X.L) = p) : ∃ Q : K[X], Q.map (algebraMap K X.L) = p :=
  (mem_lifts p).1 ((lifts_iff_coeff_lifts p).2 fun n => mem_range_of_frobenius_fixed₂ hX _ (by
    have := congrArg (coeff · n) h
    simpa using this))

theorem charpoly_dvd_of_aeval_eq_zero (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {A δ : G X k} (h : tg X A = δ⁻¹ * A * δ) {Q : K[X]} (hQ : Irreducible Q)
    (e : Q.map (algebraMap K X.L) = A.val.charpoly) (p) (hp : aeval A.val p = 0) : A.val.charpoly ∣ p := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine dvd_trans ?_ (minpoly.dvd _ _ hp)
  have hm := minpoly.monic (Matrix.isIntegral A.val)
  have h1 : aeval A.val ((minpoly X.L A.val).map (X.θ : X.L →+* X.L)) = 0 := by
    have h2 := map_aeval_eq_aeval_map (φ := (X.θ : X.L →+* X.L)) (ψ := MatrixTwistHom X (k := k)) (by
      ext c i j
      simp [Matrix.algebraMap_matrix_apply, apply_ite X.θ]) (minpoly X.L A.val) A.val
    have h3 : MatrixTwistHom X A.val = (δ⁻¹).val * A.val * δ.val := congrArg Units.val h
    have h4 : ∀ p : X.L[X], aeval ((δ⁻¹).val * A.val * δ.val) p = (δ⁻¹).val * aeval A.val p * δ.val := fun p => by
      simp only [aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, Units.conj_pow', mul_smul_comm, smul_mul_assoc]
    rw [minpoly.aeval, map_zero, h3, h4] at h2
    exact (Units.mul_right_eq_zero _).1 ((Units.mul_left_eq_zero _).1 h2.symm)
  obtain ⟨m, hm'⟩ := exists_map_eq_of_map_twist_eq hX (eq_of_monic_of_dvd_of_natDegree_le hm (hm.map _) (minpoly.dvd _ _ h1) natDegree_map_le)
  have h5 : m ∣ Q := by rw [← map_dvd_map' (algebraMap K X.L), hm', e]; exact minpoly_dvd_charpoly _
  rw [← hm', ← e]
  refine Polynomial.map_dvd _ ((hQ.dvd_iff.1 h5).resolve_left fun hu => minpoly.not_isUnit X.L A.val ?_).dvd
  rw [← hm']; exact hu.map (mapRingHom _)

theorem exists_matrixBaseChangeHom_eq_of_fixed (hX : X.IsValidConstantExtension) {y : Matrix (Fin k) (Fin k) X.L} (h : MatrixTwistHom X y = y) : ∃ z, MatrixBaseChangeHom X z = y := by
  choose z hz using fun a b => mem_range_of_frobenius_fixed₂ hX (y a b) (congrFun (congrFun h a) b)
  exact ⟨z, Matrix.ext hz⟩

theorem exists_baseChange_eq_of_twist_fixed (hX : X.IsValidConstantExtension) {g : G X k} (h : tg X g = g) : ∃ γ, io X γ = g := by
  obtain ⟨y, hy⟩ := exists_matrixBaseChangeHom_eq_of_fixed hX (y := g.val) (congrArg Units.val h)
  obtain ⟨z, hz⟩ := exists_matrixBaseChangeHom_eq_of_fixed hX (y := (g⁻¹).val) (congrArg Units.val ((map_inv (tg X) g).trans (by rw [h])))
  exact ⟨⟨y, z, matrixBaseChangeHom_injective (X := X) (by rw [map_mul, hy, hz, Units.mul_inv, map_one]),
    matrixBaseChangeHom_injective (X := X) (by rw [map_mul, hy, hz, Units.inv_mul, map_one])⟩, Units.ext hy⟩

theorem matrixTwistHom_iterate_degree (hX : X.IsValidConstantExtension) (y : Matrix (Fin k) (Fin k) X.L) : (MatrixTwistHom X)^[X.n] y = y := by
  have : ∀ n : ℕ, ∀ a b, ((MatrixTwistHom X)^[n] y) a b = (X.θ ^ n) (y a b) := fun n a b => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', pow_succ', AlgEquiv.mul_apply, ← ih]; rfl
  ext a b
  rw [this, frobenius_pow_degree_eq_one hX]; rfl

theorem val_iterate_twist (g : G X k) (n : ℕ) : ((tg X)^[n] g).val = (MatrixTwistHom X)^[n] g.val := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

theorem norm_twistedConj (hX : X.IsValidConstantExtension) (g δ : G X k) : TwistedNorm₃ X (g⁻¹ * δ * tg X g) = g⁻¹ * TwistedNorm₃ X δ * g := by
  rw [TwistedNorm₃, twistedNorm_twistedConj₂, show (tg X)^[X.n] g = g from Units.ext (by rw [val_iterate_twist, matrixTwistHom_iterate_degree hX])]; rfl

theorem tg_nm_tg (δ : G X k) (n : ℕ) : tg X (nm (tg X) n δ) = nm (tg X) n (tg X δ) := by
  induction n with
  | zero => simp [nm]
  | succ n ih => rw [twistedNorm_succ, twistedNorm_succ, map_mul, ih, ← Function.iterate_succ_apply' (tg X)]; rfl

theorem tg_Nm_eq_conj (hX : X.IsValidConstantExtension) (δ : G X k) : tg X (TwistedNorm₃ X δ) = δ⁻¹ * TwistedNorm₃ X δ * δ := by
  rw [← norm_twistedConj hX, inv_mul_cancel, one_mul]; exact tg_nm_tg δ _

theorem tg_io (γ : GL (Fin k) K) : tg X (io X γ) = io X γ := Units.ext (matrixTwistHom_matrixBaseChangeHom _)

theorem commute_of_commute_irreducible_charpoly (hk : 1 ≤ k) {γ : Matrix (Fin k) (Fin k) K} (hγ : Irreducible γ.charpoly) {y z}
    (hy : Commute (MatrixBaseChangeHom X γ) y) (hz : Commute (MatrixBaseChangeHom X γ) z) : Commute y z := by
  obtain ⟨Q, hQ⟩ := (isUnit_cyclic_matrix_of_irreducible_charpoly _ hγ ⟨0, hk⟩).exists_right_inv
  rw [eq_sum_smul_pow_of_commute_cyclic (MatrixBaseChangeHom X γ) (MatrixBaseChangeHom X Q) y ⟨0, hk⟩ (by
    rw [← map_one (MatrixBaseChangeHom X), ← hQ, map_mul]
    congr 1
    ext i j
    show (MatrixBaseChangeHom X γ ^ j.1) i _ = _
    rw [← map_pow]; rfl) hy]
  exact Commute.sum_left _ _ _ fun j _ => (hz.pow_left _).smul_left _

theorem isUnit_of_commute_of_irreducible_charpoly (hk : 1 ≤ k) {γ : Matrix (Fin k) (Fin k) K} (hγ : Irreducible γ.charpoly) {y}
    (hy : Commute γ y) (h0 : y ≠ 0) : IsUnit y := by
  obtain ⟨Q, hQ⟩ := (isUnit_cyclic_matrix_of_irreducible_charpoly _ hγ ⟨0, hk⟩).exists_right_inv
  obtain ⟨p, rfl⟩ : y ∈ (aeval γ : K[X] →ₐ[K] _).range := by
    rw [eq_sum_smul_pow_of_commute_cyclic γ Q y ⟨0, hk⟩ hQ hy]
    exact sum_mem fun j _ => Subalgebra.smul_mem _ (pow_mem ((AlgHom.mem_range _).2 ⟨Polynomial.X, aeval_X _⟩) _) _
  obtain ⟨u, v, e⟩ := (hγ.coprime_iff_not_dvd (n := p)).2 (by
    rintro ⟨r, rfl⟩
    exact h0 (by simp [aeval_self_charpoly]))
  have := congrArg (aeval γ) e
  rw [map_add, map_mul, map_mul, aeval_self_charpoly, mul_zero, zero_add, map_one] at this
  exact IsUnit.of_mul_eq_one_right _ this
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
