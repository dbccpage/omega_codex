import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Steps
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SmallParameterLocalFactorBounds
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF} {m n : ℕ}

theorem q_one_lt (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h0 : x.q ≠ 0 := fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : x.q ≠ 1 := fun h => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem qR_one_lt (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := by exact_mod_cast q_one_lt x

theorem norm_nrm (s : ℂ) (w : x.W) : ‖nrm s w‖ = (x.q : ℝ) ^ ((deg w : ℝ) * s.re) := by
  rw [nrm, Complex.norm_natCast_cpow_of_pos (by linarith [q_one_lt x])]
  simp

theorem nrm_ne (s : ℂ) (w : x.W) : nrm s w ≠ 0 := by
  intro h
  have h1 := norm_nrm s w
  rw [h, norm_zero] at h1
  have := qR_one_lt x
  have : (0 : ℝ) < (x.q : ℝ) ^ ((deg w : ℝ) * s.re) := by positivity
  linarith

theorem deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := rfl

theorem deg_inv (a : x.W) : deg a⁻¹ = -deg a := rfl

theorem deg_zpow (a : x.W) (i : ℤ) : deg (a ^ i) = i * deg a := by
  simp [LF.deg, toAdd_zpow, Prod.pow_snd]

theorem finite_inertia (V : WD x m) : {A | ∃ w : x.W, deg w = 0 ∧ V.ρ w = A}.Finite := by
  have h1 : {w : x.W | V.ρ w = 1} ∈ 𝓝 (1 : x.W) := V.smooth.mem_nhds (map_one V.ρ)
  rw [nhds_subtype, Filter.mem_comap] at h1
  obtain ⟨T, hT, hTs⟩ := h1
  rw [show ((1 : x.W) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) = (1, 1) from rfl, mem_nhds_prod_iff] at hT
  obtain ⟨A, hA, B, hB, hAB⟩ := hT
  obtain ⟨L, hL, hLA⟩ := (krullTopology_mem_nhds_one_iff x.K x.Kb A).1 hA
  have := hL
  let r : x.W → (L →ₐ[x.K] x.Kb) := fun w => w.1.1.toAlgHom.comp L.val
  have key : ∀ w w' : x.W, deg w = 0 → deg w' = 0 → r w = r w' → V.ρ w = V.ρ w' := by
    intro w w' h h' e
    have hfix : (w⁻¹ * w').1.1 ∈ L.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      have e' : w.1.1 z = w'.1.1 z := DFunLike.congr_fun e ⟨z, hz⟩
      show w.1.1⁻¹ (w'.1.1 z) = z
      rw [← e']
      exact w.1.1.symm_apply_apply z
    have h2 : (w⁻¹ * w').1.2 = 1 := by
      have : deg (w⁻¹ * w') = 0 := by rw [deg_mul, deg_inv, h, h']; simp
      exact toAdd_eq_zero.1 this
    have h3 : V.ρ (w⁻¹ * w') = 1 := hTs (hAB ⟨hLA hfix, by rw [h2]; exact mem_of_mem_nhds hB⟩)
    calc V.ρ w = V.ρ w * V.ρ (w⁻¹ * w') := by rw [h3, mul_one]
      _ = V.ρ w' := by rw [← map_mul, mul_inv_cancel_left]
  refine (Set.finite_range fun f : {f : L →ₐ[x.K] x.Kb // ∃ w, deg w = 0 ∧ r w = f} => V.ρ f.2.choose).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨⟨r w, w, hw, rfl⟩, ?_⟩
  have h := (⟨w, hw, rfl⟩ : ∃ w', deg w' = 0 ∧ r w' = r w).choose_spec
  exact key _ _ h.1 hw h.2

theorem exists_comm (V : WD x m) (Φ : x.W) (hΦ : deg Φ = -1) :
    ∃ M : ℕ, 0 < M ∧ ∀ w, V.ρ (Φ ^ M) * V.ρ w = V.ρ w * V.ρ (Φ ^ M) := by
  have := (finite_inertia V).to_subtype
  let H := {A | ∃ w : x.W, deg w = 0 ∧ V.ρ w = A}
  have := Fintype.ofFinite H
  have inv1 : V.ρ Φ⁻¹ * V.ρ Φ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have inv2 : V.ρ Φ * V.ρ Φ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  let f : H → H := fun A => ⟨V.ρ Φ * A.1 * V.ρ Φ⁻¹, by
    obtain ⟨w, hw, e⟩ := A.2
    refine ⟨Φ * w * Φ⁻¹, by rw [deg_mul, deg_mul, deg_inv, hw]; ring, ?_⟩
    rw [map_mul, map_mul, e]⟩
  have hf : Function.Injective f := by
    intro A B h
    have h' := congrArg (fun C : H => V.ρ Φ⁻¹ * C.1 * V.ρ Φ) h
    simp only [f, mul_assoc, inv1, mul_one] at h'
    rw [← mul_assoc, inv1, one_mul, ← mul_assoc, inv1, one_mul] at h'
    exact Subtype.ext h'
  let σ : Equiv.Perm H := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  have hpow : ∀ (i : ℕ) (A : H), ((σ ^ i) A).1 * V.ρ (Φ ^ i) = V.ρ (Φ ^ i) * A.1 := by
    intro i
    induction i with
    | zero => intro A; simp
    | succ i ih =>
      intro A
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ' Φ, map_mul]
      show V.ρ Φ * ((σ ^ i) A).1 * V.ρ Φ⁻¹ * (V.ρ Φ * V.ρ (Φ ^ i)) = _
      rw [mul_assoc _ (V.ρ Φ⁻¹), ← mul_assoc (V.ρ Φ⁻¹), inv1, one_mul, mul_assoc, ih, mul_assoc]
  intro w
  have hw0 : deg (Φ ^ deg w * w) = 0 := by rw [deg_mul, deg_zpow, hΦ]; ring
  have h := hpow (orderOf σ) ⟨_, _, hw0, rfl⟩
  rw [pow_orderOf_eq_one] at h
  simp only [Equiv.Perm.one_apply] at h
  have hc : ∀ i : ℤ, V.ρ (Φ ^ orderOf σ) * V.ρ (Φ ^ i) = V.ρ (Φ ^ i) * V.ρ (Φ ^ orderOf σ) := fun i => by
    rw [← map_mul, ← map_mul, ((Commute.refl Φ).pow_left _).zpow_right i |>.eq]
  have ew : V.ρ w = V.ρ (Φ ^ (-deg w)) * V.ρ (Φ ^ deg w * w) := by
    rw [← map_mul, ← mul_assoc, ← _root_.zpow_add, neg_add_cancel, zpow_zero, one_mul]
  rw [ew, ← mul_assoc, hc, mul_assoc, ← h, mul_assoc]

theorem exists_scalar (V : WD x m) (hV : V.Irr) (Φ : x.W) (hΦ : deg Φ = -1) :
    ∃ M : ℕ, 0 < M ∧ ∃ c : ℂ, V.ρ Φ ^ M = c • (1 : Mat m) := by
  obtain ⟨M, hM, hc⟩ := exists_comm V Φ hΦ
  refine ⟨M, hM, ?_⟩
  have : Nontrivial (Fin m → ℂ) := by
    have : Nonempty (Fin m) := ⟨⟨0, hV.1⟩⟩
    infer_instance
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue (V.ρ (Φ ^ M)).mulVecLin
  obtain ⟨a, ha, ha0⟩ := hc'.exists_hasEigenvector
  refine ⟨c, ?_⟩
  have hst : ∀ w, ∀ b ∈ LinearMap.ker (V.ρ (Φ ^ M) - c • (1 : Mat m)).mulVecLin,
      V.ρ w *ᵥ b ∈ LinearMap.ker (V.ρ (Φ ^ M) - c • (1 : Mat m)).mulVecLin := by
    intro w b hb
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hb ⊢
    rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul]
  rcases hV.2 _ hst with e | e
  · exfalso
    refine ha0 ((Submodule.eq_bot_iff _).1 e a ?_)
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
    simpa using Module.End.mem_eigenspace_iff.1 ha
  · rw [← map_pow, ← sub_eq_zero]
    exact Matrix.mulVec_injective (funext fun v => by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using LinearMap.congr_fun (LinearMap.ker_eq_top.1 e) v)

theorem pow_mulVec_eig {A : Mat m} {μ : ℂ} {a : Fin m → ℂ} (h : A *ᵥ a = μ • a) (M : ℕ) : (A ^ M) *ᵥ a = μ ^ M • a := by
  induction M with
  | zero => simp
  | succ i ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]

theorem norm_eig (V : WD x m) (hV : V.Irr) (Φ : x.W) (hΦ : deg Φ = -1) (hd : ‖(V.ρ Φ).det‖ = 1) (μ : ℂ)
    (a : Fin m → ℂ) (ha : a ≠ 0) (h : V.ρ Φ *ᵥ a = μ • a ∨ (V.ρ Φ)ᵀ *ᵥ a = μ • a) : ‖μ‖ = 1 := by
  obtain ⟨M, hM, c, hc⟩ := exists_scalar V hV Φ hΦ
  have hc1 : ‖c‖ = 1 := by
    have e := congrArg (fun A : Mat m => ‖A.det‖) hc
    simp only [Matrix.det_pow, norm_pow, hd, one_pow, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      norm_mul] at e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) hV.1.ne').1 e.symm
  have e : μ ^ M • a = c • a := by
    rcases h with h | h
    · rw [← pow_mulVec_eig h M, hc, Matrix.smul_mulVec, Matrix.one_mulVec]
    · rw [← pow_mulVec_eig h M, ← Matrix.transpose_pow, hc, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.smul_mulVec, Matrix.one_mulVec]
  have e2 : μ ^ M = c := smul_left_injective ℂ ha e
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) hM.ne').1 (by rw [← norm_pow, e2, hc1])

end ArtinGaloisProofs.SmallParameterLocalFactorBounds
