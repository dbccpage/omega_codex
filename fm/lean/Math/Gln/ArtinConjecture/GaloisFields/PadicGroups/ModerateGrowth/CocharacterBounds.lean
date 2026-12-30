import Gln.ArtinConjecture.GaloisFields.PadicGroups.ModerateGrowth.CocharacterSize
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
noncomputable section
namespace ArtinGaloisProofs.WhittakerGrowthBound
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}

theorem uop_add_of_antitone {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) (Fv F v)) V}
    (hs : Smooth π) {m : ℕ} (hm : 0 < m) {μ ν : Fin n → ℤ} (h : Antitone μ) (h' : Antitone ν) :
    (glD v (Fin n)).Uop hs m (μ + ν) = (glD v _).Uop hs m μ * (glD v _).Uop hs m ν :=
  (glD v _).Uop_add hs hm trivial trivial (κ := fun a => -(a.val : ℤ)) trivial
    (fun p hp a b e => hp a b (by
      have : a < b ∨ b ≤ a := lt_or_ge _ _
      have e : ν b < ν a := by simpa using e
      have : a < b := this.resolve_right fun x => (h' x).not_gt e
      simpa using this))
    fun p hp a b e => ((glD v _).U_le _ hp) a b (by
      have : b < a := lt_of_not_ge fun x => (h x).not_gt e
      simpa using this)

theorem glD_t_eq_cocharacter (ν : Fin n → ℤ) : (glD v (Fin n)).t ν = tμ n v ν := by
  have h := (glD v (Fin n)).φ_t (μ := ν) trivial
  exact h.trans (Units.ext rfl)

theorem unitriangular_of_mem_radical {ν : Fin n → ℤ} (hν : Antitone ν) {u : GL (Fin n) (Fv F v)}
    (hu : u ∈ unipotentRadicalGL ν (Fv F v)) : UniT u :=
  fun i j h => mem_unipotentRadicalGL.1 hu i j (hν h)

theorem core {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) (Fv F v)) V)
    (hs : Smooth π) (ha : Admis π) (hn : 0 < n) {m : ℕ} (hm : 0 < m) (L : V →ₗ[ℂ] ℂ)
    (hL : ∀ u ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, UniT u → ∀ ξ, L (π u ξ) = L ξ) (y : V)
    (hy : y ∈ fx π (PrincipalCongruenceSubgroupGL v (Fin n) m)) :
    ∃ C M : ℝ, 0 ≤ C ∧ 1 ≤ M ∧ ∀ ν, Antitone ν → ‖L (π (tμ n v ν) y)‖ ≤ C * M ^ hh hn ν := by
  have : FiniteDimensional ℂ (fx π ((glD v (Fin n)).J m)) := (((glD v (Fin n)).adm_iff).1 ha).2 m hm
  have hy' : y ∈ fx π ((glD v (Fin n)).J m) := hy
  obtain ⟨C, M, C0, M1, H⟩ := fd_bound hn ((glD v (Fin n)).Uop hs m) ((glD v (Fin n)).Uop_zero hs)
    (fun μ ν h h' => uop_add_of_antitone hs hm h h') (L ∘ₗ (fx π ((glD v (Fin n)).J m)).subtype) ⟨y, hy'⟩
  refine ⟨C, M, C0, M1, fun ν hν => ?_⟩
  have e : L (π (tμ n v ν) y) = L (((glD v (Fin n)).Uop hs m ν) ⟨y, hy'⟩).1 := by
    have hsub := (glD v (Fin n)).Uop_sub hs hm (ν := ν) (μ := ν) trivial trivial le_rfl ⟨y, hy'⟩
    have hker : cv π ((glD v (Fin n)).U ν ⊓ (glD v (Fin n)).J m) ≤ LinearMap.ker L := coinvariantsKer_le₂ fun u hu ξ => by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hL u hu.2 (unitriangular_of_mem_radical hν hu.1) ξ
    have := hker hsub
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, glD_t_eq_cocharacter] at this
    exact this.symm
  rw [e]; exact H ν hν

theorem ent_le {k g k' : GL (Fin n) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (hk' : k' ∈ IntegralGLSubgroup v (Fin n)) {R : ℝ}
    (R0 : 0 ≤ R) (hg : ∀ i j, ‖g.val i j‖ ≤ R) (i j : Fin n) : ‖(k * g * k').val i j‖ ≤ R := by
  have hk1 := (mem_integralGLSubgroup.1 hk).1
  have hk2 := (mem_integralGLSubgroup.1 hk').1
  have h1 : ∀ i l, ‖(k * g).val i l‖ ≤ R := fun i l => by
    rw [Units.val_mul, Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg R0 fun p _ => by
      rw [norm_mul]
      calc ‖k.val i p‖ * ‖g.val p l‖ ≤ 1 * R := mul_le_mul (hk1 i p) (hg p l) (norm_nonneg _) zero_le_one
        _ = R := one_mul R
  rw [Units.val_mul, Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg R0 fun l _ => by
    rw [norm_mul]
    calc ‖(k * g).val i l‖ * ‖k'.val l j‖ ≤ R * 1 := mul_le_mul (h1 i l) (hk2 l j) (norm_nonneg _) R0
      _ = R := mul_one R

theorem tμ_diag (ν : Fin n → ℤ) (i : Fin n) : ‖(tμ n v ν).val i i‖ = qv v ^ (-ν i) := by
  show ‖(diagonal fun i => (unif v ^ ν i).val) i i‖ = _
  rw [diagonal_apply_eq, norm_unif_zpow]

theorem tμ_inv' (ν : Fin n → ℤ) : (tμ n v ν)⁻¹ = tμ n v (-ν) :=
  (eq_inv_of_mul_eq_one_left (by
    rw [← tμ_add (v := v), neg_add_cancel]; exact Units.ext (by simp [tμ, dg]))).symm

theorem perm_conj (s : Equiv.Perm (Fin n)) (ν : Fin n → ℤ) :
    (permGL (Fv F v) s)⁻¹ * (tμ n v ν * permGL (Fv F v) s) = tμ n v (ν ∘ s) :=
  Units.ext <| Matrix.ext fun i j => by
    rw [permGL_inv_mul, mul_permGL]
    show (diagonal fun i => (unif v ^ ν i).val) (s i) (s j) =
      (diagonal fun i => (unif v ^ (ν ∘ s) i).val) i j
    by_cases h : i = j
    · subst h; simp
    · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (s.injective.ne h)]

theorem nu_le {ν : Fin n → ℤ} {R : ℝ} (h1 : ∀ i, ‖(tμ n v ν).val i i‖ ≤ R)
    (h2 : ∀ i, ‖((tμ n v ν)⁻¹).val i i‖ ≤ R) (i : Fin n) : qv v ^ (ν i).natAbs ≤ R := by
  refine pow_natAbs_le_of_zpow_le ?_ ?_
  · have := h1 i; rwa [tμ_diag] at this
  · have := h2 i; rw [tμ_inv', tμ_diag] at this; simpa using this

end ArtinGaloisProofs.WhittakerGrowthBound
