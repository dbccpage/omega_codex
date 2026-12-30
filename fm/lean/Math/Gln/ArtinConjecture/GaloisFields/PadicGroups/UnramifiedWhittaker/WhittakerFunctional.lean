import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedWhittaker.IntegralDiagonal
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.WhittakerFunctionalNonvanishing
open SymplecticTransfer AdelicSymplecticBasics

variable {x : LocalCorrespondence.LF} {n : ℕ}

def IsWhittakerFunctional (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (Λ : σ.V →ₗ[ℂ] ℂ) : Prop :=
  ∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
    Λ (σ.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b

theorem finish (ψ : AddChar x.K Circle) (σ : LocalCorrespondence.Irr x n) (t : x.G n) (a : σ.V)
    (hK : ∀ u : x.G n, (∀ i j, ‖u.val i j‖ ≤ 1) → (∀ i j, ‖(u⁻¹ : x.G n).val i j‖ ≤ 1) → σ.π u a = a)
    (Λ : σ.V →ₗ[ℂ] ℂ) (hΛ : IsWhittakerFunctional σ ψ Λ) (h0 : Λ (σ.π t a) ≠ 0) :
    ∃ W, W ∈ σ.Wh ψ ∧ (∀ (g u : x.G n), (∀ i j, ‖u.val i j‖ ≤ 1) →
      (∀ i j, ‖(u⁻¹ : x.G n).val i j‖ ≤ 1) → W (g * u) = W g) ∧ W t = 1 := by
  refine ⟨fun g => (Λ (σ.π t a))⁻¹ * Λ (σ.π g a), ⟨(Λ (σ.π t a))⁻¹ • Λ, a, fun u h1 h2 b => ?_, ?_⟩,
    fun g u h1 h2 => ?_, inv_mul_cancel₀ h0⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, hΛ u h1 h2 b]
    ring
  · funext g
    simp
  · simp only [map_mul, Module.End.mul_apply, hK u h1 h2]

theorem main_zero (ψ : AddChar x.K Circle) (σ : LocalCorrespondence.Irr x 1) (t : x.G 1) (a : σ.V) (ha : a ≠ 0) :
    ∃ Λ : σ.V →ₗ[ℂ] ℂ, IsWhittakerFunctional σ ψ Λ ∧ Λ (σ.π t a) ≠ 0 := by
  have hta : σ.π t a ≠ 0 := by
    intro e
    apply ha
    have := congrArg (σ.π t⁻¹) e
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_zero] at this
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Module.Dual ℂ σ.V, Λ (σ.π t a) ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hta ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hh)
  refine ⟨Λ, fun u _ hu b => ?_, hΛ⟩
  have e : u = 1 := Units.ext (by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hu 0]
    rfl)
  subst e
  simp

theorem main_pos (ψ : AddChar x.K Circle) (hc : Continuous ψ) (hne : ψ ≠ 1) (m : ℕ) (hm : 1 ≤ m)
    (σ : LocalCorrespondence.Irr x (m + 1)) (t : x.G (m + 1)) (gen : σ.Generic) (a : σ.V) (ha : a ≠ 0)
    (hK : ∀ u : x.G (m + 1), (∀ i j, ‖u.val i j‖ ≤ 1) → (∀ i j, ‖(u⁻¹ : x.G (m + 1)).val i j‖ ≤ 1) → σ.π u a = a)
    (hd : t.val.IsDiag)
    (hcond : ∀ i j : Fin (m + 1), j.val = i.val + 1 →
      (∀ y : x.K, ‖y‖ ≤ 1 → ψ (t.val i i * (t.val j j)⁻¹ * y) = 1) ∧
      ∃ y : x.K, ‖y‖ ≤ (x.q : ℝ) ∧ ψ (t.val i i * (t.val j j)⁻¹ * y) ≠ 1) :
    ∃ Λ : σ.V →ₗ[ℂ] ℂ, IsWhittakerFunctional σ ψ Λ ∧ Λ (σ.π t a) ≠ 0 := by
  obtain ⟨W0, ⟨Λ, b, hΛ, rfl⟩, hW0⟩ := gen ψ hc hne
  have hΛ0 : Λ ≠ 0 := by
    rintro rfl
    exact hW0 (by funext g; simp)
  refine ⟨Λ, hΛ, ?_⟩
  obtain ⟨T, rfl, -⟩ := t_eq t hd
  have hT : ∀ i, (dg T).val i i = (T i).val := fun i => by rw [diagonalGL_val, diagonal_apply_eq]
  simp only [hT] at hcond
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  let c0u : x.Kˣ := T i0 * (T i1)⁻¹
  let c0 : x.K := c0u.val
  have hc0 : c0 = (T i0).val * ((T i1).val)⁻¹ := by
    simp only [c0, c0u, Units.val_mul, Units.val_inv_eq_inv_val]
  let D : Fin (m + 1) → x.Kˣ := fun i => T i0 * c0u⁻¹ ^ (i : ℕ)
  have hD : ∀ i j : Fin (m + 1), j.val = i.val + 1 → (D i).val * ((D j)⁻¹).val = c0 := by
    intro i j h
    have h0 := (T i0).ne_zero
    have h1 := (T i1).ne_zero
    simp only [D, c0, c0u, h, pow_succ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    field_simp
  have hcn : ∀ i j : Fin (m + 1), j.val = i.val + 1 → ‖(T i).val‖ * ‖(T j).val‖⁻¹ = ‖c0‖ := by
    intro i j h
    have hA := hcond i j h
    have hB := hcond i0 i1 rfl
    have n1 : (T i).val * ((T j).val)⁻¹ ≠ 0 := mul_ne_zero (T i).ne_zero (inv_ne_zero (T j).ne_zero)
    have n0 : (T i0).val * ((T i1).val)⁻¹ ≠ 0 := mul_ne_zero (T i0).ne_zero (inv_ne_zero (T i1).ne_zero)
    rw [hc0, ← norm_inv, ← norm_mul]
    exact le_antisymm (cond_le ψ n1 hA.1 hB.2) (cond_le ψ n0 hB.1 hA.2)
  have hC : ‖c0‖ ≠ 0 := by
    rw [hc0]
    exact norm_ne_zero_iff.2 (mul_ne_zero (T i0).ne_zero (inv_ne_zero (T i1).ne_zero))
  have hnorm : ∀ k (hk : k < m + 1), ‖(T ⟨k, hk⟩).val‖ = ‖(T i0).val‖ * ‖c0‖⁻¹ ^ k := by
    intro k
    induction k with
    | zero => intro hk; simp [i0]
    | succ k ih =>
      intro hk
      have h1 := hcn ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
      rw [ih (by omega)] at h1
      have hX : ‖(T ⟨k + 1, hk⟩).val‖ ≠ 0 := norm_ne_zero_iff.2 (T _).ne_zero
      have h2 := (mul_inv_eq_iff_eq_mul₀ hX).1 h1
      rw [pow_succ, ← mul_assoc]
      exact (eq_mul_inv_iff_mul_eq₀ hC).2 (by rw [h2, mul_comm])
  have hs : ∀ i, ‖((T⁻¹ * D) i).val‖ = 1 := by
    intro i
    have e := hnorm i.val i.isLt
    simp only [Fin.eta] at e
    simp only [D, Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      norm_mul, norm_inv, norm_pow, e]
    have : ‖(T i0).val‖ * ‖c0‖⁻¹ ^ (i : ℕ) ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.2 (T i0).ne_zero) (pow_ne_zero _ (inv_ne_zero hC))
    exact inv_mul_cancel₀ this
  have hsK := norm_diagonal_entries_le_one (T⁻¹ * D) hs
  have hsa : σ.π (dg (T⁻¹ * D)) a = a := hK _ hsK.1 hsK.2
  have hUn : Unram x.v (ψ.compAddMonoidHom (AddMonoidHom.mulLeft c0)) := by
    refine ⟨fun y hy => ?_, ?_⟩
    · show ψ (c0 * y) = 1
      rw [hc0]
      exact (hcond i0 i1 rfl).1 y hy
    · obtain ⟨y, hy, hne⟩ := (hcond i0 i1 rfl).2
      refine ⟨y, hy, ?_⟩
      show ψ (c0 * y) ≠ 1
      rw [hc0]
      exact hne
  have hKf : ∀ k ∈ IntegralGLSubgroup x.v (Fin (m + 1)), rt k (fT σ Λ (dg D) a) = fT σ Λ (dg D) a := fun k hk => by
    rw [rt_fT_eq_fT_action]
    congr 1
    exact integralGL_le_stabilizer σ a hK hk
  have key := LocalHarmonicAnalysis.GelfandKazhdan.sphOneGL x.v (m + 1) _ hUn (LinearMap.range (fT σ Λ (dg D))) (irrAdm σ Λ hΛ0 _)
    (isWhittakerSpace_range_diagonalTranslate σ ψ Λ hΛ D c0 hD) (fT σ Λ (dg D) a) ⟨a, rfl⟩ (ne_of_ne σ Λ hΛ0 _ a ha) hKf
  have e : dg D = dg T * dg (T⁻¹ * D) := by
    rw [diagonalGL_mul₂, ← mul_assoc, diagonalGL_inv₃, mul_inv_cancel, one_mul]
  rw [fT_apply_eq_functional_translate, mul_one, e, map_mul, Module.End.mul_apply, hsa] at key
  exact key

end ArtinGaloisProofs.WhittakerFunctionalNonvanishing
