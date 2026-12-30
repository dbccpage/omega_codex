import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Alternants
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_satake
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph Equiv
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

theorem det_norm_one {k : GL (Fin n) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : ‖k.val.det‖ = 1 := by
  have b : ∀ {g : GL (Fin n) (Fv F v)}, g ∈ IntegralGLSubgroup v (Fin n) → ‖g.val.det‖ ≤ 1 := fun {g} hg => by
    have h1 : IsIntegralMatrix₃ v (1 : Matrix (Fin n) (Fin n) (Fv F v)) := fun i j => by rw [one_apply]; split_ifs <;> simp
    have := minor_le (mem_integralGLSubgroup.1 hg).1 h1 (fun _ => (1 : Fv F v)) id id (B := 1) zero_le_one fun f _ => by simp
    simpa using this
  have e : ‖k.val.det‖ * ‖(k⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, norm_one]
  have b1 := b hk
  have b2 := b (inv_mem hk)
  have : 1 ≤ ‖k.val.det‖ := by nlinarith [norm_nonneg k.val.det, norm_nonneg (k⁻¹).val.det]
  exact le_antisymm b1 this

theorem tμ_val (μ : Fin n → ℤ) : (tμ n v μ).val = diagonal fun i => (unif v ^ μ i).val := by
  simp [tμ, diagonalGL_val]

theorem iwasawaExponent_partialSum_bound {l : Fin n → ℤ} (hl : Antitone l) {h k1 k2 : GL (Fin n) (Fv F v)} (h1 : k1 ∈ IntegralGLSubgroup v (Fin n))
    (h2 : k2 ∈ IntegralGLSubgroup v (Fin n)) (e : h = k1 * tμ n v l * k2) :
    (∀ c : Fin n, ∀ S : Finset (Fin n), S.card = (Ici c).card → ∑ i ∈ Ici c, l i ≤ ∑ i ∈ S, iwasawaExponent₂ h i) ∧
      ∑ i, iwasawaExponent₂ h i = ∑ i, l i := by
  obtain ⟨k', hk', hu, e'⟩ := (iwasawa_GL h).choose_spec.choose_spec
  have hK2 : k2 * k'⁻¹ ∈ IntegralGLSubgroup v (Fin n) := mul_mem h2 (inv_mem hk')
  have M : (iwasawa_GL h).choose.val * diagonal (fun i => (unif v ^ iwasawaExponent₂ h i).val) =
      k1.val * diagonal (fun i => (unif v ^ l i).val) * (k2 * k'⁻¹).val := by
    have : (iwasawa_GL h).choose * tμ n v (iwasawaExponent₂ h) = k1 * tμ n v l * (k2 * k'⁻¹) := by
      rw [← mul_assoc, ← e]; conv_rhs => rw [e']
      show _ = (iwasawa_GL h).choose * tμ n v (iwasawaExponent₂ h) * k' * k'⁻¹
      group
    have := congrArg Units.val this
    simpa only [Units.val_mul, tμ_val] using this
  have q1 := one_lt_residueCard₇ v
  refine ⟨fun c S hS => ?_, ?_⟩
  · have := minor_le (mem_integralGLSubgroup.1 h1).1 (mem_integralGLSubgroup.1 hK2).1 (fun i => (unif v ^ l i).val) (fun x : S => x.1)
      (fun x : S => x.1) (B := qv v ^ (-∑ x ∈ Ici c, l x)) (by positivity) fun f hf => by
        rw [prod_norm_uniformizer_zpow]
        refine zpow_le_zpow_right₀ q1.le (neg_le_neg ?_)
        have eq : Fintype.card (Ici c) = Fintype.card S := by rw [Fintype.card_coe, Fintype.card_coe, hS]
        let eq' := Fintype.equivOfCardEq eq
        have := tail_le hl c (f ∘ eq') (hf.comp eq'.injective)
        rw [sum_coe_sort (Ici c) l] at this
        exact this.trans (le_of_eq (eq'.sum_comp (fun a => l (f a))))
    rw [← M, det_of_isUpperTriangular fun x y h => by
      have h : y.1 < x.1 := h
      rw [submatrix_apply, mul_diagonal, hu _ _ h.le, one_apply_ne h.ne', zero_mul]] at this
    simp only [submatrix_apply, mul_diagonal, hu _ _ le_rfl, one_apply_eq, one_mul] at this
    rw [norm_prod, prod_norm_uniformizer_zpow (μ := fun x : S => iwasawaExponent₂ h x.1), zpow_le_zpow_iff_right₀ q1] at this
    rw [← sum_coe_sort S (iwasawaExponent₂ h)]
    linarith
  · have d := congrArg (fun M => ‖M.det‖) M
    have hU : ((iwasawa_GL h).choose.val).BlockTriangular id := fun x y h => by
      have h' : y < x := h
      rw [hu x y h'.le, one_apply_ne (show x ≠ y from fun e => by subst e; exact lt_irrefl _ h')]
    simp only [det_mul, det_diagonal, norm_mul, norm_prod] at d
    rw [det_norm_one h1, det_norm_one hK2, det_of_isUpperTriangular hU] at d
    simp only [hu _ _ le_rfl, one_apply_eq, prod_const_one, norm_one, one_mul, mul_one, prod_norm_uniformizer_zpow] at d
    exact neg_injective (zpow_right_injective₀ (residueCard_pos₃ v) q1.ne' d)

def rho (N : ℕ) (i : Fin N) : ℤ := (N : ℤ) - 1 - i.val
theorem rho_anti (N : ℕ) : Antitone (rho N) := fun x y h => by
  simp only [rho]; have : x.val ≤ y.val := h; omega
theorem rho_inj (N : ℕ) : Function.Injective (rho N) := fun x y h => by
  simp only [rho] at h; exact Fin.ext (by omega)

theorem kap_eq (a : Fin n → ℤ) (i : Fin n) : kap a i = a (shiftedExponentSort a i) + rho n (shiftedExponentSort a i) - rho n i := rfl

theorem tail_perm (σ : Perm (Fin n)) (c : Fin n) : ∑ i ∈ Ici c, rho n i ≤ ∑ i ∈ Ici c, rho n (σ i) := by
  have := tail_le (rho_anti n) c (fun x => σ x.1) (fun x y e => Subtype.ext (σ.injective e))
  rwa [sum_coe_sort (Ici c) (rho n), sum_coe_sort (Ici c) (fun i => rho n (σ i))] at this

theorem sub_image {a l : Fin n → ℤ}
    (ha : ∀ c : Fin n, ∀ S : Finset (Fin n), S.card = (Ici c).card → ∑ i ∈ Ici c, l i ≤ ∑ i ∈ S, a i)
    (σ : Perm (Fin n)) (c : Fin n) : ∑ i ∈ Ici c, l i ≤ ∑ i ∈ Ici c, a (σ i) := by
  have := ha c ((Ici c).map σ.toEmbedding) (by simp)
  rwa [sum_map] at this

theorem kap_tail {a l : Fin n → ℤ}
    (ha : ∀ c : Fin n, ∀ S : Finset (Fin n), S.card = (Ici c).card → ∑ i ∈ Ici c, l i ≤ ∑ i ∈ S, a i) (c : Fin n) :
    ∑ i ∈ Ici c, l i ≤ ∑ i ∈ Ici c, kap a i := by
  simp only [kap_eq, sum_sub_distrib, sum_add_distrib]
  have := sub_image ha (shiftedExponentSort a) c
  have := tail_perm (shiftedExponentSort a) c
  linarith

theorem kap_sum (a : Fin n → ℤ) : ∑ i, kap a i = ∑ i, a i := by
  simp only [kap_eq, sum_sub_distrib, sum_add_distrib]
  rw [Equiv.sum_comp (shiftedExponentSort a) a, Equiv.sum_comp (shiftedExponentSort a) (rho n)]; ring

theorem dominanceLe_of_tail_sums {μ l : Fin n → ℤ} (hμ : Antitone μ) (hl : Antitone l)
    (T : ∀ c : Fin n, ∑ x ∈ Ici c, l x ≤ ∑ x ∈ Ici c, μ x) (s : ∑ i, μ i = ∑ i, l i) : ArtinGalois.AutomorphicAnalyticInputs.DomLe μ l := by
  refine ⟨hμ, hl, s, fun j => ?_⟩
  by_cases hj : j < n
  · have sp : ∀ f : Fin n → ℤ, ∑ i with i.val < j, f i + ∑ i ∈ Ici (⟨j, hj⟩ : Fin n), f i = ∑ i, f i := fun f => by
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < j) f]
      congr 1; refine sum_congr (by ext i; simp [Fin.le_def]) fun _ _ => rfl
    have := sp μ; have := sp l; have := T ⟨j, hj⟩
    linarith
  · have e : ∀ f : Fin n → ℤ, ∑ i with i.val < j, f i = ∑ i, f i := fun f =>
      sum_congr (by ext i; simp; omega) fun _ _ => rfl
    rw [e, e, s]

theorem dominanceLe_trans {μ κ l : Fin n → ℤ} (h1 : ArtinGalois.AutomorphicAnalyticInputs.DomLe μ κ) (h2 : ArtinGalois.AutomorphicAnalyticInputs.DomLe κ l) :
    ArtinGalois.AutomorphicAnalyticInputs.DomLe μ l :=
  ⟨h1.1, h2.2.1, h1.2.2.1.trans h2.2.2.1, fun j => (h1.2.2.2 j).trans (h2.2.2.2 j)⟩

theorem dominanceLe_refl {l : Fin n → ℤ} (hl : Antitone l) : ArtinGalois.AutomorphicAnalyticInputs.DomLe l l := ⟨hl, hl, rfl, fun _ => le_rfl⟩

theorem kap_eq_self {a l : Fin n → ℤ}
    (ha : ∀ c : Fin n, ∀ S : Finset (Fin n), S.card = (Ici c).card → ∑ i ∈ Ici c, l i ≤ ∑ i ∈ S, a i)
    (hk : kap a = l) : a = l := by
  have ea : ∀ i, a (shiftedExponentSort a i) = l i + rho n i - rho n (shiftedExponentSort a i) := fun i => by
    have := congrFun hk i; rw [kap_eq] at this; omega
  have T : ∀ c : Fin n, ∑ i ∈ Ici c, rho n (shiftedExponentSort a i) = ∑ i ∈ Ici c, rho n i := fun c => by
    have h1 := sub_image ha (shiftedExponentSort a) c
    have h2 := tail_perm (shiftedExponentSort a) c
    simp only [ea, sum_sub_distrib, sum_add_distrib] at h1
    linarith
  have R : ∀ c : Fin n, rho n (shiftedExponentSort a c) = rho n c := fun c => by
    induction c using WellFoundedGT.induction with | _ c ih => ?_
    have := T c
    rw [← Ioi_insert, sum_insert (by simp), sum_insert (by simp), sum_congr rfl fun x hx => ih x (mem_Ioi.1 hx)] at this
    exact add_right_cancel this
  have hσ : ∀ i, shiftedExponentSort a i = i := fun i => rho_inj n (R i)
  funext i
  have := ea i
  rw [hσ i] at this
  omega

end ArtinGaloisProofs.a12_satake
