import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.CoefficientRepresentation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem P1_eq (X : Setup K N) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (hP : X.IsPol P) (g : GL (Fin N) K) (k : Matrix (Fin N) (Fin N) K) (y : X.ι → ℂ) (σ : K →+* ℂ) :
    P σ (if h : σ ∈ X.Φ then Matrix.of fun i j => ((T1 X g)ᵀ *ᵥ y) (⟨σ, h⟩, j, i) else k.map σ) =
      (if σ ∈ X.Φ then (g.val.map σ).det ^ (N : ℤ) else 1) •
        (X.ξ σ (Matrix.GeneralLinearGroup.map σ g) *
          P σ (if h : σ ∈ X.Φ then Matrix.of fun i j => y (⟨σ, h⟩, j, i) else ((g⁻¹).val * k).map σ)) := by
  by_cases h : σ ∈ X.Φ
  · simp only [dif_pos h, if_pos h]
    have hm : (Matrix.of fun i j => ((T1 X g)ᵀ *ᵥ y) (⟨σ, h⟩, j, i)) =
        (Matrix.of fun i j => y (⟨σ, h⟩, j, i)) * ((Matrix.GeneralLinearGroup.map σ g)⁻¹).val := by
      ext i j
      rw [generalLinearGroup_map_inv_val₂]
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
      rw [T1_col]
      exact Finset.sum_congr rfl fun f _ => mul_comm _ _
    rw [hm, pol_M1 X P hP σ h]
    rfl
  · simp only [dif_neg h, if_neg h, one_smul]
    rw [Matrix.map_mul, ← generalLinearGroup_map_inv_val₂, pol_M2 X P hP σ h, ← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one,
      Matrix.one_mul]

theorem P2_eq (X : Setup K N) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (hP : X.IsPol P) (g : GL (Fin N) K) (k : Matrix (Fin N) (Fin N) K) (y : X.ι → ℂ) (σ : K →+* ℂ) :
    P σ (if h : σ ∈ X.Φ then Matrix.of fun i j => ((T2 X g)ᵀ *ᵥ y) (⟨σ, h⟩, j, i) else k.map σ) =
      (if σ ∈ X.Φ then (g.val.map σ).det ^ (-(N : ℤ)) else 1) •
        (P σ (if h : σ ∈ X.Φ then Matrix.of fun i j => y (⟨σ, h⟩, j, i) else (k * g.val).map σ) *
          X.ξ σ (Matrix.GeneralLinearGroup.map σ g)⁻¹) := by
  by_cases h : σ ∈ X.Φ
  · simp only [dif_pos h, if_pos h]
    have hm : (Matrix.of fun i j => ((T2 X g)ᵀ *ᵥ y) (⟨σ, h⟩, j, i)) =
        (Matrix.GeneralLinearGroup.map σ g).val * (Matrix.of fun i j => y (⟨σ, h⟩, j, i)) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
      rw [T2_col]
      rfl
    rw [hm, pol_M3 X P hP σ h]
    rfl
  · simp only [dif_neg h, if_neg h, one_smul]
    rw [Matrix.map_mul, show g.val.map σ = (Matrix.GeneralLinearGroup.map σ g).val from rfl, isPol_apply_mul_right_of_notMem X P hP σ h,
      Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]

theorem frac_rel1 (X : Setup K N) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (hP : X.IsPol P) (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (g : GL (Fin N) K) (a u0 : FiniteAdelicGeneralLinear₂ K N)
    (hu : u0 ∈ X.U) (a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (l y : X.ι → ℂ) :
    X.frac P φ (iK K N g * a * u0) a' v' v l ((T1 X g)ᵀ *ᵥ y) =
      (∏ σ, if σ ∈ X.Φ then (g.val.map σ).det ^ (N : ℤ) else 1) *
        X.frac P φ a a' ((X.ρ false g)ᵀ *ᵥ v') v (T1 X g *ᵥ l) y := by
  let e : Matrix (Fin N) (Fin N) K ≃ Matrix (Fin N) (Fin N) K :=
    { toFun := fun k => (g⁻¹).val * k
      invFun := fun k => g.val * k
      left_inv := fun k => by simp [← Matrix.mul_assoc]
      right_inv := fun k => by simp [← Matrix.mul_assoc] }
  unfold Setup.frac
  refine finsum_cond_equiv e _ _ _ _ _ (fun k => ?_) (fun k hk => ?_)
  · constructor
    · intro hk i
      have hl : l = emb X k := funext hk
      rw [hl, T1_emb]
      rfl
    · intro hk
      have h1 : T1 X g *ᵥ l = T1 X g *ᵥ emb X k := by rw [T1_emb]; exact funext hk
      have hl := mulVec_inj _ (T1_unit X g) _ _ h1
      intro i
      rw [hl]
      rfl
  · simp only [e, Equiv.coe_fn_mk]
    have hφ1 : φ (((iK K N g * a * u0)⁻¹).val * k.map (algebraMap K (FiniteAdeles₈ K)) * a'.val) =
        φ ((a⁻¹).val * ((g⁻¹).val * k).map (algebraMap K (FiniteAdeles₈ K)) * a'.val) := by
      have : ((iK K N g * a * u0)⁻¹).val * k.map (algebraMap K (FiniteAdeles₈ K)) * a'.val =
          (u0⁻¹).val * ((a⁻¹).val * ((g⁻¹).val * k).map (algebraMap K (FiniteAdeles₈ K)) * a'.val) := by
        rw [Matrix.map_mul]
        simp only [_root_.mul_inv_rev, Units.val_mul, ← map_inv, Matrix.mul_assoc]
        rfl
      rw [this]
      exact (hφ.2.2 _ (X.U.inv_mem hu) _).2
    have hten : (Matrix.of fun s t : X.δ => ∏ σ, P σ (if h : σ ∈ X.Φ then
          Matrix.of fun i j => ((T1 X g)ᵀ *ᵥ y) (⟨σ, h⟩, j, i) else k.map σ) (s σ) (t σ)) =
        (∏ σ, if σ ∈ X.Φ then (g.val.map σ).det ^ (N : ℤ) else 1) • (X.ρ false g * Matrix.of fun s t : X.δ =>
          ∏ σ, P σ (if h : σ ∈ X.Φ then Matrix.of fun i j => y (⟨σ, h⟩, j, i) else ((g⁻¹).val * k).map σ)
            (s σ) (t σ)) := by
      change tens (fun σ => P σ (if h : σ ∈ X.Φ then
          Matrix.of fun i j => ((T1 X g)ᵀ *ᵥ y) (⟨σ, h⟩, j, i) else k.map σ)) = _
      simp only [P1_eq X P hP g k y]
      rw [tens_smul, tens_mul, rho_false]
      rfl
    show _ = _ * (φ ((a⁻¹).val * ((g⁻¹).val * k).map (algebraMap K (FiniteAdeles₈ K)) * a'.val) * _)
    rw [hφ1, hten, dot_eq1]
    ring

theorem frac_rel2 (X : Setup K N) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (hP : X.IsPol P) (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (g : GL (Fin N) K) (a u0 : FiniteAdelicGeneralLinear₂ K N)
    (hu : u0 ∈ X.U) (a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (l y : X.ι → ℂ) :
    X.frac P φ a' (iK K N g * a * u0) v' v l ((T2 X g)ᵀ *ᵥ y) =
      (∏ σ, if σ ∈ X.Φ then (g.val.map σ).det ^ (-(N : ℤ)) else 1) *
        X.frac P φ a' a v' ((X.ρ true g)ᵀ *ᵥ v) (T2 X g *ᵥ l) y := by
  let e : Matrix (Fin N) (Fin N) K ≃ Matrix (Fin N) (Fin N) K :=
    { toFun := fun k => k * g.val
      invFun := fun k => k * (g⁻¹).val
      left_inv := fun k => by simp [Matrix.mul_assoc]
      right_inv := fun k => by simp [Matrix.mul_assoc] }
  unfold Setup.frac
  refine finsum_cond_equiv e _ _ _ _ _ (fun k => ?_) (fun k hk => ?_)
  · constructor
    · intro hk i
      have hl : l = emb X k := funext hk
      rw [hl, T2_emb]
      rfl
    · intro hk
      have h1 : T2 X g *ᵥ l = T2 X g *ᵥ emb X k := by rw [T2_emb]; exact funext hk
      have hl := mulVec_inj _ (T2_unit X g) _ _ h1
      intro i
      rw [hl]
      rfl
  · simp only [e, Equiv.coe_fn_mk]
    have hφ1 : φ ((a'⁻¹).val * k.map (algebraMap K (FiniteAdeles₈ K)) * (iK K N g * a * u0).val) =
        φ ((a'⁻¹).val * (k * g.val).map (algebraMap K (FiniteAdeles₈ K)) * a.val) := by
      have : (a'⁻¹).val * k.map (algebraMap K (FiniteAdeles₈ K)) * (iK K N g * a * u0).val =
          ((a'⁻¹).val * (k * g.val).map (algebraMap K (FiniteAdeles₈ K)) * a.val) * u0.val := by
        rw [Matrix.map_mul]
        simp only [Units.val_mul, Matrix.mul_assoc]
        rfl
      rw [this]
      exact (hφ.2.2 _ hu _).1
    have hten : (Matrix.of fun s t : X.δ => ∏ σ, P σ (if h : σ ∈ X.Φ then
          Matrix.of fun i j => ((T2 X g)ᵀ *ᵥ y) (⟨σ, h⟩, j, i) else k.map σ) (s σ) (t σ)) =
        (∏ σ, if σ ∈ X.Φ then (g.val.map σ).det ^ (-(N : ℤ)) else 1) • ((Matrix.of fun s t : X.δ =>
          ∏ σ, P σ (if h : σ ∈ X.Φ then Matrix.of fun i j => y (⟨σ, h⟩, j, i) else (k * g.val).map σ)
            (s σ) (t σ)) * (X.ρ true g)ᵀ) := by
      change tens (fun σ => P σ (if h : σ ∈ X.Φ then
          Matrix.of fun i j => ((T2 X g)ᵀ *ᵥ y) (⟨σ, h⟩, j, i) else k.map σ)) = _
      simp only [P2_eq X P hP g k y]
      rw [tens_smul, tens_mul, rho_true]
      rfl
    show _ = _ * (φ ((a'⁻¹).val * (k * g.val).map (algebraMap K (FiniteAdeles₈ K)) * a.val) * _)
    rw [hφ1, hten, dot_eq2]
    ring

theorem const1 (X : Setup K N) (g : GL (Fin N) K) :
    (∏ σ, if σ ∈ X.Φ then (g.val.map σ).det ^ (N : ℤ) else 1) * (T1 X g).det = 1 := by
  rw [det_T1, Finset.prod_ite_mem, Finset.univ_inter,
    ← Finset.prod_coe_sort X.Φ (fun σ => (g.val.map σ).det ^ (N : ℤ)), ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun σ _ => ?_
  rw [det_map_inv, zpow_natCast, ← mul_pow, mul_inv_cancel₀ (det_map_ne _ g), one_pow]

theorem const2 (X : Setup K N) (g : GL (Fin N) K) :
    (∏ σ, if σ ∈ X.Φ then (g.val.map σ).det ^ (-(N : ℤ)) else 1) * (T2 X g).det = 1 := by
  rw [det_T2, Finset.prod_ite_mem, Finset.univ_inter,
    ← Finset.prod_coe_sort X.Φ (fun σ => (g.val.map σ).det ^ (-(N : ℤ))), ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun σ _ => ?_
  rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (det_map_ne _ g))]

theorem prismEquivariant_holds : PrismEquivariant := by
  intro _ _ _ _ K _ _ N X b P φ hP hφ h g a u hu a' v' v l _ _
  constructor
  · rw [prR_congruence_eq_det_mul X b (X.frac P φ (iK K N g * a * u) a' v' v) (X.frac P φ a a' ((X.ρ false g)ᵀ *ᵥ v') v) h
      (T1 X g) (T1_unit X g) _ (fun l y => frac_rel1 X P hP φ hφ g a u hu a' v' v l y) l
      (l.map (Prod.map (X.act g) id)) (fun z => homG_map_act_left X g l z), const1, one_mul]
  · rw [prR_congruence_eq_det_mul X b (X.frac P φ a' (iK K N g * a * u) v' v) (X.frac P φ a' a v' ((X.ρ true g)ᵀ *ᵥ v)) h
      (T2 X g) (T2_unit X g) _ (fun l y => frac_rel2 X P hP φ hφ g a u hu a' v' v l y) l
      (l.map (Prod.map id (X.act g))) (fun z => homG_map_act_right X g l z), const2, one_mul]

end ArtinGaloisProofs.z6cyc2
