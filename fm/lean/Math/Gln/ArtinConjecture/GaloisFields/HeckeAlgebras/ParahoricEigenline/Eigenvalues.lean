import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.Indices
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero x.v.ne_bot⟩)

theorem mk_transfer {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hu : RamanujanSelberg.Unif x.v ϖ)
    (F1 : Set.InjOn (fun v => (Submodule.Quotient.mk v : Jac σ i)) (InvertiblePartEigenspace σ i c ϖ χ))
    {f : σ.V → σ.V} {g : Jac σ i → Jac σ i} (hM : ∀ v ∈ InvertiblePartEigenspace σ i c ϖ χ, f v ∈ InvertiblePartEigenspace σ i c ϖ χ)
    (hQ : ∀ v ∈ InvertiblePartEigenspace σ i c ϖ χ, (Submodule.Quotient.mk (f v) : Jac σ i) = g (Submodule.Quotient.mk v)) (r : ℂ)
    {v : σ.V} (hv : v ∈ InvertiblePartEigenspace σ i c ϖ χ) : GEv f r v ↔ GEv g r (Submodule.Quotient.mk v : Jac σ i) :=
  genEigenvector_transfer (JacquetKernel σ i).mkQ (InvertibleEigenSubmodule σ i c ϖ χ hu)
    (fun w hw e => F1 hw (InvertibleEigenSubmodule σ i c ϖ χ hu).zero_mem (by simpa using e)) hM hQ r hv

theorem J1 {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c)
    (F1 : Set.InjOn (fun v => (Submodule.Quotient.mk v : Jac σ i)) (InvertiblePartEigenspace σ i c ϖ χ))
    (F3 : ∀ l v, Pos i ϖ l → (Submodule.Quotient.mk (star σ i l v) : Jac σ i) = (idx i l : ℂ) • Submodule.Quotient.mk (σ.π l v))
    {v : σ.V} (hv : v ∈ InvertiblePartEigenspace σ i c ϖ χ) {p : Fin n → Prop} (hp : IsBlockPositivePredicate i p) (r : ℂ) :
    GEv (hkJ σ i χ (dg ϖ p)) ((idx i (dg ϖ p) : ℂ) * r) v ↔
      GEv (LeviHeckeOnJacquet σ i χ hχ.1 p) r (Submodule.Quotient.mk v : Jac σ i) := by
  rw [show hkJ σ i χ (dg ϖ p) = ⇑(LeviHeckeOnRepresentation σ i χ hχ.1 p) from funext (heckeOperator_eq_leviHeckeOnRepresentation hχ.1 hp),
    mk_transfer hχ.1 F1 (fun w hw => HJ_mem_invertiblePartEigenspace hχ hc hp hw) (fun w _ => mk_leviHeckeOnRepresentation hχ.1 hp F3 w) _ hv]
  exact genEigenvector_smul _ (Nat.cast_ne_zero.2 (unipotentIndex_uniformizerDiagonal_ne_zero hχ.1 hp)) _ _

theorem J2 {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ)
    (hc : 1 ≤ c) (F1 : Set.InjOn (fun v => (Submodule.Quotient.mk v : Jac σ i)) (InvertiblePartEigenspace σ i c ϖ χ))
    (F3 : ∀ l v, Pos i ϖ l → (Submodule.Quotient.mk (star σ i l v) : Jac σ i) = (idx i l : ℂ) • Submodule.Quotient.mk (σ.π l v))
    {v : σ.V} (hv : v ∈ InvertiblePartEigenspace σ i c ϖ χ) (r : ℂ) :
    (GEv (centralBlockOperator σ i ϖ) ((idx i (dg (n := n) ϖ (pz i)) : ℂ) * r) v ↔
      GEv (piJ σ i (dg ϖ (pz i))) r (Submodule.Quotient.mk v : Jac σ i)) ∧
    (GEv (centralBlockOperator σ i ϖ) ((idx i (dg (n := n) ϖ (pz i)) : ℂ) * r) v ↔
      GEv (LeviHeckeOnJacquet σ i χ hχ.1 (pz i)) r (Submodule.Quotient.mk v : Jac σ i)) := by
  refine ⟨?_, ?_⟩
  · rw [zOp_eq hχ.1, mk_transfer hχ.1 F1 (fun w hw => centralHeckeEndomorphism_mem_invertiblePart hχ hc hw) (fun w _ => mk_centralHeckeEndomorphism hχ.1 F3 w) _ hv]
    exact genEigenvector_smul _ (Nat.cast_ne_zero.2 (unipotentIndex_uniformizerDiagonal_ne_zero hχ.1 (isBlockPositivePredicate_central i))) _ _
  · rw [← J1 hχ hc F1 F3 hv (isBlockPositivePredicate_central i)]
    refine genEigenvector_transfer LinearMap.id (InvertibleEigenSubmodule σ i c ϖ χ hχ.1) (fun w _ e => e) ?_ ?_ _ hv
    · intro w hw; rw [zOp_eq hχ.1]; exact centralHeckeEndomorphism_mem_invertiblePart hχ hc hw
    · intro w hw
      rw [zOp_eq hχ.1]
      exact (heckeOperator_eq_centralHeckeEndomorphism hχ hc (show w ∈ ParahoricEigenvectors σ i c ϖ χ from hw.1)).symm

theorem J3 {σ : LocalCorrespondence.Irr x n} {i c j : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c)
    (F1 : Set.InjOn (fun v => (Submodule.Quotient.mk v : Jac σ i)) (InvertiblePartEigenspace σ i c ϖ χ))
    (F2 : (fun v => (Submodule.Quotient.mk v : Jac σ i)) '' (InvertiblePartEigenspace σ i c ϖ χ) = (JacquetModuleEigenspace σ i χ : Set (Jac σ i)))
    (F3 : ∀ l v, Pos i ϖ l → (Submodule.Quotient.mk (star σ i l v) : Jac σ i) = (idx i l : ℂ) • Submodule.Quotient.mk (σ.π l v))
    {v : σ.V} (hv : v ∈ InvertiblePartEigenspace σ i c ϖ χ) (hj : i + j ≤ n) {cz : ℂ} (hz : cz ≠ 0) (hG : GEv (centralBlockOperator σ i ϖ) cz v) (r : ℂ) :
    GEv (hkJ σ i χ (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ * ArtinGalois.CyclicBaseChangeInputs.lm i j ϖ)) (cz * r) v ↔
      GEv (hkQ σ i χ (ArtinGalois.CyclicBaseChangeInputs.lm i j ϖ)) ((x.q : ℂ) ^ (i * j) * r) (Submodule.Quotient.mk v : Jac σ i) := by
  have hq := q_ne x
  have hp : IsBlockPositivePredicate (n := n) i (pz (i + j)) := fun a b ha _ _ => by simp only [pz]; omega
  have hJ : ∀ y ∈ JacquetModuleEigenspace σ i χ, LeviHeckeOnJacquet σ i χ hχ.1 (pz (i + j)) y ∈ JacquetModuleEigenspace σ i χ := by
    intro y hy
    rw [← SetLike.mem_coe, ← F2] at hy ⊢
    obtain ⟨w, hw, rfl⟩ := hy
    have h := mk_leviHeckeOnRepresentation (χ := χ) hχ.1 hp F3 w
    refine ⟨(idx i (dg (n := n) ϖ (pz (i + j))) : ℂ)⁻¹ • LeviHeckeOnRepresentation σ i χ hχ.1 (pz (i + j)) w,
      (InvertibleEigenSubmodule σ i c ϖ χ hχ.1).smul_mem _ (HJ_mem_invertiblePartEigenspace hχ hc hp hw), ?_⟩
    show Submodule.Quotient.mk (_ • _) = _
    rw [Submodule.Quotient.mk_smul, h, LinearMap.smul_apply, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (unipotentIndex_uniformizerDiagonal_ne_zero hχ.1 hp)), one_smul]
  have hy : (Submodule.Quotient.mk v : Jac σ i) ∈ JacquetModuleEigenspace σ i χ := by
    rw [← SetLike.mem_coe, ← F2]; exact ⟨v, hv, rfl⟩
  have hiz : idx i (dg (n := n) ϖ (pz i)) = x.q ^ (i * (n - i)) := idx_lp le_rfl (le_trans (Nat.le_add_right i j) hj) hχ.1
  set a : ℂ := cz / (x.q : ℂ) ^ (i * (n - i)) with ha
  have hA : GEv (piJ σ i (dg ϖ (pz i))) a (Submodule.Quotient.mk v : Jac σ i) := by
    rw [← (J2 hχ hc F1 F3 hv a).1, hiz, Nat.cast_pow, ha, mul_div_cancel₀ _ (pow_ne_zero _ hq)]
    exact hG
  have e : cz * r = (idx i (dg (n := n) ϖ (pz (i + j))) : ℂ) * (a * ((x.q : ℂ) ^ (i * j) * r)) := by
    rw [idx_dg_eq_of_add_le hj hχ.1, Nat.cast_pow, ha, show i * (n - i) = i * (n - (i + j)) + i * j by
      rw [← Nat.mul_add]; congr 1; omega, pow_add]
    field_simp
  rw [lp_eq, lm_eq, ← dg_central_mul_dg_eq, e, J1 hχ hc F1 F3 hv hp,
    show hkQ σ i χ (dg ϖ (pm i j)) = ⇑(LeviHeckeOnJacquet σ i χ hχ.1 (pm i j)) from funext (heckeOnJacquet_eq_leviHeckeOnJacquet hχ.1 _)]
  have ht : GEv (LeviHeckeOnJacquet σ i χ hχ.1 (pz (i + j))) (a * ((x.q : ℂ) ^ (i * j) * r)) (Submodule.Quotient.mk v : Jac σ i) ↔
      GEv (piJ σ i (dg ϖ (pz i)) * LeviHeckeOnJacquet σ i χ hχ.1 (pm i j) : Module.End ℂ (Jac σ i)) (a * ((x.q : ℂ) ^ (i * j) * r))
        (Submodule.Quotient.mk v : Jac σ i) :=
    genEigenvector_transfer LinearMap.id (JacquetModuleEigenspace σ i χ) (fun w _ e => e) hJ (fun w hw => HQ_pz_add_eq_piJ_HQ_pm hχ hc hw) _ hy
  rw [ht]
  have h := genEigenvector_mul (commute_jacquetAction_central_leviHeckeOnJacquet (σ := σ) (χ := χ) hχ.1 (pm i j)) (b := (x.q : ℂ) ^ (i * j) * r) hA
  exact ⟨h.2 (div_ne_zero hz (pow_ne_zero _ hq)), h.1⟩
