import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeIntegralRelation
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FixedComponents
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeckeIntegralRelation
open AdelicSymplecticBasics
variable {n : ℕ} {β : Blocks n}
section alg
variable {A : Type} [CommRing A]
theorem mem_levi {y : GL (Fin n) A} :
    y ∈ (β.levi (A := A)).range ↔ ∀ a b, β.blk a ≠ β.blk b → y.val a b = 0 := by
  constructor
  · rintro ⟨l, rfl⟩ a b h
    simp [Blocks.levi_val, Blocks.leviMatrix, h.symm]
  · intro h
    obtain ⟨l, hl⟩ := β.exists_hasLeviComponent (p := y) fun a b e => h a b e.ne'
    refine ⟨l, Units.ext (Matrix.ext fun a b => ?_)⟩
    rw [Blocks.levi_val, Blocks.leviMatrix]
    split_ifs with e
    · exact (hl.2 _ ⟨a, rfl⟩ ⟨b, e⟩).symm
    · exact (h a b (Ne.symm e)).symm
theorem levi_closed [TopologicalSpace A] [T2Space A] :
    IsClosed ((β.levi (A := A)).range : Set (GL (Fin n) A)) := by
  have : ((β.levi (A := A)).range : Set (GL (Fin n) A)) =
      ⋂ a, ⋂ b, ⋂ _ : β.blk a ≠ β.blk b, {y | y.val a b = 0} := by
    ext y; simpa using mem_levi
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (gl_entry_cont a b) continuous_const
theorem levi_scalar (t : Fin β.r → Aˣ) :
    β.levi (fun i => GeneralLinearGroup.scalar _ (t i)) = dg fun a => t (β.blk a) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Blocks.levi_val, Blocks.leviMatrix, diagonalGL_val]
  by_cases h : a = b
  · subst h; simp
  · rw [diagonal_apply_ne _ h]
    split_ifs
    · simp [h]
    · rfl
theorem borel_exists_leviComponent_unitriangular_mul_diag {u : GL (Fin n) A} (hu : UniT u) (t : Fin n → Aˣ) : ∃ l, β.HasLeviComponent l (u * dg t) :=
  β.exists_hasLeviComponent fun a b hab => by
    have hba : b < a := lt_of_not_ge fun h => absurd (β.mono h) (not_le.2 hab)
    show (u.val * diagonal _ : Matrix _ _ _) a b = 0
    rw [Matrix.mul_diagonal, hu a b hba.le, Matrix.one_apply_ne hba.ne', zero_mul]
end alg
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {v : Pl F}
theorem leviComponent_mem_integralGL {l} {p : GL (Fin n) (Fv F v)} (h : β.HasLeviComponent l p) (hp : p ∈ IntegralGLSubgroup v (Fin n)) (i) :
    l i ∈ IntegralGLSubgroup v (β.B i) := mem_integralGLSubgroup.2 ⟨fun a b => by rw [← h.2]; exact (mem_integralGLSubgroup.1 hp).1 _ _,
  fun a b => by have := h.inv.2 i a b; rw [Pi.inv_apply] at this; rw [← this]; exact (mem_integralGLSubgroup.1 hp).2 _ _⟩
def zB (β : Blocks n) (v : Pl F) (i : Fin β.r) : ∀ j, GL (β.B j) (Fv F v) :=
  fun j => GeneralLinearGroup.scalar _ (if j = i then unif v else 1)
theorem levi_blockScalar (i) : β.levi (zB β v i) = zBlk β v i := levi_scalar _
def LeviModulusCharacter (l : ∀ i, GL (β.B i) (Fv F v)) : ℂ := ∏ i, (‖(l i).val.det‖ : ℂ) ^ (-2 * β.rho i)
theorem leviModulusCharacter_mul (l l' : ∀ i, GL (β.B i) (Fv F v)) : LeviModulusCharacter (l * l') = LeviModulusCharacter l * LeviModulusCharacter l' := by
  simp only [LeviModulusCharacter, Pi.mul_apply, Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), Finset.prod_mul_distrib]
theorem leviModulusCharacter_ne_zero (l : ∀ i, GL (β.B i) (Fv F v)) : LeviModulusCharacter l ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ h =>
  (l i).det_ne_zero (by simpa using ((Complex.cpow_eq_zero_iff _ _).1 h).1)
theorem sat_loc (e6 : E6Satake F n) (β : Blocks n) (v : Pl F) (i : Fin β.r) :
    ∃ (N : ℕ) (f : Fin N → GL (Fin n) (Fv F v) → ℂ) (κ : Fin N → ℂ) (c : ℂ), c ≠ 0 ∧
    (∀ j, IsHecke v (f j)) ∧
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
      (Φ : GL (Fin n) (Fv F v) → B), (∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), Φ (g * k) = Φ g) →
      (∀ g, ∀ u ∈ unipotentRadicalGL β.wt (Fv F v), Φ (u * g) = Φ g) →
      c • Φ (zBlk β v i ^ N) + ∑ j, κ j • ∫ g, f j g • Φ (zBlk β v i ^ (j : ℕ) * g)
        ∂normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv F v))) = 0 := by
  classical
  obtain ⟨N, f, hf, rel⟩ := e6 β v i
  have hK : ∀ υ ∈ unipotentRadicalGL β.wt (Fv F v), ∀ y ∈ (β.levi (A := Fv F v)).range,
      υ * y ∈ IntegralGLSubgroup v (Fin n) → υ ∈ IntegralGLSubgroup v (Fin n) ∧ y ∈ IntegralGLSubgroup v (Fin n) := by
    rintro u hu _ ⟨l, rfl⟩ h
    have h1 := Blocks.HasLeviComponent.mul (l := 1) (mem_unipotentRadicalGL_wt.1 hu) (Blocks.hasLeviComponent_levi l)
    rw [one_mul] at h1
    have h2 := levi_mem_integralGLSubgroup (leviComponent_mem_integralGL h1 h)
    exact ⟨(Subgroup.mul_mem_cancel_right _ h2).1 h, h2⟩
  let e : Option (Fin N) → ℕ := fun j => j.elim N fun j => j
  let one : GL (Fin n) (Fv F v) → ℂ := (IntegralGLSubgroup v (Fin n) : Set _).indicator fun _ => 1
  have oneK : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), one (g * k) = one g := fun g k hk => by
    simp only [one, Set.indicator, SetLike.mem_coe, Subgroup.mul_mem_cancel_right _ hk]
  obtain ⟨κ, κ0, h⟩ := sat_abs (K := IntegralGLSubgroup v (Fin n)) (V := unipotentRadicalGL β.wt (Fv F v))
    (L := (β.levi (A := Fv F v)).range) integralGLSubgroup_open integralGLSubgroup_compact (isClosed_unipotentRadicalGL _) levi_closed
    _ haarGL_K _ (haarRadGL_K _) (fun g => by
      obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
      obtain ⟨l, hl⟩ := borel_exists_leviComponent_unitriangular_mul_diag (β := β) hu fun i => unif v ^ μ i
      exact ⟨_, Blocks.hasLeviComponent_iff_mul_inv_mem.1 hl, _, ⟨l, rfl⟩, k, hk, by simp [tμ]⟩) (by
      rintro _ ⟨l, rfl⟩ u hu
      have := ((Blocks.hasLeviComponent_levi l).mul (l' := 1) (mem_unipotentRadicalGL_wt.1 hu)).mul (Blocks.hasLeviComponent_levi l).inv
      rw [mul_one, mul_inv_cancel] at this
      exact mem_unipotentRadicalGL_wt.2 this) hK
    (fun j => zBlk β v i ^ e j) (fun j => Subgroup.pow_mem _ (MonoidHom.mem_range.2 ⟨_, levi_blockScalar i⟩) _)
    (fun j => j.elim one f) (by
      rintro (_ | j)
      exacts [oneK, fun g k hk => ((hf j).2 k hk g).2]) (by
      rintro (_ | j)
      exacts [HasCompactSupport.intro integralGLSubgroup_compact fun x hx =>
        show one x = 0 from Set.indicator_of_notMem hx _, (hf j).1])
    (fun j => LeviModulusCharacter (zB β v i ^ e j)⁻¹) (by
      rintro _ ⟨m, rfl⟩
      have hl : ∀ k : ℕ, (zBlk β v i ^ k)⁻¹ * β.levi m = β.levi ((zB β v i ^ k)⁻¹ * m) := fun k => by
        rw [map_mul, map_inv, map_pow, levi_blockScalar]
      have := rel _ (mem_levi.1 ⟨m, rfl⟩) (fun j => (zB β v i ^ (j : ℕ))⁻¹ * m) fun j => by
        rw [hl]; exact Blocks.hasLeviComponent_levi _
      refine mul_left_cancel₀ (leviModulusCharacter_ne_zero m) ?_
      rw [mul_zero, ← this, Fintype.sum_option, mul_add, Finset.mul_sum]
      congr 1
      · show LeviModulusCharacter m * (LeviModulusCharacter (zB β v i ^ N)⁻¹ * ∫ u : unipotentRadicalGL β.wt (Fv F v),
          one (u * ((zBlk β v i ^ N)⁻¹ * β.levi m)) ∂_) = _
        rw [← mul_assoc, mul_comm (LeviModulusCharacter m), ← leviModulusCharacter_mul, hl]
        split_ifs with hk
        · have : LeviModulusCharacter ((zB β v i ^ N)⁻¹ * m) = 1 := Finset.prod_eq_one fun j _ => by
            rw [norm_det_integralGLSubgroup (leviComponent_mem_integralGL (Blocks.hasLeviComponent_levi _) hk j)]; simp
          simp only [oneK _ _ hk, this, one_mul]
          have := integral_indicator_const (μ := normalizedHaar (unipotentRadicalGL β.wt (Fv F v)) {u | u.1 ∈ IntegralGLSubgroup v (Fin n)})
            (1 : ℂ) (isOpen_unipotentRadicalGL_integral (v := v) β.wt).measurableSet
          rw [Measure.real, haarRadGL_K] at this
          exact this.trans (by simp)
        · rw [integral_eq_zero_of_ae (ae_of_all _ fun u => ?_), mul_zero]
          exact Set.indicator_of_notMem (fun h => hk (hK _ u.2 _ ⟨_, rfl⟩ h).2) _
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm (LeviModulusCharacter m), ← leviModulusCharacter_mul]
        rfl)
  refine ⟨N, f, fun j => LeviModulusCharacter (zB β v i ^ (j : ℕ))⁻¹ * κ (some j), LeviModulusCharacter (zB β v i ^ N)⁻¹ * κ none,
    mul_ne_zero (leviModulusCharacter_ne_zero _) (κ0 _), hf, fun B _ _ _ Φ ΦK ΦV => ?_⟩
  rw [← h B Φ ΦK ΦV, Fintype.sum_option]
  congr 2
  have : ∀ g, one g • Φ (zBlk β v i ^ N * g) =
      (IntegralGLSubgroup v (Fin n) : Set _).indicator (fun _ => Φ (zBlk β v i ^ N)) g := fun g => by
    by_cases hg : g ∈ IntegralGLSubgroup v (Fin n) <;> simp [one, hg, ΦK]
  show _ = ∫ g, one g • Φ (zBlk β v i ^ N * g) ∂_
  simp only [this]
  rw [integral_indicator_const _ integralGLSubgroup_open.measurableSet, Measure.real, haarGL_K]
  simp
theorem eigen {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)} (hP : IsRightInvariantSpace P) {W} (hW : W ∈ P)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W)
    (h1 : ∀ W' ∈ P, (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W' = W') → ∃ c : ℂ, W' = c • W) {f}
    (hf : IsHecke v f) : ∃ lam : ℂ,
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (M : _ →ₗ[ℂ] B),
      ∫ g, f g • M (rt g W) ∂normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv F v))) = lam • M W := by
  obtain ⟨T, hT⟩ := int_fin integralGLSubgroup_open _ haarGL_K (fun g k hk => (hf.2 k hk g).2) hf.1
  have key : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (M : _ →ₗ[ℂ] B),
      ∫ g, f g • M (rt g W) ∂normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv F v))) =
        M (∑ t ∈ T, f t • rt t W) := fun B _ _ _ M => by
    rw [hT B _ fun g k hk => by rw [rightTranslate_mul₂, hK k hk]]
    simp only [map_sum, map_smul]
  obtain ⟨c, hc⟩ := h1 (∑ t ∈ T, f t • rt t W)
    (sum_mem fun t _ => P.smul_mem _ (hP t W hW)) fun k hk => funext fun x => by
      have a := key ℂ (LinearMap.proj (x * k))
      have b := key ℂ (LinearMap.proj x)
      rw [← integral_mul_left_eq_self _ k] at b
      simp only [(hf.2 k hk _).1, LinearMap.proj_apply, rightTranslate_apply₂, ← mul_assoc] at a b
      exact a.symm.trans b
  exact ⟨c, fun B _ _ _ M => by rw [key, hc, map_smul]⟩
end SymplecticTransfer.HeckeIntegralRelation
