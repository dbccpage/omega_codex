import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.GeneralLinearGeometry
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
set_option autoImplicit false
open NumberField Matrix
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC finiteLatticeHeight IsTorsionFreeLevel)
open UnitaryCusps.UnitarySymmetricSpace₂ (congruenceByInverse archimedeanHeight archimedeanDetNormSq detF rationalToFiniteAdelic PosDefHermitianCell normalizedHeightGL actionNormalisingFactor)
open ArtinGalois.RCt (nrmA_pos facG_pos HtAll NorthcottLocalFiniteness₂ PropAll CountableCosetsGL CellStatementGL OrientationGL SmallG ConvG CoreG)
open scoped ComplexOrder
open scoped LinearAlgebra.Projectivization
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.t6_geo
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
theorem coe_smul_posDefHermitianCell {N : ℕ} (γ : GLq E N) (Q : PosDefHermitianCell E N) (w : AutomorphicRepresentationsGL.CP E) :
    (γ • Q).1 w = (actionNormalisingFactor γ : ℂ) • congruenceByInverse (atC w γ) (Q.1 w) := rfl
theorem quad_smul {ι : Type} [Fintype ι] (c : ℝ) (Q : Matrix ι ι ℂ) (u : ι → ℂ) :
    (star u ⬝ᵥ (((c : ℂ) • Q) *ᵥ u)).re = c * (star u ⬝ᵥ (Q *ᵥ u)).re := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
theorem archimedeanHeight_smul {ι : Type} [Fintype ι] (c : ℝ) (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E) :
    archimedeanHeight (fun w => (c : ℂ) • Q w) v = c ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * archimedeanHeight Q v := by
  simp only [archimedeanHeight, quad_smul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
theorem archimedeanHeight_act (hH : HtAll) {N : ℕ} (γ : GLq E N) (x : PosDefHermitianCell E N) (v : Fin N → E) :
    archimedeanHeight (γ • x).1 (γ.val *ᵥ v) = actionNormalisingFactor γ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * archimedeanHeight x.1 v := by
  have e : (γ • x).1 = fun w => (actionNormalisingFactor γ : ℂ) • congruenceByInverse (atC w γ) (x.1 w) := funext fun w => coe_smul_posDefHermitianCell γ x w
  rw [e, archimedeanHeight_smul, ((hH E (Fin N)).2.2.2.2.2.2.2.2 γ x.1 1 v).1]
theorem fac_det (hH : HtAll) {N : ℕ} (γ : GLq E N) :
    actionNormalisingFactor γ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * detF (rationalToFiniteAdelic γ) ^ (N : ℝ)⁻¹ = 1 := by
  have h8 := (hH E (Fin N)).2.2.2.2.2.2.2.1 γ
  have ha := nrmA_pos γ
  have hd : detF (rationalToFiniteAdelic γ) = (archimedeanDetNormSq γ)⁻¹ := eq_inv_of_mul_eq_one_left h8
  rw [hd, actionNormalisingFactor]
  rcases Nat.eq_zero_or_pos (Fintype.card (AutomorphicRepresentationsGL.CP E)) with h | h
  · have : archimedeanDetNormSq γ = 1 := by
      have := Fintype.card_eq_zero_iff.1 h
      simp [archimedeanDetNormSq]
    simp [this, h]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le,
      ← Real.rpow_add ha]
    have : ((N : ℝ) * (Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ))⁻¹ * (Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ) + -(N : ℝ)⁻¹ = 0 := by
      have hc : (Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hc, mul_one, add_neg_cancel]
    rw [this, Real.rpow_zero]
theorem normalizedHeightGL_scale (hH : HtAll) {N : ℕ} (x : PosDefHermitianCell E N) (g : GLa E N) (v : Fin N → E) {c : E} (hc : c ≠ 0) :
    normalizedHeightGL x g (c • v) = normalizedHeightGL x g v := by
  simp only [normalizedHeightGL]; rw [(hH E (Fin N)).2.2.1 x.1 g v c hc]
theorem normalizedHeightGL_mulK (hH : HtAll) {N : ℕ} (x : PosDefHermitianCell E N) (g k : GLa E N) (v : Fin N → E)
    (hk : k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) : normalizedHeightGL x (g * k) v = normalizedHeightGL x g v := by
  obtain ⟨h1, h2⟩ := (hH E (Fin N)).2.2.2.1 g k v hk
  simp only [normalizedHeightGL, h1, ((hH E (Fin N)).2.2.2.2.2.2.1 g k).2, h2, mul_one]
theorem finiteDetNorm_pos_of_heights (hH : HtAll) {N : ℕ} (g : GLa E N) : 0 < detF g := ((hH E (Fin N)).2.2.2.2.2.2.1 g g).1
theorem normalizedHeightGL_pos (hH : HtAll) {N : ℕ} (x : PosDefHermitianCell E N) (g : GLa E N) {v : Fin N → E} (hv : v ≠ 0) :
    0 < normalizedHeightGL x g v :=
  mul_pos (mul_pos ((hH E (Fin N)).1 x.1 v x.2.1 hv) ((hH E (Fin N)).2.1 g v hv))
    (Real.rpow_pos_of_pos (finiteDetNorm_pos_of_heights hH g) _)
theorem normalizedHeightGL_act (hH : HtAll) {N : ℕ} (γ : GLq E N) (x : PosDefHermitianCell E N) (g : GLa E N) (v : Fin N → E) :
    normalizedHeightGL (γ • x) (rationalToFiniteAdelic γ * g) (γ.val *ᵥ v) = normalizedHeightGL x g v := by
  have hF := ((hH E (Fin N)).2.2.2.2.2.2.2.2 γ x.1 g v).2
  have hD := (hH E (Fin N)).2.2.2.2.2.2.1 (rationalToFiniteAdelic γ) g
  simp only [normalizedHeightGL]
  rw [archimedeanHeight_act hH, hF, hD.2, Real.mul_rpow hD.1.le (finiteDetNorm_pos_of_heights hH g).le]
  linear_combination (archimedeanHeight x.1 v * finiteLatticeHeight g v * detF g ^ (N : ℝ)⁻¹) * fac_det hH γ
theorem stdRep_apply {N : ℕ} (γ : GLq E N) (v : Fin N → E) : IntegralDuality.stdRep E (Fin N) γ v = γ.val *ᵥ v := rfl
theorem smul_line {N : ℕ} (γ : GLq E N) (ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N))) (v : Fin N → E) (hv : v ≠ 0)
    (hl : Projectivization.mk E v hv = ℓ) (hv' : γ.val *ᵥ v ≠ 0) : γ • ℓ = Projectivization.mk E (γ.val *ᵥ v) hv' := by
  subst hl
  show Projectivization.map _ _ _ = _
  rw [Projectivization.map_mk]; rfl
def htCos {N : ℕ} (K : Subgroup (GLa E N)) (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) : ℝ :=
  normalizedHeightGL x (Quotient.out (s := QuotientGroup.leftRel K) σ) ℓ.rep
theorem htCos_eq (hH : HtAll) {N : ℕ} {K : Subgroup (GLa E N)} (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N)))
    (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) (g : GLa E N)
    (hg : (QuotientGroup.mk g : GLa E N ⧸ K) = σ) (v : Fin N → E) (hv : v ≠ 0)
    (hl : Projectivization.mk E v hv = ℓ) : htCos K ℓ σ x = normalizedHeightGL x g v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E v hv
  have hk : g⁻¹ * Quotient.out (s := QuotientGroup.leftRel K) σ ∈ K :=
    QuotientGroup.eq.1 (hg.trans (QuotientGroup.out_eq' σ).symm)
  have e : Quotient.out (s := QuotientGroup.leftRel K) σ = g * (g⁻¹ * Quotient.out (s := QuotientGroup.leftRel K) σ) := by
    group
  subst hl
  rw [htCos, e, normalizedHeightGL_mulK hH _ _ _ _ (hK hk), ← ha, Units.smul_def, normalizedHeightGL_scale hH _ _ _ a.ne_zero]
def mvLast {n : ℕ} (f : (Fin (n + 1) → E) →ₗ[E] E) (j : Fin (n + 1)) : (Fin (n + 1) → E) →ₗ[E] (Fin (n + 1) → E) :=
  LinearMap.pi fun i => if i = Fin.last n then f else LinearMap.proj (Equiv.swap j (Fin.last n) i)
theorem mvLast_apply {n : ℕ} (f : (Fin (n + 1) → E) →ₗ[E] E) (j : Fin (n + 1)) (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    mvLast f j v i = if i = Fin.last n then f v else v (Equiv.swap j (Fin.last n) i) := by
  simp only [mvLast, LinearMap.pi_apply]
  split_ifs <;> rfl
theorem mvLast_inj {n : ℕ} (f : (Fin (n + 1) → E) →ₗ[E] E) (j : Fin (n + 1)) (hj : f (Pi.single j 1) ≠ 0) :
    Function.Injective (mvLast f j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 : ∀ k, k ≠ j → v k = 0 := fun k hk => by
    have := congrFun hv (Equiv.swap j (Fin.last n) k)
    rw [mvLast_apply, if_neg, Equiv.swap_apply_self] at this
    · exact this
    · intro h
      apply hk
      have := congrArg (Equiv.swap j (Fin.last n)) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
  have hv' : v = v j • Pi.single j 1 := funext fun k => by
    by_cases hk : k = j
    · subst hk; simp
    · simp [h0 k hk, hk]
  have hf := congrFun hv (Fin.last n)
  rw [mvLast_apply, if_pos rfl, hv', map_smul, smul_eq_mul] at hf
  have hvj : v j = 0 := (mul_eq_zero.1 hf).resolve_right hj
  rw [hv', hvj, zero_smul]
theorem move_last {n : ℕ} (W : Submodule E (Fin (n + 1) → E)) (hW : W ≠ ⊤) :
    ∃ γ : GLq E (n + 1), ∀ v ∈ W, (γ.val *ᵥ v) (Fin.last n) = 0 := by
  obtain ⟨f, hf0, hWf⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 hW)
  obtain ⟨j, hj⟩ : ∃ j, f (Pi.single j 1) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 ((Pi.basisFun E (Fin (n + 1))).ext fun i => by simp [h i])
  let e := LinearEquiv.ofInjectiveEndo (mvLast f j) (mvLast_inj f j hj)
  let γ : GLq E (n + 1) := ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp]; simp, by rw [← LinearMap.toMatrix'_comp]; simp⟩
  refine ⟨γ, fun v hv => ?_⟩
  show (LinearMap.toMatrix' e.toLinearMap *ᵥ v) (Fin.last n) = 0
  rw [LinearMap.toMatrix'_mulVec]
  show mvLast f j v (Fin.last n) = 0
  rw [mvLast_apply, if_pos rfl]
  exact hWf hv
theorem mk_smul {N : ℕ} {K : Subgroup (GLa E N)} (γ : GLq E N) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) :
    γ • σ = (QuotientGroup.mk (rationalToFiniteAdelic γ * Quotient.out (s := QuotientGroup.leftRel K) σ) : GLa E N ⧸ K) := by
  conv_lhs => rw [← QuotientGroup.out_eq' σ]
  rfl
theorem mulVec_ne {N : ℕ} (γ : GLq E N) {v : Fin N → E} (hv : v ≠ 0) : γ.val *ᵥ v ≠ 0 := fun h => hv (by
  have := congrArg ((γ⁻¹).val *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec] using this)
variable (hH : HtAll) {N : ℕ} {K : Subgroup (GLa E N)}
include hH
theorem htCos_pos (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) : 0 < htCos K ℓ σ x :=
  normalizedHeightGL_pos hH _ _ ℓ.rep_nonzero
theorem htCos_cont (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) : Continuous (htCos K ℓ σ) :=
  ((((hH E (Fin N)).2.2.2.2.2.1 ℓ.rep).comp continuous_subtype_val).mul continuous_const).mul continuous_const
theorem htCos_inv (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) (γ : GLq E N) (ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N)))
    (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) : htCos K (γ • ℓ) (γ • σ) (γ • x) = htCos K ℓ σ x := by
  have hv := mulVec_ne γ (Projectivization.rep_nonzero (ℓ : ℙ E (Fin N → E)))
  rw [htCos_eq hH hK (γ • ℓ) (γ • σ) (γ • x) (rationalToFiniteAdelic γ * Quotient.out (s := QuotientGroup.leftRel K) σ) ?_ _ hv ?_,
    normalizedHeightGL_act hH]
  · rfl
  · exact (mk_smul γ σ).symm
  · exact (smul_line γ ℓ _ _ (Projectivization.mk_rep _) hv).symm
theorem finite_lines_cosetHeight_lt_one (hL : NorthcottLocalFiniteness₂) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (C : Set (PosDefHermitianCell E N)) (hC : IsCompact C) :
    {ℓ : ℙ E (Fin N → E) | ∃ x ∈ C, htCos K ℓ σ x < 1}.Finite := by
  set g := Quotient.out (s := QuotientGroup.leftRel K) σ
  have hd : 0 < detF g ^ (N : ℝ)⁻¹ := Real.rpow_pos_of_pos (finiteDetNorm_pos_of_heights hH g) _
  refine (hL E (Fin N) g (Subtype.val '' C) (1 / detF g ^ (N : ℝ)⁻¹) (hC.image continuous_subtype_val)
    (by rintro _ ⟨x, _, rfl⟩; exact x.2.1)).subset fun ℓ ⟨x, hx, h⟩ => ⟨x.1, ⟨x, hx, rfl⟩, ?_⟩
  rw [lt_div_iff₀ hd]
  exact h
theorem htCos_small (hS : SmallG) (hN : 0 < N) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) :
    IntegralDuality.spn {ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N)) | htCos K ℓ σ x < 1} ≠ ⊤ := by
  refine ne_top_of_le_ne_top (hS E N x (Quotient.out (s := QuotientGroup.leftRel K) σ) hN) (iSup₂_le fun ℓ hℓ => ?_)
  rw [IntegralDuality.RepresentationLines.sub]
  exact (Projectivization.submodule_eq (K := E) (V := Fin N → E) ℓ).le.trans
    (Submodule.span_mono (Set.singleton_subset_iff.2 hℓ))
theorem htCos_shift (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) (h : GLa E N) : ∃ c : ℝ, 0 < c ∧
    ∀ (ℓ : ℙ E (Fin N → E)) (g : GLa E N) (x : PosDefHermitianCell E N),
      htCos K ℓ (QuotientGroup.mk (g * h)) x ≤ c * htCos K ℓ (QuotientGroup.mk g) x := by
  obtain ⟨c, hc, hF⟩ := (hH E (Fin N)).2.2.2.2.1 h
  have hdh : 0 < detF h ^ (N : ℝ)⁻¹ := Real.rpow_pos_of_pos (finiteDetNorm_pos_of_heights hH h) _
  refine ⟨c * detF h ^ (N : ℝ)⁻¹, mul_pos hc hdh, fun ℓ g x => ?_⟩
  rw [htCos_eq hH hK ℓ _ x (g * h) rfl ℓ.rep ℓ.rep_nonzero (Projectivization.mk_rep ℓ),
    htCos_eq hH hK ℓ _ x g rfl ℓ.rep ℓ.rep_nonzero (Projectivization.mk_rep ℓ)]
  have hA := ((hH E (Fin N)).1 x.1 ℓ.rep x.2.1 ℓ.rep_nonzero).le
  have hD := (hH E (Fin N)).2.2.2.2.2.2.1 g h
  have hdg : 0 ≤ detF g ^ (N : ℝ)⁻¹ := (Real.rpow_pos_of_pos hD.1 _).le
  simp only [normalizedHeightGL]
  rw [hD.2, Real.mul_rpow hD.1.le (finiteDetNorm_pos_of_heights hH h).le]
  calc archimedeanHeight x.1 ℓ.rep * finiteLatticeHeight (g * h) ℓ.rep * (detF g ^ (N : ℝ)⁻¹ * detF h ^ (N : ℝ)⁻¹)
      ≤ archimedeanHeight x.1 ℓ.rep * (c * finiteLatticeHeight g ℓ.rep) * (detF g ^ (N : ℝ)⁻¹ * detF h ^ (N : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF g ℓ.rep) hA) (mul_nonneg hdg hdh.le)
    _ = _ := by ring
theorem finite_smul_mem_compact_and_mem_level (hP : PropAll) (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) (C : Set (PosDefHermitianCell E N)) (hC : IsCompact C)
    (g g' : GLa E N) : {γ : GLq E N | (∃ x ∈ C, γ • x ∈ C) ∧ g'⁻¹ * (rationalToFiniteAdelic γ * g) ∈ K}.Finite := by
  have hm := (hH E (Fin N)).2.2.2.2.2.2.1
  have hf0 : 0 < (detF g'⁻¹ * detF g) ^ ((N * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ))⁻¹ :=
    Real.rpow_pos_of_pos (mul_pos (finiteDetNorm_pos_of_heights hH _) (finiteDetNorm_pos_of_heights hH _)) _
  have hfac : ∀ γ : GLq E N, g'⁻¹ * (rationalToFiniteAdelic γ * g) ∈ K →
      actionNormalisingFactor γ = (detF g'⁻¹ * detF g) ^ ((N * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ))⁻¹ := by
    intro γ hγ
    have h1 := ((hH E (Fin N)).2.2.2.1 1 _ 0 (hK hγ)).2
    rw [(hm _ _).2, (hm _ _).2] at h1
    have h8 := (hH E (Fin N)).2.2.2.2.2.2.2.1 γ
    have : archimedeanDetNormSq γ = detF g'⁻¹ * detF g := by
      linear_combination (-archimedeanDetNormSq γ) * h1 + (detF g'⁻¹ * detF g) * h8
    rw [actionNormalisingFactor, this]
  have hC1 : IsCompact (Subtype.val '' C) := hC.image continuous_subtype_val
  refine (hP E (Fin N) (Subtype.val '' C)
    ((fun Q : AutomorphicRepresentationsGL.CP E → Matrix (Fin N) (Fin N) ℂ => fun w => ((((detF g'⁻¹ * detF g) ^
      ((N * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ))⁻¹)⁻¹ : ℝ) : ℂ) • Q w) '' (Subtype.val '' C)) g g' hC1
    (hC1.image (by fun_prop))
    (by rintro _ ⟨x, _, rfl⟩; exact x.2.1)
    (by rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩ w; exact (x.2.1 w).smul (Complex.zero_lt_real.2 (inv_pos.2 hf0)))).subset
    fun γ ⟨⟨x, hx, hγx⟩, hγ⟩ => ⟨⟨x.1, ⟨x, hx, rfl⟩, ⟨(γ • x).1, ⟨γ • x, hγx, rfl⟩, ?_⟩⟩, hK hγ⟩
  funext w
  beta_reduce
  erw [coe_smul_posDefHermitianCell]
  rw [hfac γ hγ, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hf0.ne', Complex.ofReal_one, one_smul]
theorem finite_smul_mem_compact_and_smul_coset (hP : PropAll) (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) (C : Set (PosDefHermitianCell E N)) (hC : IsCompact C)
    (σ σ' : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) : {γ : GLq E N | (∃ x ∈ C, γ • x ∈ C) ∧ γ • σ = σ'}.Finite :=
  (finite_smul_mem_compact_and_mem_level hH hP hK C hC (Quotient.out (s := QuotientGroup.leftRel K) σ) (Quotient.out (s := QuotientGroup.leftRel K) σ')).subset
    fun γ ⟨hx, h⟩ => ⟨hx, QuotientGroup.eq.1 ((QuotientGroup.out_eq' σ').trans (h.symm.trans (mk_smul γ σ)))⟩
theorem eq_one_of_neat_of_fixed (hP : PropAll) (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) (hNt : IsTorsionFreeLevel (rationalToAdelicGL₅ E N) K) (γ : GLq E N)
    (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) (hσ : γ • σ = σ) (hx : γ • x = x) : γ = 1 :=
  ArithmeticGroupCohomology.FreeActionOrbits.free_of (rationalToAdelicGL₅ E N) K hNt γ x (Quotient.out (s := QuotientGroup.leftRel K) σ)
    (finite_smul_mem_compact_and_mem_level hH hP hK {x} isCompact_singleton _ _) hx
    (QuotientGroup.eq.1 ((QuotientGroup.out_eq' σ).trans ((mk_smul γ σ).symm.trans hσ).symm))
theorem exists_compact_of_le_cosetHeight (hCo : CoreG) (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) (hN : 0 < N) (hL : IntegralDuality.IsGeneralLinearLevel K) (ε : ℝ)
    (hε : 0 < ε) : ∃ C : Set (ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K × PosDefHermitianCell E N), ArithmeticGroupCohomology.Top.Cpc C ∧
      ∀ σ x, (∀ ℓ : ℙ E (Fin N → E), ε ≤ htCos K ℓ σ x) → (σ, x) ∈ ArithmeticGroupCohomology.Top.sat (GLq E N) C := by
  obtain ⟨C, hC, s, hs⟩ := hCo E N K hN hL ε hε
  refine ⟨(IntegralDuality.cosMk (rationalToAdelicGL₅ E N) K '' (s : Set (GLa E N))) ×ˢ C, ⟨?_, fun σ => ?_⟩, fun σ x hx => ?_⟩
  · exact (s.finite_toSet.image _).subset (Set.fst_image_prod_subset _ _)
  · by_cases h : σ ∈ IntegralDuality.cosMk (rationalToAdelicGL₅ E N) K '' (s : Set (GLa E N))
    · convert hC using 1
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_prod, h, true_and]
    · convert isCompact_empty using 1
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_prod, h, false_and, Set.mem_empty_iff_false]
  · obtain ⟨γ, hγC, y, hy, hyK⟩ := hs (Quotient.out (s := QuotientGroup.leftRel K) σ) x fun v hv => by
      rw [← htCos_eq hH hK (Projectivization.mk E v hv) σ x _ (QuotientGroup.out_eq' σ) v hv rfl]
      exact hx _
    refine ⟨γ, ⟨y, hy, ?_⟩, hγC⟩
    show IntegralDuality.cosMk (rationalToAdelicGL₅ E N) K y = γ • σ
    rw [mk_smul]
    exact QuotientGroup.eq.2 hyK
end ArtinGaloisProofs.t6_geo
end
