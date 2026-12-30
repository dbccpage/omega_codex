import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.CellStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.CellRearrangement
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

theorem Psi.f_eq (ψ : Psi F S0) (q : F) : ψ.f q = ψ.R (-q) := rfl
theorem Psi.R_add (ψ : Psi F S0) (p q : F) : ψ.R (p + q) = ψ.R p * ψ.R q := by
  simp only [Psi.R, map_add, AddChar.map_add_eq_mul, Circle.coe_mul, Finset.prod_mul_distrib, mul_add,
    Finset.sum_add_distrib, Complex.ofReal_add, Complex.exp_add]
  ring
theorem Psi.R_zero (ψ : Psi F S0) : ψ.R 0 = 1 := by simp [Psi.R]
theorem Psi.R_mul_f (ψ : Psi F S0) (q : F) : ψ.R q * ψ.f q = 1 := by
  rw [ψ.f_eq, ← ψ.R_add, add_neg_cancel, ψ.R_zero]
theorem Psi.f_add (ψ : Psi F S0) (p q : F) : ψ.f (p + q) = ψ.f p * ψ.f q := by
  rw [ψ.f_eq, neg_add, ψ.R_add]; rfl
theorem Psi.R_norm (ψ : Psi F S0) (q : F) : ‖ψ.R q‖ = 1 := by
  rw [Psi.R, norm_mul, norm_prod]
  simp only [Circle.norm_coe, Finset.prod_const_one, mul_one]
  rw [show ∀ x : ℝ, (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I from
    fun x => by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem gl_det_ne (a : GL (Fin n) F) : a.val.det ≠ 0 := (Matrix.isUnits_det_units a).ne_zero
theorem finiteAbsAway_det_pos (a : GL (Fin n) F) : 0 < finiteAbsAway S0 a.val.det := by
  rw [finiteAbsAway_eq_finiteAbsOutside]; exact CellEstimates.finiteAbsOutside_pos (gl_det_ne a)
theorem finiteAbsAway_det_mul (a b : GL (Fin n) F) :
    finiteAbsAway S0 (a * b).val.det = finiteAbsAway S0 a.val.det * finiteAbsAway S0 b.val.det := by
  simp only [finiteAbsAway_eq_finiteAbsOutside, Units.val_mul, det_mul]; exact CellEstimates.finiteAbsOutside_mul (gl_det_ne a) (gl_det_ne b)
theorem finiteAbsAway_one : finiteAbsAway S0 (1 : F) = 1 := by simp [finiteAbsAway, finitePlaceNormalisedAbs]
theorem UpperUni.det {ν : Matrix (Fin n) (Fin n) F} (h : UpperUni ν) : ν.det = 1 := by
  rw [det_of_upperTriangular (fun i j hij => h.2 i j hij)]; simp [h.1]
theorem upperUni_one : UpperUni (1 : Matrix (Fin n) (Fin n) F) :=
  ⟨fun i => by simp, fun i j h => one_apply_ne h.ne'⟩
theorem superdiagSum_one₄ : superdiagSum (1 : Matrix (Fin n) (Fin n) F) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact one_apply_ne (by rintro rfl; omega)
  · rfl
theorem UpperUni.mul {ν μ : Matrix (Fin n) (Fin n) F} (h : UpperUni ν) (h' : UpperUni μ) :
    UpperUni (ν * μ) := by
  refine ⟨fun i => ?_, fun i j hij => BlockTriangular.mul (b := id) (fun i j => h.2 i j)
    (fun i j => h'.2 i j) hij⟩
  rw [mul_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), h.1, h'.1, mul_one]
  rcases lt_or_gt_of_ne hj with l | l
  · rw [h.2 i j l, zero_mul]
  · rw [h'.2 j i l, mul_zero]
def unitriangularGL {ν : Matrix (Fin n) (Fin n) F} (h : UpperUni ν) : GL (Fin n) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ν (by rw [h.det]; exact one_ne_zero)
theorem unitriangularGL_val {ν : Matrix (Fin n) (Fin n) F} (h : UpperUni ν) : (unitriangularGL h).val = ν := rfl
theorem UpperUni.inv {ν : GL (Fin n) F} (h : UpperUni ν.val) : UpperUni (ν⁻¹).val := by
  have hi : Invertible ν.val := ν.invertible
  have ht : ∀ i j, j < i → (ν⁻¹).val i j = 0 := by
    have := blockTriangular_inv_of_blockTriangular (M := ν.val) (b := id) (fun i j => h.2 i j)
    rw [Matrix.coe_units_inv]; exact fun i j hij => this hij
  refine ⟨fun i => ?_, ht⟩
  have e : ((ν⁻¹).val * ν.val) i i = 1 := by simp
  rw [mul_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), h.1, mul_one] at e
  · exact e
  rcases lt_or_gt_of_ne hj with l | l
  · rw [ht i j l, zero_mul]
  · rw [h.2 j i l, mul_zero]
theorem UpperUni.eVec {ν : Matrix (Fin n) (Fin n) F} (h : UpperUni ν) : lastBasisVector n F ᵥ* ν = lastBasisVector n F := by
  ext j
  simp only [vecMul, dotProduct, AdelicSymplecticBasics.lastBasisVector, ite_mul, one_mul, zero_mul]
  have hj := j.2
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n) (fun i _ hi => if_neg fun e => hi
    (Fin.ext (by simp only []; omega))) (by simp), if_pos (by simp only []; omega)]
  split_ifs with e
  · have : (⟨n - 1, by omega⟩ : Fin n) = j := Fin.ext (by simp only []; omega)
    rw [this, h.1]
  · exact h.2 _ _ (by rw [Fin.lt_def]; simp only []; omega)

section reps
variable {Rep : (Fin n → F) → Set (GL (Fin n) F)}
theorem IsReps.ex (hR : IsReps Rep) {y : Fin n → F} (a : GL (Fin n) F) (ha : lastBasisVector n F ᵥ* a.val = y) :
    ∃ a' : Rep y, ∃ ν : GL (Fin n) F, UpperUni ν.val ∧ a = ν * a'.1 := by
  obtain ⟨a', ⟨h1, ν, hν, e⟩, -⟩ := (hR y).2 a ha
  exact ⟨⟨a', h1⟩, unitriangularGL hν, hν, Units.ext e⟩
theorem IsReps.uniq (hR : IsReps Rep) {y : Fin n → F} (a a' : Rep y) (ν : GL (Fin n) F)
    (hν : UpperUni ν.val) (e : a.1 = ν * a'.1) : a = a' := by
  obtain ⟨b, -, hb⟩ := (hR y).2 a ((hR y).1 a a.2)
  exact Subtype.ext ((hb a ⟨a.2, 1, upperUni_one, by simp⟩).trans
    (hb a' ⟨a'.2, ν.val, hν, by rw [e]; rfl⟩).symm)
theorem IsReps.tsum_shift (hR : IsReps Rep) (φ : GL (Fin n) F → ℂ)
    (hφ : ∀ ν a, UpperUni ν.val → φ (ν * a) = φ a) (y : Fin n → F) (γ : GL (Fin n) F) :
    ∑' a : Rep y, φ (a.1 * γ) = ∑' a : Rep (y ᵥ* γ.val), φ a := by
  have h : ∀ a : Rep y, lastBasisVector n F ᵥ* (a.1 * γ).val = y ᵥ* γ.val := fun a => by
    rw [Units.val_mul, ← vecMul_vecMul, (hR y).1 a a.2]
  choose p ν hν e using fun a : Rep y => hR.ex _ (h a)
  have hp : Function.Bijective p := by
    constructor
    · intro a a' hh
      refine hR.uniq a a' (ν a * (ν a')⁻¹) ((hν a).mul (hν a').inv) ?_
      have e1 := e a
      have e2 := e a'
      rw [hh] at e1
      rw [eq_mul_inv_of_mul_eq e1, eq_mul_inv_of_mul_eq e2]; group
    · intro a'
      obtain ⟨a, μ, hμ, e1⟩ := hR.ex (y := y) (a'.1 * γ⁻¹) (by
        rw [Units.val_mul, ← vecMul_vecMul, (hR _).1 a' a'.2, vecMul_vecMul]; simp)
      refine ⟨a, (hR.uniq a' (p a) (μ * ν a) (hμ.mul (hν a)) ?_).symm⟩
      rw [mul_assoc, ← e a, ← mul_assoc, ← e1]; group
  rw [← (Equiv.ofBijective p hp).tsum_eq]
  exact tsum_congr fun a => by rw [e a, hφ _ _ (hν a)]; rfl
end reps

variable {ψ : Psi F S0} {wre : InfinitePlace F → Mat n ℝ → ℂ} {wS : (v : S0) → Mat n (Fv F v) → ℂ}
def rationalSymplecticAction (h : Mat n F) (hh : h ∈ Sp n F) (x : SAdicSymplecticGroup F S0 n) : SAdicSymplecticGroup F S0 n :=
  (fun w => ⟨h.map (re w) * (x.1 w).val, mul_mem (SymplecticGroup.map_mem hh _) (x.1 w).2⟩,
   fun v => ⟨h.map (toV v.1) * (x.2 v).val, mul_mem (SymplecticGroup.map_mem hh _) (x.2 v).2⟩)
theorem wR_mul_eq_wR_actR (k h : Mat n F) (hh : h ∈ Sp n F) (x : SAdicSymplecticGroup F S0 n) :
    wR wre wS (k * h) x = wR wre wS k (rationalSymplecticAction h hh x) := by
  simp only [wR, rationalSymplecticAction, Matrix.map_mul, Matrix.mul_assoc]
theorem IsWhittakerEquivariant.left (hw : IsWhittakerEquivariant ψ wre wS) (ν : GL (Fin n) F) {b : Matrix (Fin n) (Fin n) F}
    (hν : UpperUni ν.val) (hb : b.IsSymm) {h : Mat n F} (hh : h ∈ Sp n F) (x : SAdicSymplecticGroup F S0 n) :
    wR wre wS (siegelLeviBlockMatrix ν * siegelUnipotentMatrix b * h) x = ψ.R (superdiagSum ν.val + qf b (lastBasisVector n F)) * wR wre wS h x := by
  rw [wR_mul_eq_wR_actR _ _ hh, hw ν b _ hν hb, ← wR_mul_eq_wR_actR _ _ hh, Matrix.one_mul]
theorem siegelUnipotentMatrix_zero : siegelUnipotentMatrix (0 : Matrix (Fin n) (Fin n) F) = 1 := by simp [siegelUnipotentMatrix]
theorem qf_zero_left₂ (x : Fin n → F) : qf 0 x = 0 := by simp [qf]
theorem IsWhittakerEquivariant.left_m (hw : IsWhittakerEquivariant ψ wre wS) (ν : GL (Fin n) F) (hν : UpperUni ν.val)
    {h : Mat n F} (hh : h ∈ Sp n F) (x : SAdicSymplecticGroup F S0 n) :
    wR wre wS (siegelLeviBlockMatrix ν * h) x = ψ.R (superdiagSum ν.val) * wR wre wS h x := by
  simpa [siegelUnipotentMatrix_zero, qf_zero_left₂] using hw.left ν hν isSymm_zero hh x
theorem IsWhittakerEquivariant.mid (hw : IsWhittakerEquivariant ψ wre wS) (a : GL (Fin n) F) {b : Matrix (Fin n) (Fin n) F}
    (hb : b.IsSymm) {h : Mat n F} (hh : h ∈ Sp n F) (x : SAdicSymplecticGroup F S0 n) :
    wR wre wS (siegelLeviBlockMatrix a * siegelUnipotentMatrix b * h) x = ψ.R (qf b (lastBasisVector n F ᵥ* a.val)) * wR wre wS (siegelLeviBlockMatrix a * h) x := by
  have e : siegelLeviBlockMatrix a * siegelUnipotentMatrix b = siegelLeviBlockMatrix 1 * siegelUnipotentMatrix (a.val * b * a.valᵀ) * siegelLeviBlockMatrix a := by
    rw [siegelLeviMatrix_one, Matrix.one_mul, nM_mul_mM_eq_mM_mul_nM]
    simp [Matrix.mul_assoc, ← transpose_mul]
  rw [e, Matrix.mul_assoc, hw.left 1 upperUni_one
    (by simp [IsSymm, transpose_mul, hb.eq, Matrix.mul_assoc]) (mul_mem (mM_mem_symplectic a) hh)]
  congr 2
  rw [Units.val_one, superdiagSum_one₄, zero_add, qf, qf, ← vecMul_vecMul, ← vecMul_vecMul,
    vecMul_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

theorem whittakerCoeffTranslation_holds₂ : WhittakerCoeffTranslation := by
  intro F _ _ _ S0 n ψ Rep wre wS k W hR hw hW r γ g u
  have key := hR.tsum_shift (fun a => wR wre wS (siegelLeviBlockMatrix a * siegelLeviBlockMatrix 1) g *
    (finiteAbsAway S0 a.val.det ^ (1 + n / 2 : ℝ) : ℝ) * k (u * finiteAbsAway S0 a.val.det) * W a) (fun ν a hν => by
      simp only [siegelLeviMatrix_one, Matrix.mul_one, siegelLeviMatrix_mul, hw.left_m ν hν (mM_mem_symplectic a), hW ν a hν, finiteAbsAway_det_mul,
        hν.det, finiteAbsAway_one, one_mul]
      linear_combination (wR wre wS (siegelLeviBlockMatrix a) g * (finiteAbsAway S0 a.val.det ^ (1 + n / 2 : ℝ) : ℝ) *
        k (u * finiteAbsAway S0 a.val.det) * W a) * ψ.R_mul_f (superdiagSum ν.val)) (r ᵥ* (γ⁻¹).val) γ
  have e : r ᵥ* (γ⁻¹).val ᵥ* γ.val = r := by rw [vecMul_vecMul]; simp
  rw [e] at key
  rw [leviWhittakerSum, ← key, leviWhittakerSum, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  simp only [siegelLeviMatrix_one, Matrix.mul_one, siegelLeviMatrix_mul, finiteAbsAway_det_mul]
  rw [Real.mul_rpow (finiteAbsAway_det_pos _).le (finiteAbsAway_det_pos _).le, mul_comm (finiteAbsAway S0 a.1.val.det), ← mul_assoc u]
  push_cast; ring
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {ψ : Psi F S0} {wre : InfinitePlace F → Mat n ℝ → ℂ} {wS : (v : S0) → Mat n (Fv F v) → ℂ}
  {Rep : (Fin n → F) → Set (GL (Fin n) F)} {C : Cover F n} {sg : ℤ} {ς : ℝ}

theorem int_scale (c K : ℂ) (f g : ℝ → ℂ) (h : ∀ τ, f τ = K * g τ) :
    c * ∫ τ, f τ = K * (c * ∫ τ, g τ) := by
  rw [funext h, MeasureTheory.integral_const_mul]; ring
theorem mT_map_ringHom {R : Type} [Field R] (f : F →+* R) (T : ℕ) : (scalarLeviMatrix n F T).map f = scalarLeviMatrix n R T := by
  ext (i | i) (j | j) <;> simp [scalarLeviMatrix, one_apply, apply_ite f]
theorem IsPrimeToPlaces.ne {T : ℕ} (h : IsPrimeToPlaces S0 T) : (T : F) ≠ 0 := by
  have : T ≠ 0 := by rintro rfl; exact h.1 (by simp)
  exact_mod_cast this
theorem term_eq (gL : Mat n F) (W : ℝ → GL (Fin n) F → ℂ) (T : ℕ) (g : SAdicSymplecticGroup F S0 n) (τ : ℝ)
    (a : GL (Fin n) F) : term wre wS gL W sg ς T g τ a = wR wre wS (siegelLeviBlockMatrix a * (gL * scalarLeviMatrix n F T)) g *
      (finiteAbsAway S0 a.val.det : ℂ) ^ (sg * (sg * ς + τ * Complex.I) + 1 + n / 2 : ℂ) * W τ a := by
  simp only [term, wR, Matrix.map_mul, mT_map_ringHom, Matrix.mul_assoc]
theorem Cover.coverProjection_map_mul (x y : C.G) : C.pr (x * y) = C.pr x * C.pr y := C.projMapMul x y
theorem Cover.isUnit_det_proj (x : C.G) : IsUnit (C.pr x).det := SymplecticGroup.symplectic_det (C.proj_mem₂ x)
theorem Cover.cover_proj_one : C.pr 1 = 1 := by
  have h := C.coverProjection_map_mul 1 1
  rw [mul_one] at h
  have := congrArg (· * (C.pr 1)⁻¹) h
  simpa [mul_nonsing_inv_cancel_right _ _ (C.isUnit_det_proj 1), mul_nonsing_inv _ (C.isUnit_det_proj 1)] using this.symm
theorem Cover.ker {x x' : C.G} (h : C.pr x = C.pr x') : C.pr (x * x'⁻¹) = 1 := by
  rw [C.coverProjection_map_mul, h, ← C.coverProjection_map_mul, mul_inv_cancel, C.cover_proj_one]
theorem Cover.ε_norm {z : C.G} (h : C.pr z = 1) : ‖C.ε z‖ = 1 := by
  rcases C.ε_sign z h with e | e <;> simp [e]
theorem Sec.W_left (σ : Sec ψ C sg ς) (x : C.G) (τ : ℝ) (ν a : GL (Fin n) F) (hν : UpperUni ν.val) :
    σ.W x τ (ν * a) = ψ.f (superdiagSum ν.val) * σ.W x τ a := by
  rw [Sec.W, map_mul, Module.End.mul_apply, σ.whittakerEquivariant ν _ hν]; rfl
theorem Sec.f_eq (σ : Sec ψ C sg ς) {x x0 : C.G} (γ : GL (Fin n) F) {b : Matrix (Fin n) (Fin n) F}
    (hb : b.IsSymm) (e : C.pr x = siegelLeviBlockMatrix γ * siegelUnipotentMatrix b * C.pr x0) (τ : ℝ) :
    C.pr (x * (C.mt γ * C.nt b * x0)⁻¹) = 1 ∧
    σ.f τ x = C.ε (x * (C.mt γ * C.nt b * x0)⁻¹) • (C.γψ γ.val.det * (finiteAbsAway S0 γ.val.det : ℂ) ^
      (sg * (sg * ς + τ * Complex.I) + (n + 1) / 2 : ℂ)) • σ.rep γ (σ.f τ x0) := by
  have hz : C.pr (x * (C.mt γ * C.nt b * x0)⁻¹) = 1 :=
    Cover.ker (by rw [e, C.coverProjection_map_mul, C.coverProjection_map_mul, C.proj_auxMap_eq, C.proj_unipotentLift b hb])
  refine ⟨hz, ?_⟩
  rw [← σ.law τ γ b x0 hb, ← σ.gen τ _ _ hz, inv_mul_cancel_right]
theorem term_left (hw : IsWhittakerEquivariant ψ wre wS) (σ : Sec ψ C sg ς) (x : C.G) {T : ℕ} (hT : (T : F) ≠ 0)
    (g : SAdicSymplecticGroup F S0 n) (τ : ℝ) (ν a : GL (Fin n) F) (hν : UpperUni ν.val) :
    term wre wS (C.pr x) (σ.W x) sg ς T g τ (ν * a) = term wre wS (C.pr x) (σ.W x) sg ς T g τ a := by
  rw [term_eq, term_eq, siegelLeviMatrix_mul, Matrix.mul_assoc, hw.left_m ν hν
    (mul_mem (mM_mem_symplectic a) (mul_mem (C.proj_mem₂ x) (mT_mem_symplectic hT))), σ.W_left x τ ν a hν, finiteAbsAway_det_mul,
    hν.det, finiteAbsAway_one, one_mul]
  linear_combination (wR wre wS (siegelLeviBlockMatrix a * (C.pr x * scalarLeviMatrix n F T)) g * (finiteAbsAway S0 a.val.det : ℂ) ^
    (sg * (sg * ς + τ * Complex.I) + 1 + n / 2 : ℂ) * σ.W x τ a) * ψ.R_mul_f (superdiagSum ν.val)
theorem cpow_finiteAbsAway_det_mul (a b : GL (Fin n) F) (s : ℂ) : (finiteAbsAway S0 (a * b).val.det : ℂ) ^ s =
    (finiteAbsAway S0 a.val.det : ℂ) ^ s * (finiteAbsAway S0 b.val.det : ℂ) ^ s := by
  rw [finiteAbsAway_det_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (finiteAbsAway_det_pos a).le (finiteAbsAway_det_pos b).le]
theorem coeffG_subst (hR : IsReps Rep) (hw : IsWhittakerEquivariant ψ wre wS) (σ : Sec ψ C sg ς) {x x0 : C.G}
    (γ : GL (Fin n) F) {b : Matrix (Fin n) (Fin n) F} (hb : b.IsSymm)
    (e : C.pr x = siegelLeviBlockMatrix γ * siegelUnipotentMatrix b * C.pr x0) (y : Fin n → F) (Γ : ℝ → ℂ) {T : ℕ} (hT : (T : F) ≠ 0)
    (g : SAdicSymplecticGroup F S0 n) (u : ℝ) :
    representativeCoefficient Rep wre wS (C.pr x) (σ.W x) Γ sg ς T y g u =
      C.ε (x * (C.mt γ * C.nt b * x0)⁻¹) * C.γψ γ.val.det * ψ.R (qf b (y ᵥ* γ.val)) *
        (finiteAbsAway S0 γ.val.det ^ (-1 / 2 : ℝ) : ℝ) *
        representativeCoefficient Rep wre wS (C.pr x0) (σ.W x0) Γ sg ς T (y ᵥ* γ.val) g u := by
  rw [representativeCoefficient, representativeCoefficient]
  refine int_scale _ _ _ _ fun τ => ?_
  rw [← hR.tsum_shift _ (term_left hw σ x0 hT g τ), ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  have hp : (finiteAbsAway S0 γ.val.det : ℂ) ≠ 0 := by exact_mod_cast (finiteAbsAway_det_pos γ).ne'
  have e1 : siegelLeviBlockMatrix a.1 * (C.pr x * scalarLeviMatrix n F T) = siegelLeviBlockMatrix (a.1 * γ) * siegelUnipotentMatrix b * (C.pr x0 * scalarLeviMatrix n F T) := by
    simp only [e, siegelLeviMatrix_mul, Matrix.mul_assoc]
  have e2 : (finiteAbsAway S0 γ.val.det : ℂ) ^ (sg * (sg * ς + τ * Complex.I) + (n + 1) / 2 : ℂ) =
      ((finiteAbsAway S0 γ.val.det ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        (finiteAbsAway S0 γ.val.det : ℂ) ^ (sg * (sg * ς + τ * Complex.I) + 1 + n / 2 : ℂ) := by
    rw [Complex.ofReal_cpow (finiteAbsAway_det_pos γ).le, ← Complex.cpow_add _ _ hp]
    congr 1; push_cast; ring
  rw [term_eq, term_eq, e1, hw.mid _ hb (mul_mem (C.proj_mem₂ x0) (mT_mem_symplectic hT)), cpow_finiteAbsAway_det_mul,
    Units.val_mul, ← vecMul_vecMul, (hR y).1 a a.2, Sec.W, Sec.W, (σ.f_eq γ hb e τ).2, e2]
  simp only [map_smul, smul_eq_mul, map_mul, Module.End.mul_apply]
  ring

def scT (n : ℕ) {T : ℕ} (hT : (T : F) ≠ 0) : GL (Fin n) F :=
  ⟨(T : F) • 1, (T : F)⁻¹ • 1, by simp [smul_smul, hT], by simp [smul_smul, hT]⟩
theorem absR_pos {T : ℕ} (h : IsPrimeToPlaces S0 T) : 0 < absR S0 (T : F) := by
  rw [absR_nat h]
  have : T ≠ 0 := by rintro rfl; exact h.1 (by simp)
  positivity
theorem finiteAbsAway_det_scalar {T : ℕ} (h : IsPrimeToPlaces S0 T) :
    finiteAbsAway S0 (scT n h.ne).val.det = (absR S0 (T : F) ^ n)⁻¹ := by
  have h' : CellEstimates.PrimeTo S0 (T : 𝓞 F) := h
  have h1 : finiteAbsAway S0 (T : F) = (absR S0 (T : F))⁻¹ := by
    have e : ((T : 𝓞 F) : F) = T := by simp
    rw [finiteAbsAway_eq_finiteAbsOutside, ← e, h'.finiteAbsOutside_eq, absR_eq h]
  have h2 : ∀ k : ℕ, finiteAbsAway S0 ((T : F) ^ k) = finiteAbsAway S0 (T : F) ^ k := fun k => by
    induction k with
    | zero => simp [finiteAbsAway_one]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]; simp only [finiteAbsAway_eq_finiteAbsOutside]
      exact CellEstimates.finiteAbsOutside_mul (pow_ne_zero _ h.ne) h.ne
  simp [scT, h2, h1]
theorem representativeCoefficient_scaling (hR : IsReps Rep) (hw : IsWhittakerEquivariant ψ wre wS) (σ : Sec ψ C 1 ς) {x : C.G}
    (hx : C.pr x = 1) {T : ℕ} (hT : IsPrimeToPlaces S0 T) {ω : ℂ} (hω : ω ≠ 0)
    (cen : ∀ t : GL (Fin n) F, t.val = (T : F) • 1 → ∀ ξ, σ.rep t ξ = ω • ξ)
    (r : Fin n → F) (g : SAdicSymplecticGroup F S0 n) {u : ℝ} (hu : 0 < u) :
    representativeCoefficient Rep wre wS 1 (σ.W x) 1 1 ς T (fun i => r i / T) g u =
      (absR S0 (T : F) ^ (n * (1 + n / 2) : ℝ) : ℝ) * ω⁻¹ * representativeCoefficient Rep wre wS 1 (σ.W x) 1 1 ς 1 r g u := by
  have hr : (fun i => r i / (T : F)) ᵥ* (scT n hT.ne).val = r := by
    ext i; simp [scT, vecMul_smul, mul_div_cancel₀ _ hT.ne]
  have hA := pow_pos (absR_pos hT) n
  have h1 : absR S0 ((1 : ℕ) : F) = 1 := by simp [absR, finitePlaceNormalisedAbs]
  rw [representativeCoefficient, representativeCoefficient]
  refine int_scale _ _ _ _ fun τ => ?_
  have key := hR.tsum_shift _ (term_left hw σ x (T := 1) (by simp) g τ) (fun i => r i / (T : F))
    (scT n hT.ne)
  rw [hr, hx] at key
  rw [← key, h1, one_pow, inv_one, mul_one, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  have e1 : siegelLeviBlockMatrix (a.1 * scT n hT.ne) * (1 * scalarLeviMatrix n F 1) = siegelLeviBlockMatrix a.1 * (1 * scalarLeviMatrix n F T) := by
    rw [siegelLeviMatrix_mul]; simp [scalarLeviMatrix, siegelLeviBlockMatrix, scT]
  have e2 : ((absR S0 (T : F) ^ (n * (1 + n / 2) : ℝ) : ℝ) : ℂ) =
      (((absR S0 (T : F) ^ n)⁻¹ : ℝ) : ℂ) ^ (-(1 + n / 2) : ℂ) := by
    rw [Real.rpow_natCast_mul (absR_pos hT).le, ← neg_neg (1 + n / 2 : ℝ), Real.rpow_neg hA.le,
      ← Real.inv_rpow hA.le, Complex.ofReal_cpow (inv_pos.2 hA).le]
    congr 1; push_cast; ring
  have hp : (((absR S0 (T : F) ^ n)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hA).ne'
  have e3 : (((absR S0 (T : F) ^ n)⁻¹ : ℝ) : ℂ) ^ (((1 : ℤ) : ℂ) * ς + τ * Complex.I : ℂ) =
      (((absR S0 (T : F) ^ n)⁻¹ : ℝ) : ℂ) ^ (-(1 + n / 2) : ℂ) * (((absR S0 (T : F) ^ n)⁻¹ : ℝ) : ℂ) ^
        (((1 : ℤ) : ℂ) * (((1 : ℤ) : ℂ) * ς + τ * Complex.I) + 1 + n / 2 : ℂ) := by
    rw [← Complex.cpow_add _ _ hp]; congr 1; push_cast; ring
  rw [term_eq, term_eq, e1, cpow_finiteAbsAway_det_mul, finiteAbsAway_det_scalar hT, Sec.W, Sec.W, map_mul, Module.End.mul_apply,
    cen (scT n hT.ne) rfl, e2, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu.le (inv_pos.2 hA).le, e3]
  simp only [map_smul, smul_eq_mul]
  field_simp

theorem wM_mem_Sp {R : Type} [Field R] : symplecticWeylMatrix n R ∈ Sp n R := by
  rw [symplecticWeylMatrix, SymplecticGroup.fromBlocks_mem_iff]; simp
theorem symplecticWeyl_mul_siegelUnipotent {R : Type} [Field R] (β : Matrix (Fin n) (Fin n) R) :
    symplecticWeylMatrix n R * siegelUnipotentMatrix β = fromBlocks 0 1 (-1) (-β) := by simp [symplecticWeylMatrix, siegelUnipotentMatrix, fromBlocks_multiply]
theorem rows_eq (g : Mat n F) : g.toRows₂ = fromCols g.toBlocks₂₁ g.toBlocks₂₂ := by
  ext i (j | j) <;> rfl
theorem betaOf_symm {g : Mat n F} (hg : g ∈ Sp n F) (hc : g.toBlocks₂₁.det ≠ 0) : (betaOf g).IsSymm := by
  have h := SymplecticGroup.transpose_mem hg
  rw [← fromBlocks_toBlocks g, fromBlocks_transpose, SymplecticGroup.fromBlocks_mem_iff] at h
  have h2 := h.2.1
  simp only [transpose_transpose] at h2
  have hu := Ne.isUnit hc
  have hu' : IsUnit g.toBlocks₂₁ᵀ.det := by rwa [det_transpose]
  rw [IsSymm, betaOf, transpose_mul, transpose_nonsing_inv]
  calc _ = g.toBlocks₂₁⁻¹ * (g.toBlocks₂₁ * g.toBlocks₂₂ᵀ) * g.toBlocks₂₁ᵀ⁻¹ := by
        rw [nonsing_inv_mul_cancel_left _ _ hu]
    _ = _ := by rw [h2, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hu']
def negTransposeLowerLeft (g : Mat n F) (hc : g.toBlocks₂₁.det ≠ 0) : GL (Fin n) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (-g.toBlocks₂₁ᵀ) (by simp [det_neg, hc])
theorem toRows_weyl_mul_siegelUnipotent {g : Mat n F} (hc : g.toBlocks₂₁.det ≠ 0) :
    (symplecticWeylMatrix n F * siegelUnipotentMatrix (betaOf g)).toRows₂ = ((negTransposeLowerLeft g hc)⁻¹).valᵀ * g.toRows₂ := by
  have hu := Ne.isUnit hc
  have : ((negTransposeLowerLeft g hc)⁻¹).valᵀ = -g.toBlocks₂₁⁻¹ := by
    rw [Matrix.coe_units_inv, transpose_nonsing_inv]
    change (-g.toBlocks₂₁ᵀ)ᵀ⁻¹ = _
    rw [transpose_neg, transpose_transpose]
    exact inv_eq_left_inv (by simp [nonsing_inv_mul _ hu])
  rw [this, symplecticWeyl_mul_siegelUnipotent, rows_eq g, mul_fromCols, rows_eq]
  simp [nonsing_inv_mul _ hu, betaOf]
theorem weyl_mul_siegelUnipotent_decomposition {g : Mat n F} (hg : g ∈ Sp n F) (hc : g.toBlocks₂₁.det ≠ 0) :
    ∃ b : Matrix (Fin n) (Fin n) F, b.IsSymm ∧ symplecticWeylMatrix n F * siegelUnipotentMatrix (betaOf g) = siegelLeviBlockMatrix (negTransposeLowerLeft g hc) * siegelUnipotentMatrix b * g := by
  obtain ⟨b, hb, e⟩ := exists_eq_siegelUnipotent_mul_of_lowerRows_eq (mul_mem wM_mem_Sp (nM_mem_symplectic_of_isSymm (betaOf_symm hg hc)))
    (mul_mem (mM_mem_symplectic (negTransposeLowerLeft g hc)) hg) (by rw [lowerRows_siegelLeviMatrix_mul, toRows_weyl_mul_siegelUnipotent hc])
  refine ⟨_, ?_, by rw [e, ← Matrix.mul_assoc, nM_mul_mM_eq_mM_mul_nM]⟩
  simp [IsSymm, transpose_mul, hb.eq, Matrix.mul_assoc]
theorem beta_bij (𝓕 : Frames F S0 n) : Function.Bijective
    fun L : {L // (𝓕.g L).toBlocks₂₁.det ≠ 0} =>
      (⟨betaOf (𝓕.g L), betaOf_symm (𝓕.mem L) L.2⟩ : {β : Matrix (Fin n) (Fin n) F // β.IsSymm}) := by
  have aux : ∀ L : {L // (𝓕.g L).toBlocks₂₁.det ≠ 0}, ∃ a : GL (Fin n) F,
      (symplecticWeylMatrix n F * siegelUnipotentMatrix (betaOf (𝓕.g L))).toRows₂ = a.val * (𝓕.g L).toRows₂ := fun L =>
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero ((negTransposeLowerLeft _ L.2)⁻¹).valᵀ
      (by rw [det_transpose]; exact gl_det_ne _), toRows_weyl_mul_siegelUnipotent L.2⟩
  constructor
  · intro L L' h
    have h : betaOf (𝓕.g L) = betaOf (𝓕.g L') := congrArg Subtype.val h
    obtain ⟨L0, -, hL⟩ := 𝓕.bij _ (mul_mem wM_mem_Sp (nM_mem_symplectic_of_isSymm (betaOf_symm (𝓕.mem L) L.2)))
    exact Subtype.ext ((hL L (aux L)).trans (hL L' (h ▸ aux L')).symm)
  · intro β
    obtain ⟨L, ⟨a, e⟩, -⟩ := 𝓕.bij _ (mul_mem wM_mem_Sp (nM_mem_symplectic_of_isSymm β.2))
    rw [symplecticWeyl_mul_siegelUnipotent, rows_eq, rows_eq (𝓕.g L), mul_fromCols, fromCols_ext_iff] at e
    simp only [toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂] at e
    have hc : (𝓕.g L).toBlocks₂₁.det ≠ 0 := by
      intro h0
      have := congrArg det e.1
      simp [det_neg, h0] at this
    refine ⟨⟨L, hc⟩, Subtype.ext ?_⟩
    have : (𝓕.g L).toBlocks₂₁⁻¹ = -a.val := inv_eq_left_inv (by rw [Matrix.neg_mul, ← e.1, neg_neg])
    simp only [betaOf, this, Matrix.neg_mul, ← e.2, neg_neg]
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {𝓕 : Frames F S0 n} {b0 b1 ς κ : ℝ}

theorem Base.subst (𝒟 : Base 𝓕 b0 b1 ς κ) : ∃ ph : 𝓕.Lag → (Fin n → F) → ℂ,
    (∀ L y, ‖ph L y‖ = 1) ∧ ∀ L, (𝓕.g L).toBlocks₂₁.det ≠ 0 → ∀ y T g u, IsPrimeToPlaces S0 T →
      representativeCoefficient 𝒟.Rep 𝒟.wre 𝒟.wS (symplecticWeylMatrix n F * siegelUnipotentMatrix (betaOf (𝓕.g L)))
        (𝒟.sB.W (𝒟.C.wt * 𝒟.C.nt (betaOf (𝓕.g L)))) 𝒟.γ (-1) ς T y g u =
      ph L y * (finiteAbsAway S0 (𝓕.g L).toBlocks₂₁.det ^ (-1 / 2 : ℝ) : ℝ) *
        representativeCoefficient 𝒟.Rep 𝒟.wre 𝒟.wS (𝓕.g L) (𝒟.sB.W (𝒟.lift L)) 𝒟.γ (-1) ς T
          (-(y ᵥ* (𝓕.g L).toBlocks₂₁ᵀ)) g u := by
  have key : ∀ L y, ∃ ph : ℂ, ‖ph‖ = 1 ∧ ((𝓕.g L).toBlocks₂₁.det ≠ 0 → ∀ T g u, IsPrimeToPlaces S0 T →
      representativeCoefficient 𝒟.Rep 𝒟.wre 𝒟.wS (symplecticWeylMatrix n F * siegelUnipotentMatrix (betaOf (𝓕.g L)))
        (𝒟.sB.W (𝒟.C.wt * 𝒟.C.nt (betaOf (𝓕.g L)))) 𝒟.γ (-1) ς T y g u =
      ph * (finiteAbsAway S0 (𝓕.g L).toBlocks₂₁.det ^ (-1 / 2 : ℝ) : ℝ) *
        representativeCoefficient 𝒟.Rep 𝒟.wre 𝒟.wS (𝓕.g L) (𝒟.sB.W (𝒟.lift L)) 𝒟.γ (-1) ς T
          (-(y ᵥ* (𝓕.g L).toBlocks₂₁ᵀ)) g u) := by
    intro L y
    by_cases hc : (𝓕.g L).toBlocks₂₁.det ≠ 0
    swap
    · exact ⟨1, norm_one, fun h => absurd h hc⟩
    obtain ⟨b, hb, e⟩ := weyl_mul_siegelUnipotent_decomposition (𝓕.mem L) hc
    have hp : 𝒟.C.pr (𝒟.C.wt * 𝒟.C.nt (betaOf (𝓕.g L))) = symplecticWeylMatrix n F * siegelUnipotentMatrix (betaOf (𝓕.g L)) := by
      rw [Cover.coverProjection_map_mul, 𝒟.C.proj_weylLift, 𝒟.C.proj_unipotentLift _ (betaOf_symm (𝓕.mem L) hc)]
    have e' := hp.trans (e.trans (congrArg _ (𝒟.projLiftEqFrame L).symm))
    have habs : finiteAbsAway S0 (negTransposeLowerLeft _ hc).val.det = finiteAbsAway S0 (𝓕.g L).toBlocks₂₁.det := by
      change finiteAbsAway S0 (-(𝓕.g L).toBlocks₂₁ᵀ).det = _
      simp [finiteAbsAway, finitePlaceNormalisedAbs, det_neg]
    have hy : y ᵥ* (negTransposeLowerLeft _ hc).val = -(y ᵥ* (𝓕.g L).toBlocks₂₁ᵀ) := vecMul_neg _ _
    refine ⟨_, ?_, fun _ T g u hT => by
      have := coeffG_subst 𝒟.hRep 𝒟.wN 𝒟.sB _ hb e' y 𝒟.γ hT.ne g u
      rw [hp, 𝒟.projLiftEqFrame, habs, hy] at this
      exact this⟩
    rw [norm_mul, norm_mul, Cover.ε_norm (𝒟.sB.f_eq _ hb e' 0).1, 𝒟.C.γψ_norm _ (gl_det_ne _),
      Psi.R_norm, mul_one, mul_one]
  choose ph h1 h2 using key
  exact ⟨ph, h1, fun L hc y T g u hT => h2 L y hc T g u hT⟩

def Data'.toData (𝒟 : Data' 𝓕 b0 b1 ς κ) : Data 𝓕 b0 b1 ς κ where
  ψ := 𝒟.ψ
  ψ_cond := 𝒟.ψ_cond
  Rep := 𝒟.Rep
  hRep := 𝒟.hRep
  wre := 𝒟.wre
  wS := 𝒟.wS
  WA := fun L => 𝒟.sA.W (𝒟.lift L)
  WB := fun L => 𝒟.sB.W (𝒟.lift L)
  γ := 𝒟.γ
  w1A := 𝒟.w1A
  w1B := 𝒟.w1B
  contA := fun _ a => 𝒟.sA.cont _ a
  contB := fun _ a => 𝒟.sB.cont _ a
  realTorusDecay := 𝒟.cellRealTorusDecay
  w2fin := 𝒟.w2fin
  γ_cont := 𝒟.γ_cont
  γ_growth := 𝒟.γ_growth
  Ω := 𝒟.Ω
  ΩX := 𝒟.ΩX
  l43 := 𝒟.l43
  ωf := 𝒟.ωf
  ωf_bd := 𝒟.ωf_bd
  primeToPlacesIdentity := fun T r g u hT _ hu => by
    have := representativeCoefficient_scaling 𝒟.hRep 𝒟.wN 𝒟.sA ((𝒟.projLiftEqFrame 𝓕.X).trans 𝓕.gX) hT (𝒟.ωf_bd T hT).1
      (𝒟.cen T hT) r g hu
    rw [← 𝓕.gX] at this
    exact this
  γ0 := 𝒟.γ0
  ph := 𝒟.toBase.subst.choose
  phaseNormEqOne := 𝒟.toBase.subst.choose_spec.1
  AB := fun T g u r' N hT hu hN => by
    refine (𝒟.AB T g u r' N hT hu hN).trans ?_
    rw [← (Equiv.ofBijective _ (beta_bij 𝓕)).tsum_eq]
    refine tsum_congr fun L => tsum_congr fun y => ?_
    exact congrArg _ (𝒟.toBase.subst.choose_spec.2 L L.2 y T g u hT)
theorem Data'.toData_c (𝒟 : Data' 𝓕 b0 b1 ς κ) : 𝒟.toData.c = 𝒟.toBase.c := by
  funext r g u
  unfold Data.c Base.c
  rw [← 𝓕.gX]; rfl
theorem cellReindexing_variant_of_base (h : PoincareSeriesProperties) : PoincareCellProperties := by
  intro n d n0 b0 b1 hn h0 h1
  obtain ⟨ς0, h⟩ := h n d n0 b0 b1 hn h0 h1
  refine ⟨ς0, fun ς hς => ?_⟩
  obtain ⟨κ0, M, h⟩ := h ς hς
  refine ⟨κ0, M, fun κ hκ F _ _ _ S0 hd hS 𝓕 hL 𝒟 => ?_⟩
  rw [← 𝒟.toData_c]
  exact h κ hκ F S0 hd hS 𝓕 hL 𝒟.toData
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {ψ : Psi F S0} {wre : InfinitePlace F → Mat n ℝ → ℂ} {wS : (v : S0) → Mat n (Fv F v) → ℂ}
  {Rep : (Fin n → F) → Set (GL (Fin n) F)} {C : Cover F n} {sg : ℤ} {ς : ℝ} {γ0 : ℂ}

theorem wS'_eq (ω : Weil ψ C γ0) (σ : Sec ψ C sg ς) (Φ : ω.𝒮) (T : ℕ) (g : SAdicSymplecticGroup F S0 n) (τ : ℝ)
    (x : C.G) : whittakerSectionProduct ω σ wre wS Φ T g τ x =
      wR wre wS (C.pr x * scalarLeviMatrix n F T) g * (ω.ev (ω.act x Φ) (lastBasisVector n F) * σ.Λ (σ.f τ x)) := by
  simp only [whittakerSectionProduct, wR, Matrix.map_mul, mT_map_ringHom]
theorem weil_section_term_of_siegel_lift (hw : IsWhittakerEquivariant ψ wre wS) (ω : Weil ψ C γ0) (σ : Sec ψ C sg ς) (Φ : ω.𝒮) {T : ℕ}
    (hT : (T : F) ≠ 0) (g : SAdicSymplecticGroup F S0 n) (τ : ℝ) {x x0 : C.G} (a : GL (Fin n) F)
    {b : Matrix (Fin n) (Fin n) F} (hb : b.IsSymm) (e : C.pr x = siegelLeviBlockMatrix a * siegelUnipotentMatrix b * C.pr x0) :
    whittakerSectionProduct ω σ wre wS Φ T g τ x = ω.ev (ω.act x0 Φ) (lastBasisVector n F ᵥ* a.val) *
      term wre wS (C.pr x0) (σ.W x0) sg ς T g τ a := by
  obtain ⟨hz, hf⟩ := σ.f_eq a hb e τ
  set z := x * (C.mt a * C.nt b * x0)⁻¹ with hzd
  have hx : x = z * (C.mt a * (C.nt b * x0)) := by rw [hzd]; group
  have hev : ω.ev (ω.act x Φ) (lastBasisVector n F) = C.ε z * ((C.γψ a.val.det)⁻¹ *
      (finiteAbsAway S0 a.val.det ^ (1 / 2 : ℝ) : ℝ) * (ψ.f (qf b (lastBasisVector n F ᵥ* a.val)) *
        ω.ev (ω.act x0 Φ) (lastBasisVector n F ᵥ* a.val))) := by
    conv_lhs => rw [hx]
    rw [ω.act_mul, ω.gen _ _ _ hz, ω.act_mul, ω.ev_m, ω.act_mul, ω.ev_n _ _ _ hb]
  have hε : C.ε z * C.ε z = 1 := by rcases C.ε_sign z hz with h | h <;> simp [h]
  have hγ : (C.γψ a.val.det)⁻¹ * C.γψ a.val.det = 1 := inv_mul_cancel₀ (by
    rw [← norm_ne_zero_iff, C.γψ_norm _ (gl_det_ne a)]; exact one_ne_zero)
  have hp : (finiteAbsAway S0 a.val.det : ℂ) ≠ 0 := by exact_mod_cast (finiteAbsAway_det_pos a).ne'
  have e2 : (finiteAbsAway S0 a.val.det : ℂ) ^ (sg * (sg * ς + τ * Complex.I) + 1 + n / 2 : ℂ) =
      ((finiteAbsAway S0 a.val.det ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (finiteAbsAway S0 a.val.det : ℂ) ^ (sg * (sg * ς + τ * Complex.I) + (n + 1) / 2 : ℂ) := by
    rw [Complex.ofReal_cpow (finiteAbsAway_det_pos a).le, ← Complex.cpow_add _ _ hp]
    congr 1; push_cast; ring
  rw [wS'_eq, term_eq, hev, hf, e, Matrix.mul_assoc,
    hw.mid _ hb (mul_mem (C.proj_mem₂ x0) (mT_mem_symplectic hT)), e2, Sec.W]
  simp only [map_smul, smul_eq_mul]
  calc _ = (C.ε z * C.ε z) * ((C.γψ a.val.det)⁻¹ * C.γψ a.val.det) *
      (ψ.R (qf b (lastBasisVector n F ᵥ* a.val)) * ψ.f (qf b (lastBasisVector n F ᵥ* a.val))) * _ := ?_
    _ = _ := by rw [hε, hγ, ψ.R_mul_f, one_mul, one_mul, one_mul]
  ring
theorem wS'_left (hw : IsWhittakerEquivariant ψ wre wS) (ω : Weil ψ C γ0) (σ : Sec ψ C sg ς) (Φ : ω.𝒮) {T : ℕ}
    (hT : (T : F) ≠ 0) (g : SAdicSymplecticGroup F S0 n) (τ : ℝ) {x r : C.G} {ν : Mat n F} (hν : MemMaximalUnipotent ν)
    (e : C.pr x = ν * C.pr r) : whittakerSectionProduct ω σ wre wS Φ T g τ x = whittakerSectionProduct ω σ wre wS Φ T g τ r := by
  obtain ⟨μ, b, hμ, hb, rfl⟩ := hν
  rw [weil_section_term_of_siegel_lift hw ω σ Φ hT g τ μ hb e, weil_section_term_of_siegel_lift hw ω σ Φ hT g τ (x := r) (x0 := r) 1 isSymm_zero
    (by rw [siegelLeviMatrix_one, siegelUnipotentMatrix_zero, Matrix.one_mul, Matrix.one_mul]), hμ.eVec,
    ← term_left hw σ r hT g τ μ 1 hμ, mul_one, Units.val_one, vecMul_one]

def Rel (a : GL (Fin n) F) (h k : Mat n F) : Prop := h.toRows₂ = (a⁻¹).valᵀ * k.toRows₂
theorem Rel.trans {a a' : GL (Fin n) F} {h k l : Mat n F} (h1 : Rel a h k) (h2 : Rel a' k l) :
    Rel (a * a') h l := by
  unfold Rel at *
  rw [h1, h2, _root_.mul_inv_rev, Units.val_mul, transpose_mul, Matrix.mul_assoc]
theorem Rel.symm {a : GL (Fin n) F} {h k : Mat n F} (h1 : Rel a h k) : Rel a⁻¹ k h := by
  unfold Rel at *
  rw [h1, ← Matrix.mul_assoc, ← transpose_mul]; simp
theorem Rel.eq_one {a : GL (Fin n) F} {k : Mat n F} (hk : k ∈ Sp n F) (h : Rel a k k) : a = 1 := by
  have hu := SymplecticGroup.symplectic_det hk
  unfold Rel at h
  have e := congrArg (fun M : Matrix (Fin n) (Fin n ⊕ Fin n) F => M * k⁻¹) h
  simp only [Matrix.mul_assoc, ← toRows₂_mul', mul_nonsing_inv _ hu] at e
  rw [rows_eq, mul_fromCols, fromCols_ext_iff, ← fromBlocks_one, toBlocks_fromBlocks₂₂] at e
  have e2 : (a⁻¹).valᵀ = 1 := by simpa using e.2.symm
  have e3 : (a⁻¹).val = 1 := by simpa using congrArg transpose e2
  exact inv_eq_one.1 (Units.ext e3)
theorem rel_siegelLeviMatrix_mul (a : GL (Fin n) F) (k : Mat n F) : Rel a (siegelLeviBlockMatrix a * k) k := lowerRows_siegelLeviMatrix_mul a k
theorem rel_N {ν k : Mat n F} (hν : MemMaximalUnipotent ν) : ∃ μ : GL (Fin n) F, UpperUni μ.val ∧ Rel μ (ν * k) k := by
  obtain ⟨μ, b, hμ, -, rfl⟩ := hν
  exact ⟨μ, hμ, by rw [Rel, Matrix.mul_assoc, lowerRows_siegelLeviMatrix_mul, lowerRows_siegelUnipotentMatrix_mul]⟩
theorem rel_iff {h k : Mat n F} :
    (∃ a : GL (Fin n) F, h.toRows₂ = a.val * k.toRows₂) ↔ ∃ a, Rel a h k := by
  constructor
  · rintro ⟨a, e⟩
    refine ⟨(Matrix.GeneralLinearGroup.mkOfDetNeZero a.valᵀ
      (by rw [det_transpose]; exact gl_det_ne _))⁻¹, ?_⟩
    rw [Rel, inv_inv]; exact e
  · rintro ⟨a, e⟩
    exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (a⁻¹).valᵀ
      (by rw [det_transpose]; exact gl_det_ne _), e⟩
theorem eVec_mul_ne (hn : 1 ≤ n) (a : GL (Fin n) F) : lastBasisVector n F ᵥ* a.val ≠ 0 := by
  intro h
  have : lastBasisVector n F = 0 := by simpa using congrArg (· ᵥ* (a⁻¹).val) h
  have := congrFun this ⟨n - 1, by omega⟩
  rw [lastBasisVector, if_pos (by simp only []; omega)] at this
  exact one_ne_zero this

theorem cells (hn : 1 ≤ n) (hR : IsReps Rep) {RG : Set C.G}
    (hRG : ∀ x : C.G, ∃! r, r ∈ RG ∧ ∃ ν, MemMaximalUnipotent ν ∧ C.pr x = ν * C.pr r) {I : Type} (x0 : I → C.G)
    (hI : ∀ i j a, Rel a (C.pr (x0 i)) (C.pr (x0 j)) → i = j) :
    ∃ p : (Σ _ : I, Σ y : {y : Fin n → F // y ≠ 0}, Rep y) → RG, Function.Injective p ∧
      (∀ j, ∃ ν, MemMaximalUnipotent ν ∧ C.pr (C.mt j.2.2.1 * x0 j.1) = ν * C.pr (p j)) ∧
      ∀ r : RG, (∃ i a, Rel a (C.pr r) (C.pr (x0 i))) → r ∈ Set.range p := by
  choose q hq hu using hRG
  refine ⟨fun j => ⟨q (C.mt j.2.2.1 * x0 j.1), (hq _).1⟩, ?_, fun j => (hq _).2, ?_⟩
  · rintro ⟨i, y, a⟩ ⟨j, y', a'⟩ h
    have h : q (C.mt a.1 * x0 i) = q (C.mt a'.1 * x0 j) := congrArg Subtype.val h
    obtain ⟨ν, hν, e⟩ := (hq (C.mt a.1 * x0 i)).2
    obtain ⟨ν', hν', e'⟩ := (hq (C.mt a'.1 * x0 j)).2
    rw [← h] at e'
    rw [C.coverProjection_map_mul, C.proj_auxMap_eq] at e e'
    obtain ⟨μ, hμ, r1⟩ := rel_N (k := C.pr (q (C.mt a.1 * x0 i))) hν
    obtain ⟨μ', hμ', r2⟩ := rel_N (k := C.pr (q (C.mt a.1 * x0 i))) hν'
    rw [← e] at r1
    rw [← e'] at r2
    have r := (((rel_siegelLeviMatrix_mul a.1 _).symm.trans r1).trans r2.symm).trans (rel_siegelLeviMatrix_mul a'.1 _)
    obtain rfl := hI _ _ _ r
    have e1 : a.1 = μ * μ'⁻¹ * a'.1 := by
      have := r.eq_one (C.proj_mem₂ _)
      rw [mul_assoc, mul_assoc, inv_mul_eq_one] at this
      rw [this, mul_assoc]
    have hU : UpperUni (μ * μ'⁻¹).val := hμ.mul hμ'.inv
    obtain rfl : y = y' := Subtype.ext (by
      rw [← (hR y).1 a a.2, ← (hR y').1 a' a'.2, e1, Units.val_mul, ← vecMul_vecMul, hU.eVec])
    obtain rfl := hR.uniq a a' _ hU e1
    rfl
  · rintro r ⟨i, a, h⟩
    obtain ⟨a0, μ, hμ, e⟩ := hR.ex a rfl
    refine ⟨⟨i, ⟨_, eVec_mul_ne hn a⟩, a0⟩, Subtype.ext (hu _ _ ⟨r.2, ?_⟩).symm⟩
    have r1 := (rel_siegelLeviMatrix_mul a0.1 (C.pr (x0 i))).trans h.symm
    have e1 : a0.1 * a⁻¹ = μ⁻¹ * 1 := by
      rw [mul_one, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]; exact e.symm
    rw [e1] at r1
    obtain ⟨x, hx, e2⟩ := borel_of_rows (mul_mem (mM_mem_symplectic a0.1) (C.proj_mem₂ _)) (C.proj_mem₂ r) μ⁻¹ 1 hμ.inv r1
    exact ⟨x, hx, by rw [C.coverProjection_map_mul, C.proj_auxMap_eq, e2, siegelLeviMatrix_one, Matrix.mul_one]⟩

theorem poincare_cells (hn : 1 ≤ n) (hR : IsReps Rep) (hw : IsWhittakerEquivariant ψ wre wS) (ω : Weil ψ C γ0)
    (σ : Sec ψ C sg ς) {RG : Set C.G}
    (hRG : ∀ x : C.G, ∃! r, r ∈ RG ∧ ∃ ν, MemMaximalUnipotent ν ∧ C.pr x = ν * C.pr r) {I : Type} (x0 : I → C.G)
    (hI : ∀ i j a, Rel a (C.pr (x0 i)) (C.pr (x0 j)) → i = j)
    (hs : ∀ τ x, σ.f τ x ≠ 0 → ∃ i a, Rel a (C.pr x) (C.pr (x0 i)))
    {γ : ℝ → ℂ} (cγ : Continuous γ) (hγ : ∃ C m : ℝ, ∀ τ, ‖γ τ‖ ≤ C * (1 + |τ|) ^ m) (Φ : ω.𝒮)
    {T : ℕ} (hT : IsPrimeToPlaces S0 T) (g : SAdicSymplecticGroup F S0 n) {u : ℝ} (hu : 0 < u)
    (hK : ∃ K : ℝ, ∀ τ (s : Finset RG), ∑ x ∈ s, ‖whittakerSectionProduct ω σ wre wS Φ T g τ x‖ ≤ K) :
    poincare ω σ wre wS RG γ Φ T g u = ∑' i, ∑' y : {y : Fin n → F // y ≠ 0},
      ω.ev (ω.act (x0 i) Φ) y * representativeCoefficient Rep wre wS (C.pr (x0 i)) (σ.W (x0 i)) γ sg ς T y g u := by
  obtain ⟨p, hp, h1, h2⟩ := cells hn hR hRG x0 hI
  obtain ⟨K, hK⟩ := hK
  obtain ⟨c, m, hγ⟩ := hγ
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have : Countable (Matrix (Fin n) (Fin n) F) := inferInstanceAs (Countable (Fin n → Fin n → F))
  have : Countable (GL (Fin n) F) := Units.val_injective.countable
  have hH := weight_int (sg * ς) _ (mul_pos hu (inv_pos.2 (pow_pos (absR_pos hT) n))) cγ hγ
  rw [Complex.ofReal_mul (sg : ℝ), Complex.ofReal_intCast] at hH
  rw [poincare, cell_expand p hp (fun τ x => whittakerSectionProduct ω σ wre wS Φ T g τ x) (fun x => ?_)
    (fun τ x hx => h2 x (hs τ x fun h0 => hx (by simp [whittakerSectionProduct, h0]))) hK hH]
  · refine tsum_congr fun i => tsum_congr fun y => ?_
    rw [representativeCoefficient]
    refine int_scale _ _ _ _ fun τ => ?_
    rw [mul_left_comm, ← tsum_mul_left (a := ω.ev _ _)]
    refine congrArg _ (tsum_congr fun a => ?_)
    obtain ⟨ν, hν, e⟩ := h1 ⟨i, y, a⟩
    rw [← wS'_left hw ω σ Φ hT.ne g τ hν e, weil_section_term_of_siegel_lift hw ω σ Φ hT.ne g τ (x0 := x0 i) a.1 isSymm_zero
      (by rw [C.coverProjection_map_mul, C.proj_auxMap_eq, siegelUnipotentMatrix_zero, Matrix.mul_one]), (hR y).1 a a.2]
  · have := σ.cont x 1
    simp only [map_one, Module.End.one_apply] at this
    exact (this.const_mul _).const_mul _
end AdelicSymplecticBasics
end
end
