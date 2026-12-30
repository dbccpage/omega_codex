import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Statements
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConjugateHodgeStar
section st
variable {ι : Type} [Fintype ι] [LinearOrder ι]
structure StD (st : Matrix (Finset ι) (Finset ι) ℝ) (s : ℝ) : Prop where
  orth : stᵀ * st = 1
  supp : ∀ P Q, st P Q ≠ 0 → P = Qᶜ
  lam : ∀ a : Matrix ι ι ℝ, aᵀ * a = 1 → a.det = 1 → st * Lam a = Lam a * st
  ss : s * s = 1
  e1 : ∀ i, st * eps ℝ i = s • ((eps ℝ i)ᵀ * st)
  e2 : ∀ i, st * (eps ℝ i)ᵀ = s • (eps ℝ i * st)
theorem StD.orth' {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ} (h : StD st s) : st * stᵀ = 1 :=
  mul_eq_one_comm.1 h.orth
theorem StD.tr {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ} (h : StD st s) : StD stᵀ s where
  orth := by rw [Matrix.transpose_transpose]; exact h.orth'
  supp := fun P Q e => by
    have := h.supp Q P e
    rw [this, compl_compl]
  lam := fun a ha hd => by
    have := h.lam a ha hd
    calc stᵀ * Lam a = stᵀ * Lam a * (st * stᵀ) := by rw [h.orth', mul_one]
      _ = stᵀ * (Lam a * st) * stᵀ := by simp only [mul_assoc]
      _ = stᵀ * (st * Lam a) * stᵀ := by rw [this]
      _ = (stᵀ * st) * Lam a * stᵀ := by simp only [mul_assoc]
      _ = Lam a * stᵀ := by rw [h.orth, one_mul]
  ss := h.ss
  e1 := fun i => by
    have := congrArg Matrix.transpose (h.e1 i)
    simp only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose] at this
    rw [this, smul_smul, h.ss, one_smul]
  e2 := fun i => by
    have := congrArg Matrix.transpose (h.e2 i)
    simp only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose] at this
    rw [this, smul_smul, h.ss, one_smul]
theorem complexify_mul₅ (M N : Matrix (Finset ι) (Finset ι) ℝ) : complexify₂ (M * N) = complexify₂ M * complexify₂ N := by
  ext P Q; simp [Matrix.mul_apply]
theorem eps_complex_eq_complexify (i : ι) : eps ℂ i = complexify₂ (eps ℝ i) := by
  ext P Q; simp only [eps, Matrix.of_apply, Matrix.map_apply]; split_ifs <;> simp
theorem eps_transpose_eq_cpx (i : ι) : (eps ℂ i)ᵀ = complexify₂ (eps ℝ i)ᵀ := by
  rw [eps_complex_eq_complexify]; rfl
def cj (v : Finset ι → ℂ) : Finset ι → ℂ := fun P => conj (v P)
theorem conjVec_complexify_mulVec (M : Matrix (Finset ι) (Finset ι) ℝ) (v : Finset ι → ℂ) : cj (complexify₂ M *ᵥ v) = complexify₂ M *ᵥ cj v := by
  ext P; simp [cj, Matrix.mulVec, dotProduct, map_sum]
theorem conjVec_conjVec (v : Finset ι → ℂ) : cj (cj v) = v := by ext P; simp [cj]
def conjugateStarMap (st : Matrix (Finset ι) (Finset ι) ℝ) : (Finset ι → ℂ) →L[ℝ] (Finset ι → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => complexify₂ st *ᵥ cj v
      map_add' := fun a b => by
        have : cj (a + b) = cj a + cj b := by ext P; simp [cj]
        rw [this, Matrix.mulVec_add]
      map_smul' := fun r a => by
        have : cj (r • a) = (r : ℂ) • cj a := by ext P; simp [cj]
        rw [this, Matrix.mulVec_smul]
        ext P; simp }
theorem conjStarVec_apply (st : Matrix (Finset ι) (Finset ι) ℝ) (v) : conjugateStarMap st v = complexify₂ st *ᵥ cj v := rfl
theorem cpx_mulVec_jL {st E E' : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ} (ss : s * s = 1) (h : st * E = s • (E' * st)) (w) :
    complexify₂ E' *ᵥ conjugateStarMap st w = s • conjugateStarMap st (complexify₂ E *ᵥ w) := by
  have : complexify₂ (st * E) = (s : ℂ) • complexify₂ (E' * st) := by rw [h]; ext P Q; simp
  rw [conjStarVec_apply, conjStarVec_apply, conjVec_complexify_mulVec, Matrix.mulVec_mulVec, ← complexify_mul₅, Matrix.mulVec_mulVec, ← complexify_mul₅, this, Matrix.smul_mulVec]
  ext P
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul, ss]; simp
theorem conjStarVec_transpose_cancel {st : Matrix (Finset ι) (Finset ι) ℝ} (ho : stᵀ * st = 1) (w) :
    conjugateStarMap stᵀ (conjugateStarMap st w) = w := by
  rw [conjStarVec_apply, conjStarVec_apply, conjVec_complexify_mulVec, conjVec_conjVec, Matrix.mulVec_mulVec, ← complexify_mul₅, ho]; simp
def pair (v w : Finset ι → ℂ) : ℂ := ∑ P, v P * conj (w P)
theorem pair_conjStarVec (st : Matrix (Finset ι) (Finset ι) ℝ) (v w) : pair (conjugateStarMap st v) w = conj (pair v (conjugateStarMap stᵀ w)) := by
  simp only [pair, conjStarVec_apply, cj, Matrix.mulVec, dotProduct, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum, Matrix.map_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring
theorem conjStarVec_eq_zero_of_card_ne {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ} (h : StD st s) {k : ℕ} {v : Finset ι → ℂ}
    (hv : ∀ P : Finset ι, P.card ≠ k → v P = 0) (P : Finset ι) (hP : P.card ≠ Fintype.card ι - k) : conjugateStarMap st v P = 0 := by
  rw [conjStarVec_apply]
  refine Finset.sum_eq_zero fun Q _ => ?_
  by_cases e : st P Q = 0
  · simp [e]
  · have : Q.card ≠ k := fun q => hP (by rw [h.supp P Q e, Finset.card_compl, q])
    simp [cj, hv Q this]
end st
section forms
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)
def dl (L : ArithmeticGroupCohomology.Level ℂ Gf) : ArithmeticGroupCohomology.Level ℂ Gf := ⟨L.K, L.χ⁻¹⟩
theorem dualLevel_dualLevel (L : ArithmeticGroupCohomology.Level ℂ Gf) : dl (dl L) = L := by
  cases L with
  | mk K χ => simp only [dl]; congr 1
theorem openLev_dl {L : ArithmeticGroupCohomology.Level ℂ Gf} (h : OpenLev L) : OpenLev (dl L) := by
  obtain ⟨a, J, o, c, q, e⟩ := h
  refine ⟨fun u => ?_, J, o, c, q, fun u hu => ?_⟩
  · show ‖(((L.χ u)⁻¹ : ℂˣ) : ℂ)‖ = 1
    simp [a u]
  · exact (congrArg (·⁻¹) (e u hu)).trans inv_one
def J (st : Matrix (Finset ι) (Finset ι) ℝ) (c : Frm G Gf ι) : Frm G Gf ι := fun x => conjugateStarMap st (c x)
variable {S}
variable {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem isEquivariantForm_conjStar (h : StD st s) (hL : ∀ u, ‖(L.χ u : ℂ)‖ = 1) {c : Frm G Gf ι} (hc : IsEquivariantForm₃ S Γ L c) :
    IsEquivariantForm₃ S Γ (dl L) (J st c) where
  eqK := fun k hk x => by
    have l := h.lam _ (S.adjointP_orthogonal k hk) (S.det_adp_eq_one hk)
    have l' : complexify₂ (Lam (S.adp k)) * complexify₂ st = complexify₂ st * complexify₂ (Lam (S.adp k)) := by rw [← complexify_mul₅, ← complexify_mul₅, l]
    simp only [J, conjStarVec_apply]
    rw [Matrix.mulVec_mulVec, l', ← Matrix.mulVec_mulVec, ← conjVec_complexify_mulVec, hc.eqK k hk x]
  inv := fun γ hγ x => by simp only [J, hc.inv γ hγ x]
  lev := fun u x => by
    have e : conj ((L.χ u : ℂˣ) : ℂ) = (((L.χ u)⁻¹ : ℂˣ) : ℂ) := by
      rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj (hL u)]
    have : cj (c (x.1, x.2 * u)) = (((L.χ u)⁻¹ : ℂˣ) : ℂ) • cj (c x) := by
      rw [hc.lev u x]; ext P; simp [cj, e]
    show complexify₂ st *ᵥ cj (c (x.1, x.2 * u)) = (((L.χ u)⁻¹ : ℂˣ) : ℂ) • (complexify₂ st *ᵥ cj (c x))
    rw [this, Matrix.mulVec_smul]
theorem isSmoothForm_conjStar {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) : IsSmoothForm₂ S (J st c) := fun y =>
  (hc y).comp (conjugateStarMap st).contDiff
theorem J_form (h : StD st s) (hL : ∀ u, ‖(L.χ u : ℂ)‖ = 1) {c : Frm G Gf ι} (hc : Form S Γ L c) :
    Form S Γ (dl L) (J st c) := ⟨isEquivariantForm_conjStar h hL hc.1, isSmoothForm_conjStar hc.2⟩
theorem dRight_conjStar {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) (Z x) : dRight S Z (J st c) x = conjugateStarMap st (dRight S Z c x) :=
  ((conjugateStarMap st).hasFDerivAt.comp_hasDerivAt _ ((hc x.2).hR Z x.1)).deriv
theorem J_closed (h : StD st s) {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) (e : dCod S c = 0) : dExt S (J st c) = 0 := by
  funext x
  have e' := congrFun e x
  simp only [dCod, Pi.zero_apply, neg_eq_zero] at e'
  have : dExt S (J st c) x = s • conjugateStarMap st (∑ i, (eps ℂ i)ᵀ *ᵥ dRight S (S.Y i) c x) := by
    simp only [dExt, dRight_conjStar hc, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eps_transpose_eq_cpx, eps_complex_eq_complexify]
    exact cpx_mulVec_jL h.ss (h.e2 i) _
  rw [this, e']; simp
theorem J_coclosed (h : StD st s) {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) (e : dExt S c = 0) : dCod S (J st c) = 0 := by
  funext x
  have e' := congrFun e x
  simp only [dExt, Pi.zero_apply] at e'
  have : dCod S (J st c) x = -(s • conjugateStarMap st (∑ i, eps ℂ i *ᵥ dRight S (S.Y i) c x)) := by
    simp only [dCod, dRight_conjStar hc, map_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eps_transpose_eq_cpx, eps_complex_eq_complexify]
    exact cpx_mulVec_jL h.ss (h.e1 i) _
  rw [this, e']; simp
theorem J_phiModuleDegree (h : StD st s) {k : ℕ} {c : Frm G Gf ι} (hc : HasDegree₂ k c) : HasDegree₂ (Fintype.card ι - k) (J st c) :=
  fun x P hP => conjStarVec_eq_zero_of_card_ne h (hc x) P hP
theorem J_cpt {c : Frm G Gf ι} (hc : HasCompactSupportMod Γ c) : HasCompactSupportMod Γ (J st c) := by
  obtain ⟨Q, q, e⟩ := hc
  exact ⟨Q, q, fun x hx => e x fun z => hx (by simp [J, z])⟩
theorem J_bdd {c : Frm G Gf ι} (hc : IsBoundedForm₂ c) : IsBoundedForm₂ (J st c) := by
  obtain ⟨C, e⟩ := hc
  exact ⟨‖conjugateStarMap st‖ * C, fun x => ((conjugateStarMap st).le_opNorm _).trans (by gcongr; exact e x)⟩
theorem J_dec {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S Γ Kf m) {c : Frm G Gf ι} (hc : C.Dec c) : C.Dec (J st c) := by
  obtain ⟨B, ε, p, e⟩ := hc
  refine ⟨‖conjugateStarMap st‖ * B, ε, p, fun x => ⟨((conjugateStarMap st).le_opNorm _).trans (by gcongr; exact (e x).1), fun j => ?_⟩⟩
  refine ((conjugateStarMap st).le_opNorm _).trans ?_
  rw [mul_assoc]; gcongr; exact (e x).2 j
theorem J_tr (h : StD st s) (c : Frm G Gf ι) : J stᵀ (J st c) = c := by
  funext x; exact conjStarVec_transpose_cancel h.orth _
theorem formInnerProduct_conjStar (g : Glob G Gf) (a b : Frm G Gf ι) : formInnerProduct₂ g (J st a) b = conj (formInnerProduct₂ g a (J stᵀ b)) := by
  simp only [formInnerProduct₂]
  rw [← integral_conj]
  exact integral_congr_ae (.of_forall fun x => pair_conjStarVec st (a (g.e x)) (b (g.e x)))
end forms
end ConjugateHodgeStar
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConjugateHodgeStar
section harm
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} (g : Glob G Gf)
abbrev ContinuousL2Space (g : Glob G Gf) := C2S g.Γ g.μ g.D g.𝒩
abbrev continuousL2ToHilbert (φ : ContinuousL2Space g) : g.π.E := EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ
abbrev rC (h : g.H) : ContinuousL2Space g →ₗ[ℂ] ContinuousL2Space g := EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) h
theorem rho_j (h : g.H) (φ : ContinuousL2Space g) : g.π.ρ h (continuousL2ToHilbert g φ) = continuousL2ToHilbert g (rC g h φ) := EisensteinContinuation.N.π0_j _ g.hD h φ
theorem repr_uniq {v : g.π.E} {f f' : G × Gf → ℂ} (a : Repr g v f) (b : Repr g v f') : f = f' := by
  obtain ⟨φ, e, p⟩ := a
  obtain ⟨φ', e', p'⟩ := b
  have : φ = φ' := EisensteinContinuation.N.hilbertEmbedding_injective _ g.hD (e.trans e'.symm)
  funext x
  obtain ⟨z, rfl⟩ := g.e.surjective x
  rw [← p, ← p', this]
theorem e_j1 (x : g.H) (z : G) : g.e (x * g.j1 z) = ((g.e x).1 * z, (g.e x).2) := by
  have : g.e (g.j1 z) = (z, 1) := g.e.apply_symm_apply (z, 1)
  rw [map_mul, this]; ext <;> simp
theorem e_j2 (x : g.H) (z : Gf) : g.e (x * g.j2 z) = ((g.e x).1, (g.e x).2 * z) := by
  have : g.e (g.j2 z) = (1, z) := g.e.apply_symm_apply (1, z)
  rw [map_mul, this]; ext <;> simp
theorem norm_sq (φ : ContinuousL2Space g) : ‖continuousL2ToHilbert g φ‖ ^ 2 = ∫ x in g.D, ‖φ.1 x‖ ^ 2 ∂g.μ := by
  have h := EisensteinContinuation.N.inner_hilbertEmbedding (cuspidalL2Space_closed_invariant g.hD) φ (continuousL2ToHilbert g φ)
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ∫ y in g.D, φ.1 y * conj (((continuousL2ToHilbert g φ).1 : g.H → ℂ) y) ∂g.μ = ∫ y in g.D, ((‖φ.1 y‖ ^ 2 : ℝ) : ℂ) ∂g.μ := by
    refine integral_congr_ae ?_
    filter_upwards [EisensteinContinuation.N.jH_ae_eq_restrict (cuspidalL2Space_closed_invariant g.hD) φ] with y hy
    rw [hy, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h2, integral_complex_ofReal] at h
  exact Complex.ofReal_injective (by push_cast; exact h)
theorem tendsto_jC_zero_of_bounded {f : ℝ → ContinuousL2Space g} {C : ℝ} (hb : ∀ t, t ≠ 0 → ∀ x, ‖(f t).1 x‖ ≤ C)
    (hl : ∀ x, Tendsto (fun t => (f t).1 x) (𝓝[≠] 0) (𝓝 0)) : Tendsto (fun t => continuousL2ToHilbert g (f t)) (𝓝[≠] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t => ∫ x in g.D, ‖(f t).1 x‖ ^ 2 ∂g.μ) (𝓝[≠] 0) (𝓝 (∫ x in g.D, (0 : ℝ) ∂g.μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C ^ 2) (.of_forall fun t => ?_) ?_ ?_ ?_
    · have := (f t).2.1
      exact (this.norm.pow 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht x) 2
    · have : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
      exact integrable_const _
    · refine .of_forall fun x => ?_
      simpa using ((hl x).norm.pow 2)
  simp only [integral_zero] at h1
  simp only [← norm_sq] at h1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := h1.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this
variable {g}
theorem lip {w : Frm G Gf ι} (sm : IsSmoothForm₂ S w) {Z : S.g} {C : ℝ} (b : ∀ x, ‖dRight S Z w x‖ ≤ C) (x : G × Gf) (t : ℝ) :
    ‖w (x.1 * S.ex Z t, x.2) - w x‖ ≤ C * |t| := by
  have hd : ∀ u, HasDerivAt (fun t => w (x.1 * S.ex Z t, x.2)) (dRight S Z w (x.1 * S.ex Z u, x.2)) u := fun u => by
    have h := (sm x.2).hR Z (x.1 * S.ex Z u)
    have h2 : HasDerivAt (fun s => w (x.1 * S.ex Z u * S.ex Z (s - u), x.2)) (dRight S Z w (x.1 * S.ex Z u, x.2)) u :=
      HasDerivAt.comp_sub_const u u (by simpa using h)
    refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
    have : S.ex Z s = S.ex Z u * S.ex Z (s - u) := by rw [← S.toLG.ex_add]; congr 1; ring
    simp only [this, mul_assoc]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => w (x.1 * S.ex Z t, x.2)) (s := Set.univ)
    (x := 0) (y := t) (C := C) (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => b _) convex_univ trivial trivial
  simpa [S.toLG.ex_zero] using this
theorem sum_inner_derivative_eq_zero {w : Frm G Gf ι} (sm : IsSmoothForm₂ S w) (E : ι → Matrix (Finset ι) (Finset ι) ℝ) (φ : Finset ι → ContinuousL2Space g)
    (hφ : ∀ P x, (φ P).1 x = w (g.e x) P) (b : ∀ j, IsBoundedForm₂ (dRight S (S.Y j) w))
    (e0 : ∀ x, ∑ j, complexify₂ (E j)ᵀ *ᵥ dRight S (S.Y j) w x = 0) (u : Finset ι → g.π.E) (su : ∀ P, S.SmV g.π1 (u P)) :
    ∑ Q, ∑ j, ∑ P, ((E j P Q : ℝ) : ℂ) * inner ℂ (continuousL2ToHilbert g (φ P)) (S.DL g.π1 (S.Y j) (u Q)) = 0 := by
  choose C hC using b
  let rr : ι → ℝ → g.H := fun j t => g.j1 (S.ex (S.Y j) t)
  have hd : ∀ j Q, HasDerivAt (fun t => g.π.ρ (rr j t) (u Q)) (S.DL g.π1 (S.Y j) (u Q)) 0 := fun j Q => by
    have h := UnitaryBaseChange.IsLocallySmoothRestriction.hL (L := S.toLG) (φ := fun x => g.π1.ρ x (u Q)) (su Q) (S.Y j) 1
    have h' : DifferentiableAt ℝ (fun t => g.π1.ρ (S.ex (S.Y j) t) (u Q)) 0 := by simpa using h.differentiableAt
    exact h'.hasDerivAt
  have hi : ∀ j P Q, HasDerivAt (fun t => inner ℂ (continuousL2ToHilbert g (φ P)) (g.π.ρ (rr j t) (u Q)))
      (inner ℂ (continuousL2ToHilbert g (φ P)) (S.DL g.π1 (S.Y j) (u Q))) 0 := fun j P Q =>
    ((innerSL ℂ (continuousL2ToHilbert g (φ P))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd j Q)
  let Ψ : ℝ → ℂ := fun t => ∑ Q, ∑ j, ∑ P, ((E j P Q : ℝ) : ℂ) * inner ℂ (continuousL2ToHilbert g (φ P)) (g.π.ρ (rr j t) (u Q))
  have dΨ : HasDerivAt Ψ (∑ Q, ∑ j, ∑ P, ((E j P Q : ℝ) : ℂ) * inner ℂ (continuousL2ToHilbert g (φ P)) (S.DL g.π1 (S.Y j) (u Q))) 0 :=
    HasDerivAt.fun_sum fun Q _ => HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun P _ => (hi j P Q).const_mul _
  rw [hasDerivAt_iff_tendsto_slope_zero] at dΨ
  let f : ℝ → Finset ι → ContinuousL2Space g := fun t Q => ∑ j, ∑ P, ((E j P Q * t⁻¹ : ℝ) : ℂ) • (rC g (rr j (-t)) (φ P) - φ P)
  have hv : ∀ t Q x, (f t Q).1 x = ∑ j, ∑ P, ((E j P Q * t⁻¹ : ℝ) : ℂ) *
      (w ((g.e x).1 * S.ex (S.Y j) (-t), (g.e x).2) P - w (g.e x) P) := fun t Q x => by
    have c1 : ∀ (h : g.H) (ψ : ContinuousL2Space g) x, (rC g h ψ).1 x = ψ.1 (x * h) := fun _ _ _ => rfl
    simp only [f, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      AddSubgroupClass.coe_sub, Pi.sub_apply, c1, hφ, rr, e_j1, smul_eq_mul]
  have hz : ∀ Q, Tendsto (fun t => continuousL2ToHilbert g (f t Q)) (𝓝[≠] 0) (𝓝 0) := fun Q => by
    refine tendsto_jC_zero_of_bounded g (C := ∑ j, ∑ P, |E j P Q| * C j) (fun t ht x => ?_) (fun x => ?_)
    · rw [hv]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_))
      have h1 := lip sm (fun x => hC j x) (g.e x) (-t)
      have h2 : ‖w ((g.e x).1 * S.ex (S.Y j) (-t), (g.e x).2) P - w (g.e x) P‖ ≤ C j * |t| := by
        rw [abs_neg] at h1
        exact (norm_le_pi_norm (w ((g.e x).1 * S.ex (S.Y j) (-t), (g.e x).2) - w (g.e x)) P).trans h1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv]
      have ht' : 0 < |t| := abs_pos.2 ht
      calc |E j P Q| * |t|⁻¹ * _ ≤ |E j P Q| * |t|⁻¹ * (C j * |t|) := by gcongr
        _ = |E j P Q| * C j := by field_simp
    · have hF : ∀ j P, HasDerivAt (fun t => w ((g.e x).1 * S.ex (S.Y j) (-t), (g.e x).2) P)
          (-(dRight S (S.Y j) w (g.e x) P)) 0 := fun j P => by
        have h := ((sm (g.e x).2).app P).hR (S.Y j) (g.e x).1
        have h2 := h.scomp_of_eq 0 (hasDerivAt_neg 0) (by simp)
        have e : UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y j) (fun y => w (y, (g.e x).2) P) (g.e x).1 = dRight S (S.Y j) w (g.e x) P := by
          have := ((hasDerivAt_pi.1 ((sm (g.e x).2).hR (S.Y j) (g.e x).1)) P).deriv
          exact this
        rw [e] at h2
        simpa [Function.comp_def] using h2
      have : Tendsto (fun t => ∑ j, ∑ P, ((E j P Q : ℝ) : ℂ) *
          (t⁻¹ • (w ((g.e x).1 * S.ex (S.Y j) (-(0 + t)), (g.e x).2) P - w ((g.e x).1 * S.ex (S.Y j) (-0), (g.e x).2) P)))
          (𝓝[≠] 0) (𝓝 (∑ j, ∑ P, ((E j P Q : ℝ) : ℂ) * (-(dRight S (S.Y j) w (g.e x) P)))) :=
        tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun P _ =>
          ((hasDerivAt_iff_tendsto_slope_zero.1 (hF j P))).const_mul _
      have z : ∑ j, ∑ P, ((E j P Q : ℝ) : ℂ) * (-(dRight S (S.Y j) w (g.e x) P)) = 0 := by
        have := congrFun (e0 (g.e x)) Q
        simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Pi.zero_apply] at this
        simp only [mul_neg, Finset.sum_neg_distrib, this, neg_zero]
      rw [z] at this
      refine this.congr fun t => ?_
      rw [hv]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P _ => ?_
      simp only [zero_add, neg_zero, S.toLG.ex_zero, mul_one, Prod.mk.eta, Complex.real_smul]
      push_cast; ring
  have hadj : ∀ j t (a b : g.π.E), inner ℂ (g.π.ρ (rr j (-t)) a) b = inner ℂ a (g.π.ρ (rr j t) b) := fun j t a b => by
    have e : rr j t * rr j (-t) = 1 := by
      simp only [rr, ← map_mul, ← S.toLG.ex_add, add_neg_cancel, S.toLG.ex_zero, map_one]
    have : g.π.ρ (rr j t) (g.π.ρ (rr j (-t)) a) = a := by
      rw [← g.π.mul, e, g.π.one]
    rw [← LinearIsometryEquiv.inner_map_map (g.π.ρ (rr j t)) (g.π.ρ (rr j (-t)) a) b, this]
  have h0 : ∀ j (a : g.π.E), g.π.ρ (rr j 0) a = a := fun j a => by
    simp only [rr, S.toLG.ex_zero, map_one]; rfl
  have hs : ∀ t : ℝ, t⁻¹ • (Ψ (0 + t) - Ψ 0) = ∑ Q, inner ℂ (continuousL2ToHilbert g (f t Q)) (u Q) := fun t => by
    simp only [Ψ, zero_add, h0, f, continuousL2ToHilbert, map_sum, map_smul, map_sub, sum_inner, inner_smul_left, inner_sub_left, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P _ => ?_
    have e1 : EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) (EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) (rr j (-t)) (φ P)) = g.π.ρ (rr j (-t)) (continuousL2ToHilbert g (φ P)) :=
      (rho_j g _ _).symm
    rw [e1, hadj]
    simp only [Complex.real_smul, Complex.conj_ofReal]
    push_cast; ring
  have lim : Tendsto (fun t => ∑ Q, inner ℂ (continuousL2ToHilbert g (f t Q)) (u Q)) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t => ∑ Q, inner ℂ (continuousL2ToHilbert g (f t Q)) (u Q)) (𝓝[≠] 0) (𝓝 (∑ Q, inner ℂ (0 : g.π.E) (u Q))) :=
      tendsto_finsetSum _ fun Q _ => (hz Q).inner tendsto_const_nhds
    simpa using this
  exact tendsto_nhds_unique (dΨ.congr hs) lim
end harm
end ConjugateHodgeStar
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConjugateHodgeStar
section harm
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}
  {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ] {M : AutomorphicComparison.Rp Gf}
variable (S g) in
def LastC (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) : Prop :=
  ∀ v : Finset ι → g.π.E, (∀ P, v P ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2) → (∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap v = v) →
    (∀ u : Finset ι → g.π.E, (∀ P, S.SmV g.π1 (u P)) → (∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap u = u) →
      ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (eps ℂ j) 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0 ∧
      ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (eps ℂ j)ᵀ 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0) →
    ∃ y, ∀ P, i y (P, default) = v P
theorem conv_sum (B : ι → Matrix (Finset ι) (Finset ι) ℝ) (v : Finset ι → g.π.E) (D : ι → Finset ι → g.π.E) :
    ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (complexify₂ (B j)) 1 fun Q => D j Q) P) =
      ∑ Q, ∑ j, ∑ P, ((B j P Q : ℝ) : ℂ) * inner ℂ (v P) (D j Q) := by
  simp only [Finset.sum_apply, matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right, Module.End.one_apply,
    Matrix.map_apply]
  rw [Finset.sum_congr rfl fun P _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun Q _ => Finset.sum_comm
theorem harm_of {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι} (lc : LastC S g i)
    (hr : ∀ y P, Repr g (i y (P, default)) fun x => h y x P) {L : ArithmeticGroupCohomology.Level ℂ Gf} (ol : OpenLev L) {w : Frm G Gf ι}
    (hw : Form S (latticeImage g) L w) (b : ∀ j, IsBoundedForm₂ (dRight S (S.Y j) w)) (d : dExt S w = 0) (d' : dCod S w = 0)
    (r : ∀ P, ∃ v, Repr g v fun x => w x P) : ∃ y, h y = w := by
  choose v hv using r
  choose φ e p using hv
  have ev : ∀ P, v P = continuousL2ToHilbert g (φ P) := fun P => (e P).symm
  suffices hs : (∀ P, v P ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2) ∧ (∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap v = v) ∧
      ∀ u : Finset ι → g.π.E, (∀ P, S.SmV g.π1 (u P)) →
      ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (eps ℂ j) 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0 ∧
      ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (eps ℂ j)ᵀ 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0 by
    obtain ⟨y, hy⟩ := lc v hs.1 hs.2.1 fun u su _ => hs.2.2 u su
    refine ⟨y, ?_⟩
    funext x P
    have a : Repr g (i y (P, default)) fun x => w x P := by rw [hy P]; exact ⟨φ P, e P, p P⟩
    exact congrFun (repr_uniq g (hr y P) a) x
  refine ⟨fun P => ?_, fun k hk => ?_, fun u su => ⟨?_, ?_⟩⟩
  · obtain ⟨_, J₀, o, _, q, c⟩ := ol
    show ∀ᶠ u in 𝓝 (1 : Gf), g.π.ρ (g.j2 u) (v P) = v P
    filter_upwards [o.mem_nhds (one_mem J₀)] with u hu
    rw [ev, rho_j]
    congr 1
    refine Subtype.ext (funext fun x => ?_)
    show (φ P).1 (x * g.j2 u) = (φ P).1 x
    have := hw.1.lev ⟨u, q hu⟩ (g.e x)
    rw [c u hu] at this
    have t2 : w ((g.e x).1, (g.e x).2 * u) = w (g.e x) := by simpa using this
    rw [p, p, e_j2]
    show w ((g.e x).1, (g.e x).2 * u) P = w (g.e x) P
    rw [t2]
  · funext P
    have h1 : matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap v P =
        continuousL2ToHilbert g (∑ Q, (complexify₂ (Lam (S.adp k)) P Q) • rC g (g.j1 k) (φ Q)) := by
      simp only [matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, continuousL2ToHilbert, map_sum, map_smul]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [ev]
      exact congrArg _ (rho_j g _ _)
    rw [h1, ev]
    congr 1
    refine Subtype.ext (funext fun x => ?_)
    have c1 : ∀ (h : g.H) (ψ : ContinuousL2Space g) x, (rC g h ψ).1 x = ψ.1 (x * h) := fun _ _ _ => rfl
    have := congrFun (hw.1.eqK k hk (g.e x)) P
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, c1, p, e_j1, smul_eq_mul]
    simpa [Matrix.mulVec, dotProduct] using this
  · have h1 := sum_inner_derivative_eq_zero hw.2 (fun j => eps ℝ j) φ p b (fun x => ?_) u su
    · have h2 := conv_sum (fun j => eps ℝ j) v fun j Q => S.DL g.π1 (S.Y j) (u Q)
      simp only [← eps_complex_eq_complexify] at h2
      rw [h2]
      simpa only [ev] using h1
    · have := congrFun d' x
      simp only [dCod, Pi.zero_apply, neg_eq_zero, eps_transpose_eq_cpx] at this
      exact this
  · have h1 := sum_inner_derivative_eq_zero hw.2 (fun j => (eps ℝ j)ᵀ) φ p b (fun x => ?_) u su
    · have h2 := conv_sum (fun j => (eps ℝ j)ᵀ) v fun j Q => S.DL g.π1 (S.Y j) (u Q)
      simp only [← eps_transpose_eq_cpx] at h2
      rw [h2]
      simpa only [ev] using h1
    · have := congrFun d x
      simp only [dExt, Pi.zero_apply, eps_complex_eq_complexify] at this
      simpa only [Matrix.transpose_transpose] using this
def cjC (φ : ContinuousL2Space g) : ContinuousL2Space g := ⟨fun x => conj (φ.1 x), by
  obtain ⟨a, b, c, d⟩ := φ.2
  refine ⟨Complex.continuous_conj.comp a, fun γ hγ x => by simp only [b γ hγ x], ?_, fun U hU ν E q x => ?_⟩
  · exact c.congr_norm (Complex.continuous_conj.comp a).aestronglyMeasurable (.of_forall fun x => by simp)
  · rw [integral_conj, d U hU ν E q x, map_zero]⟩
theorem repr_J (st : Matrix (Finset ι) (Finset ι) ℝ) {c : Frm G Gf ι} (r : ∀ Q, ∃ v, Repr g v fun x => c x Q) (P : Finset ι) :
    ∃ v, Repr g v fun x => J st c x P := by
  choose v hv using r
  choose φ e p using hv
  refine ⟨continuousL2ToHilbert g (∑ Q, ((st P Q : ℝ) : ℂ) • cjC (φ Q)), _, rfl, fun x => ?_⟩
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, J, conjStarVec_apply, cjC,
    p, Matrix.mulVec, dotProduct, cj, Matrix.map_apply]
theorem repr_cpt {L : ArithmeticGroupCohomology.Level ℂ Gf} (cl : CuspLev L g) {c : Frm G Gf ι} (hc : IsEquivariantForm₃ S (latticeImage g) L c) (ct : Continuous c)
    (b : IsBoundedForm₂ c) (P : Finset ι) : ∃ v, Repr g v fun x => c x P := by
  obtain ⟨B, hB⟩ := b
  have ct' : Continuous fun x => c x P := (continuous_apply P).comp ct
  have iv : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x := hc.inv
  have m : (fun x => c (g.e x) P) ∈ SymplecticTransfer.C2 g.Γ g.𝒩 g.μ g.D := by
    have : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
    refine ⟨ct'.comp g.e.continuous, fun γ hγ x => ?_, ?_, cl _ ct' (fun γ h x => ?_) (fun u x => ?_)⟩
    · show c (g.e (γ * x)) P = c (g.e x) P
      have hm : g.e γ ∈ latticeImage g := ⟨γ, hγ, rfl⟩
      rw [map_mul, iv _ hm]
    · refine MemLp.of_bound (ct'.comp g.e.continuous).aestronglyMeasurable B (.of_forall fun x => ?_)
      exact (norm_le_pi_norm _ P).trans (hB _)
    · rw [iv γ h]
    · have := congrFun (hc.lev u x) P
      simpa using this
  exact ⟨_, ⟨_, m⟩, rfl, fun x => rfl⟩
end harm
section pairing
variable {G Gf ι : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Fintype ι] [LinearOrder ι]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {g : Glob G Gf}
def HasBoundedPairing₂ (g : Glob G Gf) (a b : Frm G Gf ι) : Prop := Continuous a ∧ Continuous b ∧ ∃ C, ∀ x, ‖pair (a x) (b x)‖ ≤ C
theorem pi2_int {a b : Frm G Gf ι} (h : HasBoundedPairing₂ g a b) :
    Integrable (fun x => ∑ P, a (g.e x) P * conj (b (g.e x) P)) (g.μ.restrict g.D) := by
  obtain ⟨ca, cb, C, hC⟩ := h
  have : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) C (.of_forall fun x => hC _)
  refine continuous_finsetSum _ fun P _ => ?_
  exact (((continuous_apply P).comp ca).comp g.e.continuous).mul
    (Complex.continuous_conj.comp (((continuous_apply P).comp cb).comp g.e.continuous))
theorem formInnerProduct_smul_add_left {a a' b : Frm G Gf ι} (s : ℂ) (h : HasBoundedPairing₂ g a b) (h' : HasBoundedPairing₂ g a' b) :
    formInnerProduct₂ g (s • a + a') b = s * formInnerProduct₂ g a b + formInnerProduct₂ g a' b := by
  simp only [formInnerProduct₂]
  rw [← integral_const_mul, ← integral_add ((pi2_int h).const_mul s) (pi2_int h')]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem formInnerProduct_conj_symm₃ (a b : Frm G Gf ι) : formInnerProduct₂ g b a = conj (formInnerProduct₂ g a b) := by
  simp only [formInnerProduct₂]
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun P _ => mul_comm _ _
theorem pi2_of_bdd {a b : Frm G Gf ι} (ca : Continuous a) (cb : Continuous b) (ba : IsBoundedForm₂ a) (bb : IsBoundedForm₂ b) : HasBoundedPairing₂ g a b := by
  obtain ⟨A, hA⟩ := ba
  obtain ⟨B, hB⟩ := bb
  refine ⟨ca, cb, ∑ _P : Finset ι, A * B, fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)⟩
  rw [norm_mul, RCLike.norm_conj]
  have h1 := (norm_le_pi_norm (a x) P).trans (hA x)
  have h2 := (norm_le_pi_norm (b x) P).trans (hB x)
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
end pairing
end ConjugateHodgeStar
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConjugateHodgeStar
section main
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}
  {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ] {M : AutomorphicComparison.Rp Gf}
structure Env (S : Sym G A ι κ) (g : Glob G Gf) (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (h : M.Y →ₗ[ℂ] Frm G Gf ι) : Prop where
  hr : HarmonicRepresentative (S := S) g i h
  bd : ∀ y, IsBoundedForm₂ (h y)
  dec : ∀ Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormDecay g C → ∀ y, C.Dec (h y)
  dR : ∀ y Z, IsBoundedForm₂ (dRight S Z (h y))
  deg : ∀ y k, ∃ y', h y' = fun x P => if P.card = k then h y x P else 0
  iso : ∀ L y, IsIsotypicVector L M y ↔ Form S (latticeImage g) L (h y)
  hk : ∀ (t : MonoidAlgebra ℂ Gf) y, h (M.π.asAlgebraHom t y) = heckeAction₂ t (h y)
  last : LastC S g i
variable {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι} {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ}
  {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem form0 {Γ : Subgroup (G × Gf)} {c : Frm G Gf ι} (hc : Form S Γ L c) : IsContinuousForm S Γ L c :=
  ⟨hc.1, fun y => (hc.2 y).cont⟩
theorem cont_form (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {Γ : Subgroup (G × Gf)} (ol : OpenLev L) {c : Frm G Gf ι} (hc : Form S Γ L c) :
    Continuous c :=
  (CA G A ι κ Gf S hLG Γ L).2.2.1 ol c (form0 hc)
theorem J_harm (ev : Env S g i h) (hst : StD st s) (ol : OpenLev L) {y : M.Y} (hy : Form S (latticeImage g) L (h y)) :
    ∃ y', h y' = J st (h y) := by
  have e : ∀ Z, dRight S Z (J st (h y)) = J st (dRight S Z (h y)) := fun Z => funext (dRight_conjStar hy.2 Z)
  exact harm_of ev.last ev.hr.rep (openLev_dl ol) (J_form hst ol.1 hy) (fun j => by rw [e]; exact J_bdd (ev.dR y _))
    (J_closed hst hy.2 (ev.hr.cl y).2) (J_coclosed hst hy.2 (ev.hr.cl y).1) (repr_J st fun Q => ⟨_, ev.hr.rep y Q⟩)
theorem cpt_zero {Γ : Subgroup (G × Gf)} : HasCompactSupportMod Γ (0 : Frm G Gf ι) :=
  ⟨∅, isCompact_empty, fun x hx => (hx rfl).elim⟩
theorem comp_rep (CA : Calc) (FL : GeodesicActionProperties) (ID : EulerPoincareHomotopicToIdentity) (SM : SmoothingOperatorProperties) (DE : DecayingFormsCompactDifferential) (hLG : HasCompactOpenSubgroupBasis Gf) [IsTwoSidedHaarMeasure g.μG]
    (ev : Env S g i h) {Φ} (hΦ : EulerPoincareKernel S g.μG Φ) (fix : ∀ y, smoothingOperator g.μG Φ (h y) = h y) {Kf m} (C : Cusps S (latticeImage g) Kf m)
    (hA : SmoothedCuspFormDecay g C) (ol : OpenLev L) (hK : L.K ≤ Kf) {y : M.Y} (hf : Form S (latticeImage g) L (h y)) {k : ℕ} (hd : HasDegree₂ k (h y)) :
    ∃ β₀, Form S (latticeImage g) L β₀ ∧ HasDegree₂ k β₀ ∧ HasCompactSupportMod (latticeImage g) β₀ ∧ dExt S β₀ = 0 ∧ formInnerProduct₂ g β₀ (h y) = formInnerProduct₂ g (h y) (h y) := by
  have e0 : HasCompactSupportMod (latticeImage g) (dExt S (h y)) := by rw [(ev.hr.cl y).1]; exact cpt_zero
  obtain ⟨β₀, γ, fb, db, cb, fγ, bγ, eq⟩ := DE CA FL SM ID G A ι κ Gf S hLG g.μG Φ hΦ (latticeImage g) L Kf m C hK ol (h y) k hf hd
    (ev.dec Kf m C hA y) e0
  rw [Function.iterate_fixed (fix y) m] at eq
  have s0 := SM ID G A ι κ Gf S hLG g.μG
  have s1 := s0.1 Φ hΦ (latticeImage g) L
  have hf' := (s1.1 γ fγ).1
  have c0 := CA G A ι κ Gf S hLG (latticeImage g) L
  have c1 := c0.2.1 _ hf'
  have e1 : β₀ = (-1 : ℂ) • dExt S (smoothingOperator g.μG Φ γ) + h y := by rw [eq]; simp [sub_eq_add_neg, add_comm]
  have l := c0.1 _ _ (-1) c1.1 hf
  have bd : IsBoundedForm₂ (dExt S (smoothingOperator g.μG Φ γ)) := by
    obtain ⟨Q, Cn, _, hb⟩ := s1.2
    obtain ⟨B, hB⟩ := bγ
    exact ⟨Cn * B, fun x => (hb γ fγ.2 x B fun q _ => hB _).2⟩
  refine ⟨β₀, fb, db, cb, ?_, ?_⟩
  · rw [e1, l.2.1, c1.2.2.1, (ev.hr.cl y).1]; simp
  · have ct := cont_form CA hLG ol hf
    have cd := cont_form CA hLG ol c1.1
    rw [e1, formInnerProduct_smul_add_left (-1) (pi2_of_bdd cd ct bd (ev.bd y)) (pi2_of_bdd ct ct (ev.bd y) (ev.bd y)),
      s0.2.1 Φ hΦ g L rfl ol γ (h y) fγ bγ hf (ev.bd y) (ev.dR y) (ev.hr.cl y).2]
    simp
theorem J_part (hst : StD st s) {k : ℕ} (hk : k ≤ Fintype.card ι) (v : Finset ι → ℂ) {P : Finset ι}
    (hP : P.card = Fintype.card ι - k) : conjugateStarMap st v P = conjugateStarMap st (fun Q => if Q.card = k then v Q else 0) P := by
  simp only [conjStarVec_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases e : st P Q = 0
  · simp [e]
  · have q : Q.card = k := by
      have h1 := hst.supp P Q e
      rw [h1, Finset.card_compl] at hP
      have := Finset.card_le_univ Q
      omega
    simp [cj, q]
theorem formInnerProduct_zero_right₃ (β : Frm G Gf ι) : formInnerProduct₂ g β 0 = 0 := by simp [formInnerProduct₂]
theorem inj_core (CA : Calc) (FL : GeodesicActionProperties) (ID : EulerPoincareHomotopicToIdentity) (SM : SmoothingOperatorProperties) (DE : DecayingFormsCompactDifferential) (hLG : HasCompactOpenSubgroupBasis Gf) [IsTwoSidedHaarMeasure g.μG]
    (ev : Env S g i h) (hst : StD st s) {Φ} (hΦ : EulerPoincareKernel S g.μG Φ) (fix : ∀ y, smoothingOperator g.μG Φ (h y) = h y) {Kf m}
    (C : Cusps S (latticeImage g) Kf m) (hA : SmoothedCuspFormDecay g C) (ol : OpenLev L) (hK : L.K ≤ Kf) (y : M.Y) (hy : IsIsotypicVector L M y)
    (hx : IsExactForm₂ S (latticeImage g) L (h y)) : y = 0 := by
  obtain ⟨β, fβ, dβ⟩ := hx
  have hz : h y = 0 := by
    funext x P
    obtain ⟨yk, hk⟩ := ev.deg y P.card
    have c0 := CA G A ι κ Gf S hLG (latticeImage g) L
    have fy := (ev.iso L y).1 hy
    have fk : Form S (latticeImage g) L (h yk) := by rw [hk]; exact (c0.2.1 _ fy).2.2.2.2.2.2.1 _
    have dk : HasDegree₂ P.card (h yk) := fun x Q hQ => by rw [hk]; simp [hQ]
    obtain ⟨y', e'⟩ := J_harm ev hst ol fk
    have f' : Form S (latticeImage g) (dl L) (h y') := by rw [e']; exact J_form hst ol.1 fk
    have dg : HasDegree₂ (Fintype.card ι - P.card) (h y') := by rw [e']; exact J_phiModuleDegree hst dk
    have ol' := openLev_dl ol
    obtain ⟨β₀, fb, db, cb, cl, ip⟩ := comp_rep CA FL ID SM DE hLG ev hΦ fix C hA ol' hK f' dg
    have fφ : Form S (latticeImage g) L (J stᵀ β₀) := by
      have := J_form hst.tr ol'.1 fb
      rwa [dualLevel_dualLevel] at this
    have z1 : formInnerProduct₂ g (h y) (J stᵀ β₀) = 0 := by
      have := (c0.2.2.2 g rfl ol).1 β _ fβ fφ (Or.inr (J_cpt cb))
      rw [dβ] at this
      rw [this, J_coclosed hst.tr fb.2 cl, formInnerProduct_zero_right₃]
    have z2 : formInnerProduct₂ g (J st (h y)) β₀ = 0 := by rw [formInnerProduct_conjStar, z1, map_zero]
    have z3 : formInnerProduct₂ g (J st (h y)) β₀ = formInnerProduct₂ g (h y') β₀ := by
      rw [e']
      simp only [formInnerProduct₂]
      refine integral_congr_ae (.of_forall fun z => Finset.sum_congr rfl fun Q _ => ?_)
      by_cases q : Q.card = Fintype.card ι - P.card
      · have := J_part hst (Finset.card_le_univ P) (h y (g.e z)) q
        simp only [J, hk]
        rw [this]
      · simp [db _ Q q]
    have z4 : formInnerProduct₂ g (h y') (h y') = 0 := by
      rw [z3, formInnerProduct_conj_symm₃, ip] at z2
      simpa using z2
    have z5 : h y' = 0 := ((CA G A ι κ Gf S hLG (latticeImage g) (dl L)).2.2.2 g rfl ol').2 _ (form0 f') (ev.bd y') z4
    have z6 : h yk = 0 := by
      have := J_tr hst (h yk)
      rw [← e', z5] at this
      rw [← this]; funext x; simp [J]
    have := congrFun (congrFun hk x) P
    rw [z6] at this
    simpa using this.symm
  exact ev.hr.inj (by rw [hz, map_zero])
theorem env_of_harmonicRepresentative (H : DeRhamInputs₂) (hLG : HasCompactOpenSubgroupBasis Gf) (w : S.CoefficientSystem δ) {s₀ I} (hw : ∀ x, w.W x = 1) (hS : g.SmoothedCuspFormsBounded₃ S) (hH : IsHarm g w s₀ M i I)
    (hh : HarmonicRepresentative (S := S) g i h) : Env S g i h ∧ ∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) →
      ∀ y, smoothingOperator g.μG Φ (h y) = h y := by
  obtain ⟨EA, ST, CA, FL, SM, DE, DU, HR, HO⟩ := H
  obtain ⟨h₀, r0, bd, dR, ⟨V, o, kV, fx⟩, dg, iso, hk, lc⟩ := HR EA CA SM G A ι κ Gf S hLG δ w g _ M i I hw hS hH
  have e : h = h₀ := LinearMap.ext fun y => by
    funext x P
    exact congrFun (repr_uniq g (hh.rep y P) (r0.rep y P)) x
  subst e
  exact ⟨⟨hh, fun y => (bd y).1, fun Kf m C hA y => (bd y).2 Kf m C hA, dR, dg, iso, hk, lc⟩, V, o, kV, fx⟩
theorem star_of (H : Star) (ι : Type) [Fintype ι] [LinearOrder ι] : ∃ (st : Matrix (Finset ι) (Finset ι) ℝ) (s : ℝ), StD st s := by
  obtain ⟨st, a, b, c, s, d, e⟩ := H ι
  exact ⟨st, s, a, b, c, d, fun i => (e i).1, fun i => (e i).2⟩
end main
end ConjugateHodgeStar
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConjugateHodgeStar
section main
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}
  {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ] {M : AutomorphicComparison.Rp Gf}
  {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem pi2_cpt {a b : Frm G Gf ι} (ca : Continuous a) (cb : Continuous b) (ia : ∀ γ ∈ latticeImage g, ∀ x, a (γ * x) = a x)
    (ib : ∀ γ ∈ latticeImage g, ∀ x, b (γ * x) = b x) (cs : HasCompactSupportMod (latticeImage g) a ∨ HasCompactSupportMod (latticeImage g) b) : HasBoundedPairing₂ g a b := by
  have cf : Continuous fun x => pair (a x) (b x) := by
    refine continuous_finsetSum _ fun P _ => ?_
    exact ((continuous_apply P).comp ca).mul (Complex.continuous_conj.comp ((continuous_apply P).comp cb))
  obtain ⟨Q, hQ, sQ⟩ : ∃ Q, IsCompact Q ∧ ∀ x, pair (a x) (b x) ≠ 0 → ∃ γ ∈ latticeImage g, ∃ q ∈ Q, x = γ * q := by
    rcases cs with ⟨Q, hQ, s⟩ | ⟨Q, hQ, s⟩
    · exact ⟨Q, hQ, fun x hx => s x fun z => hx (by simp [pair, z])⟩
    · exact ⟨Q, hQ, fun x hx => s x fun z => hx (by simp [pair, z])⟩
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨ca, cb, max C 0, fun x => ?_⟩
  by_cases z : pair (a x) (b x) = 0
  · simp [z]
  · obtain ⟨γ, hγ, q, hq, rfl⟩ := sQ x z
    rw [ia γ hγ, ib γ hγ]
    exact (hC q hq).trans (le_max_left _ _)
theorem formInnerProduct_sum_smul_right₂ {α : Type} (T : Finset α) (ψ : Frm G Gf ι) (c : α → Frm G Gf ι) (a : α → ℂ) (h2 : ∀ q ∈ T, HasBoundedPairing₂ g ψ (c q)) :
    formInnerProduct₂ g ψ (∑ q ∈ T, a q • c q) = ∑ q ∈ T, conj (a q) * formInnerProduct₂ g ψ (c q) := by
  simp only [formInnerProduct₂]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun q hq => (pi2_int (h2 q hq)).const_mul _]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun P _ => by ring
theorem formInnerProduct_translate_right₂ {ψ f : Frm G Gf ι} (iψ : ∀ γ ∈ latticeImage g, ∀ x, ψ (γ * x) = ψ x) (iF : ∀ γ ∈ latticeImage g, ∀ x, f (γ * x) = f x)
    (lv : ∀ (u : L.K) (x : G × Gf), ψ (x.1, x.2 * u) = (L.χ u : ℂ) • ψ x) (u : L.K) :
    formInnerProduct₂ g ψ (fun x => f (x.1, x.2 * u)) = ((L.χ u⁻¹ : ℂˣ) : ℂ) * formInnerProduct₂ g ψ f := by
  let F : g.H → ℂ := fun x => ∑ P, ψ ((g.e x).1, (g.e x).2 * (u⁻¹ : L.K)) P * conj (f (g.e x) P)
  have hF : ∀ γ ∈ g.Γ, ∀ x, F (γ * x) = F x := fun γ hγ x => by
    have hm : g.e γ ∈ latticeImage g := ⟨γ, hγ, rfl⟩
    have e1 : ((g.e (γ * x)).1, (g.e (γ * x)).2 * (u⁻¹ : L.K)) = g.e γ * ((g.e x).1, (g.e x).2 * (u⁻¹ : L.K)) := by
      rw [map_mul]; ext <;> simp [mul_assoc]
    simp only [F]
    rw [e1, iψ _ hm, map_mul, iF _ hm]
  have := SymplecticTransfer.WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right g.hD hF (g.j2 u)
  have l1 : ∀ x, F (x * g.j2 u) = ∑ P, ψ (g.e x) P * conj (f ((g.e x).1, (g.e x).2 * u) P) := fun x => by
    simp only [F, e_j2]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp
  have l2 : ∀ x, F x = ((L.χ u⁻¹ : ℂˣ) : ℂ) * ∑ P, ψ (g.e x) P * conj (f (g.e x) P) := fun x => by
    simp only [F, lv, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
  simp only [l1, l2] at this
  rw [integral_const_mul] at this
  exact this
theorem avg (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) (ev : Env S g i h) (ol : OpenLev L) (cK : IsCompact (L.K : Set Gf)) (hM : IsSmoothAdmissibleUnitarisable M)
    {ψ : Frm G Gf ι} (fψ : Form S (latticeImage g) L ψ) (bψ : IsBoundedForm₂ ψ) (hz : ∀ y, IsIsotypicVector L M y → formInnerProduct₂ g ψ (h y) = 0) (y : M.Y) :
    formInnerProduct₂ g ψ (h y) = 0 := by
  obtain ⟨nrm, J₀, o, c, q, e⟩ := id ol
  let U : Subgroup Gf :=
    { carrier := {u | M.π u y = y}
      mul_mem' := fun {a b} ha hb => by
        show M.π (a * b) y = y
        rw [map_mul, Module.End.mul_apply, show M.π b y = y from hb, show M.π a y = y from ha]
      one_mem' := by show M.π 1 y = y; rw [map_one]; rfl
      inv_mem' := fun {u} ha => by
        have : M.π u⁻¹ (M.π u y) = y := by rw [← Module.End.mul_apply, ← map_mul]; simp
        rwa [show M.π u y = y from ha] at this }
  have oU : IsOpen (U : Set Gf) := hM.1 y
  let W : Subgroup Gf := J₀ ⊓ U
  have oW : IsOpen (W : Set Gf) := o.inter oU
  have cW : IsCompact (W : Set Gf) :=
    c.of_isClosed_subset (Subgroup.isClosed_of_isOpen W oW) Set.inter_subset_left
  have olW : OpenLev (ArithmeticGroupCohomology.Level.triv ℂ W) := ⟨fun _ => by show ‖((1 : ℂˣ) : ℂ)‖ = 1; simp, W, oW, cW, le_rfl, fun _ _ => rfl⟩
  have isoW : IsIsotypicVector (ArithmeticGroupCohomology.Level.triv ℂ W) M y := fun u => by
    have : M.π u y = y := u.2.2
    show M.π u y = ((1 : ℂˣ) : ℂ) • y
    simpa using this
  have fy := (ev.iso _ y).1 isoW
  have cy := cont_form CA hLG olW fy
  have cψ := cont_form CA hLG ol fψ
  have fh : ∀ u, h (M.π u y) = fun x => h y (x.1, x.2 * u) := fun u => funext fun x => ev.hr.eqv u y x
  have p2 : ∀ u, HasBoundedPairing₂ g ψ (h (M.π u y)) := fun u => by
    refine pi2_of_bdd cψ ?_ bψ (ev.bd _)
    rw [fh]
    exact cy.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))
  have : CompactSpace L.K := isCompact_iff_compactSpace.1 cK
  let W' : Subgroup L.K := W.subgroupOf L.K
  have oW' : IsOpen (W' : Set L.K) := by
    rw [Subgroup.coe_subgroupOf]
    exact oW.preimage continuous_subtype_val
  have : Finite (L.K ⧸ W') := Subgroup.quotient_finite_of_isOpen W' oW'
  have := Fintype.ofFinite (L.K ⧸ W')
  let cf : L.K → ℂ := fun u => (((L.χ u)⁻¹ : ℂˣ) : ℂ)
  let a : L.K → M.Y := fun u => cf u • M.π u y
  have aw : ∀ u w : L.K, w ∈ W' → a (u * w) = a u := fun u w hw => by
    have h1 : (w : Gf) ∈ W := Subgroup.mem_subgroupOf.1 hw
    have h2 : L.χ w = 1 := e w.1 h1.1
    have h3 : M.π w y = y := h1.2
    simp only [a, cf, map_mul, h2, mul_one, Subgroup.coe_mul, Module.End.mul_apply, h3]
  have ac : ∀ u u' : L.K, (u : L.K ⧸ W') = u' → a u = a u' := fun u u' hq => by
    have := aw u (u⁻¹ * u') (QuotientGroup.eq.1 hq)
    rw [mul_inv_cancel_left] at this
    exact this.symm
  let z : M.Y := ∑ r : L.K ⧸ W', a r.out
  have iz : IsIsotypicVector L M z := fun v => by
    have s1 : ∀ u, M.π v (a u) = (L.χ v : ℂ) • a (v * u) := fun u => by
      have : ((L.χ v : ℂˣ) : ℂ) * (((L.χ (v * u))⁻¹ : ℂˣ) : ℂ) = (((L.χ u)⁻¹ : ℂˣ) : ℂ) := by
        rw [← Units.val_mul, map_mul, mul_inv, mul_inv_cancel_left]
      show M.π v (cf u • M.π u y) = (L.χ v : ℂ) • (cf (v * u) • M.π (↑(v * u)) y)
      rw [map_smul, smul_smul, show ((L.χ v : ℂˣ) : ℂ) * cf (v * u) = cf u from this, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
    have s2 : ∀ r : L.K ⧸ W', a (v * r.out) = a (v • r).out := fun r => ac _ _ (by
      rw [QuotientGroup.out_eq' (v • r)]
      show v • ((r.out : L.K) : L.K ⧸ W') = v • r
      rw [QuotientGroup.out_eq'])
    simp only [z, map_sum, s1, s2, ← Finset.smul_sum]
    congr 1
    exact Equiv.sum_comp (MulAction.toPerm v) (fun r : L.K ⧸ W' => a r.out)
  have h0 := hz z iz
  have e1 : h z = ∑ r : L.K ⧸ W', cf r.out • h (M.π r.out y) := by simp only [z, a, map_sum, map_smul]
  rw [e1, formInnerProduct_sum_smul_right₂ _ _ _ _ fun r _ => p2 _] at h0
  have e2 : ∀ u : L.K, conj (cf u) * formInnerProduct₂ g ψ (h (M.π u y)) = formInnerProduct₂ g ψ (h y) := fun u => by
    rw [fh, formInnerProduct_translate_right₂ fψ.1.inv ((ev.iso _ y).1 isoW).1.inv fψ.1.lev u]
    have n1 := nrm u
    have hne : ((L.χ u : ℂˣ) : ℂ) ≠ 0 := (L.χ u).ne_zero
    have : conj (cf u) * ((L.χ u⁻¹ : ℂˣ) : ℂ) = 1 := by
      simp only [cf, map_inv, Units.val_inv_eq_inv_val, map_inv₀]
      rw [Complex.inv_eq_conj n1]
      exact inv_mul_cancel₀ ((map_ne_zero _).2 hne)
    rw [← mul_assoc, this, one_mul]
  simp only [e2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
  have hc : ((Fintype.card (L.K ⧸ W') : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_eq_zero.1 h0).resolve_left hc
end main
end ConjugateHodgeStar
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConjugateHodgeStar
section main
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}
  {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ] {M : AutomorphicComparison.Rp Gf}
  {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι} {L : ArithmeticGroupCohomology.Level ℂ Gf}
  {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ}
theorem bdd_cpt {a : Frm G Gf ι} {Γ : Subgroup (G × Gf)} (ca : Continuous a) (ia : ∀ γ ∈ Γ, ∀ x, a (γ * x) = a x)
    (cs : HasCompactSupportMod Γ a) : IsBoundedForm₂ a := by
  obtain ⟨Q, hQ, sQ⟩ := cs
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn ca.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases z : a x = 0
  · simp [z]
  · obtain ⟨γ, hγ, q, hq, rfl⟩ := sQ x z
    rw [ia γ hγ]
    exact (hC q hq).trans (le_max_left _ _)
theorem d0 {ψ : Frm G Gf ι} (sm : IsSmoothForm₂ S ψ) (hd : HasDegree₂ 0 ψ) (d : dExt S ψ = 0) (j : ι) : dRight S (S.Y j) ψ = 0 := by
  have z : ∀ i T x, T ≠ ∅ → dRight S (S.Y i) ψ x T = 0 := fun i T x hT => by
    have h1 := ((hasDerivAt_pi.1 ((sm x.2).hR (S.Y i) x.1)) T).deriv
    have h2 : (fun t => ψ (x.1 * S.ex (S.Y i) t, x.2) T) = fun _ => 0 :=
      funext fun t => hd _ T (by simpa using hT)
    have h3 : dRight S (S.Y i) ψ x T = UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) (fun y => ψ (y, x.2)) x.1 T := rfl
    rw [h3, ← h1]
    simp only [h2]; simp
  funext x T
  by_cases hT : T = ∅
  · subst hT
    have e := congrFun (congrFun d x) {j}
    simp only [dExt, Finset.sum_apply, Pi.zero_apply, Matrix.mulVec, dotProduct] at e
    have inner : ∀ i, ∑ T, eps ℂ i {j} T * dRight S (S.Y i) ψ x T = eps ℂ i {j} ∅ * dRight S (S.Y i) ψ x ∅ := fun i =>
      Finset.sum_eq_single ∅ (fun T _ hT => by rw [z i T x hT, mul_zero]) (by simp)
    simp only [inner] at e
    have e2 : ∀ i, eps ℂ i {j} (∅ : Finset ι) = if i = j then 1 else 0 := fun i => by
      by_cases q : i = j
      · subst q; simp [eps]
      · have : ¬ (j = i) := fun r => q r.symm
        simp [eps, q, this]
    simpa [e2] using e
  · simpa using z j T x hT
theorem form_zero {Γ : Subgroup (G × Gf)} : Form S Γ L (0 : Frm G Gf ι) :=
  ⟨⟨fun k _ x => by simp, fun _ _ _ => rfl, fun u x => by simp⟩, fun y => UnitaryBaseChange.smooth_const_lieGroup _⟩
theorem cod_zero : dCod S (0 : Frm G Gf ι) = 0 := by
  funext x
  simp [dCod, dRight]
variable (S g L) in
def Zs (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) (k : ℕ) : Submodule ℂ (Frm G Gf ι) :=
  have comb : ∀ (a b : Frm G Gf ι) (t : ℂ), (Form S (latticeImage g) L a ∧ HasDegree₂ k a ∧ HasCompactSupportMod (latticeImage g) a ∧ dCod S a = 0) →
      (Form S (latticeImage g) L b ∧ HasDegree₂ k b ∧ HasCompactSupportMod (latticeImage g) b ∧ dCod S b = 0) →
      (Form S (latticeImage g) L (t • a + b) ∧ HasDegree₂ k (t • a + b) ∧ HasCompactSupportMod (latticeImage g) (t • a + b) ∧ dCod S (t • a + b) = 0) := fun a b t ha hb => by
    have l := (CA G A ι κ Gf S hLG (latticeImage g) L).1 a b t ha.1 hb.1
    refine ⟨l.1, fun x P hP => ?_, ?_, ?_⟩
    · simp [ha.2.1 x P hP, hb.2.1 x P hP]
    · obtain ⟨Q, hQ, sQ⟩ := ha.2.2.1
      obtain ⟨Q', hQ', sQ'⟩ := hb.2.2.1
      refine ⟨Q ∪ Q', hQ.union hQ', fun x hx => ?_⟩
      by_cases z : a x = 0
      · have : b x ≠ 0 := fun z' => hx (by simp [z, z'])
        obtain ⟨γ, hγ, q, hq, e⟩ := sQ' x this
        exact ⟨γ, hγ, q, Or.inr hq, e⟩
      · obtain ⟨γ, hγ, q, hq, e⟩ := sQ x z
        exact ⟨γ, hγ, q, Or.inl hq, e⟩
    · rw [l.2.2, ha.2.2.2, hb.2.2.2]; simp
  have zero : Form S (latticeImage g) L (0 : Frm G Gf ι) ∧ HasDegree₂ k (0 : Frm G Gf ι) ∧ HasCompactSupportMod (latticeImage g) (0 : Frm G Gf ι) ∧ dCod S (0 : Frm G Gf ι) = 0 :=
    ⟨form_zero, fun _ _ _ => rfl, cpt_zero, cod_zero⟩
  { carrier := {a | Form S (latticeImage g) L a ∧ HasDegree₂ k a ∧ HasCompactSupportMod (latticeImage g) a ∧ dCod S a = 0}
    add_mem' := fun {a b} ha hb => by simpa using comb a b 1 ha hb
    zero_mem' := zero
    smul_mem' := fun t a ha => by simpa using comb a 0 t ha zero }
theorem ann (CA : Calc) (FL : GeodesicActionProperties) (ID : EulerPoincareHomotopicToIdentity) (SM : SmoothingOperatorProperties) (DE : DecayingFormsCompactDifferential) (hLG : HasCompactOpenSubgroupBasis Gf) [IsTwoSidedHaarMeasure g.μG]
    (ev : Env S g i h) (hst : StD st s) {Φ} (hΦ : EulerPoincareKernel S g.μG Φ) {Kf m} (C : Cusps S (latticeImage g) Kf m)
    (HOD : ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → ∀ c k, Form S (latticeImage g) L c → HasDegree₂ (k + 1) c → IsBoundedForm₂ c → dExt S c = 0 →
      (∀ P, ∃ v, Repr g v fun x => c x P) → (∀ y, formInnerProduct₂ g c (h y) = 0) →
      ∃ β, Form S (latticeImage g) L β ∧ HasDegree₂ k β ∧ C.Dec β ∧ dExt S β = smoothingOperator g.μG Φ c)
    (hs3 : ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → ∀ c c', Form S (latticeImage g) L c → Form S (latticeImage g) L c' → dExt S c = 0 → dCod S c' = 0 →
      HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c' → formInnerProduct₂ g (smoothingOperator g.μG Φ c) c' = formInnerProduct₂ g c c')
    (ol : OpenLev L) (hK : L.K ≤ Kf) (cK : IsCompact (L.K : Set Gf)) (cl : CuspLev L g) (hM : IsSmoothAdmissibleUnitarisable M)
    {c : Frm G Gf ι} (fc : Form S (latticeImage g) L c) (dc : dExt S c = 0) {k : ℕ} {φ : Frm G Gf ι} (fφ : Form S (latticeImage g) L φ)
    (dφ : HasDegree₂ k φ) (cφ : HasCompactSupportMod (latticeImage g) φ) (δφ : dCod S φ = 0) (hφ : ∀ b, IsIsotypicVector L M b → formInnerProduct₂ g φ (h b) = 0) :
    formInnerProduct₂ g φ c = 0 := by
  have ol' := openLev_dl ol
  have fψ := J_form hst ol.1 fφ
  have ctφ := cont_form CA hLG ol fφ
  have bφ := bdd_cpt ctφ fφ.1.inv cφ
  have dψ := J_closed hst fφ.2 δφ
  have cψ : HasCompactSupportMod (latticeImage g) (J st φ) := J_cpt cφ
  have bψ : IsBoundedForm₂ (J st φ) := J_bdd bφ
  have rψ := repr_J st (repr_cpt cl fφ.1 ctφ bφ)
  have orth : ∀ y, formInnerProduct₂ g (J st φ) (h y) = 0 := avg CA hLG ev ol' cK hM fψ bψ fun y iy => by
    have fy := (ev.iso _ y).1 iy
    obtain ⟨b, eb⟩ := J_harm ev hst.tr ol' fy
    have fb : Form S (latticeImage g) L (h b) := by
      have := J_form hst.tr ol'.1 fy
      rwa [dualLevel_dualLevel, ← eb] at this
    rw [formInnerProduct_conjStar, ← eb, hφ b ((ev.iso L b).2 fb), map_zero]
  have fe := J_form hst ol.1 fc
  have δe := J_coclosed hst fc.2 dc
  have c0 := CA G A ι κ Gf S hLG (latticeImage g) (dl L)
  suffices hz : formInnerProduct₂ g (J st φ) (J st c) = 0 by
    rw [formInnerProduct_conjStar, J_tr hst] at hz
    simpa using hz
  have dg := J_phiModuleDegree (k := k) hst (c := φ) dφ
  rcases hn : Fintype.card ι - k with _ | k'
  · rw [hn] at dg
    have dc' := ((c0.2.1 _ fψ).2.2.2.2.2.1 0 dg).2.2 rfl
    obtain ⟨y₁, e₁⟩ := harm_of ev.last ev.hr.rep ol' fψ (fun j => by rw [d0 fψ.2 dg dψ j]; exact ⟨0, fun x => by simp⟩)
      dψ dc' rψ
    have z1 := orth y₁
    rw [e₁] at z1
    have z2 := (c0.2.2.2 g rfl ol').2 _ (form0 fψ) bψ z1
    rw [z2]; simp [formInnerProduct₂]
  · rw [hn] at dg
    obtain ⟨β, fβ, dβ, decβ, eβ⟩ := HOD (dl L) ol' _ k' fψ dg bψ dψ rψ orth
    have s0 := SM ID G A ι κ Gf S hLG g.μG
    have s1 := s0.1 Φ hΦ (latticeImage g) (dl L)
    have c1 : HasCompactSupportMod (latticeImage g) (dExt S β) := by rw [eβ]; exact (s1.1 _ (form0 fψ)).2.2.1 cψ
    obtain ⟨β₀, γ, fb, db, cb, fγ, bγ, eq⟩ := DE CA FL SM ID G A ι κ Gf S hLG g.μG Φ hΦ (latticeImage g) (dl L) Kf m C hK ol' β k' fβ dβ decβ c1
    have I1 : ∀ j, Form S (latticeImage g) (dl L) ((smoothingOperator g.μG Φ)^[j] β) ∧
        dExt S ((smoothingOperator g.μG Φ)^[j] β) = (smoothingOperator g.μG Φ)^[j] (dExt S β) := fun j => by
      induction j with
      | zero => exact ⟨fβ, rfl⟩
      | succ j ih =>
        simp only [Function.iterate_succ_apply']
        have q := s1.1 _ (form0 ih.1)
        exact ⟨q.1, by rw [q.2.2.2.1 ih.1, ih.2]⟩
    have I2 : ∀ j, Form S (latticeImage g) (dl L) ((smoothingOperator g.μG Φ)^[j] (J st φ)) ∧ dExt S ((smoothingOperator g.μG Φ)^[j] (J st φ)) = 0 ∧
        HasCompactSupportMod (latticeImage g) ((smoothingOperator g.μG Φ)^[j] (J st φ)) ∧ formInnerProduct₂ g ((smoothingOperator g.μG Φ)^[j] (J st φ)) (J st c) = formInnerProduct₂ g (J st φ) (J st c) := fun j => by
      induction j with
      | zero => exact ⟨fψ, dψ, cψ, rfl⟩
      | succ j ih =>
        simp only [Function.iterate_succ_apply']
        have q := s1.1 _ (form0 ih.1)
        refine ⟨q.1, ?_, q.2.2.1 ih.2.2.1, ?_⟩
        · rw [q.2.2.2.1 ih.1, ih.2.1]; funext x; simp [smoothingOperator]
        · rw [hs3 _ ol' _ _ ih.1 fe ih.2.1 δe (Or.inl ih.2.2.1), ih.2.2.2]
    have hf' := (s1.1 γ fγ).1
    have c2 := c0.2.1 _ hf'
    have e1 : β₀ = (-1 : ℂ) • dExt S (smoothingOperator g.μG Φ γ) + (smoothingOperator g.μG Φ)^[m] β := by rw [eq]; simp [sub_eq_add_neg, add_comm]
    have l := c0.1 _ _ (-1) c2.1 (I1 m).1
    have e2 : dExt S β₀ = (smoothingOperator g.μG Φ)^[m + 1] (J st φ) := by
      rw [e1, l.2.1, c2.2.2.1, (I1 m).2, eβ, Function.iterate_succ_apply]; simp
    have ibp := (c0.2.2.2 g rfl ol').1 β₀ _ fb fe (Or.inl cb)
    rw [e2, δe, formInnerProduct_zero_right₃, (I2 (m + 1)).2.2.2] at ibp
    exact ibp
end main
end ConjugateHodgeStar
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConjugateHodgeStar
section main
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}
  {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ] {M : AutomorphicComparison.Rp Gf}
  {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι} {L : ArithmeticGroupCohomology.Level ℂ Gf}
  {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ}
theorem zero_left (b : Frm G Gf ι) : formInnerProduct₂ g 0 b = 0 := by simp [formInnerProduct₂]
def testFormPairing₂ (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) (k : ℕ) (ol : OpenLev L) (b : Frm G Gf ι) (cb : Continuous b)
    (ib : ∀ γ ∈ latticeImage g, ∀ x, b (γ * x) = b x) : Zs S g L CA hLG k →ₗ[ℂ] ℂ :=
  have p : ∀ φ : Zs (ι := ι) S g L CA hLG k, HasBoundedPairing₂ g φ.1 b := fun φ =>
    pi2_cpt (cont_form CA hLG ol φ.2.1) cb φ.2.1.1.inv ib (Or.inl φ.2.2.2.1)
  { toFun := fun φ => formInnerProduct₂ g φ.1 b
    map_add' := fun φ φ' => by
      have := formInnerProduct_smul_add_left 1 (p φ) (p φ')
      simpa using this
    map_smul' := fun t φ => by
      have := formInnerProduct_smul_add_left t (p φ) (p 0)
      simpa [zero_left] using this }
theorem surj_core (CA : Calc) (FL : GeodesicActionProperties) (ID : EulerPoincareHomotopicToIdentity) (SM : SmoothingOperatorProperties) (DE : DecayingFormsCompactDifferential) (hLG : HasCompactOpenSubgroupBasis Gf) [IsTwoSidedHaarMeasure g.μG]
    (ev : Env S g i h) (hst : StD st s) {Φ} (hΦ : EulerPoincareKernel S g.μG Φ) {Kf m} (C : Cusps S (latticeImage g) Kf m)
    (HOD : ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → ∀ c k, Form S (latticeImage g) L c → HasDegree₂ (k + 1) c → IsBoundedForm₂ c → dExt S c = 0 →
      (∀ P, ∃ v, Repr g v fun x => c x P) → (∀ y, formInnerProduct₂ g c (h y) = 0) →
      ∃ β, Form S (latticeImage g) L β ∧ HasDegree₂ k β ∧ C.Dec β ∧ dExt S β = smoothingOperator g.μG Φ c)
    (hs3 : ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → ∀ c c', Form S (latticeImage g) L c → Form S (latticeImage g) L c' → dExt S c = 0 → dCod S c' = 0 →
      HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c' → formInnerProduct₂ g (smoothingOperator g.μG Φ c) c' = formInnerProduct₂ g c c')
    (ol : OpenLev L) (hK : L.K ≤ Kf) (cK : IsCompact (L.K : Set Gf)) (cl : CuspLev L g) (hM : IsSmoothAdmissibleUnitarisable M)
    (DU0 : ∀ (c : Frm G Gf ι) k, Form S (latticeImage g) L c → HasDegree₂ k c → dExt S c = 0 →
      (∀ c', Form S (latticeImage g) L c' → HasDegree₂ k c' → HasCompactSupportMod (latticeImage g) c' → dCod S c' = 0 → formInnerProduct₂ g c c' = 0) → IsExactForm₂ S (latticeImage g) L c)
    {c : Frm G Gf ι} {k : ℕ} (fc : Form S (latticeImage g) L c) (dk : HasDegree₂ k c) (dc : dExt S c = 0) :
    ∃ y, IsIsotypicVector L M y ∧ HasDegree₂ k (h y) ∧ IsExactForm₂ S (latticeImage g) L (c - h y) := by
  obtain ⟨nrm, J₀, o, cJ, q, e⟩ := id ol
  let B : Submodule ℂ M.Y :=
    { carrier := {y | IsIsotypicVector L M y}
      add_mem' := fun {a b} ha hb u => by rw [map_add, ha u, hb u, smul_add]
      zero_mem' := fun u => by simp
      smul_mem' := fun t a ha u => by rw [map_smul, ha u, smul_comm] }
  obtain ⟨Wd, fd, hW⟩ := hM.2.1.2 J₀ o
  have hBW : B ≤ Wd := fun y hy => hW y fun j hj => by
    have := hy ⟨j, q hj⟩
    rw [show L.χ ⟨j, q hj⟩ = 1 from e j hj] at this
    simpa using this
  have : FiniteDimensional ℂ B := Submodule.finiteDimensional_of_le hBW
  let bs := Module.finBasis ℂ B
  have fj : ∀ j, Form S (latticeImage g) L (h (bs j)) := fun j => (ev.iso L _).1 (bs j).2
  have cj : ∀ j, Continuous (h (bs j)) := fun j => cont_form CA hLG ol (fj j)
  have cc := cont_form CA hLG ol fc
  let Lj := fun j : Fin (Module.finrank ℂ B) => testFormPairing₂ (S := S) (g := g) (L := L) CA hLG k ol (h (bs j)) (cj j) (fj j).1.inv
  let Kc := testFormPairing₂ (S := S) (g := g) (L := L) CA hLG k ol c cc fc.1.inv
  have hk : ⨅ j, LinearMap.ker (Lj j) ≤ LinearMap.ker Kc := fun φ hφ => by
    have hφ' : ∀ j, formInnerProduct₂ g φ.1 (h (bs j)) = 0 := fun j => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hφ j)
    have hm : Form S (latticeImage g) L φ.1 ∧ HasDegree₂ k φ.1 ∧ HasCompactSupportMod (latticeImage g) φ.1 ∧ dCod S φ.1 = 0 := φ.2
    show formInnerProduct₂ g φ.1 c = 0
    refine ann CA FL ID SM DE hLG ev hst hΦ C HOD hs3 ol hK cK cl hM fc dc hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 fun b hb => ?_
    have e1 : h b = ∑ j, (bs.repr ⟨b, hb⟩ j) • h (bs j) := by
      have t : ((∑ j, bs.repr ⟨b, hb⟩ j • bs j : B) : M.Y) = b := by rw [bs.sum_repr]
      conv_lhs => rw [← t]
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, map_sum, map_smul]
    rw [e1, formInnerProduct_sum_smul_right₂ _ _ _ _ fun j _ => pi2_cpt (cont_form CA hLG ol hm.1) (cj j) hm.1.1.inv (fj j).1.inv (Or.inl hm.2.2.1)]
    simp [hφ']
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (mem_span_of_iInf_ker_le_ker hk)
  let y₀ : M.Y := ∑ j, conj (a j) • ((bs j : B) : M.Y)
  have hy₀ : h y₀ = ∑ j, conj (a j) • h (bs j) := by simp only [y₀, map_sum, map_smul]
  have iy₀ : IsIsotypicVector L M y₀ := B.sum_mem fun j _ => B.smul_mem _ (bs j).2
  have fy₀ := (ev.iso L y₀).1 iy₀
  have a1 : ∀ φ : Zs (ι := ι) S g L CA hLG k, formInnerProduct₂ g φ.1 c = formInnerProduct₂ g φ.1 (h y₀) := fun φ => by
    have hm : Form S (latticeImage g) L φ.1 ∧ HasDegree₂ k φ.1 ∧ HasCompactSupportMod (latticeImage g) φ.1 ∧ dCod S φ.1 = 0 := φ.2
    have t := LinearMap.congr_fun ha φ
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at t
    have t' : ∑ j, a j * formInnerProduct₂ g φ.1 (h (bs j)) = formInnerProduct₂ g φ.1 c := t
    rw [hy₀, formInnerProduct_sum_smul_right₂ _ _ _ _ fun j _ => pi2_cpt (cont_form CA hLG ol hm.1) (cj j) hm.1.1.inv (fj j).1.inv (Or.inl hm.2.2.1), ← t']
    simp
  obtain ⟨y₁, hy₁⟩ := ev.deg y₀ k
  have c0 := CA G A ι κ Gf S hLG (latticeImage g) L
  have fy₁ : Form S (latticeImage g) L (h y₁) := by rw [hy₁]; exact (c0.2.1 _ fy₀).2.2.2.2.2.2.1 k
  have dy₁ : HasDegree₂ k (h y₁) := fun x P hP => by rw [hy₁]; simp [hP]
  have cy₁ := cont_form CA hLG ol fy₁
  have ec : c - h y₁ = (-1 : ℂ) • h y₁ + c := by simp [sub_eq_add_neg, add_comm]
  have l := c0.1 (h y₁) c (-1) fy₁ fc
  refine ⟨y₁, (ev.iso L y₁).2 fy₁, dy₁, DU0 _ k ?_ ?_ ?_ ?_⟩
  · rw [ec]; exact l.1
  · exact fun x P hP => by simp [dk x P hP, dy₁ x P hP]
  · rw [ec, l.2.1, (ev.hr.cl y₁).1, dc]; simp
  · intro φ fφ dφ cφ δφ
    have cφ' := cont_form CA hLG ol fφ
    have b1 := a1 ⟨φ, fφ, dφ, cφ, δφ⟩
    have b2 : formInnerProduct₂ g φ (h y₁) = formInnerProduct₂ g φ (h y₀) := by
      simp only [formInnerProduct₂]
      refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun P _ => ?_)
      by_cases hP : P.card = k
      · rw [hy₁]; simp [hP]
      · simp [dφ _ P hP]
    rw [ec, formInnerProduct_smul_add_left (-1) (pi2_cpt cy₁ cφ' fy₁.1.inv fφ.1.inv (Or.inr cφ)) (pi2_cpt cc cφ' fc.1.inv fφ.1.inv (Or.inr cφ)),
      formInnerProduct_conj_symm₃ φ (h y₁), formInnerProduct_conj_symm₃ φ c, b2]
    simp only at b1
    rw [b1]; simp
end main
end ConjugateHodgeStar
theorem injC_holds : HarmonicCuspFormsInject₂ := by
  intro H G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hLG δ _ _ _ w g s₀ M i I hw hS hH h hh L Kf m C hA ol hK y hy hx
  obtain ⟨ev, V, o, kV, fx⟩ := ConjugateHodgeStar.env_of_harmonicRepresentative H hLG w hw hS hH hh
  obtain ⟨⟨EX, ID, _, _⟩, ST, CA, FL, SM, DE, _⟩ := H
  obtain ⟨st, s, hst⟩ := ConjugateHodgeStar.star_of ST ι
  have := g.hG
  obtain ⟨Φ, hΦ, sΦ⟩ := (EX G A ι κ S g.μG inferInstance inferInstance).1 V o kV
  exact ConjugateHodgeStar.inj_core CA FL ID SM DE hLG ev hst hΦ (fx Φ hΦ sΦ) C hA ol hK y hy hx
theorem surjC_of_poincareLemma_of_retractAcyclic : PoincareLemmaSymmetricSpace → Cmp → RetractAcyclic → CuspidalClassesHarmonic := by
  intro PO CM AC H G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hLG δ _ _ _ w g s₀ M i I hw hS hH star h hh L Kf m C hA ol hK cK cl c k fc dk dc
  obtain ⟨ev, -⟩ := ConjugateHodgeStar.env_of_harmonicRepresentative H hLG w hw hS hH hh
  obtain ⟨⟨EX, ID, e3, e4⟩, ST, CA, FL, SM, DE, DU, HR, HO⟩ := H
  obtain ⟨st, s, hst⟩ := ConjugateHodgeStar.star_of ST ι
  have := g.hG
  obtain ⟨_, _, V₂, o₂, k₂, s3⟩ := SM ID G A ι κ Gf S hLG g.μG
  obtain ⟨Φ, hΦ, sΦ⟩ := (EX G A ι κ S g.μG inferInstance inferInstance).1 V₂ o₂ k₂
  exact ConjugateHodgeStar.surj_core CA FL ID SM DE hLG ev hst hΦ C
    (fun L' ol' c k a b d e f g' => HO ⟨EX, ID, e3, e4⟩ CA SM G A ι κ Gf S hLG δ w g _ M i I hw hS hH h hh L' Kf m C hA ol' Φ hΦ c k a b d e f g')
    (fun L' ol' => s3 Φ hΦ sΦ g L' rfl ol') ol hK cK cl hH.hm
    (fun c k => DU CA PO CM AC G A ι κ Gf S hLG star g L ol cK c k) fc dk dc
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BelowMiddleDegree
open ConjugateHodgeStar
section forms
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}
  {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
def starLinearMap (st : Matrix (Finset ι) (Finset ι) ℝ) : (Finset ι → ℂ) →L[ℝ] (Finset ι → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => complexify₂ st *ᵥ v
      map_add' := fun a b => Matrix.mulVec_add _ _ _
      map_smul' := fun r a => by
        have : r • a = (r : ℂ) • a := by ext P; simp
        rw [this, Matrix.mulVec_smul]
        ext P; simp }
theorem wL_apply (st : Matrix (Finset ι) (Finset ι) ℝ) (v) : starLinearMap st v = complexify₂ st *ᵥ v := rfl
theorem cpx_mulVec_wL {E E' : Matrix (Finset ι) (Finset ι) ℝ} (ss : s * s = 1) (h : st * E = s • (E' * st)) (w) :
    complexify₂ E' *ᵥ starLinearMap st w = s • starLinearMap st (complexify₂ E *ᵥ w) := by
  have : complexify₂ (st * E) = (s : ℂ) • complexify₂ (E' * st) := by rw [h]; ext P Q; simp
  rw [wL_apply, wL_apply, Matrix.mulVec_mulVec, ← complexify_mul₅, Matrix.mulVec_mulVec, ← complexify_mul₅, this, Matrix.smul_mulVec]
  ext P
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul, ss]; simp
theorem starVec_eq_imp_eq_of_orthogonal (ho : stᵀ * st = 1) {v w : Finset ι → ℂ} (e : starLinearMap st v = starLinearMap st w) : v = w := by
  have c : complexify₂ stᵀ * complexify₂ st = 1 := by rw [← complexify_mul₅, ho]; ext P Q; simp [Matrix.one_apply]; split_ifs <;> simp
  have := congrArg (fun z => complexify₂ stᵀ *ᵥ z) e
  simpa only [wL_apply, Matrix.mulVec_mulVec, c, Matrix.one_mulVec] using this
theorem wL_eq_zero_of_card_ne (h : StD st s) {k : ℕ} {v : Finset ι → ℂ}
    (hv : ∀ P : Finset ι, P.card ≠ k → v P = 0) (P : Finset ι) (hP : P.card ≠ Fintype.card ι - k) : starLinearMap st v P = 0 := by
  rw [wL_apply]
  refine Finset.sum_eq_zero fun Q _ => ?_
  by_cases e : st P Q = 0
  · simp [e]
  · have : Q.card ≠ k := fun q => hP (by rw [h.supp P Q e, Finset.card_compl, q])
    simp [hv Q this]
def Wst (st : Matrix (Finset ι) (Finset ι) ℝ) (c : Frm G Gf ι) : Frm G Gf ι := fun x => starLinearMap st (c x)
theorem eqvt_Wst (h : StD st s) {c : Frm G Gf ι} (hc : IsEquivariantForm₃ S Γ L c) : IsEquivariantForm₃ S Γ L (Wst st c) where
  eqK := fun k hk x => by
    have l := h.lam _ (S.adjointP_orthogonal k hk) (S.det_adp_eq_one hk)
    have l' : complexify₂ (Lam (S.adp k)) * complexify₂ st = complexify₂ st * complexify₂ (Lam (S.adp k)) := by rw [← complexify_mul₅, ← complexify_mul₅, l]
    simp only [Wst, wL_apply]
    rw [Matrix.mulVec_mulVec, l', ← Matrix.mulVec_mulVec, hc.eqK k hk x]
  inv := fun γ hγ x => by simp only [Wst, hc.inv γ hγ x]
  lev := fun u x => by
    show complexify₂ st *ᵥ c (x.1, x.2 * u) = ((L.χ u : ℂˣ) : ℂ) • (complexify₂ st *ᵥ c x)
    rw [hc.lev u x, Matrix.mulVec_smul]
theorem smth_Wst {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) : IsSmoothForm₂ S (Wst st c) := fun y =>
  (hc y).comp (starLinearMap st).contDiff
theorem W_form (h : StD st s) {c : Frm G Gf ι} (hc : Form S Γ L c) : Form S Γ L (Wst st c) :=
  ⟨eqvt_Wst h hc.1, smth_Wst hc.2⟩
theorem dRight_starForm {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) (Z x) : dRight S Z (Wst st c) x = starLinearMap st (dRight S Z c x) :=
  ((starLinearMap st).hasFDerivAt.comp_hasDerivAt _ ((hc x.2).hR Z x.1)).deriv
theorem W_closed (h : StD st s) {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) (e : dCod S c = 0) : dExt S (Wst st c) = 0 := by
  funext x
  have e' := congrFun e x
  simp only [dCod, Pi.zero_apply, neg_eq_zero] at e'
  have : dExt S (Wst st c) x = s • starLinearMap st (∑ i, (eps ℂ i)ᵀ *ᵥ dRight S (S.Y i) c x) := by
    simp only [dExt, dRight_starForm hc, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eps_transpose_eq_cpx, eps_complex_eq_complexify]
    exact cpx_mulVec_wL h.ss (h.e2 i) _
  rw [this, e']; simp
theorem W_coclosed (h : StD st s) {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) (e : dExt S c = 0) : dCod S (Wst st c) = 0 := by
  funext x
  have e' := congrFun e x
  simp only [dExt, Pi.zero_apply] at e'
  have : dCod S (Wst st c) x = -(s • starLinearMap st (∑ i, eps ℂ i *ᵥ dRight S (S.Y i) c x)) := by
    simp only [dCod, dRight_starForm hc, map_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eps_transpose_eq_cpx, eps_complex_eq_complexify]
    exact cpx_mulVec_wL h.ss (h.e1 i) _
  rw [this, e']; simp
theorem W_phiModuleDegree (h : StD st s) {k : ℕ} {c : Frm G Gf ι} (hc : HasDegree₂ k c) : HasDegree₂ (Fintype.card ι - k) (Wst st c) :=
  fun x P hP => wL_eq_zero_of_card_ne h (hc x) P hP
theorem W_bdd {c : Frm G Gf ι} (hc : IsBoundedForm₂ c) : IsBoundedForm₂ (Wst st c) := by
  obtain ⟨C, e⟩ := hc
  exact ⟨‖starLinearMap st‖ * C, fun x => ((starLinearMap st).le_opNorm _).trans (by gcongr; exact e x)⟩
theorem repr_W (st : Matrix (Finset ι) (Finset ι) ℝ) {c : Frm G Gf ι} (r : ∀ Q, ∃ v, Repr g v fun x => c x Q) (P : Finset ι) :
    ∃ v, Repr g v fun x => Wst st c x P := by
  choose v hv using r
  choose φ e p using hv
  refine ⟨continuousL2ToHilbert g (∑ Q, ((st P Q : ℝ) : ℂ) • φ Q), _, rfl, fun x => ?_⟩
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Wst, wL_apply,
    p, Matrix.mulVec, dotProduct, Matrix.map_apply]
theorem heck_Wst_comm (t : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι) : heckeAction₂ t (Wst st c) = Wst st (heckeAction₂ t c) := by
  funext x
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp [heckeAction₂, Wst]
  | add a b ha hb =>
    have e : ∀ f : Frm G Gf ι, heckeAction₂ (a + b) f x = heckeAction₂ a f x + heckeAction₂ b f x := fun f => by simp [heckeAction₂]
    rw [e, ha, hb]
    simp only [Wst, e, map_add]
  | single z q =>
    simp only [heckeAction₂, Wst, ArithmeticGroupCohomology.transl_single]
    have : ∀ v : Finset ι → ℂ, starLinearMap st (q • v) = q • starLinearMap st v := fun v => by simp only [wL_apply, Matrix.mulVec_smul]
    rw [this]
variable {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ] {M : AutomorphicComparison.Rp Gf}
  {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι}
theorem W_harm (ev : Env S g i h) (hst : StD st s) (ol : OpenLev L) {y : M.Y} (hy : Form S (latticeImage g) L (h y)) :
    ∃ y', h y' = Wst st (h y) := by
  have e : ∀ Z, dRight S Z (Wst st (h y)) = Wst st (dRight S Z (h y)) := fun Z => funext (dRight_starForm hy.2 Z)
  exact harm_of ev.last ev.hr.rep ol (W_form hst hy) (fun j => by rw [e]; exact W_bdd (ev.dR y _))
    (W_closed hst hy.2 (ev.hr.cl y).2) (W_coclosed hst hy.2 (ev.hr.cl y).1) (repr_W st fun Q => ⟨_, ev.hr.rep y Q⟩)
theorem star_vec (ev : Env S g i h) (hst : StD st s) (ol : OpenLev L) {y : M.Y} (hy : IsIsotypicVector L M y) {k : ℕ} (hd : HasDegree₂ k (h y))
    (h0 : y ≠ 0) : ∃ y', h y' = Wst st (h y) ∧ y' ≠ 0 ∧ IsIsotypicVector L M y' ∧ HasDegree₂ (Fintype.card ι - k) (h y') ∧
      ∀ (t : MonoidAlgebra ℂ Gf) (z : ℂ), M.π.asAlgebraHom t y = z • y → M.π.asAlgebraHom t y' = z • y' := by
  have hf := (ev.iso L y).1 hy
  obtain ⟨y', e⟩ := W_harm ev hst ol hf
  refine ⟨y', e, fun z => h0 (ev.hr.inj ?_), (ev.iso L y').2 (by rw [e]; exact W_form hst hf), by rw [e]; exact W_phiModuleDegree hst hd,
    fun t z q => ev.hr.inj ?_⟩
  · funext x
    apply starVec_eq_imp_eq_of_orthogonal hst.orth
    have : starLinearMap st (h y x) = h y' x := (congrFun e x).symm
    rw [this, z]; simp
  · rw [ev.hk, e, heck_Wst_comm, ← ev.hk, q, map_smul, map_smul, e]
    funext x
    simp [Wst, wL_apply, Matrix.mulVec_smul]
end forms
end BelowMiddleDegree
end LocallySymmetricDeRham
end
end
