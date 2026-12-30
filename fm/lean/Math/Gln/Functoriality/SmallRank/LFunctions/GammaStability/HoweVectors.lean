import Gln.Functoriality.SmallRank.LFunctions.GammaStability.HessenbergKrylov
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace BaseChangeAndInduction.S3
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m r : ℕ} {χ χ' : AddChar (Fv F v) Circle}
  {V V₀ V' V₀' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V₀'] [Module ℂ V₀'] {π : Representation ℂ (GG n v) V} {Λ : V →ₗ[ℂ] ℂ} {y : V}
  {ξ : Matrix (Fin n) (Fin n) (Fv F v)}
structure Ch (χ : AddChar (Fv F v) Circle) (r : ℕ) : Prop where
  r0 : 0 < r
  c : Continuous χ
  t : ∀ x, ‖x‖ ≤ (qv v)⁻¹ ^ r * (qv v)⁻¹ ^ r → χ x = 1
  s : ∀ x, (∀ t, ‖t‖ ≤ (qv v)⁻¹ ^ r → χ (t * x) = 1) → ‖x‖ ≤ (qv v)⁻¹ ^ r
theorem Ch.inv (h : Ch χ r) : Ch χ⁻¹ r := ⟨h.r0, cont_inv h.c, fun x a => by rw [AddChar.inv_apply', h.t x a, inv_one],
  fun x a => h.s x fun t b => inv_eq_one.1 ((AddChar.inv_apply' χ _).symm.trans (a t b))⟩
def ph (χ : AddChar (Fv F v) Circle) (ξ : Matrix (Fin n) (Fin n) (Fv F v)) (κ : GG n v) : ℂ := χ (trace (ξ * (κ.val - 1)))
theorem congruenceChar_ne_zero (κ) : ph χ ξ κ ≠ 0 := Circle.coe_ne_zero _
theorem congruenceChar_inv (κ) : ph χ⁻¹ ξ κ = (ph χ ξ κ)⁻¹ := by rw [ph, ph, AddChar.inv_apply', Circle.coe_inv]
theorem qp (r : ℕ) : 0 ≤ (qv v)⁻¹ ^ r := (pow_pos (inv_residueCard_pos₂ v) r).le
theorem congruenceChar_mul (h : Ch χ r) (hξ : IsIntegralMatrix₃ v ξ) {κ κ'} (a : κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) r) (b : κ' ∈ PrincipalCongruenceSubgroupGL v (Fin n) r) :
    ph χ ξ (κ * κ') = ph χ ξ κ * ph χ ξ κ' := by
  have : χ (trace (ξ * ((κ.val - 1) * (κ'.val - 1)))) = 1 := h.t _ (norm_sum_le_of_le_local _ _ (mul_nonneg (qp r) (qp r)) fun i _ =>
    (norm_mul_entry_le_nonarchimedean zero_le_one (mul_nonneg (qp r) (qp r)) hξ (norm_mul_entry_le_nonarchimedean (qp r) (qp r) a.1 b.1) i i).trans_eq (one_mul _))
  rw [ph, show (κ * κ').val - 1 = (κ.val - 1) + (κ'.val - 1) + (κ.val - 1) * (κ'.val - 1) by
    rw [Units.val_mul]; noncomm_ring, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul, this, mul_one, Circle.coe_mul]; rfl
theorem congruenceChar_conj (g κ : GG n v) : ph χ (cj g ξ) κ = ph χ ξ (g⁻¹ * κ * g) := by
  have : (g⁻¹ * κ * g).val - 1 = (g⁻¹).val * (κ.val - 1) * g.val := matrix_conj_sub_one g⁻¹ κ.val ▸ rfl
  rw [ph, ph, this, cj, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]
theorem congruenceChar_unipotent_of_hessenberg (H : Hess ξ) {u : GG n v} (hu : UniT u) : ph χ ξ u = χ (supA u.val) := by
  have : trace (ξ * (u.val - 1)) = trace (fM n _ * (u.val - 1)) := Finset.sum_congr rfl fun i _ => by
    rw [diag_apply, diag_apply, mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    · rcases lt_or_ge j i with c | c
      · rw [H i j c]
      · rw [Matrix.sub_apply, hu j i c, sub_self, mul_zero, mul_zero]
  rw [ph, this, Matrix.mul_sub, trace_sub, tr_f, tr_f, superdiagonalSum_one, sub_zero]
def Eqv (π : Representation ℂ (GG n v) V) (χ : AddChar (Fv F v) Circle) (r : ℕ) (ξ : Matrix (Fin n) (Fin n) (Fv F v))
    (y : V) : Prop := ∀ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) r, π κ y = ph χ ξ κ • y
theorem Eqv.conj (E : Eqv π χ r ξ y) {g} (hg : g ∈ IntegralGLSubgroup v (Fin n)) : Eqv π χ r (cj g ξ) (π g y) := fun κ a => by
  have := E _ (principalCongruenceSubgroupGL_conj (inv_mem hg) a)
  rw [inv_inv] at this
  rw [congruenceChar_conj, ← map_smul, ← this, ← pi_mul, ← pi_mul]; congr 2; group
theorem Eqv.equivariant_tilde (E : Eqv π χ r ξ y) (r0 : 0 < r) : Eqv (tρ π) χ⁻¹ r ξᵀ y := fun κ a => by
  have := E (invTranspose κ)⁻¹ ((mem_principalCongruenceSubgroupGL_pos r0).2 fun i j => by
    have := a.1 j i
    rwa [Matrix.sub_apply, ← transpose_apply 1, transpose_one] at this)
  have e : ph χ ξ (invTranspose κ)⁻¹ = ph χ ξᵀ κ := by
    rw [ph, ph, ← trace_transpose, transpose_mul, trace_mul_comm, transpose_sub, transpose_one]; rfl
  rw [congruenceChar_inv, tρ_app, eq_inv_smul_iff₀ (congruenceChar_ne_zero _), ← map_smul, ← e, ← this, Jac.pi_inv']
theorem emb_mem_principalCongruenceSubgroupGL (h : m ≤ n) {κ : GG m v} (r0 : 0 < r) (a : κ ∈ PrincipalCongruenceSubgroupGL v _ r) : emb h κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) r :=
  (mem_principalCongruenceSubgroupGL_pos r0).2 fun i j => by
    rw [emb_val, upperLeftEmbedMatrix, add_sub_cancel_left, mul_leadingInclusionMatrix_transpose_apply]
    split_ifs
    · rw [leadingInclusionMatrix_mul_apply]; split_ifs
      exacts [a.1 _ _, by simpa using qp r]
    · simpa using qp r
theorem whittaker_apply_unipotent_mul_congruence (w : IsWhittakerFunctionalGL π χ Λ) (E : Eqv π χ r ξ y) (h : m ≤ n) (r0 : 0 < r) {u κ : GG m v} (hu : UniT u)
    (a : κ ∈ PrincipalCongruenceSubgroupGL v _ r) : Λ (π (emb h (u * κ)) y) = χ (supA u.val) * ph χ ξ (emb h κ) * Λ y := by
  rw [map_mul, pi_mul, w _ (emb_uni h hu), E _ (emb_mem_principalCongruenceSubgroupGL h r0 a), emb_sup, map_smul, smul_eq_mul, mul_assoc]
theorem supp (C : Ch χ r) (w : IsWhittakerFunctionalGL π χ Λ) (E : Eqv π χ r ξ y) (H : Hess ξ) (j : ℕ) : ∀ (h : j < n) (g : GG j v),
    Λ (π (emb h.le g) y) ≠ 0 → ∃ u κ, UniT u ∧ κ ∈ PrincipalCongruenceSubgroupGL v _ r ∧ g = u * κ := by
  induction j with
  | zero => exact fun _ g _ => ⟨g, 1, fun i => i.elim0, one_mem _, (mul_one g).symm⟩
  | succ j ih =>
    intro h g a
    obtain ⟨κ, k1, k2⟩ := trK (ξ := eA _ _ ᵥ* g.val) C.r0 (by
      rw [qn, pi_norm_le_iff_of_nonneg (qp r)]
      refine fun i => C.s _ fun t ht => ?_
      have x1 : xk h (Pi.single i t) ∈ PrincipalCongruenceSubgroupGL v (Fin n) r := (mem_principalCongruenceSubgroupGL_pos C.r0).2 fun a b => by
        rw [Matrix.sub_apply, xk_val_eq_xM, xM_apply_eq_dite]
        split_ifs with e
        · rw [one_apply_ne (fun z => by rw [z] at e; omega), sub_zero, Pi.single_apply]
          split_ifs
          exacts [ht, by simpa using qp r]
        · simpa using qp r
      have := congrArg (fun z => Λ (π z y)) (embed_mul_columnUnipotent h g (Pi.single i t))
      simp only [pi_mul] at this
      rw [E _ x1, map_smul, map_smul, w _ (uniT_xk _ _), congruenceChar_unipotent_of_hessenberg H (uniT_xk _ _), supA_xk_eq_dotProduct, supA_xk_eq_dotProduct, smul_eq_mul,
        mul_left_inj' a, Circle.coe_inj, dotProduct_comm (_ *ᵥ _), dotProduct_mulVec, dotProduct_single,
        single_dotProduct] at this
      rw [Pi.sub_apply, mul_sub, AddChar.map_sub_eq_div, this, mul_comm, div_self'])
    obtain ⟨g', u, e⟩ := mirabolic_decomposition₂ (p := g * κ⁻¹) (by
      rw [Units.val_mul, ← vecMul_vecMul, ← k2, vecMul_vecMul, Units.mul_inv, vecMul_one])
    rw [mul_inv_eq_iff_eq_mul] at e
    obtain ⟨u', κ', b, c, rfl⟩ := ih (by omega) g' fun z => a (by
      rw [e, map_mul (MirabolicRankinSelberg.emb _), map_mul (MirabolicRankinSelberg.emb _), pi_mul, pi_mul, E _ (emb_mem_principalCongruenceSubgroupGL _ C.r0 k1), map_smul, map_smul, map_smul,
        w _ (emb_uni _ (uniT_xk _ _)), emb_emb, z, mul_zero, smul_zero])
    exact ⟨_, _, (uniT_xk j.lt_succ_self u).mul (emb_uni j.le_succ b), mul_mem (emb_mem_principalCongruenceSubgroupGL j.le_succ C.r0 c) k1, by
      rw [e, map_mul]; simp only [mul_assoc]⟩
theorem pair {π₀ : Representation ℂ (GG n v) V₀} {ρ : Representation ℂ (GG m v) V'} {ρ₀ : Representation ℂ (GG m v) V₀'}
    {Λ₀ Λ' Λ₀' y₀ y' y₀' η} (C : Ch χ r) (H : Hess ξ) (h : m < n) (w : IsWhittakerFunctionalGL π χ Λ) (w₀ : IsWhittakerFunctionalGL π₀ χ Λ₀) (w' : IsWhittakerFunctionalGL ρ χ' Λ')
    (w₀' : IsWhittakerFunctionalGL ρ₀ χ' Λ₀') (E : Eqv π χ r ξ y) (E₀ : Eqv π₀ χ r ξ y₀) (E' : Eqv ρ χ' r η y') (E₀' : Eqv ρ₀ χ' r η y₀')
    (e : Λ y = Λ₀ y₀) (e' : Λ' y' = Λ₀' y₀') (g : GG m v) :
    Λ (π (emb h.le g) y) * Λ' (ρ g y') = Λ₀ (π₀ (emb h.le g) y₀) * Λ₀' (ρ₀ g y₀') := by
  by_cases a : ∃ u κ, UniT u ∧ κ ∈ PrincipalCongruenceSubgroupGL v _ r ∧ g = u * κ
  · obtain ⟨u, κ, b, c, rfl⟩ := a
    have p := whittaker_apply_unipotent_mul_congruence w' E' le_rfl C.r0 b c
    have p₀ := whittaker_apply_unipotent_mul_congruence w₀' E₀' le_rfl C.r0 b c
    rw [emb_self] at p p₀
    rw [whittaker_apply_unipotent_mul_congruence w E _ C.r0 b c, whittaker_apply_unipotent_mul_congruence w₀ E₀ _ C.r0 b c, p, p₀, e, e']
  · rw [not_not.1 (mt (supp C w E H m h g) a), not_not.1 (mt (supp C w₀ E₀ H m h g) a), zero_mul, zero_mul]
end BaseChangeAndInduction.S3
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace BaseChangeAndInduction.S3
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m r : ℕ} {χ χ' : AddChar (Fv F v) Circle}
  {V V₀ V' V₀' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V₀'] [Module ℂ V₀'] {π : Representation ℂ (GG n v) V} {Λ : V →ₗ[ℂ] ℂ} {y : V}
  {ξ : Matrix (Fin n) (Fin n) (Fv F v)}
variable {ω : (Fv F v)ˣ →* ℂˣ} {ψ : AddChar (Fv F v) Circle} {γ : (Fv F v)ˣ} {k : ℕ}
structure IsHoweVector (π : Representation ℂ (GG n v) V) (χ : AddChar (Fv F v) Circle) (r : ℕ) (ω : (Fv F v)ˣ →* ℂˣ)
    (Λ : V →ₗ[ℂ] ℂ) (y : V) : Prop where
  w : IsWhittakerFunctionalGL π χ Λ
  one : Λ y = 1
  e : Eqv π χ r (fM n _) y
  cen : ∀ T z, Cen T z → π T y = (ω z : ℂ) • y
theorem congruenceChar_lowerTriangular {b : GG n v} (h : ∀ i j, i < j → b.val i j = 0) : ph χ (fM n _) b = 1 := by
  rw [ph, tr_f, superdiagonalSum_fin, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_]
  · simp
  split_ifs with e
  · have : i < j := by rw [Fin.lt_def]; omega
    rw [Matrix.sub_apply, h i j this, one_apply_ne this.ne, sub_zero]
  · rfl
theorem exists_iwahori_factorization_congruence (r0 : 0 < r) {j : GG n v} (hj : j ∈ PrincipalCongruenceSubgroupGL v (Fin n) r) : ∃ u b : GG n v, UniT u ∧ u ∈ PrincipalCongruenceSubgroupGL v (Fin n) r ∧
    b ∈ PrincipalCongruenceSubgroupGL v (Fin n) r ∧ (∀ i j, i < j → b.val i j = 0) ∧ j = u * b := by
  obtain ⟨wt, hw⟩ := exists_strictAnti (Fin n)
  obtain ⟨u, a, b, c⟩ := Jac.iwahori r0 wt hj
  exact ⟨u⁻¹, u * j, ((isUnitriangular_iff_radical hw).2 (mem_unipotentRadicalGL.1 a)).inv, inv_mem b, mul_mem b hj,
    fun i j l => c i j (by simpa using hw l), by group⟩
theorem exists_isHoweVector (C : Ch χ r) (s : Smooth π) (w : IsWhittakerFunctionalGL π χ Λ) (one : Λ y = 1)
    (hb : ∀ b ∈ PrincipalCongruenceSubgroupGL v (Fin n) r, (∀ i j, i < j → b.val i j = 0) → π b y = y)
    (hT : ∀ T z, Cen T z → π T y = (ω z : ℂ) • y) : ∃ y, IsHoweVector π χ r ω Λ y := by
  let σ : Representation ℂ (PrincipalCongruenceSubgroupGL v (Fin n) r) V :=
    { toFun := fun κ => (ph χ (fM n _) κ.1)⁻¹ • π κ.1
      map_one' := by simp [ph]
      map_mul' := fun a b => by
        rw [Subgroup.coe_mul, congruenceChar_mul C integralMatrix_shift a.2 b.2, map_mul, smul_mul_smul_comm, mul_inv] }
  have σa : ∀ κ x, σ κ x = (ph χ (fM n _) κ.1)⁻¹ • π κ.1 x := fun _ _ => rfl
  have hs : Smooth σ := Jac.smooth_iff.2 fun x => by
    filter_upwards [(continuous_subtype_val.tendsto (1 : PrincipalCongruenceSubgroupGL v (Fin n) r)).eventually ((Jac.smooth_iff.1 s x).and
      ((principalCongruenceSubgroupGL_open (r + r)).mem_nhds (one_mem _)))] with κ a
    rw [σa, a.1, ph, C.t (trace _) (norm_sum_le_of_le_local _ _ (mul_nonneg (qp r) (qp r)) fun i _ =>
      (norm_mul_entry_le_nonarchimedean zero_le_one (qp _) integralMatrix_shift a.2.1 i i).trans_eq (by rw [one_mul, pow_add]))]; simp
  have := isCompact_iff_compactSpace.1 (principalCongruenceSubgroupGL_compact (v := v) (ι := Fin n) r)
  have hJ : IsCompact ((⊤ : Subgroup (PrincipalCongruenceSubgroupGL v (Fin n) r)) : Set (PrincipalCongruenceSubgroupGL v (Fin n) r)) := isCompact_univ
  have fx_iff : ∀ x, x ∈ fx σ ⊤ ↔ Eqv π χ r (fM n _) x := fun x =>
    ⟨fun h κ a => (inv_smul_eq_iff₀ (congruenceChar_ne_zero κ)).1 (h ⟨κ, a⟩ trivial), fun h κ _ => (inv_smul_eq_iff₀ (congruenceChar_ne_zero κ.1)).2 (h _ κ.2)⟩
  have E := (fx_iff _).1 (Jac.ej_mem_fx hs hJ y)
  refine ⟨Jac.ej hs hJ y, w, ?_, E, fun T z c => ?_⟩
  · have := Jac.ej_sub_mem_cv_of_orbit_subset hs hJ (B := (unitriangularSubgroup (Fin n) _).comap (PrincipalCongruenceSubgroupGL v (Fin n) r).subtype) le_top y fun j _ => by
      obtain ⟨u, b, p1, p2, p3, p4, p5⟩ := exists_iwahori_factorization_congruence C.r0 j.2
      refine ⟨⟨u, p2⟩, p1, ?_⟩
      rw [show j = ⟨u, p2⟩ * ⟨b, p3⟩ from Subtype.ext p5, pi_mul, σa ⟨b, p3⟩, congruenceChar_lowerTriangular p4, hb b p3 p4, inv_one, one_smul]
    have k := coinvariantsKer_le₂ (S := LinearMap.ker Λ) (fun a ha x => by
      rw [LinearMap.mem_ker, map_sub, σa, map_smul, w a.1 ha, ← congruenceChar_unipotent_of_hessenberg (u := a.1) hess_f ha, smul_eq_mul,
        inv_mul_cancel_left₀ (congruenceChar_ne_zero _), sub_self]) this
    rwa [LinearMap.mem_ker, map_sub, one, sub_eq_zero] at k
  · rw [← map_smul, ← hT T z c]
    refine (Jac.ej_eq_of_mem_fx_of_sub_mem_cv hs hJ ((fx_iff _).2 (c.2.1 ▸ E.conj c.1)) ?_).symm
    rw [← map_sub]
    refine coinvariantsKer_le₂ (S := (cv σ ⊤).comap (π T)) (fun a _ x => ?_) (Jac.ej_sub_mem_cv hs hJ y)
    have := action_sub_mem_coinvariantsKer (π := σ) (A := ⊤) (a := ⟨_, principalCongruenceSubgroupGL_conj c.1 a.2⟩) trivial (π T x)
    have e : ph χ (fM n _) (T * a.1 * T⁻¹) = ph χ (fM n _) a.1 := by
      conv_lhs => rw [← c.2.1, congruenceChar_conj]
      congr 1; group
    rw [σa, e, ← pi_mul, inv_mul_cancel_right] at this
    rwa [Submodule.mem_comap, map_sub, σa, map_smul, ← pi_mul]
theorem IsHoweVector.val {π₀ : Representation ℂ (GG n v) V₀} {Λ₀ y₀} (H : IsHoweVector π χ r ω Λ y) (H₀ : IsHoweVector π₀ χ r ω Λ₀ y₀) (n0 : 0 < n)
    {g} (hg : g ∈ IntegralGLSubgroup v (Fin n)) (h : Hess (cj g (fM n _))) : Λ (π g y) = Λ₀ (π₀ g y₀) := by
  obtain ⟨u, T, z, a, b, rfl⟩ := kostant_hessenberg_unitriangular_centralizer_factor n0 hg h
  have p : π T⁻¹ y = (ω z : ℂ)⁻¹ • y := by
    rw [eq_inv_smul_iff₀ (ω z).ne_zero, ← map_smul, ← H.cen T z b, Jac.pi_inv]
  have p₀ : π₀ T⁻¹ y₀ = (ω z : ℂ)⁻¹ • y₀ := by
    rw [eq_inv_smul_iff₀ (ω z).ne_zero, ← map_smul, ← H₀.cen T z b, Jac.pi_inv]
  rw [pi_mul, pi_mul, H.w u a, H₀.w u a, p, p₀, map_smul, map_smul, H.one, H₀.one]
def dC (n : ℕ) (a : ℤ) (γ : (Fv F v)ˣ) : GG n v := dg fun i => γ ^ ((i : ℤ) - a)
theorem diagPow_conj_apply₂ (a) (g : GG n v) (i j) : (dC n a γ * g * (dC n a γ)⁻¹).val i j = (γ ^ ((i : ℤ) - j)).val * g.val i j := by
  rw [dC, diagonalGL_conj_val, mul_right_comm, ← Units.val_mul, ← _root_.zpow_sub]; congr 3; ring
def cd (π : Representation ℂ (GG n v) V) (d : GG n v) : Representation ℂ (GG n v) V := π.comp (MulAut.conj d).toMonoidHom
theorem conjRep_apply₃ (d g) : cd π d g = π (d * g * d⁻¹) := rfl
theorem norm_dC_conj_sub_one_le (a) {g : GG n v} {R} (R0 : 0 ≤ R) (l : ∀ i j, i < j → g.val i j = 0)
    (h : ∀ i j : Fin n, j ≤ i → ‖γ.val‖ ^ (i.val - j) * ‖(g.val - 1) i j‖ ≤ R) (i j) :
    ‖((dC n a γ * g * (dC n a γ)⁻¹).val - 1) i j‖ ≤ R := by
  rw [Matrix.sub_apply, diagPow_conj_apply₂]
  rcases lt_trichotomy i j with c | rfl | c
  · rw [l i j c, one_apply_ne c.ne]; simpa using R0
  · simpa using h i i le_rfl
  · have := h i j c.le
    rw [Matrix.sub_apply, one_apply_ne c.ne', sub_zero] at this
    rwa [one_apply_ne c.ne', sub_zero, ← Nat.cast_sub c.le, _root_.zpow_natCast, norm_mul, Units.val_pow_eq_pow_val, norm_pow]
theorem sc_comm (z : (Fv F v)ˣ) (g : GG n v) : GeneralLinearGroup.scalar _ z * g = g * GeneralLinearGroup.scalar _ z :=
  Units.ext (Matrix.scalar_comm z.val (Commute.all _) g.val)
theorem howe (C : Ch (ψ.mulShift (γ⁻¹).val) r) (s : Smooth π) (w : IsWhittakerFunctionalGL π ψ Λ) (one : Λ y = 1)
    (cc : ∀ z, π (GeneralLinearGroup.scalar _ z) = (ω z : ℂ) • 1) (lv : ∀ g : GG n v, Cong v k g.val → π g y = y)
    (kr : k ≤ r) (hγ : ‖γ.val‖ ≤ (qv v)⁻¹ ^ k) (a) : ∃ y, IsHoweVector (cd π (dC n a γ)) (ψ.mulShift (γ⁻¹).val) r ω Λ y := by
  have g1 : ‖γ.val‖ ≤ 1 := hγ.trans (pow_le_one₀ (inv_residueCard_pos₂ v).le (inv_residueCard_lt_one₂ v).le)
  refine exists_isHoweVector C (Jac.smooth_comp s _ (by show Continuous fun g : GG n v => _ * g * _; fun_prop)) (fun u hu y => ?_) one
    (fun b hb l => lv _ (norm_dC_conj_sub_one_le a (qp k) l fun i j _ => ?_)) fun T z c => ?_
  · rw [conjRep_apply₃, w (dC n a γ * u * (dC n a γ)⁻¹) (hu.conj_diagonalGL _), AddChar.mulShift_apply, superdiagonalSum_fin, superdiagonalSum_fin, Finset.mul_sum]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with e
    · rw [diagPow_conj_apply₂, e]; simp
    · simp
  · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) g1)).trans (hb.1.mono kr i j)
  · have e : ∀ i j, (GeneralLinearGroup.scalar (Fin n) z⁻¹ * T).val i j = (z⁻¹).val * T.val i j := fun i j => by
      simp [GeneralLinearGroup.scalar]
    have := lv _ (norm_dC_conj_sub_one_le (γ := γ) a (g := GeneralLinearGroup.scalar _ z⁻¹ * T) (qp k)
      (fun i j l => by rw [e, c.2.2.2 i j l.le, if_neg l.ne, mul_zero]) fun i j l => by
        rw [Matrix.sub_apply, e]
        rcases l.eq_or_lt with rfl | l'
        · rw [c.2.2.2 j j le_rfl]; simpa using qp k
        · rw [one_apply_ne l'.ne', sub_zero, norm_mul, Units.val_inv_eq_inv_val, norm_inv, c.2.2.1, inv_one, one_mul]
          exact (mul_le_of_le_one_right (by positivity) ((mem_integralGLSubgroup.1 c.1).1 i j)).trans
            ((pow_le_of_le_one (norm_nonneg _) g1 (by rw [Fin.lt_def] at l'; omega)).trans hγ))
    rw [← mul_assoc, ← sc_comm, mul_assoc, mul_assoc, pi_mul, cc, ← mul_assoc, map_inv,
      Units.val_inv_eq_inv_val] at this
    exact (inv_smul_eq_iff₀ (ω z).ne_zero).1 this
end BaseChangeAndInduction.S3
end
end
