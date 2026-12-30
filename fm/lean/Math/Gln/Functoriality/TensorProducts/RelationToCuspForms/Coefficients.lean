import Gln.Functoriality.TensorProducts.RelationToCuspForms.Statement
import Gln.Functoriality.TensorProducts.RelationToCuspForms.PrincipalSeriesQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.CuspFormFamily
import Gln.Functoriality.TensorProducts.GlobalIntegral.Integrand
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Z.CuspFormCoefficients
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification EisensteinContinuation.N RankinSelbergTheory RankinSelbergTheory.WhittakerModels ArchimedeanWhittakerTheory.Coef
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm IsQuasiCharacter₂ Eqv)
open ArchimedeanWhittakerTheory.GodementSections (CF IsLowerBorelSection μG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (Cc glL)
section pure
variable {H : Type} [Group H] [TopologicalSpace H] {ι : Type} [Fintype ι] [DecidableEq ι] {Gs : ι → Type}
  [∀ i, Group (Gs i)] [∀ i, TopologicalSpace (Gs i)] {p : (∀ i, Gs i) →* H} {E : URep H} {A : ∀ i, URep (Gs i)}
theorem pureAt (hp : Function.Surjective p) (h0 : ∀ k, BoundedIntertwiners (A k) (ur E) (jj p k) ≠ ⊥) {a : ∀ k, (A k).E} (a0 : ∀ k, a k ≠ 0) :
    ∃ u, u ≠ 0 ∧ ∀ k, u ∈ MEv (A k) (ur E) (jj p k) (a k) := by
  have := E.nontriv
  obtain ⟨z, z0⟩ := exists_ne (0 : E.E)
  obtain ⟨b₀, hb₀, u₀, n₀, m₀, -⟩ := ArchimedeanWhittakerTheory.Coef.pure hp (S := fun _ => univ) (fun _ => dense_univ) h0 z0
  have Q : ∀ s : Finset ι, ∃ b : ∀ k, (A k).E, (∀ k, b k ≠ 0) ∧ (∀ k ∈ s, b k = a k) ∧ ∃ u, u ≠ 0 ∧
      ∀ k, u ∈ MEv (A k) (ur E) (jj p k) (b k) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨b₀, fun k => (hb₀ k).2, by simp, u₀, n₀, m₀⟩
    | insert k s hk ih =>
      obtain ⟨b, b0, e, u, u0, hu⟩ := ih
      obtain ⟨T, hT⟩ := hu k
      replace hT : T.1 (b k) = u := hT
      refine ⟨Function.update b k (a k), fun i => ?_, fun i hi => ?_, T.1 (a k), fun z => u0 ?_, fun i => ?_⟩
      · by_cases h : i = k
        · subst h; simpa using a0 i
        · simpa [Function.update_of_ne h] using b0 i
      · by_cases h : i = k
        · subst h; simp
        · rw [Function.update_of_ne h]; exact e i ((Finset.mem_insert.1 hi).resolve_left h)
      · rw [← hT, hom_zero T.2 (a0 k) z]; rfl
      · by_cases h : i = k
        · subst h; rw [Function.update_self]; exact ⟨T, rfl⟩
        · rw [Function.update_of_ne h]; exact schur_intertwiner_mem_pure h T.2 (b0 k) (hT ▸ hu i) _
  obtain ⟨b, -, e, u, u0, hu⟩ := Q Finset.univ
  exact ⟨u, u0, fun k => e k (Finset.mem_univ k) ▸ hu k⟩
end pure
section loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem continuous_compactPairing {f₀ f : Fn 𝕜 n} (c₀ : Continuous f₀) (c : Continuous f) : Continuous (LocalHarmonicAnalysis.Lr.pr f₀ f) := by
  have := continuous_parametric_integral_of_continuous (μ := hm (MaximalCompactGL 𝕜 n)) (f := fun (g : LocalHarmonicAnalysis.Lr.G 𝕜 n) (k : MaximalCompactGL 𝕜 n) => conj (f₀ k) * f (k * g))
    ((Complex.continuous_conj.comp (c₀.comp (continuous_subtype_val.comp continuous_snd))).mul
      (c.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst))) isCompact_univ
  simp only [Measure.restrict_univ] at this
  exact this
theorem pr_Rc_one_comm {f₀ f κ : Fn 𝕜 n} (c₀ : Continuous f₀) (c : Continuous f) (hκ : Cc κ) :
    LocalHarmonicAnalysis.Lr.pr f₀ (RightConvolution₅ κ f) 1 = RightConvolution₅ κ (LocalHarmonicAnalysis.Lr.pr f₀ f) 1 := by
  have : (μG 𝕜 n).IsHaarMeasure := by unfold μG; infer_instance
  have := integral_integral_swap_of_hasCompactSupport (μ := hm (MaximalCompactGL 𝕜 n)) (ν := μG 𝕜 n)
    (f := fun (k : MaximalCompactGL 𝕜 n) (y : LocalHarmonicAnalysis.Lr.G 𝕜 n) => conj (f₀ k) * (κ y * f (k * y)))
    ((Complex.continuous_conj.comp (c₀.comp (continuous_subtype_val.comp continuous_fst))).mul ((hκ.1.comp continuous_snd).mul
      (c.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))))
    (HasCompactSupport.intro (isCompact_univ.prod hκ.2.isCompact) fun z hz => by
      have : κ z.2 = 0 := image_eq_zero_of_notMem_tsupport fun h => hz ⟨mem_univ _, h⟩
      simp [Function.uncurry, this])
  simp only [LocalHarmonicAnalysis.Lr.pr, RightConvolution₅, mul_one, one_mul, ← integral_const_mul]
  rw [this]
  simp only [mul_left_comm]
theorem tK {t : LocalHarmonicAnalysis.Lr.G 𝕜 n} (ht : t ∈ MaximalCompactGL 𝕜 n) (hb : t.val.BlockTriangular id) (a) : ‖t.val a a‖ = 1 := by
  have e1 := (LocalHarmonicAnalysis.Lr.ext (𝕜 := 𝕜) n).2.1 t 1 hb (one_mem _) a
  have e2 := (LocalHarmonicAnalysis.Lr.ext (𝕜 := 𝕜) n).2.1 1 t (by simpa using Matrix.blockTriangular_one) ht a
  rw [mul_one] at e1
  rw [one_mul, e1] at e2
  simpa using e2
theorem exists_dual_section {χ : Fin n → 𝕜 → ℂ} (qc : ∀ a, IsQuasiCharacter₂ (χ a)) {f₀ : Fn 𝕜 n} (c₀ : Continuous f₀) (e₀ : Eqv χ f₀) :
    ∃ D : Fn 𝕜 n, IsLowerBorelSection (fun a x => (χ a.rev x)⁻¹) D ∧ (∀ k ∈ MaximalCompactGL 𝕜 n, D (Jn n 𝕜 * k) = conj (f₀ k)) ∧
      ∀ f : Fn 𝕜 n, ∫ k : MaximalCompactGL 𝕜 n, D k * f k ∂hm _ = LocalHarmonicAnalysis.Lr.pr f₀ (fun y => f (Jn n 𝕜 * y)) 1 := by
  have tor : ∀ t ∈ MaximalCompactGL 𝕜 n, t.val.BlockTriangular id → ∀ k ∈ MaximalCompactGL 𝕜 n,
      conj (f₀ (t * k)) = (∏ a, (χ a (t.val a a))⁻¹) * conj (f₀ k) := fun t ht hb k hk => by
    have p : ∀ a, conj (χ a (t.val a a) * (‖t.val a a‖ : ℂ) ^ ((Module.finrank ℝ 𝕜 : ℂ) * rhoB n a)) = (χ a (t.val a a))⁻¹ := fun a => by
      have := (qc a).un _ (tK ht hb a)
      rw [tK ht hb a, Complex.ofReal_one, Complex.one_cpow, mul_one, Complex.inv_def, Complex.normSq_eq_norm_sq, this]
      simp
    rw [e₀ t k hb, map_mul, cB, map_prod, Finset.prod_congr rfl fun a _ => p a]
  obtain ⟨U, eU, kU, cU, -⟩ := (LocalHarmonicAnalysis.Lr.ext (𝕜 := 𝕜) n).2.2 (fun a x => (χ a x)⁻¹) (fun g => conj (f₀ g))
    (fun a => LocalHarmonicAnalysis.Lr.L.qc_inv (qc a)) tor
  have k1 : ∀ k ∈ MaximalCompactGL 𝕜 n, U (Jn n 𝕜 * (Jn n 𝕜 * k)) = conj (f₀ k) := fun k hk => by rw [ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.antidiagonal_mul_antidiagonal_mul_cancel, kU k hk]
  have ls : IsLowerBorelSection (fun a x => (χ a.rev x)⁻¹) fun g => U (Jn n 𝕜 * g) :=
    ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.lSec_rev_comp_Jn_mul (χ := fun a x => (χ a x)⁻¹) (cU (Complex.continuous_conj.comp c₀)) eU
  refine ⟨fun g => U (Jn n 𝕜 * g), ls, k1, fun f => ?_⟩
  have e := integral_mul_left_eq_self (μ := hm (MaximalCompactGL 𝕜 n)) (fun k : MaximalCompactGL 𝕜 n => U (Jn n 𝕜 * k.1) * f k.1) ⟨Jn n 𝕜, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.J_K⟩
  refine e.symm.trans (integral_congr_ae (.of_forall fun k => ?_))
  show U (Jn n 𝕜 * (Jn n 𝕜 * k.1)) * f (Jn n 𝕜 * k.1) = conj (f₀ k.1) * f (Jn n 𝕜 * (k.1 * 1))
  rw [k1 k.1 k.2, mul_one]
theorem exists_matrixCoefficient_eq_pairing (hK : LeftKFiniteKernelExists) {C : CF 𝕜} {p : Fin n → PP C} {d 𝒞 lam} (L : LocalRelationHypotheses C false p d 𝒞 lam) {A : URep (LocalHarmonicAnalysis.Lr.G 𝕜 n)} {c : A.E}
    (c0 : c ≠ 0) (M : Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ fun a => C.ch (p a).1 (p a).2) (LinearMap.range (cf A 1 c))) :
    ∃ φ ∈ 𝒞, ∃ κ, Cc κ ∧ RightConvolution₅ κ (lam (φ.2 0)) 1 ≠ 0 ∧ ∃ x : A.E, x ≠ 0 ∧ Continuous (upS κ (φ.1 0)) ∧
      Eqv (fun a => C.ch (p a).1 (p a).2) (upS κ (φ.1 0)) ∧ ∀ y : A.E, A.IsKFiniteVector (UnitaryMaximalCompact 𝕜 (Fin n) : Set _) y →
        ∃ f₀, Continuous f₀ ∧ ∀ g, ⟪y, A.ρ g x⟫_ℂ = LocalHarmonicAnalysis.Lr.pr f₀ (upS κ (φ.1 0)) g := by
  obtain ⟨T, t, f₁, hf₁, t0⟩ := M
  set χ : Fin n → 𝕜 → ℂ := fun a => C.ch (p a).1 (p a).2 with hχ
  have qc : ∀ a, IsQuasiCharacter₂ (χ a) := fun a => C.qc _ _
  have gk : IsGK (PrincipalSeriesSubmodule₂ χ) := span_principalSeriesKFinite χ ▸ AutomorphicRepresentationsGL.Loc.isGK_span_prin
  have CF := LocalHarmonicAnalysis.Lr.standardModule_coefficients LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv n A c χ (PrincipalSeriesSubmodule₂ χ) T c0 qc le_rfl gk t
  obtain ⟨x₁, e₁⟩ := (t f₁ hf₁).1
  have x1 : x₁.1 ≠ 0 := fun z => t0 (by rw [← e₁, show x₁ = 0 from Subtype.ext z, map_zero])
  obtain ⟨f₀, hf₀, H⟩ := CF x₁
  have c₀ := LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG hf₀.1
  have lc : (fun a x => (inducingCharacterOnLine C p d 0 a x)⁻¹) = fun (a : Fin n) x => (χ a.rev x)⁻¹ := by
    funext a x; simp [inducingCharacterOnLine, hχ]
  have sec : ∀ φ ∈ 𝒞, IsLowerBorelSection (fun a : Fin n => χ a.rev) (φ.1 0) := fun φ h => by
    have := (L.pf φ h).1.sec 0
    rwa [show inducingCharacterOnLine C p d 0 = fun a : Fin n => χ a.rev from funext fun a => by simp [inducingCharacterOnLine, hχ]] at this
  have cJ : ∀ φ ∈ 𝒞, Continuous fun y => φ.1 0 (Jn n 𝕜 * y) := fun φ h => (sec φ h).1.comp (continuous_const.mul continuous_id)
  obtain ⟨D, sD, kD, iD⟩ := exists_dual_section qc c₀ hf₀.2.2
  have D0 : D ≠ 0 := fun z => by
    have := H f₁ hf₁ x₁ e₁.symm 1
    rw [map_one, LocalHarmonicAnalysis.Lr.pr, integral_congr_ae (g := fun _ => 0) (.of_forall fun k => by simp [← kD k.1 k.2, z])] at this
    exact x1 (by simpa using this)
  obtain ⟨φ₂, m₂, n₂⟩ := L.nz D (lc ▸ sD) D0
  obtain ⟨φ₁, m₁, n₁⟩ := L.one
  rw [iD] at n₂
  obtain ⟨φ, m, a₁, a₂⟩ : ∃ φ ∈ 𝒞, lam (φ.2 0) 1 ≠ 0 ∧ LocalHarmonicAnalysis.Lr.pr f₀ (fun y => φ.1 0 (Jn n 𝕜 * y)) 1 ≠ 0 := by
    by_cases u : LocalHarmonicAnalysis.Lr.pr f₀ (fun y => φ₁.1 0 (Jn n 𝕜 * y)) 1 = 0
    · by_cases v : lam (φ₂.2 0) 1 = 0
      · refine ⟨φ₁ + φ₂, add_mem m₁ m₂, ?_, ?_⟩
        · have := L.lin φ₁ m₁ φ₂ m₂ 1 1
          rw [one_smul, v, mul_zero, add_zero] at this
          exact fun z => n₁ (this.symm.trans z)
        · have i : ∀ φ ∈ 𝒞, Integrable (fun k : MaximalCompactGL 𝕜 n => conj (f₀ k) * φ.1 0 (Jn n 𝕜 * (k * 1))) (hm _) := fun φ h =>
            LocalHarmonicAnalysis.Lr.A.int_K ((Complex.continuous_conj.comp (c₀.comp continuous_subtype_val)).mul
              ((cJ φ h).comp (continuous_subtype_val.mul continuous_const)))
          have := integral_add (i φ₁ m₁) (i φ₂ m₂)
          simp only [LocalHarmonicAnalysis.Lr.pr] at u n₂ ⊢
          simp only [Prod.fst_add, Pi.add_apply, mul_add]
          rwa [this, u, zero_add]
      · exact ⟨φ₂, m₂, v, n₂⟩
    · exact ⟨φ₁, m₁, n₁, u⟩
  obtain ⟨κ, cκ, b₁, b₂, hF⟩ := hK 𝕜 n χ _ _ _ qc (cJ φ m) (fun b g hb => ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.imageSectionToRestrict_of (sec φ m) b g hb) (L.pf φ m).2
    (continuous_compactPairing c₀ (cJ φ m)) a₁ a₂
  obtain ⟨x, ex⟩ := (t _ hF).1
  refine ⟨φ, m, κ, cκ, b₁, x.1, fun z => b₂ ?_, LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG hF.1, hF.2.2, fun y hy => ?_⟩
  · rw [← pr_Rc_one_comm c₀ (cJ φ m) cκ, ← H _ hF x ex.symm 1, z]; simp
  · obtain ⟨g₀, hg₀, H'⟩ := CF ⟨y, hy⟩
    exact ⟨g₀, LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG hg₀.1, H' _ hF x ex.symm⟩
end loc
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {π : Cusp K (Fin m)}
open ArchimedeanWhittakerTheory in
theorem exists_matrixCoefficient_eq_integral {E1 : URep (RankinSelbergTheory.ArchimedeanGL₃ K m)} {AR : AutomorphicRepresentationsGL.RP K → URep (GL (Fin m) ℝ)} {AC : CP K → URep (GL (Fin m) ℂ)}
    (h0 : ∀ i, BoundedIntertwiners (ArchimedeanFactorRep AR AC i) (ur E1) (jj pS i) ≠ ⊥) {xR : ∀ w, (AR w).E} {xC : ∀ w, (AC w).E} {fR : AutomorphicRepresentationsGL.RP K → Fn ℝ m} {fC : CP K → Fn ℂ m}
    (hR : ∀ w, xR w ≠ 0 ∧ ∀ y : (AR w).E, (AR w).IsKFiniteVector (UnitaryMaximalCompact ℝ (Fin m) : Set _) y →
      ∃ f₀, Continuous f₀ ∧ ∀ g, ⟪y, (AR w).ρ g (xR w)⟫_ℂ = LocalHarmonicAnalysis.Lr.pr f₀ (fR w) g)
    (hC : ∀ w, xC w ≠ 0 ∧ ∀ y : (AC w).E, (AC w).IsKFiniteVector (UnitaryMaximalCompact ℂ (Fin m) : Set _) y →
      ∃ f₀, Continuous f₀ ∧ ∀ g, ⟪y, (AC w).ρ g (xC w)⟫_ℂ = LocalHarmonicAnalysis.Lr.pr f₀ (fC w) g) :
    ∃ x : E1.E, x ≠ 0 ∧ ∀ z' : E1.E, z' ≠ 0 → ∃ (U : E1.E) (F₀ : ArchimedeanMaximalCompact K m → ℂ), Continuous F₀ ∧ ⟪U, z'⟫_ℂ ≠ 0 ∧
      ∀ g, ⟪U, E1.ρ g x⟫_ℂ = ∫ k, F₀ k * fP fR fC (kI k * g) ∂μK K m := by
  have hS : ∀ i, Dense {b | (ArchimedeanFactorRep AR AC i).IsKFiniteVector (ArchimedeanCompactFactor i) b} := fun i => match i with
    | .inl w => WhittakerFunctionals.dense_kFinite_vectors (AR w) (UnitaryMaximalCompact ℝ (Fin m)) Loc.isCompact_unitaryMaximalCompact
    | .inr w => WhittakerFunctionals.dense_kFinite_vectors (AC w) (UnitaryMaximalCompact ℂ (Fin m)) Loc.isCompact_unitaryMaximalCompact
  let a : ∀ i, (ArchimedeanFactorRep AR AC i).E := fun i => match i with
    | .inl w => xR w
    | .inr w => xC w
  have a0 : ∀ i, a i ≠ 0 := fun i => match i with
    | .inl w => (hR w).1
    | .inr w => (hC w).1
  obtain ⟨x, x0, hx⟩ := pureAt pS_surj h0 a0
  refine ⟨x, x0, fun z' z0' => ?_⟩
  obtain ⟨b, hb, U, U0, hU, hUz⟩ := ArchimedeanWhittakerTheory.Coef.pure pS_surj hS h0 z0'
  choose f0R hf0R using fun w => (hR w).2 (b (.inl w)) (hb (.inl w)).1
  choose f0C hf0C using fun w => (hC w).2 (b (.inr w)) (hb (.inr w)).1
  obtain ⟨C, hC⟩ := exists_matrixCoefficient_eq_prod pS_surj a0 (fun i => (hb i).2) hU hx
  refine ⟨U, fun k => C * ((∏ w, conj (f0R w (k.1 w).1)) * ∏ w, conj (f0C w (k.2 w).1)), ?_, hUz, fun g => ?_⟩
  · exact continuous_const.mul ((continuous_finsetProd _ fun w _ => Complex.continuous_conj.comp ((hf0R w).1.comp
      (continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)))).mul
      (continuous_finsetProd _ fun w _ => Complex.continuous_conj.comp ((hf0C w).1.comp
      (continuous_subtype_val.comp ((continuous_apply w).comp continuous_snd)))))
  · rw [← coef_prod]
    show ⟪U, E1.ρ (pS (sp g)) x⟫_ℂ = _
    rw [hC (sp g), Fintype.prod_sum_type]
    exact congrArg _ (congrArg₂ _ (Finset.prod_congr rfl fun w _ => (hf0R w).2 (g.1 w))
      (Finset.prod_congr rfl fun w _ => (hf0C w).2 (g.2 w)))
end FontaineMazurTheory.Z.CuspFormCoefficients
