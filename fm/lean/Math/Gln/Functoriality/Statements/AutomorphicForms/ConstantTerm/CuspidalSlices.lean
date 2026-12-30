import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.SumsOfProducts
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.IwasawaDecomposition
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.SmoothFiniteFunctions
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.Slices
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.Cv
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (prods)
open RamanujanSelberg (GK GLFin capelli)
open InducedModule (AdelicLevi AdelicLeviFunction slc)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
def variableLinearMap (i : Fin r) : AdelicLeviFunction K m →ₗ[ℂ] (AdelicLevi K m → Fa K (m i)) where
  toFun Φ := vr Φ i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem vr_capL_eq_capelli_vr {𝕜 : Type} [RCLike 𝕜] (J : ∀ n, GLFin n 𝕜 →* GK K n) (i : Fin r) (u : ℂ) (Φ : AdelicLeviFunction K m) (y : AdelicLevi K m) :
    vr (blockCapelliOperator J i u Φ) i y = capelli (J (m i)) u (vr Φ i y) := by
  funext h
  have e : vr Φ i (Function.update y i h) = vr Φ i y := funext fun h' => by simp only [vr, Function.update_idem]
  simp only [vr, blockCapelliOperator] at e ⊢
  rw [e, Function.update_self]
theorem exists_capelliStable_slice_space (sf : SlF) (hm : ∀ i, 0 < m i) {𝕜 : Type} [RCLike 𝕜] {J : ∀ n, GLFin n 𝕜 →* GK K n} {f : Fa K (∑ i, m i)} (i : Fin r)
    (h : ∃ R : Submodule ℂ (AdelicLeviFunction K m), FiniteDimensional ℂ R ∧ slc f ∈ R ∧ (∀ Φ ∈ R, ∃ φ, Fin' φ ∧ IsUnipotentRadicalInvariant₃ φ ∧ slc φ = Φ) ∧
      ∀ i u, ∀ Φ ∈ R, blockCapelliOperator J i u Φ ∈ R) :
    ∃ U : Submodule ℂ (AdelicLevi K m → Fa K (m i)), FiniteDimensional ℂ U ∧ vr (slc f) i ∈ U ∧
      (∀ v ∈ U, ∀ y, Fin' (v y)) ∧ ∀ u, ∀ v ∈ U, (fun y => capelli (J (m i)) u (v y)) ∈ U := by
  obtain ⟨R, fd, a, b, c⟩ := h
  refine ⟨R.map (variableLinearMap i), inferInstance, Submodule.mem_map_of_mem a, ?_, ?_⟩
  · rintro _ ⟨Φ, p, rfl⟩ y
    obtain ⟨φ, q, -, rfl⟩ := b Φ p
    exact (sf K r m hm φ i q).1 y
  · rintro u _ ⟨Φ, p, rfl⟩
    exact ⟨_, c i u Φ p, funext fun y => vr_capL_eq_capelli_vr J i u Φ y⟩
theorem isCentreFiniteFamily_vr_slc (zm : LeviCentreFinitenessStatement) (sf : SlF) (hm : ∀ i, 0 < m i) {f : Fa K (∑ i, m i)} (a : IsUnipotentRadicalInvariant₃ f) (b : ZfS f) (i : Fin r) :
    IsCentreFiniteFamily (vr (slc f) i) := by
  obtain ⟨x, y⟩ := zm K r m hm f a b
  refine ⟨fun w => exists_capelliStable_slice_space (J := fun _ => jR w) sf hm i (x w), fun w => ⟨exists_capelliStable_slice_space (J := fun _ => jC w) sf hm i (y w).1,
    exists_capelliStable_slice_space (J := fun n => (jC w).comp (RamanujanSelberg.cj n)) sf hm i (y w).2⟩⟩
theorem inVariable_slice_mem_sliceSpace {V : Submodule ℂ (Fa K (∑ i, m i))} {f} (h : f ∈ V) (i : Fin r) (y : AdelicLevi K m) : vr (slc f) i y ∈ slS V i :=
  Submodule.subset_span ⟨f, h, y, rfl⟩
theorem prods_le {H : Fin r → Type} {A B : ∀ i, Set (H i → ℂ)} (l : ∀ i, A i ⊆ B i) : prods A ≤ prods B :=
  Submodule.span_mono fun _ ⟨φ, a, e⟩ => ⟨φ, fun i => l i (a i), e⟩
theorem slice_mem_leviTensorSpace (hm : ∀ i, 0 < m i) (zm : LeviCentreFinitenessStatement) (sf : SlF) (sv : SlV) (hc : CuspidalFamilyFiniteness) {V : Submodule ℂ (Fa K (∑ i, m i))} (st : IsAdelicLieCompactSubmodule V)
    (am : ∀ f ∈ V, IsLeviCuspidalForm f) (cz : ∀ z, ∃ c : ℂ, ∀ f ∈ V, leviCentreLeftTranslation z f = c • f) {f} (hf : f ∈ V) : slc f ∈ leviTensorSpace K m := by
  have U : ∀ i, ∃ U ≤ Sig K (m i), FiniteDimensional ℂ U ∧ ∀ y, vr (slc f) i y ∈ U := fun i => by
    obtain ⟨s1, s2, s3⟩ := sv sf K r m hm V st am cz i
    by_cases e : slS V i = ⊥
    · exact ⟨⊥, bot_le, inferInstance, fun y => e ▸ inVariable_slice_mem_sliceSpace hf i y⟩
    · obtain ⟨om, ho⟩ := s3 e
      exact hc K (m i) (hm i) _ om s1 s2 ho _ _ (inVariable_slice_mem_sliceSpace hf i) (sf K r m hm f i (am f hf).fn).2.1
        (isCentreFiniteFamily_vr_slc zm sf hm (am f hf).ni (am f hf).zf i)
  choose U l fd h using U
  exact prods_le (fun i => l i) ((IsobaricSumTheory.prods_main r (fun i => GK K (m i)) U fd).2 (slc f) h)
end AutomorphicRepComparison.V.Cv
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.Cv
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK)
open SymplecticTransfer (rt)
open InducedModule (AdelicLevi AdelicLeviFunction slc adelicBlockDiagonal₂ dlt globalInducedModule)
variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {m : Fin r → ℕ}
theorem finU_KA_of_fin {φ : Fa K n} (h : Fin' φ) : IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (GK K n)) φ := InducedModule.SmoothKFiniteFunctions.finiteTranslates_adelicCompact_of_smoothFinite h
theorem rightTranslate_mem_of_maximalCompact {V : Submodule ℂ (Fa K n)} (st : IsAdelicLieCompactSubmodule V) {f} (hf : f ∈ V) {k : GK K n} (hk : k ∈ StandardMaximalCompactAdelic K n) : rt k f ∈ V := by
  have d : rt k f = rt ((k.1, 1) : GK K n) (rt ((1, k.2) : GK K n) f) := funext fun g => by
    simp only [rt, mul_assoc, Prod.mk_mul_mk, mul_one, one_mul]
  rw [d]
  exact (st _ ((st f hf).2.2 k.2)).2.1 _ (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 hk).1
theorem equivariant_rightTranslate_maximalCompact {V : Submodule ℂ (Fa K n)} {T : Fa K n →ₗ[ℂ] Fa K n} (st : IsAdelicLieCompactSubmodule V) (e : Eqv V T) {f} (hf : f ∈ V) {k : GK K n}
    (hk : k ∈ StandardMaximalCompactAdelic K n) : T (rt k f) = rt k (T f) := by
  have h1 := (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 hk).1
  have d : ∀ φ : Fa K n, rt k φ = rt ((k.1, 1) : GK K n) (rt ((1, k.2) : GK K n) φ) := fun φ => funext fun g => by
    simp only [rt, mul_assoc, Prod.mk_mul_mk, mul_one, one_mul]
  have b := (st f hf).2.2 k.2
  rw [d, d]
  rw [(e _ b).2.1 _ h1, (e f hf).2.2 k.2]
theorem vanish {φ : Fa K (∑ i, m i)} (a : IsUnipotentRadicalInvariant₃ φ) (h : ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k φ) = 0) : φ = 0 := by
  obtain ⟨-, lg, mu, -, -, -, lm, li, -, iw, -⟩ := InducedModule.grp K r m
  funext g
  obtain ⟨p, y, k, hk, l, rfl⟩ := iw g
  have u : HasAdelicLeviComponent (p * (adelicBlockDiagonal₂ y)⁻¹) (1 : AdelicLevi K m) := by
    have := lm p _ y y⁻¹ l (li _ y (lg y)).1
    rwa [mul_inv_cancel] at this
  have e := a _ u (adelicBlockDiagonal₂ y * k)
  rw [← mul_assoc, inv_mul_cancel_right] at e
  have z := congrFun (h k hk) y
  have d := (mu y y).2.2
  simp only [slc, LinearMap.coe_mk, AddHom.coe_mk, rt, Pi.zero_apply, mul_eq_zero, inv_eq_zero, d, false_or] at z
  rw [e, z]; rfl
theorem supp {ι : Type} {T : ι → Fa K (∑ i, m i) →ₗ[ℂ] Fa K (∑ i, m i)} {Q : ι → Module.End ℂ (AdelicLeviFunction K m)}
    {V : Submodule ℂ (Fa K (∑ i, m i))} (st : IsAdelicLieCompactSubmodule V) (fi : ∀ f ∈ V, Fin' f) (ni : ∀ f ∈ V, IsUnipotentRadicalInvariant₃ f) (e : ∀ s, Eqv V (T s))
    (t : ∀ s, ∀ f ∈ V, slc (T s f) = Q s (slc f))
    (v : ∀ s, ∀ f ∈ V, (∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k (T s f)) = 0) → T s f = 0)
    (F : ∀ f ∈ V, {s | Q s (slc f) ≠ 0}.Finite ∧ ((∀ s, Q s (slc f) = 0) → slc f = 0)) {φ} (hφ : φ ∈ V) :
    {s | T s φ ≠ 0}.Finite ∧ ((∀ s, T s φ = 0) → φ = 0) := by
  refine ⟨?_, fun z => vanish (ni φ hφ) fun k hk => (F _ (rightTranslate_mem_of_maximalCompact st hφ hk)).2 fun s => ?_⟩
  · have fd := finU_KA_of_fin (fi φ hφ)
    obtain ⟨c, hc, ec⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 ((Submodule.fg_iff_finiteDimensional _).2 fd)
    have cv : ∀ x ∈ c, x ∈ V := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := hc hx
      exact rightTranslate_mem_of_maximalCompact st hφ hk
    refine (c.finite_toSet.biUnion fun x hx => (F x (cv x hx)).1).subset fun s hs => ?_
    by_contra n
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at n
    have l : Submodule.span ℂ ((fun k => rt k φ) '' (StandardMaximalCompactAdelic K (∑ i, m i) : Set (GK K (∑ i, m i)))) ≤ LinearMap.ker (Q s ∘ₗ slc) := by
      rw [ec, Submodule.span_le]
      exact fun x hx => n x hx
    exact hs (v s φ hφ fun k hk => by
      rw [← equivariant_rightTranslate_maximalCompact st (e s) hφ hk, t s _ (rightTranslate_mem_of_maximalCompact st hφ hk)]
      exact l (Submodule.subset_span ⟨k, hk, rfl⟩))
  · have c : rt k (0 : Fa K (∑ i, m i)) = 0 := rfl
    rw [← t s _ (rightTranslate_mem_of_maximalCompact st hφ hk), equivariant_rightTranslate_maximalCompact st (e s) hφ hk, z s, c, map_zero]
end AutomorphicRepComparison.V.Cv
namespace AutomorphicRepComparison.V
open ScalarSubquotient (IsIrreducibleSubquotient Ops irr_iff iso_iff isAdelicLieCompactSubmodule_iff_stable line_ops ops_iff)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open InducedModule (slc)
theorem conv : Conv' := by
  intro al de zm sf sv c2 hc pj tp fb K _ _ n W V hR
  obtain ⟨r, m, h, W₁, V₁, hm, R1, am1⟩ := de K n W V hR
  subst h
  have I0 : IsIrreducibleSubquotient (Ops K _) W V := irr_iff.1 hR.1
  obtain ⟨W₂, V₂, R2, am2, cz⟩ := c2 K r m hm W₁ V₁ (irr_iff.2 R1.1) am1
  obtain ⟨-, tr, sy, -, -, -⟩ := al _ (Ops K _) W V I0
  obtain ⟨-, -, -, -, -, c6⟩ := al _ (Ops K _) W₂ V₂ R2.1
  have R02 := tr _ _ _ _ R1 (by simpa using R2)
  have P0 : ∀ i, _ := fun i => (pj K (m i) (hm i)).2.2
  choose p hp using P0
  have T0 := fun π : ∀ i, Cusp K (Fin (m i)) => (tp K r m hm).1 fun i => p i (π i)
  choose P hP using T0
  have F := (tp K r m hm).2 p P (fun i π => ⟨(hp i π).2.2.1, (hp i π).2.2.2⟩) hP
  have S2 : IsAdelicLieCompactSubmodule V₂ := isAdelicLieCompactSubmodule_iff_stable.2 R2.1.2.1
  have ten : ∀ f ∈ V₂, slc f ∈ leviTensorSpace K m := fun f hf => Cv.slice_mem_leviTensorSpace hm zm sf sv hc S2 am2 cz hf
  have Tm := fun π : ∀ i, Cusp K (Fin (m i)) => fb pj K r m π hm V₂ (fun i => p i (π i)) (P π) S2
    (fun f hf => ⟨(am2 f hf).fn, (am2 f hf).ni, ten f hf⟩) (fun i => ⟨(hp i (π i)).1, (hp i (π i)).2.1⟩) (hP π)
  choose T e t using Tm
  have L2 : ScalarSubquotient.Line (Ops K _) V₂ := line_ops fun φ h => (am2 φ h).fn.sm
  obtain ⟨π, W₃, V₃, R3, l3⟩ := c6 _ T L2 (fun s A hA φ hφ => (ops_iff fun A => T s (A φ) = A (T s φ)).2 (e s φ hφ) A hA)
    fun φ hφ => Cv.supp S2 (fun f hf => (am2 f hf).fn) (fun f hf => (am2 f hf).ni) e (fun s f hf => (t s f hf).2)
      (fun s f hf z => (InducedModule.asI0 InducedModule.grp InducedModule.finC K r m hm s).2.2.2.1 _ (((InducedModule.asI0 InducedModule.grp InducedModule.finC K r m hm s).1 _).2 (t s f hf).1) z)
      (fun f hf => F _ (ten f hf)) hφ
  have R03 := tr _ _ _ _ R02 R3
  have ind : ∀ f ∈ V₃, InIndI π f := fun f hf => by
    obtain ⟨x, hx, rfl⟩ := l3 hf
    exact (t π x hx).1
  exact ⟨r, m, rfl, π, W₃, V₃, hm, irr_iff.2 R3.1, ind,
    iso_iff.2 (sy _ _ (line_ops fun φ h => (hR.2 φ h).1.toFin'.sm) (line_ops fun φ h => (ind φ h).1.sm) R03), iso_iff.2 R03.2⟩
end AutomorphicRepComparison.V
end
end
