import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.GaloisSide
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TwistVanishing
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Irreducibility.IntegralLinearity
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.InverseTwist
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open FunctionFieldLanglands FunctionFieldLanglands.B2

theorem isIntegral_pow_mul_of_isIntegral_esymm₂ {F : Type} [Field F] {r : F} (hr : IsIntegral ℤ r) {A : Multiset F} {n d : ℕ}
    (h : ∀ j, IsIntegral ℤ (r ^ (d * (j * (n + 1 - j))) * A.esymm j)) {a : F} (ha : a ∈ A) : IsIntegral ℤ (r ^ (n * d) * a) := by
  set c := r ^ (n * d) with hc
  have hb : c * a ∈ A.map (c • ·) := Multiset.mem_map_of_mem _ ha
  have he : ∀ j, IsIntegral ℤ ((A.map (c • ·)).esymm j) := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa [Multiset.esymm] using (isIntegral_one : IsIntegral ℤ (1 : F))
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show n + 1 - j ≤ n by omega)
    have : c ^ j = r ^ (d * (j * m)) * r ^ (d * (j * (n + 1 - j))) := by
      rw [hc, ← pow_mul, ← pow_add, ← mul_add, ← mul_add, add_comm m, ← hm]; congr 1; ring
    rw [← Multiset.pow_smul_esymm, smul_eq_mul, this, mul_assoc]
    exact (hr.pow _).mul (h j)
  generalize A.map (c • ·) = B at hb he
  refine .of_aeval_monic_of_isIntegral_coeff (monic_multisetProd_X_sub_C B) ?_ ?_ fun i => ?_
  · rw [natDegree_multiset_prod_X_sub_C_eq_card]
    exact (Multiset.card_pos_iff_exists_mem.2 ⟨_, hb⟩).ne'
  · rw [eval_multiset_prod, Multiset.prod_eq_zero]
    · exact isIntegral_zero
    · simpa using ⟨_, hb, by simp⟩
  · rcases le_or_gt i B.card with hi | hi
    · rw [Multiset.prod_X_sub_C_coeff _ hi]
      exact (isIntegral_one.neg.pow _).mul (he _)
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card])]
      exact isIntegral_zero

theorem exists_numberField_esymm_mem_and_isIntegral (cl : FiniteCuspDataOfLevel) (ot : CuspFormOrthogonalUnlessDual) (m0 : DoubleCosetMass.M0) (g0 : G0) (fs : CuspFormsFiniteSupport) {ka K F : Type} [Field ka] [Field K] [Algebra ka K] [Field F] [CharZero F]
    {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka F} (fr : IsGlobalCharacterFrame ka K F gen K0 om ψ) {k : ℕ} {sq : F} {S : ValuationSubringSet K} {A : Sat ka K F}
    (hsq : sq ^ 2 = Nat.card ka) (V₀ : P ka K) (hA : Cusp k sq S A) :
    Cusp k sq S A.inv ∧ ∃ E : IntermediateField ℚ F, FiniteDimensional ℚ E ∧ ∀ V : P ka K, V.1 ∉ S → (∀ i, (A V).esymm i ∈ E) ∧
      ∀ a ∈ A V, IsIntegral ℤ (sq ^ ((k - 1) * V.deg) * a) := by
  obtain ⟨hk, φ, N, c1, ⟨x, ax, nx⟩, e1⟩ := hA
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨t, ht⟩ := fr.2.2.2.2.1.2.2.1 V₀
  lift t to Kˣ using Ne.isUnit fun e => B.Voc_unif_ne_zero V₀ ht (by rw [e, map_zero])
  have dV := one_le_place_degree fr.1 fr.2.1 V₀
  obtain ⟨M, hM, eM⟩ := c1.2.2.2.1
  have cz := centralElementAtPlace_mem_center (k := k + 1) V₀ t
  have az := isAdelicFamily_centralElementAtPlace (k := k + 1) V₀ t
  have dz : IsDeg (CentralElementAtPlace V₀ t (M * 1) : Fam ka K (k + 1)) ((M * (k + 1) * V₀.deg : ℕ) : ℤ) := by
    convert isDeg_centralElementAtPlace (k := k + 1) V₀ _ ht (M * 1) using 1
    push_cast; ring
  have zf : ∀ g, IsAdelicFamily g → φ (CentralElementAtPlace V₀ t (M * 1) * g) = φ g := fun g hg => by
    rw [← centralElementAtPlace_pow]; exact eM g _ hg (az _) (cz _)
  have hE : 1 ≤ M * (k + 1) * V₀.deg := Nat.mul_pos (Nat.mul_pos hM k.succ_pos) dV
  have c0 := isC0_of_isFiniteOrderCuspForm c1
  obtain ⟨n, f, f', A', E, fE, du, sp, pr⟩ := cl ka K F gen K0 om ψ k fr sq _ _ _ hsq c0.1 hE (az _) (cz _) dz
  obtain ⟨c, hc⟩ := sp φ c0 zf
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc x ax).symm.trans_ne nx)
  obtain ⟨-, cf, zi, ei⟩ := pr i
  have nz : ∑ d ∈ Finset.range (M * (k + 1) * V₀.deg), DegreeClassIntegral N d (φ * f' i) ≠ 0 := by
    simp only [degreeClassIntegral_linear_combination fs fr (isC0_of_isFiniteOrderCuspForm cf) f c hc]
    rw [Finset.sum_comm]
    simpa [← Finset.mul_sum, du] using left_ne_zero_of_mul hi
  have au' := isLeftRightInvariantOfLevel_mul (isC0_au_top c0) (au_top_of_isFiniteOrderCuspForm cf)
  have eA : ∀ V : P ka K, V.1 ∉ S → A' i V = A V := fun V hV =>
    Multiset.map_injective inv_injective (ot ka K F gen K0 om ψ _ fr sq _ _ φ (f' i) V _ _ hsq c0 (au_top_of_isFiniteOrderCuspForm cf) (e1 V hV).1 (e1 V hV).2 (ei V (e1 V hV).1).2.1
      ⟨hE, au', itg_add_deg_of_central_invariant g0 fs fr m0 c0 au' (az _) (cz _) dz fun g hg => congrArg₂ (· * ·) (zf g hg) (zi g hg).2⟩ nz)
  refine ⟨⟨hk, f' i, N, cf, ?_, fun V hV => ⟨(e1 V hV).1, ?_⟩⟩, E, fE, fun V hV => ?_⟩
  · by_contra! H
    refine nz (Finset.sum_eq_zero fun d _ => ?_)
    rw [mul_comm, degreeClassIntegral_linear_combination (n := 0) fs fr c0 (fun _ => 0) (fun _ => 0) (fun g hg => by simp [H g hg])]
    simp
  · have q := (ei V (e1 V hV).1).2.1
    rwa [Sat.inv, eA V hV] at q
  · obtain ⟨-, -, -, b, -⟩ := ei V (e1 V hV).1
    rw [eA V hV] at b
    refine ⟨fun j => (b j).1, fun y hy => ?_⟩
    rw [Nat.add_sub_cancel]
    exact isIntegral_pow_mul_of_isIntegral_esymm₂ (.of_pow two_pos (by rw [hsq]; exact isIntegral_natCast _)) (fun j => (b j).2) hy

theorem traceUniqueness_lemma_three_implication : FunctionFieldLFunctionRoots.WeilDifferentialExists → CuspFormHypothesesConjunction → U3 := by
  intro wd kf ka K _ fin _ _ l _ sq r hF _ hsq S A hA
  obtain ⟨m0, -, -, -, g0, -, -, -, -, -, fs, -, -, -, -, -, -, -, cl, -, ot, -⟩ := kf
  rcases isEmpty_or_nonempty (P ka K) with hP | ⟨⟨V₀⟩⟩
  · exact ⟨⊥, inferInstance, fun V => isEmptyElim V⟩
  obtain ⟨gen, K0, om, hW⟩ := wd ka K hF
  obtain ⟨ψ, hψ⟩ := ConstantExtensionBaseChange.exists_addChar_ne_one ka (PadicAlgCl l)
  have fr : IsGlobalCharacterFrame ka K (PadicAlgCl l) gen K0 om ψ := ⟨fin, hF, inferInstance, inferInstance, hW, hψ⟩
  obtain ⟨hi, E, fE, h⟩ := exists_numberField_esymm_mem_and_isIntegral cl ot m0 g0 fs fr hsq V₀ hA
  obtain ⟨-, E', -, h'⟩ := exists_numberField_esymm_mem_and_isIntegral cl ot m0 g0 fs fr hsq V₀ hi
  refine ⟨E, fE, fun V hV => ⟨(h V hV).1, fun a ha => ⟨(h V hV).2 a ha, ?_⟩⟩⟩
  rw [div_eq_mul_inv]
  exact (h' V hV).2 _ (Multiset.mem_map_of_mem _ ha)
end PadicSections.G.PurityGeneralLinear
