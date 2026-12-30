import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Purity.Part08
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Part06
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.B2 CommonElement LocalFactorRoots
variable {l r : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
theorem exists_bs_and_card_eq_pow [Finite ka] (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) : ∃ p f, ProductFormulaTraceTheory.IsFunctionFieldCharPrimeToEll l p ka K ∧ Nat.card ka = p ^ f := by
  have := Fintype.ofFinite ka
  obtain ⟨p, _, r, hp, hr⟩ := FiniteField.card' ka
  exact ⟨p, r, ⟨hp, fun e => hl (e ▸ CharP.cast_eq_zero ka p), ‹_›, ‹_›, hK⟩, Nat.card_eq_fintype_card.trans hr⟩
theorem sn_congr_of_eq_outside {A A' : Sat ka K (LadicAlgebraicClosure₂ l)} {Z : ValuationSubringSet K} (h : ∀ V : P ka K, V.1 ∉ Z → A V = A' V) (n : ℕ) : A.sn Z n = A'.sn Z n :=
  finsum_congr fun V => finsum_congr fun k => by rw [h V k.1]
theorem psm_sum_map_mul {F ι : Type} [Field F] (s : Finset ι) (M : ι → Multiset F) (c : ι → F) (n : ℕ) :
    psm (∑ i ∈ s, (M i).map (c i * ·)) n = ∑ i ∈ s, c i ^ n * psm (M i) n := by
  induction s using Finset.induction_on with
  | empty => simp [psm]
  | insert x T hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; simp [psm, mul_pow, Multiset.sum_map_mul_left]
theorem exists_isL_norm_of_reduction (lc : LC) (k0 : K0) [Finite ka] (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) {sq : LadicAlgebraicClosure₂ l} (hq : sq ^ 2 = Nat.card ka)
    {σ : Gal K l r} {S : Finset (P ka K)} {A : Sat ka K (LadicAlgebraicClosure₂ l)} {io : LadicAlgebraicClosure₂ l →+* ℂ} (hP : IsPureOffSet σ S A io) (Q Q' : ℝ → Prop)
    (h : ∀ d (τ : Gal K l d) C, τ.IsIrreducibleFiniteOrderDet ka → IsPureOffSet τ S C io → Cusp d sq (sS S) C → ∃ B B', C.IsPartialLFunction₄ (sS S) B B' ∧ (∀ b ∈ B, Q ‖io b‖) ∧ ∀ b ∈ B', Q' ‖io b‖) :
    ∃ B B', A.IsPartialLFunction₄ (sS S) B B' ∧ (∀ b ∈ B, Q ‖io b‖) ∧ ∀ b ∈ B', Q' ‖io b‖ := by
  obtain ⟨p, f, hB, hr⟩ := exists_bs_and_card_eq_pow hK hl
  obtain ⟨N, d, τ, la, a, b⟩ := (k0 ka K l sq r hK hl hq σ).2.2 ((S.finite_toSet.image Subtype.val).subset (by
    rintro _ ⟨x, rfl, n⟩; exact ⟨x, not_not.1 fun t => n (hP.2 x t).1.1, rfl⟩))
  have l0 : ∀ i, la i ≠ 0 := fun i e => by simpa [e] using (a i).2.1
  choose C c1 c2 using fun i => (lc ka K l sq (d i) hK hl hq).2.1 (τ i) (a i).1
  have u := fun i V hV => c2 i V ((a i).2.2 V (hP.2 V hV).1.1)
  have pu : ∀ i, IsPureOffSet (τ i) S (C i) io := fun i => ⟨hP.1, fun V hV => ⟨u i V hV, fun x hx => by
    obtain ⟨E, -, e⟩ := ((lc ka K l sq (d i) hK hl hq).2.2.2.2 _ (a i).1).2.1
    exact ((e V _ (u i V hV)).2 x hx).1 io⟩⟩
  have e : ∀ V ∉ S, A V = ∑ i, (C i V).map (la i ^ V.deg * ·) := fun V hV => by
    obtain ⟨w, hw, hg⟩ := ProductFormulaTraceTheory.CongruenceComparison.fx hB V
    rw [← (hP.2 V hV).1.2 w hw _ hg, b _ _ (actsAsPowerOnRootsOfUnity_of_frobAt hK V hw hg), roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => (Matrix.charpoly_monic _).ne_zero)]
    simp only [roots_charpoly_smul_eq_map _ (pow_ne_zero _ (l0 _)), fun i => (u i V hV).2 w hw _ hg]
    rfl
  have l1 : ∀ i, ‖io (la i)‖ = 1 := fun i => by
    have := FunctionFieldLFunctionRoots.infPl_holds ka K hK
    obtain ⟨V, hV⟩ := Infinite.exists_notMem_finset S
    obtain ⟨x, hx⟩ : ∃ x, x ∈ C i V := Multiset.card_pos_iff_exists_mem.1 (by
      rw [(iv_and_eq_charpoly_roots_of_rt hB (u i V hV)).2, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact (a i).1.1)
    have := (hP.2 V hV).2 _ (e V hV ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ hx⟩)
    rw [map_mul, norm_mul, ((pu i).2 V hV).2 x hx, mul_one, map_pow, norm_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt (ProductFormulaTraceTheory.KroneckerEigenvalues.d1 hB V))).1 this
  choose B B' h1 h2 h3 using fun i => h _ _ _ (a i).1 (pu i) (cuspidal_mono_places (c1 i) fun V hV => not_mem_ramified_iff_unramified.2 (u i V (mt mS.2 hV)).1)
  have m : ∀ {M : Fin N → Multiset (LadicAlgebraicClosure₂ l)} {x}, x ∈ ∑ i, (M i).map (la i * ·) → ∃ i, ∃ y ∈ M i, ‖io x‖ = ‖io y‖ := fun hx => by
    obtain ⟨i, -, hx⟩ := Multiset.mem_sum.1 hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact ⟨i, y, hy, by rw [map_mul, norm_mul, l1, one_mul]⟩
  refine ⟨∑ i, (B i).map (la i * ·), ∑ i, (B' i).map (la i * ·), ⟨fun k => ?_, fun n hn => ?_⟩, fun x k => ?_, fun x k => ?_⟩
  · obtain ⟨i, y, hy, e⟩ := m k
    obtain rfl : y = 0 := by simpa using e.symm
    exact (h1 i).1 hy
  · have F := finite_places_deg_dvd₃ hB hr hn
    rw [psm_sum_map_mul, psm_sum_map_mul, ← Finset.sum_sub_distrib]
    simp only [← mul_sub, ← fun i => (h1 i).2 n hn, snf F, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x k => ?_
    obtain ⟨k1, k⟩ := (@Finset.mem_filter _ _ (_) _ _).1 k
    rw [e x (mt mS.2 k), psm_sum_map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, Nat.mul_div_cancel' (F.mem_toFinset.1 k1), mul_left_comm]
  · obtain ⟨i, y, hy, e⟩ := m k
    exact e ▸ h2 i y hy
  · obtain ⟨i, y, hy, e⟩ := m k
    exact e ▸ h3 i y hy
theorem lFunctionRootPoleBounds_of_langlands : FunctionFieldLFunctionRoots.WeilDifferentialExists → CuspFormHypothesesConjunction → LC → K0 → LFunctionRootPoleBounds := by
  intro wd kf lc k0 ka K _ _ _ _ l _ sq r hK hl hq σ S A io hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r3, or, -⟩ := kf
  obtain ⟨gen, K1, om, ψ, fr⟩ := exists_genusZeroFrobeniusCriterion wd hK l
  obtain ⟨p, f, hB, hr⟩ := exists_bs_and_card_eq_pow hK hl
  let o : Gal K l 1 := ⟨1, continuous_const, ⊥, inferInstance, fun g i j => by
    rw [Subsingleton.elim j i]; simp⟩
  have u : ∀ V : P ka K, o.Unr V := fun _ _ _ _ _ => rfl
  obtain ⟨C, c1, c2⟩ := (lc ka K l sq 1 hK hl hq).2.1 o ⟨le_rfl, Set.finite_empty.subset fun _ ⟨x, _, n⟩ => n (u x), eq_top_iff.2 fun M _ => by
    have : M = M 0 0 • (o.ρ 1).val := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
    exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩), by simp [o]⟩
  have c3 : ∀ V, C V = {1} := fun V => by
    rw [(iv_and_eq_charpoly_roots_of_rt hB (c2 V (u V))).2]
    simp only [o, MonoidHom.one_apply, Units.val_one, Matrix.charpoly_one, Fintype.card_fin, pow_one]
    rw [← C_1, roots_X_sub_C]
  replace c1 := cuspidal_mono_places (S' := sS S) c1 fun V _ => not_mem_ramified_iff_unramified.2 (u V)
  refine exists_isL_norm_of_reduction lc k0 hK hl hq hP (· < (Nat.card ka : ℝ)) (· = (Nat.card ka : ℝ)) fun d τ D _ _ cu => ?_
  obtain ⟨B, B', h⟩ := r3 ka K _ gen K1 om ψ d fr sq S D hq hP.1 cu 1 C c1
  refine ⟨B, B', ?_, or ka K _ gen K1 om ψ d fr sq S D hq hP.1 cu 1 C B B' io c1 h⟩
  convert h.1
  funext V; simp [Sat.mul, Sat.inv, c3]; exact ((Multiset.bind_singleton _ id).trans (Multiset.map_id _)).symm
end PadicSections.G.PurityGeneralLinear
