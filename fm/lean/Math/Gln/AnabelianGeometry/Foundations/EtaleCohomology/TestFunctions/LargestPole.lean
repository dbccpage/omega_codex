import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.TestFunctions
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.MatrixCriterion
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Ramification
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.ConstantSubfield
import Gln.AnabelianGeometry.Foundations.Valuations.Inertia.InertiaClosed
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.InertiaClosed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TestFunctionExceptionalSet
open HE HR AffineCurveCorrespondences PuncturedLineSections Sa MarkedLineValuations
variable {p l : ℕ} [hp : Fact p.Prime] [Fact l.Prime] (hpl : p ≠ l) {ka K : Type} [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K] (hK : B.IsFunField ka K)

omit hp in
theorem cp : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p

theorem as_mem {F : Type} [Field F] (s : ValuationSubring F) {y : F} (h : y ∉ s) : s.valuation (y ^ p - y) = s.valuation y ^ p := by
  have h1 : 1 < s.valuation y := not_le.1 fun h' => h ((s.valuation_le_one_iff y).1 h')
  rw [Valuation.map_sub_eq_of_lt_left, map_pow]
  rw [map_pow]; exact lt_self_pow₀ h1 hp.out.one_lt
theorem mem_of_as {F : Type} [Field F] (s : ValuationSubring F) {y : F} (h : y ^ p - y ∈ s) : y ∈ s := by
  by_contra hn
  have h1 : 1 < s.valuation y := not_le.1 fun h' => hn ((s.valuation_le_one_iff y).1 h')
  have := (s.valuation_le_one_iff _).2 h
  rw [as_mem s hn] at this
  exact (one_lt_pow₀ h1 hp.out.ne_zero).not_ge this
omit [CharP K p] in
theorem k_le (s : ValuationSubring (Cl K)) {x : Cl K} (hx : x ∈ kSet (K := K) p) : s.valuation x ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  · exact (LabelledCurveModuli.valuation_constant_eq_one₆ hx h).le
omit hp in
theorem k_sep {x : Cl K} (hx : x ∈ kSet (K := K) p) : x ∈ separableClosure K (Cl K) := by
  obtain ⟨n, hn, h⟩ := hx
  exact (galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))).of_dvd (minpoly.dvd K x (by simp [h]))
omit hp in
theorem as_sep {y : Cl K} (h : y ^ p - y ∈ separableClosure K (Cl K)) : IsSeparable K y := by
  refine IsSeparable.of_algebra_isSeparable_of_isSeparable K (E := separableClosure K (Cl K)) ?_
  have : CharP (separableClosure K (Cl K)) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  have hs : (Polynomial.X ^ p - Polynomial.X - Polynomial.C ⟨_, h⟩ : Polynomial (separableClosure K (Cl K))).Separable := by
    refine ⟨0, -1, ?_⟩
    simp [Polynomial.derivative_X_pow]
  exact hs.of_dvd (minpoly.dvd _ y (by simp))

include hpl hK
theorem res (s : ValuationSubring (Cl K)) (hs : s ≠ ⊤) : ∃ r : s →+* Cl K, ∀ (x : s) c, c ∈ kSet (K := K) p → (r x = c ↔ s.valuation (x - c) < 1) := by
  have := cp (p := p) (K := K)
  obtain ⟨r, hr, -⟩ := (FermatCoverSystems.pc_holds₂ p l hpl ka K hK ⟨⊥, ∅⟩ s inferInstance hs).1
  refine ⟨(kF (K := K) p).subtype.comp r, fun x c hc => ⟨fun h => h ▸ hr x, fun h => ?_⟩⟩
  by_contra hne
  have h1 := LabelledCurveModuli.valuation_constant_eq_one₆ (u := s) (LabelledCurveModuli.sub_mem_constants₂ (LabelledCurveModuli.mem_constants_of_mem_constantField (r x).2) hc) (sub_ne_zero.2 hne)
  have h2 := s.valuation.map_sub_lt h (hr x)
  rw [sub_sub_sub_cancel_left, h1] at h2
  exact h2.false

theorem uv (s : ValuationSubring (Cl K)) (hs : s ≠ ⊤) (y : Cl K) (hy : IsSeparable K y) (h : ∀ g, InertAt g s → g y = y) :
    ∃ u : K, s.valuation y = s.valuation (algebraMap K _ u) := by
  by_cases h0 : y = 0
  · exact ⟨0, by simp [h0]⟩
  let X : Cv K := ⟨⊥, ∅⟩
  obtain ⟨t, htX, -, htM⟩ := (FermatCoverSystems.pc_holds₂ p l hpl ka K hK X s inferInstance hs).2.2.2.1
  let _ : Algebra K (AdjoinOverConstants p X ∅) := ((BaseFieldInclusionAdjoin p X).comp (algebraMap K X.F)).toAlgebra
  have : IsScalarTower K (AdjoinOverConstants p X ∅) (Cl K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨t0, ht0F, ht00, m, hm⟩ := functionField_ram p X (isFunField_constantExtension p l hpl hK X inferInstance) s hs y (hy.tower_top _) h0
    (fun σ h1 h2 => h (σ.restrictScalars K) ⟨h1, h2⟩)
  obtain ⟨m', hm'⟩ := htM.2.2.2 t0 (mem_tower_of_mem_adjoinOverConstants p X ht0F) ht00
  obtain ⟨u, rfl⟩ := IntermediateField.mem_bot.1 htX
  exact ⟨u ^ (m' * m), by rw [hm, hm', ← zpow_mul, map_zpow₀, map_zpow₀]⟩

omit hpl hK in
def Big (p : ℕ) {D : ℕ} (f : Fin (D + 1) → K) (V : ValuationSubring K) : Prop :=
  1 < V.valuation (f 0) ∧ (∀ i : Fin D, V.valuation (f i.succ) < V.valuation (f 0)) ∧ ∀ u, V.valuation (f 0) ≠ V.valuation (u ^ p)

omit hpl hK in
theorem equiv (s : ValuationSubring (Cl K)) : (below s).valuation.IsEquiv (s.valuation.comap (algebraMap K (Cl K))) := by
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]; rfl

theorem ram {D : ℕ} (f : Fin (D + 1) → K) (s : ValuationSubring (Cl K)) (hs : s ≠ ⊤) (hf : Big p f (below s)) (g : Fin (D + 1) → Cl K)
    (hg : ∀ i, g i ∈ kSet (K := K) p) (h0 : g 0 ≠ 0) (y : Cl K) (hy : y ^ p - y = ∑ i, g i * algebraMap K _ (f i)) : ∃ γ, InertAt γ s ∧ γ y ≠ y := by
  by_contra hn
  push Not at hn
  obtain ⟨u, hu⟩ := uv hpl hK s hs y (as_sep (p := p) (hy ▸ sum_mem fun i _ => mul_mem (k_sep (hg i)) (IntermediateField.algebraMap_mem _ _))) hn
  have h1 : 1 < s.valuation (algebraMap K _ (f 0)) := (equiv s).one_lt_iff_one_lt.1 hf.1
  have h2 : s.valuation (g 0 * algebraMap K _ (f 0)) = s.valuation (algebraMap K _ (f 0)) := by rw [map_mul, LabelledCurveModuli.valuation_constant_eq_one₆ (hg 0) h0, one_mul]
  have h3 : s.valuation (y ^ p - y) = s.valuation (algebraMap K _ (f 0)) := by
    rw [hy, Fin.sum_univ_succ, Valuation.map_add_eq_of_lt_left, h2]
    rw [h2]
    refine Valuation.map_sum_lt _ (zero_lt_one.trans h1).ne' fun i _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (k_le s (hg _))).trans_lt ((equiv s).lt_iff_lt.1 (hf.2.1 i))
  have h4 : y ∉ s := fun h => by
    have := (s.valuation_le_one_iff _).2 (s.toSubring.sub_mem (s.toSubring.pow_mem h p) h)
    rw [h3] at this; exact h1.not_ge this
  rw [as_mem s h4, hu, ← map_pow, ← map_pow] at h3
  exact hf.2.2 u ((equiv s).eq_iff.2 h3.symm)

omit hpl hK in
def Bad (p : ℕ) {D : ℕ} (f : Fin (D + 1) → K) (N : Subgroup (GK K)) (s : ValuationSubring (Cl K)) : Set (Cl K) :=
  {c | ∃ (g : Fin (D + 1) → Cl K) (y : Cl K), g 0 = c ∧ (∀ i, g i ∈ kSet (K := K) p) ∧ y ^ p - y = ∑ i, g i * algebraMap K _ (f i) ∧ ∀ γ ∈ N, InertAt γ s → γ y = y}

theorem bad_fin {D : ℕ} (f : Fin (D + 1) → K) (N : Subgroup (GK K)) [N.FiniteIndex] (s : ValuationSubring (Cl K)) (hs : s ≠ ⊤) (hf : Big p f (below s)) :
    (Bad p f N s).Finite := by
  have := cp (p := p) (K := K)
  let I := absGaloisInertiaSubgroup s
  have hI : ∀ γ : I, ∀ c ∈ kSet (K := K) p, γ.1 c = c := fun γ =>
    ((((FermatCoverSystems.pc_holds₂ p l hpl ka K hK ⟨⊥, ∅⟩ s inferInstance hs).2.2.1 γ.1 (by
      ext a; exact (I.inv_mem γ.2).1 a)).1).2 γ.2).2
  have hc := fun c : Bad p f N s => c.2
  choose g y h0 h1 h2 h3 using hc
  have hfin : Finite {x : Cl K | x ^ p - x = 0} := by
    have := Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero (Cl K) hp.out.one_lt)
    exact Set.Finite.to_subtype (by simpa [Polynomial.IsRoot] using this)
  let φ : Bad p f N s → (I ⧸ N.subgroupOf I) → {x : Cl K | x ^ p - x = 0} := fun c q => ⟨q.out.1 (y c) - y c, by
    have := congrArg q.out.1 (h2 c)
    simp only [map_sub, map_pow, map_sum, map_mul, hI _ _ (h1 c _), AlgEquiv.commutes] at this
    rw [← h2 c] at this
    show _ - _ = 0
    rw [sub_pow_char]; linear_combination this⟩
  refine Finite.of_injective φ fun c c' h => ?_
  by_contra hne
  obtain ⟨γ, hγ, hm⟩ := ram hpl hK f s hs hf (g c - g c') (fun i => LabelledCurveModuli.sub_mem_constants₂ (h1 c i) (h1 c' i))
    (by rw [Pi.sub_apply, h0, h0]; exact sub_ne_zero.2 fun e => hne (Subtype.ext e)) (y c - y c') (by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, ← h2, sub_pow_char]; ring)
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf I) ⟨γ, hγ⟩
  have e := congrArg Subtype.val (congrFun h (QuotientGroup.mk ⟨γ, hγ⟩))
  simp only [φ, hn, Subgroup.coe_mul, AlgEquiv.mul_apply] at e
  rw [h3 c n.1.1 n.2 n.1.2, h3 c' n.1.1 n.2 n.1.2] at e
  apply hm
  rw [map_sub]; linear_combination e

theorem bad_all {D : ℕ} (f : Fin (D + 1) → K) (N : Subgroup (GK K)) [N.FiniteIndex] [hN : N.Normal] (S : ValuationSubringSet K) (hS : S.Finite)
    (hf : ∀ s : ValuationSubring (Cl K), s ≠ ⊤ → below s ∈ S → Big p f (below s)) :
    ∃ a : MvPolynomial (Fin (D + 1)) ka, a ≠ 0 ∧ ∀ (g : Fin (D + 1) → Cl K) s, s ≠ ⊤ → below s ∈ S → g 0 ∈ Bad p f N s → MvPolynomial.aeval g a = 0 := by
  have h1 : ∀ V ∈ S, {c | ∃ s, s ≠ ⊤ ∧ below s = V ∧ c ∈ Bad p f N s}.Finite := by
    intro V hV
    rcases Set.eq_empty_or_nonempty {c | ∃ s, s ≠ ⊤ ∧ below s = V ∧ c ∈ Bad p f N s} with h | ⟨-, w, hw, rfl, -⟩
    · rw [h]; exact Set.finite_empty
    obtain ⟨T, hT⟩ := (FermatCoverSystems.pc_holds₂ p l hpl ka K hK ⟨⊥, ∅⟩ w inferInstance hw).2.2.2.2.2
    refine (Set.Finite.biUnion (T.finite_toSet.inter_of_left {v | v ≠ ⊤ ∧ below v ∈ S}) fun v hv => bad_fin hpl hK f N v hv.2.1 (hf v hv.2.1 hv.2.2)).subset ?_
    rintro c ⟨s, hs, hb, g, y, h0, h1, h2, h3⟩
    obtain ⟨v, hv, σ, hσ, rfl⟩ := hT s (by
      ext ⟨a, ha⟩
      obtain ⟨u, rfl⟩ := IntermediateField.mem_bot.1 ha
      exact SetLike.ext_iff.1 hb u)
    have hbv : below (act σ v) = below v := by
      ext u; show σ.symm (algebraMap K _ u) ∈ v ↔ _; rw [AlgEquiv.commutes]; rfl
    refine Set.mem_biUnion (x := v) ⟨hv, (InertiaClosedness.act_ne_top σ v).1 hs, by rw [← hbv, hb]; exact hV⟩ ⟨g, σ.symm y, h0, h1, ?_, fun γ hγ hi => ?_⟩
    · apply σ.injective
      simp only [map_sub, map_pow, map_sum, map_mul, hσ.2 _ (h1 _), AlgEquiv.commutes, AlgEquiv.apply_symm_apply, h2]
    · apply σ.injective
      rw [AlgEquiv.apply_symm_apply]
      exact h3 (σ * γ * σ⁻¹) (hN.conj_mem _ hγ _) ((InertiaClosedness.inert_conj _ _ _).2 (by simpa [mul_assoc] using hi))
  have h2 := hS.biUnion h1
  refine ⟨Polynomial.toMvPolynomial 0 (∏ c ∈ h2.toFinset, minpoly ka c), ?_, fun g s hs hb hg => ?_⟩
  · rw [Ne, map_eq_zero_iff _ (Polynomial.toMvPolynomial_injective 0), Finset.prod_eq_zero_iff]
    rintro ⟨c, hc, h⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion] at hc
    obtain ⟨V, -, s, -, -, g, y, rfl, h1, -⟩ := hc
    obtain ⟨n, hn, e⟩ := h1 0
    refine minpoly.ne_zero (IsAlgebraic.isIntegral ⟨_, FiniteField.X_pow_card_pow_sub_X_ne_zero ka (n := n) (by omega) hp.out.one_lt, by simp [e]⟩) h
  · rw [MvPolynomial.aeval_toMvPolynomial, map_prod]
    exact Finset.prod_eq_zero (i := g 0) (h2.mem_toFinset.2 (Set.mem_biUnion hb ⟨s, hs, rfl, hg⟩)) (minpoly.aeval _ _)
end PadicSections.G.FunctionFieldLanglands.TestFunctionExceptionalSet
