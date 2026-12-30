import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.ConstantTermFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.ConstantTermStatements
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.ConstantTermDecay
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG)
open UnitaryConverseTheorem.A (jH lA)
open TwistedTraceFormula.S (UB cT constantTermOnLevi MinimalConstantTermHyp)
open TwistedTraceFormula.S.BlockUnipotentRadical ArtinAllFieldsProofs.P3_11
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
def sg' (n a : ℕ) (i : Fin n) : ℝ := if (i : ℕ) < a then (n : ℝ) - a else -(a : ℝ)
theorem splitTorus_eq_diag_smul (a : ℕ) (t : ℝ) : jG (sA K n a t) = (LocalHarmonicAnalysis.FlathNumberField.aT (t • sg' n a) : GL (Fin n) (AdeleRingProduct K)) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [show (LocalHarmonicAnalysis.FlathNumberField.aT (t • sg' n a) : GL (Fin n) (AdeleRingProduct K)).val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA ((t • sg' n a) i) from rfl]
  show (((fun w => (sD ℝ n a t).val i j, fun w => (sD ℂ n a t).val i j), (1 : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) i j) : AdeleRingProduct K) = _
  by_cases e : i = j
  · subst e
    rw [diagonal_apply_eq, one_apply_eq, LocalHarmonicAnalysis.FlathNumberField.eA]
    refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) rfl <;>
      by_cases h : (i : ℕ) < a <;> simp [sD, sg', h, mul_comm]
  · rw [diagonal_apply_ne _ e, one_apply_ne e]
    refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) rfl <;> simp [sD, e]
theorem continuous_toAdelicGroup₂ : Continuous (tG : GL (Fin n) (AdeleRingProduct K) → AutomorphicRepresentationsGL.GA K (Fin n)) :=
  ((continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)).prodMk
    (continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w))).prodMk (SymplecticTransfer.glMap_cont continuous_snd)
theorem lA_conj_aT_eq_self (l : UnitaryConverseTheorem.Lev n) {a : ℕ} (hr : Refl l a) (t : ℝ) (y : UnitaryConverseTheorem.L1 K l) :
    (LocalHarmonicAnalysis.FlathNumberField.aT (t • sg' n a) : GL (Fin n) (AdeleRingProduct K))⁻¹ * lA l y * LocalHarmonicAnalysis.FlathNumberField.aT (t • sg' n a) = lA l y := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [LocalHarmonicAnalysis.FlathNumberField.aT_conj]
  by_cases h : l.β.blk j = l.β.blk i
  · have e : sg' n a j = sg' n a i := by simp only [sg', hr.2.2 j i h]
    simp [e, LocalHarmonicAnalysis.FlathNumberField.e_zero]
  · have z : (lA l y).val i j = 0 := dif_neg h
    rw [z, mul_zero]
theorem conj_cpt (β : SymplecticTransfer.Blocks n) (a : ℕ) (hr : ∀ j j' : Fin n, β.blk j = β.blk j' → ((j : ℕ) < a ↔ (j' : ℕ) < a)) {Kc : Set (UB K β)} (hK : IsCompact Kc) :
    ∃ Z : Set (GL (Fin n) (AdeleRingProduct K)), IsCompact Z ∧ ∀ t : ℝ, 0 ≤ t → ∀ u ∈ Kc,
      (LocalHarmonicAnalysis.FlathNumberField.aT (t • sg' n a) : GL (Fin n) (AdeleRingProduct K))⁻¹ * jH K n u.1 * LocalHarmonicAnalysis.FlathNumberField.aT (t • sg' n a) ∈ Z := by
  have cj : Continuous fun u : UB K β => jH K n u.1 :=
    (isClosedEmbedding_jG.continuous.comp continuous_subtype_val).comp continuous_subtype_val
  let C0 : Set (AdeleRingProduct K) := insert 0 (⋃ p : Fin n × Fin n,
    ((fun u : UB K β => (jH K n u.1).val p.1 p.2) '' Kc) ∪ ((fun u : UB K β => ((jH K n u.1)⁻¹).val p.1 p.2) '' Kc))
  have h0 : IsCompact C0 := (isCompact_iUnion fun p : Fin n × Fin n =>
    (hK.image ((SymplecticTransfer.gl_entry_cont p.1 p.2).comp cj)).union
      (hK.image ((SymplecticTransfer.gl_inv_entry_cont p.1 p.2).comp cj))).insert 0
  let C : Set (AdeleRingProduct K) := (fun q : ℝ × AdeleRingProduct K => ((algebraMap ℝ (ArchimedeanCompletionProduct K) q.1, 1) : AdeleRingProduct K) * q.2) '' (Set.Icc 0 1 ×ˢ C0)
  have hC : IsCompact C := (isCompact_Icc.prod h0).image
    ((((continuous_algebraMap ℝ (ArchimedeanCompletionProduct K)).comp continuous_fst).prodMk continuous_const).mul continuous_snd)
  have key : ∀ t : ℝ, 0 ≤ t → ∀ M : GL (Fin n) (AdeleRingProduct K), (∀ i j, β.blk j < β.blk i → M.val i j = 0) →
      (∀ i j, M.val i j ∈ C0) → ∀ i j,
      ((LocalHarmonicAnalysis.FlathNumberField.aT (t • sg' n a) : GL (Fin n) (AdeleRingProduct K))⁻¹ * M * LocalHarmonicAnalysis.FlathNumberField.aT (t • sg' n a)).val i j ∈ C := by
    intro t ht M hz hm i j
    rw [LocalHarmonicAnalysis.FlathNumberField.aT_conj]
    by_cases h : (t • sg' n a) j - (t • sg' n a) i ≤ 0
    · exact ⟨(Real.exp _, M.val i j), ⟨⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 h⟩, hm i j⟩, rfl⟩
    · rcases lt_or_ge (β.blk j) (β.blk i) with hb | hb
      · rw [hz i j hb, mul_zero]
        exact ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, Set.mem_insert _ _⟩, mul_zero _⟩
      · by_cases hij : (i : ℕ) ≤ j
        · refine absurd ?_ h
          have : sg' n a j ≤ sg' n a i := by
            simp only [sg']
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
            split_ifs <;> linarith
          simp only [Pi.smul_apply, smul_eq_mul, sub_nonpos]
          exact mul_le_mul_of_nonneg_left this ht
        · have e : β.blk j = β.blk i := le_antisymm (β.mono (show (j : ℕ) ≤ i by omega)) hb
          refine absurd ?_ h
          simp [sg', hr j i e]
  refine ⟨_, SymplecticTransfer.gl_closedEmb.isCompact_preimage ((LocalHarmonicAnalysis.Red.ent_cpt hC).prod (LocalHarmonicAnalysis.Red.ent_cpt hC)), fun t ht u hu => ?_⟩
  have z : ∀ v : UB K β, ∀ i j, i ≠ j → β.blk j ≤ β.blk i → (jH K n v.1).val i j = 0 := fun v i j hij h => by
    have := SymplecticTransfer.mem_unipotentRadicalGL.1 (mem_unipotentRadical_iff_mem_radGL.1 v.2) i j (by simp only [TwistedTraceFormula.S.wtL]; omega)
    rw [this, one_apply_ne hij]
  refine ⟨key t ht _ (fun i j h => z u i j (by rintro rfl; exact lt_irrefl _ h) h.le)
    (fun i j => Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨(i, j), .inl ⟨u, hu, rfl⟩⟩)), ?_⟩
  show ∀ i j, (((LocalHarmonicAnalysis.FlathNumberField.aT (t • sg' n a) : GL (Fin n) (AdeleRingProduct K))⁻¹ * jH K n u.1 * LocalHarmonicAnalysis.FlathNumberField.aT (t • sg' n a))⁻¹).val i j ∈ C
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
  refine key t ht _ (fun i j h => ?_)
    (fun i j => Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨(i, j), .inr ⟨u, hu, rfl⟩⟩))
  have := z u⁻¹ i j (by rintro rfl; exact lt_irrefl _ h) h.le
  simpa using this
variable {J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)} {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} {lam : (K →+* ℂ) → Multiset ℂ}
  {l : UnitaryConverseTheorem.Lev n} {ν : Measure (UB K l.β)} {E : Set (UB K l.β)}
theorem constantTermOnLevi_pointwise_decay (H : MinimalConstantTermHyp J F lam l ν E) (hF : HasUniformSplitDecay F) {a : ℕ} (hr : Refl l a) (y : UnitaryConverseTheorem.L1 K l) (x : AutomorphicRepresentationsGL.GA K (Fin n))
    (ε : ℝ) (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ‖constantTermOnLevi l ν E F (sA K n a m * x) y‖ ≤
      ε * Real.exp ((Module.finrank ℚ K : ℝ) * a * ((n : ℝ) - a) * n * m / 2) := by
  obtain ⟨q1, q2, q3, Kc, hKc, hEK⟩ := H.q
  obtain ⟨Z, hZ, hZm⟩ := conj_cpt l.β a hr.2.2 hKc
  obtain ⟨m₀, hm⟩ := hF a hr.1 hr.2.1 _
    (hZ.image (continuous_toAdelicGroup₂.comp (continuous_mul_const (lA l y * jG x)))) ε hε
  refine ⟨m₀, fun m hm₀ => ?_⟩
  rw [constantTermOnLevi_eq_cG, cG]
  refine (norm_setIntegral_le_of_norm_le_const (C := ε * Real.exp ((Module.finrank ℚ K : ℝ) * a * ((n : ℝ) - a) * n * m / 2))
    (by rw [q3]; exact ENNReal.one_lt_top) fun u hu => ?_).trans_eq (by simp [Measure.real, q3])
  have hz := hm m hm₀ _ ⟨_, hZm m (Nat.cast_nonneg m) u (hEK hu), rfl⟩
  have e : tG (jH K n u.1 * (lA l y * jG (sA K n a m * x))) =
      sA K n a m * tG ((LocalHarmonicAnalysis.FlathNumberField.aT ((m : ℝ) • sg' n a))⁻¹ * jH K n u.1 * LocalHarmonicAnalysis.FlathNumberField.aT ((m : ℝ) • sg' n a) *
        (lA l y * jG x)) := by
    conv_rhs => rw [← tG_jG_eq_self (sA K n a m), ← UnitaryConverseTheorem.A.toGLAdeles_mul, splitTorus_eq_diag_smul]
    conv_lhs => rw [map_mul, splitTorus_eq_diag_smul]
    congr 1
    conv_rhs => rw [← lA_conj_aT_eq_self l hr (m : ℝ) y]
    group
  show ‖F _‖ ≤ _
  rw [e]
  exact hz
end ArtinAllFieldsLemmas.ConstantTermDecay
open ArtinAllFieldsLemmas.ConstantTermDecay in
theorem ArtinAllFieldsProofs.P3_11.decayOfConstantTerm_holds : ArtinAllFieldsProofs.P3_11.DecayOfConstantTerm := by
  intro K _ n J F lam l ρ R ν E H hcb hb hF a hr x ε hε
  classical
  let τ : Fin l.β.r → ℝ := fun i => if ∃ j, l.β.blk j = i ∧ (j : ℕ) < a then (n : ℝ) - a else -(a : ℝ)
  have hτ : ∀ j, τ (l.β.blk j) = sg' n a j := fun j => by
    have : (∃ k, l.β.blk k = l.β.blk j ∧ (k : ℕ) < a) ↔ (j : ℕ) < a :=
      ⟨fun ⟨k, e, h⟩ => (hr.2.2 k j e).1 h, fun h => ⟨j, rfl, h⟩⟩
    simp only [τ, sg', this]
  have esA : ∀ m : ℕ, sA K n a m = TwistedTraceFormula.S.ArchimedeanLocalInduction.aT l ((m : ℝ) • ExtendByZeroOffPlaces l τ Finset.univ) := fun m => by
    refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) rfl <;>
      refine Units.ext (Matrix.ext fun i j => ?_) <;>
      simp only [TwistedTraceFormula.S.ArchimedeanLocalInduction.aT, TwistedTraceFormula.S.ArchimedeanLocalInduction.dG_val_eq_diagonal_exp, sA] <;>
      by_cases e : i = j <;> (try subst e) <;> by_cases h : (i : ℕ) < a <;>
      simp_all [sD, ExtendByZeroOffPlaces, sg', ← Complex.exp_eq_exp_ℂ, ← Real.exp_eq_exp_ℝ, mul_comm]
  obtain ⟨B, hBf, hB⟩ := fd R H hcb hb τ Finset.univ
  let V := Submodule.span ℂ ((fun b => TwistedTraceFormula.S.constantTermOnLevi l ν E F (b * x)) '' B)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (hBf.image _)
  set δ : ℕ → ℝ := fun m => Real.exp ((Module.finrank ℚ K : ℝ) * a * ((n : ℝ) - a) * n * m / 2) with hδ
  have mem : ∀ m : ℕ, ((δ m)⁻¹ : ℂ) • TwistedTraceFormula.S.constantTermOnLevi l ν E F (sA K n a m * x) ∈ V := fun m =>
    V.smul_mem _ (by rw [esA]; exact hB x m)
  let g : ℕ → V := fun m => ⟨_, mem m⟩
  have hg : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro y
    refine NormedAddCommGroup.tendsto_atTop.2 fun η hη => ?_
    obtain ⟨m₀, h⟩ := constantTermOnLevi_pointwise_decay H hF hr y x (η / 2) (by positivity)
    refine ⟨m₀, fun m hm => ?_⟩
    have p : 0 < δ m := Real.exp_pos _
    simp only [g, Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, sub_zero, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos p]
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (h m hm) (inv_nonneg.2 p.le)).trans_eq ?_) (half_lt_self hη)
    show (δ m)⁻¹ * (η / 2 * δ m) = _
    field_simp
  have hc : Continuous (R.pr.domRestrict V) := LinearMap.continuous_of_finiteDimensional _
  have h1 := (hc.tendsto 0).comp hg
  rw [map_zero] at h1
  obtain ⟨m₀, h⟩ := NormedAddCommGroup.tendsto_atTop.1 h1 ε hε
  refine ⟨m₀, fun m hm => ?_⟩
  have := (h m hm).le
  have p : 0 < δ m := Real.exp_pos _
  simp only [Function.comp_apply, sub_zero, LinearMap.domRestrict_apply, g, map_smul, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos p] at this
  rw [inv_mul_le_iff₀ p, mul_comm] at this
  exact this
