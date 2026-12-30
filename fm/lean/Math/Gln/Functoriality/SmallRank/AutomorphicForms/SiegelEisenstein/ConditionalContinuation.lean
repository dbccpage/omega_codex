import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.FredholmFiniteness
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.GodementMeasureLemmas
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ProductFormulaRings
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
namespace SiegelEisensteinContinuation
section swap
variable {X : Type}
def sw (d : EisensteinContinuation.Data X) : EisensteinContinuation.Data X := { d with 𝒲₁ := d.𝒲₂, 𝒲₂ := d.𝒲₁ }
theorem swapSubspaceData_sup (d : EisensteinContinuation.Data X) : (sw d).𝒲 = d.𝒲 := sup_comm _ _
theorem facts_sw_of_facts {d : EisensteinContinuation.Data X} (h : d.Facts) : (sw d).Facts := by
  have e : ∀ {w}, w ∈ (sw d).𝒲 → w ∈ d.𝒲 := fun {w} hw => by rwa [swapSubspaceData_sup] at hw
  have e' : ∀ {w}, w ∈ d.𝒲 → w ∈ (sw d).𝒲 := fun {w} hw => by rwa [swapSubspaceData_sup]
  obtain ⟨b, s, g, i, si, he, de, br, l⟩ := h
  refine ⟨{ b with W_le := fun w hw => b.W_le (e hw) },
    ⟨by rw [swapSubspaceData_sup d]; exact s.fd, fun w hw => s.bd w (e hw), fun w hw => s.z w (e hw)⟩, g, i,
    ⟨si.cover, si.pos, si.low, si.nrm, si.top⟩,
    { he with
      W := fun h s w hw => e' (he.W h s w (e hw))
      ent := fun h w hw => he.ent h w (e hw)
      inv := fun s₀ => let ⟨h, hh⟩ := he.inv s₀; ⟨h, fun w hw => hh w (e hw)⟩
      eis := fun h s hs w hw => he.eis h s hs w (e hw) }, de,
    { mem := fun b hb w hw => br.mem b hb w (e hw)
      int := fun b hb w hw => br.int b hb w (e hw)
      ctQ := fun b hb w hw => br.ctQ b hb w (e hw)
      ctP := fun b hb w hw => br.ctP b hb w (e hw)
      M₁ := br.M₂
      M₂ := br.M₁
      unfoldingOrthogonalCusp := fun s hs w hw => br.unfoldingOrthogonalCusp s hs w (e hw) },
    { l with
      orth := fun w hw => l.orth w (e hw)
      W_le := fun w hw => l.W_le (e hw)
      proj := fun Φ hΦ hz => let ⟨w, hw, c⟩ := l.proj Φ hΦ hz; ⟨w, e' hw, c⟩ }⟩
def HasEisensteinContinuation (d : EisensteinContinuation.Data X) (W : Submodule ℂ (X → ℂ)) (f : X → ℂ) : Prop :=
  ∃ (D : ℂ → ℂ) (Et : ℂ → X → ℂ) (k : ℕ) (μ : Fin k → ℂ → ℂ)
  (f' : Fin k → X → ℂ) (X₀ : ℝ), Differentiable ℂ D ∧ D ≠ 0 ∧ (∀ j, Differentiable ℂ (μ j) ∧ f' j ∈ W) ∧
  (∀ s₀, EisensteinContinuation.Good d.𝒞 d.nrm s₀ Et) ∧
  (∀ s : ℂ, X₀ < s.re → Et s = D s • d.EisensteinSum (d.flatSection s f) ∧
    (∀ x, Integrable (fun u => d.flatSection s f (d.wu u x)) d.νU) ∧
    D s • d.IntertwiningOperator (d.flatSection s f) = ∑ j, μ j s • d.flatSection (-s) (f' j)) ∧
  ∀ s : ℂ, s.re < -X₀ → Et s = ∑ j, μ j s • d.EisensteinSum (d.flatSection (-s) (f' j))
theorem siegelEisenstein_of_mem_fst {d : EisensteinContinuation.Data X} (h : d.Facts) {f} (hf : f ∈ d.𝒲₁) : HasEisensteinContinuation d d.𝒲₂ f := EisensteinContinuation.eisensteinContinuation_holds _ d h f hf
theorem siegelEisenstein_of_mem_snd {d : EisensteinContinuation.Data X} (h : d.Facts) {f} (hf : f ∈ d.𝒲₂) : HasEisensteinContinuation d d.𝒲₁ f :=
  EisensteinContinuation.eisensteinContinuation_holds _ (sw d) (facts_sw_of_facts h) f hf
end swap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
theorem sec_zero {du} : Sec π du (0 : AdelicUnitaryNN E n → ℂ) := by
  refine ⟨continuous_const, ?_, fun _ _ _ => rfl, fun x => ⟨0, zero_mem _, fun a => by simp⟩⟩
  have : Submodule.span ℂ ((fun k => rt k (0 : AdelicUnitaryNN E n → ℂ)) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) ≤ ⊥ :=
    Submodule.span_le.2 (by rintro _ ⟨k, -, rfl⟩; exact (rfl : rt k (0 : AdelicUnitaryNN E n → ℂ) = 0))
  exact Submodule.finiteDimensional_of_le this
theorem sec_add {du} {f g : AdelicUnitaryNN E n → ℂ} (hf : Sec π du f) (hg : Sec π du g) : Sec π du (f + g) := by
  refine ⟨hf.1.add hg.1, ?_, fun u hu x => ?_, fun x => ?_⟩
  · have h1 : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)))) := hf.2.1
    have h2 : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k g) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)))) := hg.2.1
    have : Submodule.span ℂ ((fun k => rt k (f + g)) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) ≤
        Submodule.span ℂ ((fun k => rt k f) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) ⊔
        Submodule.span ℂ ((fun k => rt k g) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) :=
      Submodule.span_le.2 (by
        rintro _ ⟨k, hk, rfl⟩
        exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨k, hk, rfl⟩))
    exact Submodule.finiteDimensional_of_le this
  · simp [hf.2.2.1 u hu x, hg.2.2.1 u hu x]
  · obtain ⟨φ, h, a⟩ := hf.2.2.2 x
    obtain ⟨φ', h', a'⟩ := hg.2.2.2 x
    exact ⟨φ + φ', add_mem h h', fun b => by simp [a b, a' b, mul_add]⟩
theorem sec_smul {du} (c : ℂ) {f : AdelicUnitaryNN E n → ℂ} (hf : Sec π du f) : Sec π du (c • f) := by
  refine ⟨hf.1.const_smul c, ?_, fun u hu x => ?_, fun x => ?_⟩
  · have h1 : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)))) := hf.2.1
    have : Submodule.span ℂ ((fun k => rt k (c • f)) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) ≤
        Submodule.span ℂ ((fun k => rt k f) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) :=
      Submodule.span_le.2 (by
        rintro _ ⟨k, hk, rfl⟩
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, hk, rfl⟩))
    exact Submodule.finiteDimensional_of_le this
  · simp [hf.2.2.1 u hu x]
  · obtain ⟨φ, h, a⟩ := hf.2.2.2 x
    exact ⟨c • φ, Submodule.smul_mem _ c h, fun b => by simp [a b]; ring⟩
theorem sec_W {du} {f w : AdelicUnitaryNN E n → ℂ} (h : w ∈ 𝒲 π f du) : Sec π du w := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx.1
  | zero => exact sec_zero
  | add x y _ _ hx hy => exact sec_add hx hy
  | smul c x _ hx => exact sec_smul c hx
theorem self_W {du} {f : AdelicUnitaryNN E n → ℂ} (hf : Sec π du f) : f ∈ 𝒲 π f du :=
  Submodule.subset_span ⟨hf, fun x => Submodule.subset_span ⟨(x, 1), funext fun k => by simp [onK, rt]⟩⟩
theorem unitaryDatumH_parabolicWeight_neg {j : ℕ} (hj : j ≤ n) (i : EvenUnitaryIndex n) : (unitaryDatumH E n).maximalParabolicCocharacter₂ j ((unitaryDatumH E n).τ i) = -(unitaryDatumH E n).maximalParabolicCocharacter₂ j i := by
  have := (unitaryDatumH E n).neg i
  have hj' : (j : ℤ) ≤ ((unitaryDatumH E n).n : ℤ) := by exact_mod_cast hj
  simp only [UnitaryBorelDatum.maximalParabolicCocharacter₂, this]
  split_ifs <;> omega
theorem unitaryDatumH_parabolicWeight_mono (j : ℕ) (i i' : EvenUnitaryIndex n) (h : (unitaryDatumH E n).wt i ≤ (unitaryDatumH E n).wt i') :
    (unitaryDatumH E n).maximalParabolicCocharacter₂ j i ≤ (unitaryDatumH E n).maximalParabolicCocharacter₂ j i' := by
  simp only [UnitaryBorelDatum.maximalParabolicCocharacter₂]
  split_ifs <;> omega
theorem exists_setup (base : Base) (hU : Unr E) (hn : 1 ≤ n) (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (cen : AutomorphicRepresentationsGL.Cen π.1 0) :
    Nonempty (Setup π) := by
  obtain ⟨Ω, c, h1, h2⟩ := base.2.1 E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU
  have hm := base.2.2.2.1 E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU
  have hq : ∀ j : PositiveIndexUpTo n, ∃ ν F, IsQ (ΓH E n) (unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (maximalParabolicWeight n j.1)) ν F := fun j => by
    rw [← unitaryDatumH_wQ (E := E) n j.1 j.2.2]
    exact (hm.2.2.2.2 _ (unitaryDatumH_parabolicWeight_neg j.2.2) (unitaryDatumH_parabolicWeight_mono j.1)).1
  choose ν F q using hq
  obtain ⟨-, μL, DL, a1, a2, a3⟩ := π.2
  obtain ⟨D, hD⟩ := ((hm.2.2.2.1 (Measure.haar)) inferInstance).2.1
  exact ⟨⟨hn, cen, Measure.haar, inferInstance, D, hD, μL, a1, DL, a2, a3, ν, F, q, Ω, c, h1, h2⟩⟩
theorem data_flatSection_eq (hst : SiegelHeightProperties E n) (S : Setup π) (f) (s : ℂ) (w) : (S.data f).flatSection s w = fl s w := funext fun x => by
  show Complex.exp (s * (Real.log (hH x) : ℝ)) * w x = _
  rw [fl, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (hst.2.1 x).ne'),
    Complex.ofReal_log (hst.2.1 x).le, mul_comm s]
theorem Eis_eq (S : Setup π) (f Φ) : (S.data f).EisensteinSum Φ = eis Φ := funext fun x => tsum_congr fun q => one_mul _
theorem Mop_eq (S : Setup π) (f Φ x) : (S.data f).IntertwiningOperator Φ x =
    ∫ u, Φ ((w0 n _)⁻¹ * u.1 * x) ∂S.ν ⟨n, S.hn, le_rfl⟩ := one_mul _
theorem nrm_le (ht1 : ∀ g : GL (EvenUnitaryIndex n) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E), 1 ≤ ht g) (g : AdelicUnitaryNN E n) : unitaryQuotientHeight g ≤ ht g.1 :=
  (ciInf_le ⟨1, by rintro _ ⟨γ, rfl⟩; exact ht1 _⟩ (1 : ΓH E n)).trans_eq (by simp)
end SiegelEisensteinContinuation
open SiegelEisensteinContinuation
theorem tEis : SiegelEisensteinAssembly := by
  intro tH tAdm tBasic tHecke tBruhat tLevi base E _ _ _ n hU hn π cen ν D₀ hq
  have hst : SiegelHeightProperties E n := tH base E n hU hn
  obtain ⟨S⟩ := exists_setup base hU hn π cen
  have facts : ∀ du f, Sec π du f → (S.data f).Facts := fun du f hf => by
    have a := tAdm base E n hU hn hst π S du f hf
    obtain ⟨b, s, g, i, si, de⟩ := tBasic base E n hU hn hst π S du f hf a
    exact ⟨b, s, g, i, si, tHecke base E n hU hn hst π S du f hf a s.bd, de,
      tBruhat base E n hU hn hst π S du f hf a s.bd, tLevi base E n hU hn hst π S du f hf a s.bd⟩
  have ht1 := (base.2.2.1 E (EvenUnitaryIndex n)).1
  refine ⟨fun du f hf s hs x => ?_, fun du f hf => ?_⟩
  · have := EisensteinContinuation.stA _ (S.data f) (facts du f hf) f (by
      cases du
      · exact Submodule.mem_sup_left (self_W hf)
      · exact Submodule.mem_sup_right (self_W hf)) s hs x
    rw [data_flatSection_eq hst] at this
    exact this.congr fun q => one_mul _
  · have hC : HasEisensteinContinuation (S.data f) (𝒲 π f (!du)) f := by
      cases du
      · exact siegelEisenstein_of_mem_fst (facts _ f hf) (self_W hf)
      · exact siegelEisenstein_of_mem_snd (facts _ f hf) (self_W hf)
    obtain ⟨D, Et, k, μ, f', X, h1, h2, h3, h4, h5, h6⟩ := hC
    obtain rfl : ν = S.ν ⟨n, S.hn, le_rfl⟩ := hq.meas_eq (S.q ⟨n, S.hn, le_rfl⟩)
    simp only [data_flatSection_eq hst, Eis_eq] at h5 h6
    refine ⟨D, Et, k, μ, f', X, h1, h2, fun j => ⟨(h3 j).1, sec_W (h3 j).2⟩, fun x s => ?_, fun s => ?_, fun s => ?_,
      fun s hs x => ⟨congrFun (h5 s hs).1 x, (h5 s hs).2.1 x, ?_⟩, fun s hs x => ?_⟩
    · obtain ⟨δ, d0, a, -⟩ := h4 s
      exact (a x).differentiableAt (Metric.ball_mem_nhds _ d0)
    · obtain ⟨δ, d0, -, a, -⟩ := h4 s
      have := a s (Metric.mem_ball_self d0)
      exact ⟨this.1.1, this.2⟩
    · obtain ⟨δ, d0, -, -, B, r, a⟩ := h4 s
      refine ⟨|B|, |r|, Filter.mem_of_superset (Metric.ball_mem_nhds _ d0) fun t ht x => (a t ht x).trans ?_⟩
      have := (facts du f hf).basic.nrm_ge x
      change 1 ≤ unitaryQuotientHeight x at this
      exact mul_le_mul (le_abs_self _) ((Real.rpow_le_rpow_of_exponent_le this (le_abs_self r)).trans
        (Real.rpow_le_rpow (by linarith) (nrm_le ht1 x) (abs_nonneg _)))
        (Real.rpow_nonneg (by exact zero_le_one.trans this) _) (abs_nonneg _)
    · have := congrFun (h5 s hs).2.2 x
      rw [Finset.sum_apply] at this
      rw [← Mop_eq]
      exact this
    · have := congrFun (h6 s hs) x
      rw [Finset.sum_apply] at this
      exact this
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Hh
open UnitaryLift
open SymplecticTransfer (Jn)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff eC eV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev AdelicSiegelRadical (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := SiegelUnipotentRadical n (AdeleRingProduct E)
def bl (u : AdelicUnitaryNN E n) : Matrix (Fin n) (Fin n) (AdeleRingProduct E) := (mat u).toBlocks₁₂
theorem U_mat {u : AdelicUnitaryNN E n} (h : u ∈ AdelicSiegelRadical E n) : mat u = fromBlocks 1 (bl u) 0 1 := by
  obtain ⟨b, rfl⟩ := mem_siegelRadical_iff₂.1 h
  exact mat_siegelUnipotent_adelic b
theorem siegelRadical_block_mul {u u' : AdelicUnitaryNN E n} (h : u ∈ AdelicSiegelRadical E n) (h' : u' ∈ AdelicSiegelRadical E n) : bl (u * u') = bl u + bl u' := by
  rw [bl, mat_mul, U_mat h, U_mat h', fromBlocks_multiply]
  simp [add_comm]
theorem bl_nH_eq_self (b : Skew n (AdeleRingProduct E)) : bl (UnitaryLift.nH b) = b.1 := rfl
theorem bl_conjTranspose_eq_neg {u : AdelicUnitaryNN E n} (h : u ∈ AdelicSiegelRadical E n) : (bl u)ᴴ = -bl u := by
  obtain ⟨b, rfl⟩ := mem_siegelRadical_iff₂.1 h
  exact b.2
theorem cpt_of_mat {C : Set (Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (AdeleRingProduct E))} (hC : IsCompact C) : IsCompact {g : AdelicUnitaryNN E n | mat g ∈ C} := by
  have c1 : Continuous fun M : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (AdeleRingProduct E) => EvenFormMatrix n (AdeleRingProduct E) * Mᴴ * EvenFormMatrix n (AdeleRingProduct E) :=
    (continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const
  have c2 := SymplecticTransfer.gl_closedEmb.isCompact_preimage (hC.prod (hC.image c1))
  refine (isClosed_unitaryGroup _).isClosedEmbedding_subtypeVal.isCompact_preimage c2 |>.of_isClosed_subset ?_ fun g hg =>
    ⟨hg, _, hg, (inv_eq SH_mul_self g).symm⟩
  exact hC.isClosed.preimage mat_cont
abbrev SiegelRadicalRealCoordinates (E : Type) [Field E] [NumberField E] (n : ℕ) := AutomorphicRepresentationsGL.CP E × Fin n × Fin n → ℝ
def cB (M : Matrix (Fin n) (Fin n) (AdeleRingProduct E)) : SiegelRadicalRealCoordinates E n := fun p =>
  if p.2.1 < p.2.2 then (eC p.1 (M p.2.1 p.2.2)).re else (eC p.1 (M p.2.1 p.2.2)).im
theorem matrixAuxMap_add (M N : Matrix (Fin n) (Fin n) (AdeleRingProduct E)) : cB (M + N) = cB M + cB N := funext fun p => by
  simp only [cB, Matrix.add_apply, map_add, Pi.add_apply, Complex.add_re, Complex.add_im]
  split_ifs <;> rfl
theorem continuous_cB_matrix : Continuous (cB : Matrix (Fin n) (Fin n) (AdeleRingProduct E) → SiegelRadicalRealCoordinates E n) := continuous_pi fun p => by
  have h := (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent (K := E) p.1).comp (continuous_id.matrix_elem p.2.1 p.2.2)
  unfold cB
  split_ifs
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h
def cE (x : SiegelRadicalRealCoordinates E n) (w : AutomorphicRepresentationsGL.CP E) (i j : Fin n) : ℂ :=
  if i < j then ⟨x (w, i, j), x (w, j, i)⟩ else if j < i then ⟨-x (w, j, i), x (w, i, j)⟩ else ⟨0, x (w, i, i)⟩
theorem star_cE_eq_neg (x : SiegelRadicalRealCoordinates E n) (w i j) : star (cE x w j i) = -cE x w i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [cE, h, not_lt.2 h.le, Complex.ext_iff]
  · simp [cE, Complex.ext_iff]
  · simp [cE, h, not_lt.2 h.le, Complex.ext_iff]
def sy (x : SiegelRadicalRealCoordinates E n) : Matrix (Fin n) (Fin n) (AdeleRingProduct E) := fun i j => ((0, fun w => cE x w i j), 0)
def sK (x : SiegelRadicalRealCoordinates E n) : Skew n (AdeleRingProduct E) := ⟨sy x, by
  refine Matrix.ext fun i j => Prod.ext (Prod.ext ?_ ?_) ?_
  · exact funext fun w => isEmptyElim w
  · exact funext fun w => star_cE_eq_neg x w i j
  · simp [sy, star_eq_conjTranspose]⟩
theorem eC_sy_eq_cE (x : SiegelRadicalRealCoordinates E n) (w i j) : eC w (sy x i j) = cE x w i j := rfl
theorem cB_sy_eq_self (x : SiegelRadicalRealCoordinates E n) : cB (sy x) = x := funext fun ⟨w, i, j⟩ => by
  by_cases h : i < j
  · simp [cB, eC_sy_eq_cE, cE, h]
  · rcases lt_or_eq_of_le (not_lt.1 h) with h' | rfl
    · simp [cB, eC_sy_eq_cE, cE, h, h']
    · simp [cB, eC_sy_eq_cE, cE]
def jU (x : SiegelRadicalRealCoordinates E n) : AdelicSiegelRadical E n := ⟨UnitaryLift.nH (sK x), mem_siegelRadical_iff₂.2 ⟨_, rfl⟩⟩
def rU (u : AdelicSiegelRadical E n) : SiegelRadicalRealCoordinates E n := cB (bl u.1)
theorem continuous_siegelRadical_realCoordinates : Continuous (rU : AdelicSiegelRadical E n → SiegelRadicalRealCoordinates E n) := continuous_cB_matrix.comp
  (continuous_matrix fun i j => (mat_cont.comp continuous_subtype_val).matrix_elem _ _)
theorem siegelRadical_realCoordinates_mul (x : SiegelRadicalRealCoordinates E n) (u : AdelicSiegelRadical E n) : rU (jU x * u) = x + rU u := by
  rw [rU, Subgroup.coe_mul, siegelRadical_block_mul (jU x).2 u.2, matrixAuxMap_add]
  congr 1
  exact cB_sy_eq_self x
def FiniteIntegralSiegelRadical (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Set (AdelicSiegelRadical E n) := {u | ∀ i j, (bl u.1 i j).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E}
theorem continuous_siegelRadical_block (i j) : Continuous fun u : AdelicSiegelRadical E n => bl u.1 i j := (mat_cont.comp continuous_subtype_val).matrix_elem _ _
theorem Wf_open : IsOpen (FiniteIntegralSiegelRadical E n) := by
  simp only [FiniteIntegralSiegelRadical, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (continuous_snd.comp (continuous_siegelRadical_block i j))
theorem Wf_one : (1 : AdelicSiegelRadical E n) ∈ FiniteIntegralSiegelRadical E n := fun i j => by
  have : bl (1 : AdelicUnitaryNN E n) i j = 0 := by
    show (mat (1 : AdelicUnitaryNN E n)).toBlocks₁₂ i j = 0
    rw [mat_one, ← fromBlocks_one]; rfl
  rw [Subgroup.coe_one, this]; exact zero_mem _
theorem Wf_j (x : SiegelRadicalRealCoordinates E n) (u : AdelicSiegelRadical E n) : jU x * u ∈ FiniteIntegralSiegelRadical E n ↔ u ∈ FiniteIntegralSiegelRadical E n := by
  refine forall₂_congr fun i j => ?_
  rw [Subgroup.coe_mul, siegelRadical_block_mul (jU x).2 u.2, Matrix.add_apply, Prod.snd_add]
  have : (bl (jU x).1 i j).2 = 0 := rfl
  rw [this, zero_add]
def cU (a : LA E n) : AdelicSiegelRadical E n ≃ₜ* AdelicSiegelRadical E n := SymplecticTransfer.conjSubgroupEquiv₂ (mA a) fun u =>
  ⟨mA_conj_mem_UH a, fun h => by simpa [map_inv, mul_assoc] using mA_conj_mem_UH a⁻¹ h⟩
theorem leviConjRadical_val (a : LA E n) (u) : (cU a u).1 = mA a * u.1 * (mA a)⁻¹ := rfl
def realScalarCentralElement (n : ℕ) (τ : ℝ) : LA E n := AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI τ)
def tt (E : Type) [Field E] [NumberField E] (τ : ℝ) : AdeleRingProduct E := LocalHarmonicAnalysis.FlathNumberField.ideleToAdele (AutomorphicRepresentationsGL.aI τ)
theorem complexComponent_realScalar_eq_exp (τ : ℝ) (w) : eC w (tt E τ) = (Real.exp τ : ℂ) := (Complex.ofReal_exp τ).symm
theorem tt_snd (τ : ℝ) : (tt E τ).2 = 1 := rfl
theorem tt_star (τ : ℝ) : star (tt E τ) = tt E τ :=
  LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => isEmptyElim w) (fun w => by
    rw [eC_map_star, complexComponent_realScalar_eq_exp]; exact Complex.conj_ofReal _) (by
      show star (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) = 1
      exact star_one _)
theorem centralElement_val_eq_diagonal (τ : ℝ) : (jG (realScalarCentralElement n τ : LA E n)).val = diagonal fun _ => tt E τ := by
  refine Matrix.ext fun i j => LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => isEmptyElim w) (fun w => ?_) ?_
  · by_cases h : i = j
    · subst h
      simp [realScalarCentralElement, AutomorphicRepresentationsGL.scA, jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, eC, GeneralLinearGroup.scalar, tt, LocalHarmonicAnalysis.FlathNumberField.ideleToAdele]
    · simp [realScalarCentralElement, AutomorphicRepresentationsGL.scA, jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, eC, GeneralLinearGroup.scalar, h]
  · by_cases h : i = j
    · subst h
      simp [realScalarCentralElement, AutomorphicRepresentationsGL.scA, jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, GeneralLinearGroup.scalar, tt, LocalHarmonicAnalysis.FlathNumberField.ideleToAdele, AutomorphicRepresentationsGL.aI]
    · simp [realScalarCentralElement, AutomorphicRepresentationsGL.scA, jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, GeneralLinearGroup.scalar, h]
theorem centralElement_add (s t : ℝ) : (realScalarCentralElement n (s + t) : LA E n) = realScalarCentralElement n s * realScalarCentralElement n t := by
  rw [realScalarCentralElement, AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.adelicScalar_mul]; rfl
theorem centralElement_zero₂ : (realScalarCentralElement n 0 : LA E n) = 1 := by rw [realScalarCentralElement, AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one]
theorem zL_mul_comm (t : ℝ) (a : LA E n) : realScalarCentralElement n t * a = a * realScalarCentralElement n t := AutomorphicRepresentationsGL.adelicScalar_comm _ _
theorem continuous_centralElement₂ : Continuous (realScalarCentralElement n : ℝ → LA E n) := AutomorphicRepresentationsGL.continuous_adelicScalar.comp AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele
theorem bl_cU_zL_eq_smul (τ : ℝ) (u : AdelicSiegelRadical E n) : bl (cU (realScalarCentralElement n τ) u).1 = (tt E τ * tt E τ) • bl u.1 := by
  obtain ⟨b, hb⟩ := mem_siegelRadical_iff₂.1 u.2
  rw [leviConjRadical_val, ← hb]
  show bl (mH _ * UnitaryLift.nH b * (mH _)⁻¹) = _
  rw [mH_conj_nH₂, bl_nH_eq_self, bl_nH_eq_self]
  show (jG (realScalarCentralElement n τ : LA E n)).val * b.1 * (jG (realScalarCentralElement n τ : LA E n)).valᴴ = _
  rw [centralElement_val_eq_diagonal]
  refine Matrix.ext fun i j => ?_
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp only [Pi.star_apply, tt_star, Matrix.smul_apply, smul_eq_mul]
  ring
theorem realCoordinates_conj_centralElement (τ : ℝ) (u : AdelicSiegelRadical E n) : rU (cU (realScalarCentralElement n τ) u) = Real.exp (2 * τ) • rU u := funext fun ⟨w, i, j⟩ => by
  have e : ∀ z : ℂ, (Real.exp τ : ℂ) * (Real.exp τ : ℂ) * z = ((Real.exp (2 * τ) : ℝ) : ℂ) * z := fun z => by
    rw [two_mul, Real.exp_add]; push_cast; rfl
  simp only [rU, cB, bl_cU_zL_eq_smul, Matrix.smul_apply, smul_eq_mul, map_mul, complexComponent_realScalar_eq_exp, Pi.smul_apply, e]
  split_ifs <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_eq_mul]
theorem Wf_z (τ : ℝ) (u : AdelicSiegelRadical E n) : cU (realScalarCentralElement n τ) u ∈ FiniteIntegralSiegelRadical E n ↔ u ∈ FiniteIntegralSiegelRadical E n := by
  refine forall₂_congr fun i j => ?_
  rw [bl_cU_zL_eq_smul, Matrix.smul_apply, smul_eq_mul, Prod.snd_mul, Prod.snd_mul, tt_snd, one_mul, one_mul]
theorem norm_block_entry_le_two {u : AdelicSiegelRadical E n} (h : ‖rU u‖ ≤ 1) (i j) : ‖(bl u.1 i j).1‖ ≤ 2 := by
  have hs := bl_conjTranspose_eq_neg u.2
  have hr : ∀ p, |rU u p| ≤ 1 := fun p => (Real.norm_eq_abs _ ▸ norm_le_pi_norm (rU u) p).trans h
  have key : ∀ w, ‖eC w (bl u.1 i j)‖ ≤ 2 := fun w => by
    set z := eC w (bl u.1 i j) with hz
    set z' := eC w (bl u.1 j i) with hz'
    have e : star z' = -z := by
      have := congrFun (congrFun hs i) j
      rw [conjTranspose_apply] at this
      rw [hz', ← eC_map_star, this, Matrix.neg_apply, map_neg]
    have e1 : z'.re = -z.re := by simpa using congrArg Complex.re e
    have e2 : z'.im = z.im := by simpa using congrArg Complex.im e
    have a1 : |z.re| ≤ 1 ∧ |z.im| ≤ 1 := by
      rcases lt_trichotomy i j with c | c | c
      · have p1 := hr (w, i, j)
        have p2 := hr (w, j, i)
        simp only [rU, cB, c, if_true, not_lt.2 c.le, if_false] at p1 p2
        exact ⟨p1, by rw [← e2]; exact p2⟩
      · subst c
        have p1 := hr (w, i, i)
        simp only [rU, cB, lt_irrefl, if_false] at p1
        have : z' = z := rfl
        rw [this] at e1
        have : z.re = 0 := by linarith
        exact ⟨by simp [this], p1⟩
      · have p1 := hr (w, i, j)
        have p2 := hr (w, j, i)
        simp only [rU, cB, c, if_true, not_lt.2 c.le, if_false] at p1 p2
        refine ⟨?_, p1⟩
        have : |z.re| = |z'.re| := by rw [e1, abs_neg]
        rw [this]; exact p2
    linarith [Complex.norm_le_abs_re_add_abs_im z, a1.1, a1.2]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by norm_num)).2 key)
  have : IsEmpty (AutomorphicRepresentationsGL.RP E) := inferInstance
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun w => isEmptyElim w
theorem V_cpt : IsCompact ({u : AdelicSiegelRadical E n | ‖rU u‖ ≤ 1} ∩ FiniteIntegralSiegelRadical E n) := by
  have := FiniteDimensional.proper_real (ArchimedeanCompletionProduct E)
  have c0 : IsCompact (Metric.closedBall (0 : ArchimedeanCompletionProduct E) 2 ×ˢ (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) :=
    (isCompact_closedBall _ _).prod AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄
  have c1 := (isClosed_unipotentRadical (S := EvenFormMatrix n (AdeleRingProduct E)) (SymplecticTransfer.maximalParabolicWeight n n)).isClosedEmbedding_subtypeVal.isCompact_preimage (cpt_of_mat (LocalHarmonicAnalysis.Red.ent_cpt c0))
  refine c1.of_isClosed_subset ?_ fun u hu => ?_
  · refine IsClosed.inter (isClosed_le continuous_siegelRadical_realCoordinates.norm continuous_const) ?_
    have : IsClosed (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.isClosed
    simp only [FiniteIntegralSiegelRadical, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => this.preimage (continuous_snd.comp (continuous_siegelRadical_block i j))
  · have z : (0 : AdeleRingProduct E) ∈ Metric.closedBall (0 : ArchimedeanCompletionProduct E) 2 ×ˢ (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
      ⟨by simp, zero_mem _⟩
    have o : (1 : AdeleRingProduct E) ∈ Metric.closedBall (0 : ArchimedeanCompletionProduct E) 2 ×ˢ (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
      ⟨by simp, one_mem _⟩
    have b : ∀ i j, bl u.1 i j ∈ Metric.closedBall (0 : ArchimedeanCompletionProduct E) 2 ×ˢ (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := fun i j =>
      ⟨by simpa using norm_block_entry_le_two hu.1 i j, hu.2 i j⟩
    show ∀ a b, mat u.1 a b ∈ Metric.closedBall (0 : ArchimedeanCompletionProduct E) 2 ×ˢ (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    rw [U_mat u.2]
    rintro (i | i) (j | j)
    · simp only [fromBlocks_apply₁₁, one_apply]; split_ifs <;> assumption
    · exact b i j
    · exact z
    · simp only [fromBlocks_apply₂₂, one_apply]; split_ifs <;> assumption
theorem degree_eq_two_mul_card_complexPlaces : (AutomorphicRepresentationsGL.dK E : ℝ) = 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  simp [AutomorphicRepresentationsGL.dK]
theorem scale (ν : Measure (AdelicSiegelRadical E n)) [ν.IsHaarMeasure] : ∃ V : Set (AdelicSiegelRadical E n), IsCompact V ∧
    ∃ v : ℝ≥0∞, v ≠ 0 ∧ v ≠ ∞ ∧ ∀ t : ℝ, ν (cU (realScalarCentralElement n (-t)) ⁻¹' V) =
      ENNReal.ofReal (Real.exp (AutomorphicRepresentationsGL.dK E * n ^ 2 * t)) * v := by
  let r : AdelicSiegelRadical E n → SiegelRadicalRealCoordinates E n := rU
  have hr : Continuous r := continuous_siegelRadical_realCoordinates
  have hW : MeasurableSet (FiniteIntegralSiegelRadical E n) := Wf_open.measurableSet
  let lam := (ν.restrict (FiniteIntegralSiegelRadical E n)).map r
  have hl : ∀ B, MeasurableSet B → lam B = ν (r ⁻¹' B ∩ FiniteIntegralSiegelRadical E n) := fun B hB => by
    rw [Measure.map_apply hr.measurable hB, Measure.restrict_apply (hr.measurable hB)]
  have hV : r ⁻¹' Metric.closedBall 0 1 ∩ FiniteIntegralSiegelRadical E n = {u : AdelicSiegelRadical E n | ‖rU u‖ ≤ 1} ∩ FiniteIntegralSiegelRadical E n := by
    ext u; simp [r]
  have : lam.IsAddLeftInvariant := (forall_measure_preimage_add_iff lam).1 fun x B hB => by
    rw [hl _ hB, hl _ (measurable_const_add x hB), ← measure_preimage_mul ν (jU x) (r ⁻¹' B ∩ _)]
    congr 1; ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, r, siegelRadical_realCoordinates_mul]
    exact and_congr_right fun _ => (Wf_j x u).symm
  have h0 : lam (Metric.closedBall 0 1) ≠ 0 := by
    rw [hl _ measurableSet_closedBall]
    refine (Measure.measure_pos_of_mem_nhds ν (x := 1) (inter_mem (hr.continuousAt.preimage_mem_nhds ?_)
      (Wf_open.mem_nhds Wf_one))).ne'
    have : r 1 = 0 := funext fun p => by
      have b0 : bl (1 : AdelicUnitaryNN E n) = 0 := by
        show (mat (1 : AdelicUnitaryNN E n)).toBlocks₁₂ = 0
        rw [mat_one, ← fromBlocks_one]; rfl
      simp [r, rU, cB, b0]
    rw [this]; exact Metric.closedBall_mem_nhds _ one_pos
  have : lam.IsAddHaarMeasure := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior lam _
    (isCompact_closedBall 0 1) ⟨0, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds _ one_pos)⟩ h0
    (by rw [hl _ measurableSet_closedBall, hV]; exact V_cpt.measure_lt_top.ne)
  refine ⟨_, V_cpt, _, h0, (isCompact_closedBall 0 1).measure_lt_top.ne, fun t => ?_⟩
  have e := Measure.addHaar_preimage_smul lam (Real.exp_ne_zero (2 * -t)) (Metric.closedBall 0 1)
  rw [hl _ (measurable_const_smul _ measurableSet_closedBall)] at e
  convert e using 2
  · ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, r, realCoordinates_conj_centralElement, Wf_z, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
  · rw [← Real.exp_nat_mul, ← Real.exp_neg, abs_of_pos (Real.exp_pos _), Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, degree_eq_two_mul_card_complexPlaces]
    congr 2; push_cast; ring
end UnitaryWhittaker.Hh
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Hh
open UnitaryLift SymplecticTransfer.GodementMeasure
open SymplecticTransfer (conjSubgroupEquiv₂ conj_mem_iff IsQ)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff eC eV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
set_option synthInstance.maxHeartbeats 400000 in
theorem sf (ν : Measure (AdelicSiegelRadical E n)) [ν.IsHaarMeasure] : SigmaFinite ν := sigmaFinite_of_locallyFinite
set_option synthInstance.maxHeartbeats 400000 in
theorem sfU (ν : Measure (AdelicSiegelRadical E n)) [ν.IsHaarMeasure] : SFinite ν := by
  have := sf ν
  infer_instance
set_option synthInstance.maxHeartbeats 400000 in
theorem sfH (ν : Measure (AdelicUnitaryNN E n)) [ν.IsHaarMeasure] : SFinite ν := by
  have : SigmaFinite ν := sigmaFinite_of_locallyFinite
  infer_instance
theorem adelicLevi_rational₃ (g : GL (Fin n) E) : ∃ γ : GL (EvenUnitaryIndex n) E, GeneralLinearGroup.map (φK E) γ = (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) g)).1 := by
  refine ⟨(mH g : EvenUnitaryGroup n E).1, Units.ext ?_⟩
  show (mat (mH g : EvenUnitaryGroup n E)).map (φK E) = mat (mH (jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) g)))
  rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
  show (fromBlocks g.val 0 0 (g⁻¹).valᴴ).map (φK E) = fromBlocks (g.val.map (φK E)) 0 0 ((g⁻¹).val.map (φK E))ᴴ
  rw [fromBlocks_map, ← conjTranspose_map (φK E) φK_star]
  simp
theorem mA_mem_rationalPoints (γ : AutomorphicRepresentationsGL.Γ1 E (Fin n)) : mA γ.1.1 ∈ ΓH E n := by
  obtain ⟨g, hg⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 γ.2
  rw [← hg]
  exact mem_ΓU.2 (adelicLevi_rational₃ g)
theorem map_leviConjRadical_normOne {ν : Measure (AdelicSiegelRadical E n)} {F : Set (AdelicSiegelRadical E n)} (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F)
    {μL : Measure (L1 E n)} [μL.IsHaarMeasure] [μL.IsMulRightInvariant] {DL : Set (L1 E n)}
    (fd : IsFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E (Fin n)) DL μL) (fin : μL DL < ⊤) (a : L1 E n) : ν.map (cU a.1) = ν := by
  have := hq.1
  have := sfU ν
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : AdelicSiegelRadical E n)
  refine map_triv (c := fun a : L1 E n => cU a.1) fd (NeZero.ne _) fin.ne hV.measurableSet
    (Measure.measure_pos_of_mem_nhds ν hV1).ne' hV.measure_lt_top.ne (Continuous.measurable ?_)
    (fun x y u => Subtype.ext ?_) (fun x => ?_) (fun γ => ?_) a
  · have := (continuous_adelicSiegelLevi₂ (E := E) (n := n)).comp
      ((continuous_subtype_val.comp continuous_fst : Continuous fun p : L1 E n × AdelicSiegelRadical E n => p.1.1))
    exact ((this.mul (continuous_subtype_val.comp continuous_snd)).mul this.inv).subtype_mk _
  · simp only [leviConjRadical_val, Subgroup.coe_mul, map_mul]; group
  · have := (cU x.1).isHaarMeasure_map ν
    obtain ⟨c, hc, e⟩ := SymplecticTransfer.haar_eq_smul (ν.map (cU x.1)) ν
    exact ⟨c, ENNReal.coe_ne_zero.2 hc, ENNReal.coe_ne_top, e⟩
  · exact (hq.iso (cU γ.1.1) fun u => conj_mem_iff (mA_mem_rationalPoints γ) u.1).meas_eq hq
abbrev ΓP (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) :=
  AutomorphicRepresentationsGL.Γ1 E (Fin n) × (ΓH E n).subgroupOf (SiegelUnipotentRadical n (AdeleRingProduct E))
def dn (E : Type) [Field E] [NumberField E] (n : ℕ) : ℝ := n * AutomorphicRepresentationsGL.dK E
def sl (j : ℤ) : Set (AdelicUnitaryNN E n) := {y | ⌊Real.log (hH y) / dn E n⌋ = j}
theorem sl_meas (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n)) (j : ℤ) : MeasurableSet (sl j : Set (AdelicUnitaryNN E n)) :=
  (Int.measurable_floor.comp ((continuous_siegelHeight hI).measurable.log.div_const _)) (measurableSet_singleton j)
set_option maxHeartbeats 1000000 in
theorem slice (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n)) {ν : Measure (AdelicSiegelRadical E n)} {F : Set (AdelicSiegelRadical E n)} (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F)
    {μL : Measure (L1 E n)} [μL.IsHaarMeasure] [μL.IsMulRightInvariant] {DL : Set (L1 E n)}
    (fd : IsFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E (Fin n)) DL μL) (fin : μL DL < ⊤) (μ : Measure (AdelicUnitaryNN E n)) [μ.IsHaarMeasure] :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ h : AdelicUnitaryNN E n → ℝ≥0∞, Measurable h → ∀ N : ℝ≥0∞,
      (∀ y, ∑' p : ΓP E n, h (mA p.1.1.1 * p.2.1.1 * y) ≤ N) → ∀ j : ℤ,
      ∫⁻ y in sl j, h y ∂μ ≤ ENNReal.ofReal (Real.exp (-(dn E n * n * j))) * (C * N) := by
  have := hq.1
  have := sfU ν
  have := sfH μ
  obtain ⟨V, hV, v, v0, v1, hv⟩ := scale ν
  obtain ⟨B, hB, hB1⟩ := exists_compact_mem_nhds (1 : L1 E n)
  have b0 : μL B ≠ 0 := (Measure.measure_pos_of_mem_nhds _ hB1).ne'
  have b1 : μL B ≠ ∞ := hB.measure_lt_top.ne
  let φ : (AdelicSiegelRadical E n × L1 E n) × ℝ × AdelicUnitaryNN E n → AdelicUnitaryNN E n := fun p =>
    p.1.1.1⁻¹ * (mA p.1.2.1)⁻¹ * mA (realScalarCentralElement n p.2.1) * p.2.2
  have hφ : Continuous φ := by
    have := continuous_adelicSiegelLevi₂ (E := E) (n := n)
    have := continuous_centralElement₂ (E := E) (n := n)
    fun_prop
  have hW := ((hV.prod hB).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hI.1)).image hφ
  set W := φ '' _
  refine ⟨(v * μL B)⁻¹ * (μL DL * μ W), ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (mul_ne_zero v0 b0))
    (ENNReal.mul_ne_top fin.ne hW.measure_lt_top.ne), fun h hh N hN j => ?_⟩
  have ci : Continuous fun m : L1 E n => mA m.1 := continuous_adelicSiegelLevi₂.comp continuous_subtype_val
  have hq' : Measurable fun p : L1 E n × AdelicSiegelRadical E n => mA p.1.1 * p.2.1 :=
    ((ci.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  have hWj : MeasurableSet ((fun y => (mA (realScalarCentralElement n j))⁻¹ * y) ⁻¹' W) := measurable_const_mul _ hW.measurableSet
  have key := core μ (μL.prod ν) hq' hh (unfold (i := mA.comp (AutomorphicRepresentationsGL.G1 E (Fin n)).subtype) (j := (SiegelUnipotentRadical n (AdeleRingProduct E)).subtype)
    fd hq.2.1 ci.measurable continuous_subtype_val.measurable (c := fun m => cU m.1)
    (fun m => (cU m.1).continuous.measurable) (fun m u => by
      show mA m.1 * u.1 = mA m.1 * u.1 * (mA m.1)⁻¹ * mA m.1
      group) (map_leviConjRadical_normOne hq fd fin) hh hN) hWj (sl_meas hI j)
    (κ := ENNReal.ofReal (Real.exp (dn E n * n * j)) * (v * μL B)) fun y hy => ?_
  · rw [measure_preimage_mul, hq.2.2.1, mul_one] at key
    have e : ENNReal.ofReal (Real.exp (-(dn E n * n * j))) * (v * μL B)⁻¹ *
        (ENNReal.ofReal (Real.exp (dn E n * n * j)) * (v * μL B)) = 1 := by
      rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel (mul_ne_zero v0 b0) (ENNReal.mul_ne_top v1 b1),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    rw [← one_mul (∫⁻ y in sl j, h y ∂μ), ← e, mul_assoc]
    exact (mul_le_mul_right key _).trans (le_of_eq (by ring))
  obtain ⟨a, u, hu, k, hk, rfl⟩ := exists_siegel_iwasawa_decomposition hI y
  have ht : ⌊AutomorphicRepresentationsGL.tG a⌋ = j := by
    rw [← show _ = j from hy, siegelHeight_levi_mul_unipotent_mul_compact a hu hk]
    simp [adL, AutomorphicRepresentationsGL.tG, dn]
  refine le_trans ?_ (Measure.prod_apply (hWj.preimage (hq'.inv.mul_const (mA a * u * k)))).ge
  rw [← mul_assoc, ← measure_preimage_mul _ (AutomorphicRepresentationsGL.pj a)⁻¹ B, ← setLIntegral_const]
  refine (setLIntegral_mono' (measurable_const_mul _ hB.measurableSet) fun m hm => ?_).trans
    (setLIntegral_le_lintegral _ _)
  have e := hv j
  rw [show (AutomorphicRepresentationsGL.dK E * n ^ 2 * j : ℝ) = dn E n * n * j by rw [dn]; ring] at e
  rw [← e, ← measure_preimage_mul _ (cU (m.1⁻¹ * a) ⟨u, hu⟩)⁻¹]
  refine measure_mono fun x hx => ⟨((_, _), AutomorphicRepresentationsGL.tG a - j, k), ⟨⟨hx, hm⟩, ⟨?_, ?_⟩, hk⟩, ?_⟩
  · rw [← ht]; linarith [Int.floor_le (AutomorphicRepresentationsGL.tG a)]
  · rw [← ht]; linarith [Int.lt_floor_add_one (AutomorphicRepresentationsGL.tG a)]
  · have e0 : realScalarCentralElement n (AutomorphicRepresentationsGL.tG a) * (AutomorphicRepresentationsGL.pj a).1 = a := AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj a
    have e1 : mA (m.1⁻¹ * a) = mA (realScalarCentralElement n (j : ℝ)) * ((mA ((AutomorphicRepresentationsGL.pj a)⁻¹ * m).1)⁻¹ * mA (realScalarCentralElement n (AutomorphicRepresentationsGL.tG a - j))) := by
      have hz : realScalarCentralElement n (AutomorphicRepresentationsGL.tG a) = (realScalarCentralElement n (AutomorphicRepresentationsGL.tG a - j) : LA E n) * realScalarCentralElement n (j : ℝ) := by rw [← centralElement_add]; congr 1; ring
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv]
      calc m.1⁻¹ * a = m.1⁻¹ * (realScalarCentralElement n (AutomorphicRepresentationsGL.tG a) * (AutomorphicRepresentationsGL.pj a).1) := by rw [e0]
        _ = m.1⁻¹ * ((AutomorphicRepresentationsGL.pj a).1 * realScalarCentralElement n (AutomorphicRepresentationsGL.tG a)) := by rw [zL_mul_comm]
        _ = m.1⁻¹ * (AutomorphicRepresentationsGL.pj a).1 * (realScalarCentralElement n (AutomorphicRepresentationsGL.tG a - j) * realScalarCentralElement n (j : ℝ)) := by rw [← hz, mul_assoc]
        _ = (m.1⁻¹ * (AutomorphicRepresentationsGL.pj a).1 * realScalarCentralElement n (AutomorphicRepresentationsGL.tG a - j)) * realScalarCentralElement n (j : ℝ) := by simp only [mul_assoc]
        _ = _ := (zL_mul_comm _ _).symm
    have e2 : mA (realScalarCentralElement n (-(j : ℝ))) = (mA (realScalarCentralElement (E := E) n (j : ℝ)))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← centralElement_add]; simp [centralElement_zero₂])
    have e3 : mA a = mA m.1 * mA (m.1⁻¹ * a) := by rw [← map_mul]; simp
    simp only [φ, leviConjRadical_val, Subgroup.coe_mul (AdelicSiegelRadical E n), Subgroup.coe_inv (AdelicSiegelRadical E n), e2, Pi.inv_apply]
    rw [e3, e1]; group
end UnitaryWhittaker.Hh
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Hh
open UnitaryLift SymplecticTransfer.GodementMeasure
open SymplecticTransfer (IsQ)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff eC eV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def Ψ (x t : ℝ) : ℝ := min (t ^ x) (t ^ (1 / 2 : ℝ))
theorem Ψ_mono {x s t : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (h : s ≤ t) : Ψ x s ≤ Ψ x t :=
  min_le_min (Real.rpow_le_rpow hs h hx) (Real.rpow_le_rpow hs h (by norm_num))
theorem Ψ_nonneg {x s : ℝ} (hs : 0 ≤ s) : 0 ≤ Ψ x s := le_min (Real.rpow_nonneg hs _) (Real.rpow_nonneg hs _)
theorem Ψ_low {x c t : ℝ} (hx : 1 / 2 ≤ x) (c0 : 0 < c) (c1 : c ≤ 1) (ht : 0 ≤ t) : c ^ x * Ψ x t ≤ Ψ x (c * t) := by
  have : c ^ x ≤ c ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge c0 c1 hx
  refine le_min ?_ (?_)
  · rw [Real.mul_rpow c0.le ht]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg c0.le _)
  · rw [Real.mul_rpow c0.le ht]
    exact mul_le_mul this (min_le_right _ _) (Ψ_nonneg ht) (Real.rpow_nonneg c0.le _)
theorem Ψ_up {x t M : ℝ} (hx : 1 / 2 ≤ x) (ht : 0 < t) (hM : 1 ≤ M) (h : Ψ x t ≤ M) : t ^ x ≤ M ^ (2 * x) * Ψ x t := by
  have x0 : 0 ≤ x := by linarith
  have m1 : 1 ≤ M ^ (2 * x) := Real.one_le_rpow hM (by linarith)
  rcases le_total t 1 with t1 | t1
  · have : t ^ x ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht t1 hx
    rw [Ψ, min_eq_left this]
    exact le_mul_of_one_le_left (Real.rpow_nonneg ht.le _) m1
  · have h1 : t ^ (1 / 2 : ℝ) ≤ t ^ x := Real.rpow_le_rpow_of_exponent_le t1 hx
    rw [Ψ, min_eq_right h1] at *
    have h2 : t ≤ M ^ (2 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 2 by norm_num)
      rwa [← Real.rpow_mul ht.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one] at this
    have h3 : t ^ x ≤ M ^ (2 * x) := by
      rw [Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow ht.le h2 x0
    exact h3.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow t1 (by norm_num)))
theorem summable_mul_exp_int {D x : ℝ} (hD : 0 < D) (hn : 1 ≤ n) (hx : (n : ℝ) < x) :
    Summable fun j : ℤ => Ψ x (Real.exp (D * (j + 1))) * Real.exp (-(D * n * j)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have nn : ∀ j : ℤ, 0 ≤ Ψ x (Real.exp (D * (j + 1))) * Real.exp (-(D * n * j)) := fun j =>
    mul_nonneg (Ψ_nonneg (Real.exp_pos _).le) (Real.exp_pos _).le
  refine .of_nat_of_neg (.of_nonneg_of_le (fun k => nn _) (fun k => ?_)
    ((Real.summable_exp_nat_mul_iff.2 (show -(D * (n - 1 / 2)) < 0 by nlinarith)).mul_left (Real.exp (D / 2))))
    (.of_nonneg_of_le (fun k => nn _) (fun k => ?_)
    ((Real.summable_exp_nat_mul_iff.2 (show -(D * (x - n)) < 0 by nlinarith)).mul_left (Real.exp (D * x))))
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
theorem int_bd (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n)) {ν : Measure (AdelicSiegelRadical E n)} {F : Set (AdelicSiegelRadical E n)} (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F)
    {μL : Measure (L1 E n)} [μL.IsHaarMeasure] [μL.IsMulRightInvariant] {DL : Set (L1 E n)}
    (fd : IsFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E (Fin n)) DL μL) (fin : μL DL < ⊤) (μ : Measure (AdelicUnitaryNN E n)) [μ.IsHaarMeasure] {x : ℝ}
    (hn : 1 ≤ n) (hx : (n : ℝ) < x) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ h : AdelicUnitaryNN E n → ℝ≥0∞, Measurable h → ∀ N : ℝ≥0∞,
      (∀ y, ∑' p : ΓP E n, h (mA p.1.1.1 * p.2.1.1 * y) ≤ N) →
      ∫⁻ y, ENNReal.ofReal (Ψ x (hH y)) * h y ∂μ ≤ C * N := by
  obtain ⟨C, hC, H⟩ := slice hI hq fd fin μ
  have hD : 0 < dn E n := mul_pos (by exact_mod_cast hn) (by exact_mod_cast AutomorphicRepresentationsGL.dK_pos)
  have x0 : 0 ≤ x := le_trans (by positivity) hx.le
  refine ⟨(∑' j : ℤ, ENNReal.ofReal (Ψ x (Real.exp (dn E n * (j + 1))) * Real.exp (-(dn E n * n * j)))) * C,
    ENNReal.mul_ne_top (summable_mul_exp_int hD hn hx).tsum_ofReal_ne_top hC, fun h hh N hN => ?_⟩
  have : (Set.univ : Set (AdelicUnitaryNN E n)) = ⋃ j, sl j := (Set.iUnion_eq_univ_iff.2 fun y => ⟨⌊Real.log (hH y) / dn E n⌋, rfl⟩).symm
  rw [← setLIntegral_univ, this, mul_assoc, ← ENNReal.tsum_mul_right]
  refine (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun j => ?_)
  rw [ENNReal.ofReal_mul (Ψ_nonneg (Real.exp_pos _).le), mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (H h hh N hN j) _)
  rw [← lintegral_const_mul _ hh]
  refine setLIntegral_mono' (sl_meas hI j) fun y hy => mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Ψ_mono x0 (siegelHeight_pos hI y).le ?_)) _
  rw [← Real.log_le_iff_le_exp (siegelHeight_pos hI y), ← div_le_iff₀' hD, ← show _ = j from hy]
  exact (Int.lt_floor_add_one _).le
theorem low (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n)) {Ω : Set (AdelicUnitaryNN E n)} (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ g, ∀ y ∈ Ω, c * hH g ≤ hH (g * y) := by
  obtain ⟨c, c0, hc⟩ := (hI.1.mul hΩ).exists_forall_le' (a := 0) (continuous_siegelHeight hI).continuousOn fun y _ => siegelHeight_pos hI y
  refine ⟨min c 1, lt_min c0 one_pos, min_le_right _ _, fun g y hy => ?_⟩
  obtain ⟨a, u, hu, k, hk, rfl⟩ := exists_siegel_iwasawa_decomposition hI g
  rw [siegelHeight_levi_mul_unipotent_mul_compact a hu hk, mul_assoc _ k, hH_mA_mul_UH_mul hI a hu, mul_comm]
  exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hc _ ⟨k, hk, y, hy, rfl⟩)) (leviAbsDet_pos a).le
def bP (p : ΓP E n) : ΓH E n := ⟨mA p.1.1.1 * p.2.1.1, mul_mem (mA_mem_rationalPoints p.1) (Subgroup.mem_subgroupOf.1 p.2.2)⟩
theorem rationalParabolicElement_mem (p : ΓP E n) : bP p ∈ PΓ E n :=
  Subgroup.subset_closure (P_mem p.1.1.1 p.2.1.2)
theorem bP_injective {p p' : ΓP E n} (h : bP p = bP p') : p = p' := by
  have e : mA p.1.1.1 * p.2.1.1 = mA p'.1.1.1 * p'.2.1.1 := congrArg Subtype.val h
  obtain ⟨B, hB⟩ := mat_mA_mul_eq_fromBlocks p.1.1.1 p.2.1.2
  obtain ⟨B', hB'⟩ := mat_mA_mul_eq_fromBlocks p'.1.1.1 p'.2.1.2
  rw [e] at hB
  have e1 : (jG p.1.1.1).val = (jG p'.1.1.1).val := by
    have := congrArg toBlocks₁₁ (hB.symm.trans hB')
    simpa [toBlocks_fromBlocks₁₁] using this
  have e2 : p.1.1.1 = p'.1.1.1 := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext e1)
  have e3 : p.2.1.1 = p'.2.1.1 := by
    rw [e2] at e
    exact mul_left_cancel e
  exact Prod.ext (Subtype.ext (Subtype.ext e2)) (Subtype.ext (Subtype.ext e3))
theorem inj_sum (f : AdelicUnitaryNN E n → ℝ≥0∞) (y : AdelicUnitaryNN E n) :
    ∑' p : ΓP E n, ∑' r : RationalSiegelCosets E n, f ((r.out.1)⁻¹ * (mA p.1.1.1 * p.2.1.1 * y)) ≤ ∑' γ : ΓH E n, f (γ.1⁻¹ * y) := by
  rw [← ENNReal.tsum_prod]
  refine le_trans (le_of_eq (tsum_congr fun p => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun p : ΓP E n × RationalSiegelCosets E n => (bP p.1)⁻¹ * p.2.out) (fun ⟨p, r⟩ ⟨p', r'⟩ e => ?_) _)
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv, mul_assoc, bP]
  · have e0 : (bP p)⁻¹ * r.out = (bP p')⁻¹ * r'.out := e
    have e1 : r'.out * (r.out)⁻¹ = bP p' * (bP p)⁻¹ := by
      have : r'.out = bP p' * ((bP p)⁻¹ * r.out) := by rw [e0]; group
      rw [this]; group
    have e2 : r = r' := by
      rw [← Quotient.out_eq r, ← Quotient.out_eq r']
      refine Quotient.sound ?_
      show QuotientGroup.rightRel _ _ _
      rw [QuotientGroup.rightRel_apply, e1]
      exact mul_mem (rationalParabolicElement_mem p') (inv_mem (rationalParabolicElement_mem p))
    subst e2
    have e3 : bP p = bP p' := inv_injective (mul_right_cancel e0)
    rw [bP_injective e3]
end UnitaryWhittaker.Hh
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Hh
open UnitaryLift SymplecticTransfer.GodementMeasure
open SymplecticTransfer (IsQ)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff eC eV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem cnt (hT : StHt E (EvenUnitaryIndex n)) (hinv : ∀ g : AdelicUnitaryNN E n, ht g.1⁻¹ = ht g.1) {Ω : Set (AdelicUnitaryNN E n)} (hΩ : IsCompact Ω) :
    ∃ K r : ℝ, 0 ≤ K ∧ 0 ≤ r ∧ ∀ g y : AdelicUnitaryNN E n, ∑' γ : ΓH E n,
      ({z | g⁻¹ * z ∈ Ω}.indicator (fun _ => (1 : ℝ≥0∞))) (γ.1⁻¹ * y) ≤ ENNReal.ofReal (K * ht g.1 ^ r) := by
  classical
  obtain ⟨h1, hmul, hcont, -, C, r, hC⟩ := hT
  obtain ⟨R₀, hR₀⟩ := (hΩ.mul hΩ.inv).bddAbove_image (f := fun z : AdelicUnitaryNN E n => ht z.1) (hcont.comp continuous_subtype_val).continuousOn
  set R1 := max R₀ 1 with hR1
  have r1 : 1 ≤ R1 := le_max_right _ _
  refine ⟨|C| * R1 ^ |r|, 2 * |r|, by positivity, by positivity, fun g y => ?_⟩
  set S : Set (ΓH E n) := {γ | g⁻¹ * (γ.1⁻¹ * y) ∈ Ω} with hS
  have e : ∑' γ : ΓH E n, ({z | g⁻¹ * z ∈ Ω}.indicator (fun _ => (1 : ℝ≥0∞))) (γ.1⁻¹ * y) = (S.encard : ℝ≥0∞) := by
    rw [← ENNReal.tsum_set_one, tsum_subtype S (fun _ => (1 : ℝ≥0∞))]
    refine tsum_congr fun γ => ?_
    by_cases h : γ ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show γ.1⁻¹ * y ∈ {z | g⁻¹ * z ∈ Ω} from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show γ.1⁻¹ * y ∉ {z | g⁻¹ * z ∈ Ω} from h)]
  rw [e]
  rcases S.eq_empty_or_nonempty with h0 | ⟨γ₀, h0⟩
  · simp [h0]
  have g1 : 1 ≤ ht g.1 := h1 _
  set R := R1 * ht g.1 * ht g.1 with hR
  have Rge : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le r1 g1) g1
  obtain ⟨f1, f2⟩ := hC R Rge
  choose rat hrat using fun γ : ΓH E n => mem_ΓU.1 γ.2
  let ff : ΓH E n → GL (EvenUnitaryIndex n) E := fun γ => (rat γ)⁻¹ * rat γ₀
  have mp : Set.MapsTo ff S {δ : GL (EvenUnitaryIndex n) E | ht (GeneralLinearGroup.map (φK E) δ) ≤ R} := fun γ hγ => by
    have e1 : GeneralLinearGroup.map (φK E) (ff γ) = (g * ((g⁻¹ * (γ.1⁻¹ * y)) * (g⁻¹ * (γ₀.1⁻¹ * y))⁻¹) * g⁻¹).1 := by
      simp only [ff, map_mul, map_inv, hrat]
      have : g * ((g⁻¹ * (γ.1⁻¹ * y)) * (g⁻¹ * (γ₀.1⁻¹ * y))⁻¹) * g⁻¹ = γ.1⁻¹ * γ₀.1 := by group
      rw [this]; rfl
    have e2 : ht ((g⁻¹ * (γ.1⁻¹ * y)) * (g⁻¹ * (γ₀.1⁻¹ * y))⁻¹).1 ≤ R1 :=
      (hR₀ ⟨_, ⟨_, hγ, _, Set.inv_mem_inv.2 h0, rfl⟩, rfl⟩).trans (le_max_left _ _)
    show ht _ ≤ R
    rw [e1, Subgroup.coe_mul, Subgroup.coe_mul]
    refine (hmul _ _).trans ?_
    have e3 : ht (g⁻¹ : AdelicUnitaryNN E n).1 = ht g.1 := hinv g
    rw [e3, hR]
    refine mul_le_mul_of_nonneg_right ((hmul _ _).trans ?_) (by linarith)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right e2 (by linarith)
  have inj : Set.InjOn ff S := fun a _ b _ e => by
    have e1 : rat a = rat b := inv_injective (mul_right_cancel e)
    exact Subtype.ext (Subtype.ext (by rw [← hrat a, ← hrat b, e1]))
  have le1 := Set.encard_le_encard_of_injOn mp inj
  have le2 : (S.encard : ℝ≥0∞) ≤ ((Set.ncard {δ : GL (EvenUnitaryIndex n) E | ht (GeneralLinearGroup.map (φK E) δ) ≤ R} : ℕ) : ℝ≥0∞) := by
    rw [← f1.cast_ncard_eq] at le1
    exact_mod_cast le1
  refine le2.trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal (f2.trans ?_)
  have a1 : R ^ r ≤ R ^ |r| := Real.rpow_le_rpow_of_exponent_le Rge (le_abs_self r)
  have a2 : R ^ |r| = R1 ^ |r| * ht g.1 ^ (2 * |r|) := by
    rw [hR, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity), two_mul,
      Real.rpow_add (by positivity)]
    ring
  calc C * R ^ r ≤ |C| * R ^ |r| := mul_le_mul (le_abs_self C) a1 (by positivity) (abs_nonneg _)
    _ = _ := by rw [a2]; ring
theorem psi_sum (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n)) (hT : StHt E (EvenUnitaryIndex n)) (hinv : ∀ g : AdelicUnitaryNN E n, ht g.1⁻¹ = ht g.1)
    {ν : Measure (AdelicSiegelRadical E n)} {F : Set (AdelicSiegelRadical E n)} (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F)
    {μL : Measure (L1 E n)} [μL.IsHaarMeasure] [μL.IsMulRightInvariant] {DL : Set (L1 E n)}
    (fd : IsFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E (Fin n)) DL μL) (fin : μL DL < ⊤) (hn : 1 ≤ n) {x : ℝ} (hx : (n : ℝ) < x) :
    ∃ B r : ℝ, 0 ≤ B ∧ ∀ g : AdelicUnitaryNN E n, ∀ s : Finset (RationalSiegelCosets E n), ∑ q ∈ s, Ψ x (hH (q.out.1 * g)) ≤ B * ht g.1 ^ r := by
  let μ : Measure (AdelicUnitaryNN E n) := Measure.haar
  have := sfH μ
  obtain ⟨C, hC, H⟩ := int_bd hI hq fd fin μ hn hx
  obtain ⟨Ω, hΩ, hΩ1⟩ := exists_compact_mem_nhds (1 : AdelicUnitaryNN E n)
  obtain ⟨c, c0, c1, hc⟩ := low hI hΩ
  obtain ⟨K, r, K0, r0, hK⟩ := cnt hT hinv hΩ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have x1 : 1 / 2 ≤ x := by linarith
  have w0 : 0 < μ.real Ω := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds μ hΩ1).ne' hΩ.measure_lt_top.ne
  have cx : 0 < c ^ x := Real.rpow_pos_of_pos c0 x
  refine ⟨(c ^ x * μ.real Ω)⁻¹ * (C.toReal * K), r, by positivity, fun g s => ?_⟩
  have hg : 0 < ht g.1 ^ r := Real.rpow_pos_of_pos (one_pos.trans_le (hT.1 _)) r
  let f : AdelicUnitaryNN E n → ℝ≥0∞ := {y | g⁻¹ * y ∈ Ω}.indicator fun _ => 1
  have fm : Measurable f := measurable_const.indicator (measurable_const_mul _ hΩ.measurableSet)
  have pm : Measurable fun y : AdelicUnitaryNN E n => ENNReal.ofReal (Ψ x (hH y)) :=
    (((continuous_siegelHeight hI).measurable.pow_const x).min ((continuous_siegelHeight hI).measurable.pow_const _)).ennreal_ofReal
  have key := H (fun y => ∑' γ : RationalSiegelCosets E n, f ((γ.out.1)⁻¹ * y)) (Measurable.tsum fun γ => by fun_prop) _
    fun y => (inj_sum f y).trans (hK g y)
  simp only [← ENNReal.tsum_mul_left] at key
  rw [lintegral_tsum fun γ => Measurable.aemeasurable (by fun_prop)] at key
  have low' : ∀ γ : RationalSiegelCosets E n, ENNReal.ofReal (c ^ x * μ.real Ω * Ψ x (hH (γ.out.1 * g))) ≤
      ∫⁻ y, ENNReal.ofReal (Ψ x (hH y)) * f ((γ.out.1)⁻¹ * y) ∂μ := fun γ => by
    have p0 := (siegelHeight_pos hI (γ.out.1 * g)).le
    rw [← lintegral_mul_left_eq_self _ (γ.out.1 * g), mul_right_comm, ENNReal.ofReal_mul' w0.le,
      ofReal_measureReal hΩ.measure_lt_top.ne, ← setLIntegral_const]
    refine (setLIntegral_mono' hΩ.measurableSet fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
    rw [show f _ = 1 from Set.indicator_of_mem (by simpa [mul_assoc] using hy) _, mul_one]
    exact ENNReal.ofReal_le_ofReal ((Ψ_low x1 c0 c1 p0).trans (Ψ_mono (by linarith) (by positivity) (hc _ y hy)))
  have k2 := ((ENNReal.sum_le_tsum s).trans (ENNReal.tsum_le_tsum low')).trans key
  rw [← ENNReal.ofReal_sum_of_nonneg fun γ _ => mul_nonneg (by positivity) (Ψ_nonneg (siegelHeight_pos hI _).le),
    ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← Finset.mul_sum] at k2
  rw [mul_assoc, le_inv_mul_iff₀ (by positivity), mul_assoc C.toReal]
  exact k2
theorem godement_sum_bound (hI : HasIwasawaDecomposition₂ (unitaryDatumH E n)) (hT : StHt E (EvenUnitaryIndex n)) (hinv : ∀ g : AdelicUnitaryNN E n, ht g.1⁻¹ = ht g.1)
    {ν : Measure (AdelicSiegelRadical E n)} {F : Set (AdelicSiegelRadical E n)} (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F)
    {μL : Measure (L1 E n)} [μL.IsHaarMeasure] [μL.IsMulRightInvariant] {DL : Set (L1 E n)}
    (fd : IsFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E (Fin n)) DL μL) (fin : μL DL < ⊤) (hn : 1 ≤ n) {x : ℝ} (hx : (n : ℝ) < x) :
    ∃ B r : ℝ, ∀ g : AdelicUnitaryNN E n, ∀ s : Finset (RationalSiegelCosets E n), ∑ q ∈ s, hH (q.out.1 * g) ^ x ≤ B * ht g.1 ^ r := by
  obtain ⟨B, r, B0, H⟩ := psi_sum hI hT hinv hq fd fin hn hx
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have x1 : 1 / 2 ≤ x := by linarith
  refine ⟨(B + 1) ^ (2 * x + 1), |r| * (2 * x + 1), fun g s => ?_⟩
  have g1 : 1 ≤ ht g.1 := hT.1 _
  have a1 : 1 ≤ ht g.1 ^ |r| := Real.one_le_rpow g1 (abs_nonneg r)
  set M := (B + 1) * ht g.1 ^ |r| with hM
  have M1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith) a1
  have H' : ∀ s : Finset (RationalSiegelCosets E n), ∑ q ∈ s, Ψ x (hH (q.out.1 * g)) ≤ M := fun s => (H g s).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le g1 (le_abs_self r)) (by positivity) (by linarith))
  refine (Finset.sum_le_sum fun q _ => Ψ_up x1 (siegelHeight_pos hI _) M1 (by simpa using H' {q})).trans ?_
  have eM : (B + 1) ^ (2 * x + 1) * ht g.1 ^ (|r| * (2 * x + 1)) = M ^ (2 * x) * M := by
    rw [Real.rpow_mul (by linarith), ← Real.mul_rpow (by linarith) (by linarith), ← hM,
      Real.rpow_add_one (by linarith)]
  rw [← Finset.mul_sum, eM]
  exact mul_le_mul_of_nonneg_left (H' s) (Real.rpow_nonneg (by linarith) _)
end UnitaryWhittaker.Hh
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open UnitaryLift Hh
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
theorem tH : SiegelHeightPropertiesAll := fun base E _ _ _ n hU hn => by
  have hI : HasIwasawaDecomposition₂ (unitaryDatumH E n) := base.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
  have hT : StHt E (EvenUnitaryIndex n) := base.2.2.1 E (EvenUnitaryIndex n)
  have hM : StMeas (unitaryDatumH E n) := base.2.2.2.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
  have hinv : ∀ g : AdelicUnitaryNN E n, ht g.1⁻¹ = ht g.1 := hM.1
  obtain ⟨⟨ν, F, hq⟩, -⟩ := hM.2.2.2.2 (SymplecticTransfer.maximalParabolicWeight n n)
    (by
      rintro (i | i) <;> have := i.2 <;> simp [unitaryDatumH, SymplecticTransfer.maximalParabolicWeight, this])
    (by
      rintro (i | i) (j | j) h <;> have := i.2 <;> have := j.2 <;>
        simp only [unitaryDatumH, SymplecticTransfer.wtB, Sum.elim_inl, Sum.elim_inr] at h <;> simp [SymplecticTransfer.maximalParabolicWeight, *] <;> omega)
  obtain ⟨DL, -, hDL⟩ := LocalHarmonicAnalysis.exists_fd (AutomorphicRepresentationsGL.Γ1 E (Fin n))
  let μL : Measure (L1 E n) := Measure.haar
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField E n μL DL inferInstance (hDL μL)).1
  have : μL.IsMulRightInvariant := WhittakerFunctionals.right_of_lattice μL (hDL μL) fin
  exact ⟨continuous_siegelHeight hI, siegelHeight_pos hI, exists_siegel_iwasawa_decomposition hI, fun a u hu g => hH_mA_mul_UH_mul hI a hu g, fun g k hk => siegelHeight_mul_compact hI g hk, siegelHeight_one,
    fun x hx => godement_sum_bound hI hT hinv hq (hDL μL) fin hn hx, fun u hu g => hH_weyl_inv_mul_mul_hH_le_one hI hu g⟩
end UnitaryWhittaker
end
end
