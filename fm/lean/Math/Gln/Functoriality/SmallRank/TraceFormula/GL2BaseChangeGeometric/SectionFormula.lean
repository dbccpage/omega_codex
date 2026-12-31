import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
section
open MeasureTheory Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open SimpleTraceFormula (LG)
variable {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
theorem sec_abs (μ' : Measure G) [μ'.IsHaarMeasure] (μ : Measure H) [μ.IsHaarMeasure] (i : H →* G) (hi : Continuous i)
    {Sg : Set G} (hS : MeasurableSet Sg) {Ω : Set H} (hc0 : μ Ω⁻¹ ≠ 0) (hc1 : μ Ω⁻¹ ≠ ⊤)
    (h : ∀ x, ∃ h₀, ∀ h, (i h)⁻¹ * x ∈ Sg ↔ h⁻¹ * h₀ ∈ Ω) (f : G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂μ' = ∫⁻ h, ∫⁻ s, f (i h * s) ∂((μ Ω⁻¹)⁻¹ • μ'.restrict Sg) ∂μ := by
  set c := μ Ω⁻¹ with hc
  have mI : Measurable fun p : H × G => Sg.indicator (fun _ => (1 : ℝ≥0∞)) ((i p.1)⁻¹ * p.2) :=
    (measurable_const.indicator hS).comp
      ((hi.measurable.comp measurable_fst).inv.mul measurable_snd)
  have e1 : ∀ h, ∫⁻ s, f (i h * s) ∂(c⁻¹ • μ'.restrict Sg) =
      c⁻¹ * ∫⁻ x, Sg.indicator (fun _ => (1 : ℝ≥0∞)) ((i h)⁻¹ * x) * f x ∂μ' := fun h => by
    rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_indicator hS,
      ← lintegral_mul_left_eq_self (fun x => Sg.indicator (fun _ => (1 : ℝ≥0∞)) ((i h)⁻¹ * x) * f x) (i h)]
    congr 1
    refine lintegral_congr fun s => ?_
    rw [inv_mul_cancel_left]
    by_cases hs : s ∈ Sg <;> simp [hs]
  simp only [e1]
  have mJ : Measurable fun p : H × G => Sg.indicator (fun _ => (1 : ℝ≥0∞)) ((i p.1)⁻¹ * p.2) * f p.2 :=
    mI.mul (hf.comp measurable_snd)
  have m2 : Measurable fun h => ∫⁻ x, Sg.indicator (fun _ => (1 : ℝ≥0∞)) ((i h)⁻¹ * x) * f x ∂μ' :=
    mJ.lintegral_prod_right'
  rw [lintegral_const_mul _ m2, lintegral_lintegral_swap (f := fun h x => Sg.indicator (fun _ => (1 : ℝ≥0∞)) ((i h)⁻¹ * x) * f x)
    mJ.aemeasurable]
  have e2 : ∀ x, ∫⁻ h, Sg.indicator (fun _ => (1 : ℝ≥0∞)) ((i h)⁻¹ * x) * f x ∂μ = c * f x := fun x => by
    obtain ⟨h₀, hh⟩ := h x
    have m1 : Measurable fun h => Sg.indicator (fun _ => (1 : ℝ≥0∞)) ((i h)⁻¹ * x) :=
      mI.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const _ m1]
    congr 1
    have e3 : (fun h => Sg.indicator (fun _ => (1 : ℝ≥0∞)) ((i h)⁻¹ * x)) =
        ((fun h => h₀⁻¹ * h) ⁻¹' Ω⁻¹).indicator fun _ => 1 := funext fun h => by
      have : (i h)⁻¹ * x ∈ Sg ↔ h₀⁻¹ * h ∈ Ω⁻¹ := by
        rw [hh h, Set.mem_inv]; simp
      by_cases q : (i h)⁻¹ * x ∈ Sg
      · rw [indicator_of_mem q, indicator_of_mem (by exact this.1 q)]
      · rw [indicator_of_notMem q, indicator_of_notMem (by exact fun z => q (this.2 z))]
    have mE : MeasurableSet ((fun h => h₀⁻¹ * h) ⁻¹' Ω⁻¹) := by
      have : (fun h => h₀⁻¹ * h) ⁻¹' Ω⁻¹ = (fun h => Sg.indicator (fun _ => (1 : ℝ≥0∞)) ((i h)⁻¹ * x)) ⁻¹' {1} := by
        ext h
        simp only [e3, mem_preimage, mem_singleton_iff]
        by_cases q : h₀⁻¹ * h ∈ Ω⁻¹ <;> simp [indicator, q]
      rw [this]; exact m1 (measurableSet_singleton _)
    rw [e3, lintegral_indicator_const mE, one_mul, measure_preimage_mul]
  simp only [e2]
  rw [lintegral_const_mul _ hf, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc1, one_mul]
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.MirabolicRankinSelberg (LeadingInclusionMatrix emb upperLeftEmbedMatrix upperLeftEmbedMatrix_mul_leadingInclusion emb_val PtP mul_leadingInclusionMatrix_apply leadingInclusionMatrix_mul_apply)
variable {A : Type} [CommRing A] {j : ℕ}
abbrev E (h : GL (Fin j) A) : GL (Fin (j + 1)) A := emb j.le_succ h
theorem E_P (h : GL (Fin j) A) : (E h).val * LeadingInclusionMatrix A (j + 1) j = LeadingInclusionMatrix A (j + 1) j * h.val := upperLeftEmbedMatrix_mul_leadingInclusion j.le_succ _
def TT (A : Type) [CommRing A] (j : ℕ) : Subgroup (GL (Fin (j + 1)) A) where
  carrier := {t | t.val * LeadingInclusionMatrix A (j + 1) j = LeadingInclusionMatrix A (j + 1) j}
  one_mem' := by simp
  mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
    simp only [Set.mem_setOf_eq]
    rw [Units.val_mul, Matrix.mul_assoc, hb, ha]
  inv_mem' := fun {a} (ha : _ = _) => by
    simp only [Set.mem_setOf_eq]
    conv_lhs => rw [← ha, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
theorem mem_TT {t : GL (Fin (j + 1)) A} : t ∈ TT A j ↔ t.val * LeadingInclusionMatrix A (j + 1) j = LeadingInclusionMatrix A (j + 1) j := Iff.rfl
theorem E_T_E (c : GL (Fin j) A) {t} (ht : t ∈ TT A j) : E c * t * (E c)⁻¹ ∈ TT A j := by
  rw [mem_TT]
  have e : ((E c)⁻¹).val * LeadingInclusionMatrix A (j + 1) j = LeadingInclusionMatrix A (j + 1) j * (c⁻¹).val := by
    rw [← map_inv, E_P]
  rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc t.val, ht, ← Matrix.mul_assoc,
    E_P, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
theorem mul_blockInclusion_eq_of_factor {k : GL (Fin (j + 1)) A} {c : GL (Fin j) A} {t} (ht : t ∈ TT A j) (h : k = E c * t) :
    k.val * LeadingInclusionMatrix A (j + 1) j = LeadingInclusionMatrix A (j + 1) j * c.val := by
  rw [h, Units.val_mul, Matrix.mul_assoc, ht, E_P]
def CutoffProductSet (Ω : Set (GL (Fin j) A)) (Q : Subgroup (GL (Fin (j + 1)) A)) : Set (GL (Fin (j + 1)) A) :=
  {x | ∃ ω ∈ Ω, ∃ t ∈ TT A j, ∃ k ∈ Q, x = E ω * t * k}
theorem inv_mul_mem_cutoff_iff {Ω : Set (GL (Fin j) A)} {Q : Subgroup (GL (Fin (j + 1)) A)} {Qj : Subgroup (GL (Fin j) A)}
    (hΩ : ∀ ω ∈ Ω, ∀ c ∈ Qj, ω * c ∈ Ω) (hQ : ∀ k ∈ Q, ∀ c, (∃ t ∈ TT A j, k = E c * t) → c ∈ Qj)
    {x h₀ t k} (ht : t ∈ TT A j) (hk : k ∈ Q) (hx : x = E h₀ * t * k) (h : GL (Fin j) A) :
    (E h)⁻¹ * x ∈ CutoffProductSet Ω Q ↔ h⁻¹ * h₀ ∈ Ω := by
  constructor
  · rintro ⟨ω, hω, t', ht', k', hk', e⟩
    have e1 : E (ω⁻¹ * h⁻¹ * h₀) * t * (k * k'⁻¹) = t' := by
      have : (E ω)⁻¹ * ((E h)⁻¹ * x) * k'⁻¹ = t' := by rw [e]; group
      rw [← this, hx]; simp only [map_mul, map_inv]; group
    set c := ω⁻¹ * h⁻¹ * h₀ with hc
    have e2 : k * k'⁻¹ = E c⁻¹ * (E c * t⁻¹ * (E c)⁻¹ * t') := by
      have ei : E c⁻¹ = (E c)⁻¹ := map_inv _ _
      rw [← e1, ei]; group
    have := hQ _ (Q.mul_mem hk (Q.inv_mem hk')) c⁻¹ ⟨_, (TT A j).mul_mem (E_T_E c ((TT A j).inv_mem ht)) ht', e2⟩
    have e3 : h⁻¹ * h₀ = ω * c := by rw [hc]; group
    rw [e3]; exact hΩ _ hω _ (by simpa using Qj.inv_mem this)
  · intro hh
    exact ⟨_, hh, t, ht, k, hk, by rw [hx]; simp only [map_mul, map_inv]; group⟩
theorem exists_dec (b : GL (Fin (j + 1)) A) (hb : b.val.IsUpperTriangular) : ∃ h, ∃ t ∈ TT A j, b = E h * t := by
  have key : ∀ M : Matrix (Fin (j + 1)) (Fin (j + 1)) A, M.IsUpperTriangular →
      M * LeadingInclusionMatrix A (j + 1) j = LeadingInclusionMatrix A (j + 1) j * ((LeadingInclusionMatrix A (j + 1) j)ᵀ * M * LeadingInclusionMatrix A (j + 1) j) := fun M hM => Matrix.ext fun a c => by
    rw [leadingInclusionMatrix_mul_apply, mul_leadingInclusionMatrix_apply j.le_succ]
    split_ifs with h
    · rw [mul_leadingInclusionMatrix_apply j.le_succ, LocalHarmonicAnalysis.MirabolicRankinSelberg.leadingInclusionMatrix_transpose_mul_apply j.le_succ]; rfl
    · have e : a = Fin.last j := Fin.ext (by have := a.2; simp; omega)
      subst e
      exact hM (show (Fin.castLE j.le_succ c) < Fin.last j from Fin.lt_def.2 (by simp))
  have inv : (b⁻¹).val.IsUpperTriangular := by
    letI : Invertible b.val := ⟨(b⁻¹).val, by simp, by simp⟩
    have := blockTriangular_inv_of_blockTriangular hb
    rwa [← Matrix.coe_units_inv] at this
  set P := LeadingInclusionMatrix A (j + 1) j with hP
  have e1 : (Pᵀ * b.val * P) * (Pᵀ * (b⁻¹).val * P) = 1 := by
    have := key _ inv
    rw [Matrix.mul_assoc, Matrix.mul_assoc Pᵀ, ← this]
    rw [← Matrix.mul_assoc b.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    exact PtP j.le_succ
  let h : GL (Fin j) A := ⟨_, _, e1, mul_eq_one_comm.1 e1⟩
  refine ⟨h, (E h)⁻¹ * b, ?_, by group⟩
  rw [mem_TT, Units.val_mul, Matrix.mul_assoc, key _ hb, ← Matrix.mul_assoc, ← map_inv, E_P, Matrix.mul_assoc]
  show P * ((h⁻¹).val * h.val) = P
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
theorem E_map {B : Type} [CommRing B] (f : A →+* B) (h : GL (Fin j) A) :
    GeneralLinearGroup.map f (E h) = E (GeneralLinearGroup.map f h) := Units.ext (Matrix.ext fun a b => by
  show f ((E h).val a b) = (E _).val a b
  rw [emb_val, emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  split_ifs
  · rfl
  · simp [one_apply])
theorem TT_map {B : Type} [CommRing B] (f : A →+* B) {t} (ht : t ∈ TT A j) : GeneralLinearGroup.map f t ∈ TT B j := by
  rw [mem_TT]
  have := congrArg (fun M => M.map f) ht
  refine Matrix.ext fun a c => ?_
  have e := congrFun (congrFun this a) c
  simp only [Matrix.map_apply] at e
  rw [mul_leadingInclusionMatrix_apply j.le_succ] at e ⊢
  rw [show (GeneralLinearGroup.map f t).val a (Fin.castLE j.le_succ c) = f (t.val a (Fin.castLE j.le_succ c)) from rfl, e]
  simp [LeadingInclusionMatrix]
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.MirabolicRankinSelberg (LeadingInclusionMatrix PtP mul_leadingInclusionMatrix_apply leadingInclusionMatrix_mul_apply upperLeftEmbedMatrix)
open LocalHarmonicAnalysis.FlathNumberField (UG norm_entry_le_one_of_mem_UG isClosed_unitaryGroup_GL)
open AdelicSymplecticBasics (Pl Fv)
section top
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {j : ℕ}
theorem E_cont : Continuous (E : GL (Fin j) A → GL (Fin (j + 1)) A) :=
  have c : Continuous fun g : Matrix (Fin j) (Fin j) A => upperLeftEmbedMatrix (j + 1) g := by unfold upperLeftEmbedMatrix; fun_prop
  Units.continuous_iff.2 ⟨c.comp Units.continuous_val, c.comp Units.continuous_coe_inv⟩
theorem TT_closed : IsClosed (TT A j : Set (GL (Fin (j + 1)) A)) :=
  isClosed_eq (Units.continuous_val.matrix_mul continuous_const) continuous_const
theorem isClosed_Sg {Ω : Set (GL (Fin j) A)} (hΩ : IsCompact Ω) {Q : Subgroup (GL (Fin (j + 1)) A)}
    (hQ : IsCompact (Q : Set (GL (Fin (j + 1)) A))) : IsClosed (CutoffProductSet Ω Q) := by
  have e : CutoffProductSet Ω Q = (E '' Ω * (TT A j : Set (GL (Fin (j + 1)) A))) * (Q : Set (GL (Fin (j + 1)) A)) := by
    ext x; constructor
    · rintro ⟨ω, hω, t, ht, k, hk, rfl⟩
      exact Set.mul_mem_mul (Set.mul_mem_mul ⟨ω, hω, rfl⟩ ht) hk
    · rintro ⟨_, ⟨_, ⟨ω, hω, rfl⟩, t, ht, rfl⟩, k, hk, rfl⟩
      exact ⟨ω, hω, t, ht, k, hk, rfl⟩
  rw [e]
  exact (TT_closed.mul_left_of_isCompact (hΩ.image E_cont)).mul_right_of_isCompact hQ
end top
section rc
variable {𝕜 : Type} [RCLike 𝕜] {j : ℕ}
def UnitaryInvariantCompactNhd (𝕜 : Type) [RCLike 𝕜] (j : ℕ) : Set (GL (Fin j) 𝕜) :=
  {g | (∀ a b, ‖(g.val * g.valᴴ) a b‖ ≤ 2) ∧ ∀ a b, ‖((g⁻¹).valᴴ * (g⁻¹).val) a b‖ ≤ 2}
theorem sq_le {ι : Type} [Fintype ι] (M : Matrix ι ι 𝕜) (a b) : ‖M a b‖ ^ 2 ≤ ‖(M * Mᴴ) a a‖ := by
  have e : (M * Mᴴ) a a = ((∑ i, ‖M a i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [Matrix.mul_apply]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_apply]; exact RCLike.mul_conj _
  rw [e, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  exact Finset.single_le_sum (f := fun i => ‖M a i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ b)
theorem norm_entry_le_two_of_mem_Om {g : GL (Fin j) 𝕜} (h : g ∈ UnitaryInvariantCompactNhd 𝕜 j) (a b) : ‖g.val a b‖ ≤ 2 ∧ ‖(g⁻¹).val a b‖ ≤ 2 := by
  have h1 := (sq_le g.val a b).trans (h.1 a a)
  have h2 := sq_le (g⁻¹).valᴴ b a
  rw [conjTranspose_conjTranspose, conjTranspose_apply, norm_star] at h2
  have h3 := h2.trans (h.2 b b)
  constructor <;> nlinarith [norm_nonneg (g.val a b), norm_nonneg ((g⁻¹).val a b)]
theorem isClosed_unitaryInvariantCompactNhd : IsClosed (UnitaryInvariantCompactNhd 𝕜 j) := by
  have c1 : Continuous fun g : GL (Fin j) 𝕜 => g.val * g.valᴴ :=
    Units.continuous_val.matrix_mul Units.continuous_val.matrix_conjTranspose
  have c2 : Continuous fun g : GL (Fin j) 𝕜 => (g⁻¹).valᴴ * (g⁻¹).val :=
    Units.continuous_coe_inv.matrix_conjTranspose.matrix_mul Units.continuous_coe_inv
  have e : UnitaryInvariantCompactNhd 𝕜 j = (⋂ a, ⋂ b, {g | ‖(g.val * g.valᴴ) a b‖ ≤ 2}) ∩ ⋂ a, ⋂ b, {g | ‖((g⁻¹).valᴴ * (g⁻¹).val) a b‖ ≤ 2} := by
    ext g; simp [UnitaryInvariantCompactNhd]
  rw [e]
  exact (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le (c1.matrix_elem a b).norm continuous_const).inter
    (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le (c2.matrix_elem a b).norm continuous_const)
theorem isCompact_unitaryInvariantCompactNhd : IsCompact (UnitaryInvariantCompactNhd 𝕜 j) :=
  (SymplecticTransfer.gl_closedEmb.isCompact_preimage ((LocalHarmonicAnalysis.Red.ent_cpt (isCompact_closedBall (0 : 𝕜) 2)).prod
    (LocalHarmonicAnalysis.Red.ent_cpt (isCompact_closedBall (0 : 𝕜) 2)))).of_isClosed_subset isClosed_unitaryInvariantCompactNhd fun g hg =>
      ⟨fun a b => by simpa using (norm_entry_le_two_of_mem_Om hg a b).1, fun a b => by simpa using (norm_entry_le_two_of_mem_Om hg a b).2⟩
theorem Om_mem_nhds_one : UnitaryInvariantCompactNhd 𝕜 j ∈ 𝓝 (1 : GL (Fin j) 𝕜) := by
  have c1 : Continuous fun g : GL (Fin j) 𝕜 => g.val * g.valᴴ :=
    Units.continuous_val.matrix_mul Units.continuous_val.matrix_conjTranspose
  have c2 : Continuous fun g : GL (Fin j) 𝕜 => (g⁻¹).valᴴ * (g⁻¹).val :=
    Units.continuous_coe_inv.matrix_conjTranspose.matrix_mul Units.continuous_coe_inv
  have o : ∀ a b : Fin j, ‖(1 : Matrix (Fin j) (Fin j) 𝕜) a b‖ < 2 := fun a b => by
    rw [one_apply]; split_ifs <;> simp
  have e1 : ∀ᶠ g : GL (Fin j) 𝕜 in 𝓝 1, ∀ a b, ‖(g.val * g.valᴴ) a b‖ < 2 :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      ((c1.matrix_elem a b).norm.continuousAt).eventually_lt continuousAt_const (by simpa using o a b)
  have e2 : ∀ᶠ g : GL (Fin j) 𝕜 in 𝓝 1, ∀ a b, ‖((g⁻¹).valᴴ * (g⁻¹).val) a b‖ < 2 :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      ((c2.matrix_elem a b).norm.continuousAt).eventually_lt continuousAt_const (by simpa using o a b)
  filter_upwards [e1, e2] with g h1 h2 using ⟨fun a b => (h1 a b).le, fun a b => (h2 a b).le⟩
theorem mul_mem_unitaryInvariantCompactNhd : ∀ ω ∈ UnitaryInvariantCompactNhd 𝕜 j, ∀ c ∈ UG 𝕜 (Fin j), ω * c ∈ UnitaryInvariantCompactNhd 𝕜 j := fun ω h c (hc : _ = _) => by
  have hc' : (c⁻¹).val * (c⁻¹).valᴴ = 1 := by
    exact (UG 𝕜 (Fin j)).inv_mem (show c ∈ UG 𝕜 (Fin j) from hc)
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc c.val, hc, Matrix.one_mul]; exact h.1 a b
  · have : (c⁻¹).valᴴ * (c⁻¹).val = 1 := mul_eq_one_comm.1 hc'
    rw [_root_.mul_inv_rev, Units.val_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (c⁻¹).val, this, Matrix.one_mul]
    exact h.2 a b
theorem mem_UG_of_eq_E_mul_TT (k) (hk : k ∈ UG 𝕜 (Fin (j + 1))) (c : GL (Fin j) 𝕜) (h : ∃ t ∈ TT 𝕜 j, k = E c * t) : c ∈ UG 𝕜 (Fin j) := by
  obtain ⟨t, ht, e⟩ := h
  have e1 := mul_blockInclusion_eq_of_factor ht e
  have hk' : k.valᴴ * k.val = 1 := mul_eq_one_comm.1 hk
  have p : (LeadingInclusionMatrix 𝕜 (j + 1) j)ᴴ * LeadingInclusionMatrix 𝕜 (j + 1) j = 1 := by
    have : (LeadingInclusionMatrix 𝕜 (j + 1) j)ᴴ = (LeadingInclusionMatrix 𝕜 (j + 1) j)ᵀ := Matrix.ext fun a b => by
      simp [conjTranspose_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.LeadingInclusionMatrix]
    rw [this]; exact PtP j.le_succ
  have e2 : c.valᴴ * c.val = 1 := by
    have : (k.val * LeadingInclusionMatrix 𝕜 (j + 1) j)ᴴ * (k.val * LeadingInclusionMatrix 𝕜 (j + 1) j) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k.valᴴ, hk', Matrix.one_mul, p]
    rw [e1, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (LeadingInclusionMatrix 𝕜 (j + 1) j), p, Matrix.one_mul] at this
    exact this
  exact mul_eq_one_comm.1 e2
def ArchimedeanCutoffSet (𝕜 : Type) [RCLike 𝕜] (j : ℕ) : Set (GL (Fin (j + 1)) 𝕜) := CutoffProductSet (UnitaryInvariantCompactNhd 𝕜 j) (UG 𝕜 _)
theorem isCompact_UG₂ {n : ℕ} : IsCompact (UG 𝕜 (Fin n) : Set (GL (Fin n) 𝕜)) :=
  (SymplecticTransfer.gl_closedEmb.isCompact_preimage ((LocalHarmonicAnalysis.Red.ent_cpt (isCompact_closedBall (0 : 𝕜) 1)).prod
    (LocalHarmonicAnalysis.Red.ent_cpt (isCompact_closedBall (0 : 𝕜) 1)))).of_isClosed_subset isClosed_unitaryGroup_GL fun g hg =>
      ⟨fun a b => by simpa using norm_entry_le_one_of_mem_UG hg a b, fun a b => by simpa using norm_entry_le_one_of_mem_UG ((UG 𝕜 (Fin n)).inv_mem hg) a b⟩
theorem SA_closed : IsClosed (ArchimedeanCutoffSet 𝕜 j) := isClosed_Sg isCompact_unitaryInvariantCompactNhd isCompact_UG₂
end rc
section fin
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
def FinitePlaceCutoffSet (v : Pl K) (j : ℕ) : Set (GL (Fin (j + 1)) (Fv K v)) := CutoffProductSet (SymplecticTransfer.IntegralGLSubgroup v (Fin j) : Set _) (SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)))
theorem isClosed_SV : IsClosed (FinitePlaceCutoffSet v j) := isClosed_Sg SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_compact
theorem mem_integralGL_of_factor (k) (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1))) (c : GL (Fin j) (Fv K v)) (h : ∃ t ∈ TT (Fv K v) j, k = E c * t) :
    c ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j) := by
  have key : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)), ∀ c : GL (Fin j) (Fv K v), (∃ t ∈ TT (Fv K v) j, k = E c * t) → SymplecticTransfer.IsIntegralMatrix₃ v c.val := by
    rintro k hk c ⟨t, ht, e⟩ a b
    have e1 := congrFun (congrFun (mul_blockInclusion_eq_of_factor ht e) (Fin.castSucc a)) b
    rw [mul_leadingInclusionMatrix_apply j.le_succ, leadingInclusionMatrix_mul_apply, dif_pos (by simp)] at e1
    have := (SymplecticTransfer.mem_integralGLSubgroup.1 hk).1 (Fin.castSucc a) (Fin.castLE j.le_succ b)
    rw [e1] at this
    exact this
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨key k hk c h, key _ ((SymplecticTransfer.IntegralGLSubgroup v _).inv_mem hk) c⁻¹ ?_⟩
  obtain ⟨t, ht, e⟩ := h
  refine ⟨_, E_T_E c ((TT _ j).inv_mem ht), ?_⟩
  have ei : E c⁻¹ = (E c)⁻¹ := map_inv _ _
  rw [e, ei]; group
end fin
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (UG norm_entry_le_one_of_mem_UG isClosed_unitaryGroup_GL AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG eR eC eV iwasawa_adelicGL AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff iwasawa_exists_integralGL_mul_upperTriangular)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA)
open AutomorphicComparison (GLv)
open RankinSelbergTheory (G em)
open SimpleTraceFormula (cp)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
variable (K j) in
def IntegralFiniteAdelicGLSet : Set (RankinSelbergTheory.GF K j) := {g | ∀ v, cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)}
variable (K j) in
def OmG : Set (G K j) := {h | (∀ w, h.1.1 w ∈ UnitaryInvariantCompactNhd ℝ j) ∧ (∀ w, h.1.2 w ∈ UnitaryInvariantCompactNhd ℂ j) ∧ h.2 ∈ IntegralFiniteAdelicGLSet K j}
variable (K j) in
def FiniteAdelicCutoffSet : Set (RankinSelbergTheory.GF K (j + 1)) := {x | ∀ v, cp v x ∈ FinitePlaceCutoffSet v j}
variable (K j) in
def AdelicCutoffSet : Set (G K (j + 1)) := {x | (∀ w, x.1.1 w ∈ ArchimedeanCutoffSet ℝ j) ∧ (∀ w, x.1.2 w ∈ ArchimedeanCutoffSet ℂ j) ∧ x.2 ∈ FiniteAdelicCutoffSet K j}
theorem em_1 (h : G K j) (w) : (em j.le_succ h).1.1 w = E (h.1.1 w) := E_map (eR w) (jG h)
theorem em_2 (h : G K j) (w) : (em j.le_succ h).1.2 w = E (h.1.2 w) := E_map (eC w) (jG h)
theorem map_snd_jG (h : G K j) : GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (jG h) = h.2 := Units.ext rfl
theorem em_3 (h : G K j) : (em j.le_succ h).2 = E h.2 :=
  (E_map (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (jG h)).trans (by rw [map_snd_jG])
theorem localComponent_blockEmbedding (v : Pl K) (h : RankinSelbergTheory.GF K j) : cp v (E h) = E (cp v h) := E_map (ev v) h
theorem exists_section_adelicCutoffSet (x : G K (j + 1)) : ∃ h₀, ∀ h, (em j.le_succ h)⁻¹ * x ∈ AdelicCutoffSet K j ↔ h⁻¹ * h₀ ∈ OmG K j := by
  obtain ⟨b, k, hk, hb, e⟩ := iwasawa_adelicGL (jG x)
  obtain ⟨h', t, ht, e'⟩ := exists_dec b hb
  rw [e'] at e
  refine ⟨tG h', fun h => ?_⟩
  have k3 := mem_adelicMaximalCompact_iff.1 hk
  have x1 : ∀ w, x.1.1 w = E ((tG h').1.1 w) * GeneralLinearGroup.map (eR w) t * GeneralLinearGroup.map (eR w) k := fun w => by
    have := congrArg (GeneralLinearGroup.map (eR w)) e
    rw [map_mul, map_mul, E_map] at this
    exact this
  have x2 : ∀ w, x.1.2 w = E ((tG h').1.2 w) * GeneralLinearGroup.map (eC w) t * GeneralLinearGroup.map (eC w) k := fun w => by
    have := congrArg (GeneralLinearGroup.map (eC w)) e
    rw [map_mul, map_mul, E_map] at this
    exact this
  have x3 : ∀ v, cp v x.2 = E (cp v (tG h').2) * GeneralLinearGroup.map (eV v) t * GeneralLinearGroup.map (eV v) k := fun v => by
    have := congrArg (GeneralLinearGroup.map (eV v)) e
    rw [map_mul, map_mul, E_map] at this
    exact this
  have i1 := fun w => inv_mul_mem_cutoff_iff (Ω := UnitaryInvariantCompactNhd ℝ j) mul_mem_unitaryInvariantCompactNhd mem_UG_of_eq_E_mul_TT (TT_map (eR w) ht) (k3.1.1 w) (x1 w) (h.1.1 w)
  have i2 := fun w => inv_mul_mem_cutoff_iff (Ω := UnitaryInvariantCompactNhd ℂ j) mul_mem_unitaryInvariantCompactNhd mem_UG_of_eq_E_mul_TT (TT_map (eC w) ht) (k3.1.2 w) (x2 w) (h.1.2 w)
  have i3 := fun v => inv_mul_mem_cutoff_iff (Ω := (SymplecticTransfer.IntegralGLSubgroup v (Fin j) : Set _)) (fun ω hω c hc => mul_mem hω hc) mem_integralGL_of_factor (TT_map (eV v) ht) (k3.2 v) (x3 v) (cp v h.2)
  constructor
  · rintro ⟨a1, a2, a3⟩
    refine ⟨fun w => (i1 w).1 ?_, fun w => (i2 w).1 ?_, fun v => ?_⟩
    · have := a1 w
      simp only [Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply, em_1] at this
      exact this
    · have := a2 w
      simp only [Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply, em_2] at this
      exact this
    · have := (i3 v).1 (by
        have := a3 v
        simp only [Prod.snd_mul, Prod.snd_inv, em_3, map_mul, map_inv, localComponent_blockEmbedding] at this
        exact this)
      simpa [map_mul, map_inv] using this
  · rintro ⟨a1, a2, a3⟩
    refine ⟨fun w => ?_, fun w => ?_, fun v => ?_⟩
    · have := (i1 w).2 (a1 w)
      simp only [Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply, em_1]
      exact this
    · have := (i2 w).2 (a2 w)
      simp only [Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply, em_2]
      exact this
    · have := (i3 v).2 (by simpa [map_mul, map_inv] using a3 v)
      simp only [Prod.snd_mul, Prod.snd_inv, em_3, map_mul, map_inv, localComponent_blockEmbedding]
      exact this
theorem KF_cpt : IsCompact (IntegralFiniteAdelicGLSet K j) :=
  (SimpleTraceFormula.soft K j).cptS ∅ (fun v => (SymplecticTransfer.IntegralGLSubgroup v (Fin j) : Set (GL (Fin j) (Fv K v)))) (fun v => SymplecticTransfer.integralGLSubgroup_compact) fun v _ => subset_rfl
theorem KF_eq : IntegralFiniteAdelicGLSet K j = {g | ∀ a b, g.val a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K ∧ (g⁻¹).val a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K} := by
  ext g
  constructor
  · intro h a b
    exact ⟨AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 (h v)).1 a b, AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun v => by
      have := (SymplecticTransfer.mem_integralGLSubgroup.1 (h v)).2 a b
      rwa [← map_inv] at this⟩
  · intro h v
    refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 (h a b).1 v, fun a b => ?_⟩
    rw [← map_inv]
    exact AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 (h a b).2 v
theorem KF_nhds : IntegralFiniteAdelicGLSet K j ∈ 𝓝 (1 : RankinSelbergTheory.GF K j) := by
  have o : IsOpen (IntegralFiniteAdelicGLSet K j) := by
    rw [KF_eq]
    have e : {g : RankinSelbergTheory.GF K j | ∀ a b, g.val a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K ∧ (g⁻¹).val a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K} =
        ⋂ a, ⋂ b, ((fun g : RankinSelbergTheory.GF K j => g.val a b) ⁻¹' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K)) ∩ (fun g : RankinSelbergTheory.GF K j => (g⁻¹).val a b) ⁻¹' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K))) := by
      ext g; simp
    rw [e]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (Units.continuous_val.matrix_elem a b)).inter
        (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (Units.continuous_coe_inv.matrix_elem a b))
  exact o.mem_nhds fun v => by rw [map_one]; exact one_mem _
theorem isCompact_adelicNhd : IsCompact (OmG K j) := by
  have e : OmG K j = ((Set.pi univ fun _ => UnitaryInvariantCompactNhd ℝ j) ×ˢ (Set.pi univ fun _ => UnitaryInvariantCompactNhd ℂ j)) ×ˢ IntegralFiniteAdelicGLSet K j := by
    ext h; simp [OmG, and_assoc]
  rw [e]
  exact ((isCompact_univ_pi fun _ => isCompact_unitaryInvariantCompactNhd).prod (isCompact_univ_pi fun _ => isCompact_unitaryInvariantCompactNhd)).prod KF_cpt
theorem adelicNhd_mem_nhds_one : OmG K j ∈ 𝓝 (1 : G K j) := by
  have e : OmG K j = ((Set.pi univ fun _ => UnitaryInvariantCompactNhd ℝ j) ×ˢ (Set.pi univ fun _ => UnitaryInvariantCompactNhd ℂ j)) ×ˢ IntegralFiniteAdelicGLSet K j := by
    ext h; simp [OmG, and_assoc]
  rw [e]
  exact prod_mem_nhds (prod_mem_nhds (set_pi_mem_nhds finite_univ fun _ _ => Om_mem_nhds_one)
    (set_pi_mem_nhds finite_univ fun _ _ => Om_mem_nhds_one)) KF_nhds
theorem isClosed_finiteAdelicCutoffSet : IsClosed (FiniteAdelicCutoffSet K j) := by
  have : FiniteAdelicCutoffSet K j = ⋂ v, cp v ⁻¹' FinitePlaceCutoffSet v j := by ext x; simp [FiniteAdelicCutoffSet]
  rw [this]
  exact isClosed_iInter fun v => isClosed_SV.preimage ((SimpleTraceFormula.soft K (j + 1)).continuousLocalComponent v)
theorem isClosed_adelicCutoffSet : IsClosed (AdelicCutoffSet K j) := by
  have e : AdelicCutoffSet K j = ((Set.pi univ fun _ => ArchimedeanCutoffSet ℝ j) ×ˢ (Set.pi univ fun _ => ArchimedeanCutoffSet ℂ j)) ×ˢ FiniteAdelicCutoffSet K j := by
    ext h; simp [AdelicCutoffSet, and_assoc]
  rw [e]
  exact ((isClosed_set_pi fun _ _ => SA_closed).prod (isClosed_set_pi fun _ _ => SA_closed)).prod isClosed_finiteAdelicCutoffSet
theorem sfinite_of_isHaarMeasure {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (m : Measure H) [m.IsHaarMeasure] :
    SFinite m := inferInstance
theorem sigmaFinite_of_isHaarMeasure {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (m : Measure H) [m.IsHaarMeasure] :
    SigmaFinite m := inferInstance
theorem sfinite_smul_of_ne_top {X : Type} [MeasurableSpace X] (m : Measure X) [SFinite m] {c : ℝ≥0∞} (h : c ≠ ⊤) : SFinite (c • m) := by
  lift c to NNReal using h
  exact inferInstanceAs (SFinite (c • m))
instance lgG (n : ℕ) : SimpleTraceFormula.LG (G K n) := { toBorelSpace := inferInstance }
def nuG (μ' : Measure (G K (j + 1))) (μ : Measure (G K j)) : Measure (G K (j + 1)) := (μ (OmG K j)⁻¹)⁻¹ • μ'.restrict (AdelicCutoffSet K j)
theorem measure_OmG_inv_ne_zero_and_ne_top (μ : Measure (G K j)) [μ.IsHaarMeasure] : μ (OmG K j)⁻¹ ≠ 0 ∧ μ (OmG K j)⁻¹ ≠ ⊤ :=
  ⟨(Measure.measure_pos_of_mem_nhds μ (inv_mem_nhds_one _ adelicNhd_mem_nhds_one)).ne', isCompact_adelicNhd.inv.measure_lt_top.ne⟩
theorem em_cont : Continuous (em (K := K) j.le_succ) := by
  have e : ⇑(em (K := K) j.le_succ) = fun h => ((fun w => E (h.1.1 w), fun w => E (h.1.2 w)), E h.2) :=
    funext fun h => Prod.ext (Prod.ext (funext (em_1 h)) (funext (em_2 h))) (em_3 h)
  rw [e]
  refine ((continuous_pi fun w => ?_).prodMk (continuous_pi fun w => ?_)).prodMk ?_
  · exact E_cont.comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))
  · exact E_cont.comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst))
  · exact E_cont.comp continuous_snd
theorem adelic_section_formula (μ' : Measure (G K (j + 1))) [μ'.IsHaarMeasure] (μ : Measure (G K j)) [μ.IsHaarMeasure] : Sec μ' μ (nuG μ' μ) := by
  refine ⟨?_, fun f hf => ?_⟩
  · have : SFinite μ' := sfinite_of_isHaarMeasure μ'
    exact sfinite_smul_of_ne_top _ (ENNReal.inv_ne_top.2 (measure_OmG_inv_ne_zero_and_ne_top μ).1)
  · exact sec_abs μ' μ (em j.le_succ) em_cont isClosed_adelicCutoffSet.measurableSet (measure_OmG_inv_ne_zero_and_ne_top μ).1 (measure_OmG_inv_ne_zero_and_ne_top μ).2 exists_section_adelicCutoffSet f hf
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (UG norm_entry_le_one_of_mem_UG AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (LeadingInclusionMatrix mul_leadingInclusionMatrix_apply leadingInclusionMatrix_mul_apply upperLeftEmbedMatrix_apply emb_val)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA)
open RankinSelbergTheory (G em)
open SimpleTraceFormula (cp)
structure IsRingSize {A : Type} [CommRing A] (n : ℕ) (N : A → ℝ) (κ : ℝ) : Prop where
  nn : ∀ x, 0 ≤ N x
  zero : N 0 = 0
  one : N 1 ≤ 1
  mul : ∀ x y, N (x * y) ≤ N x * N y
  neg : ∀ x, N (-x) = N x
  sum : ∀ (f : Fin n → A) B, (∀ i, N (f i) ≤ B) → N (∑ i, f i) ≤ κ * B
  k1 : 1 ≤ κ
section gen
variable {A : Type} [CommRing A] {j : ℕ} {N : A → ℝ} {κ : ℝ}
theorem mul_le (S : IsRingSize (j + 1) N κ) {X Y : Matrix (Fin (j + 1)) (Fin (j + 1)) A} {B C : ℝ} (hC : 0 ≤ C)
    (a b) (h1 : ∀ c, N (X a c) ≤ B) (h2 : ∀ c, N (Y c b) ≤ C) : N ((X * Y) a b) ≤ κ * (B * C) := by
  rw [Matrix.mul_apply]
  refine S.sum _ _ fun i => (S.mul _ _).trans ?_
  exact mul_le_mul (h1 i) (h2 i) (S.nn _) ((S.nn _).trans (h1 i))
theorem E_row (ω : GL (Fin j) A) (i) : (E ω).val (Fin.last j) i = (1 : Matrix _ _ A) (Fin.last j) i := by
  rw [emb_val, upperLeftEmbedMatrix_apply, dif_neg (by simp)]
theorem E_col (ω : GL (Fin j) A) (i) : (E ω).val i (Fin.last j) = (1 : Matrix _ _ A) i (Fin.last j) := by
  rw [emb_val, upperLeftEmbedMatrix_apply, dif_neg (by simp)]
theorem TT_ent {t : GL (Fin (j + 1)) A} (ht : t ∈ TT A j) (a) (b : Fin j) :
    t.val a b.castSucc = (1 : Matrix _ _ A) a b.castSucc := by
  have := congrFun (congrFun ht a) b
  rw [mul_leadingInclusionMatrix_apply j.le_succ] at this
  refine this.trans ?_
  simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.LeadingInclusionMatrix, one_apply, Fin.ext_iff]
theorem size_entries_and_inverse_le (S : IsRingSize (j + 1) N κ) {B₀ A₁ A₂ : ℝ} (hB : 1 ≤ B₀) (h1 : 1 ≤ A₁) (h2 : 1 ≤ A₂) {ω : GL (Fin j) A}
    {t k x : GL (Fin (j + 1)) A} (ht : t ∈ TT A j)
    (hω : ∀ a b, N (ω.val a b) ≤ B₀) (hω' : ∀ a b, N ((ω⁻¹).val a b) ≤ B₀)
    (hk : ∀ a b, N (k.val a b) ≤ B₀) (hk' : ∀ a b, N ((k⁻¹).val a b) ≤ B₀) (hx : x = E ω * t * k)
    (r1 : ∀ c, N (x.val (Fin.last j) c) ≤ A₁) (r2 : ∀ c, N ((x⁻¹).val c (Fin.last j)) ≤ A₂) :
    (∀ a b, N (x.val a b) ≤ κ ^ 4 * B₀ ^ 4 * (A₁ * A₂)) ∧ ∀ a b, N ((x⁻¹).val a b) ≤ κ ^ 4 * B₀ ^ 4 * (A₁ * A₂) := by
  have k1 := S.k1
  have o1 : ∀ a b, N ((1 : Matrix (Fin (j + 1)) (Fin (j + 1)) A) a b) ≤ 1 := fun a b => by
    rw [one_apply]; split_ifs
    · exact S.one
    · rw [S.zero]; exact zero_le_one
  have t1 : ∀ d, N (t.val (Fin.last j) d) ≤ κ * (A₁ * B₀) := fun d => by
    have e : t.val (Fin.last j) d = (x.val * (k⁻¹).val) (Fin.last j) d := by
      rw [← Units.val_mul, hx, mul_inv_cancel_right, Units.val_mul, Matrix.mul_apply,
        Finset.sum_eq_single (Fin.last j) (fun b _ hb => by rw [E_row, one_apply_ne hb.symm, zero_mul]) (by simp),
        E_row, one_apply_eq, one_mul]
    rw [e]; exact mul_le S (by linarith) _ _ r1 fun c => hk' c d
  have t2 : ∀ a, N ((t⁻¹).val a (Fin.last j)) ≤ κ * (B₀ * A₂) := fun a => by
    have e : (t⁻¹).val a (Fin.last j) = (k.val * (x⁻¹).val) a (Fin.last j) := by
      have : k * x⁻¹ = t⁻¹ * (E ω)⁻¹ := by rw [hx]; group
      rw [← Units.val_mul, this, Units.val_mul, Matrix.mul_apply,
        Finset.sum_eq_single (Fin.last j) (fun b _ hb => by
          rw [← map_inv, E_col, one_apply_ne hb, mul_zero]) (by simp), ← map_inv, E_col, one_apply_eq, mul_one]
    rw [e]; exact mul_le S (by linarith) _ _ (fun c => hk a c) fun c => r2 c
  have hti := (TT A j).inv_mem ht
  have cs : ∀ b : Fin (j + 1), b ≠ Fin.last j → ∃ b' : Fin j, b = b'.castSucc := fun b hb => ⟨b.castPred hb, by simp⟩
  have e0 : ∀ a, (t.val * (t⁻¹).val) a (Fin.last j) =
      (∑ i ∈ Finset.univ.erase (Fin.last j), (1 : Matrix _ _ A) a i * (t⁻¹).val i (Fin.last j)) +
        t.val a (Fin.last j) * (t⁻¹).val (Fin.last j) (Fin.last j) := fun a => by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last j)), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨b', rfl⟩ := cs i (Finset.ne_of_mem_erase hi)
    rw [TT_ent ht]
  have e1 : t.val (Fin.last j) (Fin.last j) * (t⁻¹).val (Fin.last j) (Fin.last j) = 1 := by
    have := e0 (Fin.last j)
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq,
      Finset.sum_eq_zero (fun i hi => by rw [one_apply_ne (Finset.ne_of_mem_erase hi).symm, zero_mul]), zero_add] at this
    exact this.symm
  have e2 : ∀ a, a ≠ Fin.last j → t.val a (Fin.last j) = -(t.val (Fin.last j) (Fin.last j) * (t⁻¹).val a (Fin.last j)) := fun a ha => by
    have := e0 a
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_ne ha,
      Finset.sum_eq_single a (fun i _ hi => by rw [one_apply_ne hi.symm, zero_mul]) (by simp [ha]), one_apply_eq, one_mul] at this
    linear_combination (-(t.val (Fin.last j) (Fin.last j))) * this - t.val a (Fin.last j) * e1
  set T := κ ^ 2 * B₀ ^ 2 * (A₁ * A₂) with hT
  have A12 : 1 ≤ A₁ * A₂ := one_le_mul_of_one_le_of_one_le h1 h2
  have kb : 1 ≤ κ ^ 2 * B₀ ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ k1) (one_le_pow₀ hB)
  have T1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le kb A12
  have p1 : κ * (B₀ * A₂) ≤ T := by
    have : κ * B₀ ≤ κ ^ 2 * B₀ ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ κ) (by linarith : 0 ≤ B₀), one_le_mul_of_one_le_of_one_le k1 hB]
    calc κ * (B₀ * A₂) = (κ * B₀) * A₂ := by ring
      _ ≤ (κ ^ 2 * B₀ ^ 2) * (A₁ * A₂) := mul_le_mul this (by nlinarith) (by linarith) (by linarith)
  have p2 : κ * (A₁ * B₀) ≤ T := by
    have : κ * B₀ ≤ κ ^ 2 * B₀ ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ κ) (by linarith : 0 ≤ B₀), one_le_mul_of_one_le_of_one_le k1 hB]
    calc κ * (A₁ * B₀) = (κ * B₀) * A₁ := by ring
      _ ≤ (κ ^ 2 * B₀ ^ 2) * (A₁ * A₂) := mul_le_mul this (by nlinarith) (by linarith) (by linarith)
  have tB : ∀ a b, N (t.val a b) ≤ T := fun a b => by
    induction b using Fin.lastCases with
    | last =>
      by_cases ha : a = Fin.last j
      · subst ha; exact (t1 _).trans p2
      · rw [e2 a ha, S.neg]
        refine (S.mul _ _).trans ((mul_le_mul (t1 _) (t2 a) (S.nn _) (by positivity)).trans ?_)
        rw [hT]
        have : 0 ≤ κ * κ := by positivity
        nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ κ) (by linarith : 0 ≤ B₀)) (by linarith : 0 ≤ A₁ * A₂)]
    | cast b => rw [TT_ent ht]; exact (o1 _ _).trans T1
  have tB' : ∀ a b, N ((t⁻¹).val a b) ≤ T := fun a b => by
    induction b using Fin.lastCases with
    | last => exact (t2 a).trans p1
    | cast b => rw [TT_ent hti]; exact (o1 _ _).trans T1
  have eE : ∀ (y : GL (Fin j) A), (∀ a b, N (y.val a b) ≤ B₀) → ∀ a b, N ((E y).val a b) ≤ B₀ := fun y hy a b => by
    rw [emb_val, upperLeftEmbedMatrix_apply]; split_ifs
    · exact hy _ _
    · exact (o1 _ _).trans hB
  have fin : ∀ P Q R : Matrix (Fin (j + 1)) (Fin (j + 1)) A, (∀ a b, N (P a b) ≤ B₀) → (∀ a b, N (Q a b) ≤ T) → (∀ a b, N (R a b) ≤ B₀) →
      ∀ a b, N ((P * Q * R) a b) ≤ κ ^ 4 * B₀ ^ 4 * (A₁ * A₂) := fun P Q R hP hQ hR a b => by
    have := mul_le S (by linarith) a b (fun c => mul_le S (by linarith) a c (fun d => hP a d) fun d => hQ d c) fun c => hR c b
    refine this.trans (le_of_eq_of_le (b := κ ^ 2 * B₀ ^ 2 * T) (by ring) ?_)
    rw [hT]; apply le_of_eq; ring
  have fin2 : ∀ P Q R : Matrix (Fin (j + 1)) (Fin (j + 1)) A, (∀ a b, N (P a b) ≤ B₀) → (∀ a b, N (Q a b) ≤ T) → (∀ a b, N (R a b) ≤ B₀) →
      ∀ a b, N ((P * (Q * R)) a b) ≤ κ ^ 4 * B₀ ^ 4 * (A₁ * A₂) := fun P Q R a b c => by
    rw [← Matrix.mul_assoc]; exact fin P Q R a b c
  constructor
  · rw [hx]; simp only [Units.val_mul]
    exact fin _ _ _ (eE ω hω) tB hk
  · have ei : E ω⁻¹ = (E ω)⁻¹ := map_inv _ _
    have : x⁻¹ = k⁻¹ * t⁻¹ * E ω⁻¹ := by rw [hx, ei]; group
    rw [this]; simp only [Units.val_mul]
    exact fin _ _ _ hk' tB' (eE ω⁻¹ hω')
end gen
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (UG norm_entry_le_one_of_mem_UG AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open RankinSelbergTheory (G em)
open SimpleTraceFormula (cp)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
theorem den (x : FiniteAdeles₄ K) : ∃ ℓ : ℕ, 0 < ℓ ∧ (ℓ : FiniteAdeles₄ K) * x ∈ IntegralFiniteAdeles₃ K := by
  obtain ⟨d, d0, hd⟩ := SymplecticTransfer.IteratedFiniteDifferences.exists_den (fun v => ev v x) (AutomorphicRepresentationsGL.ev_int x)
  have I0 : Ideal.span {d} ≠ ⊥ := by simpa using d0
  have N0 : Ideal.absNorm (Ideal.span {d}) ≠ 0 := fun h => I0 (Ideal.absNorm_eq_zero_iff.1 h)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {d}))
  refine ⟨_, Nat.pos_of_ne_zero N0, AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun v => ?_⟩
  have e : ((Ideal.absNorm (Ideal.span {d}) : ℕ) : Fv K v) = toV v (c : K) * toV v (d : K) := by
    have := congrArg (fun z : 𝓞 K => toV v (z : K)) hc
    simp only [map_natCast, map_mul] at this
    simpa using this.symm
  rw [map_mul, map_natCast, e, mul_assoc, norm_mul]
  exact mul_le_one₀ (SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) c) (norm_nonneg _) (hd v)
theorem sz_rc (𝕜 : Type) [RCLike 𝕜] (j : ℕ) : IsRingSize (j + 1) (fun x : 𝕜 => ‖x‖) ((j : ℝ) + 1) where
  nn := norm_nonneg
  zero := norm_zero
  one := by simp
  mul := norm_mul_le
  neg := norm_neg
  sum f B h := (norm_sum_le _ _).trans (by simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun i _ => h i)
  k1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
theorem sz_v (v : Pl K) (j : ℕ) : IsRingSize (j + 1) (fun x : Fv K v => ‖x‖) 1 where
  nn := norm_nonneg
  zero := norm_zero
  one := by simp
  mul := norm_mul_le
  neg := norm_neg
  sum f B h := by
    rw [one_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h 0)) fun i _ => h i
  k1 := le_rfl
theorem norm_entries_le_of_mem_cutoff {𝕜 : Type} [RCLike 𝕜] {x : GL (Fin (j + 1)) 𝕜} (hx : x ∈ ArchimedeanCutoffSet 𝕜 j) {Y : ℝ} (hY : 1 ≤ Y)
    (h1 : ∀ c, ‖x.val (Fin.last j) c‖ ≤ Y) (h2 : ∀ c, ‖(x⁻¹).val c (Fin.last j)‖ ≤ Y) :
    (∀ a b, ‖x.val a b‖ ≤ ((j : ℝ) + 1) ^ 4 * 2 ^ 4 * (Y * Y)) ∧ ∀ a b, ‖(x⁻¹).val a b‖ ≤ ((j : ℝ) + 1) ^ 4 * 2 ^ 4 * (Y * Y) := by
  obtain ⟨ω, hω, t, ht, k, hk, e⟩ := hx
  exact size_entries_and_inverse_le (sz_rc 𝕜 j) one_le_two hY hY ht (fun a b => (norm_entry_le_two_of_mem_Om hω a b).1) (fun a b => (norm_entry_le_two_of_mem_Om hω a b).2)
    (fun a b => (norm_entry_le_one_of_mem_UG hk a b).trans one_le_two) (fun a b => (norm_entry_le_one_of_mem_UG ((UG 𝕜 _).inv_mem hk) a b).trans one_le_two) e h1 h2
def hS {n : ℕ} (s : G K n) : ℝ := 1 + ‖fun i j : Fin n => ((jG s).val i j).1‖ + ‖fun i j : Fin n => ((jG s⁻¹).val i j).1‖
theorem ent_le {n : ℕ} {M : Fin n → Fin n → ArchimedeanCompletionProduct K} {B : ℝ} (hB : 0 ≤ B) (h : ∀ a b, ‖M a b‖ ≤ B) : ‖M‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun a => (pi_norm_le_iff_of_nonneg hB).2 fun b => h a b
theorem rk_le {x : ArchimedeanCompletionProduct K} {B : ℝ} (hB : 0 ≤ B) (h1 : ∀ w, ‖x.1 w‖ ≤ B) (h2 : ∀ w, ‖x.2 w‖ ≤ B) : ‖x‖ ≤ B :=
  max_le ((pi_norm_le_iff_of_nonneg hB).2 h1) ((pi_norm_le_iff_of_nonneg hB).2 h2)
theorem rk_1 (x : ArchimedeanCompletionProduct K) (w) : ‖x.1 w‖ ≤ ‖x‖ := (norm_le_pi_norm x.1 w).trans (norm_fst_le x)
theorem rk_2 (x : ArchimedeanCompletionProduct K) (w) : ‖x.2 w‖ ≤ ‖x‖ := (norm_le_pi_norm x.2 w).trans (norm_snd_le x)
theorem height_le_of_last_row_col {s : G K (j + 1)} (hs : s ∈ AdelicCutoffSet K j) {Y : ℝ} (hY : 1 ≤ Y)
    (h1 : ∀ c, ‖((jG s).val (Fin.last j) c).1‖ ≤ Y) (h2 : ∀ c, ‖((jG s⁻¹).val c (Fin.last j)).1‖ ≤ Y) :
    hS s ≤ (1 + 2 * (((j : ℝ) + 1) ^ 4 * 2 ^ 4)) * (Y * Y) := by
  set C := ((j : ℝ) + 1) ^ 4 * 2 ^ 4 * (Y * Y) with hC
  have C0 : 0 ≤ C := by positivity
  have r1 := fun w => norm_entries_le_of_mem_cutoff (hs.1 w) hY (fun c => (rk_1 _ w).trans (h1 c)) (fun c => (rk_1 _ w).trans (h2 c))
  have r2 := fun w => norm_entries_le_of_mem_cutoff (hs.2.1 w) hY (fun c => (rk_2 _ w).trans (h1 c)) (fun c => (rk_2 _ w).trans (h2 c))
  have e1 : ‖fun i j : Fin (j + 1) => ((jG s).val i j).1‖ ≤ C :=
    ent_le C0 fun a b => rk_le C0 (fun w => (r1 w).1 a b) (fun w => (r2 w).1 a b)
  have e2 : ‖fun i j : Fin (j + 1) => ((jG s⁻¹).val i j).1‖ ≤ C :=
    ent_le C0 fun a b => rk_le C0 (fun w => (r1 w).2 a b) (fun w => (r2 w).2 a b)
  have y1 : 1 ≤ Y * Y := one_le_mul_of_one_le_of_one_le hY hY
  calc hS s ≤ Y * Y + C + C := by unfold hS; linarith
    _ = _ := by rw [hC]; ring
theorem sq_mul_entries_mem_integral {s : RankinSelbergTheory.GF K (j + 1)} (hs : s ∈ FiniteAdelicCutoffSet K j) {ℓ : ℕ} (h0 : 0 < ℓ) (h1 : ∀ c, (ℓ : FiniteAdeles₄ K) * s.val (Fin.last j) c ∈ IntegralFiniteAdeles₃ K)
    (h2 : ∀ c, (ℓ : FiniteAdeles₄ K) * (s⁻¹).val c (Fin.last j) ∈ IntegralFiniteAdeles₃ K) :
    ∀ a b, ((ℓ : FiniteAdeles₄ K) * (ℓ : FiniteAdeles₄ K)) * s.val a b ∈ IntegralFiniteAdeles₃ K ∧ ((ℓ : FiniteAdeles₄ K) * (ℓ : FiniteAdeles₄ K)) * (s⁻¹).val a b ∈ IntegralFiniteAdeles₃ K := by
  have key : ∀ v a b, ‖ev v (((ℓ : FiniteAdeles₄ K) * (ℓ : FiniteAdeles₄ K)) * s.val a b)‖ ≤ 1 ∧ ‖ev v (((ℓ : FiniteAdeles₄ K) * (ℓ : FiniteAdeles₄ K)) * (s⁻¹).val a b)‖ ≤ 1 := fun v a b => by
    obtain ⟨ω, hω, t, ht, k, hk, e⟩ := hs v
    have l0 : 0 < ‖(ℓ : Fv K v)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 h0.ne')
    have l1 : ‖(ℓ : Fv K v)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one (Fv K v) ℓ
    have A1 : 1 ≤ ‖(ℓ : Fv K v)‖⁻¹ := (one_le_inv₀ l0).2 l1
    have r : ∀ x : FiniteAdeles₄ K, (ℓ : FiniteAdeles₄ K) * x ∈ IntegralFiniteAdeles₃ K → ‖ev v x‖ ≤ ‖(ℓ : Fv K v)‖⁻¹ := fun x hx => by
      have := AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 hx v
      rw [map_mul, map_natCast, norm_mul] at this
      rw [← one_div, le_div_iff₀' l0]; exact this
    have := size_entries_and_inverse_le (sz_v v j) le_rfl A1 A1 ht (fun a b => (SymplecticTransfer.mem_integralGLSubgroup.1 hω).1 a b) (fun a b => (SymplecticTransfer.mem_integralGLSubgroup.1 hω).2 a b)
      (fun a b => (SymplecticTransfer.mem_integralGLSubgroup.1 hk).1 a b) (fun a b => (SymplecticTransfer.mem_integralGLSubgroup.1 hk).2 a b) e
      (fun c => r _ (h1 c)) (fun c => by
        have := r _ (h2 c)
        rwa [show ev v ((s⁻¹).val c (Fin.last j)) = ((cp v s)⁻¹).val c (Fin.last j) by rw [← map_inv]; rfl] at this)
    have f : ∀ y : Fv K v, ‖y‖ ≤ 1 ^ 4 * 1 ^ 4 * (‖(ℓ : Fv K v)‖⁻¹ * ‖(ℓ : Fv K v)‖⁻¹) → ‖(ℓ : Fv K v) * ℓ * y‖ ≤ 1 := fun y hy => by
      rw [norm_mul, norm_mul]
      simp only [one_pow, one_mul] at hy
      calc ‖(ℓ : Fv K v)‖ * ‖(ℓ : Fv K v)‖ * ‖y‖ ≤ ‖(ℓ : Fv K v)‖ * ‖(ℓ : Fv K v)‖ * (‖(ℓ : Fv K v)‖⁻¹ * ‖(ℓ : Fv K v)‖⁻¹) := by gcongr
        _ = 1 := by field_simp
    constructor
    · rw [map_mul, map_mul, map_natCast]; exact f _ (this.1 a b)
    · rw [map_mul, map_mul, map_natCast]
      have e2 := this.2 a b
      rw [← map_inv] at e2
      exact f _ e2
  exact fun a b => ⟨AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun v => (key v a b).1, AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun v => (key v a b).2⟩
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
