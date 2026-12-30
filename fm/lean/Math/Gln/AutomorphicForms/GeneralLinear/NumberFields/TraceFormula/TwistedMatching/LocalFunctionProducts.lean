import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.AdeleComponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.TestFunctionLemmas

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)

section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
def LC (F : A → ℂ) : Prop := IsLocallyConstant F ∧ ∃ L, IsCompact L ∧ Function.support F ⊆ L
structure IsLocalSubgroupCharacter (B : Subgroup A) (c : A → ℂ) : Prop where
  lc : LC c
  mem : ∀ y, c y ≠ 0 → y ∈ B
  mul : ∀ κ ∈ B, ‖c κ‖ = 1 ∧ ∀ y, c (κ * y) = c κ * c y ∧ c (y * κ) = c κ * c y
theorem LC.nhd {F : A → ℂ} (h : LC F) : ∀ᶠ κ in 𝓝 1, ∀ y, F (κ * y) = F y ∧ F (y * κ) = F y := by
  obtain ⟨h, L, hL, s⟩ := h
  have o : ∀ p : A × A → A, Continuous p → (∀ y, p (1, y) = y) → ∀ᶠ κ in 𝓝 1, ∀ y ∈ L, F (p (κ, y)) = F y := fun p c e =>
    hL.eventually_forall_of_forall_eventually fun y _ => by
      filter_upwards [(h.comp_continuous c).eventually_eq (1, y), (h.comp_continuous continuous_snd).eventually_eq ((1 : A), y)] with z a b
      exact a.trans ((congrArg F (e y)).trans b.symm)
  have z : ∀ x y, (y ∈ L → F x = F y) → (x ∈ L → F y = F x) → F x = F y := fun x y a b => by_contra fun n =>
    n ((of_not_not fun h => n (b (s h)).symm).trans (of_not_not fun h => n (a (s h)) : F y = 0).symm)
  filter_upwards [o (fun z => z.1 * z.2) (by fun_prop) (by simp), o (fun z => z.2 * z.1) (by fun_prop) (by simp), o (fun z => z.1⁻¹ * z.2) (by fun_prop) (by simp),
    o (fun z => z.2 * z.1⁻¹) (by fun_prop) (by simp)] with κ a b c d y
  exact ⟨z _ _ (a y) fun h => by simpa using c _ h, z _ _ (b y) fun h => by simpa using d _ h⟩
theorem lc_ind [T2Space A] {Ω : Set A} (c : IsCompact Ω) (o : IsOpen Ω) : LC (ind Ω) := ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  by_cases h : x ∈ Ω
  · filter_upwards [o.mem_nhds h] with y hy; simp [ind, h, hy]
  · filter_upwards [c.isClosed.isOpen_compl.mem_nhds h] with y (hy : y ∉ Ω); simp [ind, h, hy], Ω, c, Set.support_indicator_subset⟩
theorem ind_mul {B : Subgroup A} {κ} (h : κ ∈ B) (y) : ind B (κ * y) = ind B y ∧ ind B (y * κ) = ind B y := by
  simp [ind, Set.indicator_apply, mul_mem_cancel_left h, mul_mem_cancel_right h]
theorem ind_one {B : Subgroup A} {κ} (h : κ ∈ B) : ind B κ = 1 := by simp [ind, h]
theorem localChar_ind [T2Space A] {B : Subgroup A} (c : IsCompact (B : Set A)) (o : IsOpen (B : Set A)) : IsLocalSubgroupCharacter B (ind B) :=
  ⟨lc_ind c o, fun _ h => Set.support_indicator_subset h, fun κ h => by simpa [ind_one h] using ind_mul h⟩
theorem IsLocalSubgroupCharacter.one {B : Subgroup A} {c} (h : IsLocalSubgroupCharacter B c) : c 1 = 1 :=
  mul_left_cancel₀ (norm_ne_zero_iff.1 ((h.mul 1 B.one_mem).1.trans_ne one_ne_zero)) (by simpa using ((h.mul 1 B.one_mem).2 1).1.symm)
end

variable {E : Type} [Field E] [NumberField E] {m : ℕ} {ι : Type} {A : ι → Type} [∀ v, Group (A v)] [∀ v, TopologicalSpace (A v)] [∀ v, IsTopologicalGroup (A v)]
  (π : ∀ v, G E m →* A v) (O : ∀ v, Subgroup (A v))
structure Sys : Prop where
  cont : ∀ v, Continuous (π v)
  inf : ∀ v x, π v (jE x) = 1
  ae : ∀ x, ∀ᶠ v in cofinite, π v x ∈ O v
  ko : ∀ x, (∀ w, gv w x ∈ KO w m) → ∀ v, π v x ∈ O v
  cpt : ∀ L : ∀ v, Set (A v), (∀ v, ∃ L', IsCompact L' ∧ L v ⊆ L') → (∀ᶠ v in cofinite, L v ⊆ O v) → ∃ L', IsCompact L' ∧ ∀ y, glInfiniteComponent y = 1 → (∀ v, π v y ∈ L v) → y ∈ L'
def pr (F : ∀ v, A v → ℂ) (y : G E m) : ℂ := ∏ᶠ v, F v (π v y)
variable {π O} (S : Sys π O) {F c : ∀ v, A v → ℂ} (hF : ∀ᶠ v in cofinite, F v = ind ↑(O v)) (hc : ∀ᶠ v in cofinite, c v = ind ↑(O v))
include S hF
theorem Sys.fin (y) : Function.HasFiniteMulSupport fun v => F v (π v y) := ((S.ae y).and hF).mono fun v h => by simp only [h.2, ind_one h.1]
theorem Sys.ne {y} (h : pr π F y ≠ 0) (v) : F v (π v y) ≠ 0 := fun e => h (finprod_eq_zero _ v e (S.fin hF y))
theorem Sys.fn (h : ∀ v, LC (F v)) : Fn (pr π F) := by
  refine ⟨fun y g _ => by simp [pr, S.inf], ?_, ?_⟩
  · obtain ⟨ε, M, hε, hM, e⟩ := (adelicAnalysis_aux_three_holds E m).nhd' _ ((eventually_all_finite hF).2 fun v _ => ((S.cont v).tendsto' 1 1 (map_one _)).eventually (h v).nhd)
    have : ∀ κ, Near Set.univ 0 M κ → ∀ v y, F v (π v κ * y) = F v y ∧ F v (y * π v κ) = F v y := fun κ hκ v y => by
      by_cases hv : F v = ind ↑(O v)
      · exact hv ▸ ind_mul (S.ko κ (fun w => (hκ.2.2 w).1) v) y
      · exact e κ ⟨hκ.1.trans hε.le, hκ.2⟩ v hv y
    exact ⟨M, hM, fun κ hκ y => by simp only [pr, map_mul, (this κ hκ _ _).1, (this κ hκ _ _).2, and_self]⟩
  · exact (S.cpt (fun v => Function.support (F v)) (fun v => (h v).2) (hF.mono fun v h => h ▸ Set.support_indicator_subset)).imp fun L h =>
      ⟨h.1, fun y a b => h.2 y a (S.ne hF b)⟩
include hc
theorem Sys.mul {x κ y} (h : ∀ v, F v (π v x) = c v (π v κ) * F v (π v y)) : pr π F x = pr π c κ * pr π F y :=
  (finprod_congr h).trans (finprod_mul_distrib (S.fin hc κ) (S.fin hF y))
omit hF
theorem Sys.chr {B : ∀ v, Subgroup (A v)} (h : ∀ v, IsLocalSubgroupCharacter (B v) (c v)) : Chr (⨅ v, (B v).comap (π v)) (pr π c) :=
  ⟨S.fn hc fun v => (h v).lc, fun _ hy => Subgroup.mem_iInf.2 fun v => (h v).mem _ (S.ne hc hy v), fun κ hκ =>
    have e := fun v => (h v).mul _ (Subgroup.mem_iInf.1 hκ v)
    ⟨finprod_induction (‖·‖ = 1) norm_one (fun _ _ a b => by rw [norm_mul, a, b, one_mul]) fun v => (e v).1, fun y =>
      ⟨S.mul hc hc fun v => by rw [map_mul, ((e v).2 _).1], S.mul hc hc fun v => by rw [map_mul, ((e v).2 _).2]⟩⟩⟩
omit S hc

theorem ex_at (T : Set (Pl E)) (y : G E m) : ∃ x : G E m, glInfiniteComponent x = 1 ∧ ∀ v, gv v x = if v ∈ T then gv v y else 1 :=
  (adelicAnalysis_aux_three_holds E m).ex 1 _ (((adelicAnalysis_aux_three_holds E m).ae y).mono fun v h => by split_ifs; exacts [h, one_mem _])

theorem isSystem_localComponent : Sys (fun v : Pl E => gv (n := m) v) fun v => KO v m := by
  have := s_Ra_adelesLocallyCompact E
  have C := adelicAnalysis_aux_three_holds E m
  refine ⟨C.cont.2.2, fun v x => (C.jE x).2 v, C.ae, fun _ h => h, fun L c h => ?_⟩
  choose L' c s using c
  obtain ⟨P, hP, e⟩ := compact_at L' (eventually_cofinite.1 h).toFinset fun v _ => c v
  refine ⟨_, hP.mul ((reduction_theory_aux_two E m).cpt 1), fun y a b => ?_⟩
  obtain ⟨x, i, f⟩ := ex_at (eventually_cofinite.1 h).toFinset y
  refine ⟨x, e x i (fun v hv => (f v).trans (ite_eq_right hv)) fun v hv => by rw [f, ite_eq_left (by exact hv)]; exact s v (b v), x⁻¹ * y, fun p q => ?_, by simp⟩
  have i' : glInfiniteComponent (x⁻¹ * y) = 1 := by simp [i, a]
  have o : ‖(1 : Matrix (Fin m) (Fin m) (EE E)) p q‖ ≤ 1 := by
    rw [one_apply]; split_ifs; exacts [Proofs₂.ConvolutionKernelExistence.one_le, by simp]
  have ko := fun v => (C.ko v (gv v (x⁻¹ * y))).1 (by
    rw [map_mul, map_inv, f]; split_ifs with hv
    exacts [by simp, by rw [inv_one, one_mul]; exact (show L v ⊆ KO v m by simpa using hv) (b v)]) p q
  exact ⟨⟨(congrArg (fun g => ‖g.val p q‖) i').trans_le o, fun v => (ko v).1⟩, (congrArg (fun g => ‖g.inv p q‖) i').trans_le o, fun v => (ko v).2⟩

theorem isSystem_projectionToCompletionsAbove (k : Type) [Field k] [NumberField k] [Algebra k E] : Sys (fun v : Pl k => mp (m := m) (ProjectionToCompletionsAbove (K := E) v)) fun v => IntegralGLAbove E v m :=
  ⟨mPv_cont, projectionToCompletionsAbove_archEmbedding, mPv_ae, fun _ h _ => mem_integralGLAbove_iff_component.2 fun w => h w.1, fun L c h =>
    (isSystem_localComponent.cpt (fun w => cw (ovr k w) '' L _) (fun w => let ⟨_, a, b⟩ := c (w.under _); ⟨_, a.image (continuous_componentAbove (ovr k w)), Set.image_mono b⟩)
      ((eventually_cofinite_under₇ h).mono fun w h _ ⟨_, a, b⟩ => b ▸ mem_integralGLAbove_iff_component.1 (h a) (ovr k w))).imp fun _ h => ⟨h.1, fun y a b => h.2 y a fun _ => ⟨_, b _, rfl⟩⟩⟩

theorem ae_unit (M : (Ad E)ˣ) : ∀ᶠ v in cofinite, ∀ x ∈ KO v m, x ∈ KO v m ∧ ∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv v M.val‖ :=
  ((adelic_analysis_basis_statement E).ae (M⁻¹).val).mono fun v h x ko => ⟨ko, fun a b => (((congrArg _ (sub_eq_add_neg ..)).trans_le (IsUltrametricDist.norm_add_le_max ..)).trans
    (max_le (((adelicAnalysis_aux_three_holds E m).ko v _).1 ko a b).1 (by rw [norm_neg, one_apply]; split_ifs <;> simp))).trans (by
      simpa only [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one, mul_one] using mul_le_mul_of_nonneg_left h (norm_nonneg (pv v M.val)))⟩

theorem type_all {φ : G E m → ℂ} (hφ : IsBoundedInvariantOfLevel φ) {B : ∀ v : Pl E, Subgroup (AdicGeneralLinear v m)} {c : ∀ v, AdicGeneralLinear v m → ℂ} (hc : ∀ᶠ v in cofinite, B v = KO v m ∧ c v = ind ↑(KO v m))
    (h : ∀ v, ∀ x ∈ B v, ∀ g, φ (g * finitePlaceEmbedding v x) = c v x * φ g) {κ} (hκ : ∀ v, gv v κ ∈ B v) (i : glInfiniteComponent κ = 1) (g) : φ (g * κ) = pr (fun v => gv v) c κ * φ g := by
  have := s_Ra_adelesLocallyCompact E
  obtain ⟨-, -, -, -, M, -, lv⟩ := hφ
  have u := hc.and (ae_unit (m := m) M)
  obtain ⟨T, hT⟩ := (eventually_cofinite.1 u).exists_finset
  replace hT := fun v hv => of_not_not (mt (hT v).2 hv)
  obtain ⟨x, xi, f⟩ := ex_at T κ
  rw [← mul_inv_cancel_left x κ, ← mul_assoc g, lv _ _ ⟨by simp [xi, i], fun v h => (h trivial).elim, fun v => ?_⟩, mul_inv_cancel_left,
    type_at (fun v => B v) c φ T (fun v _ => h v) x xi (fun v hv => (f v).trans (ite_eq_right hv)) fun v hv => by rw [f, ite_eq_left (by exact hv)]; exact hκ v,
    pr, finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => by_contra fun n => hv (by rw [(hT v n).1.2, ind_one ((hT v n).1.1 ▸ hκ v)])]
  · exact congrArg (· * _) (Finset.prod_congr rfl fun v hv => by rw [f, ite_eq_left (by exact hv)])
  rw [map_mul, map_inv, f]
  split_ifs with hv
  · simp
  rw [inv_one, one_mul]
  exact (hT v hv).2 _ ((hT v hv).1.1 ▸ hκ v)

end GeneralLinearForms.TwistedTrace
