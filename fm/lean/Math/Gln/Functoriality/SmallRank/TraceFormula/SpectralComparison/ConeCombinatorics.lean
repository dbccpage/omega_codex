import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralLemmas
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
def chS {n : ℕ} (M : Multiset (Fin n → ℂ)) (a : Fin n → ℤ) : ℂ := (M.map fun α => ∏ i, α i ^ a i).sum
theorem characterSum_eq_sum_count {n : ℕ} (M : Multiset (Fin n → ℂ)) (a : Fin n → ℤ) (t : Finset (Fin n → ℂ)) (h : ∀ α ∈ M, α ∈ t) :
    chS M a = ∑ α ∈ t, (M.count α : ℂ) * ∏ i, α i ^ a i := by
  rw [chS, Finset.sum_multiset_map_count]
  refine (Finset.sum_subset (fun α x => h α (Multiset.mem_toFinset.1 x)) fun α _ x => ?_).trans ?_
  · rw [Multiset.count_eq_zero.2 (fun y => x (Multiset.mem_toFinset.2 y)), zero_smul]
  · simp
theorem sum_prod_count_eq_zero_of_cone {E I : Type} [Fintype E] {n : ℕ} (s : Finset I) (c : I → ℂ) (M : I → E → Multiset (Fin n → ℂ))
    (h0 : ∀ i ∈ s, ∀ u, ∀ α ∈ M i u, ∀ k, α k ≠ 0)
    (h : ∀ a : E → Fin n → ℤ, (∀ u, StrictAnti (a u)) → ∑ i ∈ s, c i * ∏ u, chS (M i u) (a u) = 0) (β : E → Fin n → ℂ) :
    ∑ i ∈ s, c i * ∏ u, ((M i u).count (β u) : ℂ) = 0 := by
  let t : E → Finset (Fin n → ℂ) := fun u => s.biUnion fun i => (M i u).toFinset
  have ht : ∀ i ∈ s, ∀ u, ∀ α ∈ M i u, α ∈ t u := fun i hi u α x =>
    Finset.mem_biUnion.2 ⟨i, hi, Multiset.mem_toFinset.2 x⟩
  by_cases hb : β ∈ Fintype.piFinset t
  · refine cone E n (Fintype.piFinset t) (fun β => ∑ i ∈ s, c i * ∏ u, ((M i u).count (β u) : ℂ)) (fun α x u k => ?_)
      (fun a ha => ?_) β hb
    · obtain ⟨i, hi, y⟩ := Finset.mem_biUnion.1 (Fintype.mem_piFinset.1 x u)
      exact h0 i hi u _ (Multiset.mem_toFinset.1 y) k
    · rw [← h a ha]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.prod_congr rfl fun u _ => characterSum_eq_sum_count _ (a u) (t u) (ht i hi u), Finset.prod_univ_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.prod_mul_distrib, mul_assoc]
  · obtain ⟨u, hu⟩ := not_forall.1 (fun x => hb (Fintype.mem_piFinset.2 x))
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ u), mul_zero]
    rw [Multiset.count_eq_zero.2 fun x => hu (ht i hi u _ x), Nat.cast_zero]
theorem cone2 {N I I' : Type} (E : Finset N) {n : ℕ} (s : Finset I) (c : I → ℂ) (M : I → N → Multiset (Fin n → ℂ))
    (s' : Finset I') (c' : I' → ℂ) (M' : I' → N → Multiset (Fin n → ℂ))
    (h0 : ∀ i ∈ s, ∀ u, ∀ α ∈ M i u, ∀ k, α k ≠ 0) (h0' : ∀ i ∈ s', ∀ u, ∀ α ∈ M' i u, ∀ k, α k ≠ 0)
    (h : ∀ a : N → Fin n → ℤ, (∀ u, StrictAnti (a u)) →
      ∑ i ∈ s, c i * ∏ u ∈ E, chS (M i u) (a u) = ∑ i ∈ s', c' i * ∏ u ∈ E, chS (M' i u) (a u)) (β : N → Fin n → ℂ) :
    ∑ i ∈ s, c i * ∏ u ∈ E, ((M i u).count (β u) : ℂ) = ∑ i ∈ s', c' i * ∏ u ∈ E, ((M' i u).count (β u) : ℂ) := by
  have := sum_prod_count_eq_zero_of_cone (E := E) (s.disjSum s') (Sum.elim c fun i => - c' i) (fun i u => Sum.elim M M' i u.1) ?_ ?_ fun u => β u.1
  · simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at this
    simp only [← Finset.prod_coe_sort E]
    exact add_neg_eq_zero.1 this
  · rintro (i | i) hi u
    · exact h0 i (by simpa using hi) u
    · exact h0' i (by simpa using hi) u
  · intro a ha
    have := h (fun u => if x : u ∈ E then a ⟨u, x⟩ else fun i => - (i.1 : ℤ)) fun u => by
      by_cases x : u ∈ E
      · simpa [x] using ha ⟨u, x⟩
      · simp only [x, dite_false]; intro i j y; have : i.1 < j.1 := y; simp only; omega
    simp only [← Finset.prod_coe_sort E, Finset.coe_mem, dite_true, Subtype.coe_eta] at this
    simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
    rw [this, add_neg_cancel]
theorem tr_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} {c}
    (h : HasTr T c) (a : ℂ) : HasTr (a • T) (a * c) := by
  have := (traceCalculus_holds E).2.1 T T c c (a - 1) h h
  rwa [sub_smul, one_smul, sub_add_cancel, sub_mul, one_mul, sub_add_cancel] at this
section gen
variable {G : Type} [Group G] {ρ ρ' : Rp G} {U V : Subgroup G}
theorem fix_iso (e : IsIsomorphicRep ρ ρ') (h : Fixes ρ U) : Fixes ρ' U := by
  obtain ⟨e, he⟩ := e
  obtain ⟨y, y0, hy⟩ := h
  exact ⟨e y, by simpa using y0, fun k hk => by rw [← he, hy k hk]⟩
theorem fix_le (e : V ≤ U) (h : Fixes ρ U) : Fixes ρ V := h.imp fun y x => ⟨x.1, fun k hk => x.2 k (e hk)⟩
theorem doubleCosetIndicator_biInvariant (t : G) : BiInv U (doubleCosetIndicator₄ U t) := fun k hk x => by
  constructor <;> refine if_congr ⟨fun ⟨a, ha, b, hb, e⟩ => ?_, fun ⟨a, ha, b, hb, e⟩ => ?_⟩ rfl rfl
  · exact ⟨k⁻¹ * a, U.mul_mem (U.inv_mem hk) ha, b, hb, by rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e]; simp⟩
  · exact ⟨k * a, U.mul_mem hk ha, b, hb, by rw [e]; simp [mul_assoc]⟩
  · exact ⟨a, ha, b * k⁻¹, U.mul_mem hb (U.inv_mem hk), by rw [← mul_assoc, ← e]; simp⟩
  · exact ⟨a, ha, b * k, U.mul_mem hb hk, by rw [e]; simp [mul_assoc]⟩
variable [TopologicalSpace G] [MeasurableSpace G] [LG G]
theorem doubleCoset_locConstCompact (h : IsCompactOpenSubgroup₄ U) (t : G) : IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ U t) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, ?_⟩
  · have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ U :=
      (continuous_const_mul x⁻¹).continuousAt.eventually_mem (h.1.mem_nhds (by simp))
    filter_upwards [this] with y hy
    rw [← (doubleCosetIndicator_biInvariant t _ hy x).2]; simp
  · refine HasCompactSupport.intro ((h.2.prod h.2).image
      (f := fun p : G × G => p.1 * t * p.2) (by fun_prop)) fun x hx => if_neg fun ⟨a, ha, b, hb, e⟩ => hx ⟨(a, b), ⟨ha, hb⟩, e.symm⟩
theorem op_zero (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (μ : Measure G) [IsTwoSidedHaarMeasure μ] (g : ρ.Good) {f} (l : IsLocallyConstantCompactSupport₂ f) (b : BiInv U f) (h : ¬ Fixes ρ U) :
    opR μ ρ f = 0 := by
  ext y
  by_contra n
  refine h ⟨_, n, fun k hk => ?_⟩
  have := (((operatorDatum G μ lg).2 ρ g.1).2.2.2.1 f k l).1
  rw [show (fun x => f (k⁻¹ * x)) = f from funext fun x => (b _ (U.inv_mem hk) x).1] at this
  exact (congrArg (· y) this).symm
end gen
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ} (s : L2Setting K n c)
theorem trc (hn : 0 < n) (hc : 0 < c) {φ} (h : Adm (AdelicUnipotentRadicals K n) s.hD φ) (I : s.π.E →L[ℂ] s.π.E) :
    ∃ t, HasTr (I * s.R φ) t :=
  ((traceCalculus_holds _).2.2.1 _ I _ (JacquetLanglandsIdentity.untwisted_trace_formula s.hD (((soft K n).fd hn c hc s.μ inferInstance).2 _ s.hD) ((soft K n).disc hn c hc) h)).imp
    fun _ x => x.1
theorem term (hS : ProductOperatorOnCuspForm) (hn : 0 < n) (hc : 0 < c) {ι N 𝒦 : Type} [Fintype ι] [Fintype N] (w : ι ⊕ N → Pl K)
    (hw : Function.Injective w) {A} (hA : TensorTestFunction.T4 (mI K n) A) (E : Finset N)
    (F : 𝒦 → (∀ u : N, GLv (Fin n) (w (.inr u)) → ℂ) → ∀ i, GLv (Fin n) (w i) → ℂ) (F1 : ∀ κ φ u, F κ φ (.inr u) = φ u)
    (F2 : ∀ κ φ φ' i, F κ φ (.inl i) = F κ φ' (.inl i)) (φ₀) (F3 : ∀ κ i, IsLocallyConstantCompactSupport₂ (F κ φ₀ (.inl i))) (κ₀ : 𝒦)
    (F4 : ∃ i, CuspLoc (F κ₀ φ₀ (.inl i))) (I : s.π.E →L[ℂ] s.π.E)
    (hI : ∀ u ∈ E, ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv (AutomorphicRepresentationsGL.Iw _ n) h → Commute I (s.Ov (w (.inr u)) h))
    {τ : Cusp K (Fin n)} (hτ : Triv c τ) (sc : 𝒦 → ι → ℂ) (hsc : ∀ κ i, opR (mv n _) (τ.loc _) (F κ φ₀ (.inl i)) =
      sc κ i • opR (mv n _) (τ.loc _) (F κ₀ φ₀ (.inl i))) :
    ∃ a : ℂ, ∀ κ φ, (∀ u, IsLocallyConstantCompactSupport₂ (φ u)) → (∀ u ∉ E, φ u = φ₀ u) → (∀ u ∈ E, BiInv (AutomorphicRepresentationsGL.Iw _ n) (φ u)) →
      HasTr (s.p τ * (I * s.R (ProductTestFunction₃ w A (F κ φ))) * s.p τ)
        ((∏ i, sc κ i) * (a * ∏ u ∈ E, trR (mv n _) (τ.loc (w (.inr u))) (φ u))) := by
  obtain ⟨S1, S2⟩ := hS K n c s hn hc _ w A hw hA
  obtain ⟨-, S3, S4⟩ := S2 τ hτ
  have nm : ∀ i, Sum.inl i ∉ E.map (Function.Embedding.inr (α := ι)) := fun i => by simp
  obtain ⟨a, ha⟩ := S4 (E.map Function.Embedding.inr) (fun i => AutomorphicRepresentationsGL.Iw _ n) I (F κ₀ φ₀) (fun i hi => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hi
      have := iwahoriBruhat K (w (.inr u)) n (SymplecticTransfer.unif _) (SymplecticTransfer.norm_unif _)
      exact ⟨⟨this.1, this.2.1⟩, hI u hu⟩) fun f l e =>
    trc s hn hc (S1 f l (F4.elim fun i x => ⟨.inl i, by rwa [e _ (nm i)]⟩)) I
  refine ⟨a, fun κ φ l e b => ?_⟩
  have L : ∀ κ i, IsLocallyConstantCompactSupport₂ (F κ φ i) := by
    rintro κ (i | u)
    · rw [F2 κ φ φ₀]; exact F3 κ i
    · rw [F1]; exact l u
  have h1 := ha (F κ₀ φ) (L κ₀) (by
    rintro (i | u) hi
    · exact F2 _ _ _ i
    · rw [F1, F1, e u fun x => hi (Finset.mem_map_of_mem _ x)]) fun i hi => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hi
      show BiInv _ (F κ₀ φ (.inr u))
      rw [F1]; exact b u hu
  have h2 := S3 (F κ φ) (F κ₀ φ) (Sum.elim (sc κ) 1) (by
    rintro (i | u) <;> refine ⟨L _ _, L _ _, ?_⟩
    · rw [F2 κ φ φ₀, F2 κ₀ φ φ₀]; exact hsc κ i
    · rw [F1, F1]; exact (one_smul _ _).symm)
  have h3 := tr_smul h1 (∏ i, sc κ i)
  rw [Finset.prod_map] at h3
  rw [Fintype.prod_sum_type] at h2
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Finset.prod_const_one, mul_one] at h2
  convert h3 using 1
  · simp only [mul_assoc, h2, mul_smul_comm]
  · congr 2
    exact Finset.prod_congr rfl fun u _ => congrArg _ (F1 κ₀ φ u).symm
end
end SimpleTraceFormula.SpectralComparison
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {m n : ℕ}
theorem coK (u : Pl F) : IsCompactOpenSubgroup₄ (SymplecticTransfer.IntegralGLSubgroup u (Fin n)) := ⟨SymplecticTransfer.integralGLSubgroup_open, SymplecticTransfer.integralGLSubgroup_compact⟩
theorem coI (u : Pl F) : IsCompactOpenSubgroup₄ (AutomorphicRepresentationsGL.Iw u n) :=
  have := iwahoriBruhat F u n (SymplecticTransfer.unif _) (SymplecticTransfer.norm_unif _); ⟨this.1, this.2.1⟩
theorem locallyConstantCompactSupport_zero₄ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] : IsLocallyConstantCompactSupport₂ (0 : G → ℂ) :=
  ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
theorem exists_compactOpen_fixes (ρ : ∀ u : Pl F, Rp (GLv (Fin n) u)) (g : ∀ u, (ρ u).Good) {v : Pl F} (t : SimpleSupercuspidalType v n) {l} (hl : t.In (ρ v) l)
    (S : Finset (Pl F)) (hv : v ∈ S) (hS : ∀ u ∉ S, (ρ u).Sph) (u : Pl F) : ∃ U : Subgroup (GLv (Fin n) u), IsCompactOpenSubgroup₄ U ∧
    (u ∉ S → U = SymplecticTransfer.IntegralGLSubgroup u (Fin n)) ∧ Fixes (ρ u) U ∧ ∀ h : v = u, ∀ ρ' l', (h ▸ t : SimpleSupercuspidalType u n).In ρ' l' → Fixes ρ' U := by
  by_cases h : v = u
  · subst h
    obtain ⟨U, o, k, s⟩ := lGrp_GLv _ (inter_mem (t.op.mem_nhds t.J.one_mem) t.one)
    have : ∀ ρ' l', t.In ρ' l' → Fixes ρ' U := fun ρ' l' ⟨y, y0, a, _⟩ => ⟨y, y0, fun x hx => by
      rw [a x (s hx).1, show t.χ x = 1 from (s hx).2, one_smul]⟩
    exact ⟨U, ⟨o, k⟩, fun x => (x hv).elim, this _ _ hl, fun _ => this⟩
  by_cases hu : u ∈ S
  · have := (g u).2.1
    obtain ⟨y, y0⟩ := exists_ne (0 : (ρ u).Y)
    obtain ⟨U, o, k, s⟩ := lGrp_GLv _ (((g u).1 y).mem_nhds (x := 1) (by simp))
    exact ⟨U, ⟨o, k⟩, fun x => (x hu).elim, ⟨y, y0, fun x hx => s hx⟩, fun x => (h x).elim⟩
  · exact ⟨_, coK u, fun _ => rfl, hS u hu, fun x => (h x).elim⟩
def MatchesIndicator (σ : L ≃ₐ[F] L) (m : ℕ) {u : Pl F} (J : Subgroup (GLv (Fin n) u)) {x : Pl L} (φ : GLv (Fin n) x → ℂ) : Prop :=
  ∀ e : LocalCyclicExtension u x (m + 1), IsExt e.ι → (∀ g, e.θ n g = cp x (AutomorphicRepresentationsGL.cjE σ.toRingEquiv (finitePlaceEmbeddingGL x g)).2) →
    OrbitalIntegralsMatch (e.j n) (e.θ n) (m + 1) (mv n u) (mv n x) Sep 1 φ (doubleCosetIndicator₄ J 1)
theorem exists_compactOpen_matchesIndicator (d : BaseChangeDescentAtOne) (hn : 0 < n) (σ : L ≃ₐ[F] L) (u : Pl F) (U : Subgroup (GLv (Fin n) u)) (hU : IsCompactOpenSubgroup₄ U)
    (q : ∀ (x x' : Pl L) (ι : Fv F u →+* Fv L x) (ι' : Fv F u →+* Fv L x'), IsExt ι → IsExt ι' → x = x')
    (q' : ∀ (x : Pl L) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι') :
    ∃ (J : Subgroup (GLv (Fin n) u)) (Φ : ∀ x : Pl L, GLv (Fin n) x → ℂ), IsCompactOpenSubgroup₄ J ∧ J ≤ U ∧ ∀ x, IsLocallyConstantCompactSupport₂ (Φ x) ∧ MatchesIndicator σ m J (Φ x) := by
  by_cases h : ∃ (x : Pl L) (e : LocalCyclicExtension u x (m + 1)), IsExt e.ι ∧ ∀ g, e.θ n g = cp x (AutomorphicRepresentationsGL.cjE σ.toRingEquiv (finitePlaceEmbeddingGL x g)).2
  · obtain ⟨x, e, e1, e2⟩ := h
    obtain ⟨J, φ, o, k, s, l, om⟩ := d F L u x (m + 1) e n (mv n u) (mv n x) hn m.succ_pos inferInstance inferInstance
      U (hU.1.mem_nhds U.one_mem)
    refine ⟨J, Function.update 0 x φ, ⟨o, k⟩, s, fun y => ?_⟩
    by_cases hy : y = x
    · subst hy
      rw [Function.update_self]
      refine ⟨l, fun e' a b => ?_⟩
      have h1 : e'.j n = e.j n := congrArg _ (q' _ _ _ a e1)
      have h2 : e'.θ n = e.θ n := MonoidHom.ext fun g => (b g).trans (e2 g).symm
      rw [h1, h2]; exact om
    · exact ⟨by rw [Function.update_of_ne hy]; exact locallyConstantCompactSupport_zero₄, fun e' a _ => (hy (q _ _ _ _ a e1)).elim⟩
  · exact ⟨U, 0, hU, le_rfl, fun x => ⟨locallyConstantCompactSupport_zero₄, fun e a b => (h ⟨x, e, a, b⟩).elim⟩⟩
structure Lev (σ : L ≃ₐ[F] L) (m : ℕ) (ρ : ∀ u : Pl F, Rp (GLv (Fin n) u)) {v : Pl F} (t : SimpleSupercuspidalType v n) (S : Finset (Pl F))
    (J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (Φ : Pl F → ∀ x : Pl L, GLv (Fin n) x → ℂ)
    (V : ∀ x : Pl L, Subgroup (GLv (Fin n) x)) : Prop where
  co : ∀ u, IsCompactOpenSubgroup₄ (J u)
  K : ∀ u ∉ S, J u = SymplecticTransfer.IntegralGLSubgroup u (Fin n)
  fix : ∀ u, Fixes (ρ u) (J u)
  ty : ∀ ρ' l', t.In ρ' l' → Fixes ρ' (J v)
  lcc : ∀ u x, IsLocallyConstantCompactSupport₂ (Φ u x)
  mt : ∀ u ∈ S, ¬ Splits L u → ∀ x, MatchesIndicator σ m (J u) (Φ u x)
  coV : ∀ x, IsCompactOpenSubgroup₄ (V x)
  ae : ∀ᶠ x in cofinite, V x = SymplecticTransfer.IntegralGLSubgroup x (Fin n)
  LevelEqIntegralSubgroup : ∀ u ∉ S, ∀ x (ι : Fv F u →+* Fv L x), IsExt ι → V x = SymplecticTransfer.IntegralGLSubgroup x (Fin n)
  sp : ∀ u x (ι : Fv F u ≃+* Fv L x), IsExt ι.toRingHom → (∀ a, ‖ι a‖ = ‖a‖) →
    V x = (J u).map (GeneralLinearGroup.map ι.toRingHom)
  bi : ∀ u ∈ S, ¬ Splits L u → ∀ x (ι : Fv F u →+* Fv L x), IsExt ι → BiInv (V x) (Φ u x)
theorem lev (d : BaseChangeDescentAtOne) (lt : LocalFieldTransport₂) (hn : 0 < n) (σ : L ≃ₐ[F] L)
    (l1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (l2 : ∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u')
    (l3 : ∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι')
    (l6 : ∀ T N : Finset (Pl F), (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) → Nonempty (BaseChangeDecomposition σ m n T N))
    (ρ : ∀ u : Pl F, Rp (GLv (Fin n) u)) (g : ∀ u, (ρ u).Good) {v : Pl F} (t : SimpleSupercuspidalType v n) {l} (hl : t.In (ρ v) l)
    (S : Finset (Pl F)) (hv : v ∈ S) (hS : ∀ u ∉ S, (ρ u).Sph) : ∃ J Φ V, Lev σ m ρ t S J Φ V := by
  choose U U1 U2 U3 U4 using exists_compactOpen_fixes ρ g t hl S hv hS
  have h1 : ∀ u, ∃ (J : Subgroup (GLv (Fin n) u)) (Φ : ∀ x : Pl L, GLv (Fin n) x → ℂ), IsCompactOpenSubgroup₄ J ∧ J ≤ U u ∧
      (u ∉ S → J = U u) ∧ ∀ x, IsLocallyConstantCompactSupport₂ (Φ x) ∧ (u ∈ S → ¬ Splits L u → MatchesIndicator σ m J (Φ x)) := fun u => by
    by_cases h : u ∈ S ∧ ¬ Splits L u
    · obtain ⟨b⟩ := l6 ∅ {u} (by simp) (by simpa using h.2)
      obtain ⟨J, Φ, a, a', a''⟩ := exists_compactOpen_matchesIndicator (m := m) d hn σ u (U u) (U1 u) (fun x x' ι ι' e e' =>
        (b.w_uniq ⟨u, by simp⟩ x ι e).trans (b.w_uniq ⟨u, by simp⟩ x' ι' e').symm) (fun x => l3 x u)
      exact ⟨J, Φ, a, a', fun x => (x h.1).elim, fun x => ⟨(a'' x).1, fun _ _ => (a'' x).2⟩⟩
    · exact ⟨U u, 0, U1 u, le_rfl, fun _ => rfl, fun x => ⟨locallyConstantCompactSupport_zero₄, fun a b => (h ⟨a, b⟩).elim⟩⟩
  choose J Φ J1 J2 J3 J4 using h1
  have JK : ∀ u ∉ S, J u = SymplecticTransfer.IntegralGLSubgroup u (Fin n) := fun u h => (J3 u h).trans (U2 u h)
  have h2 : ∀ x : Pl L, ∃ V : Subgroup (GLv (Fin n) x), IsCompactOpenSubgroup₄ V ∧
      (∀ u ∉ S, ∀ (ι : Fv F u →+* Fv L x), IsExt ι → V = SymplecticTransfer.IntegralGLSubgroup x (Fin n)) ∧
      (∀ u (ι : Fv F u ≃+* Fv L x), IsExt ι.toRingHom → (∀ a, ‖ι a‖ = ‖a‖) →
        V = (J u).map (GeneralLinearGroup.map ι.toRingHom)) ∧
      ∀ u ∈ S, ¬ Splits L u → ∀ (ι : Fv F u →+* Fv L x), IsExt ι → BiInv V (Φ u x) := fun x => by
    obtain ⟨u, ι, e⟩ := l1 x
    by_cases h : ∃ ι : Fv F u ≃+* Fv L x, IsExt ι.toRingHom ∧ ∀ a, ‖ι a‖ = ‖a‖
    · obtain ⟨ι, e, e'⟩ := h
      have := lt F L n u x ι e'
      refine ⟨_, this.2.1 (J u) (J1 u), fun u' h ι' a => ?_, fun u' ι' a _ => ?_, fun u' _ h ι' a => ?_⟩ <;>
        obtain rfl := l2 x _ _ _ _ e a
      · rw [JK u h]; exact this.2.2.1
      · rw [l3 _ _ _ _ e a]
      · exact (h ⟨x, _, e, ι.surjective⟩).elim
    by_cases hu : u ∈ S
    · obtain ⟨V, o, k, b⟩ := (operatorDatum _ (mv n x) lGrp_GLv).1 _ (J4 u x).1
      refine ⟨V, ⟨o, k⟩, fun u' h ι' a => ?_, fun u' ι' a a' => ?_, fun u' _ h ι' a => ?_⟩ <;>
        obtain rfl := l2 x _ _ _ _ e a
      exacts [(h hu).elim, (h ⟨ι', a, a'⟩).elim, b]
    · refine ⟨_, coK x, fun u' h ι' a => rfl, fun u' ι' a a' => ?_, fun u' h' h ι' a => ?_⟩ <;>
        obtain rfl := l2 x _ _ _ _ e a
      exacts [(h ⟨ι', a, a'⟩).elim, (hu h').elim]
  choose V V1 V2 V3 V4 using h2
  refine ⟨J, Φ, V, J1, JK, fun u => fix_le (J2 u) (U3 u), fun ρ' l' h => fix_le (J2 v) (U4 v rfl ρ' l' h),
    fun u x => (J4 u x).1, fun u a b x => (J4 u x).2 a b, V1, ?_, fun u h x => V2 x u h, fun u x => V3 x u,
    fun u a b x => V4 x u a b⟩
  obtain ⟨b⟩ := l6 (S.filter (Splits L)) (S.filter fun u => ¬ Splits L u) (by simp) (by simp)
  filter_upwards [b.SL.eventually_cofinite_notMem] with x hx
  obtain ⟨u, ι, e⟩ := l1 x
  refine V2 x u (fun h => hx ((b.SL_iff u x ι e).2 ?_)) ι e
  by_cases Splits L u <;> simp [*]
end
end SimpleTraceFormula.SpectralComparison
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
open TensorTestFunction SimpleTraceFormulaKernel LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
section gen
variable {H G G' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G']
  {μ : Measure H} [IsTwoSidedHaarMeasure μ] {m : Measure G} [IsTwoSidedHaarMeasure m] {m' : Measure G'} [IsTwoSidedHaarMeasure m']
def IsContinuousCompactSupport₉ {G : Type} [TopologicalSpace G] (a : G → ℂ) : Prop := Continuous a ∧ HasCompactSupport a
theorem IsContinuousCompactSupport₉.cv {a b : G → ℂ} (x : IsContinuousCompactSupport₉ a) (y : IsContinuousCompactSupport₉ b) : IsContinuousCompactSupport₉ (cv m a b) := continuous_hasCompactSupport_convolution m x.1 x.2 y.1 y.2
theorem convolution_assoc_of_compactSupport {a b c : G → ℂ} (x : IsContinuousCompactSupport₉ a) (y : IsContinuousCompactSupport₉ b) (z : IsContinuousCompactSupport₉ c) : cv m (cv m a b) c = cv m a (cv m b c) := by
  ext g
  have i : Integrable (fun p : G × G => a p.1 * b (p.1⁻¹ * p.2) * c (p.2⁻¹ * g)) (m.prod m) := by
    obtain ⟨C, hC⟩ := z.1.bounded_above_of_compact_support z.2
    exact (integrable_convolution_integrand_prod (x.1.integrable_of_hasCompactSupport x.2) (y.1.integrable_of_hasCompactSupport y.2)).mul_bdd
      (z.1.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun p => hC _)
  simp only [SimpleTraceFormula.cv, ← integral_mul_const, ← integral_const_mul]
  rw [← integral_integral_swap i]
  refine integral_congr_ae (.of_forall fun s => ?_)
  beta_reduce
  rw [← integral_mul_left_eq_self _ s]
  simp [mul_assoc]
theorem iterConvolution_succ (k) (φ : Fin (k + 2) → G → ℂ) : cvF m (k + 1) φ = cv m (φ (Fin.last _)) (cvF m k (Fin.init φ)) := rfl
theorem iterConvolution_aux_eq (e : H ≃ₜ* G × G') (hm : μ.map e = m.prod m') : ∀ k (h : Fin (k + 1) → G → ℂ) (f : Fin (k + 1) → G' → ℂ),
    cvF μ k (fun i => tp e (h i) (f i)) = tp e (cvF m k h) (cvF m' k f)
  | 0, _, _ => rfl
  | k + 1, h, f => by
    rw [iterConvolution_succ, iterConvolution_succ, iterConvolution_succ, ← cv_tp_tp e hm, ← iterConvolution_aux_eq e hm k]; rfl
theorem cvF_left : ∀ k (φ : Fin (k + 1) → G → ℂ) (g : G),
    cvF m k (Function.update φ (Fin.last k) fun x => φ (Fin.last k) (g⁻¹ * x)) = fun x => cvF m k φ (g⁻¹ * x)
  | 0, φ, g => Function.update_self (0 : Fin 1) _ φ
  | k + 1, φ, g => by rw [iterConvolution_succ, iterConvolution_succ, Fin.init_update_last, Function.update_self, convolution_translate_left]
theorem iterConvolution_graded_eq_pow_mul (e : ℤ → G → ℂ) (r : ℂ) (h : ∀ z z' x, cv m (e z) (e z') x = r * e (z + z') x) :
    ∀ k (κ : Fin (k + 1) → ℤ) x, cvF m k (fun i => e (κ i)) x = r ^ k * e (∑ i, κ i) x
  | 0, κ, x => by simp [cvF]
  | k + 1, κ, x => by
    have := iterConvolution_graded_eq_pow_mul e r h k (Fin.init κ)
    rw [iterConvolution_succ, SimpleTraceFormula.cv, show Fin.init (fun i => e (κ i)) = fun i => e (Fin.init κ i) from rfl]
    simp only [this, mul_left_comm _ (r ^ k)]
    rw [integral_const_mul, Fin.sum_univ_castSucc κ, add_comm (∑ _, _), pow_succ, mul_assoc, ← h]; rfl
theorem doubleCosetFun_one (U : Subgroup G) (x) : doubleCosetIndicator₄ U 1 x = (U : Set G).indicator 1 x := by
  rw [Set.indicator_apply]
  exact if_congr ⟨fun ⟨a, ha, b, hb, e⟩ => e ▸ U.mul_mem (U.mul_mem ha U.one_mem) hb,
    fun h => ⟨x, h, 1, U.one_mem, by simp⟩⟩ rfl rfl
theorem cv_dcf_dcf_eq_measureReal_mul {U : Subgroup G} (h : IsCompactOpenSubgroup₄ U) (x) : cv m (doubleCosetIndicator₄ U 1) (doubleCosetIndicator₄ U 1) x = m.real U * doubleCosetIndicator₄ U 1 x := by
  have : ∀ y, doubleCosetIndicator₄ U 1 y * doubleCosetIndicator₄ U 1 (y⁻¹ * x) = (U : Set G).indicator (fun _ => doubleCosetIndicator₄ U 1 x) y := fun y => by
    by_cases hy : y ∈ U
    · rw [(doubleCosetIndicator_biInvariant 1 _ (U.inv_mem hy) x).1]; simp [doubleCosetFun_one, hy]
    · simp [doubleCosetFun_one, hy]
  simp only [SimpleTraceFormula.cv, this]
  rw [integral_indicator_const _ h.1.measurableSet, Complex.real_smul]
variable {Γ : Subgroup H} [Countable Γ] {D : Set H} {𝒩 : Set (Subgroup H)} (hD : IsFundamentalDomain Γ D μ)
  (fin : μ D < ⊤) (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite)
include fin disc
theorem adm_left {φ} (h : Adm 𝒩 hD φ) (g : H) : Adm 𝒩 hD fun x => φ (g⁻¹ * x) := by
  obtain ⟨c, b, ⟨r, a, κ, hs, e⟩, hc⟩ := h
  have ad := adm _ _ μ D 𝒩 hD fin disc
  refine ⟨c.comp (by fun_prop), fun Q q => ?_, ⟨r, fun j x => a j (g⁻¹ * x), κ, fun j =>
    ⟨(ad.2.2.1 _ _ (hs j).1 (hs j).1.1).2 g, (hs j).2⟩, ?_⟩, fun x => ?_⟩
  · obtain ⟨M, hM⟩ := b _ (q.union (q.image (continuous_const_mul g⁻¹)))
    exact ⟨M, fun x hx y hy => by simpa only [mul_assoc] using hM _ (.inr ⟨x, hx, rfl⟩) y (.inl hy)⟩
  · filter_upwards [(measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae e] with x hx
    rw [hx]; exact Finset.sum_congr rfl fun j _ => congrFun (convolution_translate_left (a j) (κ j) g) x
  · simpa only [AutomorphicKernel, _root_.mul_inv_rev, mul_assoc] using hc (x * g)
theorem hasTrace_twisted_kernel {θ : H ≃ₜ* H} (A : Aut Γ 𝒩 μ θ) {I} (hI : IsCompositionOperator 𝒩 hD θ I) {φ} (h : Adm 𝒩 hD φ) (g : H) :
    HasTr ((LC 𝒩 hD).L g * (cl I * Op (LC 𝒩 hD) μ φ)) (∫ x in D, AutomorphicKernel Γ (fun y => φ ((θ g)⁻¹ * y)) (θ x) x ∂μ) := by
  obtain ⟨I', hI', k⟩ := twistedKernelTraceFormula_of_traceCalculus traceCalculus_holds H Γ μ D 𝒩 hD fin disc θ A
  have : cl I' = cl I := ContinuousLinearMap.ext fun v =>
    (denseRange_jH (cuspidalL2Space_closed_invariant hD)).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun f =>
      (hI'.fn f ⟨_, memθ hD A f.2⟩ rfl).trans (hI.fn f ⟨_, memθ hD A f.2⟩ rfl).symm
  have a := (k _ (adm_left hD fin disc h (θ g))).2.2
  rw [Op_left _ (k φ h).1, show (I'.toContinuousLinearEquiv : _ →L[ℂ] _) = cl I from this, ← mul_assoc] at a
  rwa [← mul_assoc, show (LC 𝒩 hD).L g * cl I = cl I * (LC 𝒩 hD).L (θ g) from
    ContinuousLinearMap.ext fun v => (hI.int g v).symm]
theorem hasTrace_translate_mul_op {φ} (h : Adm 𝒩 hD φ) (i : Integrable φ μ) (g : H) :
    HasTr ((LC 𝒩 hD).L g * Op (LC 𝒩 hD) μ φ) (∫ x in D, AutomorphicKernel Γ (fun y => φ (g⁻¹ * y)) x x ∂μ) := by
  rw [← Op_left _ i]; exact JacquetLanglandsIdentity.untwisted_trace_formula hD fin disc (adm_left hD fin disc h g)
end gen
section pi
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ k, Group (G k)] [∀ k, TopologicalSpace (G k)]
  [∀ k, MeasurableSpace (G k)] [∀ k, LG (G k)] (m : ∀ k, Measure (G k)) [∀ k, IsTwoSidedHaarMeasure (m k)]
def piTensorFunction (f : ∀ k, G k → ℂ) (x : ∀ k, G k) : ℂ := ∏ k, f k (x k)
theorem convolution_pi_tensor (a b : ∀ k, G k → ℂ) : cv (Measure.pi m) (piTensorFunction a) (piTensorFunction b) = piTensorFunction fun k => cv (m k) (a k) (b k) := by
  ext x
  simp only [SimpleTraceFormula.cv, piTensorFunction, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (fun k y => a k y * b k (y⁻¹ * x k))
theorem iterConvolution_pi_tensor : ∀ k (f : Fin (k + 1) → ∀ i, G i → ℂ),
    cvF (Measure.pi m) k (fun j => piTensorFunction (f j)) = piTensorFunction fun i => cvF (m i) k fun j => f j i
  | 0, _ => rfl
  | k + 1, f => by
    rw [iterConvolution_succ, show Fin.init (fun j => piTensorFunction (f j)) = fun j => piTensorFunction (Fin.init f j) from rfl, iterConvolution_pi_tensor k, convolution_pi_tensor]; rfl
theorem cc_ox_of_forall_cc {f : ∀ k, G k → ℂ} (h : ∀ k, IsContinuousCompactSupport₉ (f k)) : IsContinuousCompactSupport₉ (piTensorFunction f) :=
  ⟨continuous_finsetProd _ fun k _ => (h k).1.comp (continuous_apply k),
    HasCompactSupport.intro (isCompact_univ_pi fun k => (h k).2) fun x hx => not_not.1 fun n => hx fun k _ =>
      subset_tsupport _ (Finset.prod_ne_zero_iff.1 n k (Finset.mem_univ _))⟩
end pi
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {m : Measure (ArchimedeanGL₄ K n)} [IsTwoSidedHaarMeasure m]
theorem cc_of_smI {a : ArchimedeanGL₄ K n → ℂ} (h : SmI a) : IsContinuousCompactSupport₉ a := ⟨((soft K n).smoothInverse _ h).1, h.1⟩
theorem archimedeanTest_convolution {A B : ArchimedeanGL₄ K n → ℂ} (x : T4 m A) (y : T4 m B) : T4 m (cv m A B) := by
  obtain ⟨a₁, b₁, b₂, a₂, h1, h2, c1, s1, c2, s2, rfl⟩ := x
  obtain ⟨a₃, b₃, b₄, a₄, h3, h4, c3, s3, c4, s4, rfl⟩ := y
  have P := IsContinuousCompactSupport₉.cv (m := m) (cc_of_smI h1) ⟨c1, s1⟩
  have Q := IsContinuousCompactSupport₉.cv (m := m) ⟨c2, s2⟩ (cc_of_smI h2)
  have X := IsContinuousCompactSupport₉.cv (m := m) (cc_of_smI h3) ⟨c3, s3⟩
  have Y := Q.cv (m := m) (X.cv (m := m) ⟨c4, s4⟩)
  refine ⟨a₁, b₁, _, a₄, h1, h4, c1, s1, Y.1, Y.2, ?_⟩
  rw [convolution_assoc_of_compactSupport P Q (X.cv (IsContinuousCompactSupport₉.cv ⟨c4, s4⟩ (cc_of_smI h4))), convolution_assoc_of_compactSupport Q (X.cv ⟨c4, s4⟩) (cc_of_smI h4),
    convolution_assoc_of_compactSupport X ⟨c4, s4⟩ (cc_of_smI h4)]
theorem archimedeanTest_iterConvolution {h : ArchimedeanGL₄ K n → ℂ} (x : T4 m h) : ∀ k, T4 m (cvF m k fun _ => h)
  | 0 => x
  | k + 1 => archimedeanTest_convolution x (archimedeanTest_iterConvolution x k)
end
end SimpleTraceFormula.SpectralComparison
end
end
