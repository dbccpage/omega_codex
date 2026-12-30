import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.TraceFunctionsOnWeilElements
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.TraceOnCuspForm
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralLemmas
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ProductTestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Patching
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.PartialLFunctions
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.TwistPoleCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent.ProductTestFunction
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.Side LocalHarmonicAnalysis SimpleTraceFormulaKernel TensorTestFunction
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem noncommProd_univ_eq_prod_ofFn {M : Type} [Monoid M] {m : ℕ} (g : Fin m → M) (h) :
    (Finset.univ : Finset (Fin m)).noncommProd g h = (List.ofFn g).prod := by
  have e : (Finset.univ : Finset (Fin m)) = (List.finRange m).toFinset := by simp
  rw [List.ofFn_eq_map, ← Finset.noncommProd_toFinset (List.finRange m) g (by rw [← e]; exact h) (List.nodup_finRange m)]
  exact Finset.noncommProd_congr e (fun _ _ => rfl) _
theorem ex_E (sf : Soft K n) {m : ℕ} (w : Fin m → Pl K) (hw : Function.Injective w) :
    ∃ (S : Finset (Pl K)) (E : GA K (Fin n) ≃ₜ* (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S) × ∀ k, GLv (Fin n) (w k)),
      (∀ u, u ∈ S ↔ u ∈ Set.range w) ∧ (∀ x, (E x).1.1 = x.1) ∧
      (∀ x u, u ∉ S → cp u (E x).1.2.1 = cp u x.2) ∧ ∀ x k, (E x).2 k = cp (w k) x.2 := by
  have := sf.lgA
  let S : Finset (Pl K) := Finset.univ.image w
  have mS : ∀ k, w k ∈ S := fun k => Finset.mem_image_of_mem w (Finset.mem_univ k)
  obtain ⟨e₀, he₀⟩ := sf.spl S
  let b : Fin m ≃ S := Equiv.ofBijective (fun k => ⟨w k, mS k⟩) ⟨fun a c h => hw (congrArg Subtype.val h), fun u => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 u.2
    exact ⟨k, Subtype.ext hk⟩⟩
  let P : (∀ u : S, GLv (Fin n) u.1) ≃ₜ ∀ k, GLv (Fin n) (w k) :=
    (Homeomorph.piCongrLeft (Y := fun u : S => GLv (Fin n) u.1) b).symm
  have Pm : ∀ x y, P (x * y) = P x * P y := fun x y => rfl
  let E : GA K (Fin n) ≃ₜ* (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S) × ∀ k, GLv (Fin n) (w k) :=
    { toFun := fun g => ((g.1, (e₀ g.2).1), P (e₀ g.2).2), invFun := fun x => (x.1.1, e₀.symm (x.1.2, P.symm x.2))
      left_inv := fun g => Prod.ext rfl (by simp)
      right_inv := fun x => by simp
      map_mul' := fun a c => by simp [Pm]
      continuous_toFun := by
        have := P.continuous
        fun_prop
      continuous_invFun := by
        have := P.symm.continuous
        fun_prop }
  refine ⟨S, E, fun u => ?_, fun _ => rfl, fun x u hu => (he₀ x.2).2 u hu, fun x k => (he₀ x.2).1 ⟨w k, mS k⟩⟩
  simp [S]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem fact : ProductFunctionOperator := by
  intro K _ _ n c s hn hc m ι' _ w w' A f' hW t4 lf'
  have sf := soft K n
  have cc := t4.cc sf
  have hw : Function.Injective w := fun a b h => Sum.inl_injective (hW (a₁ := .inl a) (a₂ := .inl b) h)
  obtain ⟨S, E, hS, e1, e2, e3⟩ := ex_E sf w hw
  have := sf.lgS S
  have := sf.uhS S Measure.haar inferInstance
  obtain ⟨r, r0, hm⟩ := ex_prod' E s.μ ((mI K n).prod (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n S))) (Measure.pi fun k => mv n (w k))
  have : NeZero r := ⟨r0⟩
  have nS : ∀ x, x ∉ Set.range (Sum.elim w w') → x ∉ S := fun x hx q => by
    obtain ⟨k, hk⟩ := (hS x).1 q
    exact hx ⟨.inl k, hk⟩
  have nS' : ∀ i, w' i ∉ S := fun i q => by
    obtain ⟨k, hk⟩ := (hS _).1 q
    exact Sum.inl_ne_inr (hW (a₁ := .inl k) (a₂ := .inr i) hk)
  let Φ : ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S → ℂ := fun p => A p.1 * ((∏ i, f' i (cp (w' i) p.2.1)) *
    if ∀ x ∉ Set.range (Sum.elim w w'), cp x p.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0)
  have T : ∀ f : ∀ k, GLv (Fin n) (w k) → ℂ, tp E Φ (fun x => ∏ k, f k (x k)) = ProductTestFunction₃ (Sum.elim w w') A (fS f f') := fun f => funext fun y => by
    have P : ∀ i ∈ Finset.univ, f' i (cp (w' i) (E y).1.2.1) = f' i (cp (w' i) y.2) := fun i _ => by rw [e2 y _ (nS' i)]
    have I : (∀ x ∉ Set.range (Sum.elim w w'), cp x (E y).1.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n)) ↔
        ∀ x ∉ Set.range (Sum.elim w w'), cp x y.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) :=
      forall₂_congr fun x hx => by rw [e2 y x (nS x hx)]
    have Q : (∏ i, fS f f' i (cp (Sum.elim w w' i) y.2)) = (∏ k, f k (cp (w k) y.2)) * ∏ i, f' i (cp (w' i) y.2) :=
      Fintype.prod_sum_type _
    show A (E y).1.1 * ((∏ i, f' i (cp (w' i) (E y).1.2.1)) *
      (if ∀ x ∉ Set.range (Sum.elim w w'), cp x (E y).1.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0)) * (∏ k, f k ((E y).2 k)) =
      A y.1 * ((∏ i, fS f f' i (cp (Sum.elim w w' i) y.2)) *
      (if ∀ x ∉ Set.range (Sum.elim w w'), cp x y.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0))
    rw [e1, Finset.prod_congr rfl P, if_congr I rfl rfl, Q]
    simp only [e3]
    ring
  have jE : ∀ k b, j2 E (Pi.mulSingle k b) = finitePlaceEmbeddingGL (w k) b := fun k b => by
    show E.symm (1, Pi.mulSingle k b) = _
    rw [ContinuousMulEquiv.symm_apply_eq]
    refine Prod.ext (Prod.ext ((e1 _).trans (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst])).symm (Subtype.ext (sf.ext _ _ fun u => ?_)))
      (funext fun k' => ?_)
    · by_cases h : u ∈ S
      · rw [Glob.component_awayFrom_eq_one _ h, Glob.component_awayFrom_eq_one _ h]
      · rw [e2 _ _ h]
        have : u ≠ w k := fun q => h ((hS _).2 ⟨k, q.symm⟩)
        rw [Glob.cp_jF_of_ne this]; exact map_one _
    · rw [e3]
      by_cases h : k' = k
      · subst h; rw [Glob.cp_jF_self₂]; exact Pi.mulSingle_eq_same _ _
      · rw [Glob.cp_jF_of_ne (hw.ne h)]; exact Pi.mulSingle_eq_of_ne h _
  have L : ∀ {f : ∀ k, GLv (Fin n) (w k) → ℂ}, (∀ k, IsLocallyConstantCompactSupport₂ (f k)) → ∀ i, IsLocallyConstantCompactSupport₂ (fS f f' i) := fun h i => by
    rcases i with k | i
    · exact h k
    · exact lf' i
  have iΦ : Integrable Φ (r • (mI K n).prod (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n S))) := by
    let d : ∀ k, GLv (Fin n) (w k) → ℂ := fun k => doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup (w k) (Fin n)) 1
    have ld : ∀ k, IsLocallyConstantCompactSupport₂ (d k) := fun k => SmoothConvolutionOperator.doubleCoset_locConstCompact SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact
    have d1 : ∀ k, d k 1 = 1 := fun k => by simp [d, doubleCosetFun_one_eq_ite, one_mem]
    obtain ⟨ct, st⟩ := continuous_and_hasCompactSupport_Tf sf hW cc (L ld)
    have q : ∀ p, Φ p = ProductTestFunction₃ (Sum.elim w w') A (fS d f') (E.symm (p, 1)) := fun p => by
      rw [← T]; simp [tp, d1]
    have cΦ : Continuous Φ := by
      rw [show Φ = fun p => _ from funext q]
      exact ct.comp (E.symm.continuous.comp (continuous_id.prodMk continuous_const))
    refine int_cc _ cΦ (cs_intro
      (st.image (continuous_fst.comp E.continuous)) fun p hp => not_not.1 fun nz => hp ?_)
    exact ⟨E.symm (p, 1), subset_tsupport _ (show _ ≠ 0 from q p ▸ nz), congrArg Prod.fst (E.apply_symm_apply (p, 1))⟩
  have LL : ∀ g b, Commute (s.π.L (j2 E b)) (s.π.L (j1 E g)) := fun g b => ContinuousLinearMap.ext fun v => by
    show s.π.ρ (j2 E b) (s.π.ρ (j1 E g) v) = s.π.ρ (j1 E g) (s.π.ρ (j2 E b) v)
    rw [← s.π.mul, ← s.π.mul, (generates_factorInclusions E).comm]
  have bg := cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft)
  have : SecondCountableTopology (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S) := inferInstance
  refine ⟨Op (s.π.comp (j1 E) (j1_cont E)) (r • (mI K n).prod (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n S))) Φ, fun k a => ?_,
    fun τ t => (comm_op (s.π.comp (j1 E) (j1_cont E)) _ (fun g => UpperFieldFiniteness.p_comm s sf bg hn hc t _) iΦ).symm, fun f lf => ?_⟩
  · rw [← jE]
    exact (comm_op (s.π.comp (j1 E) (j1_cont E)) _ (fun g => LL g _) iΦ).symm
  · obtain ⟨c1, c2⟩ := continuous_and_hasCompactSupport_Tf sf hW cc (L lf)
    refine ⟨c1, c2, ?_⟩
    have iF : ∀ k, Integrable (f k) (mv n (w k)) := fun k => SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int (lf k)
    have iP : Integrable (fun x : ∀ k, GLv (Fin n) (w k) => ∏ k, f k (x k)) (Measure.pi fun k => mv n (w k)) :=
      SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int (JacquetLanglandsIdentity.lcc_prod_pi lf)
    obtain ⟨h, eq⟩ := opp (Fin m) (fun k => GLv (Fin n) (w k)) (fun k => mv n (w k)) (s.π.comp (j2 E) (j2_cont E)) f
      (fun k => continuous_mulSingle (A := fun k => GLv (Fin n) (w k)) k) iF
    have t1 := integratedOperator_tensorTestFunction E hm s.π iΦ iP
    have t2 : Op (s.π.comp (j2 E) (j2_cont E)) (Measure.pi fun k => mv n (w k)) (fun x => ∏ k, f k (x k)) =
        (List.ofFn fun k => s.Ov (w k) (f k)).prod := by
      rw [eq, noncommProd_univ_eq_prod_ofFn]
      refine congrArg (fun l => List.prod (List.ofFn l)) (funext fun k => ?_)
      exact TensorProductTrace.Op_congr s.π (j := (j2 E).comp (MonoidHom.mulSingle _ k)) (j' := finitePlaceEmbeddingGL (w k))
        (c := (j2_cont E).comp (continuous_mulSingle (A := fun k => GLv (Fin n) (w k)) k)) (MonoidHom.ext (jE k)) _ _
    rw [← T f]
    exact t1.trans (congrArg _ t2)
end NonSolubleDescent.ProductTestFunction
end
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction AutomorphicRepresentationsGL.La
set_option linter.style.haveILetI false
namespace FiniteGaloisQuotients

theorem tr_sub {k k' : Fld} [NumberField k] [NumberField k'] (le : k ≤ k') (t : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k') : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k := by
  rcases t with t | t
  · left
    letI := (AutomorphicRepresentationsGL.incl le).toAlgebra
    exact IsTotallyReal.of_algebra k k'
  · haveI := t
    obtain ⟨c, hc⟩ := exists_complexConjugation₂
    have H : CMBaseChange.complexConjAgreeOn c k := fun c' h' x hx => CMBaseChange.complexConjAgreeOn_of_isCMField (K := k') hc c' h' x (le hx)
    by_cases h : ∀ x ∈ k, c x = x
    · left
      refine ⟨fun v => ?_⟩
      rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
      ext a
      obtain ⟨φ₁, e⟩ := ext_emb (k := k) v.embedding
      obtain ⟨c₁, h₁⟩ := exists_conj φ₁
      have x1 : c₁ (a : Qb) = a := (H c₁ ⟨φ₁, h₁⟩ _ a.2).trans (h _ a.2)
      show (starRingEnd ℂ) (v.embedding a) = v.embedding a
      rw [← e, ← h₁, x1]
    · right
      simp only [not_forall] at h
      obtain ⟨x, hx, ne⟩ := h
      have : IsTotallyComplex k := ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.1 fun r => by
        rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff] at r
        obtain ⟨φ₁, e⟩ := ext_emb (k := k) v.embedding
        obtain ⟨c₁, h₁⟩ := exists_conj φ₁
        have a : (starRingEnd ℂ) (v.embedding ⟨x, hx⟩) = v.embedding ⟨x, hx⟩ := RingHom.congr_fun r ⟨x, hx⟩
        have b : φ₁ (c₁ x) = φ₁ x := by
          rw [h₁, show φ₁ x = v.embedding ⟨x, hx⟩ from e ⟨x, hx⟩, a]
        exact ne ((H c₁ ⟨φ₁, h₁⟩ x hx).symm.trans (φ₁.injective b))⟩
      exact CMBaseChange.isCMField_of_complexConjAgreeOn hc H

theorem fib_sum {A T V : Type} [Fintype A] [Fintype T] [AddCommMonoid V] (φ : A → T) (f : T → V) (n : ℕ)
    (hc : ∀ t, Nat.card {a // φ a = t} = n) : ∑ a, f (φ a) = n • ∑ t, f t := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := φ), Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f t) fun a ha => by rw [(Finset.mem_filter.1 ha).2],
    Finset.sum_const, ← hc t, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem conjFn_mul_apply (a b : G) (Θ : Fn) : cjF (a * b) Θ = cjF a (cjF b Θ) := by
  funext P g
  simp only [cjF, mul_inv_rev, mul_smul, mul_assoc]

theorem mem_conj_subgroup_iff {Γ : Type} [Group Γ] (g x : Γ) (H : Subgroup Γ) : x ∈ cj g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

section
variable {F M : Fld} {Γ : Type} [Group Γ] (Q : Quo F M Γ)

theorem mem_of {H : Subgroup Γ} {k : Fld} (h : Q.IsFixedFieldOf₂ H k) (g : Gal F) : (g : G) ∈ Gal k ↔ Q.q g ∈ H :=
  ⟨fun a => by obtain ⟨_, e⟩ := (h g).1 a; exact e, fun e => (h g).2 ⟨g.2, e⟩⟩

theorem sub_F {H : Subgroup Γ} {k : Fld} (h : Q.IsFixedFieldOf₂ H k) : Gal k ≤ Gal F := fun g a => by
  obtain ⟨b, _⟩ := (h g).1 a; exact b

theorem ker' (g : Gal F) : (g : G) ∈ Gal M ↔ Q.q g = 1 := (Q.ker g).symm

theorem sub_M {H : Subgroup Γ} {k : Fld} (h : Q.IsFixedFieldOf₂ H k) : Gal M ≤ Gal k := fun g a => by
  have b : g ∈ Gal F := Gal_anti Q.le a
  refine (mem_of Q h ⟨g, b⟩).2 ?_
  rw [(ker' Q ⟨g, b⟩).1 a]
  exact one_mem _

theorem is_top : Q.IsFixedFieldOf₂ ⊤ F := fun g => ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩

theorem is_bot : Q.IsFixedFieldOf₂ ⊥ M := fun g => ⟨fun h => ⟨Gal_anti Q.le h, Subgroup.mem_bot.2 ((Q.ker ⟨g, _⟩).2 h)⟩,
  fun ⟨h, e⟩ => (Q.ker ⟨g, h⟩).1 (Subgroup.mem_bot.1 e)⟩

def pre (H : Subgroup Γ) : Subgroup G := (H.comap Q.q).map (Gal F).subtype

theorem mem_pre (H : Subgroup Γ) (g : G) : g ∈ pre Q H ↔ ∃ h : g ∈ Gal F, Q.q ⟨g, h⟩ ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, e⟩
    exact ⟨⟨g, h⟩, e, rfl⟩

theorem eq_pre {H : Subgroup Γ} {k : Fld} (h : Q.IsFixedFieldOf₂ H k) : Gal k = pre Q H :=
  Subgroup.ext fun g => (h g).trans (mem_pre Q H g).symm

include Q in
theorem gal_over : GalOver F M := by
  refine ⟨Q.le, fun g hg x hx => ?_⟩
  have xF : x ∈ Gal F := Gal_anti Q.le hx
  have e := (ker' Q ⟨x, xF⟩).1 hx
  have b := (ker' Q (⟨g, hg⟩ * ⟨x, xF⟩ * ⟨g, hg⟩⁻¹)).2 (by rw [map_mul, map_mul, map_inv, e, mul_one, mul_inv_cancel])
  simpa using b

theorem ex_fix [NumberField M] (H : Subgroup Γ) : ∃ (k : Fld) (_ : NumberField k), Q.IsFixedFieldOf₂ H k := by
  have hle : Gal M ≤ pre Q H := fun g a =>
    (mem_pre Q H g).2 ⟨Gal_anti Q.le a, by rw [(ker' Q ⟨g, _⟩).1 a]; exact one_mem _⟩
  obtain ⟨E, le, e⟩ := CMBaseChange.exists_subfield_gal_eq (L := M) _ hle
  have : FiniteDimensional ℚ E := Module.Finite.of_injective
    (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  exact ⟨E, nf E, fun g => by rw [e, mem_pre]⟩

theorem ex_sub {k : Fld} (h1 : F ≤ k) (h2 : k ≤ M) : ∃ H, Q.IsFixedFieldOf₂ H k := by
  refine ⟨((Gal k).subgroupOf (Gal F)).map Q.q, fun g => ⟨fun a => ?_, ?_⟩⟩
  · have b := Gal_anti h1 a
    exact ⟨b, _, a, rfl⟩
  · rintro ⟨b, y, hy, e⟩
    have c : (y⁻¹ * ⟨g, b⟩ : Gal F).1 ∈ Gal M := (ker' Q _).2 (by simp [e])
    have d := mul_mem (show (y : G) ∈ Gal k from hy) (Gal_anti h2 c)
    simpa using d

theorem gal_iff {H : Subgroup Γ} {k : Fld} (h : Q.IsFixedFieldOf₂ H k) : GalOver F k ↔ H.Normal := by
  constructor
  · intro hg
    refine ⟨fun n hn x => ?_⟩
    obtain ⟨t, rfl⟩ := Q.surj n
    obtain ⟨s, rfl⟩ := Q.surj x
    have a := hg.2 s s.2 t ((mem_of Q h t).2 hn)
    have e := (mem_of Q h (s * t * s⁻¹)).1 (by simpa using a)
    simpa using e
  · intro hn
    refine ⟨CMBaseChange.gal_le_gal_iff.1 (sub_F Q h), fun g hg x hx => ?_⟩
    have xF := sub_F Q h hx
    have a := (mem_of Q h ⟨x, xF⟩).1 hx
    have e := hn.conj_mem _ a (Q.q ⟨g, hg⟩)
    have b := (mem_of Q h (⟨g, hg⟩ * ⟨x, xF⟩ * ⟨g, hg⟩⁻¹)).2 (by rw [map_mul, map_mul, map_inv]; exact e)
    simpa using b

theorem le_iff {H H' : Subgroup Γ} {k k' : Fld} (h : Q.IsFixedFieldOf₂ H k) (h' : Q.IsFixedFieldOf₂ H' k') : H' ≤ H ↔ k ≤ k' := by
  rw [← CMBaseChange.gal_le_gal_iff]
  constructor
  · intro l g a
    have b := sub_F Q h' a
    exact (mem_of Q h ⟨g, b⟩).2 (l ((mem_of Q h' ⟨g, b⟩).1 a))
  · intro l x hx
    obtain ⟨t, rfl⟩ := Q.surj x
    exact (mem_of Q h t).1 (l ((mem_of Q h' t).2 hx))

theorem rel_eq {H H' : Subgroup Γ} {k k' : Fld} (h : Q.IsFixedFieldOf₂ H k) (h' : Q.IsFixedFieldOf₂ H' k') :
    H'.relIndex H = (Gal k').relIndex (Gal k) := by
  rw [eq_pre Q h, eq_pre Q h', pre, pre, Subgroup.relIndex_map_map_of_injective _ _ Subtype.val_injective,
    Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective Q.surj]

theorem is_conj_subgroup_iff_conj_field {H : Subgroup Γ} {k : Fld} (h : Q.IsFixedFieldOf₂ H k) (s : Gal F) (k' : Fld) :
    Q.IsFixedFieldOf₂ (cj (Q.q s) H) k' ↔ CjK s k k' := by
  have key : ∀ g : G, (∃ b : g ∈ Gal F, Q.q ⟨g, b⟩ ∈ cj (Q.q s) H) ↔ (s : G)⁻¹ * g * s ∈ Gal k := fun g => by
    constructor
    · rintro ⟨b, e⟩
      rw [mem_conj_subgroup_iff] at e
      have a := (mem_of Q h (s⁻¹ * ⟨g, b⟩ * s)).2 (by simpa using e)
      simpa using a
    · intro a
      have c := sub_F Q h a
      have b : g ∈ Gal F := by
        have d := mul_mem (mul_mem s.2 c) (inv_mem s.2)
        simpa [mul_assoc] using d
      refine ⟨b, (mem_conj_subgroup_iff _ _ _).2 ?_⟩
      have e := (mem_of Q h (s⁻¹ * ⟨g, b⟩ * s)).1 (by simpa using a)
      simpa using e
  exact forall_congr' fun g => Iff.trans (Iff.of_eq (by rfl)) (by rw [key])

theorem ex_ind {H : Subgroup Γ} {k : Fld} (h : Q.IsFixedFieldOf₂ H k) (P : Ideal Zb) (g : G) (hg : g ∈ Gal F) :
    exF (fun x : Gal F => subgroupIndicator₂ H (Q.q x)) P g = inF k P g := by
  show (if b : g ∈ Gal F then subgroupIndicator₂ H (Q.q ⟨g, b⟩) else 0) = if g ∈ Gal k then 1 else 0
  rw [dif_pos hg, subgroupIndicator₂]
  exact if_congr (mem_of Q h ⟨g, hg⟩).symm rfl rfl

theorem ind_eq [Fintype Γ] {H H' : Subgroup Γ} {k k' : Fld} (h : Q.IsFixedFieldOf₂ H k) (h' : Q.IsFixedFieldOf₂ H' k') (l : H' ≤ H) (Θ : Fn)
    (hΘ : ∀ s ∈ Gal k', cjF s Θ = Θ) [Fintype H] (r : H → Gal F) (hr : ∀ x, Q.q (r x) = x) :
    (Nat.card H' : ℂ)⁻¹ • ∑ x : H, cjF (r x) Θ = inducedWeilFunction k k' Θ := by
  have rk : ∀ x : H, (r x : G) ∈ Gal k := fun x => (mem_of Q h (r x)).2 (by rw [hr]; exact x.2)
  let φ : H → Gal k ⧸ (Gal k').subgroupOf (Gal k) := fun x => QuotientGroup.mk ⟨r x, rk x⟩
  have eqv : ∀ x y : H, φ x = φ y ↔ ((x⁻¹ * y : H) : Γ) ∈ H' := fun x y => by
    have e : Q.q ((r x)⁻¹ * r y) = ((x⁻¹ * y : H) : Γ) := by rw [map_mul, map_inv, hr, hr]; rfl
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, ← e]
    exact mem_of Q h' ((r x)⁻¹ * r y)
  have surj : Function.Surjective φ := fun t => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
    have gF : (g : G) ∈ Gal F := sub_F Q h g.2
    have gH : Q.q ⟨g, gF⟩ ∈ H := (mem_of Q h _).1 g.2
    refine ⟨⟨_, gH⟩, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)⟩
    have e : ((r ⟨_, gH⟩)⁻¹ * ⟨g, gF⟩ : Gal F).1 ∈ Gal M :=
      (ker' Q _).2 (by rw [map_mul, map_inv, hr]; exact inv_mul_cancel _)
    exact sub_M Q h' e
  have : Finite (Gal k ⧸ (Gal k').subgroupOf (Gal k)) := Finite.of_surjective φ surj
  have := Fintype.ofFinite (Gal k ⧸ (Gal k').subgroupOf (Gal k))
  have fib : ∀ t, Nat.card {a // φ a = t} = Nat.card H' := fun t => by
    obtain ⟨x, rfl⟩ := surj t
    have mem : ∀ y : H', φ (x * ⟨y, l y.2⟩) = φ x := fun y => ((eqv _ _).2 (by
      have e : (((x * ⟨y, l y.2⟩)⁻¹ * x : H) : Γ) = (y : Γ)⁻¹ := by simp [mul_assoc]
      rw [e]
      exact inv_mem y.2))
    refine (Nat.card_congr (Equiv.ofBijective (fun y : H' => (⟨x * ⟨y, l y.2⟩, mem y⟩ : {a // φ a = φ x}))
      ⟨fun a b e => ?_, fun a => ?_⟩)).symm
    · have e' := mul_left_cancel (congrArg Subtype.val e)
      have e'' : (a : Γ) = b := Subtype.mk.inj e'
      exact Subtype.ext e''
    · refine ⟨⟨_, (eqv x a.1).1 a.2.symm⟩, Subtype.ext (Subtype.ext ?_)⟩
      simp
  have cj_eq : ∀ x, cjF (r x) Θ = cjF ((φ x).out : Gal k) Θ := fun x => by
    have a : (⟨r x, rk x⟩ : Gal k)⁻¹ * (φ x).out ∈ (Gal k').subgroupOf (Gal k) :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' (φ x)).symm
    have b := hΘ _ (Subgroup.mem_subgroupOf.1 a)
    calc cjF (r x) Θ = cjF (r x) (cjF (((⟨r x, rk x⟩ : Gal k)⁻¹ * (φ x).out : Gal k) : G) Θ) := by rw [b]
      _ = cjF ((φ x).out : Gal k) Θ := by rw [← conjFn_mul_apply]; congr 1; simp
  have c0 : (Nat.card H' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have e1 : ∑ x, cjF (r x) Θ = Nat.card H' • ∑ t : Gal k ⧸ (Gal k').subgroupOf (Gal k), cjF (t.out : Gal k) Θ := by
    rw [← fib_sum φ (fun t => cjF (t.out : Gal k) Θ) (Nat.card H') fib]
    exact Finset.sum_congr rfl fun x _ => cj_eq x
  have e2 : inducedWeilFunction k k' Θ = ∑ t : Gal k ⧸ (Gal k').subgroupOf (Gal k), cjF (t.out : Gal k) Θ := by
    funext P g
    show (∑ᶠ t : Gal k ⧸ (Gal k').subgroupOf (Gal k), cjF (t.out : Gal k) Θ P g) = _
    rw [finsum_eq_sum_of_fintype, Finset.sum_apply, Finset.sum_apply]
  rw [e2, e1, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ c0, one_smul]

include Q in
theorem card_eq [Fintype Γ] [NumberField M] : Fintype.card Γ = F.relfinrank M := by
  rw [(relfinrank_eq Q.le).1, ← Nat.card_eq_fintype_card]
  have e : (Gal M).subgroupOf (Gal F) = Q.q.ker := Subgroup.ext fun g => by
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, ker' Q]
  rw [Subgroup.relIndex, e, Subgroup.index_ker, (MonoidHom.range_eq_top (f := Q.q)).2 Q.surj]
  exact (Nat.card_congr (Subgroup.topEquiv (G := Γ)).toEquiv).symm

end

theorem ex_quo (F M : Fld) [NumberField F] [NumberField M] (g : GalOver F M) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ), Nonempty (Quo F M Γ) := by
  have nN : ((Gal M).subgroupOf (Gal F)).Normal := ⟨fun a ha s => by
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    exact g.2 s s.2 a ha⟩
  have h0 : ((Gal M).subgroupOf (Gal F)).index ≠ 0 := by
    have a := relfinrank_eq g.1
    rw [a.1] at a
    exact a.2
  have : Finite (Gal F ⧸ (Gal M).subgroupOf (Gal F)) := Nat.finite_of_card_ne_zero h0
  exact ⟨Gal F ⧸ (Gal M).subgroupOf (Gal F), inferInstance, Fintype.ofFinite _,
    ⟨{ q := QuotientGroup.mk' _, le := g.1, surj := QuotientGroup.mk'_surjective _,
       ker := fun s => (QuotientGroup.eq_one_iff s).trans Subgroup.mem_subgroupOf }⟩⟩

theorem ex_over (F X : Fld) [NumberField F] (fx : FiniteDimensional ℚ X) :
    ∃ (M : Fld) (_ : NumberField M), GalOver F M ∧ X ≤ M := by
  obtain ⟨L, fd, le, st, -⟩ := CMBaseChange.exists_normalClosure_rat (F ⊔ X)
  have := fd
  refine ⟨L, nf L, ⟨le_sup_left.trans le, fun g _ h hh => mem_Gal.2 fun x hx => ?_⟩, le_sup_right.trans le⟩
  have e : h (g⁻¹ x) = g⁻¹ x := mem_Gal.1 hh _ (st _ _ hx)
  show g (h (g⁻¹ x)) = x
  rw [e]
  exact g.apply_symm_apply x

end FiniteGaloisQuotients

open FiniteGaloisQuotients in
theorem fl : Fl := by
  refine ⟨fun k k' => CMBaseChange.gal_le_gal_iff.symm, fun k k' _ _ le => ⟨tr_sub le, (relfinrank_eq le).1.symm⟩,
    fun F M _ _ g => ex_quo F M g, fun F X _ fx => ex_over F X fx, ?_⟩
  intro F M _ _ Γ _ _ Q
  refine ⟨gal_over Q, card_eq Q, is_top Q, is_bot Q, ex_fix Q, fun k a b => ex_sub Q a b, fun H k h =>
    ⟨CMBaseChange.gal_le_gal_iff.1 (sub_F Q h), CMBaseChange.gal_le_gal_iff.1 (sub_M Q h),
      fun k' h' => CMBaseChange.eq_of_gal_eq ((eq_pre Q h').trans (eq_pre Q h).symm), gal_iff Q h,
      fun H' k' h' => ⟨le_iff Q h h', fun _ => rel_eq Q h h'⟩, fun s k' => is_conj_subgroup_iff_conj_field Q h s k',
      fun P g hg => ex_ind Q h P g hg, fun H' k' Θ l h' hΘ r hr => ind_eq Q h h' l Θ hΘ r hr⟩⟩

end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent.SatakeConjugation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section
variable {k : Fld} [NumberField k]
theorem isobaricSatake_singleton₃ (π : CF k) (v : AutomorphicTensorProduct.Pl k) : satI {π} v = sat (π.f.loc v) := by simp [satI]
theorem val_eq (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : val χ v = (χ.loc v (SymplecticTransfer.unif v) : ℂˣ) := by rw [val, Hecke.loc_apply]
theorem sat_dual' (I : AutomorphicTensorProduct.In) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) :
    ∀ᶠ v in cofinite, sat (π.dual.loc v) = (sat (π.loc v)).map (·⁻¹) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, u⟩ := π.exists_unitary
  have e : (π.twAbs (x : ℂ)).dual.twAbs (x : ℂ) = π.dual := by
    rw [AutomorphicRepresentationsGL.twAbs_dual, AutomorphicRepresentationsGL.twAbs_add, neg_add_cancel, AutomorphicRepresentationsGL.twAbs_zero]
  filter_upwards [UnitarityOfLifts.glob_sph I.glob (cf π hn), UnitarityOfLifts.glob_sph I.glob (cf (π.twAbs (x : ℂ)) hn),
    UnitarityOfLifts.glob_sph I.glob (cf (π.twAbs (x : ℂ)).dual hn), UnitarityOfLifts.glob_sph I.glob (cf π.dual hn)] with v a b c d
  have h1 := AutomorphicTensorProduct.sat_twAbs I hn (x : ℂ) a b
  have h2 := AutomorphicTensorProduct.sat_twAbs I hn (x : ℂ) c (by rw [e]; exact d)
  have h3 := (UnitarityOfLifts.sat_dual I.glob I.exp (π.twAbs (x : ℂ)) hn u v b).2
  rw [e, h3, h1, Multiset.map_map, Multiset.map_map] at h2
  rw [h2]
  refine Multiset.map_congr rfl fun a _ => ?_
  have q0 : (SymplecticTransfer.qv v : ℂ) ^ (-(x : ℂ)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne' : (SymplecticTransfer.qv v : ℂ) ≠ 0) h.1
  simp only [Function.comp, mul_inv, ← mul_assoc, mul_inv_cancel₀ q0, one_mul]
theorem isobaricSatake_dual (I : AutomorphicTensorProduct.In) (A : Isob k) : ∀ᶠ v in cofinite, satI (dualI A) v = (satI A v).map (·⁻¹) := by
  have ev : ∀ᶠ v in cofinite, ∀ y ∈ A.toFinset, sat (y.f.dual.loc v) = (sat (y.f.loc v)).map (·⁻¹) :=
    (Filter.eventually_all_finset _).2 fun y _ => sat_dual' I y.f y.2
  filter_upwards [ev] with v hv
  unfold satI dualI
  rw [Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun y hy => hv y (Multiset.mem_toFinset.2 hy)
theorem isobaricSatake_twist₃ (I : AutomorphicTensorProduct.In) (χ : Hecke k) (A : Isob k) :
    ∀ᶠ v in cofinite, satI (twI χ A) v = (satI A v).map (val χ v * ·) := by
  filter_upwards [AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I χ A] with v h
  rw [h, val_eq]
  exact Multiset.map_congr rfl fun a _ => mul_comm _ _
theorem sat_o1 (χ : Hecke k) : ∀ᶠ v in cofinite, satI {o1 χ} v = {val χ v} := by
  filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae χ] with v u
  rw [isobaricSatake_singleton₃, val_eq]
  exact PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton χ u
theorem val_inj {χ χ' : Hecke k} (h : ∀ᶠ v in cofinite, val χ v = val χ' v) : χ = χ' := by
  refine LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar ?_
  filter_upwards [h, LocalCoefficients.BaseChangeRankOne.unr_ae χ, LocalCoefficients.BaseChangeRankOne.unr_ae χ'] with v e a b
  rw [val_eq, val_eq] at e
  exact a.ext b (Units.ext e)
theorem rk1 (π : CF k) (h : π.rk = 1) : ∃ χ, π = o1 χ := by
  obtain ⟨⟨n, f⟩, hn⟩ := π
  obtain rfl : n = 1 := h
  obtain ⟨χ, rfl⟩ := exists_hecke f
  exact ⟨χ, rfl⟩
theorem cen (I : AutomorphicTensorProduct.In) (π : CF k) (hu : π.f.Unitary) :
    ∃ ω : Hecke k, UH ω ∧ ∀ᶠ v in cofinite, val ω v = (satI {π} v).prod := by
  obtain ⟨ω, hω⟩ := π.f.exists_cc
  refine ⟨ω, (Hecke.unitary_iff ω).1 (TotallyRealAndCMFunctoriality.cc_unitary hu hω), ?_⟩
  filter_upwards [UnitarityOfLifts.glob_sph I.glob π] with v s
  rw [isobaricSatake_singleton₃, PolarisedDeformation.kj.prod_sat I.glob π.f π.2 hω s, val_eq]
theorem below_eq_placeEquiv {k k' : Fld} [NumberField k] [NumberField k'] (σ : k ≃+* k') (v : AutomorphicTensorProduct.Pl k') :
    below σ.toRingHom v = plE σ v := below_eq.2 (Ideal.ext fun a => over_placeTransport σ v a)
theorem transp (I : AutomorphicTensorProduct.In) {k' : Fld} [NumberField k'] (σ : k' ≃+* k) (π : CF k) (hu : π.f.Unitary) :
    ∃ π' : CF k', π'.f.Unitary ∧ π'.rk = π.rk ∧ ∀ᶠ v in cofinite, satI {π'} (below σ.toRingHom v) = satI {π} v := by
  obtain ⟨pl, hpl, H⟩ := RamanujanSelberg.tr k' k σ
  have e : ∀ v, pl v = plE σ v := fun v => Over.eq (fun x => hpl v x)
  obtain ⟨π', e1, -, e3⟩ := H ⟨⟨π.rk, π.f⟩, π.2, hu⟩
  refine ⟨⟨π'.1, π'.2.1⟩, π'.2.2, e1, ?_⟩
  filter_upwards [UnitarityOfLifts.glob_sph I.glob π] with v s
  rw [isobaricSatake_singleton₃ π, below_eq_placeEquiv, ← e]
  exact (isobaricSatake_singleton₃ _ _).trans ((e3 v).2.1 s)
theorem sat_cj' (I : AutomorphicTensorProduct.In) (σ : k ≃+* k) (π : CF k) :
    ∀ᶠ v in cofinite, sat ((π.f.cj σ).loc (plE σ v)) = sat (π.f.loc v) := by
  have : Nonempty (Fin π.rk) := ⟨⟨0, π.2⟩⟩
  obtain ⟨x, u⟩ := π.f.exists_unitary
  have e0 : (π.f.twAbs (x : ℂ)).twAbs ((-x : ℝ) : ℂ) = π.f := ArthurClozelStrongLifting.tw_neg _ _
  have := Pn.satake_conj_twist_eventually_eq I σ (cf (π.f.twAbs (x : ℂ)) π.2) u (-x)
  filter_upwards [this] with v h
  have h' : sat ((((π.f.twAbs (x : ℂ)).cj σ).twAbs ((-x : ℝ) : ℂ)).loc (plE σ v)) =
    sat (((π.f.twAbs (x : ℂ)).twAbs ((-x : ℝ) : ℂ)).loc v) := h
  rwa [← ArthurClozelStrongLifting.cusp_conj_twAbs, e0] at h'
theorem isobaricSatake_conj (I : AutomorphicTensorProduct.In) (σ : k ≃+* k) (π : CF k) :
    ∀ᶠ v in cofinite, satI (BaseChangeAndInduction.cjI σ {π}) (below σ.toRingHom v) = satI {π} v := by
  filter_upwards [sat_cj' I σ π] with v h
  rw [below_eq_placeEquiv, BaseChangeAndInduction.cjI, Multiset.map_singleton, isobaricSatake_singleton₃, isobaricSatake_singleton₃]
  exact h
end
end NonSolubleDescent.SatakeConjugation
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent.SatakeConjugation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open AdelicSymplecticBasics (Fv)
section
variable {L : Type} [Field L] [NumberField L]
theorem conjIdele_eq_conj (σ : L ≃+* L) (x : IdeleGroup₃ L) : cjA σ x = AutomorphicRepresentationsGL.cjI σ x := by
  show adelicDet (cjG σ (scA x : GA L (Fin 1))) = _
  rw [adelicDet_adelicTransport, adelicDet_adelicScalar_fin_one]
def cjH (σ : L ≃+* L) : IdeleGroup₃ L →* IdeleGroup₃ L where
  toFun := AutomorphicRepresentationsGL.cjI σ
  map_one' := Prod.ext (Prod.ext rfl (funext fun _ => map_one _)) (map_one _)
  map_mul' _ _ := Prod.ext (Prod.ext rfl (funext fun _ => map_mul _ _ _)) (map_mul _ _ _)
theorem continuous_conjIdeleHom (σ : L ≃+* L) : Continuous (cjH σ) :=
  ((continuous_pi fun w => (continuous_apply (rpE σ w)).comp continuous_fst.fst).prodMk
    (continuous_pi fun w => (Continuous.units_map _ (tau_cont σ w)).comp
      ((continuous_apply (cpE σ w)).comp continuous_fst.snd))).prodMk
    ((Continuous.units_map _ continuous_finiteAdeleTransport).comp continuous_snd)
theorem conjIdeleHom_principal (σ : L ≃+* L) (a : Lˣ) : cjH σ (principalIdele₂ L a) = principalIdele₂ L (Units.map σ.toRingHom.toMonoidHom a) :=
  Prod.ext (Prod.ext (funext fun w => Units.ext (realEmbedding_transport σ w _)) (funext fun w => Units.ext (complexEmbedding_transport σ w _)))
    (Units.ext (finiteAdeleTransport_algebraMap _))
theorem conjIdele_localEmbedding₂ (σ : L ≃+* L) (w : AdelicSymplecticBasics.Pl L) (x : (Fv L (plE σ w))ˣ) :
    AutomorphicRepresentationsGL.cjI σ (localIdeleEmbedding₂ (plE σ w) x) = localIdeleEmbedding₂ w (Units.map (completionTransportEquiv σ w).toRingHom.toMonoidHom x) := by
  refine Prod.ext (Prod.ext rfl (funext fun _ => map_one _)) (Units.ext (ext_ev fun u => ?_))
  show completionTransportEquiv σ u (ev (plE σ u) (upd (plE σ w) 1 x.val)) = ev u (upd w 1 (completionTransportEquiv σ w x.val))
  by_cases h : u = w
  · subst h; rw [ev_update_self, ev_update_self]
  · rw [ev_update_ne ((plE σ).injective.ne h), ev_update_ne h, map_one, map_one, map_one]
theorem finiteAdeleHom_comp (σ τ : L ≃+* L) (x : FiniteAdeles₄ L) : afH σ (afH τ x) = afH (σ * τ) x :=
  congrFun (ring_ext (continuous_finiteAdeleTransport.comp continuous_finiteAdeleTransport) continuous_finiteAdeleTransport fun a => by
    rw [Function.comp, finiteAdeleTransport_algebraMap, finiteAdeleTransport_algebraMap, finiteAdeleTransport_algebraMap]; rfl) x
theorem finiteAdeleHom_one (x : FiniteAdeles₄ L) : afH (1 : L ≃+* L) x = x :=
  congrFun (ring_ext continuous_finiteAdeleTransport continuous_id fun a => by rw [finiteAdeleTransport_algebraMap]; rfl) x
theorem conjAdelicGL_comp (σ τ : L ≃+* L) (g : GA L (Fin 1)) : cjG σ (cjG τ g) = cjG (σ * τ) g :=
  congrFun (hom_ext (f := fun g : GA L (Fin 1) => cjG σ (cjG τ g)) (f' := cjG (σ * τ)) (fun a b => by rw [adelicTransport_mul, adelicTransport_mul])
    (adelicTransport_mul _) ((continuous_adelicTransport _).comp (continuous_adelicTransport _)) (continuous_adelicTransport _) (fun γ => by
      show cjG σ (cjG τ _) = _
      rw [adelicTransport_rational_infinite, adelicTransport_rational_infinite, adelicTransport_rational_infinite]; rfl) fun h => by
      show cjG σ (cjG τ _) = _
      rw [adelicTransport_finite, adelicTransport_finite, adelicTransport_finite]
      exact Prod.ext rfl (Units.ext (Matrix.ext fun _ _ => finiteAdeleHom_comp _ _ _))) g
theorem conjAdelicGL_one (g : GA L (Fin 1)) : cjG (1 : L ≃+* L) g = g :=
  congrFun (hom_ext (f := cjG (1 : L ≃+* L)) (f' := id) (adelicTransport_mul _) (fun _ _ => rfl) (continuous_adelicTransport _) continuous_id (fun γ => by
      rw [adelicTransport_rational_infinite]
      exact congrArg (fun x => ((rationalToAdelicGL₄ L (Fin 1) x).1, (1 : GL (Fin 1) (FiniteAdeles₄ L)))) (Units.ext (Matrix.ext fun _ _ => rfl))) fun h => by
      rw [adelicTransport_finite]
      exact Prod.ext rfl (Units.ext (Matrix.ext fun _ _ => finiteAdeleHom_one _))) g
theorem conjIdele_comp (σ τ : L ≃+* L) (x : IdeleGroup₃ L) : cjA σ (cjA τ x) = cjA (σ * τ) x := by
  have e := congrArg adelicDet (conjAdelicGL_comp σ τ (scA x))
  rw [adelicTransport_adelicScalar, adelicTransport_adelicScalar, adelicTransport_adelicScalar, adelicDet_adelicScalar_fin_one, adelicDet_adelicScalar_fin_one] at e
  rw [conjIdele_eq_conj, conjIdele_eq_conj, conjIdele_eq_conj, e]
theorem conjIdele_one (x : IdeleGroup₃ L) : cjA (1 : L ≃+* L) x = x := by
  have e := congrArg adelicDet (conjAdelicGL_one (scA x))
  rw [adelicTransport_adelicScalar, adelicDet_adelicScalar_fin_one, adelicDet_adelicScalar_fin_one] at e
  rw [conjIdele_eq_conj, e]
def cjC (σ : L ≃+* L) (χ : Hecke L) : Hecke L :=
  ⟨χ.χ.comp (cjH σ), χ.cont.comp (continuous_conjIdeleHom σ), fun a => by
    rw [MonoidHom.comp_apply, conjIdeleHom_principal, χ.triv]⟩
theorem val_conj_heckeChar (σ : L ≃+* L) (χ : Hecke L) {v : AdelicSymplecticBasics.Pl L} (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc v)) :
    val (cjC σ χ) (plE σ v) = val χ v := by
  have q : SymplecticTransfer.qv v = SymplecticTransfer.qv (plE σ v) := (Over.residue_card_eq_of_over (over_placeTransport σ v))
  have n : ‖(Units.map (completionTransportEquiv σ v).toRingHom.toMonoidHom (SymplecticTransfer.unif (plE σ v))).val‖ = SymplecticTransfer.qv v ^ (-(1 : ℤ)) := by
    show ‖completionTransportEquiv σ v (SymplecticTransfer.unif (plE σ v)).val‖ = _
    rw [norm_completionTransportEquiv, SymplecticTransfer.norm_unif, q, zpow_neg_one]
  have e : (cjC σ χ).χ (localIdeleEmbedding₂ (plE σ v) (SymplecticTransfer.unif (plE σ v))) = χ.χ (AutomorphicRepresentationsGL.cjI σ (localIdeleEmbedding₂ (plE σ v) (SymplecticTransfer.unif (plE σ v)))) := rfl
  rw [val, val, e, conjIdele_localEmbedding₂, ← Hecke.loc_apply, ← Hecke.loc_apply, u.val n, zpow_one]
end
end NonSolubleDescent.SatakeConjugation
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SatakeConjugation
theorem auA (I : AutomorphicTensorProduct.In) : AuA := fun k _ => by
  refine ⟨fun A => ⟨(sph_ev I A).mono fun v s h => ?_, (sph_ev I A).mono fun v s => card_isobaricSatake_of_spherical I s, isobaricSatake_dual I A,
    fun χ => isobaricSatake_twist₃ I χ A⟩, fun χ => ⟨sat_o1 χ, (Hecke.unitary_iff χ).symm, fun χ' h => val_inj h⟩, rk1,
    fun π u => ⟨u.dual, π.f.dual_dual, fun χ h => u.tw ((Hecke.unitary_iff χ).2 h), cen I π u⟩,
    fun k' _ σ π u => transp I σ π u, fun σ π => ⟨fun u => ArthurClozelStrongLifting.unitary_cj_of_unitary u σ, isobaricSatake_conj I σ π⟩⟩
  obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 h
  exact SupportCharacterSeparation.sat_ne I.glob _ π.2 (s π hπ) 0 m rfl
theorem hCj : HCj := fun k _ σ χ => ⟨cjC σ χ, fun x => by
    rw [conjIdele_eq_conj]; rfl, (LocalCoefficients.BaseChangeRankOne.unr_ae χ).mono fun v u => by rw [below_eq_placeEquiv]; exact val_conj_heckeChar σ χ u,
  fun τ x => conjIdele_comp σ τ x, fun x => conjIdele_one x⟩
end NonSolubleDescent
end
end
