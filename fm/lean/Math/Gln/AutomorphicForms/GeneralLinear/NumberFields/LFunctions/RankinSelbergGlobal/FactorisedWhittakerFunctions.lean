import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.LocalComponent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.LieAlgebraAction

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.GodementJacquetLocalFactors.Model GeneralLinearForms.GodementJacquetLocalFactors.Comp GeneralLinearForms.Growth
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (IsSimpleVector)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant FactorsOverPlaces)
namespace FactorisedCuspSpace
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}

theorem fp (S : Finset (Pl K)) (A : G K n → ℂ) (W : ∀ u : Pl K, GLv u n → ℂ) (h : ∀ u ∈ S, ∀ g x, gv u g = 1 → A (g * finitePlaceEmbedding u x) = W u x * A g) : ∃ κ, FactorsOverPlaces S A W κ := by
  have C := adelicAnalysis_aux_three_holds K n
  choose r r1 r2 using fun (S : Finset (Pl K)) (g : G K n) => C.ex (glInfiniteComponent g) (fun u => if u ∈ S then 1 else gv u g) ((C.ae g).mono fun u e => by
    split_ifs; exacts [one_mem _, e])
  refine ⟨fun g => A (r S g), fun g => ?_, fun u hu x g => congrArg A (C.ext _ _ (by rw [r1, r1, map_mul, (C.jF u x).1, mul_one]) fun w => ?_)⟩
  · induction S using Finset.induction with
    | empty => rw [Finset.prod_empty, one_mul]; exact congrArg A (C.ext _ _ (r1 _ _).symm fun w => by simp [r2])
    | insert u S hu ih =>
      rw [ih fun w e => h w (Finset.mem_insert_of_mem e), Finset.prod_insert hu, mul_comm (W u _), mul_assoc, ← h u (Finset.mem_insert_self _ _) _ _ (by simp [r2])]
      refine congrArg (_ * A ·) (C.ext _ _ (by rw [map_mul, r1, r1, (C.jF u _).1, mul_one]) fun w => ?_)
      rw [map_mul, r2, r2]
      by_cases e : w = u
      · subst e; simp [hu, (C.jF w _).2.1]
      · simp [e, (C.jF u _).2.2 w e]
  · rw [r2, r2]
    split_ifs with e
    · rfl
    · rw [map_mul, (C.jF u x).2.2 w (fun d => e (d ▸ hu)), mul_one]
theorem smooth_rightTranslate₂ {φ : AdelicBoundedContinuous K n} (s : IsSmoothVector₃ φ) (g) : IsSmoothVector₃ (RightTranslationOperator₂ g φ) := by
  have R := smooth_vectors_aux_one K n
  have e : glInfiniteComponent ((jE (glInfiniteComponent g))⁻¹ * g) = 1 := by rw [map_mul, map_inv, ((adelicAnalysis_aux_three_holds K n).jE _).1, inv_mul_cancel]
  have := ((s_lie K).sm _ _ (R.sm (RightTranslationOperator₂ ((jE (glInfiniteComponent g))⁻¹ * g)) φ (fun y => by rw [← R.mul.2, ← R.mul.2, RootExchange₄.commute_archEmbedding e]) s).1).2.1 (glInfiniteComponent g)
  rwa [← ContinuousLinearMap.mul_apply, ← R.mul.2, mul_inv_cancel_left] at this

variable [AdeleTopologyProperties K] {f : Form K}
theorem component {ψ M} (cψ : InCuspidalClass f ψ) (le : ‖pv v M.val‖ ≤ 1) (sm : IsSimpleVector v M ψ) : ∃ π : Representation ℂ (GLv v f.n) (spn {v} ψ), IsComponent f π (spn {v} ψ).subtype := by
  let W : Subrepresentation (reg v f.n) := ⟨spn {v} ψ, fun h x hx => Proofs₂.LocalZetaSesquilinearForm.translate_mem_translateSpan _ _ _ _ (on_jFin h) hx⟩
  refine ⟨W.toRepresentation, ?_, fun _ _ _ => rfl, fun x hx => s_LocalZetaFunction_classClosedUnderSpan K f ψ _ _ cψ x.2 fun e => hx (Subtype.ext e)⟩
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · have : (⟨ψ, self_mem ψ⟩ : W.toSubmodule) ∈ (⊤ : Subrepresentation W.toRepresentation).toSubmodule := Submodule.mem_top
    rw [← e] at this
    exact cψ.1.ne (congrArg Subtype.val this)
  · refine or_iff_not_imp_left.2 fun hU => Subrepresentation.ext (top_unique fun y _ => ?_)
    obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff U.toSubmodule).1 fun e => hU (Subrepresentation.ext e)
    have le' : spn {v} x.1 ≤ U.toSubmodule.map (Submodule.subtype _) := Submodule.span_le.2 (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, U.apply_mem_toSubmodule (gv v z) hx, funext fun g => show x.1 (g * finitePlaceEmbedding v (gv v z)) = _ by rw [← eq_jFin hz]⟩)
    obtain ⟨y', hy', e⟩ := le' (Proofs₂.LevelMeanOnSpan.translateSpan_le_of_mem _ _ _
      (s_LocalZetaFunction_St_irr K v f ψ M cψ le sm x.1 x.2 fun e => x0 (Subtype.ext e)) y.2)
    exact Subtype.ext e ▸ hy'
theorem mem_model {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv v f.n) V} {i} (c : IsComponent f π i) {ψ : AddChar (kv v) ℂ} (e : K)
    (hψ : ∀ x, ψ x = psi (algebraMap K _ e * ev v x)) {g} (hg : gv v g = 1) (x : V) (a : ℂ) (y) : (fun h => a * co e 0 (i x) (g * finitePlaceEmbedding v (h * y))) ∈ whittakerModel π ψ := by
  have bc x : ∃ φ : AdelicBoundedContinuous K f.n, ⇑φ = i x := by
    by_cases h : x = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨h, -⟩ := c.cl x h
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨.ofNormedAddCommGroup _ h.cont C hC, rfl⟩
  choose b hb using bc
  have cu x (h : x ≠ 0) : IsCuspidalFunction₂ (b x) := hb x ▸ (adelicAnalysis_cusp_holds K _ _).1 (c.cl x h).1
  have C := s_Rw_St_co1 K f.n e
  obtain ⟨L, -, hL⟩ := C.clm 0
  let Λ : Module.Dual ℂ V := ⟨⟨fun x => L (b x) g, fun x y => by rw [show b (x + y) = b x + b y by ext; simp [hb]]; simp⟩,
    fun a x => by dsimp only; rw [show b (a • x) = a • b x by ext; simp [hb]]; simp⟩
  have hΛ h x : Λ (π h x) = co e 0 (b x) (g * finitePlaceEmbedding v h) := by
    rw [← C.rt, hb, ← funext (c.comm h x), ← hb, ← hL]; rfl
  refine ⟨Λ, a • π y x, fun u x un => ?_, funext fun h => by rw [WeightedShifting.coef, map_smul, map_smul, ← Module.End.mul_apply, ← map_mul π, hΛ, hb, smul_eq_mul]⟩
  by_cases x0 : x = 0
  · simp [x0]
  obtain ⟨u1, u2⟩ := Proofs₂.LocalZetaIntegral.unipotent_localEmbedding₂ (adelic_analysis_basis_statement K) v un
  rw [hΛ, Comp.comm hg, ((s_Rw_St_co2 K f.n e (b x) (cu x x0).1 0).2.1) _ _ ⟨u1, fun a b h e => (u1 a b (by omega)).trans (ite_eq_right e)⟩, u2, hψ, ← hL]
  rfl
end FactorisedCuspSpace
open FactorisedCuspSpace

theorem factorisedWhittakerSpace₂ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : FactorisedWhittakerSpace K := by
  intro L hL f S a c hp hU
  have C := adelicAnalysis_aux_three_holds K f.n
  have B := adelic_analysis_basis_statement K
  have C1 := s_Rw_St_co1 K f.n c.val
  have c0 : (c.val : K) ≠ 0 := Int.cast_ne_zero.2 c.ne_zero
  obtain ⟨T, -, hT⟩ := C1.clm 0
  have Tr : ∀ φ y g, T (RightTranslationOperator₂ y φ) g = T φ (g * y) := fun φ y g => by rw [hT, hT]; exact C1.rt 0 φ y g
  obtain ⟨η, hη, ce, sat⟩ := (adelic_analysis_character_statement K).1 f
  have sp := fun S' M => smooth_vectors_aux_two K f.n η S S' a M fun v e => (hp v e).1
  obtain ⟨b, hb⟩ := f.cusp.bdd
  have i0 : In η S a (BoundedContinuousFunction.ofNormedAddCommGroup f.φ f.cusp.cont b hb : AdelicBoundedContinuous K f.n) := ⟨(adelicAnalysis_cusp_holds K _ _).1 f.cusp, ce, hp⟩
  obtain ⟨g₀, h₀⟩ := Function.ne_iff.1 ((s_Rw_St_co4 K f.n _ _ c0 i0.1).2 fun e => f.cusp.ne (congrArg DFunLike.coe e))
  obtain ⟨M₀, φ₀, m0, i1, l0, s0, n0⟩ := s_Rk_St_smooth K f.n _ η S a _ g₀ i0 h₀
  have cl0 : InCuspidalClass f φ₀ := ⟨(adelicAnalysis_cusp_holds K _ _).2 φ₀.continuous i1.1 (fun z => ⟨_, i1.2.1 z⟩) ⟨_, φ₀.norm_coe_le_norm⟩ fun e => n0 (by
      rw [← hT, show φ₀ = 0 from DFunLike.coe_injective e, map_zero]; rfl),
    S.eventually_cofinite_notMem.mono fun v e => ⟨a v, hp v e, i1.2.2 v e⟩, M₀, ⟨m0.1, m0.2.1, fun _ e => absurd trivial e⟩, l0⟩
  obtain ⟨M₁, m1, lt, l1⟩ := s_EigenvectorFromZeros_St_levS K f.n S M₀ (Finsupp.single 1 1) m0 fun y e => by
    obtain rfl : y = 1 := by simpa using e
    exact ⟨map_one _, fun _ _ => map_one _⟩
  obtain ⟨ψ, mem, ψ0, l2, smp⟩ := s_GammaMultiplicativity_existsSimpleVectorAtPlaces K S f φ₀ M₁ cl0 (fun y g e => by simpa [act_single] using l1 φ₀ l0 y g e) lt
  have cl := s_LocalZetaFunction_classClosedUnderSpan K f _ ψ _ cl0 mem ψ0
  obtain ⟨φ, rfl, i2, s2⟩ : ∃ φ : AdelicBoundedContinuous K f.n, ⇑φ = ψ ∧ In η S a φ ∧ IsSmoothVector₃ φ := by
    obtain ⟨V, -, hV⟩ := (sp ∅ 1).1
    have hV' : ∀ φ : AdelicBoundedContinuous K f.n, In η S a φ ↔ φ ∈ V := fun φ => ((hV φ).trans (and_iff_left fun y g e => by
      rw [C.ext y 1 (Units.ext (by simpa [sub_eq_zero] using e.1)) fun v => by rw [e.2.1 v id, map_one], mul_one])).symm
    clear cl smp l2 ψ0
    induction mem using Submodule.span_induction with
    | mem _ h => obtain ⟨y, hy, rfl⟩ := h; exact ⟨RightTranslationOperator₂ y φ₀, rfl, ((sp ∅ 1).2 _).1 y hy.2 i1, smooth_rightTranslate₂ s0 y⟩
    | zero => exact ⟨0, rfl, (hV' _).2 V.zero_mem, DerivativeWords.smooth_zero_vector⟩
    | add _ _ _ _ p q =>
      obtain ⟨x, rfl, p, p'⟩ := p; obtain ⟨y, rfl, q, q'⟩ := q
      exact ⟨x + y, rfl, (hV' _).2 (V.add_mem ((hV' _).1 p) ((hV' _).1 q)), DerivativeWords.smoothVector_add₂ (s_lie K) p' q'⟩
    | smul z _ _ p => obtain ⟨x, rfl, p, p'⟩ := p; exact ⟨z • x, rfl, (hV' _).2 (V.smul_mem z ((hV' _).1 p)), DerivativeWords.smoothVector_smul₃ (s_lie K) p' z⟩
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨g, hg, ne⟩ := (s_Rw_St_base K f.n _ D S c0 hD).2 η a 1 φ i2 (fun v e z => by simpa [z] using (sat v _ (hp v e)).2) (fun e => ψ0 (congrArg DFunLike.coe e)) fun i =>
    ⟨map_one _, fun _ _ => map_one _, fun _ v e => by
      rw [← hU.2 D hD v e]; rcases Int.units_eq_one_or c with rfl | rfl <;> simp [rt]⟩
  rw [show dg (1 : Fin f.n → (Ad K)ˣ) = 1 from Units.ext diagonal_one, one_mul, ← hT] at ne
  obtain ⟨M, md, l3⟩ := Proofs₂.CuspFormAdmissibility₂.lev_tr B s_LocalZetaFunction_congruenceSubgroupConjugate S M₁ m1 φ l2 g hg
  obtain ⟨V, Vc, hV⟩ := (sp Set.univ M).1
  let W : ∀ u : Pl K, GLv u f.n → ℂ := fun u x => (T φ g)⁻¹ * T φ (finitePlaceEmbedding u x * g)
  let V' : Submodule ℂ (AdelicBoundedContinuous K f.n) :=
    { carrier := {φ | φ ∈ V ∧ ∀ u ∈ S, ∀ h x, gv u h = 1 → T φ (h * finitePlaceEmbedding u x) = W u x * T φ h}
      add_mem' := fun p q => ⟨V.add_mem p.1 q.1, fun u e h x d => by simp [p.2 u e h x d, q.2 u e h x d, mul_add]⟩
      zero_mem' := ⟨V.zero_mem, by simp⟩
      smul_mem' := fun z _ p => ⟨V.smul_mem z p.1, fun u e h x d => by simp [p.2 u e h x d, mul_left_comm z]⟩ }
  refine ⟨η, M, W, V', hη, md, ⟨?_, fun w p => ⟨((hV w).1 p.1).1.1.1, fun y => ⟨(hV _).2 ⟨((sp ∅ 1).2 _).1 _ (fun v _ => (C.jE y).2 v) ((hV w).1 p.1).1,
    ((sp _ M).2 _).2 y ((hV w).1 p.1).2⟩, fun u e h x d => ?_⟩⟩⟩, fun u e => ⟨?_, by simp [W, ne], fun κ k1 k2 x => ?_⟩,
    ⟨(T φ g)⁻¹ • RightTranslationOperator₂ g φ, ⟨V.smul_mem _ ((hV _).2 ⟨((sp ∅ 1).2 _).1 g hg i2, l3⟩), fun u e h x d => ?_⟩, DerivativeWords.smoothVector_smul₃ (s_lie K) (smooth_rightTranslate₂ s2 g) _, by rw [← hT, map_smul]; simp [Tr, ne]⟩,
    fun w p => ⟨((hV w).1 p.1).1, ((hV w).1 p.1).2, hT w ▸ fp S _ W p.2⟩⟩
  · refine Vc.inter (s₂ := {φ | ∀ u ∈ S, ∀ h x, gv u h = 1 → T φ (h * finitePlaceEmbedding u x) = W u x * T φ h}) ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  · rw [Tr, Tr, mul_assoc, ← Comp.comm ((C.jE y).2 u), ← mul_assoc, p.2 u e _ x (by rw [map_mul, d, (C.jE y).2 u, one_mul])]
  · obtain ⟨π, hπ⟩ := component cl (lt u e).le (smp u e)
    have d : gv u (g * (finitePlaceEmbedding u (gv u g))⁻¹) = 1 := by rw [map_mul, map_inv, (C.jF u _).2.1, mul_inv_cancel]
    refine ⟨_, π, hπ, ?_⟩
    convert mem_model hπ (c.val : K) (fun x => ?_) d ⟨φ, self_mem _⟩ (T φ g)⁻¹ (gv u g) using 2 with x
    · simp only [W, hT]
      rw [map_mul, ← mul_assoc, Comp.comm d, mul_assoc, inv_mul_cancel_right]; rfl
    · rw [AddChar.mulShift_apply, (hL u).1]
      refine congrArg psi (B.ext _ _ (by rw [map_mul, (B.ev u _).1, (B.ev u _).1, mul_zero]) fun w => ?_)
      by_cases d : w = u
      · subst d; rw [map_mul, (B.ev w _).2.1, (B.ev w _).2.1, map_intCast, map_intCast]
      · rw [map_mul, (B.ev u _).2.2 w d, (B.ev u _).2.2 w d, mul_zero]
  · have : RightTranslationOperator₂ (finitePlaceEmbedding u κ) (RightTranslationOperator₂ g φ) = RightTranslationOperator₂ g φ := BoundedContinuousFunction.ext fun z => l3 _ z ⟨by simp [(C.jF u κ).1], fun _ e => absurd trivial e, fun w => by
      by_cases d : w = u
      · subst d; rw [(C.jF w κ).2.1]; exact ⟨k1, k2⟩
      · rw [(C.jF u κ).2.2 w d]; exact ⟨one_mem _, by simp⟩⟩
    simp only [W, map_mul, ← Tr, this]
  · obtain ⟨w₁, κ₁, F⟩ := s_LocalZetaFunction_St_fk1 K u f φ M₁ cl (lt u e).le (smp u e)
    obtain ⟨w, κ, F1, F2⟩ := s_LocalZetaFunction_factorizationUnderCharacterScaling K u _ _ φ _ _ c0 φ.continuous i2.1.1 F
    have F3 : ∀ h, κ (h * (finitePlaceEmbedding u x * g)) = κ (h * g) := fun h => by rw [Proofs₂.CuspFormAdmissibility₂.cj C, ← mul_assoc, F2]
    have F4 := F3 1
    simp only [← hT, one_mul] at F1 F4
    simp only [W, map_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Tr, mul_assoc h]
    field_simp
    simp only [F1, F3, F4, map_mul, d, one_mul]
    ring

end GeneralLinearForms.Pairs
