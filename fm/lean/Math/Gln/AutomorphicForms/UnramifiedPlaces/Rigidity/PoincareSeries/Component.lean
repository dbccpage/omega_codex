import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.PoincareSeries.Series
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHaarMeasure

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear cv)
open GeneralLinearForms.Steinberg.Base
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.Arcs (Bump muAt)
namespace PoincareLemmaSymmetricSpace
variable {n r : ℕ} {w : Pl ℚ}

theorem lift {f : Fn n} (h : Bc f) : ∃ b : AdelicBoundedContinuous ℚ n, ⇑b = f := ⟨.ofNormedAddCommGroup f h.cont _ h.bdd.choose_spec, rfl⟩
theorem whittaker_sub₂ {f f' : Fn n} (h : Bc f) (h' : Bc f') : whittakerFunction (f - f') = whittakerFunction f - whittakerFunction f' := by
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 ℚ n 1).clm 0
  obtain ⟨F, rfl⟩ := lift h
  obtain ⟨F', rfl⟩ := lift h'
  have := hL (F - F')
  rw [map_sub, BoundedContinuousFunction.coe_sub, hL, hL] at this
  exact this.symm
theorem whittakerFunction_continuous {f : Fn n} (h : Bc f) : Continuous (whittakerFunction f) := by
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 ℚ n 1).clm 0
  obtain ⟨F, rfl⟩ := lift h
  have := (L F).continuous
  rwa [hL] at this
theorem whittaker_mul_jFin_inv_of_Fx {U : Set (AdicGeneralLinear w n)} {ψ : Fn n} (h : IsFixedByLocalSet w U ψ) {x : AdicGeneralLinear w n} (hx : x ∈ U) (g : G ℚ n) : whittakerFunction ψ (g * (finitePlaceEmbedding w x)⁻¹) = whittakerFunction ψ g := by
  have := (s_Rw_St_co1 ℚ n 1).rt 0 ψ (finitePlaceEmbedding w x) (g * (finitePlaceEmbedding w x)⁻¹)
  rw [show (fun g => ψ (g * finitePlaceEmbedding w x)) = ψ from funext (h x hx), inv_mul_cancel_right] at this
  exact this
theorem petersson_eq_conj (f f' : Fn n) : ip f' f = conj (ip f f') := by
  rw [ip, ip, ← integral_conj]
  simp only [map_mul, conj_conj, mul_comm]
theorem petersson_smul_right (c : ℂ) (f f' : Fn n) : ip f (c • f') = conj c * ip f f' := by
  rw [ip, ip, ← integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm (conj c)]
theorem eq_of (A : HilbertSpaceProperties n) {a b : Fn n} (ha : Fa a) (hb : Fa b) (h : ip (a - b) a = ip (a - b) b) : a = b := by
  obtain ⟨E, hE⟩ := A.emb
  obtain ⟨fd, e, -, -⟩ := hE (-1) b a hb ha
  rw [show (-1 : ℂ) • b + a = a - b by rw [neg_one_smul, neg_add_eq_sub]] at fd e
  rw [(hE 0 _ _ fd ha).2.2.1, (hE 0 _ _ fd hb).2.2.1, ← sub_eq_zero, ← inner_sub_left] at h
  rw [neg_one_smul, neg_add_eq_sub] at e
  rw [← e, inner_self_eq_zero] at h
  exact sub_eq_zero.1 (A.zero _ fd (by rw [(hE 0 _ _ fd fd).2.2.2, h, norm_zero]))
theorem act_map {H H' : Type} [Group H'] (j : H → H') (μ : H →₀ ℂ) (f : H' → ℂ) (g : H') :
    act (μ.mapDomain j) f g = μ.sum fun y c => c * f (g * j y) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem loc_actAt (A : HilbertSpaceProperties n) (μ : AdicGeneralLinear w n →₀ ℂ) {f : Fn n} (hf : Bc f) (g : G ℚ n) : loc w (actAt w μ f) g = act μ (loc w f g) := by
  funext x
  show whittakerFunction (act (μ.mapDomain (finitePlaceEmbedding w)) f) (g * finitePlaceEmbedding w x) = μ.sum fun y c => c * whittakerFunction f (g * finitePlaceEmbedding w (x * y))
  rw [(A.op _ _ _ (A.opAct _)).whittakerFunctionComm f hf, act_map]
  simp only [map_mul, mul_assoc]
theorem fixedAt_actAt {v : Pl ℚ} (e : v ≠ w) {U : Set (AdicGeneralLinear v n)} (μ : AdicGeneralLinear w n →₀ ℂ) {f : Fn n} (hf : IsFixedByLocalSet v U f) : IsFixedByLocalSet v U (actAt w μ f) := fun k hk g => by
  rw [actAt, act_map, act_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  beta_reduce
  rw [mul_assoc g, ← (comm_jFin (((adelicAnalysis_aux_three_holds ℚ n).jF w y).2.2 v e) k).eq, ← mul_assoc g, hf k hk]
theorem fixedAt_const_smul {U : Set (AdicGeneralLinear w n)} (a : ℂ) {f : Fn n} (hf : IsFixedByLocalSet w U f) : IsFixedByLocalSet w U (a • f) := fun k hk g => congrArg (a * ·) (hf k hk g)
theorem fixedAt_sub {U : Set (AdicGeneralLinear w n)} {f f' : Fn n} (hf : IsFixedByLocalSet w U f) (hf' : IsFixedByLocalSet w U f') : IsFixedByLocalSet w U (f - f') :=
  fun k hk g => congrArg₂ (· - ·) (hf k hk g) (hf' k hk g)
theorem smoothing_isAdmissibleOperator (A : HilbertSpaceProperties n) {β : BumpFunctionData n} (hβ : Bump β) : ∃ Ω L, (∀ x ∈ Ω, ∀ v, gv v x = 1) ∧ OperatorProperties Ω L (sm β) := by
  obtain ⟨L, hL⟩ := A.opInf β hβ |((1 - n : ℂ) / 2).re|
  exact ⟨_, L, fun x hx v => hx.1 v (Set.notMem_empty v), A.op _ _ _ (hL β _ hβ (fun _ => le_rfl) le_rfl)⟩
theorem fixedAt_smoothing_of_bump (A : HilbertSpaceProperties n) {β : BumpFunctionData n} (hβ : Bump β) {U : Set (AdicGeneralLinear w n)} {f : Fn n} (hf : IsFixedByLocalSet w U f) : IsFixedByLocalSet w U (sm β f) := fun k hk g => by
  obtain ⟨Ω, L, h, O⟩ := smoothing_isAdmissibleOperator A hβ
  rw [O.right _ fun x hx => comm_jFin (h x hx w) k, show (fun g => f (g * finitePlaceEmbedding w k)) = f from funext (hf k hk)]
theorem isSph (H : St_local) {π : Class (r + 1)} (C : CuspidalClassProperties π) (hw : π.sat w ≠ 0) {χ : Fn (r + 1)} (h : π.Has χ) (hs : Sph w χ) {g : G ℚ (r + 1)}
    (hg : gv w g = 1) : IsSph w (π.sat w) (loc w χ g) := by
  refine (H.wh w r χ g h.toAu hg).2 _ ?_
  by_cases e : χ = 0
  · subst e
    exact ⟨(C.unit w).2 hw, hs, fun ϖ _ i _ g => by simp [hecke]⟩
  · exact π.sph w χ e h hs

theorem has_sub {π : Class n} (C : CuspidalClassProperties π) {a b : Fn n} (ha : π.Has a) (hb : π.Has b) : π.Has (a - b) := by
  obtain ⟨V, hV⟩ := C.sub
  exact (hV _).1 (V.sub_mem ((hV _).2 ha) ((hV _).2 hb))
theorem has_smul {π : Class n} (C : CuspidalClassProperties π) (c : ℂ) {a : Fn n} (ha : π.Has a) : π.Has (c • a) := by
  obtain ⟨V, hV⟩ := C.sub
  exact (hV _).1 (V.smul_mem c ((hV _).2 ha))
theorem gv_cyc_eq_cyc : gv w (cyc r : G ℚ (r + 1)) = cyc r := by
  rw [cyc, cyc, map_mul, gv, Proofs₂.LongWeylElement.map_longElement, Proofs₂.BandIdentityComparison.map_up, Proofs₂.LongWeylElement.map_longElement]
theorem up_col {x : AdicGeneralLinear w r} (h : x ∈ KO w r) (m : ℕ) : up r.le_succ x ∈ lastColumnCongruence w (r + 1) m := by
  refine ⟨Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact w x h, fun i j e => ?_⟩
  have z (b : Fin r) : inc (w.adicCompletion ℚ) (r + 1) r j b = 0 := ite_eq_right (by have := b.2; omega)
  have : (up r.le_succ x).val - 1 = inc (w.adicCompletion ℚ) (r + 1) r * (x.val - 1) * (inc (w.adicCompletion ℚ) (r + 1) r)ᵀ :=
    add_sub_cancel_left _ _
  rw [this, Matrix.mul_apply]
  simp [z]
theorem unit_one (H : St_local) : Steinberg.unit w (KO w n : Set (AdicGeneralLinear w n)) 1 = 1 := by
  have h : ∃ y : AdicGeneralLinear w n, Uni y ∧ y⁻¹ * 1 ∈ (KO w n : Set (AdicGeneralLinear w n)) := ⟨1, fun _ _ _ => Matrix.one_apply, by simp⟩
  have k : h.choose ∈ KO w n := (KO w n).inv_mem_iff.1 (mul_one h.choose⁻¹ ▸ h.choose_spec.2)
  have add (x y : w.adicCompletion ℚ) (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 := (((adelic_analysis_basis_statement ℚ).nrm w x).2.2 y).2.trans (max_le a b)
  have le : ‖sup 0 h.choose‖ ≤ 1 := by
    refine Finset.sum_induction _ (‖·‖ ≤ 1) add (by simp) fun a _ => Finset.sum_induction _ (‖·‖ ≤ 1) add (by simp) fun b _ => ?_
    split_ifs
    exacts [(((adelicAnalysis_aux_three_holds ℚ n).ko w _).1 k a b).1, by simp]
  have := (H.dual w 1).2 (by simp) _ le
  rw [one_mul] at this
  exact (dite_eq_left h).trans this

theorem exists_narrow (A : HilbertSpaceProperties n) {φ F : Fn n} (hφ : Fa φ) (hF : Fa F) (ne : ip φ F ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ β, Narrow ε β ∧ ip φ (sm β F) ≠ 0 := by
  have := A.fin
  obtain ⟨β, -, nar, op, lim⟩ := A.existsApproximateIdentity
  obtain ⟨B, hB⟩ := hφ.bdd
  obtain ⟨L, hL⟩ := hF.bdd
  have t : Tendsto (fun i => ip φ (sm (β i) F)) atTop (𝓝 (ip φ F)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B * L)
      (fun i => (hφ.cont.mul (continuous_conj.comp (((A.op _ _ _ (op i)).keep F).2.2.1 hF).cont)).aestronglyMeasurable) (integrable_const _)
      (fun i => .of_forall fun g => ?_) (.of_forall fun g => ((continuous_conj.tendsto _).comp (lim F hF.cont g)).const_mul _)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hB g) (((A.op _ _ _ (op i)).le F g L ((norm_nonneg _).trans (hL g)) fun x _ => hL _).trans_eq (one_mul L)) (norm_nonneg _)
      ((norm_nonneg _).trans (hB g))
  obtain ⟨i, a, b⟩ := ((nar ε hε).and (t.eventually_ne ne)).exists
  exact ⟨_, a, b⟩

variable (w) in
def lam (f ψ : Fn (r + 1)) : ℂ := ∫ g, conj (f g) * whittakerFunction ψ (cyc r * g * (finitePlaceEmbedding w (gv w g))⁻¹) ∂Measure.haar

theorem lam_cut (H : St_local) {f ψ : Fn (r + 1)} (hf : IsContinuousCompactSupport₆ f) (sp : Sph w f) (ko : ∀ g, f g ≠ 0 → gv w g ∈ KO w (r + 1)) (hψ : Bc ψ) {m : ℕ}
    (fx : IsFixedByLocalSet w (lastColumnCongruence w (r + 1) m) ψ) :
    ∫ g, conj (if gv w g ∈ lastColumnCongruence w (r + 1) m then f g else 0) * whittakerFunction ψ (cyc r * g) ∂Measure.haar = vol (lastColumnCongruence w (r + 1) m) * lam w f ψ := by
  have C := adelicAnalysis_aux_three_holds ℚ (r + 1)
  have c1 := C.cont.2.2 w
  have spl : MeasurePreserving (fun p : G ℚ (r + 1) × AdicGeneralLinear w (r + 1) => p.1 * finitePlaceEmbedding w p.2)
    ((Measure.haar.restrict (gv w ⁻¹' (KO w (r + 1) : Set (AdicGeneralLinear w (r + 1))))).prod (muAt (r + 1) w)) .haar := Arcs.LocalHaarMeasure.split
  have ok : IsOpen (KO w (r + 1) : Set (AdicGeneralLinear w (r + 1))) := RamanujanBound.Cusp.Bounded.isOpen_maximalCompact
  have int : Integrable (fun g => conj (f g) * whittakerFunction ψ (cyc r * g * (finitePlaceEmbedding w (gv w g))⁻¹)) Measure.haar :=
    ((continuous_conj.comp hf.1).mul ((whittakerFunction_continuous hψ).comp ((continuous_const_mul _).mul ((cont_jFin w).comp c1).inv))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (hf.2.comp_left (g := conj) (map_zero _)))
  refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_)) (cut (gv w) (finitePlaceEmbedding w) c1.measurable (fun x => (C.jF w x).2.1) (KO w (r + 1)) ok.measurableSet
    (lastColumnCongruence_open_subgroup H w (r + 1) m).1.measurableSet (fun x hx => hx.1) spl int (fun g e => ko g fun c => e (by rw [c, map_zero, zero_mul])) fun x hx g => ?_)
  · beta_reduce
    split_ifs with e
    · rw [whittaker_mul_jFin_inv_of_Fx fx e]
    · rw [map_zero, zero_mul]
  · simp only [sp x hx g, map_mul, (C.jF w x).2.1, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]

theorem normal (H : St_local) (A : HilbertSpaceProperties (r + 1)) {π : Class (r + 1)} (C : CuspidalClassProperties π) {ν : AdicGeneralLinear w r →₀ ℂ} (hw : π.sat w ≠ 0) (hν : Normaliser w (π.sat w) ν)
    (N : NormalizationProperties π w ν) {m : ℕ} (hm : ∀ φ, π.Has φ → Sph w φ → IsFixedByLocalSet w (lastColumnCongruence w (r + 1) m) (blockAction w ν φ)) {ξ : Fn (r + 1)} (h : π.Has ξ)
    (fx : IsFixedByLocalSet w (lastColumnCongruence w (r + 1) m) ξ) (h0 : ∀ d, π.Has d → IsFixedByLocalSet w (lastColumnCongruence w (r + 1) m) d → (∀ g, gv w g = 1 → loc w d g (cyc r) = 0) → ip d ξ = 0) :
    ∃ χ, π.Has χ ∧ Sph w χ ∧ (∀ v ≠ w, Sph v ξ → Sph v χ) ∧ blockAction w ν χ = ξ := by
  obtain ⟨μ, sp, e⟩ := N.sph ξ h
  have h1 : π.Has (actAt w μ ξ) := (C.keep ξ h).2.1 _
  have h2 : π.Has (blockAction w ν (actAt w μ ξ)) := (C.keep _ h1).2.1 _
  have hd := has_sub C h h2
  have fd := fixedAt_sub fx (hm _ h1 sp)
  have z g (hg : gv w g = 1) : loc w (ξ - blockAction w ν (actAt w μ ξ)) g (cyc r) = 0 := by
    have := hν.2 _ (isSph H C hw h1 sp hg) 1
    rw [map_one, mul_one, unit_one H, mul_one] at this
    have e1 : loc w (actAt w μ ξ) g 1 = loc w ξ g (cyc r) := by rw [← e g hg, loc, map_one, mul_one]
    have e2 : loc w (blockAction w ν (actAt w μ ξ)) g (cyc r) = loc w ξ g (cyc r) := (congrFun (loc_actAt A _ h1.toBc g) _).trans (this.trans e1)
    exact (congrFun (whittaker_sub₂ h.toBc h2.toBc) _).trans (sub_eq_zero.2 e2.symm)
  exact ⟨_, h1, sp, fun v hv => fixedAt_actAt hv μ,
    (eq_of A h.toFa h2.toFa ((h0 _ hd fd z).trans (N.orth _ _ hd h1 (fun x hx => fd _ (up_col hx m)) sp z).symm)).symm⟩
end PoincareLemmaSymmetricSpace
open PoincareLemmaSymmetricSpace

theorem s_component (H : St_local) (Hh : HilbertPeterssonConvolutionStatement) (Hc : St_class) (Hd : St_dec) (Hp : St_proj) (Hn : St_normal) : St_component := by
  intro r hr S P f π hf ⟨φ₁, h1, s1, ne⟩ w hw ν hν ε hε
  have A := Hh (r + 1) r.succ_pos
  have C := (Hc (r + 1) r.succ_pos).1 π
  have J := (adelicAnalysis_aux_three_holds ℚ (r + 1)).jF w
  obtain ⟨κ, κ0, hp⟩ := poincareSeriesProperty_of_hilbert Hh r hr
  obtain ⟨m₀, L, hs⟩ := s_series H r hr S P f hf
  have pf := Fa_poincareSeries hf.cc
  have n1 : ip φ₁ (poincareSeries₃ f) ≠ 0 := by
    rw [(hp f hf.cc).2.2.2.2 φ₁ h1.toFa]
    exact mul_ne_zero (ofReal_ne_zero.2 κ0.ne') ne
  have p0 : φ₁ ≠ 0 := fun e => n1 (by simp [ip, e])
  have sw : π.sat w ≠ 0 := fun e => by
    have := (π.sph w φ₁ p0 h1 (s1 w hw)).1
    rw [e, Multiset.card_zero] at this
    omega
  have N := Hn r hr π w ν sw hν
  obtain ⟨β₀, nar, n2⟩ := exists_narrow A h1.toFa pf n1 hε
  obtain ⟨β', b', -, adj⟩ := A.adjInf β₀ nar.1
  have adj' F ψ (hF : Fa F) (hψ : Fa ψ) : ip ψ (sm β₀ F) = ip (sm β' ψ) F := by rw [petersson_eq_conj (sm β₀ F), adj F ψ hF hψ, ← petersson_eq_conj]
  obtain ⟨Ω, L', hΩ, O⟩ := smoothing_isAdmissibleOperator A b'
  have fx m φ (D : Dec (sm β₀ (series w m f)) φ) v U (h : IsFixedByLocalSet v U (series w m f)) : IsFixedByLocalSet v U (φ π) :=
    (Hd _ r.succ_pos _ _ D).fix v U (fixedAt_smoothing_of_bump A nar.1 h) π
  have key m φ (D : Dec (sm β₀ (series w m f)) φ) ψ (h : π.Has ψ) (u : IsFixedByLocalSet w (lastColumnCongruence w (r + 1) m) ψ) :
      ip ψ (φ π) = vol (lastColumnCongruence w (r + 1) m) * (κ * lam w f (sm β' ψ)) := by
    have fa := (O.keep ψ).2.2.1 h.toFa
    rw [petersson_eq_conj (φ π), (Hd _ r.succ_pos _ _ D).innerProductComponentEq π ψ h, ← petersson_eq_conj, adj' _ _ (hs w hw m).1 h.toFa, mul_left_comm,
      ← lam_cut H hf.cc (hf.lvl.1 w hw) (fun g e => hf.off g e w hw) fa.toBc (fixedAt_smoothing_of_bump A b' u)]
    exact (hp _ (cut_cc H w m hf.cc)).2.2.2.2 _ fa
  have zero ψ (h : π.Has ψ) (z : ∀ g, gv w g = 1 → loc w ψ g (cyc r) = 0) : lam w f (sm β' ψ) = 0 := by
    have e g : whittakerFunction (sm β' ψ) (cyc r * g * (finitePlaceEmbedding w (gv w g))⁻¹) = 0 := by
      rw [O.whittakerFunctionComm ψ h.toBc]
      refine norm_le_zero_iff.1 ((O.le _ _ 0 le_rfl fun x hx => ?_).trans_eq (mul_zero _))
      have := z (cyc r * g * (finitePlaceEmbedding w (gv w g))⁻¹ * x * (finitePlaceEmbedding w (cyc r))⁻¹)
        (by simp only [map_mul, map_inv, fun y => (J y).2.1, hΩ x hx w, gv_cyc_eq_cyc, mul_inv_cancel_right, mul_one, mul_inv_cancel])
      rw [loc, inv_mul_cancel_right] at this
      rw [this, norm_zero]
    simp only [lam, e, mul_zero, integral_zero]
  obtain ⟨m₁, hm⟩ := N.fix
  have nf m (le : m₁ ≤ m) φ (D : Dec (sm β₀ (series w m f)) φ) (c : ℂ) :=
    normal H A C sw hν N (m := m) (fun φ a b x hx => hm φ a b x (lastColumnCongruence_antitone w le hx)) (has_smul C c (D.1 π))
      (fixedAt_const_smul c (fx m φ D w _ (hs w hw m).2.2.2.2.1)) fun d a b z => by rw [petersson_smul_right, key m φ D d a b, zero d a z, mul_zero, mul_zero, mul_zero]
  obtain ⟨φ', D'⟩ := Hp _ r.succ_pos _ β₀ (hs w hw m₁).1 (hs w hw m₁).2.1 (hs w hw m₁).2.2.1 nar.1
  obtain ⟨φ₀, h0, sp, off, e⟩ := nf m₁ le_rfl φ' D' (vol (lastColumnCongruence w (r + 1) m₁) : ℂ)⁻¹
  have k1 ψ (h : π.Has ψ) (u : IsFixedByLocalSet w (lastColumnCongruence w (r + 1) m₁) ψ) : ip ψ (blockAction w ν φ₀) = κ * lam w f (sm β' ψ) := by
    rw [e, petersson_smul_right, key m₁ φ' D' ψ h u, map_inv₀, conj_ofReal, inv_mul_cancel_left₀ (ofReal_ne_zero.2 (lastColumnCongruence_open_subgroup H w (r + 1) m₁).2.2)]
  refine ⟨β₀, φ₀, nar, fun z => n2 ?_, h0, fun v hv => ?_, (eventually_ge_atTop m₁).mono fun m le φ D => ?_⟩
  · have k := k1 φ₁ h1 fun x hx => s1 w hw x hx.1
    have z' : ip φ₁ (blockAction w ν φ₀) = 0 := by simp [ip, blockAction, actAt, act, z]
    rw [adj' _ _ pf h1.toFa, (hp f hf.cc).2.2.2.2 _ ((O.keep φ₁).2.2.1 h1.toFa), ← z', k, lam]
    congr 2
    funext g
    by_cases c : f g = 0
    · rw [c, map_zero, zero_mul, zero_mul]
    · rw [whittaker_mul_jFin_inv_of_Fx (fixedAt_smoothing_of_bump A b' (s1 w hw)) (hf.off g c w hw)]
  · by_cases c : v = w
    · exact c ▸ sp
    · exact off v c (fixedAt_const_smul _ (fx m₁ φ' D' v _ ((hs w hw m₁).2.2.2.1.2.2 v (by simp [c, hv]))))
  · obtain ⟨χ, a, b, -, e'⟩ := nf m le φ D 1
    rw [one_smul] at e'
    have h3 : π.Has (blockAction w ν φ₀) := (C.keep _ h0).2.1 _
    have h2 := has_smul C (vol (lastColumnCongruence w (r + 1) m) : ℂ) h3
    have hd := has_sub C (D.1 π) h2
    have f1 := hm χ a b
    rw [e'] at f1
    have fd := fixedAt_sub f1 (fixedAt_const_smul (vol (lastColumnCongruence w (r + 1) m) : ℂ) (hm φ₀ h0 sp))
    refine eq_of A (D.1 π).toFa h2.toFa ?_
    rw [key m φ D _ hd fun x hx => fd x (lastColumnCongruence_antitone w le hx), petersson_smul_right, k1 _ hd fd, conj_ofReal]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
