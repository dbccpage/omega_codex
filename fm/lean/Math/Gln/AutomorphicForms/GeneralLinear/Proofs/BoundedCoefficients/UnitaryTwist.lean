import Gln.AutomorphicForms.GeneralLinear.BoundedCoefficients.EigenvalueToEigenform
import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.InfinitesimalCharacterSpace
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.AdjointShift
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Recurrences.LinearIdentities

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedCoefficients_repU
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.InfinitesimalCharacterSpace GeneralLinearForms.Proofs₂.TemperedEverywhere_core GeneralLinearForms.Proofs₂.RecurrenceLinearIdentities GeneralLinearForms.Proofs₂.AdjointIdempotent

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {a b : G k n → ℂ}

theorem bc (h : IsBoundedAutomorphicScalarFixed a) : ∃ A : AdelicBoundedContinuous k n, ⇑A = a := by
  obtain ⟨C, hC⟩ := h.2.1
  exact ⟨.ofNormedAddCommGroup a h.1 C hC, rfl⟩

theorem bounded_class_right_translate (h : IsBoundedAutomorphicScalarFixed a) (y : G k n) : IsBoundedAutomorphicScalarFixed fun g => a (g * y) :=
  ⟨h.1.comp (continuous_id.mul continuous_const), h.2.1.imp fun _ e g => e _, fun γ g e => by simp only [mul_assoc, h.2.2.1 γ _ e], fun x g => by simp only [mul_assoc, h.2.2.2 x]⟩

theorem auxiliaryProperty {S : Finset (Pl k)} (h : IsBoundedAutomorphicScalarFixed a) (hb : b ∈ spn S a) : IsBoundedAutomorphicScalarFixed b := by
  induction hb using Submodule.span_induction with
  | mem x hx => obtain ⟨y, -, rfl⟩ := hx; exact bounded_class_right_translate h y
  | zero => exact ⟨continuous_const, ⟨0, fun g => by simp⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨C, hC⟩ := h1.2.1
    obtain ⟨D, hD⟩ := h2.2.1
    exact ⟨h1.1.add h2.1, ⟨C + D, fun g => norm_add_le_of_le (hC g) (hD g)⟩, fun γ g e => congrArg₂ (· + ·) (h1.2.2.1 γ g e) (h2.2.2.1 γ g e),
      fun x g => congrArg₂ (· + ·) (h1.2.2.2 x g) (h2.2.2.2 x g)⟩
  | smul c x _ h1 =>
    obtain ⟨C, hC⟩ := h1.2.1
    exact ⟨h1.1.const_smul c, ⟨‖c‖ * C, fun g => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _))⟩, fun γ g e => congrArg (c * ·) (h1.2.2.1 γ g e),
      fun x g => congrArg (c * ·) (h1.2.2.2 x g)⟩

theorem int (slz : SliceMeasureIntegration) (hn : 0 < n) (ha : IsBoundedAutomorphicScalarFixed a) (hb : IsBoundedAutomorphicScalarFixed b) : Integrable (fun g => a g * conj (b g)) (mu0 k n) := by
  have fin := (slz k n hn).1
  obtain ⟨A, rfl⟩ := bc ha
  obtain ⟨B, rfl⟩ := bc hb
  exact (A * star B).integrable _

theorem auxiliaryTransform (slz : SliceMeasureIntegration) (sa2 : KernelsHeckeCharacters.St_sa2) (hn : 0 < n) (ha : IsBoundedAutomorphicScalarFixed a) (hb : IsBoundedAutomorphicScalarFixed b) (y : G k n) : ip (fun g => a (g * y)) (fun g => b (g * y)) = ip a b := by
  have fin := (slz k n hn).1
  obtain ⟨A, rfl⟩ := bc ha
  obtain ⟨B, rfl⟩ := bc hb
  exact (sa2 k n A (star B) hn ha.1 ha.2.2.1 ha.2.2.2 (A.integrable _) (fun γ g h => congrArg conj (hb.2.2.1 γ g h)) fun x g => congrArg conj (hb.2.2.2 x g)).1 y

theorem inner_act_eq_sum_translate (slz : SliceMeasureIntegration) (sa2 : KernelsHeckeCharacters.St_sa2) (hn : 0 < n) (ha : IsBoundedAutomorphicScalarFixed a) (hb : IsBoundedAutomorphicScalarFixed b) (μ : G k n →₀ ℂ) :
    ip a (act μ b) = ∑ y ∈ μ.support, conj (μ y) * ip (fun g => a (g * y⁻¹)) b := by
  have e : ∀ y ∈ μ.support, conj (μ y) * ip (fun g => a (g * y⁻¹)) b = ∫ g, conj (μ y) * (a g * conj (b (g * y))) ∂mu0 k n := fun y _ => by
    rw [← auxiliaryTransform slz sa2 hn (bounded_class_right_translate ha _) hb y, integral_const_mul]
    simp only [mul_inv_cancel_right, ip]
  rw [Finset.sum_congr rfl e, ← integral_finsetSum _ fun y _ => (int slz hn ha (bounded_class_right_translate hb y)).const_mul _]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [act, Finsupp.sum, map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

omit [AdeleTopologyProperties k] in
theorem spt {S : Finset (Pl k)} (hs : a ∈ spn S b) {y} (hy : IsTrivialOffPlaces S y) : (fun g => a (g * y⁻¹)) ∈ spn S b := by
  have := act_mem_spn (ν := Finsupp.single y⁻¹ 1) (fun z hz => by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]
    exact ⟨by rw [map_inv, hy.1, inv_one], fun w hw => by rw [map_inv, hy.2 w hw, inv_one]⟩) hs
  rwa [show act (Finsupp.single y⁻¹ 1) a = fun g => a (g * y⁻¹) from funext fun g => by simp [act]] at this

theorem lin (slz : SliceMeasureIntegration) (hn : 0 < n) {u u' : G k n → ℂ} (hu : IsBoundedAutomorphicScalarFixed u) (hu' : IsBoundedAutomorphicScalarFixed u') (ha : IsBoundedAutomorphicScalarFixed a) (c : ℂ) : ip (c • u + u') a = c * ip u a + ip u' a := by
  unfold ip
  rw [← integral_const_mul, ← integral_add ((int slz hn hu ha).const_mul c) (int slz hn hu' ha)]
  refine congrArg _ (funext fun g => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem ipc : ip a b = conj (ip b a) := by
  unfold ip
  rw [← integral_conj]
  simp only [map_mul, Complex.conj_conj, mul_comm]

theorem ip0 : ip a 0 = 0 := by simp [ip]

theorem prj (slz : SliceMeasureIntegration) (sa2 : KernelsHeckeCharacters.St_sa2) (rz : LocalIntertwining.RieszRepresentationOnTranslates) (ipT : ClassAdmissibility.ClassInnerProductProperties) (clsp : LocalZetaFunction.ClassClosedUnderSpan) (C : AdelicAnalysis.AdelicGLComponentProperties k n) {hn : 0 < n} {h : IsCuspForm b} (v : Pl k)
    (hc : InCuspidalClass ⟨n, hn, b, h⟩ b) (ha : IsBoundedAutomorphicScalarFixed a) (hb : IsBoundedAutomorphicScalarFixed b) (hip : ip a b ≠ 0) {t} (ht : t ≠ 0) (hl : ∀ κ ∈ LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t, ∀ g, a (g * finitePlaceEmbedding v κ) = a g) :
    ∃ p, InCuspidalClass ⟨n, hn, b, h⟩ p ∧ InheritsLinearIdentities v a p := by
  obtain ⟨p, hp, e⟩ : ∃ p ∈ spn {v} b, ∀ u ∈ spn {v} b, ip u p = ip u a := rz k v ⟨n, hn, b, h⟩ b (fun u => ip u a) t hc ht (fun u hu u' hu' c => lin slz hn (auxiliaryProperty hb hu) (auxiliaryProperty hb hu') ha c)
    fun u hu κ hκ => by
      have := auxiliaryTransform slz sa2 hn (auxiliaryProperty hb hu) ha (finitePlaceEmbedding v κ)
      rwa [funext (hl κ hκ)] at this
  have hbs : b ∈ spn {v} b := Submodule.subset_span ⟨1, ⟨map_one _, fun _ _ => map_one _⟩, by simp⟩
  refine ⟨p, clsp k ⟨n, hn, b, h⟩ b p {v} hc hp ?_, fun μ hμ h0 => ?_⟩
  · rintro rfl
    exact hip (by rw [ipc, ← e b hbs, ip0, map_zero])
  · by_contra hq
    have hs : act μ p ∈ spn {v} b := act_mem_spn hμ hp
    have hqc : InCuspidalClass ⟨n, hn, b, h⟩ (act μ p) := clsp k ⟨n, hn, b, h⟩ b (act μ p) {v} hc hs hq
    refine (ipT k ⟨n, hn, b, h⟩ (act μ p) (act μ p) hqc hqc).2.2 ?_
    show ip (act μ p) (act μ p) = 0
    have : ip (act μ p) (act μ p) = ip (act μ p) (act μ a) := by
      rw [inner_act_eq_sum_translate slz sa2 hn (auxiliaryProperty hb hs) (auxiliaryProperty hb hp), inner_act_eq_sum_translate slz sa2 hn (auxiliaryProperty hb hs) ha]
      refine Finset.sum_congr rfl fun y hy => congrArg _ (e _ ?_)
      exact spt hs (hμ y hy)
    rw [this, h0, ip0]

theorem untwist_identification (L : AdelicAnalysis.IdeleLogNormProperties k) {v : Pl k} {u : ℝ} (h : InheritsLinearIdentities v (ClassicalMaassForms.tw u a) b) : InheritsLinearIdentities v a (ClassicalMaassForms.tw (-u) b) := fun μ hμ h0 => by
  have lm : ∀ g y : G k n, lnd (g * y) = lnd g + lnd y := fun g y => by unfold lnd; rw [map_mul, L.mul]
  have ev : ∀ (F : G k n → ℂ) g, act (Finsupp.onFinset μ.support (fun y => μ y * exp (-(u * lnd y * I))) fun y hy => Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hy)) F g =
      ∑ y ∈ μ.support, μ y * exp (-(u * lnd y * I)) * F (g * y) := fun F g => Finsupp.onFinset_sum _ fun _ => zero_mul _
  have := h _ (fun y hy => hμ y (Finsupp.support_onFinset_subset hy)) (funext fun g => by
    rw [ev]
    have : ∑ y ∈ μ.support, μ y * a (g * y) = 0 := congrFun h0 g
    show _ = (0 : ℂ)
    rw [← zero_mul (exp (u * lnd g * I)), ← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ClassicalMaassForms.tw, lm, exp_neg]; push_cast
    rw [mul_add, add_mul, exp_add]
    field_simp)
  funext g
  have e := congrFun this g
  rw [ev] at e
  show ∑ y ∈ μ.support, μ y * ClassicalMaassForms.tw (-u) b (g * y) = (0 : ℂ)
  rw [← zero_mul (exp (-(u * lnd g * I))), ← show _ = (0 : ℂ) from e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ClassicalMaassForms.tw, lm]; push_cast
  rw [show -(u : ℂ) * (lnd g + lnd y) * I = -(u * lnd y * I) + -(u * lnd g * I) by ring, exp_add]
  ring

theorem main : ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → ClassicalMaassForms.St_Etw → ClassicalMaassForms.GoodSpaceContainsEigenform → GodementJacquet.St_orth → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.St_sa2 → LocalIntertwining.RieszRepresentationOnTranslates → ClassAdmissibility.ClassInnerProductProperties → LocalZetaFunction.ClassClosedUnderSpan → BoundedCoefficients.UEigenvalueOnEigenform := by
  intro B hq tw e0 orth slz sa2 rz ipT clsp k _ _ f v i c hU
  have := B.adl k
  have C := B.cmp k f.n
  obtain ⟨w, h, u, -, ⟨_, hs, M, hM, hL⟩, -, -, z1, z2, hip⟩ := out2 B hq tw e0 orth f ∅ (fun _ => 0) (fun _ h => absurd h (Finset.notMem_empty _)) ⊤ good fun _ _ => trivial
  have c2 := (tw k _ u w).2.2.2.1 h
  have hC : InCuspidalClass ⟨f.n, f.pos, _, c2⟩ (ClassicalMaassForms.tw u w) := ⟨c2, hs.mono fun v ⟨r, r1, _⟩ => ⟨_, (tw k _ u w).2.2.2.2.2.2 v r r1, (tw k _ u w).2.2.2.2.2.2 v r r1⟩, M, hM, (tw k _ u w).2.2.2.2.2.1 M hL⟩
  obtain ⟨u1, u2, ϖ, hϖ, u3⟩ := hU
  obtain ⟨ε, N, hε, -, hN⟩ := C.nhd' ((gv v : G k f.n → _) ⁻¹' {x | ∀ g, f.φ (g * finitePlaceEmbedding v x) = f.φ g})
    ((C.cont.2.2 v).continuousAt.preimage_mem_nhds (u1.mem_nhds (by rw [map_one]; intro g; simp)))
  obtain ⟨p, ⟨p1, p2, M', -, p3⟩, hI⟩ := prj slz sa2 rz ipT clsp C v hC (bz B tw f.cusp z1) (bz B tw h z2) hip (N.isUnit.map (pv v)).ne_zero fun κ hκ g => by
    have n0 := LocalIntertwiningProjection.near_j C v N κ hκ
    have e1 := hN _ ⟨n0.1.trans hε.le, n0.2⟩ g
    rw [(C.jF v κ).2.1] at e1
    have e2 := (tw k f.n u fun _ => 1).2.2.2.2.2.1 N (fun _ _ _ => rfl) _ g n0
    simp only [ClassicalMaassForms.tw, one_mul] at e2 ⊢
    rw [e1, e2]
  have hI := untwist_identification (B.ln k) hI
  have t := tw k f.n (-u) p
  have fq : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  refine ⟨⟨f.n, f.pos, _, t.2.2.2.1 p1⟩, rfl, p2.mono fun x ⟨r, _, r2⟩ => ⟨_, t.2.2.2.2.2.2 x r r2⟩,
    GeneralLinearForms.GodementJacquet.LevelOpenStabiliser.open_of_lev C (B.bas k) v (t.2.2.2.2.2.1 M' p3), fun x => tr_id C hI _ (u2 x), ϖ, hϖ, fun g => ?_⟩
  rw [finsum_eq_sum_of_fintype]
  exact lin_id C hI Finset.univ _ c (fun g => by rw [← finsum_eq_sum_of_fintype]; exact u3 g) g

end GeneralLinearForms.Proofs₂.BoundedCoefficients_repU
