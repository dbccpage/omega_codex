import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.DescendedForm
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.BigOperators.Field
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.SmoothVectors
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.DescentPointStabiliser
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.FreeActionOrbitIntegrals
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
namespace SmoothVectorCosetAverage
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
section top
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {j : ℕ}
theorem continuous_matrixPart₄ : Continuous (mt : X A j → Matrix (Fin j) (Fin j) A) :=
  continuous_matrix fun a b => continuous_apply _
theorem cont_rw : Continuous (rw : X A j → Fin j → A) := continuous_pi fun a => continuous_apply _
theorem cont_cl : Continuous (cl : X A j → Fin j → A) := continuous_pi fun a => continuous_apply _
theorem cont_mk {Z : Type} [TopologicalSpace Z] {g : Z → Matrix (Fin j) (Fin j) A} {a b : Z → Fin j → A}
    (hg : Continuous g) (ha : Continuous a) (hb : Continuous b) : Continuous fun z => (mk (g z) (a z) (b z) : X A j) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨p, q⟩ | p | p
  · exact hg.matrix_elem p q
  · exact (continuous_apply p).comp ha
  · exact (continuous_apply p).comp hb
theorem mk_eta (p : X A j) : mk (mt p) (rw p) (cl p) = p := by
  funext i
  rcases i with ⟨a, b⟩ | a | a <;> rfl
theorem matrixPart_mk₃ (g : Matrix (Fin j) (Fin j) A) (a b : Fin j → A) : mt (mk g a b : X A j) = g := rfl
theorem rw_mk (g : Matrix (Fin j) (Fin j) A) (a b : Fin j → A) : rw (mk g a b : X A j) = a := rfl
theorem cl_mk (g : Matrix (Fin j) (Fin j) A) (a b : Fin j → A) : cl (mk g a b : X A j) = b := rfl
end top
theorem tsupport_subset_of_isLocallyConstant {A : Type} [TopologicalSpace A] {f : A → ℂ} (h : IsLocallyConstant f) : tsupport f ⊆ {x | f x ≠ 0} := by
  have : IsClosed (Function.support f) := by
    have e : Function.support f = (f ⁻¹' {0})ᶜ := by ext; simp
    rw [e]
    exact (h.isOpen_fiber 0).isClosed_compl
  exact (closure_minimal subset_rfl this)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
abbrev LocalVector₂ (v : Pl K) (k : ℕ) : Type := Fin k → Fv K v
abbrev LocalTripleSpace (v : Pl K) (k : ℕ) : Type := X (Fv K v) k
theorem cpt_Z {q : LocalTripleSpace v k → ℂ} (hq : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ q) (hI : Inv q) : ∃ Z : Set (LocalGL₅ v k × LocalVector₂ v k × LocalVector₂ v k), IsCompact Z ∧
    ∀ (g : LocalGL₅ v k) a b, q (mk g.val a b) ≠ 0 → (g, a, b) ∈ Z := by
  let φ : LocalTripleSpace v k → LocalGL₅ v k × LocalVector₂ v k × LocalVector₂ v k := fun p => if h : (mt p).det ≠ 0 then (GeneralLinearGroup.mkOfDetNeZero _ h, rw p, cl p) else (1, rw p, cl p)
  have hz : ∀ z : tsupport q, (mt z.1).det ≠ 0 := fun z => hI _ (tsupport_subset_of_isLocallyConstant hq.1 z.2)
  have cm : Continuous fun z : tsupport q => mt z.1 := continuous_matrixPart₄.comp continuous_subtype_val
  have c : Continuous fun z : tsupport q => ((GeneralLinearGroup.mkOfDetNeZero _ (hz z) : LocalGL₅ v k), rw z.1, cl z.1) := by
    refine Continuous.prodMk (Units.continuous_iff.2 ⟨cm, ?_⟩) (Continuous.prodMk (cont_rw.comp continuous_subtype_val) (cont_cl.comp continuous_subtype_val))
    have e : (fun z : tsupport q => (((GeneralLinearGroup.mkOfDetNeZero _ (hz z) : LocalGL₅ v k)⁻¹ : LocalGL₅ v k) : Matrix (Fin k) (Fin k) (Fv K v))) =
        fun z => ((mt z.1).det)⁻¹ • (mt z.1).adjugate := by
      funext z
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    show Continuous (fun z : tsupport q => (((GeneralLinearGroup.mkOfDetNeZero _ (hz z) : LocalGL₅ v k)⁻¹ : LocalGL₅ v k) : Matrix (Fin k) (Fin k) (Fv K v)))
    rw [e]
    exact (cm.matrix_det.inv₀ hz).smul cm.matrix_adjugate
  refine ⟨φ '' tsupport q, hq.2.isCompact.image_of_continuousOn (continuousOn_iff_continuous_domRestrict.2 ?_), fun g a b h => ?_⟩
  · convert c using 1
    funext z
    simp only [Set.domRestrict_apply, φ]
    rw [dif_pos (hz z)]
  · refine ⟨_, subset_tsupport _ h, ?_⟩
    have d : (mt (mk g.val a b : LocalTripleSpace v k)).det ≠ 0 := hI _ h
    simp only [φ]
    rw [dif_pos d]
    exact Prod.ext (Units.ext rfl) rfl
def LA (A : Set (LocalGL₅ v k)) (h : LocalTripleSpace v k → ℂ) (x : YL v k) : ℂ :=
  if x.2.1 ∈ A then h (mk (x.1 * x.2.1⁻¹).val x.2.2.1 (x.2.1.val *ᵥ x.2.2.2)) else 0
theorem lift_eq (h : LocalTripleSpace v k → ℂ) : lift h = LA (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (LocalGL₅ v k)) h := rfl
theorem lcc_LA_of_isClopen_isCompact {A : Set (LocalGL₅ v k)} (hA : IsClopen A) (hc : IsCompact A) {h : LocalTripleSpace v k → ℂ} (hh : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ h) (hI : Inv h) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (LA A h) := by
  have cΘ : Continuous fun x : YL v k => (mk (x.1 * x.2.1⁻¹).val x.2.2.1 (x.2.1.val *ᵥ x.2.2.2) : LocalTripleSpace v k) :=
    cont_mk (Units.continuous_val.comp (continuous_fst.mul continuous_snd.fst.inv)) (by fun_prop)
      (Continuous.matrix_mulVec (Units.continuous_val.comp continuous_snd.fst) (by fun_prop))
  have c2 : Continuous fun x : YL v k => x.2.1 := continuous_snd.fst
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, ?_⟩
  · by_cases m : y.2.1 ∈ A
    · have a1 := (c2.tendsto y).eventually (hA.isOpen.mem_nhds m)
      have a2 := (hh.1.comp_continuous cΘ).eventually_eq y
      filter_upwards [a1, a2] with z b1 b2
      have b1' : z.2.1 ∈ A := b1
      show LA A h z = LA A h y
      unfold LA
      rw [if_pos b1', if_pos m]
      exact b2
    · have a1 := (c2.tendsto y).eventually (hA.compl.isOpen.mem_nhds m)
      filter_upwards [a1] with z b1
      have b1' : z.2.1 ∉ A := b1
      simp only [LA, b1', m, if_false]
  · obtain ⟨Z, hZ, hz⟩ := cpt_Z hh hI
    let W : LocalGL₅ v k × LocalGL₅ v k × LocalVector₂ v k × LocalVector₂ v k → YL v k := fun p => (p.2.1 * p.1, p.1, p.2.2.1, (p.1⁻¹).val *ᵥ p.2.2.2)
    have cW : Continuous W := by
      refine Continuous.prodMk ?_ (Continuous.prodMk continuous_fst (Continuous.prodMk (by fun_prop) ?_))
      · exact continuous_snd.fst.mul continuous_fst
      · exact Continuous.matrix_mulVec (Units.continuous_val.comp continuous_fst.inv) (by fun_prop)
    refine HasCompactSupport.intro ((hc.prod hZ).image cW) fun y hy => ?_
    by_contra e
    unfold LA at e
    split_ifs at e with m
    · refine hy ⟨(y.2.1, y.1 * y.2.1⁻¹, y.2.2.1, y.2.1.val *ᵥ y.2.2.2), ⟨m, hz _ _ _ e⟩, ?_⟩
      simp only [W, inv_mul_cancel_right, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    · exact e rfl
theorem stab_sub {H Y : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (A : H → Y → Y) (h1 : ∀ y, A 1 y = y)
    (hm : ∀ a b y, A a (A b y) = A (b * a) y) {f : Y → ℂ} {S : Subgroup H} (hS : IsOpen (S : Set H))
    (ev : ∀ᶠ u in 𝓝 (1 : H), ∀ y, f (A u y) = f y) :
    ∃ U : Subgroup H, IsOpen (U : Set H) ∧ U ≤ S ∧ ∀ u ∈ U, ∀ y, f (A u y) = f y := by
  let U : Subgroup H :=
    { carrier := {u | u ∈ S ∧ ∀ y, f (A u y) = f y}
      one_mem' := ⟨S.one_mem, fun y => by rw [h1]⟩
      mul_mem' := fun {a b} ha hb => ⟨S.mul_mem ha.1 hb.1, fun y => by rw [← hm, hb.2, ha.2]⟩
      inv_mem' := fun {a} ha => ⟨S.inv_mem ha.1, fun y => by
        have := ha.2 (A a⁻¹ y)
        rw [hm, inv_mul_cancel, h1] at this
        exact this.symm⟩ }
  refine ⟨U, Subgroup.isOpen_of_mem_nhds U (g := 1) ?_, fun u h => h.1, fun u h => h.2⟩
  filter_upwards [ev, hS.mem_nhds S.one_mem] with u a b using ⟨b, a⟩
theorem act2_one_inverseTransposeLocal (l : LocalGL₅ v k) (y : YL v k) : pairTranslation 1 (inverseTransposeLocal l) y = (y.1 * l, y.2.1 * l, y.2.2.1, (l⁻¹).val *ᵥ y.2.2.2) := by
  simp [pairTranslation, inverseTransposeLocal]
  rw [Matrix.vecMul_transpose]
theorem haarK : (SymplecticTransfer.normalizedHaar (LocalGL₅ v k) (SymplecticTransfer.IntegralGLSubgroup v (Fin k))).IsHaarMeasure := SymplecticTransfer.haarGL_haar
theorem lift_red (C : UnitaryIdeleCharacterPair K) {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) (hs : ∀ x, F x ≠ 0 → x.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) :
    ∃ s : Finset (LocalGL₅ v k), (∀ κ ∈ s, κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) ∧ s.Nonempty ∧
      lift (redL C F) = fun y => (s.card : ℂ)⁻¹ * ∑ κ ∈ s, TwistedTranslate C 1 (inverseTransposeLocal κ) F y := by
  have cA : Continuous fun p : LocalGL₅ v k × YL v k => pairTranslation 1 (inverseTransposeLocal p.1) p.2 :=
    continuous_pairTranslation.comp (f := fun p : LocalGL₅ v k × YL v k => (((1 : LocalGL₅ v k), inverseTransposeLocal p.1), p.2)) (Continuous.prodMk (Continuous.prodMk continuous_const (cont_iTv.comp continuous_fst)) continuous_snd)
  have hm : ∀ (a b : LocalGL₅ v k) y, pairTranslation 1 (inverseTransposeLocal a) (pairTranslation 1 (inverseTransposeLocal b) y) = pairTranslation 1 (inverseTransposeLocal (b * a)) y := fun a b y => by
    rw [pairTranslation_pairTranslation, iTv_mul, one_mul]
  have h1 : ∀ y : YL v k, pairTranslation 1 (inverseTransposeLocal 1) y = y := fun y => by rw [iTv_one, pairTranslation_one]
  have e := @smooth_act (LocalGL₅ v k) _ _ _ (YL v k) instTopologicalSpaceProd (fun u y => pairTranslation 1 (inverseTransposeLocal u) y) cA h1
    (fun u y => by rw [hm, mul_inv_cancel, h1]) F hF
  obtain ⟨U, hUo, hUK, hU⟩ := stab_sub (fun u y => pairTranslation 1 (inverseTransposeLocal u) y) h1 hm (S := SymplecticTransfer.IntegralGLSubgroup v (Fin k)) SymplecticTransfer.integralGLSubgroup_open e
  obtain ⟨s, hsK, hp⟩ := cosets hUo (SymplecticTransfer.integralGLSubgroup_compact (v := v) (ι := Fin k)) fun a ha u hu => mul_mem ha (hUK hu)
  obtain ⟨κ₁, ⟨h1s, _⟩, _⟩ := hp 1 (one_mem _)
  refine ⟨s, hsK, ⟨κ₁, h1s⟩, ?_⟩
  funext y
  obtain ⟨x₁, x₂, a, b⟩ := y
  have val : ∀ κ ∈ s, TwistedTranslate C 1 (inverseTransposeLocal κ) F (x₁, x₂, a, b) = F (x₁ * κ, x₂ * κ, a, (κ⁻¹).val *ᵥ b) := fun κ hκ => by
    have n : ‖κ.val.det‖ = 1 := SymplecticTransfer.norm_det_integralGLSubgroup (hsK κ hκ)
    have n' : ‖(inverseTransposeLocal κ).val.det‖ = 1 := by simp [inverseTransposeLocal, Matrix.det_transpose, n]
    simp only [TwistedTranslate, act2_one_inverseTransposeLocal, c2 C n', mul_one]
    rw [c1 C (u := (1 : LocalGL₅ v k)) (by simp), one_mul]
  by_cases hx : x₂ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)
  · have hd : (mt (mk (x₁ * x₂⁻¹).val a (x₂.val *ᵥ b) : LocalTripleSpace v k)).det ≠ 0 := (x₁ * x₂⁻¹).det_ne_zero
    have hG : (GeneralLinearGroup.mkOfDetNeZero _ hd : LocalGL₅ v k) = x₁ * x₂⁻¹ := Units.ext rfl
    have : (lift (redL C F)) (x₁, x₂, a, b) = redL C F (mk (x₁ * x₂⁻¹).val a (x₂.val *ᵥ b)) := if_pos hx
    rw [this]
    unfold redL
    rw [dif_pos hd, hG]
    simp only [rw_mk, cl_mk]
    have := haarK (v := v) (k := k)
    have i1 : ∀ B : LocalGL₅ v k, F (x₁ * x₂⁻¹ * B, B, a, (B⁻¹).val *ᵥ (x₂.val *ᵥ b)) *
        (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det B)) * √‖B.val.det‖ : ℂ)⁻¹ = F (x₁ * x₂⁻¹ * B, B, a, (B⁻¹).val *ᵥ (x₂.val *ᵥ b)) := fun B => by
      by_cases hB : B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)
      · have n : ‖B.val.det‖ = 1 := SymplecticTransfer.norm_det_integralGLSubgroup hB
        rw [c2 C n, n]
        simp
      · have z : F (x₁ * x₂⁻¹ * B, B, a, (B⁻¹).val *ᵥ (x₂.val *ᵥ b)) = 0 := by
          by_contra e
          exact hB (hs _ e)
        rw [z, zero_mul]
    simp only [i1]
    rw [← integral_mul_left_eq_self _ x₂]
    have i2 : ∀ B : LocalGL₅ v k, F (x₁ * x₂⁻¹ * (x₂ * B), x₂ * B, a, ((x₂ * B)⁻¹).val *ᵥ (x₂.val *ᵥ b)) = F (x₁ * B, x₂ * B, a, (B⁻¹).val *ᵥ b) := fun B => by
      have e1 : x₁ * x₂⁻¹ * (x₂ * B) = x₁ * B := by group
      have e2 : ((x₂ * B)⁻¹).val *ᵥ (x₂.val *ᵥ b) = (B⁻¹).val *ᵥ b := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
      rw [e1, e2]
    simp only [i2]
    rw [avg_int _ (Kc := SymplecticTransfer.IntegralGLSubgroup v (Fin k)) SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.haarGL_K hUo hUK hsK hp (f := fun B => F (x₁ * B, x₂ * B, a, (B⁻¹).val *ᵥ b))]
    · rw [Finset.sum_congr rfl val]
    · intro B u hu
      have := hU u hu (x₁ * B, x₂ * B, a, (B⁻¹).val *ᵥ b)
      rw [act2_one_inverseTransposeLocal] at this
      simp only [Matrix.mulVec_mulVec, ← Units.val_mul, ← _root_.mul_inv_rev] at this
      show F (x₁ * (B * u), x₂ * (B * u), a, ((B * u)⁻¹).val *ᵥ b) = _
      rw [← mul_assoc x₁, ← mul_assoc x₂]
      exact this
    · intro B hB
      by_contra e
      exact hB (by simpa using mul_mem (inv_mem hx) (hs _ e))
  · have : (lift (redL C F)) (x₁, x₂, a, b) = 0 := if_neg hx
    rw [this, Finset.sum_congr rfl val, Finset.sum_eq_zero, mul_zero]
    intro κ hκ
    by_contra e
    exact hx (by simpa using mul_mem (hs _ e) (inv_mem (hsK κ hκ)))
theorem clause1 {b : Bool} {Δ : (LocalGL₅ v k × LocalGL₅ v k → ℂ) →ₗ[ℂ] ℂ} (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F)
    (hs : ∀ x, F x ≠ 0 → x.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) : DeterminantShellIntegral C Δ r F = DeterminantShellIntegral C Δ r (lift (redL C F)) := by
  obtain ⟨s, hsK, ne, e⟩ := lift_red C hF hs
  have l : ∀ κ ∈ s, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (TwistedTranslate C 1 (inverseTransposeLocal κ) F) := fun κ _ => lcc_RT_of_lcc C _ _ hF
  rw [e, JF_const_mul hΔ C r (locallyConstantCompact_sum s l), JF_finset_sum hΔ C r s l]
  have : ∀ κ ∈ s, DeterminantShellIntegral C Δ r (TwistedTranslate C 1 (inverseTransposeLocal κ) F) = DeterminantShellIntegral C Δ r F := fun κ hκ => JF_RT_of_norm_det_mul_eq_one hΔ C r hF _ _ (by
    have n : ‖κ.val.det‖ = 1 := SymplecticTransfer.norm_det_integralGLSubgroup (hsK κ hκ)
    simp [inverseTransposeLocal, Matrix.det_transpose, n])
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast ne.card_ne_zero
end SmoothVectorCosetAverage
end CyclicBaseChange.E
end
end
section
open Finset
namespace CyclicBaseChange.E.DiagonalOrbitInvariants
variable {F : Type*} [NormedField F] [IsUltrametricDist F] {ι : Type*}

theorem norm_sum_le_of_forall_le₆ (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ m ∈ s, ‖f m‖ ≤ C) : ‖∑ m ∈ s, f m‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

theorem norm_add_le_of_le_of_le₆ {x y : F} {C : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) : ‖x + y‖ ≤ C :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sub_le_of_le_of_le₂ {x y : F} {C : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) : ‖x - y‖ ≤ C := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le_of_le₆ hx (by rwa [norm_neg])

theorem norm_one_of {x : F} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h1 : ‖x - 1‖ < ‖(1 : F)‖ := by rwa [norm_one]
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
  rwa [sub_add_cancel, max_eq_right h1.le, norm_one] at this

theorem ne0 {x : F} (h : ‖x‖ = 1) : x ≠ 0 := fun e => by
  rw [e, norm_zero] at h; exact zero_ne_one h

theorem q0 {z : F} (h : ‖z‖ < 1) : ‖1 - z‖ = 1 :=
  norm_one_of (by rw [sub_sub_cancel_left, norm_neg]; exact h)

theorem q1 {z : F} (h : ‖z‖ < 1) : ‖(1 - z)⁻¹‖ = 1 := by
  rw [norm_inv, q0 h, inv_one]

theorem q2 {z : F} {ε : ℝ} (hz : ‖z‖ ≤ ε) (h : ε < 1) : ‖(1 - z)⁻¹ - 1‖ ≤ ε := by
  have hz1 := hz.trans_lt h
  have n := ne0 (q0 hz1)
  have e : (1 - z)⁻¹ - 1 = z * (1 - z)⁻¹ := by field_simp; ring
  rw [e, norm_mul, q1 hz1, mul_one]; exact hz

theorem q3 {z z' : F} (h : ‖z‖ < 1) (h' : ‖z'‖ < 1) : ‖(1 - z)⁻¹ - (1 - z')⁻¹‖ = ‖z - z'‖ := by
  have n := ne0 (q0 h)
  have n' := ne0 (q0 h')
  have e : (1 - z)⁻¹ - (1 - z')⁻¹ = (z - z') * ((1 - z)⁻¹ * (1 - z')⁻¹) := by field_simp; ring
  rw [e, norm_mul, norm_mul, q1 h, q1 h', one_mul, mul_one]

def PartialFractionSum (s : Finset ι) (k : F) (α u : ι → F) (T : F) : F := k + ∑ m ∈ s, α m * (1 - u m * T)⁻¹

theorem A_near {s : Finset ι} {k : F} {α u : ι → F} {T : F} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (hT : ‖T‖ = 1)
    (hα : ∀ m ∈ s, ‖α m‖ ≤ 1) (hu : ∀ m ∈ s, ‖u m‖ ≤ ε) (hk : ‖k + ∑ m ∈ s, α m - 1‖ ≤ ε) :
    ‖PartialFractionSum s k α u T - 1‖ ≤ ε := by
  have e : PartialFractionSum s k α u T - 1 = (k + ∑ m ∈ s, α m - 1) + ∑ m ∈ s, α m * ((1 - u m * T)⁻¹ - 1) := by
    simp only [PartialFractionSum, mul_sub, mul_one, sum_sub_distrib]; ring
  rw [e]; refine norm_add_le_of_le_of_le₆ hk (norm_sum_le_of_forall_le₆ _ _ h0 fun m hm => ?_)
  rw [norm_mul]
  have := q2 (z := u m * T) (by rw [norm_mul, hT, mul_one]; exact hu m hm) h1
  calc _ ≤ 1 * ε := mul_le_mul (hα m hm) this (norm_nonneg _) zero_le_one
    _ = ε := one_mul _

theorem A_lip {s : Finset ι} {k : F} {α u : ι → F} {T T' : F} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (hT : ‖T‖ = 1)
    (hT' : ‖T'‖ = 1) (hα : ∀ m ∈ s, ‖α m‖ ≤ 1) (hu : ∀ m ∈ s, ‖u m‖ ≤ ε) :
    ‖PartialFractionSum s k α u T - PartialFractionSum s k α u T'‖ ≤ ε * ‖T - T'‖ := by
  have e : PartialFractionSum s k α u T - PartialFractionSum s k α u T' = ∑ m ∈ s, α m * ((1 - u m * T)⁻¹ - (1 - u m * T')⁻¹) := by
    simp only [PartialFractionSum, mul_sub, sum_sub_distrib]; ring
  rw [e]; refine norm_sum_le_of_forall_le₆ _ _ (by positivity) fun m hm => ?_
  have a1 : ‖u m * T‖ < 1 := by rw [norm_mul, hT, mul_one]; exact (hu m hm).trans_lt h1
  have a2 : ‖u m * T'‖ < 1 := by rw [norm_mul, hT', mul_one]; exact (hu m hm).trans_lt h1
  rw [norm_mul, q3 a1 a2, ← mul_sub, norm_mul]
  calc _ ≤ 1 * (ε * ‖T - T'‖) := mul_le_mul (hα m hm)
        (mul_le_mul_of_nonneg_right (hu m hm) (norm_nonneg _)) (by positivity) zero_le_one
    _ = ε * ‖T - T'‖ := one_mul _

theorem exists_partialFractionSum_root [CompleteSpace F] (s t : Finset ι) (k : F) (α u β w : ι → F) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hα : ∀ m ∈ s, ‖α m‖ ≤ 1) (hu : ∀ m ∈ s, ‖u m‖ ≤ ε) (hβ : ∀ m ∈ t, ‖β m‖ ≤ 1) (hw : ∀ m ∈ t, ‖w m‖ ≤ ε)
    (hk : ‖k + ∑ m ∈ s, α m - 1‖ ≤ ε) (hb : ‖∑ m ∈ t, β m - 1‖ ≤ ε) :
    ∃ T : F, ‖T - 1‖ ≤ ε ∧ PartialFractionSum s k α u T * T = PartialFractionSum t 0 β w T⁻¹ ∧
      ‖∑ m ∈ s, α m * (u m * T) * ((1 - u m * T)⁻¹) ^ 2 + T⁻¹ * ∑ m ∈ t, β m * ((1 - w m * T⁻¹)⁻¹) ^ 2 - 1‖ ≤ ε := by
  have nT : ∀ T : F, ‖T - 1‖ ≤ ε → ‖T‖ = 1 := fun T h => norm_one_of (h.trans_lt h1)
  have nI : ∀ T : F, ‖T - 1‖ ≤ ε → ‖T⁻¹‖ = 1 := fun T h => by rw [norm_inv, nT T h, inv_one]
  have iL : ∀ T : F, ‖T - 1‖ ≤ ε → ‖T⁻¹ - 1‖ ≤ ε := fun T h => by
    have n := ne0 (nT T h)
    have e : T⁻¹ - 1 = -(T - 1) * T⁻¹ := by field_simp; ring
    rw [e, norm_mul, nI T h, mul_one, norm_neg]; exact h
  have hb' : ‖(0 : F) + ∑ m ∈ t, β m - 1‖ ≤ ε := by rwa [zero_add]
  have An' : ∀ T : F, ‖T - 1‖ ≤ ε → ‖PartialFractionSum s k α u T - 1‖ ≤ ε := fun T h => A_near h0.le h1 (nT T h) hα hu hk
  have Bn' : ∀ T : F, ‖T - 1‖ ≤ ε → ‖PartialFractionSum t 0 β w T⁻¹ - 1‖ ≤ ε := fun T h => A_near h0.le h1 (nI T h) hβ hw hb'
  have An : ∀ T : F, ‖T - 1‖ ≤ ε → ‖PartialFractionSum s k α u T‖ = 1 := fun T h => norm_one_of ((An' T h).trans_lt h1)
  have Bn : ∀ T : F, ‖T - 1‖ ≤ ε → ‖PartialFractionSum t 0 β w T⁻¹‖ = 1 := fun T h => norm_one_of ((Bn' T h).trans_lt h1)
  let Φ : F → F := fun T => PartialFractionSum t 0 β w T⁻¹ / PartialFractionSum s k α u T
  have Φn : ∀ T : F, ‖T - 1‖ ≤ ε → ‖Φ T - 1‖ ≤ ε := fun T h => by
    have n := ne0 (An T h)
    have e : Φ T - 1 = ((PartialFractionSum t 0 β w T⁻¹ - 1) - (PartialFractionSum s k α u T - 1)) / PartialFractionSum s k α u T := by
      simp only [Φ]; field_simp; ring
    rw [e, norm_div, An T h, div_one]; exact norm_sub_le_of_le_of_le₂ (Bn' T h) (An' T h)
  have Φl : ∀ T T' : F, ‖T - 1‖ ≤ ε → ‖T' - 1‖ ≤ ε → ‖Φ T - Φ T'‖ ≤ ε * ‖T - T'‖ := fun T T' h h' => by
    have n := ne0 (An T h)
    have n' := ne0 (An T' h')
    have e : Φ T - Φ T' = ((PartialFractionSum t 0 β w T⁻¹ - PartialFractionSum t 0 β w T'⁻¹) * PartialFractionSum s k α u T' +
        PartialFractionSum t 0 β w T'⁻¹ * (PartialFractionSum s k α u T' - PartialFractionSum s k α u T)) / (PartialFractionSum s k α u T * PartialFractionSum s k α u T') := by
      simp only [Φ]; field_simp; ring
    have e2 : ‖T⁻¹ - T'⁻¹‖ = ‖T - T'‖ := by
      have a := ne0 (nT T h)
      have b := ne0 (nT T' h')
      have e3 : T⁻¹ - T'⁻¹ = -(T - T') * (T⁻¹ * T'⁻¹) := by field_simp; ring
      rw [e3, norm_mul, norm_mul, nI T h, nI T' h', norm_neg, mul_one, mul_one]
    rw [e, norm_div, norm_mul (PartialFractionSum s k α u T), An T h, An T' h', mul_one, div_one]
    refine norm_add_le_of_le_of_le₆ ?_ ?_
    · rw [norm_mul, An T' h', mul_one, ← e2]
      exact A_lip h0.le h1 (nI T h) (nI T' h') hβ hw
    · rw [norm_mul, Bn T' h', one_mul, ← norm_neg, neg_sub]
      exact A_lip h0.le h1 (nT T h) (nT T' h') hα hu
  have mem : ∀ T : F, T ∈ Metric.closedBall (1 : F) ε ↔ ‖T - 1‖ ≤ ε := fun T => by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hs : IsComplete (Metric.closedBall (1 : F) ε) := Metric.isClosed_closedBall.isComplete
  have hm : Set.MapsTo Φ (Metric.closedBall (1 : F) ε) (Metric.closedBall (1 : F) ε) := fun T hT =>
    (mem _).2 (Φn T ((mem T).1 hT))
  have hc : ContractingWith (Real.toNNReal ε) (hm.restrict Φ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; simpa [h0.le] using h1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.coe_toNNReal _ h0.le, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact Φl _ _ ((mem _).1 x.2) ((mem _).1 y.2)
  have one_mem : (1 : F) ∈ Metric.closedBall (1 : F) ε := (mem 1).2 (by simpa using h0.le)
  obtain ⟨T, hT, hfix, -⟩ := ContractingWith.exists_fixedPoint' hs hm hc one_mem (edist_ne_top _ _)
  have hT' := (mem T).1 hT
  have nA := ne0 (An T hT')
  refine ⟨T, hT', ?_, ?_⟩
  · have : Φ T = T := hfix
    simp only [Φ] at this
    rw [div_eq_iff nA] at this
    rw [this, mul_comm]
  · have a1 : ‖∑ m ∈ s, α m * (u m * T) * ((1 - u m * T)⁻¹) ^ 2‖ ≤ ε := norm_sum_le_of_forall_le₆ _ _ h0.le fun m hm => by
      have b : ‖u m * T‖ ≤ ε := by rw [norm_mul, nT T hT', mul_one]; exact hu m hm
      rw [norm_mul, norm_mul, norm_pow, q1 (b.trans_lt h1), one_pow, mul_one]
      calc _ ≤ 1 * ε := mul_le_mul (hα m hm) b (norm_nonneg _) zero_le_one
        _ = ε := one_mul _
    have a2 : ‖∑ m ∈ t, β m * ((1 - w m * T⁻¹)⁻¹) ^ 2 - 1‖ ≤ ε := by
      have e : ∑ m ∈ t, β m * ((1 - w m * T⁻¹)⁻¹) ^ 2 - 1 =
          (∑ m ∈ t, β m - 1) + ∑ m ∈ t, β m * (((1 - w m * T⁻¹)⁻¹) ^ 2 - 1) := by
        simp only [mul_sub, mul_one, sum_sub_distrib]; ring
      rw [e]; refine norm_add_le_of_le_of_le₆ hb (norm_sum_le_of_forall_le₆ _ _ h0.le fun m hm => ?_)
      have b : ‖w m * T⁻¹‖ ≤ ε := by rw [norm_mul, nI T hT', mul_one]; exact hw m hm
      have c := q2 b h1
      have d := q1 (b.trans_lt h1)
      have e2 : ((1 - w m * T⁻¹)⁻¹) ^ 2 - 1 = ((1 - w m * T⁻¹)⁻¹ - 1) * ((1 - w m * T⁻¹)⁻¹ + 1) := by ring
      have f : ‖(1 - w m * T⁻¹)⁻¹ + 1‖ ≤ 1 := norm_add_le_of_le_of_le₆ d.le (by simp)
      rw [e2, norm_mul, norm_mul]
      calc _ ≤ 1 * (ε * 1) := mul_le_mul (hβ m hm) (mul_le_mul c f (norm_nonneg _) h0.le) (by positivity) zero_le_one
        _ = ε := by ring
    have e : ∑ m ∈ s, α m * (u m * T) * ((1 - u m * T)⁻¹) ^ 2 + T⁻¹ * ∑ m ∈ t, β m * ((1 - w m * T⁻¹)⁻¹) ^ 2 - 1 =
        ∑ m ∈ s, α m * (u m * T) * ((1 - u m * T)⁻¹) ^ 2 +
          (T⁻¹ * (∑ m ∈ t, β m * ((1 - w m * T⁻¹)⁻¹) ^ 2 - 1) + (T⁻¹ - 1)) := by ring
    rw [e]; refine norm_add_le_of_le_of_le₆ a1 (norm_add_le_of_le_of_le₆ ?_ (iL T hT'))
    rw [norm_mul, nI T hT', one_mul]; exact a2

theorem root [CompleteSpace F] {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] (r p : ι → F) (κ α₀ X₀ : F)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hα : α₀ ≠ 0) (hX : X₀ ≠ 0)
    (hL : ∀ m, P m → ‖X₀‖ ≤ ε * ‖p m‖ ∧ ‖r m‖ ≤ ‖α₀‖ * ‖p m‖)
    (hS : ∀ m, ¬P m → ‖p m‖ ≤ ε * ‖X₀‖ ∧ ‖r m‖ ≤ ‖α₀‖ * ‖X₀‖)
    (hA : ‖κ + ∑ m with P m, r m / p m - α₀‖ ≤ ε * ‖α₀‖)
    (hB : ‖∑ m with ¬P m, r m - α₀ * X₀‖ ≤ ε * (‖α₀‖ * ‖X₀‖)) :
    ∃ X : F, ‖X / X₀ - 1‖ ≤ ε ∧ (∀ m, X ≠ p m) ∧ κ + ∑ m, r m / (p m - X) = 0 ∧
      ‖(∑ m, r m * X / (p m - X) ^ 2) / α₀ - 1‖ ≤ ε := by
  have pX : 0 < ‖X₀‖ := norm_pos_iff.2 hX
  have pα : 0 < ‖α₀‖ := norm_pos_iff.2 hα
  have pp : ∀ m, P m → 0 < ‖p m‖ := fun m h => by
    have := (hL m h).1
    by_contra c
    have c0 : ‖p m‖ = 0 := le_antisymm (not_lt.1 c) (norm_nonneg _)
    rw [c0, mul_zero] at this; linarith
  have pne : ∀ m, P m → p m ≠ 0 := fun m h => norm_pos_iff.1 (pp m h)
  have b1 : ∀ m ∈ univ.filter P, ‖r m / (p m * α₀)‖ ≤ 1 := fun m hm => by
    have h := (mem_filter.1 hm).2
    rw [norm_div, norm_mul, div_le_one (mul_pos (pp m h) pα), mul_comm]; exact (hL m h).2
  have b2 : ∀ m ∈ univ.filter P, ‖X₀ / p m‖ ≤ ε := fun m hm => by
    have h := (mem_filter.1 hm).2
    rw [norm_div, div_le_iff₀ (pp m h)]; exact (hL m h).1
  have b3 : ∀ m ∈ univ.filter (fun m => ¬P m), ‖r m / (α₀ * X₀)‖ ≤ 1 := fun m hm => by
    have h := (mem_filter.1 hm).2
    rw [norm_div, norm_mul, div_le_one (mul_pos pα pX)]; exact (hS m h).2
  have b4 : ∀ m ∈ univ.filter (fun m => ¬P m), ‖p m / X₀‖ ≤ ε := fun m hm => by
    have h := (mem_filter.1 hm).2
    rw [norm_div, div_le_iff₀ pX]; exact (hS m h).1
  have b5 : ‖κ / α₀ + ∑ m with P m, r m / (p m * α₀) - 1‖ ≤ ε := by
    have e : κ / α₀ + ∑ m with P m, r m / (p m * α₀) - 1 = (κ + ∑ m with P m, r m / p m - α₀) / α₀ := by
      rw [sub_div, add_div, div_self hα, sum_div]; simp only [div_div]
    rw [e, norm_div, div_le_iff₀ pα]; exact hA
  have b6 : ‖∑ m with ¬P m, r m / (α₀ * X₀) - 1‖ ≤ ε := by
    have n : α₀ * X₀ ≠ 0 := mul_ne_zero hα hX
    have e : ∑ m with ¬P m, r m / (α₀ * X₀) - 1 = (∑ m with ¬P m, r m - α₀ * X₀) / (α₀ * X₀) := by
      rw [sub_div, div_self n, sum_div]
    rw [e, norm_div, norm_mul, div_le_iff₀ (mul_pos pα pX)]; exact hB
  obtain ⟨T, hT, hz, hE⟩ := exists_partialFractionSum_root (univ.filter P) (univ.filter fun m => ¬P m) (κ / α₀)
    (fun m => r m / (p m * α₀)) (fun m => X₀ / p m) (fun m => r m / (α₀ * X₀)) (fun m => p m / X₀) h0 h1 b1 b2 b3 b4 b5 b6
  have nT : ‖T‖ = 1 := norm_one_of (hT.trans_lt h1)
  have T0 := ne0 nT
  have nX : ‖X₀ * T‖ = ‖X₀‖ := by rw [norm_mul, nT, mul_one]
  have hne : ∀ m, X₀ * T ≠ p m := fun m e => by
    by_cases h : P m
    · have := (hL m h).1
      have q := pp m h
      rw [← e, nX] at this
      nlinarith
    · have := (hS m h).1
      rw [← e, nX] at this
      nlinarith
  have hne' : ∀ m, p m - X₀ * T ≠ 0 := fun m e => hne m (sub_eq_zero.1 e).symm
  have tP : ∀ m, P m → 1 - X₀ / p m * T = (p m - X₀ * T) / p m := fun m h => by
    have := pne m h; field_simp
  have tS : ∀ m, 1 - p m / X₀ * T⁻¹ = -(p m - X₀ * T) / (X₀ * T) := fun m => by
    field_simp; ring
  have s1 : ∑ m, r m / (p m - X₀ * T) = α₀ * ∑ m with P m, r m / (p m * α₀) * (1 - X₀ / p m * T)⁻¹ +
      (-α₀ * T⁻¹) * ∑ m with ¬P m, r m / (α₀ * X₀) * (1 - p m / X₀ * T⁻¹)⁻¹ := by
    rw [← sum_filter_add_sum_filter_not univ P, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun m hm => ?_
      have h := (mem_filter.1 hm).2
      have a := pne m h
      have b := hne' m
      rw [tP m h]; field_simp
    · refine sum_congr rfl fun m hm => ?_
      have b := hne' m
      rw [tS m]; field_simp
  have s2 : ∑ m, r m * (X₀ * T) / (p m - X₀ * T) ^ 2 = α₀ * (∑ m with P m, r m / (p m * α₀) * (X₀ / p m * T) * ((1 - X₀ / p m * T)⁻¹) ^ 2 +
      T⁻¹ * ∑ m with ¬P m, r m / (α₀ * X₀) * ((1 - p m / X₀ * T⁻¹)⁻¹) ^ 2) := by
    rw [← sum_filter_add_sum_filter_not univ P, mul_add, mul_sum, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun m hm => ?_
      have h := (mem_filter.1 hm).2
      have a := pne m h
      have b := hne' m
      rw [tP m h]; field_simp
    · refine sum_congr rfl fun m hm => ?_
      have b := hne' m
      rw [tS m]; field_simp
  refine ⟨X₀ * T, ?_, hne, ?_, ?_⟩
  · rwa [mul_div_cancel_left₀ _ hX]
  · simp only [PartialFractionSum, zero_add] at hz
    rw [s1, ← hz]; field_simp; ring
  · rw [s2, mul_div_cancel_left₀ _ hα]; exact hE

end CyclicBaseChange.E.DiagonalOrbitInvariants
end
section
open Matrix Finset
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.DiagonalOrbitInvariants

section chn
variable {n : ℕ} {ε : ℝ} {L A : Fin n → ℝ}
theorem Apos (h : IsRapidChain ε L A) (i) : 0 < A i := (h.2.2.1 i).2
theorem pos_of_isRapidChain (h : IsRapidChain ε L A) (i) : 0 < L i := (h.2.2.1 i).1
theorem Alt (h : IsRapidChain ε L A) {i i'} (hi : i < i') : A i ≤ ε * A i' := (h.2.2.2 i i' hi).1
theorem Clt (h : IsRapidChain ε L A) {i i'} (hi : i < i') : L i' * A i' ≤ ε * (L i * A i) := (h.2.2.2 i i' hi).2
theorem chain_second_monotone (h : IsRapidChain ε L A) {i i'} (hi : i ≤ i') : A i ≤ A i' := by
  rcases hi.eq_or_lt with e | l
  · rw [e]
  · have := Alt h l
    have a := Apos h i'
    have := h.2.1
    nlinarith
theorem chain_product_antitone (h : IsRapidChain ε L A) {i i'} (hi : i ≤ i') : L i' * A i' ≤ L i * A i := by
  rcases hi.eq_or_lt with e | l
  · rw [e]
  · have := Clt h l
    have a := mul_pos (pos_of_isRapidChain h i) (Apos h i)
    have := h.2.1
    nlinarith
theorem chain_first_antitone (h : IsRapidChain ε L A) {i i'} (hi : i ≤ i') : L i' ≤ L i := by
  have a := chain_product_antitone h hi
  have b := chain_second_monotone h hi
  have c := Apos h i'
  have d := pos_of_isRapidChain h i
  have : L i' * A i' ≤ L i * A i' := a.trans (mul_le_mul_of_nonneg_left b d.le)
  exact le_of_mul_le_mul_right this c
theorem Llt (h : IsRapidChain ε L A) {i i'} (hi : i < i') : L i' < L i := by
  have a := Clt h hi
  have b := Alt h hi
  have c := Apos h i'
  have c' := Apos h i
  have d := pos_of_isRapidChain h i
  have e := h.1
  have f := h.2.1
  have g : L i' * A i' < L i * A i' := by
    have : L i * A i ≤ L i * (ε * A i') := mul_le_mul_of_nonneg_left b d.le
    have t : ε * (L i * A i) < L i * A i := by nlinarith [mul_pos d c']
    nlinarith
  exact lt_of_mul_lt_mul_right g c.le
end chn

section dom
variable {F : Type*} [NormedField F] [IsUltrametricDist F]
theorem dom {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F) {i₀ : ι} (hi : i₀ ∈ s) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, i ≠ i₀ → ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i - f i₀‖ ≤ B := by
  rw [← add_sum_erase s f hi, add_sub_cancel_left]
  exact norm_sum_le_of_forall_le₆ _ _ hB fun m hm => h m (mem_of_mem_erase hm) (ne_of_mem_erase hm)
theorem near_norm {x c : F} (h : ‖x - c‖ < ‖c‖) : ‖x‖ = ‖c‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this
theorem inv_near {t : F} {ε : ℝ} (h1 : ε < 1) (h : ‖t - 1‖ ≤ ε) : ‖t⁻¹ - 1‖ ≤ ε := by
  have n := norm_one_of (h.trans_lt h1)
  have t0 := ne0 n
  have e : t⁻¹ - 1 = -(t - 1) * t⁻¹ := by field_simp; ring
  rw [e, norm_mul, norm_inv, n, inv_one, mul_one, norm_neg]; exact h
theorem mul_near {t s : F} {ε : ℝ} (h1 : ε < 1) (h : ‖t - 1‖ ≤ ε) (h' : ‖s - 1‖ ≤ ε) : ‖t * s - 1‖ ≤ ε := by
  have n := norm_one_of (h'.trans_lt h1)
  have e : t * s - 1 = (t - 1) * s + (s - 1) := by ring
  rw [e]; exact norm_add_le_of_le_of_le₆ (by rw [norm_mul, n, mul_one]; exact h) h'
end dom

section main
variable {F : Type} [NormedField F] [IsUltrametricDist F] {j : ℕ} {ε : ℝ} {L A : Fin (j + 1) → ℝ}

theorem sn (h : IsRapidChain ε L A) (l a : Fin (j + 1) → F) (hs : ∀ i, ‖l i‖ = L i ∧ ‖a i‖ = A i) :
    ‖∑ i, a i * l i - a 0 * l 0‖ ≤ ε * (L 0 * A 0) ∧ ‖∑ i, a i - a (Fin.last j)‖ ≤ ε * A (Fin.last j) ∧
    ‖∑ i, a i * l i‖ = L 0 * A 0 ∧ ‖∑ i, a i‖ = A (Fin.last j) := by
  have h0 := h.1
  have h1 := h.2.1
  have a1 : ‖∑ i, a i * l i - a 0 * l 0‖ ≤ ε * (L 0 * A 0) := by
    refine dom univ (fun i => a i * l i) (mem_univ 0) (mul_nonneg h0.le (mul_pos (pos_of_isRapidChain h 0) (Apos h 0)).le) fun i _ hi => ?_
    rw [norm_mul, (hs i).1, (hs i).2, mul_comm]
    exact Clt h (Fin.pos_of_ne_zero hi)
  have a2 : ‖∑ i, a i - a (Fin.last j)‖ ≤ ε * A (Fin.last j) := by
    refine dom univ a (mem_univ _) (mul_nonneg h0.le (Apos h _).le) fun i _ hi => ?_
    rw [(hs i).2]
    exact Alt h (Fin.lt_last_iff_ne_last.2 hi)
  have n1 : ‖a 0 * l 0‖ = L 0 * A 0 := by rw [norm_mul, (hs 0).1, (hs 0).2, mul_comm]
  have n2 : ‖a (Fin.last j)‖ = A (Fin.last j) := (hs _).2
  refine ⟨a1, a2, ?_, ?_⟩
  · rw [← n1]; refine near_norm ?_
    rw [n1]; refine a1.trans_lt ?_
    have := mul_pos (pos_of_isRapidChain h 0) (Apos h 0); nlinarith
  · rw [← n2]; refine near_norm ?_
    rw [n2]; refine a2.trans_lt ?_
    have := Apos h (Fin.last j); nlinarith

theorem downRoot [CompleteSpace F] (h : IsRapidChain ε L A) (l a : Fin (j + 1) → F) (hs : ∀ i, ‖l i‖ = L i ∧ ‖a i‖ = A i) (i : Fin j) :
    ∃ X : F, ‖X‖ = L i.succ * A i.succ / A i.castSucc ∧ (∀ m, X ≠ l m) ∧ ∑ m, a m * l m / (l m - X) = 0 ∧
      ‖(∑ m, a m * l m ^ 2 / (l m - X) ^ 2) / a i.castSucc - 1‖ ≤ ε := by
  have h0 := h.1
  have h1 := h.2.1
  have hcb : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have Ac := Apos h i.castSucc
  have Ab := Apos h i.succ
  have Lb := pos_of_isRapidChain h i.succ
  have Lc := pos_of_isRapidChain h i.castSucc
  have hα : a i.castSucc ≠ 0 := norm_pos_iff.1 (by rw [(hs _).2]; exact Ac)
  have hl : ∀ m, l m ≠ 0 := fun m => norm_pos_iff.1 (by rw [(hs _).1]; exact pos_of_isRapidChain h m)
  have hb : a i.succ ≠ 0 := norm_pos_iff.1 (by rw [(hs _).2]; exact Ab)
  have hX : a i.succ * l i.succ / a i.castSucc ≠ 0 := div_ne_zero (mul_ne_zero hb (hl _)) hα
  have nX : ‖a i.succ * l i.succ / a i.castSucc‖ = L i.succ * A i.succ / A i.castSucc := by
    rw [norm_div, norm_mul, (hs _).1, (hs _).2, (hs _).2, mul_comm (A i.succ)]
  have nXa : A i.castSucc * (L i.succ * A i.succ / A i.castSucc) = L i.succ * A i.succ := by field_simp
  have hL : ∀ m, m ≤ i.castSucc → ‖a i.succ * l i.succ / a i.castSucc‖ ≤ ε * ‖l m‖ ∧ ‖a m * l m‖ ≤ ‖a i.castSucc‖ * ‖l m‖ := fun m hm => by
    rw [nX, norm_mul, (hs m).1, (hs m).2, (hs _).2]
    refine ⟨?_, mul_le_mul_of_nonneg_right (chain_second_monotone h hm) (pos_of_isRapidChain h m).le⟩
    rw [div_le_iff₀ Ac]
    have a1 := Clt h hcb
    have a2 := chain_first_antitone h hm
    have : L i.castSucc * A i.castSucc ≤ L m * A i.castSucc := mul_le_mul_of_nonneg_right a2 Ac.le
    nlinarith
  have hS : ∀ m, ¬m ≤ i.castSucc → ‖l m‖ ≤ ε * ‖a i.succ * l i.succ / a i.castSucc‖ ∧ ‖a m * l m‖ ≤ ‖a i.castSucc‖ * ‖a i.succ * l i.succ / a i.castSucc‖ := fun m hm => by
    have hbm : i.succ ≤ m := Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hm)
    rw [nX, norm_mul, (hs m).1, (hs m).2, (hs _).2, nXa]
    constructor
    · rw [← mul_div_assoc, le_div_iff₀ Ac]
      have a1 := Alt h hcb
      have a2 := chain_first_antitone h hbm
      have : L m * A i.castSucc ≤ L i.succ * A i.castSucc := mul_le_mul_of_nonneg_right a2 Ac.le
      have : L i.succ * A i.castSucc ≤ L i.succ * (ε * A i.succ) := mul_le_mul_of_nonneg_left a1 Lb.le
      nlinarith
    · rw [mul_comm]; exact chain_product_antitone h hbm
  have hA : ‖(0 : F) + ∑ m with m ≤ i.castSucc, a m * l m / l m - a i.castSucc‖ ≤ ε * ‖a i.castSucc‖ := by
    have e : ∑ m with m ≤ i.castSucc, a m * l m / l m = ∑ m with m ≤ i.castSucc, a m :=
      sum_congr rfl fun m _ => mul_div_cancel_right₀ _ (hl m)
    rw [zero_add, e, (hs _).2]
    refine dom (univ.filter fun m => m ≤ i.castSucc) a (mem_filter.2 ⟨mem_univ _, le_rfl⟩) (mul_nonneg h0.le Ac.le) fun m hm hne => ?_
    rw [(hs m).2]
    exact Alt h (lt_of_le_of_ne (mem_filter.1 hm).2 hne)
  have hB : ‖∑ m with ¬m ≤ i.castSucc, a m * l m - a i.castSucc * (a i.succ * l i.succ / a i.castSucc)‖ ≤
      ε * (‖a i.castSucc‖ * ‖a i.succ * l i.succ / a i.castSucc‖) := by
    rw [nX, (hs _).2, nXa, mul_div_cancel₀ _ hα]
    refine dom _ (fun m => a m * l m) (mem_filter.2 ⟨mem_univ _, not_le.2 hcb⟩) (mul_nonneg h0.le (mul_pos Lb Ab).le) fun m hm hne => ?_
    have hbm : i.succ ≤ m := Fin.castSucc_lt_iff_succ_le.1 (not_le.1 (mem_filter.1 hm).2)
    rw [norm_mul, (hs m).1, (hs m).2, mul_comm]
    exact Clt h (lt_of_le_of_ne hbm (Ne.symm hne))
  obtain ⟨X, c1, c2, c3, c4⟩ := root (fun m => m ≤ i.castSucc) (fun m => a m * l m) l 0 (a i.castSucc) _ h0 h1 hα hX hL hS hA hB
  rw [zero_add] at c3
  refine ⟨X, ?_, c2, c3, ?_⟩
  · have := norm_one_of (c1.trans_lt h1)
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hX)] at this
    rw [this, nX]
  · have e : ∑ m, a m * l m ^ 2 / (l m - X) ^ 2 = ∑ m, a m * l m * X / (l m - X) ^ 2 := by
      have t : ∀ m, a m * l m ^ 2 / (l m - X) ^ 2 = a m * l m * X / (l m - X) ^ 2 + a m * l m / (l m - X) := fun m => by
        have : l m - X ≠ 0 := fun c => c2 m (sub_eq_zero.1 c).symm
        field_simp; ring
      simp only [t, sum_add_distrib, c3, add_zero]
    rw [e]; exact c4

theorem down_all [CompleteSpace F] (h : IsRapidChain ε L A) (l : Fin (j + 1) → F) (a : Fin (j + 1) → Fˣ)
    (hs : ∀ i, ‖l i‖ = L i ∧ ‖(a i).val‖ = A i) (d e : Fˣ) (hd : d.val = ∑ i, (a i).val * l i) (he : e.val = ∑ i, (a i).val) :
    ∃ (l' : Fin j → F) (a' : Fin j → Fˣ), (∀ i, ‖l' i‖ = L i.succ * A i.succ / A i.castSucc) ∧
      (∃ g : GL (Fin (j + 1)) F, act g (mk (diagonal l) (fun i => (a i).val) 1) = yd d e (mk (diagonal l') (fun i => (a' i).val) 1 : X F j)) ∧
      (∀ i, ‖(a' i * a i.castSucc / d ^ 2).val - 1‖ ≤ ε) ∧ ‖(e / a (Fin.last j)).val - 1‖ ≤ ε ∧ ‖d.val‖ = ‖l 0 * (a 0).val‖ := by
  have h1 := h.2.1
  have h0 := h.1
  obtain ⟨s1, s2, s3, s4⟩ := sn h l (fun i => (a i).val) hs
  choose l' n' ne' z' w' using fun i => downRoot h l (fun i => (a i).val) hs i
  have pw : ∀ i, (∑ m, (a m).val * l m ^ 2 / (l m - l' i) ^ 2) ≠ 0 := fun i c => by
    have := norm_one_of ((w' i).trans_lt h1)
    rw [c, zero_div, norm_zero] at this
    exact zero_ne_one this
  have d0 : d.val ≠ 0 := d.ne_zero
  let a' : Fin j → Fˣ := fun i => Units.mk0 (d.val ^ 2 / ∑ m, (a m).val * l m ^ 2 / (l m - l' i) ^ 2) (div_ne_zero (pow_ne_zero 2 d0) (pw i))
  have hne : ∀ i m, l i - l' m ≠ 0 := fun i m c => ne' m i (sub_eq_zero.1 c).symm
  have hinj : Function.Injective l' := by
    have st : ∀ {i i' : Fin j}, i < i' → ‖l' i'‖ < ‖l' i‖ := fun {i i'} hi => by
      rw [n', n']
      have b1 : i.succ < i'.succ := Fin.succ_lt_succ_iff.2 hi
      have b2 : i.castSucc < i'.castSucc := Fin.castSucc_lt_castSucc_iff.2 hi
      have c1 := Clt h b1
      have c2 := Alt h b2
      have p1 := Apos h i.castSucc
      have p2 := Apos h i'.castSucc
      have p3 := mul_pos (pos_of_isRapidChain h i.succ) (Apos h i.succ)
      rw [div_lt_div_iff₀ p2 p1]
      have u : L i'.succ * A i'.succ * A i.castSucc ≤ ε * (L i.succ * A i.succ) * A i.castSucc :=
        mul_le_mul_of_nonneg_right c1 p1.le
      have v : L i.succ * A i.succ * A i.castSucc ≤ L i.succ * A i.succ * (ε * A i'.castSucc) :=
        mul_le_mul_of_nonneg_left c2 p3.le
      have w : ε * (L i.succ * A i.succ * A i.castSucc) ≤ ε * (L i.succ * A i.succ * (ε * A i'.castSucc)) :=
        mul_le_mul_of_nonneg_left v h0.le
      have x : 0 < L i.succ * A i.succ * A i'.castSucc := mul_pos p3 p2
      have y : ε * ε < 1 := by nlinarith
      have y2 := mul_lt_mul_of_pos_right y x
      linarith
    intro i i' c
    rcases lt_trichotomy i i' with g | g | g
    · have := st g; rw [c] at this; exact absurd this (lt_irrefl _)
    · exact g
    · have := st g; rw [c] at this; exact absurd this (lt_irrefl _)
  refine ⟨l', a', n', ?_, ?_, ?_, ?_⟩
  · refine conj_down l (fun i => (a i).val) d e l' (fun i => (a' i).val) hne hinj he.symm hd.symm z' fun m => ?_
    simp only [a', Units.val_mk0]
    exact div_mul_cancel₀ _ (pw m)
  · intro i
    have := inv_near h1 (w' i)
    have e1 : (a' i * a i.castSucc / d ^ 2).val = ((∑ m, (a m).val * l m ^ 2 / (l m - l' i) ^ 2) / (a i.castSucc).val)⁻¹ := by
      simp only [a', Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
      have := pw i
      have := (a i.castSucc).ne_zero
      field_simp
    rw [e1]; exact this
  · have p := Apos h (Fin.last j)
    have e1 : (e / a (Fin.last j)).val - 1 = (∑ i, (a i).val - (a (Fin.last j)).val) / (a (Fin.last j)).val := by
      rw [Units.val_div_eq_div_val, he, sub_div, div_self (a _).ne_zero]
    rw [e1, norm_div, (hs _).2, div_le_iff₀ p]; exact s2
  · rw [hd, s3, norm_mul, (hs 0).1, (hs 0).2]

end main
end CyclicBaseChange.E.DiagonalOrbitInvariants
end
end
section
open Matrix Finset
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.DiagonalOrbitInvariants
variable {F : Type} [NormedField F] [IsUltrametricDist F] {j : ℕ} {ε : ℝ} {L A : Fin (j + 1) → ℝ}

theorem upRoot0 [CompleteSpace F] (h : IsRapidChain ε L A) (d : F) (r p : Fin (j + 1) → F) (C : ℝ) (hC : 0 < C)
    (hr : ∀ m, ‖r m‖ = C ^ 2 / A m) (hp : ∀ k : Fin j, ‖p k.castSucc‖ = L k.succ * A k.succ / A k.castSucc)
    (hp0 : p (Fin.last j) = 0) (i : Fin (j + 1)) (α₀ : F) (hα : ‖α₀‖ = C ^ 2 / (L i * A i))
    (hA : ‖d + ∑ m with m < i, r m / p m - α₀‖ ≤ ε * ‖α₀‖) :
    ∃ X : F, ‖X‖ = L i ∧ (∀ m, X ≠ p m) ∧ d + ∑ m, r m / (p m - X) = 0 ∧
      ‖X * (∑ m, r m * X / (p m - X) ^ 2) / r i - 1‖ ≤ ε := by
  have h0 := h.1
  have h1 := h.2.1
  have Ai := Apos h i
  have Li := pos_of_isRapidChain h i
  have Cc : 0 < C ^ 2 := by positivity
  have LA := mul_pos Li Ai
  have hri : r i ≠ 0 := norm_pos_iff.1 (by rw [hr]; positivity)
  have hα0 : α₀ ≠ 0 := norm_pos_iff.1 (by rw [hα]; positivity)
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = r i / α₀ := ⟨_, rfl⟩
  have nX : ‖X₀‖ = L i := by
    rw [hX₀, norm_div, hr, hα]; field_simp
  have hX : X₀ ≠ 0 := norm_pos_iff.1 (by rw [nX]; exact Li)
  have rX : α₀ * X₀ = r i := by rw [hX₀]; field_simp
  have nαX : ‖α₀‖ * ‖X₀‖ = C ^ 2 / A i := by rw [← norm_mul, rX, hr]
  have hL : ∀ m, m < i → ‖X₀‖ ≤ ε * ‖p m‖ ∧ ‖r m‖ ≤ ‖α₀‖ * ‖p m‖ := fun m hm => by
    obtain ⟨k, rfl⟩ : ∃ k : Fin j, k.castSucc = m :=
      Fin.exists_castSucc_eq.2 (ne_of_lt (lt_of_lt_of_le hm (Fin.le_last i)))
    have hb : k.succ ≤ i := Fin.castSucc_lt_iff_succ_le.1 hm
    have Ak := Apos h k.castSucc
    have Pb := mul_pos (pos_of_isRapidChain h k.succ) (Apos h k.succ)
    have a1 := Alt h hm
    have a2 := chain_product_antitone h hb
    rw [nX, hp, hα, hr]
    constructor
    · rw [← mul_div_assoc, le_div_iff₀ Ak]
      have b1 : L i * A k.castSucc ≤ L i * (ε * A i) := mul_le_mul_of_nonneg_left a1 Li.le
      have b2 : ε * (L i * A i) ≤ ε * (L k.succ * A k.succ) := mul_le_mul_of_nonneg_left a2 h0.le
      linarith
    · have e : C ^ 2 / (L i * A i) * (L k.succ * A k.succ / A k.castSucc) =
          (C ^ 2 / A k.castSucc) * (L k.succ * A k.succ / (L i * A i)) := by field_simp
      rw [e]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div LA).2 a2)
  have hS : ∀ m, ¬m < i → ‖p m‖ ≤ ε * ‖X₀‖ ∧ ‖r m‖ ≤ ‖α₀‖ * ‖X₀‖ := fun m hm => by
    have him := not_lt.1 hm
    rw [nαX, nX, hr]
    refine ⟨?_, div_le_div_of_nonneg_left Cc.le Ai (chain_second_monotone h him)⟩
    by_cases c : m = Fin.last j
    · subst c; rw [hp0, norm_zero]; positivity
    · obtain ⟨k, rfl⟩ : ∃ k : Fin j, k.castSucc = m := Fin.exists_castSucc_eq.2 c
      have Ak := Apos h k.castSucc
      rw [hp, div_le_iff₀ Ak]
      have a1 := Clt h (Fin.castSucc_lt_succ (i := k))
      have a2 := chain_first_antitone h him
      have b : ε * (L k.castSucc * A k.castSucc) ≤ ε * (L i * A k.castSucc) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a2 Ak.le) h0.le
      linarith
  have hB : ‖∑ m with ¬m < i, r m - α₀ * X₀‖ ≤ ε * (‖α₀‖ * ‖X₀‖) := by
    rw [rX, nαX]
    refine dom (univ.filter fun m => ¬m < i) r (mem_filter.2 ⟨mem_univ _, lt_irrefl _⟩) (by positivity) fun m hm hne => ?_
    have him : i < m := lt_of_le_of_ne (not_lt.1 (mem_filter.1 hm).2) (Ne.symm hne)
    have Am := Apos h m
    have a1 := Alt h him
    rw [hr, ← mul_div_assoc, div_le_div_iff₀ Am Ai]
    have := mul_le_mul_of_nonneg_left a1 Cc.le
    linarith
  obtain ⟨X, c1, c2, c3, c4⟩ := root (fun m => m < i) r p d α₀ X₀ h0 h1 hα0 hX hL hS hA hB
  refine ⟨X, ?_, c2, c3, ?_⟩
  · have := norm_one_of (c1.trans_lt h1)
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hX)] at this
    rw [this, nX]
  · have e : X * (∑ m, r m * X / (p m - X) ^ 2) / r i = (X / X₀) * ((∑ m, r m * X / (p m - X) ^ 2) / α₀) := by
      rw [← rX]; field_simp
    rw [e]; exact mul_near h1 c1 c4

theorem upRoot [CompleteSpace F] (h : IsRapidChain ε L A) (d : F) (r p : Fin (j + 1) → F) (hd : ‖d‖ = L 0 * A 0)
    (hr : ∀ m, ‖r m‖ = (L 0 * A 0) ^ 2 / A m) (hp : ∀ k : Fin j, ‖p k.castSucc‖ = L k.succ * A k.succ / A k.castSucc)
    (hp0 : p (Fin.last j) = 0) (i : Fin (j + 1)) :
    ∃ X : F, ‖X‖ = L i ∧ (∀ m, X ≠ p m) ∧ d + ∑ m, r m / (p m - X) = 0 ∧
      ‖X * (∑ m, r m * X / (p m - X) ^ 2) / r i - 1‖ ≤ ε := by
  have h0 := h.1
  have hC : 0 < L 0 * A 0 := mul_pos (pos_of_isRapidChain h 0) (Apos h 0)
  have Cc : 0 < (L 0 * A 0) ^ 2 := by positivity
  refine Fin.cases ?_ (fun k => ?_) i
  · refine upRoot0 h d r p _ hC hr hp hp0 0 d ?_ ?_
    · rw [hd, sq, mul_div_assoc, div_self hC.ne', mul_one]
    · have : (univ.filter fun m : Fin (j + 1) => m < 0) = ∅ := by ext m; simp
      rw [this, sum_empty, add_zero, sub_self, norm_zero]; positivity
  · have hN : ∀ k' : Fin j, ‖r k'.castSucc / p k'.castSucc‖ = (L 0 * A 0) ^ 2 / (L k'.succ * A k'.succ) := fun k' => by
      have := Apos h k'.castSucc
      have := Apos h k'.succ
      have := pos_of_isRapidChain h k'.succ
      rw [norm_div, hr, hp]; field_simp
    have Pb := mul_pos (pos_of_isRapidChain h k.succ) (Apos h k.succ)
    refine upRoot0 h d r p _ hC hr hp hp0 k.succ (r k.castSucc / p k.castSucc) (hN k) ?_
    rw [add_sub_assoc, hN]
    refine norm_add_le_of_le_of_le₆ ?_ (?_)
    · rw [hd, ← mul_div_assoc, le_div_iff₀ Pb]
      have a := Clt h (Fin.succ_pos k)
      have := mul_le_mul_of_nonneg_left a hC.le
      nlinarith
    · rw [← hN]
      rw [hN]
      refine dom (univ.filter fun m => m < k.succ) (fun m => r m / p m) (mem_filter.2 ⟨mem_univ _, Fin.castSucc_lt_succ⟩)
        (by positivity) fun m hm hne => ?_
      have hm1 : m < k.castSucc := lt_of_le_of_ne (Fin.le_castSucc_iff.2 (mem_filter.1 hm).2) hne
      obtain ⟨k', rfl⟩ : ∃ k' : Fin j, k'.castSucc = m :=
        Fin.exists_castSucc_eq.2 (ne_of_lt (lt_of_lt_of_le hm1 (Fin.le_last _)))
      have hk : k' < k := Fin.castSucc_lt_castSucc_iff.1 hm1
      have Pb' := mul_pos (pos_of_isRapidChain h k'.succ) (Apos h k'.succ)
      have a := Clt h (Fin.succ_lt_succ_iff.2 hk)
      show ‖r k'.castSucc / p k'.castSucc‖ ≤ _
      rw [hN, ← mul_div_assoc, div_le_div_iff₀ Pb' Pb]
      have := mul_le_mul_of_nonneg_left a Cc.le
      linarith

theorem up_all [CompleteSpace F] (h : IsRapidChain ε L A) (d e : Fˣ) (l' : Fin j → F) (a' : Fin j → Fˣ)
    (hd : ‖d.val‖ = L 0 * A 0) (he : ‖e.val‖ = A (Fin.last j))
    (hl' : ∀ i : Fin j, ‖l' i‖ = L i.succ * A i.succ / A i.castSucc)
    (ha' : ∀ i : Fin j, ‖(a' i).val‖ = (L 0 * A 0) ^ 2 / A i.castSucc) :
    ∃ (l : Fin (j + 1) → F) (a : Fin (j + 1) → Fˣ), (∀ i, ‖l i‖ = L i ∧ ‖(a i).val‖ = A i) ∧
      (∃ g : GL (Fin (j + 1)) F, act g (mk (diagonal l) (fun i => (a i).val) 1) = yd d e (mk (diagonal l') (fun i => (a' i).val) 1 : X F j)) ∧
      (∀ i, ‖(a' i * a i.castSucc / d ^ 2).val - 1‖ ≤ ε) ∧ ‖(e / a (Fin.last j)).val - 1‖ ≤ ε ∧ ‖d.val‖ = ‖l 0 * (a 0).val‖ := by
  have h1 := h.2.1
  have d0 : d.val ≠ 0 := d.ne_zero
  have e0 : e.val ≠ 0 := e.ne_zero
  have hC : 0 < L 0 * A 0 := mul_pos (pos_of_isRapidChain h 0) (Apos h 0)
  obtain ⟨r, rl, rc⟩ : ∃ r : Fin (j + 1) → F, r (Fin.last j) = d.val ^ 2 / e.val ∧ ∀ k : Fin j, r k.castSucc = (a' k).val :=
    ⟨Fin.lastCases (motive := fun _ => F) (d.val ^ 2 / e.val) (fun k => (a' k).val), by simp, by simp⟩
  obtain ⟨p, pl, pc⟩ : ∃ p : Fin (j + 1) → F, p (Fin.last j) = 0 ∧ ∀ k : Fin j, p k.castSucc = l' k :=
    ⟨Fin.lastCases (motive := fun _ => F) 0 l', by simp, by simp⟩
  have hr : ∀ m, ‖r m‖ = (L 0 * A 0) ^ 2 / A m := fun m => by
    refine Fin.lastCases ?_ (fun k => ?_) m
    · rw [rl, norm_div, norm_pow, hd, he]
    · rw [rc, ha']
  have hp : ∀ k : Fin j, ‖p k.castSucc‖ = L k.succ * A k.succ / A k.castSucc := fun k => by rw [pc, hl']
  choose l nl ne z w using fun i => upRoot h d.val r p hd hr hp pl i
  have hl : ∀ i, l i ≠ 0 := fun i => norm_pos_iff.1 (by rw [nl]; exact pos_of_isRapidChain h i)
  have hri : ∀ i, r i ≠ 0 := fun i => norm_pos_iff.1 (by rw [hr]; have := Apos h i; positivity)
  have tn : ∀ i, ‖l i * (∑ m, r m * l i / (p m - l i) ^ 2) / r i‖ = 1 := fun i => norm_one_of ((w i).trans_lt h1)
  have En : ∀ i, ‖l i * ∑ m, r m * l i / (p m - l i) ^ 2‖ = ‖r i‖ := fun i => by
    have := tn i
    rwa [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (hri i))] at this
  have E0 : ∀ i, l i * (∑ m, r m * l i / (p m - l i) ^ 2) ≠ 0 := fun i =>
    norm_pos_iff.1 (by rw [En]; exact norm_pos_iff.2 (hri i))
  let a : Fin (j + 1) → Fˣ := fun i => Units.mk0 (d.val ^ 2 / (l i * ∑ m, r m * l i / (p m - l i) ^ 2)) (div_ne_zero (pow_ne_zero 2 d0) (E0 i))
  have av : ∀ i, (a i).val = d.val ^ 2 / (l i * ∑ m, r m * l i / (p m - l i) ^ 2) := fun i => rfl
  have hne : ∀ i m, l i - l' m ≠ 0 := fun i m c => ne i m.castSucc (by rw [pc]; exact sub_eq_zero.1 c)
  have hne' : ∀ i m, l' m - l i ≠ 0 := fun i m c => hne i m (by rw [← neg_sub, c, neg_zero])
  have hinj : Function.Injective l := by
    intro i i' c
    have : L i = L i' := by rw [← nl, ← nl, c]
    rcases lt_trichotomy i i' with g | g | g
    · exact absurd this (Llt h g).ne'
    · exact g
    · exact absurd this (Llt h g).ne
  have hE : ∀ i, l i * ∑ m, r m * l i / (p m - l i) ^ 2 = l i ^ 2 * ∑ m, (a' m).val / (l i - l' m) ^ 2 + d.val ^ 2 / e.val := fun i => by
    have t : ∀ m, (a' m).val * l i / (l' m - l i) ^ 2 = l i * ((a' m).val / (l i - l' m) ^ 2) := fun m => by
      rw [← neg_sub (l i) (l' m), neg_sq]; ring
    rw [Fin.sum_univ_castSucc]
    simp only [rc, pc, rl, pl, t, ← mul_sum]
    have := hl i
    field_simp
    ring
  refine ⟨l, a, fun i => ⟨nl i, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [av, norm_div, En, hr, norm_pow, hd]
    have := Apos h i
    have q1 := pos_of_isRapidChain h 0
    have q2 := Apos h 0
    field_simp
  · refine conj_up l (fun i => (a i).val) d e l' (fun i => (a' i).val) hne hinj hl (fun i => ?_) (fun i => ?_)
    · have zi := z i
      rw [Fin.sum_univ_castSucc] at zi
      simp only [rc, pc, rl, pl] at zi
      have t : ∀ m, (a' m).val / (l i - l' m) = -((a' m).val / (l' m - l i)) := fun m => by
        rw [← neg_sub (l' m) (l i), div_neg]
      simp only [t, sum_neg_distrib]
      have q : d.val ^ 2 / e.val / (0 - l i) = -(d.val ^ 2 / (e.val * l i)) := by
        have := hl i
        field_simp
        ring
      rw [q] at zi
      linear_combination (-1) * zi
    · rw [← hE, av]; exact div_mul_cancel₀ _ (E0 i)
  · intro i
    have := inv_near h1 (w i.castSucc)
    have e1 : (a' i * a i.castSucc / d ^ 2).val = (l i.castSucc * (∑ m, r m * l i.castSucc / (p m - l i.castSucc) ^ 2) / r i.castSucc)⁻¹ := by
      simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val, av, rc]
      have n1 := (a' i).ne_zero
      have n2 := E0 i.castSucc
      field_simp
    rw [e1]; exact this
  · have e1 : (e / a (Fin.last j)).val = l (Fin.last j) * (∑ m, r m * l (Fin.last j) / (p m - l (Fin.last j)) ^ 2) / r (Fin.last j) := by
      simp only [Units.val_div_eq_div_val, av, rl]
      field_simp
    rw [e1]; exact w _
  · have n0 : ‖(a 0).val‖ = A 0 := by
      rw [av, norm_div, En, hr, norm_pow, hd]
      have q1 := pos_of_isRapidChain h 0
      have q2 := Apos h 0
      field_simp
    rw [norm_mul, nl, n0, hd]

end CyclicBaseChange.E.DiagonalOrbitInvariants
end
end
section
open Matrix Finset
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E

theorem DiagonalOrbitInvariants.d1_mk {F : Type} [Field F] {j : ℕ} (l a : Fin j → F) : d1 (mk (diagonal l) a 1 : X F j) = ∑ i, a i * l i := by
  show a ⬝ᵥ (diagonal l *ᵥ 1) = _
  simp [dotProduct, mulVec_diagonal]

theorem DiagonalOrbitInvariants.d2_mk {F : Type} [Field F] {j : ℕ} (l a : Fin j → F) : d2 (mk (diagonal l) a 1 : X F j) = ∑ i, a i := by
  show a ⬝ᵥ 1 = _
  simp [dotProduct]

theorem shN : ShN := by
  intro K _ _ v j ε L A l a h hs
  have := DiagonalOrbitInvariants.sn h l (fun i => (a i).val) hs
  exact ⟨(DiagonalOrbitInvariants.d1_mk l _).symm ▸ this.2.2.1, (DiagonalOrbitInvariants.d2_mk l _).symm ▸ this.2.2.2⟩

theorem shD : ShD := by
  intro K _ _ v j ε L A l a d e h hs hd he
  obtain ⟨l', a', n, g, c1, c2, c3⟩ := DiagonalOrbitInvariants.down_all h l a hs d e (hd.trans (DiagonalOrbitInvariants.d1_mk l _)) (he.trans (DiagonalOrbitInvariants.d2_mk l _))
  refine ⟨l', a', n, ?_⟩
  unfold Rel
  exact ⟨g, c1, c2, c3⟩

theorem shU : ShU := by
  intro K _ _ v j ε L A d e l' a' h hd he hs
  obtain ⟨l, a, n, g, c1, c2, c3⟩ := DiagonalOrbitInvariants.up_all h d e l' a' hd he (fun i => (hs i).1) (fun i => (hs i).2)
  refine ⟨l, a, n, ?_⟩
  unfold Rel
  exact ⟨g, c1, c2, c3⟩

end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
namespace SmoothVectorCosetAverage
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
theorem act_one (p : LocalTripleSpace v k) : act 1 p = p := by
  funext i; rcases i with ⟨a, b⟩ | a | a <;> simp [act, mk, mt, rw, cl]
theorem act_act (x y : LocalGL₅ v k) (p : LocalTripleSpace v k) : act y (act x p) = act (x * y) p := by
  simp only [act, matrixPart_mk₃, rw_mk, cl_mk, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, vecMul_vecMul, mulVec_mulVec]
theorem cont_act : Continuous fun p : LocalGL₅ v k × LocalTripleSpace v k => act p.1 p.2 := by
  have v1 : Continuous fun p : LocalGL₅ v k × LocalTripleSpace v k => p.1.val := Units.continuous_val.comp continuous_fst
  have v2 : Continuous fun p : LocalGL₅ v k × LocalTripleSpace v k => (p.1⁻¹).val := Units.continuous_val.comp continuous_fst.inv
  exact cont_mk ((v2.matrix_mul (continuous_matrixPart₄.comp continuous_snd)).matrix_mul v1)
    (Continuous.matrix_vecMul (cont_rw.comp continuous_snd) v1) (Continuous.matrix_mulVec v2 (cont_cl.comp continuous_snd))
theorem cont_act' (x : LocalGL₅ v k) : Continuous (act x : LocalTripleSpace v k → LocalTripleSpace v k) :=
  cont_act.comp (f := fun p : LocalTripleSpace v k => (x, p)) (Continuous.prodMk continuous_const continuous_id)
def ax (x : LocalGL₅ v k) : LocalTripleSpace v k ≃ₜ LocalTripleSpace v k where
  toFun := act x
  invFun := act x⁻¹
  left_inv p := by
    show act x⁻¹ (act x p) = p
    rw [act_act, mul_inv_cancel, act_one]
  right_inv p := by
    show act x (act x⁻¹ p) = p
    rw [act_act, inv_mul_cancel, act_one]
  continuous_toFun := cont_act' _
  continuous_invFun := cont_act' _
theorem locallyConstantCompact_const_mul {A : Type} [TopologicalSpace A] {f : A → ℂ} (a : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (c : ℂ) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun x => c * f x :=
  ⟨(IsLocallyConstant.const _).mul a.1, a.2.mul_left⟩
theorem lcc_comp_act {q : LocalTripleSpace v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ q) (x : LocalGL₅ v k) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun p => q (act x p) :=
  GeneralProductFunction.locallyConstantCompact_comp_homeomorph₂ (ax x) h
theorem det_act (x : LocalGL₅ v k) (p : LocalTripleSpace v k) : (mt (act x p)).det = (mt p).det := by
  have : (x⁻¹).val.det * x.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  show ((x⁻¹).val * mt p * x.val).det = _
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, this, one_mul]
theorem inv_act {q : LocalTripleSpace v k → ℂ} (h : Inv q) (x : LocalGL₅ v k) (c : ℂ) : Inv fun p => c * q (act x p) := fun p e => by
  rw [← det_act x p]
  exact h _ (right_ne_zero_of_mul e)
def ConjugateIntegralSubgroup (x : LocalGL₅ v k) : Subgroup (LocalGL₅ v k) := (SymplecticTransfer.IntegralGLSubgroup v (Fin k)).comap (MulAut.conj x⁻¹).toMonoidHom
theorem mem_conjugateIntegralSubgroup {x z : LocalGL₅ v k} : z ∈ ConjugateIntegralSubgroup x ↔ x⁻¹ * z * x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) := by
  simp [ConjugateIntegralSubgroup]
theorem Kc_eq_preimage_conj_integralGL (x : LocalGL₅ v k) : (ConjugateIntegralSubgroup x : Set (LocalGL₅ v k)) = (fun z : LocalGL₅ v k => x⁻¹ * z * x) ⁻¹' (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (LocalGL₅ v k)) := by
  ext z; exact mem_conjugateIntegralSubgroup
theorem isOpen_conjugateIntegralSubgroup (x : LocalGL₅ v k) : IsOpen (ConjugateIntegralSubgroup x : Set (LocalGL₅ v k)) := by
  have c : Continuous fun z : LocalGL₅ v k => x⁻¹ * z * x := (continuous_const.mul continuous_id).mul continuous_const
  rw [Kc_eq_preimage_conj_integralGL]
  exact IsOpen.preimage c SymplecticTransfer.integralGLSubgroup_open
theorem isCompact_conjugateIntegralSubgroup (x : LocalGL₅ v k) : IsCompact (ConjugateIntegralSubgroup x : Set (LocalGL₅ v k)) := by
  have c : Continuous fun z : LocalGL₅ v k => x * z * x⁻¹ := (continuous_const.mul continuous_id).mul continuous_const
  have e : (ConjugateIntegralSubgroup x : Set (LocalGL₅ v k)) = (fun z : LocalGL₅ v k => x * z * x⁻¹) '' (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (LocalGL₅ v k)) := by
    ext z
    constructor
    · intro h
      exact ⟨_, mem_conjugateIntegralSubgroup.1 h, by group⟩
    · rintro ⟨w, hw, rfl⟩
      refine mem_conjugateIntegralSubgroup.2 ?_
      have : x⁻¹ * (x * w * x⁻¹) * x = w := by group
      rwa [this]
  rw [e]
  exact (SymplecticTransfer.integralGLSubgroup_compact (v := v) (ι := Fin k)).image c
theorem K_clopen : IsClopen (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (LocalGL₅ v k)) := ⟨SymplecticTransfer.integralGLSubgroup_compact.isClosed, SymplecticTransfer.integralGLSubgroup_open⟩
theorem vt (x : LocalGL₅ v k) (b : LocalVector₂ v k) : b ᵥ* (inverseTransposeLocal x).val = (x⁻¹).val *ᵥ b := by
  show b ᵥ* ((x⁻¹).val)ᵀ = _
  rw [Matrix.vecMul_transpose]
theorem norm_det_iTv_mul_norm_det (l : LocalGL₅ v k) : ‖(inverseTransposeLocal l).val.det‖ * ‖l.val.det‖ = 1 := by
  have : (inverseTransposeLocal l).val.det * l.val.det = 1 := by
    show (((l⁻¹).val)ᵀ).det * l.val.det = 1
    rw [Matrix.det_transpose, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  rw [← norm_mul, this, norm_one]
theorem c2_i (C : UnitaryIdeleCharacterPair K) (x : LocalGL₅ v k) : (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det (inverseTransposeLocal x))) : ℂ) = (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) : ℂ)⁻¹ := by
  have e : GeneralLinearGroup.det (inverseTransposeLocal x) * GeneralLinearGroup.det x = 1 := Units.ext (by
    show (((x⁻¹).val)ᵀ).det * x.val.det = 1
    rw [Matrix.det_transpose, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
  have e2 : localIdeleEmbedding₂ v (GeneralLinearGroup.det (inverseTransposeLocal x)) * localIdeleEmbedding₂ v (GeneralLinearGroup.det x) = 1 := by
    have := (jIH v).map_mul (GeneralLinearGroup.det (inverseTransposeLocal x)) (GeneralLinearGroup.det x)
    rw [e, map_one] at this
    exact this.symm
  have e3 := congrArg (fun z => (C.χ₂ z : ℂ)) e2
  simp only [map_mul, Units.val_mul, map_one, Units.val_one] at e3
  exact eq_inv_of_mul_eq_one_left e3
theorem RT_LA_integralGL_eq_LA_Kc (C : UnitaryIdeleCharacterPair K) (x : LocalGL₅ v k) (q : LocalTripleSpace v k → ℂ) :
    TwistedTranslate C x (inverseTransposeLocal x) (LA (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (LocalGL₅ v k)) q) = LA (ConjugateIntegralSubgroup x : Set (LocalGL₅ v k)) (fun p => localDetCharacterRatio C x * q (act x p)) := by
  funext y
  obtain ⟨y₁, y₂, a, b⟩ := y
  have e : pairTranslation x (inverseTransposeLocal x) (y₁, y₂, a, b) = (x⁻¹ * y₁ * x, x⁻¹ * y₂ * x, a ᵥ* x.val, (x⁻¹).val *ᵥ b) := by
    simp only [pairTranslation, iTv_iTv, vt]
  unfold TwistedTranslate
  rw [e, c2_i]
  unfold LA
  simp only [SetLike.mem_coe, mem_conjugateIntegralSubgroup]
  split_ifs with h
  · have g1 : x⁻¹ * y₁ * x * (x⁻¹ * y₂ * x)⁻¹ = x⁻¹ * (y₁ * y₂⁻¹) * x := by group
    have g2 : (x⁻¹ * y₂ * x).val *ᵥ ((x⁻¹).val *ᵥ b) = (x⁻¹).val *ᵥ (y₂.val *ᵥ b) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_right]
    rw [g1, g2]
    simp only [localDetCharacterRatio, act, matrixPart_mk₃, rw_mk, cl_mk, Units.val_mul, div_eq_mul_inv]
  · simp
theorem RT_one_iTv_LA (C : UnitaryIdeleCharacterPair K) {l : LocalGL₅ v k} (hl : ‖l.val.det‖ = 1) (A : Set (LocalGL₅ v k)) (h : LocalTripleSpace v k → ℂ) :
    TwistedTranslate C 1 (inverseTransposeLocal l) (LA A h) = LA {z | z * l ∈ A} h := by
  have n' : ‖(inverseTransposeLocal l).val.det‖ = 1 := by simpa [hl] using norm_det_iTv_mul_norm_det l
  funext y
  obtain ⟨y₁, y₂, a, b⟩ := y
  unfold TwistedTranslate
  rw [act2_one_inverseTransposeLocal, c2 C n', c1 C (u := (1 : LocalGL₅ v k)) (by simp), mul_one, one_mul]
  unfold LA
  simp only [Set.mem_ofPred_eq]
  split_ifs with m
  · have g1 : y₁ * l * (y₂ * l)⁻¹ = y₁ * y₂⁻¹ := by group
    have g2 : (y₂ * l).val *ᵥ ((l⁻¹).val *ᵥ b) = y₂.val *ᵥ b := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right]
    rw [g1, g2]
  · rfl
theorem JF_LA_eq_card_mul {b : Bool} {Δ : (LocalGL₅ v k × LocalGL₅ v k → ℂ) →ₗ[ℂ] ℂ} (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {U : Set (LocalGL₅ v k)} (hU : IsClopen U)
    (hUc : IsCompact U) {h : LocalTripleSpace v k → ℂ} (hh : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ h) (hI : Inv h) {A : Set (LocalGL₅ v k)} {s : Finset (LocalGL₅ v k)}
    (hs : ∀ κ ∈ s, ‖κ.val.det‖ = 1) (hsub : ∀ κ ∈ s, ∀ z, z * κ⁻¹ ∈ U → z ∈ A) (hp : ∀ a ∈ A, ∃! κ, κ ∈ s ∧ a * κ⁻¹ ∈ U) :
    DeterminantShellIntegral C Δ r (LA A h) = s.card * DeterminantShellIntegral C Δ r (LA U h) := by
  have hs' : ∀ κ ∈ s, ‖(κ⁻¹).val.det‖ = 1 := fun κ hκ => by
    have := norm_det_mul₂ κ⁻¹ κ
    rw [inv_mul_cancel, hs κ hκ, mul_one] at this
    simpa using this.symm
  have lU := lcc_LA_of_isClopen_isCompact hU hUc hh hI
  have e : LA A h = fun y => ∑ κ ∈ s, TwistedTranslate C 1 (inverseTransposeLocal κ⁻¹) (LA U h) y := by
    funext y
    have t : ∀ κ ∈ s, TwistedTranslate C 1 (inverseTransposeLocal κ⁻¹) (LA U h) y = LA {z | z * κ⁻¹ ∈ U} h y := fun κ hκ => by
      rw [RT_one_iTv_LA C (hs' κ hκ)]
    rw [Finset.sum_congr rfl t]
    by_cases m : y.2.1 ∈ A
    · obtain ⟨κ, ⟨k1, k2⟩, u⟩ := hp _ m
      rw [Finset.sum_eq_single κ]
      · unfold LA
        rw [if_pos m, if_pos (show y.2.1 ∈ {z | z * κ⁻¹ ∈ U} from k2)]
      · intro c hc n
        unfold LA
        rw [if_neg (show y.2.1 ∉ {z | z * c⁻¹ ∈ U} from fun w => n (u c ⟨hc, w⟩))]
      · exact fun n => absurd k1 n
    · unfold LA
      rw [if_neg m]
      refine (Finset.sum_eq_zero fun κ hκ => ?_).symm
      rw [if_neg (show y.2.1 ∉ {z | z * κ⁻¹ ∈ U} from fun w => m (hsub κ hκ _ w))]
  rw [e, JF_finset_sum hΔ C r s fun κ _ => lcc_RT_of_lcc C _ _ lU]
  have : ∀ κ ∈ s, DeterminantShellIntegral C Δ r (TwistedTranslate C 1 (inverseTransposeLocal κ⁻¹) (LA U h)) = DeterminantShellIntegral C Δ r (LA U h) := fun κ hκ => JF_RT_of_norm_det_mul_eq_one hΔ C r lU _ _ (by
    have := norm_det_iTv_mul_norm_det κ⁻¹
    rw [hs' κ hκ, mul_one] at this
    simp [this])
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
theorem card_eq (x : LocalGL₅ v k) {U : Subgroup (LocalGL₅ v k)} (hU : IsOpen (U : Set (LocalGL₅ v k))) (hUc : IsCompact (U : Set (LocalGL₅ v k)))
    {s₁ s₂ : Finset (LocalGL₅ v k)} (h1 : ∀ κ ∈ s₁, ∀ z, z * κ⁻¹ ∈ U → z ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) (h2 : ∀ κ ∈ s₂, ∀ z, z * κ⁻¹ ∈ U → z ∈ ConjugateIntegralSubgroup x)
    (p1 : ∀ a ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), ∃! κ, κ ∈ s₁ ∧ a * κ⁻¹ ∈ U) (p2 : ∀ a ∈ ConjugateIntegralSubgroup x, ∃! κ, κ ∈ s₂ ∧ a * κ⁻¹ ∈ U) : s₁.card = s₂.card := by
  let μ : Measure (LocalGL₅ v k) := SymplecticTransfer.normalizedHaar (LocalGL₅ v k) (SymplecticTransfer.IntegralGLSubgroup v (Fin k))
  have : μ.IsHaarMeasure := SymplecticTransfer.haarGL_haar
  have mT : ∀ κ : LocalGL₅ v k, MeasurableSet {z | z * κ⁻¹ ∈ U} := fun κ =>
    (hU.preimage (continuous_id.mul continuous_const)).measurableSet
  have vT : ∀ κ : LocalGL₅ v k, μ {z | z * κ⁻¹ ∈ U} = μ U := fun κ => measure_preimage_mul_right μ κ⁻¹ (U : Set (LocalGL₅ v k))
  have a1 := meas_cells μ (A := (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (LocalGL₅ v k))) (s := s₁) (T := fun κ => {z | z * κ⁻¹ ∈ U}) (m := μ U)
    (fun κ _ => mT κ) (fun κ _ => vT κ) (fun κ h z hz => h1 κ h z hz) p1
  have a2 := meas_cells μ (A := (ConjugateIntegralSubgroup x : Set (LocalGL₅ v k))) (s := s₂) (T := fun κ => {z | z * κ⁻¹ ∈ U}) (m := μ U)
    (fun κ _ => mT κ) (fun κ _ => vT κ) (fun κ h z hz => h2 κ h z hz) p2
  have a3 : μ (ConjugateIntegralSubgroup x) = μ (SymplecticTransfer.IntegralGLSubgroup v (Fin k)) := by
    rw [Kc_eq_preimage_conj_integralGL]
    have : (fun z : LocalGL₅ v k => x⁻¹ * z * x) ⁻¹' (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (LocalGL₅ v k)) =
        (fun z => x⁻¹ * z) ⁻¹' ((fun z => z * x) ⁻¹' (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (LocalGL₅ v k))) := rfl
    rw [this, measure_preimage_mul, measure_preimage_mul_right]
  rw [a1, a2] at a3
  have u0 : μ U ≠ 0 := (hU.measure_pos μ ⟨1, U.one_mem⟩).ne'
  have u1 : μ U ≠ ⊤ := hUc.measure_lt_top.ne
  have := (ENNReal.mul_left_inj u0 u1).1 a3
  exact (Nat.cast_inj.1 this).symm
theorem JF_lift_muv_mul_act {b : Bool} {Δ : (LocalGL₅ v k × LocalGL₅ v k → ℂ) →ₗ[ℂ] ℂ} (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {q : LocalTripleSpace v k → ℂ} (hq : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ q) (hI : Inv q)
    (x : LocalGL₅ v k) : DeterminantShellIntegral C Δ r (lift fun p => localDetCharacterRatio C x * q (act x p)) = DeterminantShellIntegral C Δ r (lift q) := by
  let U : Subgroup (LocalGL₅ v k) := SymplecticTransfer.IntegralGLSubgroup v (Fin k) ⊓ ConjugateIntegralSubgroup x
  have cK : IsClopen (ConjugateIntegralSubgroup x : Set (LocalGL₅ v k)) := ⟨(isCompact_conjugateIntegralSubgroup x).isClosed, isOpen_conjugateIntegralSubgroup x⟩
  have hUo : IsClopen (U : Set (LocalGL₅ v k)) := (K_clopen (v := v) (k := k)).inter cK
  have hUc : IsCompact (U : Set (LocalGL₅ v k)) := (SymplecticTransfer.integralGLSubgroup_compact (v := v) (ι := Fin k)).inter_right cK.isClosed
  obtain ⟨s₁, k1, p1⟩ := cosetsR hUo.isOpen (SymplecticTransfer.integralGLSubgroup_compact (v := v) (ι := Fin k)) fun a ha u hu => mul_mem hu.1 ha
  obtain ⟨s₂, k2, p2⟩ := cosetsR hUo.isOpen (isCompact_conjugateIntegralSubgroup x) fun a ha u hu => mul_mem hu.2 ha
  have sub1 : ∀ κ ∈ s₁, ∀ z, z * κ⁻¹ ∈ U → z ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) := fun κ h z hz => by
    have := mul_mem hz.1 (k1 κ h)
    simpa using this
  have sub2 : ∀ κ ∈ s₂, ∀ z, z * κ⁻¹ ∈ U → z ∈ ConjugateIntegralSubgroup x := fun κ h z hz => by
    have := mul_mem hz.2 (k2 κ h)
    simpa using this
  have ce := card_eq x hUo.isOpen hUc sub1 sub2 p1 p2
  have n1 : ∀ κ ∈ s₁, ‖κ.val.det‖ = 1 := fun κ h => SymplecticTransfer.norm_det_integralGLSubgroup (k1 κ h)
  have n2 : ∀ κ ∈ s₂, ‖κ.val.det‖ = 1 := fun κ h => by
    have a := SymplecticTransfer.norm_det_integralGLSubgroup (mem_conjugateIntegralSubgroup.1 (k2 κ h))
    have b' := norm_det_mul₂ x⁻¹ x
    rw [inv_mul_cancel] at b'
    rw [norm_det_mul₂, norm_det_mul₂, mul_right_comm, ← b'] at a
    simpa using a
  have lh := locallyConstantCompact_const_mul (lcc_comp_act hq x) (localDetCharacterRatio C x)
  have ih := inv_act hI x (localDetCharacterRatio C x)
  have e1 := JF_LA_eq_card_mul hΔ C r hUo hUc lh ih n1 sub1 p1
  have e2 := JF_LA_eq_card_mul hΔ C r hUo hUc lh ih n2 sub2 p2
  have e3 : DeterminantShellIntegral C Δ r (lift q) = DeterminantShellIntegral C Δ r (LA (ConjugateIntegralSubgroup x : Set (LocalGL₅ v k)) fun p => localDetCharacterRatio C x * q (act x p)) := by
    rw [← RT_LA_integralGL_eq_LA_Kc, lift_eq]
    refine (JF_RT_of_norm_det_mul_eq_one hΔ C r (lcc_LA_of_isClopen_isCompact K_clopen SymplecticTransfer.integralGLSubgroup_compact hq hI) _ _ ?_).symm
    rw [mul_comm]
    exact norm_det_iTv_mul_norm_det x
  rw [e3, lift_eq, e1, e2, ce]
end SmoothVectorCosetAverage
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
namespace SmoothVectorCosetAverage
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
abbrev LocalMatrix₃ (v : Pl K) (k : ℕ) : Type := Matrix (Fin k) (Fin k) (Fv K v)
def ex0 : ((LocalMatrix₃ v k × LocalVector₂ v k) × LocalVector₂ v k) ≃ₜ LocalTripleSpace v k where
  toFun t := mk t.1.1 t.1.2 t.2
  invFun p := ((mt p, rw p), cl p)
  left_inv t := rfl
  right_inv p := mk_eta p
  continuous_toFun := cont_mk (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd
  continuous_invFun := (continuous_matrixPart₄.prodMk cont_rw).prodMk cont_cl
def swapVectorFactors {H V : Type} [TopologicalSpace H] [TopologicalSpace V] : ((H × V) × V) ≃ₜ ((H × V) × V) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv p := rfl
  right_inv p := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem locallyConstantCompactSupport_Fl {g : LocalTripleSpace v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (LocalPartialFourier 1 g) := by
  have a := GeneralProductFunction.locallyConstantCompact_comp_homeomorph₂ (ex0 (v := v) (k := k)).symm
    (GeneralProductFunction.hat_par (GeneralProductFunction.locallyConstantCompact_comp_homeomorph₂ swapVectorFactors (GeneralProductFunction.hat_par (GeneralProductFunction.locallyConstantCompact_comp_homeomorph₂ (ex0 (v := v) (k := k)) h))) )
  convert a using 1
  funext p
  simp only [LocalPartialFourier, one_smul]
  rfl
theorem hat_0 (y : LocalVector₂ v k) : hat (psi v) (fun _ : LocalVector₂ v k => (0 : ℂ)) y = 0 := by simp [hat]
theorem inv_localPartialFourier {g : LocalTripleSpace v k → ℂ} (i : Inv g) : Inv (LocalPartialFourier 1 g) := fun p e => by
  by_contra d
  refine e ?_
  have z : ∀ y y', g (mk (mt p) y y') = 0 := fun y y' => by
    by_contra w
    exact i _ w d
  simp only [LocalPartialFourier, z, hat_0]
def io0 (p : LocalTripleSpace v k) : LocalTripleSpace v k := mk (mt p)⁻¹ (rw p) (cl p)
theorem involutionPullback_eq_ite (g : LocalTripleSpace v k → ℂ) (p : LocalTripleSpace v k) : io g p = if (mt p).det ≠ 0 then g (io0 p) else 0 := rfl
theorem det_involution_ne_zero {p : LocalTripleSpace v k} (h : (mt p).det ≠ 0) : (mt (io0 p)).det ≠ 0 := by
  show ((mt p)⁻¹).det ≠ 0
  rw [Matrix.det_nonsing_inv]
  simpa [Ring.inverse_eq_inv'] using h
theorem involution_involution₂ {p : LocalTripleSpace v k} (h : (mt p).det ≠ 0) : io0 (io0 p) = p := by
  show mk ((mt p)⁻¹)⁻¹ (rw p) (cl p) = p
  rw [Matrix.nonsing_inv_nonsing_inv _ (by simpa using h), mk_eta]
theorem continuousOn_involution : ContinuousOn (io0 : LocalTripleSpace v k → LocalTripleSpace v k) {p | (mt p).det ≠ 0} := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have cm : Continuous fun z : {p : LocalTripleSpace v k | (mt p).det ≠ 0} => mt z.1 := continuous_matrixPart₄.comp continuous_subtype_val
  have e : ∀ z : {p : LocalTripleSpace v k | (mt p).det ≠ 0}, (mt z.1)⁻¹ = ((mt z.1).det)⁻¹ • (mt z.1).adjugate := fun z => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have c : Continuous fun z : {p : LocalTripleSpace v k | (mt p).det ≠ 0} => (mt z.1)⁻¹ := by
    simp only [e]
    exact (cm.matrix_det.inv₀ fun z => z.2).smul cm.matrix_adjugate
  exact cont_mk c (cont_rw.comp continuous_subtype_val) (cont_cl.comp continuous_subtype_val)
theorem locallyConstantCompactSupport_io {h : LocalTripleSpace v k → ℂ} (hh : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ h) (hI : Inv h) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (io h) := by
  have hz : ∀ p ∈ tsupport h, (mt p).det ≠ 0 := fun p hp => hI p (tsupport_subset_of_isLocallyConstant hh.1 hp)
  have cz : IsCompact (io0 '' tsupport h) := hh.2.isCompact.image_of_continuousOn (continuousOn_involution.mono hz)
  have sup : ∀ p, io h p ≠ 0 → p ∈ io0 '' tsupport h := fun p e => by
    rw [involutionPullback_eq_ite] at e
    split_ifs at e with d
    · exact ⟨io0 p, subset_tsupport _ e, involution_involution₂ d⟩
    · exact absurd rfl e
  have hD : IsOpen {p : LocalTripleSpace v k | (mt p).det ≠ 0} := isOpen_ne_fun continuous_matrixPart₄.matrix_det continuous_const
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_, HasCompactSupport.intro cz fun x hx => ?_⟩
  · by_cases d : (mt p).det ≠ 0
    · have ca : ContinuousAt io0 p := continuousOn_involution.continuousAt (hD.mem_nhds d)
      filter_upwards [hD.mem_nhds d, ca.eventually (hh.1.eventually_eq (io0 p))] with q a1 a2
      rw [involutionPullback_eq_ite, involutionPullback_eq_ite, if_pos a1, if_pos d, a2]
    · have pz : p ∉ io0 '' tsupport h := by
        rintro ⟨q, hq, rfl⟩
        exact d (det_involution_ne_zero (hz q hq))
      filter_upwards [cz.isClosed.isOpen_compl.mem_nhds pz] with q a
      have e1 : io h q = 0 := by
        by_contra e
        exact a (sup q e)
      have e2 : io h p = 0 := by
        by_contra e
        exact pz (sup p e)
      rw [e1, e2]
  · by_contra e
    exact hx (sup x e)
theorem hat_K {κ : LocalGL₅ v k} (hκ : κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) (f : LocalVector₂ v k → ℂ) (a : LocalVector₂ v k) :
    hat (psi v) (fun y => f ((κ⁻¹).val *ᵥ y)) a = hat (psi v) f (a ᵥ* κ.val) := by
  have : (SymplecticTransfer.integralVectorHaar k v).IsAddHaarMeasure := SymplecticTransfer.vectorVolume_spec.1
  have i := SymplecticTransfer.vec_integral_vecMul (SymplecticTransfer.integralVectorHaar k v) (inverseTransposeLocal κ) fun w => f w * (psi v (w ⬝ᵥ (a ᵥ* κ.val)) : ℂ)
  have n : ‖(inverseTransposeLocal κ).val.det‖ = 1 := by simpa [SymplecticTransfer.norm_det_integralGLSubgroup hκ] using norm_det_iTv_mul_norm_det κ
  have d : ∀ x : LocalVector₂ v k, ((κ⁻¹).val *ᵥ x) ⬝ᵥ (a ᵥ* κ.val) = x ⬝ᵥ a := fun x => by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one, dotProduct_comm]
  simp only [vt, d, n, inv_one, Complex.ofReal_one, one_mul] at i
  unfold hat
  rw [i]
theorem Fdv_val (g : LocalTripleSpace v k → ℂ) (g₁ : LocalGL₅ v k) {g₂ : LocalGL₅ v k} (h : g₂ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) (a b : LocalVector₂ v k) :
    Fdv (lift g) (g₁, g₂, a, b) = LocalPartialFourier 1 g (mk (g₁⁻¹ * g₂).val (a ᵥ* g₂.val) b) := by
  have e : ∀ y, (fun y' => lift g (g₁⁻¹, g₂⁻¹, y, y')) = fun y' => (fun z => g (mk (g₁⁻¹ * g₂).val y z)) ((g₂⁻¹).val *ᵥ y') := fun y => by
    funext y'
    have : lift g (g₁⁻¹, g₂⁻¹, y, y') = g (mk (g₁⁻¹ * g₂⁻¹⁻¹).val y ((g₂⁻¹).val *ᵥ y')) := if_pos (inv_mem h)
    rw [this, inv_inv]
  unfold Fdv LocalPartialFourier
  simp only [one_smul, rw_mk, cl_mk, matrixPart_mk₃, e]
  congr 1
  funext y
  exact hat_K h (fun z => g (mk (g₁⁻¹ * g₂).val y z)) a
theorem Fdv_supp {g : LocalTripleSpace v k → ℂ} (x : YL v k) (h : Fdv (lift g) x ≠ 0) : x.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) := by
  by_contra m
  refine h ?_
  have z : ∀ y y', lift g (x.1⁻¹, x.2.1⁻¹, y, y') = 0 := fun y y' => if_neg fun w => m (by simpa using inv_mem w)
  simp only [Fdv, z, hat_0]
end SmoothVectorCosetAverage
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
namespace SmoothVectorCosetAverage
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
theorem cut {f : LocalTripleSpace v k → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (hI : Inv f) : ∃ D : Set (LocalTripleSpace v k), IsClopen D ∧ (∀ p ∈ D, (mt p).det ≠ 0) ∧
    (∀ (x : LocalGL₅ v k) p, act x p ∈ D ↔ p ∈ D) ∧ ∀ p, f p ≠ 0 → p ∈ D := by
  let W : LocalTripleSpace v k → Set (LocalTripleSpace v k) := fun p => {q | ‖(mt q).det‖ = ‖(mt p).det‖}
  have cd : Continuous fun q : LocalTripleSpace v k => (mt q).det := continuous_matrixPart₄.matrix_det
  have cl' : ∀ p, (mt p).det ≠ 0 → IsClopen (W p) := fun p h => by
    have := (IsUltrametricDist.isClopen_sphere (0 : Fv K v) (r := ‖(mt p).det‖) (norm_ne_zero_iff.2 h)).preimage cd
    convert this using 1
    ext q
    simp [W]
  have hz : ∀ p ∈ tsupport f, (mt p).det ≠ 0 := fun p hp => hI p (tsupport_subset_of_isLocallyConstant hf.1 hp)
  obtain ⟨t, ht, cov⟩ := hf.2.isCompact.elim_nhds_subcover W (fun p hp => (cl' p (hz p hp)).isOpen.mem_nhds rfl)
  refine ⟨⋃ p ∈ t, W p, Set.Finite.isClopen_biUnion t.finite_toSet fun p hp => cl' p (hz p (ht p hp)), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, ha, e⟩ := Set.mem_iUnion₂.1 hp
    have e' : ‖(mt p).det‖ = ‖(mt a).det‖ := e
    exact norm_ne_zero_iff.1 (e' ▸ norm_ne_zero_iff.2 (hz a (ht a ha)))
  · intro x p
    have : ∀ a, act x p ∈ W a ↔ p ∈ W a := fun a => by
      show ‖(mt (act x p)).det‖ = _ ↔ ‖(mt p).det‖ = _
      rw [det_act]
    simp only [Set.mem_iUnion, this]
  · intro p h
    exact cov (subset_tsupport _ h)
theorem locallyConstantCompact_indicator {D : Set (LocalTripleSpace v k)} (hD : IsClopen D) {f : LocalTripleSpace v k → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (D.indicator f) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, hf.2.mono fun x hx => by
    by_contra h
    have h' : f x = 0 := by simpa [Function.mem_support] using h
    exact hx (by by_cases m : x ∈ D <;> simp [m, h'])⟩
  by_cases m : y ∈ D
  · filter_upwards [hD.isOpen.mem_nhds m, hf.1.eventually_eq y] with z b1 b2
    rw [Set.indicator_of_mem b1, Set.indicator_of_mem m, b2]
  · filter_upwards [hD.compl.isOpen.mem_nhds m] with z b1
    rw [Set.indicator_of_notMem b1, Set.indicator_of_notMem m]
theorem lift_add (a c : LocalTripleSpace v k → ℂ) : lift (fun p => a p + c p) = fun y => lift a y + lift c y := by
  funext y
  unfold lift
  split_ifs
  · rfl
  · simp
theorem lift_smul (c : ℂ) (a : LocalTripleSpace v k → ℂ) : lift (fun p => c * a p) = fun y => c * lift a y := by
  funext y
  unfold lift
  split_ifs
  · rfl
  · simp
theorem locallyConstantCompact_lift {a : LocalTripleSpace v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ a) (i : Inv a) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (lift a) := lcc_LA_of_isClopen_isCompact K_clopen SymplecticTransfer.integralGLSubgroup_compact h i
variable {b : Bool} {Δ : (LocalGL₅ v k × LocalGL₅ v k → ℂ) →ₗ[ℂ] ℂ}
theorem inv_add {a c : LocalTripleSpace v k → ℂ} (h : Inv a) (i : Inv c) : Inv fun p => a p + c p := fun p e => by
  by_cases z : a p = 0
  · refine i p fun w => e ?_
    show a p + c p = 0
    rw [z, w, add_zero]
  · exact h p z
theorem inv_smul {a : LocalTripleSpace v k → ℂ} (h : Inv a) (c : ℂ) : Inv fun p => c * a p := fun p e => h p (right_ne_zero_of_mul e)
theorem JF_lift_add_fun (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {a c : LocalTripleSpace v k → ℂ} (la : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ a) (lc : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ c) (ia : Inv a) (ic : Inv c) :
    DeterminantShellIntegral C Δ r (lift fun p => a p + c p) = DeterminantShellIntegral C Δ r (lift a) + DeterminantShellIntegral C Δ r (lift c) := by
  rw [lift_add, JF_map_add hΔ C r (locallyConstantCompact_lift la ia) (locallyConstantCompact_lift lc ic)]
theorem JF_lift_const_mul (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {a : LocalTripleSpace v k → ℂ} (la : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ a) (ia : Inv a) (c : ℂ) :
    DeterminantShellIntegral C Δ r (lift fun p => c * a p) = c * DeterminantShellIntegral C Δ r (lift a) := by
  rw [lift_smul, JF_const_mul hΔ C r (locallyConstantCompact_lift la ia)]
theorem clause2 (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {g g' : LocalTripleSpace v k → ℂ} (ig : Inv g) (ig' : Inv g') (h : EqL C g g') :
    DeterminantShellIntegral C Δ r (lift g) = DeterminantShellIntegral C Δ r (lift g') := by
  obtain ⟨lg, lg', hs⟩ := h
  have lf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (fun p => g p + (-1 : ℂ) * g' p) := locallyConstantCompact_add lg (locallyConstantCompact_const_mul lg' _)
  have iF : Inv (fun p => g p + (-1 : ℂ) * g' p) := inv_add ig (inv_smul ig' _)
  have ef : g - g' = fun p => g p + (-1 : ℂ) * g' p := by funext p; simp [sub_eq_add_neg]
  obtain ⟨D, cD, dD, aD, sD⟩ := cut lf iF
  have iD : ∀ f : LocalTripleSpace v k → ℂ, Inv (D.indicator f) := fun f p e => by
    by_contra z
    exact e (Set.indicator_of_notMem (fun m => dD p m z) _)
  have key : ∀ f ∈ Submodule.span ℂ {f : LocalTripleSpace v k → ℂ | ∃ (x : LocalGL₅ v k) (q : LocalTripleSpace v k → ℂ), SimpleTraceFormula.IsLocallyConstantCompactSupport₂ q ∧ f = fun p => localDetCharacterRatio C x * q (act x p) - q p},
      SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f ∧ DeterminantShellIntegral C Δ r (lift (D.indicator f)) = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨x, q, hq, rfl⟩ := h
      have lq := locallyConstantCompact_indicator cD hq
      have e : D.indicator (fun p => localDetCharacterRatio C x * q (act x p) - q p) =
          fun p => (fun p => localDetCharacterRatio C x * D.indicator q (act x p)) p + (-1 : ℂ) * D.indicator q p := by
        funext p
        show _ = localDetCharacterRatio C x * D.indicator q (act x p) + (-1 : ℂ) * D.indicator q p
        by_cases m : p ∈ D
        · rw [Set.indicator_of_mem m, Set.indicator_of_mem m, Set.indicator_of_mem ((aD x p).2 m)]
          ring
        · rw [Set.indicator_of_notMem m, Set.indicator_of_notMem m, Set.indicator_of_notMem (fun w => m ((aD x p).1 w))]
          ring
      refine ⟨?_, ?_⟩
      · have := locallyConstantCompact_add (locallyConstantCompact_const_mul (lcc_comp_act hq x) (localDetCharacterRatio C x)) (locallyConstantCompact_const_mul hq (-1 : ℂ))
        convert this using 2
        ring
      · rw [e, JF_lift_add_fun hΔ C r (locallyConstantCompact_const_mul (lcc_comp_act lq x) _) (locallyConstantCompact_const_mul lq _) (inv_act (iD q) x _) (inv_smul (iD q) _),
          JF_lift_const_mul hΔ C r lq (iD q), JF_lift_muv_mul_act hΔ C r lq (iD q) x]
        ring
    | zero =>
      refine ⟨locallyConstantCompact_zero, ?_⟩
      have e : lift (D.indicator (0 : LocalTripleSpace v k → ℂ)) = fun _ => 0 := by
        funext y
        simp [lift]
      rw [e, JF_zero_fun]
    | add x y hx hy ax ay =>
      refine ⟨locallyConstantCompact_add ax.1 ay.1, ?_⟩
      have e : D.indicator (x + y) = fun p => D.indicator x p + D.indicator y p := by
        funext p
        by_cases m : p ∈ D <;> simp [m]
      rw [e, JF_lift_add_fun hΔ C r (locallyConstantCompact_indicator cD ax.1) (locallyConstantCompact_indicator cD ay.1) (iD _) (iD _), ax.2, ay.2, add_zero]
    | smul c x hx ax =>
      refine ⟨locallyConstantCompact_const_mul ax.1 c, ?_⟩
      have e : D.indicator (c • x) = fun p => c * D.indicator x p := by
        funext p
        by_cases m : p ∈ D <;> simp [m]
      rw [e, JF_lift_const_mul hΔ C r (locallyConstantCompact_indicator cD ax.1) (iD _), ax.2, mul_zero]
  have k1 := (key _ hs).2
  have e : D.indicator (g - g') = fun p => g p + (-1 : ℂ) * g' p := by
    rw [ef]
    funext p
    by_cases m : (g p + (-1 : ℂ) * g' p) = 0
    · rw [m]
      by_cases w : p ∈ D
      · rw [Set.indicator_of_mem w, m]
      · rw [Set.indicator_of_notMem w]
    · rw [Set.indicator_of_mem (sD p m)]
  rw [e] at k1
  have e2 : g = fun p => (fun p => g p + (-1 : ℂ) * g' p) p + g' p := by funext p; ring
  rw [e2, JF_lift_add_fun hΔ C r lf lg' iF ig', k1, zero_add]
end SmoothVectorCosetAverage
theorem jEq : JEq := fun K _ _ v k C b Δ r h =>
  ⟨fun F hF hs => SmoothVectorCosetAverage.clause1 h C r hF hs, fun g g' i i' e => SmoothVectorCosetAverage.clause2 h C r i i' e⟩
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
namespace SmoothVectorCosetAverage
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
theorem red_lift (C : UnitaryIdeleCharacterPair K) {g : LocalTripleSpace v k → ℂ} (hI : Inv g) : redL C (lift g) = g := by
  funext p
  by_cases d : (mt p).det ≠ 0
  · unfold redL
    rw [dif_pos d]
    set G : LocalGL₅ v k := GeneralLinearGroup.mkOfDetNeZero _ d with hG
    have hGv : G.val = mt p := rfl
    have i : ∀ B : LocalGL₅ v k, lift g (G * B, B, rw p, (B⁻¹).val *ᵥ cl p) * (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det B)) * √‖B.val.det‖ : ℂ)⁻¹ =
        (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (LocalGL₅ v k)).indicator (fun _ => g p) B := fun B => by
      by_cases hB : B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)
      · have n : ‖B.val.det‖ = 1 := SymplecticTransfer.norm_det_integralGLSubgroup hB
        have : lift g (G * B, B, rw p, (B⁻¹).val *ᵥ cl p) = g (mk (G * B * B⁻¹).val (rw p) (B.val *ᵥ ((B⁻¹).val *ᵥ cl p))) := if_pos hB
        rw [this, c2 C n, n, Set.indicator_of_mem (show B ∈ (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (LocalGL₅ v k)) from hB), mul_inv_cancel_right,
          Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec, hGv, mk_eta]
        simp
      · have : lift g (G * B, B, rw p, (B⁻¹).val *ᵥ cl p) = 0 := if_neg hB
        rw [this, zero_mul, Set.indicator_of_notMem (show B ∉ (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (LocalGL₅ v k)) from hB)]
    simp only [i]
    rw [integral_indicator SymplecticTransfer.integralGLSubgroup_open.measurableSet, setIntegral_const]
    simp [Measure.real, SymplecticTransfer.haarGL_K]
  · have z : g p = 0 := by
      by_contra w
      exact d (hI p w)
    unfold redL
    rw [dif_neg d, z]
theorem red_dual (C : UnitaryIdeleCharacterPair K) (g : LocalTripleSpace v k → ℂ) (p : LocalTripleSpace v k) :
    redL C.dual (Fdv (lift g)) p = ∫ B, (if B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) then io (LocalPartialFourier 1 g) (act B p) else 0) ∂SymplecticTransfer.normalizedHaar (LocalGL₅ v k) (SymplecticTransfer.IntegralGLSubgroup v (Fin k)) := by
  by_cases d : (mt p).det ≠ 0
  · unfold redL
    rw [dif_pos d]
    set G : LocalGL₅ v k := GeneralLinearGroup.mkOfDetNeZero _ d with hG
    have hGv : G.val = mt p := rfl
    congr 1
    funext B
    by_cases hB : B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)
    · have n : ‖B.val.det‖ = 1 := SymplecticTransfer.norm_det_integralGLSubgroup hB
      have e : (mt (act B p))⁻¹ = ((G * B)⁻¹ * B).val := by
        have e1 : mt (act B p) = (B⁻¹ * G * B).val := by
          show (B⁻¹).val * mt p * B.val = _
          rw [← hGv, Units.val_mul, Units.val_mul]
        have e3 : (B⁻¹ * G * B)⁻¹ = (G * B)⁻¹ * B := by group
        rw [e1, ← Matrix.coe_units_inv, e3]
      have e2 : io0 (act B p) = mk ((G * B)⁻¹ * B).val (rw p ᵥ* B.val) ((B⁻¹).val *ᵥ cl p) := by
        show mk (mt (act B p))⁻¹ (rw p ᵥ* B.val) ((B⁻¹).val *ᵥ cl p) = _
        rw [e]
      rw [if_pos hB, Fdv_val _ _ hB, c2 C.dual n, n, involutionPullback_eq_ite, det_act, if_pos d, e2, Real.sqrt_one, Complex.ofReal_one, mul_one, inv_one, mul_one]
    · have z : Fdv (lift g) (G * B, B, rw p, (B⁻¹).val *ᵥ cl p) = 0 := by
        by_contra w
        exact hB (Fdv_supp _ w)
      rw [z, zero_mul, if_neg hB]
  · unfold redL
    rw [dif_neg d]
    have : ∀ B : LocalGL₅ v k, (if B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) then io (LocalPartialFourier 1 g) (act B p) else 0) = 0 := fun B => by
      split_ifs
      · rw [involutionPullback_eq_ite, det_act, if_neg d]
      · rfl
    simp only [this, integral_zero]
theorem dual_avg (C : UnitaryIdeleCharacterPair K) {g : LocalTripleSpace v k → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (hI : Inv g) :
    ∃ s : Finset (LocalGL₅ v k), (∀ κ ∈ s, κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) ∧ s.Nonempty ∧
      redL C.dual (Fdv (lift g)) = fun p => (s.card : ℂ)⁻¹ * ∑ κ ∈ s, io (LocalPartialFourier 1 g) (act κ p) := by
  have lh := locallyConstantCompactSupport_io (locallyConstantCompactSupport_Fl hg) (inv_localPartialFourier hI)
  have hm : ∀ (a b : LocalGL₅ v k) (p : LocalTripleSpace v k), act a (act b p) = act (b * a) p := fun a b p => act_act b a p
  have e := smooth_act (H := LocalGL₅ v k) (fun u p => (act u p : LocalTripleSpace v k)) cont_act act_one
    (fun u p => by rw [hm, mul_inv_cancel, act_one]) lh
  obtain ⟨U, hUo, hUK, hU⟩ := stab_sub (fun u p => (act u p : LocalTripleSpace v k)) act_one hm (S := SymplecticTransfer.IntegralGLSubgroup v (Fin k)) SymplecticTransfer.integralGLSubgroup_open e
  obtain ⟨s, hsK, hp⟩ := cosets hUo (SymplecticTransfer.integralGLSubgroup_compact (v := v) (ι := Fin k)) fun a ha u hu => mul_mem ha (hUK hu)
  obtain ⟨κ₁, ⟨h1s, _⟩, _⟩ := hp 1 (one_mem _)
  refine ⟨s, hsK, ⟨κ₁, h1s⟩, ?_⟩
  funext p
  rw [red_dual]
  have := haarK (v := v) (k := k)
  rw [avg_int _ (Kc := SymplecticTransfer.IntegralGLSubgroup v (Fin k)) SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.haarGL_K hUo hUK hsK hp
    (f := fun B => if B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) then io (LocalPartialFourier 1 g) (act B p) else 0)]
  · congr 1
    exact Finset.sum_congr rfl fun κ hκ => if_pos (hsK κ hκ)
  · intro B u hu
    have hu' := hUK hu
    by_cases hB : B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)
    · simp only [if_pos hB, if_pos (mul_mem hB hu')]
      rw [← act_act]
      exact hU u hu _
    · have : B * u ∉ SymplecticTransfer.IntegralGLSubgroup v (Fin k) := fun w => hB (by simpa using mul_mem w (inv_mem hu'))
      simp only [if_neg hB, if_neg this]
  · intro B hB
    exact if_neg hB
theorem eqL_dual_lift_localPartialFourier (C : UnitaryIdeleCharacterPair K) {g : LocalTripleSpace v k → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (hI : Inv g) :
    EqL C.dual (redL C.dual (Fdv (lift g))) (io (LocalPartialFourier 1 g)) := by
  have lh := locallyConstantCompactSupport_io (locallyConstantCompactSupport_Fl hg) (inv_localPartialFourier hI)
  obtain ⟨s, hsK, ne, e⟩ := dual_avg C hg hI
  have c0 : (s.card : ℂ) ≠ 0 := by exact_mod_cast ne.card_ne_zero
  refine ⟨?_, lh, ?_⟩
  · rw [e]
    exact locallyConstantCompact_const_mul (locallyConstantCompact_sum s fun κ _ => lcc_comp_act lh κ) _
  · have d : redL C.dual (Fdv (lift g)) - io (LocalPartialFourier 1 g) =
        ∑ κ ∈ s, (s.card : ℂ)⁻¹ • fun p => localDetCharacterRatio C.dual κ * io (LocalPartialFourier 1 g) (act κ p) - io (LocalPartialFourier 1 g) p := by
      rw [e]
      funext p
      have m : ∀ κ ∈ s, localDetCharacterRatio C.dual κ = 1 := fun κ hκ => by
        have n := SymplecticTransfer.norm_det_integralGLSubgroup (hsK κ hκ)
        unfold localDetCharacterRatio
        rw [c1 C.dual n, c2 C.dual n, div_one]
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have t : ∀ κ ∈ s, (s.card : ℂ)⁻¹ * (localDetCharacterRatio C.dual κ * io (LocalPartialFourier 1 g) (act κ p) - io (LocalPartialFourier 1 g) p) =
          (s.card : ℂ)⁻¹ * io (LocalPartialFourier 1 g) (act κ p) - (s.card : ℂ)⁻¹ * io (LocalPartialFourier 1 g) p := fun κ hκ => by
        rw [m κ hκ, one_mul, mul_sub]
      rw [Finset.sum_congr rfl t, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel_left₀ c0]
    rw [d]
    exact Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨κ, _, lh, rfl⟩)
end SmoothVectorCosetAverage
theorem dualE_holds : LocalLiftDuality := fun K _ _ v j C g hg hI =>
  ⟨SmoothVectorCosetAverage.locallyConstantCompact_lift hg hI, SmoothVectorCosetAverage.red_lift C hI, GeneralProductFunction.lcc_Fdv_of_lcc (SmoothVectorCosetAverage.locallyConstantCompact_lift hg hI), fun x h => SmoothVectorCosetAverage.Fdv_supp x h,
    fun p e d => e (by unfold redL; rw [dif_neg (not_not.2 d)]),
    SmoothVectorCosetAverage.eqL_dual_lift_localPartialFourier C hg hI⟩
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
theorem jrL : JrL := fun K _ _ v j g hg h0 => SmoothVectorCosetAverage.locallyConstantCompact_lift hg h0
theorem jrE : JrE := IwasawaSumMonomialIntegral.smoothVectors_aux_statement
end CyclicBaseChange.E
end
end
section
namespace CyclicBaseChange.E
theorem uLoc : ExistsMonomialDataClass := uLoc_of shN (eqM regularSupportOrbitalEquivalence₂) standardModelProperties₂ (standardModelFourierGaussSum₂ standardModelProperties₂) flE dualE_holds (monomialDescent_of_inputs shD shU shN) jEq (jRec_of jEq jrA jrS jrL (jrC jrL jrE))
end CyclicBaseChange.E
end
