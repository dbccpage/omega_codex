import Gln.Functoriality.SmallRank.AutomorphicForms.CocompactLattices.DoubleCosets
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.ShortVectorsInLattices
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.Discreteness
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
section
open scoped Topology ENNReal Classical Matrix
open MeasureTheory Filter UnitaryTraceComparison.FiniteTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeForms
variable {G Γ κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G] [Group Γ] [Fintype κ] [DecidableEq κ]
variable (j : Γ →* G) (ρ : Γ →* Matrix κ κ ℂ)
def EquivariantSmoothForms : Submodule ℂ (G → κ → ℂ) where
  carrier := {F | (∀ γ g, F (j γ * g) = ρ γ *ᵥ F g) ∧
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ u ∈ U, ∀ g, F (g * u) = F g}
  zero_mem' := ⟨fun γ g => by simp, ⊤, isOpen_univ, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨h, U, hU, i⟩ ⟨h', U', hU', i'⟩
    exact ⟨fun γ g => by simp [h, h', Matrix.mulVec_add], U ⊓ U', hU.inter hU',
      fun u hu g => by simp [i u hu.1, i' u hu.2]⟩
  smul_mem' := by
    rintro c a ⟨h, U, hU, i⟩
    exact ⟨fun γ g => by simp [h, Matrix.mulVec_smul], U, hU, fun u hu g => by simp [i u hu]⟩
def rtL (x : G) : EquivariantSmoothForms j ρ →ₗ[ℂ] EquivariantSmoothForms j ρ where
  toFun F := ⟨fun g => F.1 (g * x), fun γ g => by
    show F.1 (j γ * g * x) = _
    rw [mul_assoc, F.2.1], by
    obtain ⟨U, hU, i⟩ := F.2.2
    refine ⟨U.comap (MulAut.conj x⁻¹).toMonoidHom, hU.preimage ?_, fun u hu g => ?_⟩
    · show Continuous fun v : G => x⁻¹ * v * x⁻¹⁻¹
      fun_prop
    · have : x⁻¹ * u * x ∈ U := by simpa using hu
      show F.1 (g * u * x) = F.1 (g * x)
      rw [← i _ this (g * x)]
      group⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def rtR : Representation ℂ G (EquivariantSmoothForms j ρ) where
  toFun := rtL j ρ
  map_one' := LinearMap.ext fun F => Subtype.ext (funext fun g => by simp [rtL])
  map_mul' := fun x y => LinearMap.ext fun F => Subtype.ext (funext fun g => by simp [rtL, mul_assoc])
abbrev FmR : AutomorphicComparison.Rp G := ⟨EquivariantSmoothForms j ρ, rtR j ρ⟩
theorem formsRep_apply (x : G) (F : EquivariantSmoothForms j ρ) (g : G) : ((FmR j ρ).π x F : EquivariantSmoothForms j ρ).1 g = F.1 (g * x) := rfl
def lvl (U : Subgroup G) : Submodule ℂ (EquivariantSmoothForms j ρ) where
  carrier := {F | ∀ u ∈ U, ∀ g, F.1 (g * u) = F.1 g}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun h h' u hu g => by simp [h u hu, h' u hu]
  smul_mem' := fun c _ h u hu g => by simp [h u hu]
variable {j ρ}
theorem fin_lvl {U : Subgroup G} {X} (h : Cl j U X) : FiniteDimensional ℂ (lvl j ρ U) := by
  let e : lvl j ρ U →ₗ[ℂ] (X → κ → ℂ) :=
    { toFun := fun F a => F.1.1 a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective e ((injective_iff_map_eq_zero _).2 fun F e0 => ?_)
  refine Subtype.ext (Subtype.ext (funext fun g => ?_))
  obtain ⟨a, ⟨ha, γ, u, hu, rfl⟩, -⟩ := h.cl g
  have : F.1.1 a = 0 := congrFun e0 ⟨a, ha⟩
  show F.1.1 _ = 0
  rw [F.2 u hu, F.1.2.1, this, Matrix.mulVec_zero]
theorem isLocallyConstant_equivariantSmoothForms (F : EquivariantSmoothForms j ρ) : IsLocallyConstant F.1 :=
  let ⟨U, hU, i⟩ := F.2.2
  Ct.lc_of hU i
theorem formsRep_smooth : SymplecticTransfer.Smooth (FmR j ρ).π := fun ξ => by
  obtain ⟨U, hU, i⟩ := ξ.2.2
  let S : Subgroup G :=
    { carrier := {h | (FmR j ρ).π h ξ = ξ}
      one_mem' := LinearMap.congr_fun (map_one (FmR j ρ).π) ξ
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *
        rw [hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl }
  exact Subgroup.isOpen_mono (H₁ := U) (H₂ := S) (fun u hu => Subtype.ext (funext fun g => i u hu g)) hU
theorem formsRep_admissible (L : Lat j) (hG : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) : SymplecticTransfer.Admis (FmR j ρ).π := ⟨formsRep_smooth, fun J hJ => by
  obtain ⟨U, hU, cU, sub⟩ := hG _ (hJ.mem_nhds (one_mem J))
  obtain ⟨X, h⟩ := L.exCl hU cU
  refine ⟨lvl j ρ U, fin_lvl h, fun ξ hξ u hu g => ?_⟩
  exact congrFun (congrArg Subtype.val (hξ u (sub hu))) g⟩
structure Hf (ρ : Γ →* Matrix κ κ ℂ) (b : (κ → ℂ) →ₗ⋆[ℂ] (κ → ℂ) →ₗ[ℂ] ℂ) : Prop where
  pd : ∀ x, x ≠ 0 → 0 < (b x x).re
  sym : ∀ x y, b y x = starRingEnd ℂ (b x y)
  inv : ∀ γ x y, b (ρ γ *ᵥ x) (ρ γ *ᵥ y) = b x y
variable {b : (κ → ℂ) →ₗ⋆[ℂ] (κ → ℂ) →ₗ[ℂ] ℂ} {w : G → ℝ}
theorem continuous_hermitian_forms (F F' : EquivariantSmoothForms j ρ) : Continuous fun x => b (F.1 x) (F'.1 x) := by
  obtain ⟨U, hU, i⟩ := F.2.2
  obtain ⟨U', hU', i'⟩ := F'.2.2
  exact (Ct.lc_of (J := U ⊓ U') (hU.inter hU') fun u hu x => by rw [i u hu.1, i' u hu.2]).continuous
theorem hb_int (hw : Wt j w) (μ : Measure G) [μ.IsHaarMeasure] (F F' : EquivariantSmoothForms j ρ) :
    Integrable (fun x => (w x : ℂ) * b (F.1 x) (F'.1 x)) μ :=
  (hw.cc.mul (continuous_hermitian_forms F F')).integrable_of_hasCompactSupport hw.cs.mul_right
def ipF (w : G → ℝ) (μ : Measure G) (b : (κ → ℂ) →ₗ⋆[ℂ] (κ → ℂ) →ₗ[ℂ] ℂ) (hw : Wt j w) [μ.IsHaarMeasure] :
    EquivariantSmoothForms j ρ →ₗ⋆[ℂ] EquivariantSmoothForms j ρ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun F F' => ∫ x, (w x : ℂ) * b (F.1 x) (F'.1 x) ∂μ)
    (fun F F' F'' => by
      simp only [Submodule.coe_add, Pi.add_apply, map_add, LinearMap.add_apply, mul_add]
      exact integral_add (hb_int hw μ _ _) (hb_int hw μ _ _))
    (fun c F F' => by
      simp only [Submodule.coe_smul, Pi.smul_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, mul_left_comm _ (starRingEnd ℂ c)]
      exact integral_const_mul _ _)
    (fun F F' F'' => by
      simp only [Submodule.coe_add, Pi.add_apply, map_add, mul_add]
      exact integral_add (hb_int hw μ _ _) (hb_int hw μ _ _))
    (fun c F F' => by
      simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c]
      exact integral_const_mul _ _)
theorem formsInner_apply (hw : Wt j w) (μ : Measure G) [μ.IsHaarMeasure] (F F' : EquivariantSmoothForms j ρ) :
    ipF w μ b hw F F' = ∫ x, (w x : ℂ) * b (F.1 x) (F'.1 x) ∂μ := rfl
theorem exists_invariant_inner_forms (L : Lat j) (hG : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hb : Hf ρ b) : ∃ ip : EquivariantSmoothForms j ρ →ₗ⋆[ℂ] EquivariantSmoothForms j ρ →ₗ[ℂ] ℂ,
    (∀ x, x ≠ 0 → 0 < (ip x x).re) ∧ (∀ x y, ip y x = starRingEnd ℂ (ip x y)) ∧
      ∀ g x y, ip (rtL j ρ g x) (rtL j ρ g y) = ip x y := by
  obtain ⟨w, hw⟩ := L.exW hG
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
  let μ := Measure.haarMeasure K
  have := L.unimod hG μ
  refine ⟨ipF w μ b hw, fun F h0 => ?_, fun F F' => ?_, fun g F F' => ?_⟩
  · rw [formsInner_apply]
    obtain ⟨x₀, hx₀⟩ : ∃ x, F.1 x ≠ 0 := by
      by_contra n
      push Not at n
      exact h0 (Subtype.ext (funext n))
    obtain ⟨γ, hγ⟩ : ∃ γ, w (j γ * x₀) ≠ 0 := by
      by_contra n
      push Not at n
      have := hw.one x₀
      simp [n] at this
    have hF : F.1 (j γ * x₀) ≠ 0 := fun e => hx₀ (by
      have := congrArg (ρ γ⁻¹ *ᵥ ·) e
      simpa [F.2.1, Matrix.mulVec_mulVec, ← map_mul] using this)
    have ig := hb_int (b := b) hw μ F F
    have e : (∫ x, (w x : ℂ) * b (F.1 x) (F.1 x) ∂μ).re = ∫ x, w x * (b (F.1 x) (F.1 x)).re ∂μ := by
      rw [show (∫ x, (w x : ℂ) * b (F.1 x) (F.1 x) ∂μ).re = Complex.reCLM (∫ x, (w x : ℂ) * b (F.1 x) (F.1 x) ∂μ) from rfl,
        ← Complex.reCLM.integral_comp_comm ig]
      simp
    rw [e]
    refine ((hw.c.mul (Complex.continuous_re.comp (continuous_hermitian_forms F F)))).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hw.s.mul_right (fun x => ?_) (x := j γ * x₀) ?_
    · refine mul_nonneg (hw.nn x) ?_
      by_cases z : F.1 x = 0
      · simp [z]
      · exact (hb.pd _ z).le
    · exact mul_ne_zero hγ (hb.pd _ hF).ne'
  · simp only [formsInner_apply]
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [hb.sym (F.1 x) (F'.1 x)]
  · simp only [formsInner_apply]
    show ∫ x, (w x : ℂ) * b (F.1 (x * g)) (F'.1 (x * g)) ∂μ = _
    have e := integral_mul_right_eq_self (μ := μ) (fun x => (w (x * g⁻¹) : ℂ) * b (F.1 x) (F'.1 x)) g
    simp only [mul_inv_cancel_right] at e
    rw [e]
    exact (Wt.swap L hw (hw.rt g⁻¹) (continuous_hermitian_forms F F') (fun γ x => by rw [F.2.1, F'.2.1, hb.inv]) μ).symm
theorem formsRep_isUnitarizableSmooth (L : Lat j) (hG : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hb : Hf ρ b) : LocalHarmonicAnalysis.IsUnitarizableSmooth (FmR j ρ).π := exists_invariant_inner_forms L hG hb
end UnitaryBaseChange.CocompactLatticeForms
end
end
section
open scoped Topology ENNReal Classical Matrix
open MeasureTheory Filter UnitaryTraceComparison.FiniteTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeForms
variable {G Γ κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G] [Group Γ] [Fintype κ] [DecidableEq κ]
variable {j : Γ →* G} {ρ : Γ →* Matrix κ κ ℂ}
def rL (ρ : Γ →* Matrix κ κ ℂ) : Γ →* Module.End ℂ (κ → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := κ)).toMulEquiv.toMonoidHom.comp ρ
theorem matrixRepLinear_apply (γ : Γ) (x : κ → ℂ) : rL ρ γ x = ρ γ *ᵥ x := rfl
theorem trace_matrixRepLinear (γ : Γ) : LinearMap.trace ℂ (κ → ℂ) (rL ρ γ) = (ρ γ).trace := Matrix.trace_toLin'_eq _
def eV {U : Subgroup G} (hU : IsOpen (U : Set G)) : FormsOfLevel₄ j U (rL ρ) ≃ₗ[ℂ] lvl j ρ U where
  toFun F := ⟨⟨F.1, fun γ g => F.2.1 γ g, U, hU, F.2.2⟩, F.2.2⟩
  invFun F := ⟨F.1.1, fun γ g => F.1.2.1 γ g, F.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem tr_conj {P Q : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ P]
    [FiniteDimensional ℂ Q] (e : Q ≃ₗ[ℂ] P) (B : Module.End ℂ P) :
    LinearMap.trace ℂ P B = LinearMap.trace ℂ Q ((e.symm.toLinearMap ∘ₗ B) ∘ₗ e.toLinearMap) := by
  have c1 : LinearMap.trace ℂ Q ((e.symm.toLinearMap ∘ₗ B) ∘ₗ e.toLinearMap) =
      LinearMap.trace ℂ P (e.toLinearMap ∘ₗ (e.symm.toLinearMap ∘ₗ B)) := LinearMap.trace_comp_comm' _ _
  have c2 : e.toLinearMap ∘ₗ (e.symm.toLinearMap ∘ₗ B) = B := LinearMap.ext fun x => by simp
  rw [c1, c2]
theorem finite_trace_formula {U : Subgroup G} {X} (h : Cl j U X) (hU : IsOpen (U : Set G)) {f : G → ℂ} {T : Finset (G ⧸ U)}
    (s : Sup (U := U) T f) (l : ∀ u ∈ U, ∀ y, f (u * y) = f y) (r : ∀ u ∈ U, ∀ y, f (y * u) = f y) (c : ℂ)
    (A : Module.End ℂ (EquivariantSmoothForms j ρ)) (ha : ∀ ξ, A ξ ∈ lvl j ρ U)
    (hb : ∀ ξ ∈ lvl j ρ U, ∀ y, (A ξ).1 y = c • ∑ t ∈ T, f t.out • ξ.1 (y * t.out)) :
    SimpleTraceFormula.finiteRankTrace₃ A = c * ∑ a ∈ X, (nn j U a : ℂ)⁻¹ * ∑ᶠ γ, f (a⁻¹ * j γ * a) * (ρ γ).trace := by
  have := fin_lvl (ρ := ρ) h
  let e := eV (j := j) (ρ := ρ) hU
  have : FiniteDimensional ℂ (FormsOfLevel₄ j U (rL ρ)) := Module.Finite.equiv e.symm
  rw [SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_eq_trace_restrict₂ A (lvl j ρ U) ha]
  let B : Module.End ℂ (lvl j ρ U) := A.restrict fun x _ => ha x
  let Θ : Module.End ℂ (FormsOfLevel₄ j U (rL ρ)) := (e.symm.toLinearMap ∘ₗ B) ∘ₗ e.toLinearMap
  have eT : LinearMap.trace ℂ _ B = LinearMap.trace ℂ _ Θ := by
    exact tr_conj (P := lvl j ρ U) (Q := FormsOfLevel₄ j U (rL ρ)) e B
  have Th : ∀ (F : FormsOfLevel₄ j U (rL ρ)) y, (Θ F).1 y = c • ∑ t ∈ T, f t.out • F.1 (y * t.out) := fun F y =>
    hb (e F).1 (e F).2 y
  let f' : G → ℂ := fun y => c * f y
  let Φ : G → Module.End ℂ (κ → ℂ) := fun y => f' y • 1
  have s' : Sup (U := U) T Φ := fun y e0 => s y fun z => e0 (by simp [Φ, f', z])
  have ad : Adm U (rL ρ) (fun γ => (ρ γ).trace) Φ f' :=
    ⟨⟨T, s'⟩, fun u hu y => by simp [Φ, f', l u hu], fun γ y => by simp [Φ], fun γ y => by
      simp only [Φ, smul_mul_assoc, one_mul, map_smul, trace_matrixRepLinear, smul_eq_mul]⟩
  have mem : (f', Θ) ∈ h.R (rL ρ) (fun γ => (ρ γ).trace) := by
    refine ⟨Φ, ad, fun F y => ?_⟩
    have m := h.mass (T := T) (Φ := fun x => f' x • F.1 (y * x)) (fun x e0 => s x fun z => e0 (by simp [f', z]))
      (fun u hu x => by
        rw [← mul_assoc, F.2.2 u hu]
        simp [f', r u hu]) y
    show (Θ F).1 y = _
    rw [Th, Finset.smul_sum]
    simp only [smul_smul]
    refine Eq.trans (Eq.symm m) (Finset.sum_congr rfl fun b _ => congrArg _ ?_)
    refine Eq.trans ?_ (map_finsum (LinearMap.applyₗ (R := ℂ) (F.1 b)) (h.ks ad b y)).symm
    refine finsum_congr fun γ => ?_
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, F.2.1]
    rfl
  rw [show LinearMap.trace ℂ (lvl j ρ U) (A.restrict fun x _ => ha x) = LinearMap.trace ℂ _ B from rfl, eT, h.R_tr mem,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm]
  congr 1
  have fs : (Function.support fun γ => f (a⁻¹ * j γ * a) * (ρ γ).trace).Finite :=
    h.supp s a a fun γ e0 => by simp [e0]
  rw [mul_finsum' _ _ fs]
  exact finsum_congr fun γ => by simp [f', mul_assoc]
theorem int_cos (μ : Measure G) [μ.IsHaarMeasure] {U : Subgroup G} (hU : IsOpen (U : Set G)) (cU : IsCompact (U : Set G))
    {T : Finset (G ⧸ U)} {Φ : G → ℂ} (s : Sup (U := U) T Φ) (r : ∀ u ∈ U, ∀ y, Φ (y * u) = Φ y) :
    ∫ y, Φ y ∂μ = μ.real U * ∑ t ∈ T, Φ t.out := by
  have ind : ∀ y, Φ y = ∑ t ∈ T, Φ t.out * Set.indicator ((fun u => t.out * u) '' (U : Set G)) (fun _ => (1 : ℂ)) y := fun y => by
    have mem : ∀ t : G ⧸ U, y ∈ (fun u => t.out * u) '' (U : Set G) ↔ (y : G ⧸ U) = t := fun t => by
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [QuotientGroup.mk_mul_of_mem _ hu, QuotientGroup.out_eq']
      · intro e
        exact ⟨t.out⁻¹ * y, QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq', e]), by simp⟩
    simp only [Set.indicator_apply, mem, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    obtain ⟨u, hu, e⟩ := UnitaryTraceComparison.Spec.out_mk U y
    split_ifs with m
    · rw [e, r u hu]
    · by_contra z
      exact m (s y z)
  have ms : ∀ t : G ⧸ U, MeasurableSet ((fun u => t.out * u) '' (U : Set G)) := fun t =>
    ((Homeomorph.mulLeft t.out).isOpenMap _ hU).measurableSet
  have vol : ∀ t : G ⧸ U, μ ((fun u => t.out * u) '' (U : Set G)) = μ U := fun t => by
    rw [show (fun u => t.out * u) '' (U : Set G) = (fun u => t.out⁻¹ * u) ⁻¹' (U : Set G) by
      ext x; simp]
    exact measure_preimage_mul μ _ _
  have fin : μ U ≠ ⊤ := cU.measure_lt_top.ne
  rw [integral_congr_ae (.of_forall ind), integral_finsetSum _ fun t _ => ((integrable_indicator_iff (ms t)).2 (integrableOn_const (C := (1 : ℂ)) (vol t ▸ fin))).const_mul _, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_const_mul, integral_indicator (ms t)]
    simp [measureReal_def, vol, mul_comm]
variable (ρ) in
theorem tr_main (hG : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (μ : Measure G) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] {f : G → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) {U : Subgroup G}
    (hU : IsOpen (U : Set G)) (cU : IsCompact (U : Set G)) (bi : SimpleTraceFormula.BiInv U f) {X} (h : Cl j U X) :
    SimpleTraceFormula.trR μ (FmR j ρ) f = μ.real U * ∑ a ∈ X, (nn j U a : ℂ)⁻¹ * ∑ᶠ γ, f (a⁻¹ * j γ * a) * (ρ γ).trace := by
  have hs := formsRep_smooth (j := j) (ρ := ρ)
  let T : Finset (G ⧸ U) := (UnitaryTraceComparison.Spec.fin_q hU hf.2).toFinset
  have s : Sup (U := U) T f := fun y e0 => by
    simp only [T, Set.Finite.mem_toFinset]
    exact ⟨y, subset_tsupport _ e0, rfl⟩
  have op := SimpleTraceFormula.SmoothConvolutionOperator.isOp (μ := μ) hs hf
  refine finite_trace_formula h hU s (fun u hu y => (bi u hu y).1) (fun u hu y => (bi u hu y).2) _ (SimpleTraceFormula.opR μ (FmR j ρ) f)
    (fun ξ u hu g => ?_) fun ξ hξ y => funext fun k => ?_
  · have e := SimpleTraceFormula.SmoothConvolutionOperator.op_left (μ := μ) hs hf u
    rw [show (fun x => f (u⁻¹ * x)) = f from funext fun x => (bi _ (inv_mem hu) x).1] at e
    exact congrFun (congrArg Subtype.val (LinearMap.congr_fun e ξ)) g |>.symm
  · let l : EquivariantSmoothForms j ρ →ₗ[ℂ] ℂ := { toFun := fun F => F.1 y k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have e := op l ξ
    refine e.trans ?_
    have := int_cos μ hU cU (T := T) (Φ := fun g => f g * l ((FmR j ρ).π g ξ)) (fun x e0 => s x fun z => e0 (by simp [z]))
      fun u hu x => by
        show f (x * u) * ξ.1 (y * (x * u)) k = f x * ξ.1 (y * x) k
        rw [← mul_assoc, hξ u hu, (bi u hu x).2]
    refine this.trans ?_
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rfl
end UnitaryBaseChange.CocompactLatticeForms
end
end
section
open scoped Topology ENNReal Classical Matrix
open MeasureTheory Filter UnitaryTraceComparison.FiniteTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeForms
variable {G Γ κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G] [Group Γ] [Fintype κ] [DecidableEq κ]
variable {j : Γ →* G} {w : G → ℝ}
theorem Lat.count (L : Lat j) : Countable Γ := by
  have e : (Set.univ : Set Γ) = ⋃ n, {γ | j γ ∈ compactCovering G n} := by
    ext γ
    simpa using (iUnion_compactCovering G ▸ Set.mem_univ (j γ) : j γ ∈ ⋃ n, compactCovering G n)
  exact Set.countable_univ_iff.1 (e ▸ Set.countable_iUnion fun n => (L.disc _ (isCompact_compactCovering G n)).countable)
theorem Wt.fs (hw : Wt j w) (L : Lat j) (x : G) : (Function.support fun γ => w (j γ * x)).Finite :=
  (L.disc _ (hw.s.image (f := fun y => y * x⁻¹) (by fun_prop))).subset fun γ hγ =>
    ⟨_, subset_tsupport _ hγ, by simp⟩
theorem Wt.tsum (hw : Wt j w) (L : Lat j) (x : G) : ∑' γ, ENNReal.ofReal (w (j γ * x)) = 1 := by
  have fs := hw.fs L x
  have e := finsum_eq_sum_of_support_subset (fun γ => w (j γ * x)) (s := fs.toFinset) (by simp)
  rw [tsum_eq_sum (s := fs.toFinset) fun γ hγ => by
      have : w (j γ * x) = 0 := by simpa using hγ
      simp [this], ← ENNReal.ofReal_sum_of_nonneg fun _ _ => hw.nn _, ← e, hw.one, ENNReal.ofReal_one]
theorem exists_inv_mul_mem_of_wU_ne_zero {U : Subgroup G} {X} {x} (e : wU j U X x ≠ 0) : ∃ a ∈ X, a⁻¹ * x ∈ U := by
  by_contra n
  push Not at n
  exact e (Finset.sum_eq_zero fun a ha => if_neg (n a ha))
theorem int_w (μ : Measure G) [μ.IsHaarMeasure] {U : Subgroup G} (hU : IsOpen (U : Set G)) (cU : IsCompact (U : Set G))
    {X} (h : Cl j U X) {g : G → ℂ} (r : ∀ u ∈ U, ∀ y, g (y * u) = g y) :
    ∫ y, (wU j U X y : ℂ) * g y ∂μ = μ.real U * ∑ a ∈ X, (nn j U a : ℂ)⁻¹ * g a := by
  let Φ : G → G → ℂ := fun a y => ((if a⁻¹ * y ∈ U then (nn j U a : ℝ)⁻¹ else 0 : ℝ) : ℂ) * g y
  have rΦ : ∀ a, ∀ u ∈ U, ∀ y, Φ a (y * u) = Φ a y := fun a u hu y => by
    simp only [Φ, ← mul_assoc, Subgroup.mul_mem_cancel_right _ hu, r u hu]
  have ig : ∀ a, Integrable (Φ a) μ := fun a =>
    ((Ct.lc_of hU (rΦ a)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (K := (fun u => a * u) '' (U : Set G)) (cU.image (by fun_prop))
        fun y hy => by
          have : a⁻¹ * y ∈ U := by
            by_contra n
            exact hy (by simp [Φ, n])
          exact ⟨_, this, by simp⟩)
  have e1 : ∀ y, (wU j U X y : ℂ) * g y = ∑ a ∈ X, Φ a y := fun y => by
    simp only [wU, Φ, ← Finset.sum_mul, Complex.ofReal_sum]
  simp only [e1]
  rw [integral_finsetSum _ fun a _ => ig a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := int_cos μ hU cU (T := {(a : G ⧸ U)}) (Φ := Φ a) (fun y e0 => ?_) (rΦ a)
  · rw [this, Finset.sum_singleton]
    obtain ⟨u, hu, e⟩ := UnitaryTraceComparison.Spec.out_mk U a
    rw [e, rΦ a u hu]
    simp [Φ]
  · have : a⁻¹ * y ∈ U := by
      by_contra n
      exact e0 (by simp [Φ, n])
    simpa using (QuotientGroup.eq.2 this).symm
theorem exT {U : Subgroup G} (hU : IsOpen (U : Set G)) {f : G → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) : ∃ T : Finset (G ⧸ U), Sup (U := U) T f :=
  ⟨(UnitaryTraceComparison.Spec.fin_q hU hf.2).toFinset, fun y e0 => by
    simp only [Set.Finite.mem_toFinset]
    exact ⟨y, subset_tsupport _ e0, rfl⟩⟩
theorem orbitalIntegral_eq_sum_conjClass (L : Lat j) (μ : Measure G) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] {f : G → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) {U : Subgroup G}
    (hU : IsOpen (U : Set G)) (cU : IsCompact (U : Set G)) (bi : SimpleTraceFormula.BiInv U f) {X} (h : Cl j U X) (γ₀ : Γ) :
    UnitaryBaseChange.discreteQuotientIntegral ((Subgroup.centralizer {γ₀}).map j) μ (fun g => f (g⁻¹ * j γ₀ * g)) =
      μ.real U * ∑ a ∈ X, (nn j U a : ℂ)⁻¹ * ∑ᶠ δ ∈ {δ | ConjClasses.mk δ = ConjClasses.mk γ₀}, f (a⁻¹ * j δ * a) := by
  let C := Subgroup.centralizer {γ₀}
  have hC : ∀ c : Γ, c ∈ C ↔ c * γ₀ = γ₀ * c := fun c => by simp [C, Subgroup.mem_centralizer_singleton_iff]
  have dT : Ct.MeetsCompactsFinitely (C.map j) := fun Q hQ => ((L.disc Q hQ).image j).subset (by
    rintro x ⟨hx, c, -, rfl⟩
    exact ⟨c, hx, rfl⟩)
  let w := wU j U X
  have hw : Wt j w := wtU h hU cU
  have := L.count
  have : Countable (Γ ⧸ C) := Function.Surjective.countable (QuotientGroup.mk_surjective)
  let c : Γ ⧸ C → Γ := fun r => r.out * γ₀ * r.out⁻¹
  let aN : G → ℝ≥0∞ := fun x => ∑' r : Γ ⧸ C, ENNReal.ofReal (w (j r.out * x))
  have ma : Measurable aN := Measurable.ennreal_tsum fun r =>
    ENNReal.measurable_ofReal.comp (hw.c.measurable.comp (measurable_const_mul _))
  let E : (Γ ⧸ C) × C ≃ Γ := Equiv.ofBijective (fun p => p.1.out * p.2) ⟨fun p p' e => by
      have e0 : p.1 = p'.1 := by
        have : ((p.1.out * p.2 : Γ) : Γ ⧸ C) = ((p'.1.out * p'.2 : Γ) : Γ ⧸ C) := congrArg _ e
        rwa [QuotientGroup.mk_mul_of_mem _ p.2.2, QuotientGroup.mk_mul_of_mem _ p'.2.2, QuotientGroup.out_eq',
          QuotientGroup.out_eq'] at this
      refine Prod.ext e0 (Subtype.ext ?_)
      have e' : p.1.out * p.2 = p'.1.out * p'.2 := e
      rw [e0] at e'
      exact mul_left_cancel e', fun γ => by
      obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul C γ
      refine ⟨((γ : Γ ⧸ C), u⁻¹), ?_⟩
      show (γ : Γ ⧸ C).out * (u⁻¹ : C) = γ
      rw [e]
      simp⟩
  let eT : C ≃ C.map j := Equiv.ofBijective (fun c => ⟨j c, c, c.2, rfl⟩) ⟨fun a b e =>
    Subtype.ext (L.inj (congrArg Subtype.val e)), fun ⟨_, c, hc, rfl⟩ => ⟨⟨c, hc⟩, rfl⟩⟩
  have ha : ∀ x, ∑' t : C.map j, aN (t * x) = 1 := fun x => calc
    ∑' t : C.map j, aN (t * x) = ∑' c : C, aN (j c * x) := (eT.tsum_eq fun t : C.map j => aN (t * x)).symm
    _ = ∑' r : Γ ⧸ C, ∑' c : C, ENNReal.ofReal (w (j r.out * (j c * x))) := ENNReal.tsum_comm
    _ = ∑' p : (Γ ⧸ C) × C, ENNReal.ofReal (w (j (E p) * x)) := by
      refine (ENNReal.tsum_prod (f := fun (r : Γ ⧸ C) (c : C) => ENNReal.ofReal (w (j r.out * (j c * x))))).symm.trans
        (tsum_congr fun p => ?_)
      rw [← mul_assoc, ← map_mul]; rfl
    _ = ∑' γ, ENNReal.ofReal (w (j γ * x)) := E.tsum_eq fun γ => ENNReal.ofReal (w (j γ * x))
    _ = 1 := hw.tsum L x
  let F : G → ℂ := fun g => f (g⁻¹ * j γ₀ * g)
  have lF : IsLocallyConstant F := hf.1.comp_continuous (by fun_prop)
  have iF : ∀ t ∈ C.map j, ∀ x, F (t * x) = F x := by
    rintro _ ⟨c, hc, rfl⟩ x
    have k : j γ₀ * j c = j c * j γ₀ := by rw [← map_mul, ← map_mul, (hC c).1 hc]
    have : (j c * x)⁻¹ * j γ₀ * (j c * x) = x⁻¹ * j γ₀ * x := by
      calc _ = x⁻¹ * ((j c)⁻¹ * (j γ₀ * j c)) * x := by group
        _ = _ := by rw [k]; group
    simp only [F, this]
  show UnitaryBaseChange.discreteQuotientIntegral (C.map j) μ F = _
  rw [dT.eq ma ha (Ct.lc_meas lF) iF]
  obtain ⟨T, s⟩ := exT hU hf
  have fδ : ∀ a, (Function.support fun δ => f (a⁻¹ * j δ * a)).Finite := fun a =>
    h.supp s a a (f := fun δ => f (a⁻¹ * j δ * a)) fun γ e => e
  have cinj : Function.Injective c := fun r r' e => by
    have e' : r.out * γ₀ * r.out⁻¹ = r'.out * γ₀ * r'.out⁻¹ := e
    have m : r'.out⁻¹ * r.out ∈ C := (hC _).2 (by
      calc r'.out⁻¹ * r.out * γ₀ = r'.out⁻¹ * (r.out * γ₀ * r.out⁻¹) * r.out := by group
        _ = _ := by rw [e']; group)
    have := QuotientGroup.eq.2 m
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq', eq_comm] at this
  have fR : (⋃ a ∈ X, c ⁻¹' Function.support fun δ => f (a⁻¹ * j δ * a)).Finite :=
    X.finite_toSet.biUnion fun a _ => (fδ a).preimage cinj.injOn
  let R := fR.toFinset
  have mR : ∀ r, ∀ a ∈ X, f (a⁻¹ * j (c r) * a) ≠ 0 → r ∈ R := fun r a ha e => by
    simp only [R, Set.Finite.mem_toFinset]
    exact Set.mem_biUnion ha e
  have conj : ∀ u ∈ U, ∀ z, f (u⁻¹ * z * u) = f z := fun u hu z => by
    rw [(bi u hu _).2, (bi _ (inv_mem hu) _).1]
  have pt : ∀ x, (aN x).toReal • F x = ∑ r ∈ R, (w (j r.out * x) : ℂ) * F x := fun x => by
    by_cases z : F x = 0
    · simp [z]
    have : aN x = ∑ r ∈ R, ENNReal.ofReal (w (j r.out * x)) := tsum_eq_sum fun r hr => by
      by_contra n
      have : w (j r.out * x) ≠ 0 := fun e => n (by simp [e])
      obtain ⟨a, ha, hu⟩ := exists_inv_mul_mem_of_wU_ne_zero this
      refine hr (mR r a ha ?_)
      have := conj _ hu (a⁻¹ * j (c r) * a)
      rw [← this]
      convert z using 2
      simp only [F, c, map_mul, map_inv]
      group
    rw [this, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal (hw.nn _), Complex.real_smul, ← Finset.sum_mul, Complex.ofReal_sum]
  have ig : ∀ r : Γ ⧸ C, Integrable (fun x => (w (j r.out * x) : ℂ) * F x) μ := fun r =>
    ((hw.cc.comp (by fun_prop)).mul lF.continuous).integrable_of_hasCompactSupport
      ((hw.cs.comp_homeomorph (Homeomorph.mulLeft (j r.out))).mul_right)
  have each : ∀ r : Γ ⧸ C, ∫ x, (w (j r.out * x) : ℂ) * F x ∂μ =
      μ.real U * ∑ a ∈ X, (nn j U a : ℂ)⁻¹ * f (a⁻¹ * j (c r) * a) := fun r => by
    have e := integral_mul_left_eq_self (μ := μ) (fun y => (w y : ℂ) * f (y⁻¹ * j (c r) * y)) (j r.out)
    rw [← int_w μ hU cU h (g := fun y => f (y⁻¹ * j (c r) * y)) fun u hu y => by
      rw [show (y * u)⁻¹ * j (c r) * (y * u) = u⁻¹ * (y⁻¹ * j (c r) * y) * u by group, conj u hu], ← e]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [F, c, map_mul, map_inv]
    congr 2
    group
  rw [integral_congr_ae (.of_forall pt), integral_finsetSum _ fun r _ => ig r]
  simp only [each]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.mul_sum]
  congr 1
  have rng : {δ | ConjClasses.mk δ = ConjClasses.mk γ₀} = Set.range c := by
    ext δ
    constructor
    · intro hδ
      obtain ⟨t, ht⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (Eq.symm hδ))
      refine ⟨(t : Γ ⧸ C), ?_⟩
      obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul C t
      have k := (hC _).1 u.2
      simp only [c, e, ← ht]
      calc _ = t * ((u : Γ) * γ₀) * (u : Γ)⁻¹ * t⁻¹ := by group
        _ = _ := by rw [k]; group
    · rintro ⟨r, rfl⟩
      exact (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨r.out, rfl⟩)).symm
  rw [rng, finsum_mem_range cinj (f := fun δ => f (a⁻¹ * j δ * a))]
  exact (finsum_eq_sum_of_support_subset _ fun r hr => mR r a ha hr).symm
end UnitaryBaseChange.CocompactLatticeForms
end
end
section
open scoped Topology ENNReal Classical Matrix
open MeasureTheory Filter UnitaryTraceComparison.FiniteTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeForms
variable {G Γ κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G] [Group Γ] [Fintype κ] [DecidableEq κ]
variable {j : Γ →* G}
theorem trace_conjClasses (ρ : Γ →* Matrix κ κ ℂ) {γ δ : Γ} (h : ConjClasses.mk γ = ConjClasses.mk δ) : (ρ γ).trace = (ρ δ).trace := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)
  rw [map_mul, map_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
theorem out_mk (q : ConjClasses Γ) : ConjClasses.mk (Quotient.out q) = q := Quotient.out_eq q
theorem fib_sum (ρ : Γ →* Matrix κ κ ℂ) (φ : Γ → ℂ) {S : Finset Γ} (hS : Function.support φ ⊆ S) :
    ∑ᶠ γ, φ γ * (ρ γ).trace = ∑ q ∈ S.image ConjClasses.mk, (ρ (Quotient.out q)).trace * ∑ᶠ δ ∈ {δ | ConjClasses.mk δ = q}, φ δ := by
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hS fun e => hγ (by simp [e]),
    ← Finset.sum_fiberwise_of_maps_to (t := S.image ConjClasses.mk) (g := ConjClasses.mk) fun γ hγ => Finset.mem_image_of_mem _ hγ]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := S.filter fun γ => ConjClasses.mk γ = q) _ ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [trace_conjClasses ρ ((Finset.mem_filter.1 hγ).2.trans (out_mk q).symm), mul_comm]
  · ext γ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_filter]
    exact ⟨fun h => ⟨⟨hS h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
theorem tr_cls (L : Lat j) (hG : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (ρ : Γ →* Matrix κ κ ℂ) (μ : Measure G) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] {f : G → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) :
    SimpleTraceFormula.trR μ (FmR j ρ) f = ∑ᶠ q : ConjClasses Γ, (ρ (Quotient.out q)).trace *
      UnitaryBaseChange.discreteQuotientIntegral ((Subgroup.centralizer {Quotient.out q}).map j) μ (fun g => f (g⁻¹ * j (Quotient.out q) * g)) := by
  obtain ⟨U, hU, cU, bi⟩ := SimpleTraceFormula.SmoothConvolutionOperator.ex_bi hG hf
  obtain ⟨X, h⟩ := L.exCl hU cU
  obtain ⟨T, s⟩ := exT hU hf
  have fδ : ∀ a, (Function.support fun δ => f (a⁻¹ * j δ * a)).Finite := fun a =>
    h.supp s a a (f := fun δ => f (a⁻¹ * j δ * a)) fun γ e => e
  have fS : (⋃ a ∈ X, Function.support fun δ => f (a⁻¹ * j δ * a)).Finite := X.finite_toSet.biUnion fun a _ => fδ a
  let S := fS.toFinset
  have mS : ∀ a ∈ X, (Function.support fun δ => f (a⁻¹ * j δ * a)) ⊆ S := fun a ha δ hδ => by
    simp only [S, Set.Finite.coe_toFinset]
    exact Set.mem_biUnion ha hδ
  rw [tr_main ρ hG μ hf hU cU bi h, finsum_eq_sum_of_support_subset (s := S.image ConjClasses.mk) _ fun q hq => ?_]
  · have e1 : ∀ a ∈ X, ∑ᶠ γ, f (a⁻¹ * j γ * a) * (ρ γ).trace = ∑ q ∈ S.image ConjClasses.mk, (ρ (Quotient.out q)).trace *
        ∑ᶠ δ ∈ {δ | ConjClasses.mk δ = q}, f (a⁻¹ * j δ * a) := fun a ha => fib_sum ρ (fun δ => f (a⁻¹ * j δ * a)) (mS a ha)
    rw [Finset.sum_congr rfl fun a ha => by rw [e1 a ha]]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [orbitalIntegral_eq_sum_conjClass L μ hf hU cU bi h, out_mk, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · by_contra n
    refine hq ?_
    show (ρ (Quotient.out q)).trace * _ = 0
    rw [orbitalIntegral_eq_sum_conjClass L μ hf hU cU bi h, out_mk]
    have z : ∀ a ∈ X, ∑ᶠ δ ∈ {δ | ConjClasses.mk δ = q}, f (a⁻¹ * j δ * a) = 0 := fun a ha => by
      have : ∑ᶠ δ ∈ {δ | ConjClasses.mk δ = q}, f (a⁻¹ * j δ * a) = ∑ᶠ δ ∈ {δ | ConjClasses.mk δ = q}, (0 : ℂ) :=
        finsum_mem_congr rfl fun δ hδ => by
          by_contra e
          exact n (Finset.mem_coe.2 (Finset.mem_image.2 ⟨δ, mS a ha e, hδ⟩))
      simpa using this
    rw [Finset.sum_eq_zero fun a ha => by rw [z a ha, mul_zero]]
    simp
end UnitaryBaseChange.CocompactLatticeForms
end
end
section
open scoped Matrix
open MeasureTheory Module
namespace UnitaryBaseChange.CocompactLatticeForms
theorem exists_sublattice_matrix_det_sq_le {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [DecidableEq ι] [Nonempty ι] (b : Basis ι ℚ V)
    (β : LinearMap.BilinForm ℚ V) (hβ : β.Nondegenerate) (D : ℕ) : ∃ c₀ : ℝ, ∀ L : Submodule ℤ V,
    L.FG → (∀ y, ∃ M : ℕ, 0 < M ∧ M • y ∈ L) →
    (∀ y, (∀ x ∈ L, ∃ k : ℤ, β y x = k) → D • y ∈ L) → 0 < D →
    ∃ P : Matrix ι ι ℝ, P.det ≠ 0 ∧ P.det ^ 2 ≤ c₀ ∧ ∀ z : ι → ℤ, ∃ x ∈ L, (z ≠ 0 → x ≠ 0) ∧
      ∀ j, (b.repr x j : ℝ) = ∑ i, (z i : ℝ) * P i j := by
  have hb : (β.toMatrix b).det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hβ
  refine ⟨D ^ Fintype.card ι / |((β.toMatrix b).det : ℝ)|, fun L fg hs hd hD => ?_⟩
  have := Module.Finite.of_basis b
  have lat : Submodule.IsLattice ℚ L := ⟨fg, eq_top_iff.2 fun y _ => by
    obtain ⟨M, hM, h⟩ := hs y
    have := Submodule.smul_mem _ (M : ℚ)⁻¹ (Submodule.subset_span (R := ℚ) h)
    rwa [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)] at this⟩
  let v₀ := Module.Free.chooseBasis ℤ L
  let v := v₀.reindex ((v₀.extendOfIsLattice ℚ).indexEquiv b)
  let u := v.extendOfIsLattice ℚ
  have hu : ∀ i, u i = v i := v.extendOfIsLattice_apply ℚ
  have hco : ∀ x : L, ∀ i, u.repr x i = v.repr x i := fun x i => by
    have : (x : V) = ∑ k, ((v.repr x k : ℤ) : ℚ) • u k := by
      conv_lhs => rw [← v.sum_repr x]
      simp only [hu, Submodule.coe_sum, Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul]
    rw [this, u.repr_sum_self]
  set G := β.toMatrix u with hG
  have hG0 : G.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero u).1 hβ
  have hZ : ∀ i, D • (∑ k, G⁻¹ i k • u k) ∈ L := fun i => hd _ fun x hx => by
    refine ⟨v.repr ⟨x, hx⟩ i, ?_⟩
    have e : ∀ j, β (∑ k, G⁻¹ i k • u k) (u j) = (1 : Matrix ι ι ℚ) i j := fun j => by
      rw [← Matrix.nonsing_inv_mul G hG0.isUnit]
      simp [Matrix.mul_apply, hG]
    rw [← hco]
    conv_lhs => rw [← u.sum_repr x]
    rw [map_sum]
    simp only [map_smul, e]
    simp [Matrix.one_apply]
  let Z : Matrix ι ι ℤ := fun i k => v.repr ⟨_, hZ i⟩ k
  have hZG : Z.map (Int.castRingHom ℚ) = (D : ℚ) • G⁻¹ := by
    ext i k
    change ((v.repr ⟨_, hZ i⟩ k : ℤ) : ℚ) = _
    rw [← hco, map_nsmul, Finsupp.smul_apply, u.repr_sum_self]; simp
  have h1 : (Z.det : ℚ) * G.det = D ^ Fintype.card ι := by
    have := (Int.castRingHom ℚ).map_det Z
    rw [RingHom.mapMatrix_apply, hZG, Matrix.det_smul, Matrix.det_nonsing_inv, eq_intCast] at this
    rw [this, Ring.inverse_eq_inv', mul_assoc, inv_mul_cancel₀ hG0, mul_one]
  have h2 : |G.det| ≤ D ^ Fintype.card ι := by
    have z0 : Z.det ≠ 0 := fun e => by
      rw [e, Int.cast_zero, zero_mul] at h1
      exact absurd h1 (by positivity)
    have : (1 : ℚ) ≤ |(Z.det : ℚ)| := by exact_mod_cast Int.one_le_abs z0
    have e := congrArg abs h1
    rw [abs_mul, abs_of_nonneg (a := (D : ℚ) ^ _) (by positivity)] at e
    nlinarith [abs_nonneg G.det]
  have h3 : G.det = (b.toMatrix u).det ^ 2 * (β.toMatrix b).det := by
    rw [hG, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b u]
    simp only [Matrix.det_mul, Matrix.det_transpose]; ring
  have h4 : (b.toMatrix u).det ≠ 0 := fun e => hG0 (by simp [h3, e])
  have e : ((b.toMatrix u)ᵀ.map (Rat.castHom ℝ)).det = ((b.toMatrix u).det : ℚ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]; rfl
  refine ⟨(b.toMatrix u)ᵀ.map (Rat.castHom ℝ), by rw [e]; exact_mod_cast h4, ?_, fun z => ?_⟩
  · rw [e, le_div_iff₀ (by positivity)]
    rw [h3, abs_mul, abs_of_nonneg (sq_nonneg _)] at h2
    exact_mod_cast h2
  · refine ⟨(v.equivFun.symm z : L), Subtype.prop _, fun z0 h => z0 ?_, fun j => ?_⟩
    · exact v.equivFun.symm.injective (Subtype.ext (by simpa using h))
    · have hx : (v.equivFun.symm z : V) = ∑ i, (z i : ℚ) • u i := by
        simp [Basis.equivFun_symm_apply, hu, Int.cast_smul_eq_zsmul]
      rw [hx]
      simp [Basis.toMatrix_apply]
theorem exists_short_vector_off_hyperplane {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [DecidableEq ι] [Nonempty ι] (b : Basis ι ℚ V)
    (β : LinearMap.BilinForm ℚ V) (hβ : β.Nondegenerate) (D : ℕ) (c : ℝ) (hc : 0 < c) : ∃ r : ℝ, ∀ L : Submodule ℤ V,
    L.FG → (∀ y, ∃ M : ℕ, 0 < M ∧ M • y ∈ L) →
    (∀ y, (∀ x ∈ L, ∃ k : ℤ, β y x = k) → D • y ∈ L) → 0 < D →
    (∀ x ∈ L, (∀ j, |(b.repr x j : ℝ)| < c) → x = 0) →
    ∀ l : Module.Dual ℚ V, l ≠ 0 → ∃ x ∈ L, l x ≠ 0 ∧ ∀ j, |(b.repr x j : ℝ)| < r := by
  obtain ⟨c₀, hc₀⟩ := exists_sublattice_matrix_det_sq_le b β hβ D
  set m := Fintype.card ι with hm
  set ε := min c 1 with hε
  have ε0 : 0 < ε := lt_min hc one_pos
  have ε1 : ε ≤ 1 := min_le_right _ _
  have εc : ε ≤ c := min_le_left _ _
  set A : ℝ := (|c₀| + 1) * (ε⁻¹) ^ m + 1 with hA
  have A1 : 1 ≤ A := by
    have : 0 ≤ (|c₀| + 1) * (ε⁻¹) ^ m := by positivity
    linarith
  have A0 : 0 < A := by linarith
  refine ⟨ε + m * A + 1, fun L fg hs hd hD sh l l0 => ?_⟩
  obtain ⟨P, P0, P2, hP⟩ := hc₀ L fg hs hd hD
  let v : ι → ℝ := fun j => ((l (b j) : ℚ) : ℝ)
  have v0 : ∃ j, v j ≠ 0 := by
    by_contra n
    push Not at n
    exact l0 (b.ext fun j => by simpa [v] using n j)
  obtain ⟨j₀, hj₀⟩ := v0
  set N2 := ∑ j, v j ^ 2 with hN2
  have N0 : 0 < N2 := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j₀, Finset.mem_univ _, by positivity⟩
  set N := √N2 with hN
  have Np : 0 < N := Real.sqrt_pos.2 N0
  have NN : N ^ 2 = N2 := Real.sq_sqrt N0.le
  let n : ι → ℝ := fun j => v j / N
  have nn : n ⬝ᵥ n = 1 := by
    have e : ∀ j, n j * n j = v j ^ 2 / N2 := fun j => by
      simp only [n]
      rw [← NN]
      field_simp
    simp only [dotProduct, e, ← Finset.sum_div]
    exact div_self N0.ne'
  have nb : ∀ j, |n j| ≤ 1 := fun j => by
    have h := Finset.single_le_sum (f := fun i => n i * n i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
    have e : ∑ i, n i * n i = 1 := nn
    rw [e] at h
    exact abs_le_one_iff_mul_self_le_one.2 h
  set a : ℝ := ε / A - 1 with ha
  have a1 : 1 + a = ε / A := by rw [ha]; ring
  have εA : ε / A ≤ 1 := (div_le_one A0).2 (ε1.trans A1)
  have εA0 : 0 < ε / A := by positivity
  have aa : |a| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  let T : Matrix ι ι ℝ := ε⁻¹ • (1 + Matrix.replicateCol Unit (a • n) * Matrix.replicateRow Unit n)
  have dT : T.det = (ε⁻¹) ^ m * (ε / A) := by
    rw [Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, nn, smul_eq_mul, mul_one, a1]
  have Ta : ∀ k j, T k j = ε⁻¹ * ((1 : Matrix ι ι ℝ) k j + a * n k * n j) := fun k j => by
    simp [T, Matrix.mul_apply]
    ring
  have Tv : ∀ (y : ι → ℝ) j, (y ᵥ* T) j = ε⁻¹ * (y j + a * (y ⬝ᵥ n) * n j) := fun y j => by
    have e : ∀ k, y k * T k j = ε⁻¹ * (y k * (1 : Matrix ι ι ℝ) k j) + (ε⁻¹ * a * n j) * (y k * n k) := fun k => by
      rw [Ta]; ring
    show ∑ k, y k * T k j = _
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, dotProduct]
    ring
  have dP : |(P * T).det| < 1 ^ Fintype.card ι := by
    rw [Matrix.det_mul, abs_mul, dT, one_pow, abs_of_pos (a := (ε⁻¹) ^ m * (ε / A)) (by positivity)]
    have t1 : |P.det| ≤ |c₀| + 1 := by
      have := le_abs_self c₀
      nlinarith [sq_abs P.det, abs_nonneg P.det, abs_nonneg c₀]
    have B0 : 0 < (ε⁻¹) ^ m := by positivity
    have t2 : |P.det| * (ε⁻¹) ^ m ≤ A - 1 := by
      rw [hA]
      nlinarith
    rw [show |P.det| * ((ε⁻¹) ^ m * (ε / A)) = |P.det| * (ε⁻¹) ^ m * ε / A by ring, div_lt_one A0]
    nlinarith [abs_nonneg P.det, mul_nonneg (abs_nonneg P.det) B0.le]
  have dn : (P * T).det ≠ 0 := by
    rw [Matrix.det_mul, dT]
    exact mul_ne_zero P0 (by positivity)
  obtain ⟨z, z0, hz⟩ := DefiniteUnitaryGroup.minkowski_exists_ne_zero_lattice_point_mem_cube (P * T) dn one_pos dP
  obtain ⟨x, hx, hx0, hxj⟩ := hP z
  let y : ι → ℝ := fun j => (b.repr x j : ℝ)
  have yz : y = (fun i => (z i : ℝ)) ᵥ* P := funext hxj
  have ht : ∀ j, |(y ᵥ* T) j| < 1 := fun j => by
    rw [yz, Matrix.vecMul_vecMul]
    exact hz j
  set s := y ⬝ᵥ n with hs'
  have hl : ((l x : ℚ) : ℝ) = N * s := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, hs', dotProduct, n]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [y, v]
    field_simp
  have Tv' : ∀ j, (y ᵥ* T) j = ε⁻¹ * (y j + a * s * n j) := fun j => Tv y j
  have sA : s / A = ∑ j, (y ᵥ* T) j * n j := by
    simp only [Tv']
    have e : ∀ j, ε⁻¹ * (y j + a * s * n j) * n j = ε⁻¹ * (y j * n j) + (ε⁻¹ * a * s) * (n j * n j) := fun j => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    have e1 : ∑ j, y j * n j = s := rfl
    have e2 : ∑ j, n j * n j = 1 := nn
    rw [e1, e2]
    have := a1
    field_simp
    rw [ha]
    field_simp
    ring
  have sb : |s| ≤ m * A := by
    have : |s / A| ≤ m := by
      rw [sA]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |(y ᵥ* T) j * n j| ≤ ∑ j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_one₀ (ht j).le (abs_nonneg _) (nb j)
        _ = m := by simp [hm]
    rwa [abs_div, abs_of_pos A0, div_le_iff₀ A0] at this
  have yj : ∀ j, y j = ε * (y ᵥ* T) j - a * s * n j := fun j => by
    rw [Tv']
    field_simp
    ring
  refine ⟨x, hx, fun e => ?_, fun j => ?_⟩
  · have s0 : s = 0 := by
      have : N * s = 0 := by rw [← hl, e]; simp
      exact (mul_eq_zero.1 this).resolve_left Np.ne'
    refine hx0 z0 (sh x hx fun j => ?_)
    have : y j = ε * (y ᵥ* T) j := by rw [yj, s0]; ring
    show |y j| < c
    rw [this, abs_mul, abs_of_pos ε0]
    have := ht j
    nlinarith
  · show |y j| < _
    rw [yj]
    have h1 : |ε * (y ᵥ* T) j| ≤ ε := by
      rw [abs_mul, abs_of_pos ε0]
      nlinarith [ht j]
    have h2 : |a * s * n j| ≤ m * A := by
      rw [abs_mul, abs_mul]
      calc |a| * |s| * |n j| ≤ 1 * |s| * 1 := by gcongr; exact nb j
        _ ≤ _ := by linarith
    have := abs_sub (ε * (y ᵥ* T) j) (a * s * n j)
    linarith
end UnitaryBaseChange.CocompactLatticeForms
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexOrder
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeForms
theorem exU {R ι : Type} [Ring R] [StarRing R] [Algebra ℚ R] [Fintype ι] (pos : ∀ z : R, star z * z = 0 → z = 0)
    (t s : Module.Basis ι ℚ R) (gr : ∀ i k, star (t i) * t k = star (s i) * s k) :
    ∃ γ : UnitarySubgroupOfUnits R, ∀ i, s i = γ.1.val * t i := by
  let T : R ≃ₗ[ℚ] R := t.equiv s (Equiv.refl ι)
  have Tt : ∀ i, T (t i) = s i := fun i => by simp [T]
  have P : ∀ u v, star (T u) * T v = star u * v := fun u v => by
    conv_lhs => rw [← t.sum_repr u, ← t.sum_repr v]
    conv_rhs => rw [← t.sum_repr u, ← t.sum_repr v]
    simp only [map_sum, map_smul, star_sum, star_rat_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, Tt, gr]
  have key : ∀ u v, T (u * v) = T u * v := fun u v => by
    rw [← sub_eq_zero]
    refine pos _ ?_
    have h1 := P (u * v) (u * v)
    have h2 : star (T (u * v)) * (T u * v) = star (u * v) * (u * v) := by
      rw [← mul_assoc, P, mul_assoc]
    have h3 : (star v * star (T u)) * T (u * v) = star (u * v) * (u * v) := by
      rw [mul_assoc, P, star_mul, mul_assoc]
    have h4 : (star v * star (T u)) * (T u * v) = star (u * v) * (u * v) := by
      rw [mul_assoc, ← mul_assoc (star (T u)), P, star_mul]
      simp only [mul_assoc]
    rw [star_sub, star_mul, sub_mul, mul_sub, mul_sub, h1, h2, h3, h4]
    abel
  have st : star (T 1) * T 1 = 1 := by rw [P]; simp
  have Tv : ∀ v, T v = T 1 * v := fun v => by simpa using key 1 v
  obtain ⟨s₀, hs⟩ := T.surjective 1
  have e : s₀ = star (T 1) := by
    have : star (T 1) * (T 1 * s₀) = star (T 1) := by rw [← Tv, hs, mul_one]
    rwa [← mul_assoc, st, one_mul] at this
  have st' : T 1 * star (T 1) = 1 := by rw [← e, ← Tv, hs]
  refine ⟨⟨⟨T 1, star (T 1), st', st⟩, Units.ext st⟩, fun i => ?_⟩
  rw [← Tt, Tv]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
  (A : Arc (E := E) 𝔅 N)
variable (E 𝔅) in
def tl : 𝔅 →ₗ[E] E := (LinearMap.trace E 𝔅) ∘ₗ (LinearMap.mul E 𝔅)
theorem algebraTrace_mul_comm₂ (u v : 𝔅) : tl E 𝔅 (u * v) = tl E 𝔅 (v * u) := by
  simp only [tl, LinearMap.comp_apply]
  have e : ∀ u v : 𝔅, LinearMap.mul E 𝔅 (u * v) = LinearMap.mul E 𝔅 u * LinearMap.mul E 𝔅 v := fun u v =>
    LinearMap.ext fun x => by simp [mul_assoc]
  rw [e, e, LinearMap.trace_mul_comm]
include A in
theorem eq_zero_of_forall_tl_mul_eq_zero (y : 𝔅) (h : ∀ x, tl E 𝔅 (y * x) = 0) : y = 0 := by
  have := A.simple
  let I : TwoSidedIdeal 𝔅 := TwoSidedIdeal.mk' {y | ∀ x, tl E 𝔅 (y * x) = 0} (fun x => by simp)
    (fun {a b} ha hb x => by simp [add_mul, ha x, hb x]) (fun {a} ha x => by simp [ha x])
    (fun {a b} hb x => by rw [mul_assoc, algebraTrace_mul_comm₂, mul_assoc]; exact hb _)
    (fun {a b} ha x => by rw [mul_assoc, ha])
  have hy : y ∈ I := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 h
  rcases eq_bot_or_eq_top I with e | e
  · rw [e] at hy
    exact hy
  · have : (1 : 𝔅) ∈ I := e ▸ TwoSidedIdeal.mem_top _ 
    have h1 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 this 1
    have : Nontrivial 𝔅 := inferInstance
    have p : (Module.finrank E 𝔅 : E) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have m1 : LinearMap.mul E 𝔅 1 = LinearMap.id := LinearMap.ext fun x => by simp
    simp only [mul_one, tl, LinearMap.comp_apply, m1, LinearMap.trace_id] at h1
    exact absurd h1 p
variable [Algebra ℚ 𝔅] [IsScalarTower ℚ E 𝔅]
variable (E 𝔅) in
def bt : LinearMap.BilinForm ℚ 𝔅 := AddMonoidHom.toRatLinearMap (AddMonoidHom.mk'
    (fun y => AddMonoidHom.toRatLinearMap (AddMonoidHom.mk'
      (fun x => Algebra.trace ℚ E (tl E 𝔅 (star y * x))) fun _ _ => by simp [mul_add]))
    fun _ _ => LinearMap.ext fun _ => by simp [add_mul])
theorem traceForm_star_apply (y x : 𝔅) : bt E 𝔅 y x = Algebra.trace ℚ E (tl E 𝔅 (star y * x)) := rfl
include A in
theorem bt_nondegenerate : (bt E 𝔅).Nondegenerate := by
  have : Module.Finite ℚ 𝔅 := Module.Finite.trans E 𝔅
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun y hy => ?_
  by_contra h0
  have s0 : star y ≠ 0 := star_ne_zero.2 h0
  obtain ⟨x, hx⟩ : ∃ x, tl E 𝔅 (star y * x) ≠ 0 := by
    by_contra n
    push Not at n
    exact s0 (eq_zero_of_forall_tl_mul_eq_zero A _ n)
  have := hy ((tl E 𝔅 (star y * x))⁻¹ • x)
  rw [traceForm_star_apply, mul_smul_comm, map_smul, smul_eq_mul, inv_mul_cancel₀ hx, ← map_one (algebraMap ℚ E),
    Algebra.trace_algebraMap] at this
  simp [Module.finrank_pos.ne'] at this
section pos
variable (hs : ∀ i a, A.sg i a = 1)
include hs
theorem psi_star (i : A.I) (b : 𝔅) : A.ψ i (star b) = (A.ψ i b)ᴴ := by
  rw [A.adj]
  have : Matrix.diagonal (fun a => ((A.sg i a : ℤ) : ℂ)) = 1 := by simp [hs]
  simp [this]
theorem pos_of (hN : 0 < N) (z : 𝔅) (h : star z * z = 0) : z = 0 := by
  have := A.simple
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i, -⟩ := A.bij.2 (Classical.arbitrary (InfinitePlace E))
  refine (A.ψ i).injective ?_
  have e := congrArg (A.ψ i) h
  rw [map_mul, psi_star A hs, map_zero, Matrix.conjTranspose_mul_self_eq_zero] at e
  rw [e, map_zero]
theorem gram_bd {x y : 𝔅} {c c' : ℝ} {i : A.I} (hx : ∀ a a', ‖A.ψ i x a a'‖ ≤ c) (hy : ∀ a a', ‖A.ψ i y a a'‖ ≤ c') (a a') :
    ‖A.ψ i (star x * y) a a'‖ ≤ N * (c * c') := by
  rw [map_mul, psi_star A hs, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ k : Fin N, c * c' := Finset.sum_le_sum fun k _ => by
        rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
        exact mul_le_mul (hx k a) (hy k a') (norm_nonneg _) ((norm_nonneg _).trans (hx k a))
    _ = _ := by simp
end pos
theorem psi_q (i : A.I) (q : ℚ) (x : 𝔅) : A.ψ i (q • x) = (q : ℂ) • A.ψ i x := by
  have e : (A.φ i) (algebraMap ℚ E q) = (q : ℂ) := eq_ratCast ((A.φ i).comp (algebraMap ℚ E)) q
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ E 𝔅, map_mul, A.scal, e]
  ext a b
  simp [Matrix.scalar_apply, Matrix.diagonal_mul]
theorem psi_bd {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ 𝔅) : ∃ W : ℝ, 0 ≤ W ∧ ∀ (x : 𝔅) i a a' (r : ℝ), 0 ≤ r →
    (∀ j, |(b.repr x j : ℝ)| ≤ r) → ‖A.ψ i x a a'‖ ≤ r * W := by
  refine ⟨∑ i, ∑ a, ∑ a', ∑ j, ‖A.ψ i (b j) a a'‖, by positivity, fun x i a a' r r0 h => ?_⟩
  have e : A.ψ i x = ∑ j, ((b.repr x j : ℚ) : ℂ) • A.ψ i (b j) := by
    calc A.ψ i x = A.ψ i (∑ j, b.repr x j • b j) := by rw [b.sum_repr]
      _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun j _ => psi_q A i _ _
  rw [e, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  have s1 : ∑ j, ‖A.ψ i (b j) a a'‖ ≤ ∑ i, ∑ a, ∑ a', ∑ j, ‖A.ψ i (b j) a a'‖ := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ a, ∑ a', ∑ j, ‖A.ψ i (b j) a a'‖) (fun _ _ => by positivity) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ a', ∑ j, ‖A.ψ i (b j) a a'‖) (fun _ _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun a' => ∑ j, ‖A.ψ i (b j) a a'‖) (fun _ _ => by positivity) (Finset.mem_univ a')
  calc _ ≤ ∑ j, r * ‖A.ψ i (b j) a a'‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        gcongr
        simpa using h j
    _ = r * ∑ j, ‖A.ψ i (b j) a a'‖ := by rw [Finset.mul_sum]
    _ ≤ _ := by gcongr
end UnitaryBaseChange.CocompactLatticeForms
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeForms
open UnitaryBaseChange.Sf (bB)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
variable (E 𝔅) in
def Om : AddSubgroup (FiniteAdelicAlgebra E 𝔅) where
  carrier := {x | ∀ k, (bB E 𝔅).repr x k ∈ DefiniteUnitaryGroup.finiteIntegralAdeles E}
  zero_mem' i := by simp
  add_mem' {x y} hx hy i := by simpa using add_mem (hx i) (hy i)
  neg_mem' {x} hx i := by simpa using hx i
theorem mem_integralAdelicLattice {x : FiniteAdelicAlgebra E 𝔅} : x ∈ Om E 𝔅 ↔ ∀ k, (bB E 𝔅).repr x k ∈ DefiniteUnitaryGroup.finiteIntegralAdeles E := Iff.rfl
theorem isOpen_integralAdelicLattice₂ : IsOpen (Om E 𝔅 : Set (FiniteAdelicAlgebra E 𝔅)) := by
  have : (Om E 𝔅 : Set (FiniteAdelicAlgebra E 𝔅)) = ⋂ k, (fun x => (bB E 𝔅).repr x k) ⁻¹' (DefiniteUnitaryGroup.finiteIntegralAdeles E : Set (AutomorphyLiftingStatement.Ad E)) := by
    ext x; simp [mem_integralAdelicLattice]
  rw [this]
  exact isOpen_iInter_of_finite fun k => DefiniteUnitaryGroup.isOpen_finiteIntegralAdeles.preimage (Sf.cont_repr _ k)
theorem isCompact_integralAdelicLattice₂ : IsCompact (Om E 𝔅 : Set (FiniteAdelicAlgebra E 𝔅)) := by
  have : (Om E 𝔅 : Set (FiniteAdelicAlgebra E 𝔅)) = (Sf.co E 𝔅) ⁻¹' (Set.pi Set.univ fun _ => (DefiniteUnitaryGroup.finiteIntegralAdeles E : Set (AutomorphyLiftingStatement.Ad E))) := by
    ext x; simp [mem_integralAdelicLattice, Sf.co_apply]
  rw [this, (Sf.co E 𝔅).isCompact_preimage]
  exact isCompact_univ_pi fun _ => DefiniteUnitaryGroup.hat_cpt
theorem smul_mem_integralAdelicLattice₂ {a : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (ha : a ∈ DefiniteUnitaryGroup.finiteIntegralAdeles E) {x} (hx : x ∈ Om E 𝔅) : a • x ∈ Om E 𝔅 := fun i => by
  simpa using mul_mem ha (hx i)
theorem exists_nsmul_mem_integralAdelicLattice₂ (x : FiniteAdelicAlgebra E 𝔅) : ∃ M : ℕ, 0 < M ∧ M • x ∈ Om E 𝔅 := by
  choose M h h' using fun i => DefiniteUnitaryGroup.den_ad ((bB E 𝔅).repr x i)
  refine ⟨∏ i, M i, Finset.prod_pos fun i _ => h i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_nsmul, Finsupp.smul_apply, mul_smul]
  exact nsmul_mem (h' i) _
theorem exists_nsmul_mem_integralAdelicLattice_of_isCompact₂ {s : Set (FiniteAdelicAlgebra E 𝔅)} (hs : IsCompact s) : ∃ M : ℕ, 0 < M ∧ ∀ x ∈ s, M • x ∈ Om E 𝔅 :=
  DefiniteUnitaryGroup.den_cpt _ isOpen_integralAdelicLattice₂ exists_nsmul_mem_integralAdelicLattice₂ hs
theorem one_tmul_mem_integralAdelicLattice_iff (b : 𝔅) : (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b ∈ Om E 𝔅 ↔ ∀ i, IsIntegral ℤ ((Module.finBasis E 𝔅).repr b i) :=
  forall_congr' fun i => by rw [← DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff, Sf.repr_one_tmul]
theorem dense_R : DenseRange fun b : 𝔅 => (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b := by
  let e := Module.finBasis E 𝔅
  let φ := Sf.co E 𝔅
  refine (φ.symm.surjective.denseRange.comp (DenseRange.piMap fun _ => AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := E))
    φ.symm.continuous).mono ?_
  rintro _ ⟨c, rfl⟩
  refine ⟨e.equivFun.symm c, φ.injective ?_⟩
  rw [Function.comp, φ.apply_symm_apply]
  ext i : 1
  rw [Sf.co_apply, Sf.repr_one_tmul, ← e.equivFun_apply, LinearEquiv.apply_symm_apply]
  rfl
theorem fg_of_nsmul_mem_integralAdelicLattice₂ [Nontrivial 𝔅] (M : ℕ) (hM : 0 < M) (L : Submodule ℤ 𝔅) (h : ∀ b ∈ L, M • (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b ∈ Om E 𝔅) :
    L.FG := by
  have : CharZero 𝔅 := (RingHom.charZero_iff (algebraMap E 𝔅).injective).1 inferInstance
  let e := Module.finBasis E 𝔅
  let f : L →ₗ[ℤ] (Fin (Module.finrank E 𝔅) → 𝓞 E) := AddMonoidHom.toIntLinearMap
    { toFun := fun b i => ⟨e.repr (M • b.1) i, by
        have := h b b.2
        rw [← TensorProduct.tmul_smul, one_tmul_mem_integralAdelicLattice_iff] at this
        exact this i⟩
      map_zero' := funext fun i => Subtype.ext (by change e.repr (M • 0) i = 0; simp)
      map_add' := fun a b => funext fun i => Subtype.ext (by
        change e.repr (M • (a.1 + b.1)) i = e.repr (M • a.1) i + e.repr (M • b.1) i
        simp) }
  refine Module.Finite.iff_fg.1 (Module.Finite.of_injective f fun a b hab => Subtype.ext ?_)
  have m0 : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have inj : Function.Injective fun x : 𝔅 => M • x := fun a b h => by
    have h' : (M : E) • a = (M : E) • b := by simpa [Nat.cast_smul_eq_nsmul] using h
    exact smul_right_injective _ m0 h'
  exact inj (e.ext_elem fun i => congrArg Subtype.val (congrFun hab i))
def AdelicUnitLattice (u : FiniteAdelicUnits₃ E 𝔅) : Submodule ℤ 𝔅 := AddSubgroup.toIntSubmodule
  { carrier := {x | u.1 * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] x ∈ Om E 𝔅}
    zero_mem' := by simp
    add_mem' := fun {x y} hx hy => by simpa [TensorProduct.tmul_add, mul_add] using add_mem hx hy
    neg_mem' := fun {x} hx => by simpa [TensorProduct.tmul_neg] using hx }
theorem mem_adelicTranslateLattice {u : FiniteAdelicUnits₃ E 𝔅} {x} : x ∈ AdelicUnitLattice u ↔ u.1 * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] x ∈ Om E 𝔅 := Iff.rfl
theorem Lg_finitelyGenerated [Nontrivial 𝔅] (u : FiniteAdelicUnits₃ E 𝔅) : (AdelicUnitLattice u).FG := by
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_integralAdelicLattice_of_isCompact₂ (isCompact_integralAdelicLattice₂ (E := E) (𝔅 := 𝔅) |>.image (continuous_const_mul (u⁻¹).1))
  exact fg_of_nsmul_mem_integralAdelicLattice₂ M hM _ fun x hx => hM' _ ⟨_, hx, by simp⟩
theorem exists_nsmul_mem_Lg (u : FiniteAdelicUnits₃ E 𝔅) (y : 𝔅) : ∃ M : ℕ, 0 < M ∧ M • y ∈ AdelicUnitLattice u := by
  obtain ⟨M, a, a'⟩ := exists_nsmul_mem_integralAdelicLattice₂ (u.1 * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] y)
  exact ⟨M, a, by rwa [mem_adelicTranslateLattice, TensorProduct.tmul_smul, mul_smul_comm]⟩
def lh : FiniteAdelicAlgebra E 𝔅 →ₗ[AutomorphicRepresentationsGL.FiniteAdeles₄ E] AutomorphicRepresentationsGL.FiniteAdeles₄ E :=
  ∑ k, algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (tl E 𝔅 (Module.finBasis E 𝔅 k)) • (bB E 𝔅).coord k
theorem lh_one_tmul_eq_algebraMap_tl (x : 𝔅) : lh ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] x) = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (tl E 𝔅 x) := by
  conv_rhs => rw [← (Module.finBasis E 𝔅).sum_repr x]
  simp only [lh, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply, Sf.repr_one_tmul, smul_eq_mul,
    map_sum, map_smul, map_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
theorem continuous_adelicTrace : Continuous (lh : FiniteAdelicAlgebra E 𝔅 → AutomorphicRepresentationsGL.FiniteAdeles₄ E) := IsModuleTopology.continuous_of_linearMap lh
theorem ex_dual (A : Arc (E := E) 𝔅 N) : ∃ f : Fin (Module.finrank E 𝔅) → 𝔅, ∀ (p : FiniteAdelicAlgebra E 𝔅) i,
    lh (p * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] f i) = (bB E 𝔅).repr p i := by
  let e := Module.finBasis E 𝔅
  let φ : 𝔅 →ₗ[E] Module.Dual E 𝔅 := (LinearMap.mul E 𝔅).flip.compr₂ (tl E 𝔅)
  have hi : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun y hy =>
    eq_zero_of_forall_tl_mul_eq_zero A y fun x => by
      rw [algebraTrace_mul_comm₂]
      exact congr($hy x)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hi
  choose f hf using fun i => hs (e.coord i)
  refine ⟨f, fun p i => ?_⟩
  have : ∀ x, tl E 𝔅 (x * f i) = e.repr x i := fun x => congr($(hf i) x)
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [add_mul, h, h']
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, show a ⊗ₜ[E] (b * f i) = a • (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] (b * f i) by
      simp [TensorProduct.smul_tmul'], map_smul, lh_one_tmul_eq_algebraMap_tl, this, Module.Basis.baseChange_repr_tmul]
    simp [Algebra.smul_def, mul_comm]
    rfl
theorem isClosed_integralAdeles₂ : IsClosed (DefiniteUnitaryGroup.finiteIntegralAdeles E : Set (AutomorphyLiftingStatement.Ad E)) :=
  (DefiniteUnitaryGroup.finiteIntegralAdeles E).toAddSubgroup.isClosed_of_isOpen DefiniteUnitaryGroup.isOpen_finiteIntegralAdeles
theorem star_one_tmul (y : 𝔅) : star ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] y) = (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] star y := by simp
variable [Algebra ℚ 𝔅] [IsScalarTower ℚ E 𝔅]
theorem adelicTranslateLattice_dual (A : Arc (E := E) 𝔅 N) : ∃ D : ℕ, 0 < D ∧ ∀ (u : FiniteAdelicUnits₃ E 𝔅), star u * u = 1 → ∀ y : 𝔅,
    (∀ x ∈ AdelicUnitLattice u, ∃ k : ℤ, bt E 𝔅 y x = k) → D • y ∈ AdelicUnitLattice u := by
  obtain ⟨D₀, p₀, h₀⟩ := DefiniteUnitaryGroup.tr_dual E
  obtain ⟨f, hf⟩ := ex_dual A
  obtain ⟨D₁, p₁, h₁⟩ := exists_nsmul_mem_integralAdelicLattice_of_isCompact₂ (E := E) (𝔅 := 𝔅) (Set.finite_range fun i => (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] f i).isCompact
  obtain ⟨D₂, p₂, h₂⟩ := exists_nsmul_mem_integralAdelicLattice_of_isCompact₂ (E := E) (𝔅 := 𝔅) (isCompact_integralAdelicLattice₂.image continuous_star)
  refine ⟨D₂ * (D₀ * D₁), by positivity, fun u hu y h => ?_⟩
  have hv : (star u).1 = (u⁻¹).1 := by
    rw [eq_inv_of_mul_eq_one_left hu]
  let p : FiniteAdelicAlgebra E 𝔅 := (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] star y
  have s1 : ∀ x ∈ AdelicUnitLattice u, D₀ • lh (p * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] x) ∈ DefiniteUnitaryGroup.finiteIntegralAdeles E := fun x hx => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, lh_one_tmul_eq_algebraMap_tl, ← map_nsmul]
    refine (DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff _).2 (h₀ _ fun a ha => ?_)
    obtain ⟨k, hk⟩ := h (a • x) (by
      rw [mem_adelicTranslateLattice, TensorProduct.tmul_smul, mul_smul_comm, ← algebraMap_smul (AutomorphicRepresentationsGL.FiniteAdeles₄ E)]
      exact smul_mem_integralAdelicLattice₂ ((DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff a).2 ha) hx)
    refine ⟨k, ?_⟩
    rw [← hk, traceForm_star_apply, mul_smul_comm, map_smul, smul_eq_mul]
  have c : Continuous fun z : FiniteAdelicAlgebra E 𝔅 => D₀ • lh (p * z) :=
    (continuous_nsmul D₀).comp (continuous_adelicTrace.comp (continuous_const_mul _))
  have s2 : ∀ z : FiniteAdelicAlgebra E 𝔅, u.1 * z ∈ Om E 𝔅 → D₀ • lh (p * z) ∈ DefiniteUnitaryGroup.finiteIntegralAdeles E := fun z hz => by
    have hd : z ∈ closure (((fun z => u.1 * z) ⁻¹' (Om E 𝔅 : Set (FiniteAdelicAlgebra E 𝔅))) ∩ Set.range fun b : 𝔅 => (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b) :=
      Dense.open_subset_closure_inter (dense_R (E := E) (𝔅 := 𝔅)) (isOpen_integralAdelicLattice₂.preimage (continuous_const_mul u.1)) hz
    have cl : IsClosed ((fun z : FiniteAdelicAlgebra E 𝔅 => D₀ • lh (p * z)) ⁻¹' (DefiniteUnitaryGroup.finiteIntegralAdeles E : Set (AutomorphyLiftingStatement.Ad E))) := isClosed_integralAdeles₂.preimage c
    have sub : closure (((fun z => u.1 * z) ⁻¹' (Om E 𝔅 : Set (FiniteAdelicAlgebra E 𝔅))) ∩ Set.range fun b : 𝔅 => (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b) ⊆
        (fun z : FiniteAdelicAlgebra E 𝔅 => D₀ • lh (p * z)) ⁻¹' (DefiniteUnitaryGroup.finiteIntegralAdeles E : Set (AutomorphyLiftingStatement.Ad E)) := closure_minimal (by
      rintro _ ⟨hx, x, rfl⟩
      exact s1 x hx) cl
    exact sub hd
  have s3 : (D₀ * D₁) • (p * (u⁻¹).1) ∈ Om E 𝔅 := fun i => by
    have := s2 ((u⁻¹).1 * D₁ • (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] f i) (by
      have := h₁ _ ⟨i, rfl⟩
      rw [← mul_assoc]
      simpa using this)
    rw [← mul_assoc, mul_smul_comm, map_nsmul, hf, ← mul_smul] at this
    rw [map_nsmul, Finsupp.smul_apply]
    exact this
  have := h₂ _ ⟨_, s3, rfl⟩
  have hu' : star ((u⁻¹).1) = u.1 := by
    have e : u⁻¹ = star u := (eq_inv_of_mul_eq_one_left hu).symm
    rw [e]
    simp
  have e : D₂ • star ((D₀ * D₁) • (p * (u⁻¹).1)) = u.1 * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] ((D₂ * (D₀ * D₁)) • y) := by
    rw [star_nsmul, star_mul, hu', star_one_tmul, star_star, TensorProduct.tmul_smul, mul_smul_comm]
    simp only [mul_smul]
  rw [mem_adelicTranslateLattice, ← e]
  exact this
end UnitaryBaseChange.CocompactLatticeForms
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeForms
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
  (A : Arc (E := E) 𝔅 N)
variable (E 𝔅) in
def StarLatticeProduct : Set (FiniteAdelicAlgebra E 𝔅) := (fun p : FiniteAdelicAlgebra E 𝔅 × FiniteAdelicAlgebra E 𝔅 => star p.1 * p.2) '' ((Om E 𝔅 : Set (FiniteAdelicAlgebra E 𝔅)) ×ˢ (Om E 𝔅 : Set (FiniteAdelicAlgebra E 𝔅)))
theorem isCompact_Qg₂ : IsCompact (StarLatticeProduct E 𝔅) := (isCompact_integralAdelicLattice₂.prod isCompact_integralAdelicLattice₂).image (by fun_prop)
theorem gram_mem {u : FiniteAdelicUnits₃ E 𝔅} (hu : star u * u = 1) {x y : 𝔅} (hx : x ∈ AdelicUnitLattice u) (hy : y ∈ AdelicUnitLattice u) :
    (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] (star x * y) ∈ StarLatticeProduct E 𝔅 := by
  refine ⟨(_, _), ⟨hx, hy⟩, ?_⟩
  have h' : star u.1 * u.1 = 1 := congrArg Units.val hu
  show star (u.1 * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] x) * (u.1 * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] y) = _
  rw [star_mul, mul_assoc, ← mul_assoc (star u.1), h', one_mul, star_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
variable [Algebra ℚ 𝔅] [IsScalarTower ℚ E 𝔅] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (b : Module.Basis ι ℚ 𝔅) (hs : ∀ i a, A.sg i a = 1) (hN : 0 < N)
include hs hN
theorem no_short_lattice_vector : ∃ c : ℝ, 0 < c ∧ ∀ u : FiniteAdelicUnits₃ E 𝔅, star u * u = 1 → ∀ x ∈ AdelicUnitLattice u, (∀ j, |(b.repr x j : ℝ)| < c) → x = 0 := by
  have := A.simple
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i₀, -⟩ := A.bij.2 (Classical.arbitrary (InfinitePlace E))
  obtain ⟨W, W0, hW⟩ := psi_bd A b
  have hY := Sf.fin_disc hN A (StarLatticeProduct E 𝔅) 1 isCompact_Qg₂
  set Y := {b : 𝔅 | (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b ∈ StarLatticeProduct E 𝔅 ∧ ∀ i a a', ‖A.ψ i b a a'‖ ≤ 1}
  let ν : 𝔅 → ℝ := fun z => ∑ a, ∑ a', ‖A.ψ i₀ z a a'‖
  have ν0 : ∀ z, z ≠ 0 → 0 < ν z := fun z hz => by
    have : A.ψ i₀ z ≠ 0 := fun e => hz ((A.ψ i₀).injective (by rw [e, map_zero]))
    obtain ⟨a, a', h⟩ : ∃ a a', A.ψ i₀ z a a' ≠ 0 := by
      by_contra n
      push Not at n
      exact this (Matrix.ext n)
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨a, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun _ _ => by positivity) ⟨a', Finset.mem_univ _, norm_pos_iff.2 h⟩
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Y, ν z < δ → z = 0 := by
    let F := hY.toFinset.filter (· ≠ 0)
    by_cases hF : F.Nonempty
    · obtain ⟨z₀, h₀, hm⟩ := Finset.exists_min_image F ν hF
      refine ⟨ν z₀, ν0 _ (Finset.mem_filter.1 h₀).2, fun z hz lt => ?_⟩
      by_contra n
      exact absurd (hm z (Finset.mem_filter.2 ⟨by simpa using hz, n⟩)) (not_le.2 lt)
    · refine ⟨1, one_pos, fun z hz _ => ?_⟩
      by_contra n
      exact hF ⟨z, Finset.mem_filter.2 ⟨by simpa using hz, n⟩⟩
  set P0 : ℝ := N * W * W with hP0
  have P00 : 0 ≤ P0 := by positivity
  set K : ℝ := ((N : ℝ) * N + 1) * P0 + 1 with hK
  have K0 : 0 < K := by positivity
  set c : ℝ := min 1 (min δ 1 / K) with hc
  have c0 : 0 < c := lt_min one_pos (div_pos (lt_min δ0 one_pos) K0)
  have c1 : c ≤ 1 := min_le_left _ _
  have cK : c * c * K ≤ min δ 1 := by
    have h1 : c ≤ min δ 1 / K := min_le_right _ _
    have h2 : c * K ≤ min δ 1 := (le_div_iff₀ K0).1 h1
    nlinarith [mul_pos c0 K0]
  refine ⟨c, c0, fun u hu x hx hc' => ?_⟩
  have bx : ∀ i a a', ‖A.ψ i x a a'‖ ≤ c * W := fun i a a' => hW x i a a' c c0.le fun j => (hc' j).le
  have bg : ∀ i a a', ‖A.ψ i (star x * x) a a'‖ ≤ c * c * P0 := fun i a a' => by
    refine (gram_bd A hs (bx i) (bx i) a a').trans (le_of_eq ?_)
    rw [hP0]; ring
  have le1 : c * c * P0 ≤ 1 := by
    have : c * c * P0 ≤ c * c * K := by
      gcongr
      rw [hK]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) N)]
    exact this.trans (cK.trans (min_le_right _ _))
  have mY : star x * x ∈ Y := ⟨gram_mem hu hx hx, fun i a a' => (bg i a a').trans le1⟩
  have lt : ν (star x * x) < δ := by
    have h1 : ν (star x * x) ≤ (N : ℝ) * N * (c * c * P0) := by
      calc ν (star x * x) ≤ ∑ a : Fin N, ∑ a' : Fin N, c * c * P0 :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => bg _ a a'
        _ = _ := by simp; ring
    have h2 : (N : ℝ) * N * (c * c * P0) < c * c * K := by
      have : 0 < c * c := by positivity
      rw [hK]
      nlinarith [mul_nonneg this.le P00]
    exact h1.trans_lt (h2.trans_le (cK.trans (min_le_left _ _)))
  exact pos_of A hs hN _ (hδ _ mY lt)
theorem exists_bounded_lattice_point_dual_ne_zero [Nontrivial 𝔅] : ∃ r : ℝ, ∀ u : FiniteAdelicUnits₃ E 𝔅, star u * u = 1 → ∀ l : Module.Dual ℚ 𝔅, l ≠ 0 →
    ∃ x ∈ AdelicUnitLattice u, l x ≠ 0 ∧ ∀ j, |(b.repr x j : ℝ)| < r := by
  obtain ⟨c, c0, hc⟩ := no_short_lattice_vector A b hs hN
  obtain ⟨D, D0, hD⟩ := adelicTranslateLattice_dual (E := E) (𝔅 := 𝔅) A
  obtain ⟨r, hr⟩ := exists_short_vector_off_hyperplane b (bt E 𝔅) (bt_nondegenerate A) D c c0
  exact ⟨r, fun u hu => hr (AdelicUnitLattice u) (Lg_finitelyGenerated u) (exists_nsmul_mem_Lg u) (hD u hu) D0 (hc u hu)⟩
theorem bas [Nontrivial 𝔅] : ∃ r : ℝ, ∀ u : FiniteAdelicUnits₃ E 𝔅, star u * u = 1 → ∃ t : Module.Basis ι ℚ 𝔅, ∀ i, t i ∈ AdelicUnitLattice u ∧
    ∀ j, |(b.repr (t i) j : ℝ)| < r := by
  obtain ⟨r, hr⟩ := exists_bounded_lattice_point_dual_ne_zero A b hs hN
  refine ⟨r, fun u hu => ?_⟩
  let S : Set 𝔅 := {x | x ∈ AdelicUnitLattice u ∧ ∀ j, |(b.repr x j : ℝ)| < r}
  have top : Submodule.span ℚ S = ⊤ := by
    by_contra n
    obtain ⟨l, l0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    obtain ⟨x, hx, hlx, hb⟩ := hr u hu l l0
    exact hlx (hl (Submodule.subset_span ⟨hx, hb⟩))
  obtain ⟨B, hB, hsp, hli⟩ := exists_linearIndependent ℚ S
  let t₀ : Module.Basis B ℚ 𝔅 := Module.Basis.mk hli (by
    rw [Subtype.range_coe, hsp, top])
  let t := t₀.reindex (t₀.indexEquiv b)
  refine ⟨t, fun i => ?_⟩
  have : t i ∈ B := by
    simp only [t, Module.Basis.reindex_apply, t₀, Module.Basis.mk_apply]
    exact Subtype.prop _
  exact hB this
end UnitaryBaseChange.CocompactLatticeForms
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeForms
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
  (A : Arc (E := E) 𝔅 N)
instance locallyCompactGroup_finAdelicUnitary : SimpleTraceFormula.LG (FiniteAdelicUnitaryGroup₃ E 𝔅) := Sf.locallyCompactGroup_finiteAdelicUnitaryGroup
theorem rationalUnitary_val (γ : UnitarySubgroupOfUnits 𝔅) : ((rationalUnitaryInclusion (E := E) γ : FiniteAdelicUnitaryGroup₃ E 𝔅).1.1 : FiniteAdelicAlgebra E 𝔅) = (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] γ.1.val := rfl
theorem rationalUnitary_inv_val (γ : UnitarySubgroupOfUnits 𝔅) : (((rationalUnitaryInclusion (E := E) γ)⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1.1 : FiniteAdelicAlgebra E 𝔅) = (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] (γ⁻¹).1.val := by
  rw [← map_inv]; rfl
theorem cpt_of {QQ : Set (FiniteAdelicAlgebra E 𝔅)} (h : IsCompact QQ) :
    IsCompact {g : FiniteAdelicUnitaryGroup₃ E 𝔅 | Units.embedProduct _ g.1 ∈ (fun x : FiniteAdelicAlgebra E 𝔅 => (star x, MulOpposite.op x)) '' QQ} := by
  have C₁ : IsCompact ((fun x : FiniteAdelicAlgebra E 𝔅 => (star x, MulOpposite.op x)) '' QQ) :=
    h.image (continuous_star.prodMk MulOpposite.continuous_op)
  have H := Units.isClosedEmbedding_embedProduct.isCompact_preimage C₁
  exact (Sf.isClosed_unitarySubgroupOfUnits (E := E) (𝔅 := 𝔅)).isClosedEmbedding_subtypeVal.isCompact_preimage H
variable [Algebra ℚ 𝔅] [IsScalarTower ℚ E 𝔅] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (b : Module.Basis ι ℚ 𝔅) (hs : ∀ i a, A.sg i a = 1) (hN : 0 < N)
include hs hN b
theorem exists_compact_cover_rational : ∃ Q : Set (FiniteAdelicUnitaryGroup₃ E 𝔅), IsCompact Q ∧ ∀ g, ∃ γ : UnitarySubgroupOfUnits 𝔅, ∃ q ∈ Q, g = rationalUnitaryInclusion γ * q := by
  have := A.simple
  have : Nontrivial 𝔅 := inferInstance
  obtain ⟨r, hr⟩ := bas A b hs hN
  obtain ⟨W, W0, hW⟩ := psi_bd A b
  have ug : ∀ g : FiniteAdelicUnitaryGroup₃ E 𝔅, star (g⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1 * (g⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1 = 1 := fun g => (g⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).2
  choose t ht using fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => hr _ (ug g)
  set r' := |r| with hr'
  set C : ℝ := N * ((r' * W) * (r' * W)) with hC
  have hY := Sf.fin_disc hN A (StarLatticeProduct E 𝔅) C isCompact_Qg₂
  set Y := {b : 𝔅 | (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b ∈ StarLatticeProduct E 𝔅 ∧ ∀ i a a', ‖A.ψ i b a a'‖ ≤ C}
  let gram : FiniteAdelicUnitaryGroup₃ E 𝔅 → ι → ι → 𝔅 := fun g i k => star (t g i) * t g k
  have bx : ∀ g i i' a a', ‖A.ψ i' (t g i) a a'‖ ≤ r' * W := fun g i i' a a' =>
    hW _ i' a a' r' (abs_nonneg _) fun j => ((ht g i).2 j).le.trans (le_abs_self _)
  have mg : ∀ g i k, gram g i k ∈ Y := fun g i k =>
    ⟨gram_mem (ug g) (ht g i).1 (ht g k).1, fun i' a a' => gram_bd A hs (bx g i i') (bx g k i') a a'⟩
  have fG : (Set.range gram).Finite := (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => hY).subset (by
    rintro _ ⟨g, rfl⟩ i k
    exact mg g i k)
  obtain ⟨R, hR⟩ : ∃ R : Finset (FiniteAdelicUnitaryGroup₃ E 𝔅), ∀ g, ∃ g₀ ∈ R, gram g₀ = gram g := by
    have := fG.to_subtype
    have := Fintype.ofFinite (Set.range gram)
    let sec : Set.range gram → FiniteAdelicUnitaryGroup₃ E 𝔅 := fun G => G.2.choose
    refine ⟨Finset.univ.image sec, fun g => ⟨sec ⟨_, g, rfl⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
    exact Exists.choose_spec (p := fun x => gram x = gram g) ⟨g, rfl⟩
  let co : FiniteAdelicUnitaryGroup₃ E 𝔅 → ι → FiniteAdelicAlgebra E 𝔅 := fun g₀ i => (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] ((t g₀).repr 1 i • (1 : 𝔅))
  let QR : FiniteAdelicUnitaryGroup₃ E 𝔅 → Set (FiniteAdelicAlgebra E 𝔅) := fun g₀ =>
    (fun p : ι → FiniteAdelicAlgebra E 𝔅 => ∑ i, p i * co g₀ i) '' Set.pi Set.univ fun _ => (Om E 𝔅 : Set (FiniteAdelicAlgebra E 𝔅))
  let QQ : Set (FiniteAdelicAlgebra E 𝔅) := ⋃ g₀ ∈ (R : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)), QR g₀
  have cQ : IsCompact QQ := R.finite_toSet.isCompact_biUnion fun g₀ _ =>
    (isCompact_univ_pi fun _ => isCompact_integralAdelicLattice₂).image (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
  refine ⟨_, cpt_of cQ, fun g => ?_⟩
  obtain ⟨g₀, hg₀, e⟩ := hR g
  obtain ⟨γ, hγ⟩ := exU (pos_of A hs hN) (t g) (t g₀) fun i k => (congrFun (congrFun e i) k).symm
  set h : FiniteAdelicUnitaryGroup₃ E 𝔅 := rationalUnitaryInclusion γ * g with hh
  refine ⟨γ⁻¹, h, ?_, by rw [hh, map_inv]; group⟩
  set x : FiniteAdelicAlgebra E 𝔅 := (h⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1.1 with hx
  have xe : x = (g⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1.1 * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] (γ⁻¹).1.val := by
    rw [hx, hh, mul_inv_rev, ← rationalUnitary_inv_val]
    rfl
  have pm : ∀ i, x * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] t g₀ i = (g⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1.1 * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] t g i := fun i => by
    have k : (γ⁻¹).1.val * t g₀ i = t g i := by
      rw [hγ, ← mul_assoc, ← Units.val_mul]
      simp
    rw [xe, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, k]
  have xq : x ∈ QQ := Set.mem_biUnion (Finset.mem_coe.2 hg₀) ⟨fun i => x * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] t g₀ i, fun i _ => ?_, ?_⟩
  · have hi : star x = h.1.1 := by
      have e1 : (h⁻¹ : FiniteAdelicUnitaryGroup₃ E 𝔅).1 = star h.1 := (eq_inv_of_mul_eq_one_left h.2).symm ▸ rfl
      rw [hx, e1]
      simp
    exact ⟨x, xq, show (star x, MulOpposite.op x) = (h.1.1, MulOpposite.op x) by rw [hi]⟩
  · show x * _ ∈ _
    rw [pm]
    exact (ht g i).1
  · have one : ∑ i, t g₀ i * ((t g₀).repr 1 i • (1 : 𝔅)) = 1 := by
      conv_rhs => rw [← (t g₀).sum_repr 1]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, mul_one]
    show ∑ i, x * (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] t g₀ i * co g₀ i = x
    simp only [co, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Finset.mul_sum, ← TensorProduct.tmul_sum, one]
    exact mul_one x
theorem lat₀ : Lat (rationalUnitaryInclusion (E := E) (𝔅 := 𝔅)) := by
  refine ⟨fun a b e => Subtype.ext (Sf.rat_inj (congrArg Subtype.val e)), fun Q hQ => ?_, exists_compact_cover_rational A b hs hN⟩
  have cv : Continuous fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => (g.1.1 : FiniteAdelicAlgebra E 𝔅) := Units.continuous_val.comp continuous_subtype_val
  refine Set.Finite.of_finite_image (f := fun γ : UnitarySubgroupOfUnits 𝔅 => γ.1.val)
    ((Sf.fin_disc hN A _ 1 (hQ.image cv)).subset ?_) fun a _ b _ e => Subtype.ext (Units.ext e)
  rintro _ ⟨γ, hγ, rfl⟩
  refine ⟨⟨_, hγ, rfl⟩, fun i p p' => ?_⟩
  have hu : A.ψ i γ.1.val ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    have : star γ.1.val * γ.1.val = 1 := congrArg Units.val γ.2
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← psi_star A hs, ← map_mul, this, map_one]
  exact entry_norm_bound_of_unitary hu p p'
end UnitaryBaseChange.CocompactLatticeForms
end
end
