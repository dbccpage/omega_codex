import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.MajorArcs.LastColumn
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHaarMeasure

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.Steinberg (AdicGeneralLinear cv)
open GeneralLinearForms.Steinberg.Base
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl IsTrivialOffPlaces)
open GeneralLinearForms.Arcs (Bump)
namespace Major
variable {n r : ℕ}

scoped instance measQ : MeasurableSpace (GL (Fin n) ℚ) := ⊤
scoped instance discQ : DiscreteMeasurableSpace (GL (Fin n) ℚ) := ⟨fun _ => trivial⟩
scoped instance countQ : Countable (GL (Fin n) ℚ) :=
  have : Countable (Matrix (Fin n) (Fin n) ℚ) := (inferInstance : Countable (Fin n → Fin n → ℚ))
  Units.val_injective.countable

theorem mul_zero_col {R : Type} [CommRing R] (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) R) {l : Fin (r + 1)} (h : ∀ a, B a l = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) a 0) (a : Fin (r + 1)) :
    (A * B) a l = A a 0 := by
  simp only [mul_apply, h]
  rw [← mul_apply, mul_one]

theorem fourierCoeff_eq_integral_compact_family (c : ℚ) (j : ℕ) : ∃ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (u : X → G ℚ (r + 1)) (χ : X → ℂ), IsProbabilityMeasure ν ∧ Measurable u ∧ Measurable χ ∧
    (∀ x, ‖χ x‖ ≤ 1 ∧ lnd (u x) = 0 ∧ ∀ a, (u x).val a 0 = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (Ad ℚ)) a 0) ∧ (∃ C, IsCompact C ∧ ∀ᵐ x ∂ν, u x ∈ C) ∧
    ∀ φ : Fn (r + 1), Continuous φ → ∀ g, coF c φ j g = ∫ x, χ x * φ (u x * g) ∂ν := by
  obtain ⟨-, abs, cont, -⟩ := adelic_analysis_additive_character ℚ
  induction j with
  | zero =>
    exact ⟨Unit, inferInstance, .dirac (), fun _ => 1, fun _ => 1, inferInstance, measurable_const, measurable_const,
      fun _ => ⟨norm_one.le, (congrArg lnd (map_one rat).symm).trans (logNormDet_rational₅ 1), fun _ => rfl⟩, ⟨{1}, isCompact_singleton, .of_forall fun _ => rfl⟩, fun φ _ g => by simp [coF]⟩
  | succ j ih =>
    obtain ⟨X, _, ν, u, χ, hν, mu, mχ, hu, ⟨C, hC, hae⟩, h⟩ := ih
    generalize hl : r + 1 - 1 - j = l
    have := (adelicAnalysis_average_holds ℚ (Fin l)).prob
    have cc : Continuous (RankinSelbergDefinitions.col l : (Fin l → Ad ℚ) → G ℚ (r + 1)) := cont_col l
    have cl : Continuous (lastEntry : (Fin l → Ad ℚ) → Ad ℚ) := continuous_finsetSum _ fun a _ => by split_ifs <;> fun_prop
    have cψ : Continuous fun x : Fin l → Ad ℚ => conj (psi (algebraMap ℚ _ c * lastEntry x)) := Complex.continuous_conj.comp (cont.comp (continuous_const.mul cl))
    obtain ⟨R, hR⟩ := (adelic_analysis_strong_approximation ℚ).2.2.1
    have hD : MeasurableSet (Set.univ.pi fun _ : Fin l => D0 ℚ) := .univ_pi fun _ => (adelic_analysis_strong_approximation ℚ).2.1
    have hK : IsCompact (C * RankinSelbergDefinitions.col l '' Set.univ.pi fun _ : Fin l => box R) := hC.mul ((isCompact_univ_pi fun _ => adelic_analysis_box_statement ℚ R).image cc)
    have ae : ∀ᵐ p ∂((muP ℚ (Fin l)).restrict (Set.univ.pi fun _ => D0 ℚ)).prod ν, u p.2 * RankinSelbergDefinitions.col l p.1 ∈ C * RankinSelbergDefinitions.col l '' Set.univ.pi fun _ : Fin l => box R := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hD), Measure.quasiMeasurePreserving_snd.ae hae] with p a b
      exact ⟨_, b, _, ⟨_, fun i hi => hR (a i hi), rfl⟩, rfl⟩
    have m1 : Measurable fun p : (Fin l → Ad ℚ) × X => u p.2 * RankinSelbergDefinitions.col l p.1 := (mu.comp measurable_snd).mul (cc.measurable.comp measurable_fst)
    have m2 : Measurable fun p : (Fin l → Ad ℚ) × X => χ p.2 * conj (psi (algebraMap ℚ _ c * lastEntry p.1)) := (mχ.comp measurable_snd).mul (cψ.measurable.comp measurable_fst)
    have l1 (p : (Fin l → Ad ℚ) × X) : ‖χ p.2 * conj (psi (algebraMap ℚ _ c * lastEntry p.1))‖ ≤ 1 := by rw [norm_mul, Complex.norm_conj, abs, mul_one]; exact (hu _).1
    refine ⟨_, _, _, _, _, inferInstance, m1, m2, fun p => ⟨l1 p, by rw [logNormDet_mul₈, (hu _).2.1, logNormDet_column, add_zero], fun a => ?_⟩, ⟨_, hK, ae⟩, fun φ hφ g => ?_⟩
    · exact (mul_zero_col _ _ (uni_zero _) a).trans ((hu _).2.2 a)
    · obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun y => φ (y * g)) (hφ.comp (continuous_mul_const g)).continuousOn
      rw [integral_prod _ (.of_bound (m2.fun_mul (hφ.measurable.fun_comp (m1.mul_const g))).aestronglyMeasurable B (ae.mono fun p hp => by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (l1 p)).trans (hB _ hp)))]
      rw [coF, hl]
      simp only [RankinSelbergDefinitions.step, avg, h φ hφ, ← integral_mul_const, mul_assoc]
      simp only [mul_comm (φ _)]

abbrev PoincareSeriesData₂ (r : ℕ) : Type 1 := Ser (G ℚ (r + 1)) (GL (Fin (r + 1)) ℚ)
def fc (γ : GL (Fin (r + 1)) ℚ) : Fin (r + 1) → ℚ := fun i => (γ⁻¹).val i 0
theorem inverseColumn_mul (γ δ : GL (Fin (r + 1)) ℚ) : fc (γ * δ) = (δ⁻¹).val *ᵥ fc γ := by
  funext i
  rw [fc, _root_.mul_inv_rev, Units.val_mul]
  rfl
structure Good (D : PoincareSeriesData₂ r) : Prop where
  ι : D.ι = rat
  fi : ∀ F, IsContinuousCompactSupport₆ F → D.HasFiniteSeriesBound F ∧ poincareSeries₃ F = D.part Set.univ F
  lc : ∀ y, ∃ z : (Ad ℚ)ˣ, lc (D.j y) = z.val • ra (fc y.2.1) ∧ lnd (D.j y) = -((r + 1) * ln z)

theorem good (Hp : PoincareSeriesProperty) (hr : 1 ≤ r) : ∃ D : PoincareSeriesData₂ r, Good D := by
  obtain ⟨X, _, ν, u, χ, hν, mu, mχ, hu, ⟨C, hC, hae⟩, h⟩ := fourierCoeff_eq_integral_compact_family (r := r) (-1) (r + 1 - 1 - 0)
  obtain ⟨κ, -, H⟩ := Hp r hr
  let D : PoincareSeriesData₂ r := ⟨X, ν, fun x => (u x * cyc r)⁻¹, χ, rat, fun t => blockScalarDiagonal (r + 1) (zr ℚ t), (mu.mul_const _).inv, mχ, (continuous_scalarMatrix₃.comp (adelic_analysis_logarithm_statement ℚ).zr'.1).measurable,
    fun x => (hu x).1, fun _ => scalarMatrix_commute₃ _⟩
  refine ⟨D, rfl, fun F hF => ?_, fun y => ⟨(zr ℚ y.2.2)⁻¹, ?_, ?_⟩⟩
  · obtain ⟨-, c, b, -⟩ := H F hF
    obtain ⟨L, hL⟩ := b _ (hC.image (continuous_mul_const (cyc r)))
    have fi : D.HasFiniteSeriesBound F := ⟨_, D.le_of hF.1 ENNReal.ofReal_ne_top (hae.mono fun x hx => hL _ ⟨_, hx, rfl⟩)⟩
    exact ⟨fi, funext fun g => (h _ (c.comp (Continuous.prodMk_left g)) _).trans (D.part_univ hF.1 fi g).symm⟩
  · show Major.lc ((u y.1 * cyc r)⁻¹ * rat y.2.1 * blockScalarDiagonal (r + 1) (zr ℚ y.2.2)) = _
    have e : (blockScalarDiagonal (r + 1) (zr ℚ y.2.2) : G ℚ (r + 1))⁻¹.val = ((zr ℚ y.2.2)⁻¹).val • 1 := scalarMatrix_val₃ _
    rw [lc_mul, e, smul_mulVec, one_mulVec]
    congr 1
    funext i
    rw [Major.lc, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, mul_zero_col _ _ fun a => (mul_zero_col _ _ cyc_last a).trans ((hu _).2.2 a)]
    rfl
  · show lnd ((u y.1 * cyc r)⁻¹ * rat y.2.1 * blockScalarDiagonal (r + 1) (zr ℚ y.2.2)) = _
    rw [logNormDet_mul₈, logNormDet_mul₈, logNormDet_inv₃, logNormDet_mul₈, (hu _).2.1, lnd_cyc_eq_zero, logNormDet_rational₅, logNormDet_scalar₄, logNorm_idele_inv₂]
    push_cast
    ring

def sQ (r : ℕ) : Set (GL (Fin (r + 1)) ℚ) := {γ | ∃ a : ℚˣ, fc γ = Pi.single (Fin.last r) a.val}
theorem sQ_up (h : GL (Fin r) ℚ) {γ : GL (Fin (r + 1)) ℚ} (hγ : γ ∈ sQ r) : γ * up r.le_succ h ∈ sQ r :=
  hγ.imp fun a e => by rw [inverseColumn_mul, e, ← map_inv, up_single]
theorem sQ_col {γ : GL (Fin (r + 1)) ℚ} {ξ : Fin r → ℚ} :
    γ * (RankinSelbergDefinitions.col r ξ)⁻¹ ∈ sQ r ↔ fc γ (Fin.last r) ≠ 0 ∧ ξ = fun i => -fc γ i.castSucc / fc γ (Fin.last r) := by
  simp only [sQ, Set.mem_ofPred_eq, inverseColumn_mul, inv_inv]
  constructor
  · rintro ⟨a, e⟩
    have l := congrFun e (Fin.last r)
    rw [col_l, Pi.single_eq_same] at l
    have z : fc γ (Fin.last r) ≠ 0 := l ▸ a.ne_zero
    refine ⟨z, funext fun i => ?_⟩
    have c := congrFun e i.castSucc
    rw [col_c, Pi.single_eq_of_ne (Fin.castSucc_ne_last _)] at c
    rw [eq_div_iff z]
    linarith
  · rintro ⟨z, rfl⟩
    refine ⟨Units.mk0 _ z, funext fun i => Fin.lastCases ?_ (fun i => ?_) i⟩
    · rw [col_l, Pi.single_eq_same, Units.val_mk0]
    · rw [col_c, Pi.single_eq_of_ne (Fin.castSucc_ne_last _), div_mul_cancel₀ _ z, add_neg_cancel]

variable {D : PoincareSeriesData₂ r}
theorem Good.line (hD : Good D) {y : D.X × GL (Fin (r + 1)) ℚ × ℝ} (hy : y.2.1 ∈ sQ r) (h : G ℚ r) :
    ∃ a : (Ad ℚ)ˣ, Major.lc (D.j y * up r.le_succ h) = Pi.single (Fin.last r) a.val ∧ lnd (D.j y) = -((r + 1) * ln a) := by
  obtain ⟨z, e, l⟩ := hD.lc y
  obtain ⟨a, ha⟩ := hy
  refine ⟨z * Units.map (algebraMap ℚ (Ad ℚ)).toMonoidHom a, ?_, by rw [(adelic_analysis_logarithm_statement ℚ).mul, (adelic_analysis_logarithm_statement ℚ).rat, add_zero, l]⟩
  rw [lc_mul, ← map_inv, ← up_single h⁻¹, e, ha]
  congr 1
  funext i
  by_cases c : i = Fin.last r
  · subst c; simp [ra]
  · simp [ra, c]

theorem Good.bc (hD : Good D) {F : Fn (r + 1)} (hF : IsContinuousCompactSupport₆ F) (s) : Bc (D.part s F) := by
  obtain ⟨L, hL⟩ := (hD.fi F hF).1
  exact ⟨D.part_cont (fun F a b => (hD.fi F ⟨a, b⟩).1) hF.1 hF.2 s, _, D.part_le hL s⟩

theorem Good.unfold (hD : Good D) {F : Fn (r + 1)} (c : Continuous F) (fi : D.HasFiniteSeriesBound F) (h0 : ∀ g, F g ≠ 0 → Major.lc g (Fin.last r) ≠ 0) (y : Fin r → Ad ℚ) (h : G ℚ r) :
    D.part Set.univ F (RankinSelbergDefinitions.col r y * up r.le_succ h) = ∑' ξ : Fin r → ℚ, D.part (sQ r) F (up r.le_succ h * RankinSelbergDefinitions.col r (h.inv *ᵥ (y + ra ξ))) := by
  rw [D.part_sum (s := sQ r) (RankinSelbergDefinitions.col r : (Fin r → ℚ) → _) c fi (fun γ ξ ξ' a b => (sQ_col.1 a).2.trans (sQ_col.1 b).2.symm) fun p hp => ⟨_, sQ_col.2 ⟨fun z => h0 _ hp ?_, rfl⟩⟩]
  · refine tsum_congr fun ξ => ?_
    rw [hD.ι, ← col_up, ← mul_assoc, add_comm y, ← col_add, rat, map_col]
    rfl
  · obtain ⟨a, e, -⟩ := hD.lc p
    rw [← mul_assoc, lc_mul, lc_mul, ← map_inv, up_l, col_inv, col_l, e, Pi.smul_apply, ra, z, map_zero, smul_zero]

structure IsRightConvolutionProduct (D : PoincareSeriesData₂ r) (S : Finset (Pl ℚ)) (Ω : Set (G ℚ (r + 1))) (L : ℝ) (T : Fn (r + 1) → Fn (r + 1)) : Prop where
  pos : 0 ≤ L
  bc : ∀ φ, Bc φ → Bc (T φ)
  ok : ∀ φ, Bc φ → D.HasFiniteSeriesBound φ → D.HasFiniteSeriesBound (T φ) ∧ ∀ s, D.part s (T φ) = T (D.part s φ)
  le : ∀ φ g (A : ℝ), 0 ≤ A → (∀ x ∈ Ω, ‖φ (g * x)‖ ≤ A) → ‖T φ g‖ ≤ L * A
  congr : ∀ φ φ' g, (∀ x ∈ Ω, φ (g * x) = φ' (g * x)) → T φ g = T φ' g
  off : ∀ x ∈ Ω, ∀ v ∈ S, gv v x = 1
  comm : ∀ Ω' L' U, IsOp Ω' L' U → (∀ y ∈ Ω', IsTrivialOffPlaces S y) → ∀ φ, Bc φ → T (U φ) = U (T φ)

variable {S : Finset (Pl ℚ)} {Ω Ω' : Set (G ℚ (r + 1))} {L L' : ℝ} {T T' : Fn (r + 1) → Fn (r + 1)}
theorem op_of (H : HilbertPeterssonConvolutionStatement) (h : IsOp Ω L T) (off : ∀ x ∈ Ω, ∀ v ∈ S, gv v x = 1) : IsRightConvolutionProduct D S Ω L T := by
  have O := (H _ r.succ_pos).op Ω L T h
  obtain ⟨X, _, ν, κ, j, _, hκ, hj, hΩ, hL, rfl⟩ := h
  refine ⟨(integral_nonneg fun _ => norm_nonneg _).trans hL, fun φ => (O.keep φ).1, fun φ a b => D.part_conv hκ hj a.cont b, O.le, fun φ φ' g e => ?_, off,
    fun Ω' L' U a b => O.comm Ω' L' U a fun x hx y hy => ?_⟩
  · refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases z : κ x = 0
    · simp only [z, zero_mul]
    · simp only [e _ (hΩ x z)]
  · have := comm_off S subset_rfl (b y hy) x
    rw [off_eq S (off x hx)] at this
    exact this.symm

theorem IsRightConvolutionProduct.comp (O : IsRightConvolutionProduct D S Ω L T) (O' : IsRightConvolutionProduct D S Ω' L' T') : IsRightConvolutionProduct D S (Ω * Ω') (L * L') fun φ => T (T' φ) where
  pos := mul_nonneg O.pos O'.pos
  bc φ h := O.bc _ (O'.bc φ h)
  ok φ a b := ⟨(O.ok _ (O'.bc φ a) (O'.ok φ a b).1).1, fun s => by rw [(O.ok _ (O'.bc φ a) (O'.ok φ a b).1).2, (O'.ok φ a b).2]⟩
  le φ g A a h := (O.le _ g _ (mul_nonneg O'.pos a) fun x hx => O'.le φ _ A a fun y hy => by rw [mul_assoc]; exact h _ (Set.mul_mem_mul hx hy)).trans_eq (mul_assoc ..).symm
  congr φ φ' g h := O.congr _ _ g fun x hx => O'.congr _ _ _ fun y hy => by rw [mul_assoc]; exact h _ (Set.mul_mem_mul hx hy)
  off := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ v hv
    rw [map_mul, O.off x hx v hv, O'.off y hy v hv, mul_one]
  comm Ω₁ L₁ U a b φ h := by rw [O'.comm Ω₁ L₁ U a b φ h, O.comm Ω₁ L₁ U a b _ (O'.bc φ h)]

theorem IsRightConvolutionProduct.supp (O : IsRightConvolutionProduct D S Ω L T) {φ : Fn (r + 1)} {g : G ℚ (r + 1)} (h : T φ g ≠ 0) : ∃ x ∈ Ω, φ (g * x) ≠ 0 := by
  by_contra! z
  exact h (norm_le_zero_iff.1 ((O.le φ g 0 le_rfl fun x hx => (norm_eq_zero.2 (z x hx)).le).trans_eq (mul_zero L)))

theorem isBoundedContinuous_of_compactSupport {F : Fn n} (h : IsContinuousCompactSupport₆ F) : Bc F := ⟨h.1, h.1.bounded_above_of_compact_support h.2⟩
theorem IsRightConvolutionProduct.part (O : IsRightConvolutionProduct D S Ω L T) (hD : Good D) {F : Fn (r + 1)} (h : IsContinuousCompactSupport₆ F) (s) : Bc (D.part s (T F)) :=
  (O.ok F (isBoundedContinuous_of_compactSupport h) (hD.fi F h).1).2 s ▸ O.bc _ (hD.bc h s)

theorem lift (H : HilbertPeterssonConvolutionStatement) (hr : 1 ≤ r) {v : Pl ℚ} (hv : v ∈ S) {k : AdicGeneralLinear v r → ℂ} (hk : Step k) (b : G ℚ (r + 1)) :
    ∃ Ω L U, IsOp Ω L U ∧ (∀ x ∈ Ω, IsTrivialOffPlaces S x) ∧ ∀ φ g h, U φ (g * up r.le_succ h * b) = convolutionAt v k (fun h' => φ (g * up r.le_succ h' * b)) h := by
  have := ((Arcs.s_haar (E := ℚ)).haar r v).1
  obtain ⟨X, _, ν, κ, j, _, hκ, hj, hΩ, hL, e⟩ := (H r hr).opAt v k (hk.1.continuous.integrable_of_hasCompactSupport hk.2)
  refine ⟨{x | IsTrivialOffPlaces S x}, _, _, ⟨X, _, ν, κ, fun x => b⁻¹ * up r.le_succ (j x) * b, ‹_›, hκ, ((cont_up.measurable.comp hj).const_mul _).mul_const _, fun x hx => ?_, hL, rfl⟩,
    fun _ => id, fun φ g h => ?_⟩
  · obtain ⟨t, -, ht⟩ := hΩ x hx
    have o := ht ▸ on_jFin S hv t
    have a : glInfiniteComponent (up r.le_succ (j x)) = 1 := (map_up _ _).trans ((congrArg _ o.1).trans (map_one _))
    have c (u) (hu : u ∉ (S : Set (Pl ℚ))) : gv u (up r.le_succ (j x)) = 1 := (map_up _ _).trans ((congrArg _ (o.2 u hu)).trans (map_one _))
    exact ⟨by simp only [map_mul, a, mul_one, map_inv, inv_mul_cancel], fun u hu => by simp only [map_mul, c u hu, mul_one, map_inv, inv_mul_cancel]⟩
  · simp only [e, cv, map_mul, mul_assoc, mul_inv_cancel_left]

theorem test (Hl : St_local) (H : HilbertPeterssonConvolutionStatement) (hr : 1 ≤ r) (hD : Good D) (O : IsRightConvolutionProduct D S Ω L T) {P : Probe r} {𝒯 : Set (Class r)} {f : Fn (r + 1)} (hP : P.Into 𝒯) (hf : Seed S P f)
    {w : Pl ℚ} (hw : w ∉ S) (m : ℕ) (y : Fin r → Ad ℚ) : Test 𝒯 fun h => D.part (sQ r) (T (truncateAt w m f)) (up r.le_succ h * RankinSelbergDefinitions.col r y) := by
  obtain ⟨f', c', e'⟩ := hf.probe
  obtain ⟨Ω₀, L₀, U₀, o₀, s₀, e₀⟩ := lift H hr hf.mem.1 P.g₀.1 (RankinSelbergDefinitions.col r y)
  obtain ⟨Ω₁, L₁, U₁, o₁, s₁, e₁⟩ := lift H hr hf.mem.2 P.g₁.1 (RankinSelbergDefinitions.col r y)
  have O₁ : IsRightConvolutionProduct D {w} Ω₁ L₁ U₁ := op_of H o₁ fun x hx v hv => (s₁ x hx).2 v (Finset.mem_singleton.1 hv ▸ hw)
  have U := (op_of (D := D) (S := {w}) H o₀ fun x hx v hv => (s₀ x hx).2 v (Finset.mem_singleton.1 hv ▸ hw)).comp O₁
  have eU φ g h : U₀ (U₁ φ) (g * up r.le_succ h * RankinSelbergDefinitions.col r y) = P.op (fun h' => φ (g * up r.le_succ h' * RankinSelbergDefinitions.col r y)) h := by
    simp only [e₀, e₁]
    rfl
  have c := cut_cc Hl w m c'
  have b := isBoundedContinuous_of_compactSupport c
  have p := O.part hD c (sQ r)
  have au : Au fun h => D.part (sQ r) (T (truncateAt w m f')) (1 * up r.le_succ h * RankinSelbergDefinitions.col r y) := by
    refine ⟨⟨p.cont.comp ((continuous_const.mul cont_up).mul continuous_const), p.bdd.imp fun _ a _ => a _⟩, fun γ h _ => ?_⟩
    have e : up r.le_succ (rat γ : G ℚ r) = D.ι (up r.le_succ γ) := by rw [hD.ι]; exact (map_up _ _).symm
    simp only [one_mul, map_mul, e, mul_assoc]
    refine D.part_shift _ (fun δ => ⟨sQ_up γ, fun a => ?_⟩) _ _
    simpa using sQ_up γ⁻¹ a
  refine Eq.mp (congrArg (Test 𝒯) (funext fun h => (eU (D.part (sQ r) (T (truncateAt w m f'))) 1 h).symm.trans ?_)) (hP _ au)
  have ok : D.part (sQ r) (U₀ (U₁ (T (truncateAt w m f')))) = U₀ (U₁ (D.part (sQ r) (T (truncateAt w m f')))) := (U.ok _ (O.bc _ b) (O.ok _ b (hD.fi _ c).1).1).2 _
  rw [one_mul, ← ok, ← O.comm _ _ _ o₁ s₁ _ b, ← O.comm _ _ _ o₀ s₀ _ (O₁.bc _ b)]
  refine D.part_congr fun z hz => O.congr _ _ _ fun x hx => ?_
  obtain ⟨a, ha, -⟩ := hD.line hz h
  generalize hg : D.j z * (up r.le_succ h * RankinSelbergDefinitions.col r y) * x = g
  have low (v) (hv : v ∈ S) : Lower (gv v (g * (RankinSelbergDefinitions.col r y)⁻¹)) := fun i hi => by
    have : gv v (g * (RankinSelbergDefinitions.col r y)⁻¹) = gv v (D.j z * up r.le_succ h) := by
      simp only [← hg, map_mul, O.off x hx v hv, mul_one, one_mul, mul_assoc, map_inv, mul_inv_cancel]
    rw [this]
    exact (congrArg (pv v) (lower ha i hi)).trans (map_zero _)
  have e := e' _ y (low _ hf.mem.1) (low _ hf.mem.2)
  rw [← eU f', map_one, mul_one, inv_mul_cancel_right] at e
  have k (t) (ht : t ∈ Ω₀ * Ω₁) : gv w (g * t) = gv w g := by rw [map_mul, U.off t ht w (Finset.mem_singleton_self w), mul_one]
  by_cases i : gv w g ∈ lastColumnCongruence w (r + 1) m
  · rw [truncateAt, ite_eq_left i, e]
    exact U.congr _ _ g fun t ht => by rw [truncateAt, k t ht, ite_eq_left i]
  · rw [truncateAt, ite_eq_right i]
    by_contra z
    obtain ⟨t, ht, z⟩ := U.supp z
    exact z (by rw [truncateAt, k t ht, ite_eq_right i])

end Major
end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
