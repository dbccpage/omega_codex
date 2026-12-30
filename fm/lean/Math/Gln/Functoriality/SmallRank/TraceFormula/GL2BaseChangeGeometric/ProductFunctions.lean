import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Calculus
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace GeneralProductFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)

variable {K : Type} [Field K] [NumberField K] {k : ℕ}
def Gen (S1 : Finset (Pl K)) (W : ∀ v : Pl K, YL v k → ℂ) (A1 A2 : ArchimedeanGL₃ K k → ℂ) (P Q : ArchimedeanRowVector K (Fin k) → ℂ)
    (x : Y (G K k) (AdelicRowVector K (Fin k))) : ℂ :=
  A1 x.1.1 * A2 x.2.1.1 * P (inf x.2.2.1) * Q (inf x.2.2.2) *
    (∏ v ∈ S1, W v (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2)) *
    if ∀ v ∉ S1, cp v x.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ cp v x.2.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cv v x.2.2.1‖ ≤ 1 ∧ ‖cv v x.2.2.2‖ ≤ 1
    then 1 else 0
theorem top_f (T : Top K k) : T.f = Gen T.S' T.F (splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 0)) (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 1)) (T.κ 0))
    (splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 2)) (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 3)) (T.κ 1)) (T.P 0) (T.P 1) := rfl
def unitLocalDatum (v : Pl K) (x : YL v k) : ℂ :=
  if x.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ x.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖x.2.2.1‖ ≤ 1 ∧ ‖x.2.2.2‖ ≤ 1 then 1 else 0
section slice
variable {H Z : Type} [TopologicalSpace H] [TopologicalSpace Z]
theorem slice {w : H × Z → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ w) (h₀ : H) : ∀ᶠ a in 𝓝 h₀, ∀ z, w (a, z) = w (h₀, z) := by
  have c : IsCompact (Prod.snd '' tsupport w) := h.2.isCompact.image continuous_snd
  have e : ∀ᶠ a in 𝓝 h₀, ∀ z ∈ Prod.snd '' tsupport w, w (a, z) = w (h₀, z) :=
    c.eventually_forall_of_forall_eventually fun z _ => by
      have a1 := h.1.eventually_eq (h₀, z)
      have a2 := (h.1.comp_continuous (f := fun p : H × Z => (h₀, p.2)) (by fun_prop)).eventually_eq (h₀, z)
      filter_upwards [a1, a2] with p h1 h2
      exact h1.trans h2.symm
  filter_upwards [e] with a ha z
  by_cases hz : z ∈ Prod.snd '' tsupport w
  · exact ha z hz
  · have n : ∀ b, w (b, z) = 0 := fun b => image_eq_zero_of_notMem_tsupport fun m => hz ⟨_, m, rfl⟩
    rw [n, n]
variable {v : Pl K} {n : ℕ}
theorem hat_par [T2Space H] {w : H × (Fin n → Fv K v) → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ w) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun p : H × (Fin n → Fv K v) => hat (psi v) (fun z => w (p.1, z)) p.2 := by
  have sb : ∀ a, hat (psi v) (fun z => w (a, z)) ∈ SymplecticTransfer.SchwartzBruhatSpace n v := fun a =>
    _root_.RankinSelbergTheory.fourier_mem_schwartzBruhat (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) ⟨h.1.comp_continuous (by fun_prop),
      HasCompactSupport.intro (h.2.isCompact.image continuous_snd) fun z hz => image_eq_zero_of_notMem_tsupport fun m => hz ⟨_, m, rfl⟩⟩
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_, ?_⟩
  · have e1 := (slice h p.1)
    have e2 := (sb p.1).1.eventually_eq p.2
    have e1' := (continuous_fst.tendsto p).eventually e1
    have e2' := (continuous_snd.tendsto p).eventually e2
    filter_upwards [e1', e2'] with q h1 h2
    have : (fun z => w (q.1, z)) = fun z => w (p.1, z) := funext h1
    simp only [this, h2]
  · have c₁ : IsCompact (Prod.fst '' tsupport w) := h.2.isCompact.image continuous_fst
    obtain ⟨t, ht⟩ := c₁.elim_nhds_subcover (fun a => interior {b | ∀ z, w (b, z) = w (a, z)})
      (fun a _ => interior_mem_nhds.2 (slice h a))
    refine HasCompactSupport.intro (c₁.prod (t.finite_toSet.isCompact_biUnion fun a _ => (sb a).2)) fun p hp => ?_
    by_contra c
    have : ∃ z, w (p.1, z) ≠ 0 := by
      by_contra c'; push Not at c'
      exact c (by simp [c', hat])
    obtain ⟨z, hz⟩ := this
    have m : p.1 ∈ Prod.fst '' tsupport w := ⟨_, subset_tsupport _ hz, rfl⟩
    obtain ⟨a, ha, hb⟩ := Set.mem_iUnion₂.1 (ht.2 m)
    have e : (fun z => w (p.1, z)) = fun z => w (a, z) := funext (interior_subset hb)
    exact hp ⟨m, Set.mem_iUnion₂.2 ⟨a, ha, subset_tsupport _ (by rw [Function.mem_support, ← e]; exact c)⟩⟩
end slice
theorem locallyConstantCompact_comp_homeomorph₂ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) {f : B → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f ∘ e) :=
  ⟨h.1.comp_continuous e.continuous, h.2.comp_homeomorph e⟩
section loc
variable {v : Pl K}
abbrev Hh (v : Pl K) (k : ℕ) : Type := GLv (Fin k) v × GLv (Fin k) v
abbrev Vv (v : Pl K) (k : ℕ) : Type := Fin k → Fv K v
def e0 : ((Hh v k × Vv v k) × Vv v k) ≃ₜ YL v k where
  toFun p := (p.1.1.1⁻¹, p.1.1.2⁻¹, p.1.2, p.2)
  invFun x := (((x.1⁻¹, x.2.1⁻¹), x.2.2.1), x.2.2.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def e1 : ((Hh v k × Vv v k) × Vv v k) ≃ₜ ((Hh v k × Vv v k) × Vv v k) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def e2 : YL v k ≃ₜ ((Hh v k × Vv v k) × Vv v k) where
  toFun x := (((x.1, x.2.1), x.2.2.1), x.2.2.2)
  invFun p := (p.1.1.1, p.1.1.2, p.1.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem lcc_Fdv_of_lcc {W : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ W) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (Fdv W) :=
  locallyConstantCompact_comp_homeomorph₂ e2 (hat_par (locallyConstantCompact_comp_homeomorph₂ e1 (hat_par (locallyConstantCompact_comp_homeomorph₂ e0 h))))
theorem locallyConstantCompact_ite_of_isClopen {A : Type} [TopologicalSpace A] [T2Space A] {C : Set A} (h : IsClopen C) (c : IsCompact C) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (fun x => if x ∈ C then (1 : ℂ) else 0) := by
  refine ⟨?_, HasCompactSupport.intro c fun x hx => if_neg hx⟩
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  by_cases m : x ∈ C
  · filter_upwards [h.isOpen.mem_nhds m] with y hy
    simp [m, hy]
  · filter_upwards [h.compl.isOpen.mem_nhds m] with y hy
    simp [m, show y ∉ C from hy]
theorem ball_clopen : IsClopen {x : Vv v k | ‖x‖ ≤ 1} ∧ IsCompact {x : Vv v k | ‖x‖ ≤ 1} := by
  have o := (RankinSelbergTheory.D.rd (K := K) (ι := Fin k)).Bo v
  have c := (RankinSelbergTheory.D.rd (K := K) (ι := Fin k)).Bc v
  exact ⟨⟨c.isClosed, o⟩, c⟩
theorem locConstCompactSupport_unitIndicator_four : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (unitLocalDatum (k := k) v) := by
  have a := ball_clopen (v := v) (k := k)
  have cK : IsClopen (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (GLv (Fin k) v)) := ⟨SymplecticTransfer.integralGLSubgroup_compact.isClosed, SymplecticTransfer.integralGLSubgroup_open⟩
  have := locallyConstantCompact_ite_of_isClopen (C := (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (GLv (Fin k) v)) ×ˢ (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (GLv (Fin k) v)) ×ˢ {x : Vv v k | ‖x‖ ≤ 1} ×ˢ {x : Vv v k | ‖x‖ ≤ 1})
    (cK.prod (cK.prod (a.1.prod a.1))) (SymplecticTransfer.integralGLSubgroup_compact.prod (SymplecticTransfer.integralGLSubgroup_compact.prod (a.2.prod a.2)))
  convert this using 1
  funext x
  unfold unitLocalDatum
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by simpa using h1) h2
  · exact absurd (by simpa using h2) h1
  · rfl
abbrev I2 (k : ℕ) : Type := Fin k ⊕ Fin k
def ν2 (v : Pl K) (k : ℕ) : Measure (I2 k → Fv K v) := Measure.pi fun _ => SymplecticTransfer.localFieldHaar v
def sl (z : I2 k → Fv K v) : Vv v k × Vv v k := (z ∘ .inl, z ∘ .inr)
theorem mp2 : MeasurePreserving (sl (v := v) (k := k)) (ν2 v k) ((SymplecticTransfer.integralVectorHaar k v).prod (SymplecticTransfer.integralVectorHaar k v)) := by
  rw [SymplecticTransfer.vectorVolume_eq_pi]
  exact measurePreserving_sumPiEquivProdPi (X := fun _ : I2 k => Fv K v) fun _ => SymplecticTransfer.localFieldHaar v
end loc
section loc2
variable {v : Pl K}
theorem dotProduct_sumElim {R : Type} [CommRing R] (z : I2 k → R) (y x : Fin k → R) :
    z ⬝ᵥ Sum.elim y x = (z ∘ .inl) ⬝ᵥ y + (z ∘ .inr) ⬝ᵥ x := by
  simp [dotProduct, Fintype.sum_sum_type]
theorem psi_c : Continuous fun t : Fv K v => ((psi v t : Circle) : ℂ) :=
  continuous_subtype_val.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v)
theorem loc_int {W : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ W) (a b : GLv (Fin k) v) (x y : Vv v k) :
    Fdv W (a, b, x, y) = ((selfDualVolume₂ (psi v) ^ k : ℝ) : ℂ) * ((selfDualVolume₂ (psi v) ^ k : ℝ) : ℂ) *
      ∫ z, W (a⁻¹, b⁻¹, z ∘ .inl, z ∘ .inr) * psi v (z ⬝ᵥ Sum.elim y x) ∂ν2 v k := by
  let f : Vv v k × Vv v k → ℂ := fun p => W (a⁻¹, b⁻¹, p.1, p.2) * (psi v (p.1 ⬝ᵥ y) * psi v (p.2 ⬝ᵥ x))
  have fc : Continuous f := by
    have c1 : Continuous fun p : Vv v k × Vv v k => W (a⁻¹, b⁻¹, p.1, p.2) :=
      h.1.continuous.comp (by fun_prop)
    have c2 : Continuous fun p : Vv v k × Vv v k => (psi v (p.1 ⬝ᵥ y) : ℂ) :=
      psi_c.comp (continuous_fst.dotProduct continuous_const)
    have c3 : Continuous fun p : Vv v k × Vv v k => (psi v (p.2 ⬝ᵥ x) : ℂ) :=
      psi_c.comp (continuous_snd.dotProduct continuous_const)
    exact c1.mul (c2.mul c3)
  have fs : HasCompactSupport f := by
    refine HasCompactSupport.intro (K := (fun q : YL v k => (q.2.2.1, q.2.2.2)) '' tsupport W) (h.2.isCompact.image (by fun_prop)) fun p hp => ?_
    have : W (a⁻¹, b⁻¹, p.1, p.2) = 0 := image_eq_zero_of_notMem_tsupport fun m => hp ⟨_, m, rfl⟩
    simp [f, this]
  have fi : Integrable f ((SymplecticTransfer.integralVectorHaar k v).prod (SymplecticTransfer.integralVectorHaar k v)) := fc.integrable_of_hasCompactSupport fs
  have e : ∫ z, W (a⁻¹, b⁻¹, z ∘ .inl, z ∘ .inr) * psi v (z ⬝ᵥ Sum.elim y x) ∂ν2 v k = ∫ p, f p ∂(SymplecticTransfer.integralVectorHaar k v).prod (SymplecticTransfer.integralVectorHaar k v) := by
    have mp : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : I2 k => Fv K v)) (ν2 v k) ((SymplecticTransfer.integralVectorHaar k v).prod (SymplecticTransfer.integralVectorHaar k v)) := mp2
    rw [← mp.integral_comp' f]
    refine integral_congr_ae (.of_forall fun z => ?_)
    show _ = W (a⁻¹, b⁻¹, z ∘ .inl, z ∘ .inr) * (psi v ((z ∘ .inl) ⬝ᵥ y) * psi v ((z ∘ .inr) ⬝ᵥ x))
    beta_reduce
    rw [dotProduct_sumElim, AddChar.map_add_eq_mul, Circle.coe_mul]
  rw [e, integral_prod _ fi]
  simp only [Fdv, hat]
  rw [mul_assoc]; congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [f]
  rw [mul_assoc, ← integral_mul_const]
  congr 1
  refine integral_congr_ae (.of_forall fun u' => ?_)
  simp only [mul_assoc, mul_comm]
end loc2
section glob
open RankinSelbergTheory (pureTensor₃ ArchimedeanFourierTransform₂ FT)
open RankinSelbergTheory.D (IsLocalBruhatFamily pf)
theorem finprod_eq_prod_mul_ite (S1 : Finset (Pl K)) (c : Pl K → ℂ) (p : Pl K → Prop) (hp : ∀ᶠ v in cofinite, p v)
    (hc : ∀ v ∉ S1, c v = if p v then 1 else 0) : ∏ᶠ v, c v = (∏ v ∈ S1, c v) * if ∀ v ∉ S1, p v then 1 else 0 := by
  by_cases a : ∀ v ∉ S1, p v
  · rw [if_pos a, mul_one]
    exact finprod_eq_prod_of_mulSupport_subset c fun v hv => by
      by_contra m
      exact hv (by rw [hc v m, if_pos (a v m)])
  · push Not at a
    obtain ⟨v, m, n⟩ := a
    have fin : (Function.mulSupport c).Finite := by
      refine (S1.finite_toSet.union hp).subset fun w hw => ?_
      by_contra e
      simp only [Set.mem_union, not_or] at e
      exact hw (by rw [hc w e.1, if_pos (by simpa using e.2)])
    rw [finprod_eq_zero c v (by rw [hc v m, if_neg n]) fin, if_neg (fun h => n (h v m)), mul_zero]
variable {v : Pl K}
theorem slice_isLocallyConstant_hasCompactSupport {w : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ w) (a b : GLv (Fin k) v) :
    IsLocallyConstant (fun z : I2 k → Fv K v => w (a, b, z ∘ .inl, z ∘ .inr)) ∧
      HasCompactSupport (fun z : I2 k → Fv K v => w (a, b, z ∘ .inl, z ∘ .inr)) := by
  have c : Continuous fun q : YL v k => (Sum.elim q.2.2.1 q.2.2.2 : I2 k → Fv K v) :=
    continuous_pi fun i => by cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  refine ⟨h.1.comp_continuous (by fun_prop), HasCompactSupport.intro (h.2.isCompact.image c) fun z hz => ?_⟩
  exact image_eq_zero_of_notMem_tsupport fun m => hz ⟨_, m, by simp⟩
instance : (ν2 v k).IsAddHaarMeasure := by unfold ν2; infer_instance
theorem ν2_O : ν2 v k {x | ‖x‖ ≤ 1} = 1 := by
  have := RankinSelbergTheory.D.bO_eq_pi_closedBall (K := K) (ι := I2 k) v
  have e : {x : I2 k → Fv K v | ‖x‖ ≤ 1} = Set.univ.pi fun _ => {x : Fv K v | ‖x‖ ≤ 1} := this
  rw [e, ν2, Measure.pi_pi]
  simp only [SymplecticTransfer.localVolume_unitBall]; simp
theorem norm_sum_index_le_one_iff (z : I2 k → Fv K v) : ‖z‖ ≤ 1 ↔ ‖z ∘ .inl‖ ≤ 1 ∧ ‖z ∘ .inr‖ ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one, Sum.forall, Function.comp]
theorem hat_c (c : ℂ) (Φ : Vv v k → ℂ) (y) : hat (psi v) (fun z => c * Φ z) y = c * hat (psi v) Φ y := by
  simp only [hat, mul_assoc, integral_const_mul]
  ring
theorem Fdv_one (hU : SymplecticTransfer.Unram v (psi v)) : Fdv (unitLocalDatum (k := k) v) = unitLocalDatum v := by
  funext ⟨a, b, x, y⟩
  let c : ℂ := if a ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ b ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) then 1 else 0
  have e : ∀ y1 y', unitLocalDatum v (a⁻¹, b⁻¹, y1, y') = (c * SymplecticTransfer.integralVectorIndicator k v y1) * SymplecticTransfer.integralVectorIndicator k v y' := fun y1 y' => by
    simp only [unitLocalDatum, c, SymplecticTransfer.integralVectorIndicator, inv_mem_iff]
    split_ifs <;> simp_all
  have e' : unitLocalDatum v (a, b, x, y) = (c * SymplecticTransfer.integralVectorIndicator k v x) * SymplecticTransfer.integralVectorIndicator k v y := by
    simp only [unitLocalDatum, c, SymplecticTransfer.integralVectorIndicator]
    split_ifs <;> simp_all
  simp only [Fdv, e, hat_c, RankinSelbergTheory.hat_one hU]
  have : (fun y1 => c * SymplecticTransfer.integralVectorIndicator k v y1 * SymplecticTransfer.integralVectorIndicator k v x) = fun y1 => (c * SymplecticTransfer.integralVectorIndicator k v x) * SymplecticTransfer.integralVectorIndicator k v y1 := by
    funext y1; ring
  rw [this, hat_c, RankinSelbergTheory.hat_one hU, e']
theorem mpV : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : I2 k => AdeleRingProduct K)) (μV K (I2 k)) ((μV K (Fin k)).prod (μV K (Fin k))) :=
  measurePreserving_sumPiEquivProdPi (X := fun _ : I2 k => AdeleRingProduct K) fun _ => (RankinSelbergTheory.μR K).prod (RankinSelbergTheory.μF K)
theorem mpI : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : I2 k => ArchimedeanCompletionProduct K)) (μI K (I2 k)) ((μI K (Fin k)).prod (μI K (Fin k))) :=
  measurePreserving_sumPiEquivProdPi (X := fun _ : I2 k => ArchimedeanCompletionProduct K) fun _ => RankinSelbergTheory.μR K
theorem FI_mul_inl_inr (P Q : ArchimedeanRowVector K (Fin k) → ℂ) (u : ArchimedeanRowVector K (I2 k)) :
    ArchimedeanFourierTransform₂ (fun z => P (z ∘ .inl) * Q (z ∘ .inr)) u = ArchimedeanFourierTransform₂ P (u ∘ .inl) * ArchimedeanFourierTransform₂ Q (u ∘ .inr) := by
  simp only [ArchimedeanFourierTransform₂]
  rw [← integral_prod_mul, ← (mpI (K := K) (k := k)).integral_comp']
  refine integral_congr_ae (.of_forall fun z => ?_)
  show _ = P (z ∘ .inl) * (Circle.exp (2 * Real.pi * LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI ((z ∘ .inl) ⬝ᵥ (u ∘ .inl))) : ℂ) * (Q (z ∘ .inr) * (Circle.exp (2 * Real.pi * LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI ((z ∘ .inr) ⬝ᵥ (u ∘ .inr))) : ℂ))
  have : u = Sum.elim (u ∘ .inl) (u ∘ .inr) := (Sum.elim_comp_inl_inr u).symm
  beta_reduce
  conv_lhs => rw [this, dotProduct_sumElim, LocalHarmonicAnalysis.StrongMultiplicityOne₂.archimedeanTrace_add, mul_add, Circle.exp_add, Circle.coe_mul]
  ring
theorem integrable_ten_mul_inl_inr (P Q : SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ) {b : (I2 k → FiniteAdeles₄ K) → ℂ} (h : RankinSelbergTheory.D.FiniteSchwartzBruhat b) :
    Integrable (pureTensor₃ (fun z => P (z ∘ .inl) * Q (z ∘ .inr)) b) (μV K (I2 k)) := by
  have i1 : Integrable (fun z : ArchimedeanRowVector K (I2 k) => P (z ∘ .inl) * Q (z ∘ .inr)) (μI K (I2 k)) :=
    (mpI (K := K) (k := k)).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.2
      ((P.integrable (μ := μI K (Fin k))).mul_prod (Q.integrable (μ := μI K (Fin k))))
  have i2 : Integrable b (RankinSelbergTheory.μf K (I2 k)) := h.1.continuous.integrable_of_hasCompactSupport h.2
  exact (_root_.RankinSelbergTheory.mp_split.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (i1.mul_prod i2)
end glob
end GeneralProductFunction
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace GeneralProductFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
section main
open RankinSelbergTheory (pureTensor₃ ArchimedeanFourierTransform₂ FT)
open RankinSelbergTheory.D (IsLocalBruhatFamily pf)
theorem ite_i {p q : Prop} {d₁ : Decidable p} {d₂ : Decidable q} (h : p ↔ q) (a b : ℂ) : (if p then a else b) = if q then a else b := by
  by_cases c : q <;> simp [c, h]
def sv (v : Pl K) (k : ℕ) : ℂ := ((selfDualVolume₂ (psi v) ^ k : ℝ) : ℂ) * ((selfDualVolume₂ (psi v) ^ k : ℝ) : ℂ)
theorem sv_ne_zero (v : Pl K) : sv v k ≠ 0 :=
  mul_ne_zero (LocalHarmonicAnalysis.Ja.selfDualVolume_pow_ne_zero (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) k) (LocalHarmonicAnalysis.Ja.selfDualVolume_pow_ne_zero (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) k)
theorem eventually_norm_localComponent_le_one (y : AdelicRowVector K (Fin k)) : ∀ᶠ v : Pl K in cofinite, ‖cv v y‖ ≤ 1 := by
  have : ∀ᶠ v : Pl K in cofinite, ∀ i, ‖ev v (y i).2‖ ≤ 1 := eventually_all.2 fun i => AutomorphicRepresentationsGL.ev_int _
  exact this.mono fun v h => (pi_norm_le_iff_of_nonneg zero_le_one).2 h
theorem Fd_Gen (S1 : Finset (Pl K)) (W : ∀ v : Pl K, YL v k → ℂ) (hW : ∀ v ∈ S1, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (W v))
    (hU : ∀ v ∉ S1, SymplecticTransfer.Unram v (psi v)) (A1 A2 : ArchimedeanGL₃ K k → ℂ) (P Q : SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ)
    (x : Y (G K k) (AdelicRowVector K (Fin k))) :
    DualTestFunction (Gen S1 W A1 A2 P Q) x = (∏ v ∈ S1, (sv v k)⁻¹) *
      Gen S1 (fun v => Fdv (W v)) (fun g => A1 g⁻¹) (fun g => A2 g⁻¹) (ArchimedeanFourierTransform₂ Q) (ArchimedeanFourierTransform₂ P) x := by
  obtain ⟨g₁, g₂, x₃, x₄⟩ := x
  let a := g₁⁻¹
  let b := g₂⁻¹
  let W' : ∀ v : Pl K, YL v k → ℂ := fun v => if v ∈ S1 then W v else unitLocalDatum v
  have lW : ∀ v, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (W' v) := fun v => by
    by_cases m : v ∈ S1
    · simp only [W', if_pos m]; exact hW v m
    · simp only [W', if_neg m]; exact locConstCompactSupport_unitIndicator_four
  let Φ : ∀ v : Pl K, (I2 k → Fv K v) → ℂ := fun v z => W' v (cp v a.2, cp v b.2, z ∘ .inl, z ∘ .inr)
  have adm : IsLocalBruhatFamily Φ := by
    refine ⟨fun v => slice_isLocallyConstant_hasCompactSupport (lW v) _ _, ?_⟩
    filter_upwards [S1.finite_toSet.eventually_cofinite_notMem, AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ a.2, AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ b.2] with v h1 h2 h3 z
    simp only [Φ, W', if_neg (show v ∉ S1 by simpa using h1), unitLocalDatum, norm_sum_index_le_one_iff]
    exact if_congr ⟨fun h => h.2.2, fun h => ⟨h2, h3, h⟩⟩ rfl rfl
  have finiteSchwartzBruhat_prod₂ := RankinSelbergTheory.D.IsLocalBruhatFamily.finiteSchwartzBruhat_prod₂ adm
  let aI : ArchimedeanRowVector K (I2 k) → ℂ := fun z => P (z ∘ .inl) * Q (z ∘ .inr)
  have cA : ∀ y y' : AdelicRowVector K (Fin k), Gen S1 W A1 A2 P Q (a, b, y, y') = A1 a.1 * A2 b.1 * pureTensor₃ aI (pf Φ) (Sum.elim y y') := fun y y' => by
    have fp := finprod_eq_prod_mul_ite S1 (fun v => Φ v fun i => ev v (RankinSelbergTheory.fin (Sum.elim y y' : AdelicRowVector K (I2 k)) i))
      (fun v => cp v a.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ cp v b.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cv v y‖ ≤ 1 ∧ ‖cv v y'‖ ≤ 1)
      ((AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ a.2).and ((AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ b.2).and ((eventually_norm_localComponent_le_one y).and (eventually_norm_localComponent_le_one y')))) fun v m => by
        simp only [Φ, W', if_neg m, unitLocalDatum]
        exact ite_i Iff.rfl 1 0
    have e : ∏ v ∈ S1, Φ v (fun i => ev v (RankinSelbergTheory.fin (Sum.elim y y' : AdelicRowVector K (I2 k)) i)) = ∏ v ∈ S1, W v (cp v a.2, cp v b.2, cv v y, cv v y') :=
      Finset.prod_congr rfl fun v m => by simp only [Φ, W', if_pos m]; rfl
    rw [pureTensor₃, pf, fp, e]
    simp only [Gen, aI]
    show _ = _ * (P (inf y) * Q (inf y') * _)
    ring
  have ai := integrable_ten_mul_inl_inr P Q finiteSchwartzBruhat_prod₂
  let w : AdelicRowVector K (I2 k) := Sum.elim x₄ x₃
  let g : AdelicRowVector K (I2 k) → ℂ := fun z => pureTensor₃ aI (pf Φ) z * χK K (z ⬝ᵥ w)
  have gi : Integrable g (μV K (I2 k)) :=
    ai.mono (ai.aestronglyMeasurable.mul (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_cont.comp (continuous_id.dotProduct continuous_const)).aestronglyMeasurable)
      (.of_forall fun z => by simp [g, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm]; exact le_rfl)
  have gi' : Integrable (fun p : AdelicRowVector K (Fin k) × AdelicRowVector K (Fin k) => g (Sum.elim p.1 p.2)) ((μV K (Fin k)).prod (μV K (Fin k))) := by
    refine ((mpV (K := K) (k := k)).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 ?_
    refine gi.congr (.of_forall fun z => ?_)
    show g z = g (Sum.elim (z ∘ .inl) (z ∘ .inr))
    rw [Sum.elim_comp_inl_inr]
  have mpg : ∫ z, g z ∂μV K (I2 k) = ∫ y, ∫ y', g (Sum.elim y y') ∂μV K (Fin k) ∂μV K (Fin k) := by
    rw [← integral_prod (fun p : AdelicRowVector K (Fin k) × AdelicRowVector K (Fin k) => g (Sum.elim p.1 p.2)) gi', ← (mpV (K := K) (k := k)).integral_comp']
    refine integral_congr_ae (.of_forall fun z => ?_)
    show g z = g (Sum.elim (z ∘ .inl) (z ∘ .inr))
    rw [Sum.elim_comp_inl_inr]
  have s1 : DualTestFunction (Gen S1 W A1 A2 P Q) (g₁, g₂, x₃, x₄) = (A1 a.1 * A2 b.1) * ∫ z, g z ∂μV K (I2 k) := by
    rw [mpg, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    beta_reduce
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y' => ?_)
    show Gen S1 W A1 A2 P Q (a, b, y, y') * χK K (y ⬝ᵥ x₄ + y' ⬝ᵥ x₃) = _ * (_ * χK K (Sum.elim y y' ⬝ᵥ w))
    rw [cA, dotProduct_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mul_assoc]
  have lc : ∀ v, sv v k * ∫ z, Φ v z * psi v (z ⬝ᵥ fun i => ev v (RankinSelbergTheory.fin w i)) ∂ν2 v k =
      Fdv (W' v) (cp v g₁.2, cp v g₂.2, cv v x₃, cv v x₄) := fun v => by
    rw [loc_int (lW v)]
    have e : (fun i => ev v (RankinSelbergTheory.fin w i)) = Sum.elim (cv v x₄) (cv v x₃) := by
      funext i; cases i <;> rfl
    simp only [Φ, e, sv]
    rfl
  let L : Pl K → ℂ := fun v => ∫ z, Φ v z * psi v (z ⬝ᵥ fun i => ev v (RankinSelbergTheory.fin w i)) ∂ν2 v k
  have fp := finprod_eq_prod_mul_ite S1 L (fun v => cp v g₁.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ cp v g₂.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cv v x₃‖ ≤ 1 ∧ ‖cv v x₄‖ ≤ 1)
    ((AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ g₁.2).and ((AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ g₂.2).and ((eventually_norm_localComponent_le_one x₃).and (eventually_norm_localComponent_le_one x₄)))) fun v m => by
      have := lc v
      simp only [W', if_neg m, Fdv_one (hU v m), sv, RankinSelbergTheory.selfDualVolume_of_unramified (hU v m)] at this
      simp only [one_pow, Complex.ofReal_one, one_mul] at this
      rw [show L v = _ from this]
      exact ite_i Iff.rfl 1 0
  have pr : ∏ v ∈ S1, L v = (∏ v ∈ S1, (sv v k)⁻¹) * ∏ v ∈ S1, Fdv (W v) (cp v g₁.2, cp v g₂.2, cv v x₃, cv v x₄) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v m => ?_
    have := lc v
    simp only [W', if_pos m] at this
    rw [← this, inv_mul_cancel_left₀ (sv_ne_zero v)]
  rw [s1]
  show _ * FT (pureTensor₃ aI (pf Φ)) w = _
  rw [RankinSelbergTheory.D.fourier_pure_tensor, pureTensor₃, FI_mul_inl_inr, RankinSelbergTheory.D.finite_fourier_eq_finprod_local adm (fun v => ν2 v k) (fun v => ν2_O) (RankinSelbergTheory.fin w)]
  show _ * (_ * ∏ᶠ v, L v) = _
  rw [fp, pr]
  simp only [Gen]
  show A1 g₁.1⁻¹ * A2 g₂.1⁻¹ * (ArchimedeanFourierTransform₂ P (inf x₄) * ArchimedeanFourierTransform₂ Q (inf x₃) * _) = _
  ring
end main
section top
open RankinSelbergTheory (ArchimedeanFourierTransform₂)
theorem Gen_ext {S' S1 : Finset (Pl K)} (hS : S' ⊆ S1) (F : ∀ v : Pl K, YL v k → ℂ) (A1 A2 : ArchimedeanGL₃ K k → ℂ) (P Q : ArchimedeanRowVector K (Fin k) → ℂ) :
    Gen S' F A1 A2 P Q = Gen S1 (fun v => if v ∈ S' then F v else unitLocalDatum v) A1 A2 P Q := by
  funext x
  let c : Pl K → ℂ := fun v => (if v ∈ S' then F v else unitLocalDatum v) (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2)
  let p : Pl K → Prop := fun v => cp v x.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ cp v x.2.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cv v x.2.2.1‖ ≤ 1 ∧ ‖cv v x.2.2.2‖ ≤ 1
  have hp : ∀ᶠ v in cofinite, p v := (AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ x.1.2).and ((AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ x.2.1.2).and ((eventually_norm_localComponent_le_one _).and (eventually_norm_localComponent_le_one _)))
  have f1 := finprod_eq_prod_mul_ite S' c p hp fun v m => by
    simp only [c, if_neg m, unitLocalDatum]; exact ite_i Iff.rfl 1 0
  have f2 := finprod_eq_prod_mul_ite S1 c p hp fun v m => by
    simp only [c, if_neg fun h => m (hS h), unitLocalDatum]; exact ite_i Iff.rfl 1 0
  have e : ∏ v ∈ S', c v = ∏ v ∈ S', F v (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2) :=
    Finset.prod_congr rfl fun v m => by simp only [c, if_pos m]
  rw [e] at f1
  have := f1.symm.trans f2
  simp only [Gen, mul_assoc]
  congr 4
variable (K) in
def ramifiedPlacesOfCharacter : Finset (Pl K) := (Filter.eventually_cofinite.1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram (F := K))).toFinset
theorem unr_of {v : Pl K} (h : v ∉ ramifiedPlacesOfCharacter K) : SymplecticTransfer.Unram v (psi v) := by
  by_contra c
  exact h (by simpa [ramifiedPlacesOfCharacter] using c)
theorem Fd_top (T : Top K k) (x : Y (G K k) (AdelicRowVector K (Fin k))) : DualTestFunction T.f x = (∏ v ∈ T.S' ∪ ramifiedPlacesOfCharacter K, (sv v k)⁻¹) *
    Gen (T.S' ∪ ramifiedPlacesOfCharacter K) (fun v => Fdv (if v ∈ T.S' then T.F v else unitLocalDatum v))
      (fun g => splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 0)) (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 1)) (T.κ 0) g⁻¹)
      (fun g => splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 2)) (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 3)) (T.κ 1) g⁻¹) (ArchimedeanFourierTransform₂ (T.P 1)) (ArchimedeanFourierTransform₂ (T.P 0)) x := by
  rw [top_f, Gen_ext (S1 := T.S' ∪ ramifiedPlacesOfCharacter K) Finset.subset_union_left]
  refine Fd_Gen _ _ (fun v m => ?_) (fun v m => unr_of fun h => m (Finset.mem_union_right _ h)) _ _ _ _ x
  by_cases c : v ∈ T.S'
  · simp only [if_pos c]; exact T.lcc v c
  · simp only [if_neg c]; exact locConstCompactSupport_unitIndicator_four
theorem Fdv_ne {v : Pl K} {p : YL v k} (h : Fdv (unitLocalDatum v) p ≠ 0) : p.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ p.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) := by
  by_contra c
  refine h ?_
  have z : ∀ y y', unitLocalDatum v (p.1⁻¹, p.2.1⁻¹, y, y') = 0 := fun y y' => by
    refine if_neg fun e => c ?_
    exact ⟨by simpa using e.1, by simpa using e.2.1⟩
  simp [Fdv, hat, z]
end top
end GeneralProductFunction
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace GeneralProductFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)

variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
theorem lcc_extend_zero_of_isOpenEmbedding {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space B] {φ : A → B} (hφ : IsOpenEmbedding φ) {W : A → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ W)
    {E : B → ℂ} (h1 : ∀ x, E (φ x) = W x) (h2 : ∀ q, q ∉ Set.range φ → E q = 0) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ E := by
  have cT : IsCompact (φ '' tsupport W) := h.2.isCompact.image hφ.continuous
  have z : ∀ q, q ∉ φ '' tsupport W → E q = 0 := fun q hq => by
    by_cases m : q ∈ Set.range φ
    · obtain ⟨x, rfl⟩ := m
      rw [h1]; exact image_eq_zero_of_notMem_tsupport fun t => hq ⟨x, t, rfl⟩
    · exact h2 q m
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun q => ?_, HasCompactSupport.intro cT z⟩
  by_cases m : q ∈ Set.range φ
  · obtain ⟨x, rfl⟩ := m
    rw [← hφ.map_nhds_eq, Filter.eventually_map]
    filter_upwards [h.1.eventually_eq x] with y hy
    rw [h1, h1, hy]
  · have : q ∉ φ '' tsupport W := fun ⟨x, _, e⟩ => m ⟨x, e⟩
    filter_upwards [cT.isClosed.isOpen_compl.mem_nhds this] with y hy
    rw [z y hy, z q this]
abbrev LocalMatrixSpace₃ (v : Pl K) (k : ℕ) : Type := Matrix (Fin k) (Fin k) (Fv K v)
theorem det_sub_open : IsOpen {M : LocalMatrixSpace₃ v k | M.det ≠ 0} := isOpen_ne_fun (continuous_id.matrix_det) continuous_const
theorem val_open : IsOpenEmbedding (Units.val : GLv (Fin k) v → LocalMatrixSpace₃ v k) := by
  let h : GLv (Fin k) v ≃ₜ {M : LocalMatrixSpace₃ v k // M.det ≠ 0} :=
    { toFun := fun g => ⟨g.val, g.det_ne_zero⟩
      invFun := fun x => GeneralLinearGroup.mkOfDetNeZero x.1 x.2
      left_inv := fun g => Units.ext rfl
      right_inv := fun x => rfl
      continuous_toFun := Units.continuous_val.subtype_mk _
      continuous_invFun := by
        refine SymplecticTransfer.cont_gl (fun i j => ?_) fun i j => ?_
        · exact (continuous_subtype_val.matrix_elem i j)
        · have e : ∀ x : {M : LocalMatrixSpace₃ v k // M.det ≠ 0}, ((GeneralLinearGroup.mkOfDetNeZero x.1 x.2)⁻¹).val i j = (x.1.det)⁻¹ * x.1.adjugate i j := fun x => by
            rw [Matrix.coe_units_inv]
            show (x.1)⁻¹ i j = _
            rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
          simp only [e]
          exact ((continuous_subtype_val.matrix_det).inv₀ fun x => x.2).mul (continuous_subtype_val.matrix_adjugate.matrix_elem i j) }
  exact det_sub_open.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
def mkH : (LocalMatrixSpace₃ v k × Vv v k × Vv v k) ≃ₜ X (Fv K v) k where
  toFun p := mk p.1 p.2.1 p.2.2
  invFun q := (mt q, rw q, cl q)
  left_inv p := rfl
  right_inv q := by funext i; rcases i with ⟨a, b⟩ | a | a <;> rfl
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    rcases i with ⟨a, b⟩ | a | a
    · exact continuous_fst.matrix_elem a b
    · exact (continuous_apply a).comp (continuous_fst.comp continuous_snd)
    · exact (continuous_apply a).comp (continuous_snd.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact continuous_matrix fun a b => continuous_apply _
    · exact continuous_pi fun a => continuous_apply _
    · exact continuous_pi fun a => continuous_apply _
def hh : YL v k ≃ₜ (GLv (Fin k) v × GLv (Fin k) v × Vv v k × Vv v k) where
  toFun x := (x.2.1, x.1 * x.2.1⁻¹, x.2.2.1, x.2.1.val *ᵥ x.2.2.2)
  invFun q := (q.2.1 * q.1, q.1, q.2.2.1, (q.1⁻¹).val *ᵥ q.2.2.2)
  left_inv x := by
    simp only [inv_mul_cancel_right, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  right_inv q := by
    simp only [mul_inv_cancel_right, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  continuous_toFun := by
    have c : Continuous fun x : YL v k => x.2.1.val := Units.continuous_val.comp (by fun_prop)
    exact (by fun_prop : Continuous fun x : YL v k => x.2.1).prodMk ((by fun_prop : Continuous fun x : YL v k => x.1 * x.2.1⁻¹).prodMk
      ((by fun_prop : Continuous fun x : YL v k => x.2.2.1).prodMk (c.matrix_mulVec (by fun_prop))))
  continuous_invFun := by
    have c : Continuous fun x : GLv (Fin k) v × GLv (Fin k) v × Vv v k × Vv v k => (x.1⁻¹).val := Units.continuous_val.comp (by fun_prop)
    exact (by fun_prop : Continuous fun x : GLv (Fin k) v × GLv (Fin k) v × Vv v k × Vv v k => x.2.1 * x.1).prodMk ((by fun_prop : Continuous fun x : GLv (Fin k) v × GLv (Fin k) v × Vv v k × Vv v k => x.1).prodMk
      ((by fun_prop : Continuous fun x : GLv (Fin k) v × GLv (Fin k) v × Vv v k × Vv v k => x.2.2.1).prodMk (c.matrix_mulVec (by fun_prop))))
def ph (x : YL v k) : GLv (Fin k) v × X (Fv K v) k := (x.2.1, mk (x.1 * x.2.1⁻¹).val x.2.2.1 (x.2.1.val *ᵥ x.2.2.2))
theorem isOpenEmbedding_ph : IsOpenEmbedding (ph (v := v) (k := k)) := by
  have a : IsOpenEmbedding (Prod.map (id : GLv (Fin k) v → _) (Prod.map (Units.val : GLv (Fin k) v → LocalMatrixSpace₃ v k) (id : Vv v k × Vv v k → _))) :=
    IsOpenEmbedding.id.prodMap (val_open.prodMap IsOpenEmbedding.id)
  have b : IsOpenEmbedding (Prod.map (id : GLv (Fin k) v → _) (mkH (v := v) (k := k))) :=
    IsOpenEmbedding.id.prodMap mkH.isOpenEmbedding
  exact (b.comp a).comp hh.isOpenEmbedding
def ExtendByZeroNonInvertible (W : YL v k → ℂ) (q : GLv (Fin k) v × X (Fv K v) k) : ℂ :=
  if h : (mt q.2).det ≠ 0 then W (GeneralLinearGroup.mkOfDetNeZero _ h * q.1, q.1, rw q.2, (q.1⁻¹).val *ᵥ cl q.2) else 0
theorem extendByZeroNonInvertible_g (W : YL v k → ℂ) (g B : GLv (Fin k) v) (x y : Vv v k) :
    ExtendByZeroNonInvertible W (B, mk g.val x y) = W (g * B, B, x, (B⁻¹).val *ᵥ y) := by
  have h : (mt (mk g.val x y : X (Fv K v) k)).det ≠ 0 := g.det_ne_zero
  rw [ExtendByZeroNonInvertible, dif_pos h]
  congr 2
  exact congrArg (· * B) (Units.ext rfl)
theorem lcc_extendByZeroNonInvertible {W : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ W) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (ExtendByZeroNonInvertible W) := by
  refine lcc_extend_zero_of_isOpenEmbedding isOpenEmbedding_ph h (fun x => ?_) fun q hq => ?_
  · rw [ph, extendByZeroNonInvertible_g]
    simp only [inv_mul_cancel_right, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  · refine dif_neg fun d => hq ⟨(GeneralLinearGroup.mkOfDetNeZero _ d * q.1, q.1, rw q.2, (q.1⁻¹).val *ᵥ cl q.2), ?_⟩
    refine Prod.ext rfl ?_
    simp only [ph, mul_inv_cancel_right, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    exact mkH.right_inv q.2
theorem nat_small (v : Pl K) (R : ℝ) : ∃ N : ℕ, 0 < N ∧ ∀ x : Fv K v, ‖x‖ ≤ R → ‖(N : Fv K v) * x‖ ≤ 1 := by
  obtain ⟨z, hz⟩ := NormedField.exists_lt_norm (Fv K v) R
  obtain ⟨N, N0, h⟩ := _root_.RankinSelbergTheory.den_one (upd v 0 z)
  refine ⟨N, N0, fun x hx => ?_⟩
  have := h v
  rw [map_mul, ev_update_self, map_natCast, norm_mul] at this
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hx.trans hz.le) (norm_nonneg _)).trans this
theorem nat_le (N : ℕ) (v : Pl K) : ‖(N : Fv K v)‖ ≤ 1 := by
  have := natCast_mem (IntegralFiniteAdeles₃ K) N v
  rwa [map_natCast] at this
theorem bd_cpt {C : Set (GLv (Fin k) v × X (Fv K v) k)} (hC : IsCompact C) : ∃ N : ℕ, 0 < N ∧ ∀ q ∈ C,
    (∀ i j, ‖(N : Fv K v) * q.1.val i j‖ ≤ 1 ∧ ‖(N : Fv K v) * (q.1⁻¹).val i j‖ ≤ 1) ∧ ∀ i, ‖(N : Fv K v) * q.2 i‖ ≤ 1 := by
  let f : GLv (Fin k) v × X (Fv K v) k → ℝ := fun q => (∑ i, ∑ j, (‖q.1.val i j‖ + ‖(q.1⁻¹).val i j‖)) + ∑ i, ‖q.2 i‖
  have fc : Continuous f := by
    refine Continuous.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => Continuous.add ?_ ?_) (continuous_finsetSum _ fun i _ => ?_)
    · exact ((SymplecticTransfer.gl_entry_cont i j).comp continuous_fst).norm
    · exact ((SymplecticTransfer.gl_inv_entry_cont i j).comp continuous_fst).norm
    · exact ((continuous_apply i).comp continuous_snd).norm
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn fc.continuousOn
  obtain ⟨N, N0, hN⟩ := nat_small v R
  have nn : ∀ q, 0 ≤ ∑ i, ∑ j, (‖q.1.val i j‖ + ‖(q.1⁻¹).val i j‖) ∧ 0 ≤ ∑ i, ‖(q : GLv (Fin k) v × X (Fv K v) k).2 i‖ := fun q =>
    ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity, Finset.sum_nonneg fun _ _ => norm_nonneg _⟩
  refine ⟨N, N0, fun q hq => ⟨fun i j => ?_, fun i => hN _ ?_⟩⟩
  · have l : f q ≤ R := (le_abs_self _).trans (hR q hq)
    have a : ‖q.1.val i j‖ + ‖(q.1⁻¹).val i j‖ ≤ ∑ i, ∑ j, (‖q.1.val i j‖ + ‖(q.1⁻¹).val i j‖) :=
      (Finset.single_le_sum (f := fun j => ‖q.1.val i j‖ + ‖(q.1⁻¹).val i j‖) (fun _ _ => by positivity) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, (‖q.1.val i j‖ + ‖(q.1⁻¹).val i j‖)) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))
    have b := (nn q).2
    have n1 := norm_nonneg (q.1.val i j)
    have n2 := norm_nonneg ((q.1⁻¹).val i j)
    exact ⟨hN _ (by simp only [f] at l; linarith), hN _ (by simp only [f] at l; linarith)⟩
  · have l : f q ≤ R := (le_abs_self _).trans (hR q hq)
    have a : ‖q.2 i‖ ≤ ∑ i, ‖q.2 i‖ := Finset.single_le_sum (f := fun i => ‖q.2 i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have b := (nn q).1
    simp only [f] at l; linarith
end GeneralProductFunction
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace GeneralProductFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)

open Set
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
theorem lc_prod {T : Type} [TopologicalSpace T] (S1 : Finset (Pl K)) {f : Pl K → T → ℂ} (hf : ∀ v ∈ S1, IsLocallyConstant (f v))
    {O : Set T} (hO : IsClopen O) : IsLocallyConstant fun q => (∏ v ∈ S1, f v q) * if q ∈ O then 1 else 0 := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun q => ?_
  have e1 : ∀ᶠ q' in 𝓝 q, ∀ v ∈ S1, f v q' = f v q :=
    (Filter.eventually_all_finset S1).2 fun v m => (hf v m).eventually_eq q
  have e2 : ∀ᶠ q' in 𝓝 q, (q' ∈ O ↔ q ∈ O) := by
    by_cases m : q ∈ O
    · filter_upwards [hO.isOpen.mem_nhds m] with y hy using iff_of_true hy m
    · filter_upwards [hO.compl.isOpen.mem_nhds m] with y hy using iff_of_false hy m
  filter_upwards [e1, e2] with y h1 h2
  rw [Finset.prod_congr rfl h1]
  simp only [h2]
theorem isClopen_integralGL_away (S1 : Finset (Pl K)) : IsClopen {B : GF K k | ∀ v ∉ S1, cp v B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)} := by
  refine ⟨?_, ?_⟩
  · have : {B : GF K k | ∀ v ∉ S1, cp v B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)} = ⋂ v, ⋂ (_ : v ∉ S1), cp v ⁻¹' (SymplecticTransfer.IntegralGLSubgroup v (Fin k) : Set (GLv (Fin k) v)) := by
      ext B; simp
    rw [this]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => SymplecticTransfer.integralGLSubgroup_compact.isClosed.preimage (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v)
  · have : {B : GF K k | ∀ v ∉ S1, cp v B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)} = ⋂ i, ⋂ j, ((fun B : GF K k => B.val i j) ⁻¹' AfT S1 ∩ (fun B : GF K k => (B⁻¹).val i j) ⁻¹' AfT S1) := by
      ext B
      simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage, AfT, SymplecticTransfer.mem_integralGLSubgroup, SymplecticTransfer.IsIntegralMatrix₃]
      constructor
      · exact fun h i j => ⟨fun v m => (h v m).1 i j, fun v m => by
          have := (h v m).2 i j
          rwa [← map_inv] at this⟩
      · exact fun h v m => ⟨fun i j => (h i j).1 v m, fun i j => by
          rw [← map_inv]; exact (h i j).2 v m⟩
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      ((AutomorphicRepresentationsGL.isOpen_integralOutside₃ S1).preimage (SymplecticTransfer.gl_entry_cont i j)).inter ((AutomorphicRepresentationsGL.isOpen_integralOutside₃ S1).preimage (SymplecticTransfer.gl_inv_entry_cont i j))
theorem isClopen_norm_le_one_away {ι : Type} [Fintype ι] (S1 : Finset (Pl K)) : IsClopen {b : ι → FiniteAdeles₄ K | ∀ v ∉ S1, ‖fun i => ev v (b i)‖ ≤ 1} := by
  have e : {b : ι → FiniteAdeles₄ K | ∀ v ∉ S1, ‖fun i => ev v (b i)‖ ≤ 1} = ⋂ i, (fun b : ι → FiniteAdeles₄ K => b i) ⁻¹' AfT S1 := by
    ext b
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, AfT, pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨fun h i v m => h v m i, fun h v m i => h i v m⟩
  refine ⟨?_, ?_⟩
  · have : {b : ι → FiniteAdeles₄ K | ∀ v ∉ S1, ‖fun i => ev v (b i)‖ ≤ 1} = ⋂ v, ⋂ (_ : v ∉ S1), {b : ι → FiniteAdeles₄ K | ‖fun i => ev v (b i)‖ ≤ 1} := by
      ext b; simp
    rw [this]
    refine isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    exact (continuous_pi fun i => (AutomorphicRepresentationsGL.ev_cont v).comp (continuous_apply i)).norm
  · rw [e]
    exact isOpen_iInter_of_finite fun i => (AutomorphicRepresentationsGL.isOpen_integralOutside₃ S1).preimage (continuous_apply i)
abbrev FiniteAdelicTripleSpace (K : Type) [Field K] [NumberField K] (k : ℕ) : Type := MatrixRowColumnIndex k → FiniteAdeles₄ K
def cx (v : Pl K) (b : FiniteAdelicTripleSpace K k) : X (Fv K v) k := fun i => ev v (b i)
theorem continuous_localComponentTuple (v : Pl K) : Continuous (cx (k := k) v) :=
  continuous_pi fun i => (AutomorphicRepresentationsGL.ev_cont v).comp (continuous_apply i)
def FiniteProductFunction (S1 : Finset (Pl K)) (Wx : ∀ v : Pl K, GLv (Fin k) v × X (Fv K v) k → ℂ) (q : GF K k × FiniteAdelicTripleSpace K k) : ℂ :=
  (∏ v ∈ S1, Wx v (cp v q.1, cx v q.2)) * if q ∈ {q : GF K k × FiniteAdelicTripleSpace K k | ∀ v ∉ S1, cp v q.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cx v q.2‖ ≤ 1} then 1 else 0
theorem O_clopen (S1 : Finset (Pl K)) : IsClopen {q : GF K k × FiniteAdelicTripleSpace K k | ∀ v ∉ S1, cp v q.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cx v q.2‖ ≤ 1} := by
  have : {q : GF K k × FiniteAdelicTripleSpace K k | ∀ v ∉ S1, cp v q.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cx v q.2‖ ≤ 1} =
      (Prod.fst ⁻¹' {B : GF K k | ∀ v ∉ S1, cp v B ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)}) ∩ (Prod.snd ⁻¹' {b : FiniteAdelicTripleSpace K k | ∀ v ∉ S1, ‖fun i => ev v (b i)‖ ≤ 1}) := by
    ext q
    exact ⟨fun h => ⟨fun v m => (h v m).1, fun v m => (h v m).2⟩, fun h v m => ⟨h.1 v m, h.2 v m⟩⟩
  rw [this]
  exact ((isClopen_integralGL_away S1).preimage continuous_fst).inter ((isClopen_norm_le_one_away S1).preimage continuous_snd)
def BoundedDenominatorGL (k : ℕ) (N : ℕ) : Set (GF K k) := {B | ∀ i j, (N : FiniteAdeles₄ K) * B.val i j ∈ IntegralFiniteAdeles₃ K ∧ (N : FiniteAdeles₄ K) * (B⁻¹).val i j ∈ IntegralFiniteAdeles₃ K}
def BoundedDenominatorTriples (k : ℕ) (N : ℕ) : Set (FiniteAdelicTripleSpace K k) := {b | ∀ i, (N : FiniteAdeles₄ K) * b i ∈ IntegralFiniteAdeles₃ K}
theorem isCompact_CB {N : ℕ} (hN : 0 < N) : IsCompact (BoundedDenominatorGL (K := K) k N) := by
  have h := isCompact_univ_pi fun _ : Fin k => isCompact_univ_pi fun _ : Fin k => _root_.RankinSelbergTheory.isCompact_finiteAdele_level (K := K) hN
  refine ((SymplecticTransfer.gl_closedEmb (ι := Fin k) (A := FiniteAdeles₄ K)).isCompact_preimage (h.prod h)).of_isClosed_subset ?_ fun g hg =>
    ⟨fun i _ j _ => (hg i j).1, fun i _ j _ => (hg i j).2⟩
  have : BoundedDenominatorGL (K := K) k N = ⋂ i, ⋂ j, ((fun B : GF K k => B.val i j) ⁻¹' {y : FiniteAdeles₄ K | (N : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K} ∩ (fun B : GF K k => (B⁻¹).val i j) ⁻¹' {y : FiniteAdeles₄ K | (N : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K}) := by
    ext B; simp [BoundedDenominatorGL]
  rw [this]
  have cl := (_root_.RankinSelbergTheory.isCompact_finiteAdele_level (K := K) hN).isClosed
  exact isClosed_iInter fun i => isClosed_iInter fun j => (cl.preimage (SymplecticTransfer.gl_entry_cont i j)).inter (cl.preimage (SymplecticTransfer.gl_inv_entry_cont i j))
theorem isCompact_CX {N : ℕ} (hN : 0 < N) : IsCompact (BoundedDenominatorTriples (K := K) k N) := by
  convert isCompact_univ_pi fun _ : MatrixRowColumnIndex k => _root_.RankinSelbergTheory.isCompact_finiteAdele_level (K := K) hN
  ext; simp [BoundedDenominatorTriples]
theorem exists_mem_CB_CX_of_Afin_ne_zero (S1 : Finset (Pl K)) {Wx : ∀ v : Pl K, GLv (Fin k) v × X (Fv K v) k → ℂ} (hW : ∀ v ∈ S1, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (Wx v)) :
    ∃ N : ℕ, 0 < N ∧ ∀ q, FiniteProductFunction S1 Wx q ≠ 0 → q.1 ∈ BoundedDenominatorGL k N ∧ q.2 ∈ BoundedDenominatorTriples k N := by
  have : ∀ v : Pl K, ∃ N : ℕ, 0 < N ∧ (v ∈ S1 → ∀ q ∈ tsupport (Wx v), (∀ i j, ‖(N : Fv K v) * q.1.val i j‖ ≤ 1 ∧ ‖(N : Fv K v) * (q.1⁻¹).val i j‖ ≤ 1) ∧ ∀ i, ‖(N : Fv K v) * q.2 i‖ ≤ 1) := fun v => by
    by_cases m : v ∈ S1
    · obtain ⟨N, N0, h⟩ := bd_cpt (hW v m).2.isCompact
      exact ⟨N, N0, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => (m h).elim⟩
  choose Nf N0 hN using this
  let N := ∏ v ∈ S1, Nf v
  have Np : 0 < N := Finset.prod_pos fun v _ => N0 v
  have red : ∀ v ∈ S1, ∀ x : Fv K v, ‖(Nf v : Fv K v) * x‖ ≤ 1 → ‖(N : Fv K v) * x‖ ≤ 1 := fun v m x h => by
    have : N = Nf v * ∏ w ∈ S1.erase v, Nf w := (Finset.mul_prod_erase S1 Nf m).symm
    rw [this]; push_cast
    rw [mul_comm (Nf v : Fv K v), mul_assoc, norm_mul]
    have q := nat_le (∏ w ∈ S1.erase v, Nf w) v
    push_cast at q
    exact mul_le_one₀ q (norm_nonneg _) h
  have red' : ∀ v : Pl K, ∀ x : Fv K v, ‖x‖ ≤ 1 → ‖(N : Fv K v) * x‖ ≤ 1 := fun v x h => by
    rw [norm_mul]; exact mul_le_one₀ (nat_le N v) (norm_nonneg _) h
  refine ⟨N, Np, fun q hq => ?_⟩
  have h1 : ∏ v ∈ S1, Wx v (cp v q.1, cx v q.2) ≠ 0 := left_ne_zero_of_mul hq
  have h2 : q ∈ {q : GF K k × FiniteAdelicTripleSpace K k | ∀ v ∉ S1, cp v q.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cx v q.2‖ ≤ 1} := by
    by_contra c
    exact hq (by simp only [FiniteProductFunction]; rw [if_neg c, mul_zero])
  have key : ∀ v, (∀ i j, ‖(N : Fv K v) * (cp v q.1).val i j‖ ≤ 1 ∧ ‖(N : Fv K v) * ((cp v q.1)⁻¹).val i j‖ ≤ 1) ∧ ∀ i, ‖(N : Fv K v) * cx v q.2 i‖ ≤ 1 := fun v => by
    by_cases m : v ∈ S1
    · have := hN v m _ (subset_tsupport _ (Finset.prod_ne_zero_iff.1 h1 v m))
      exact ⟨fun i j => ⟨red v m _ (this.1 i j).1, red v m _ (this.1 i j).2⟩, fun i => red v m _ (this.2 i)⟩
    · obtain ⟨a, b⟩ := h2 v m
      have a' := SymplecticTransfer.mem_integralGLSubgroup.1 a
      exact ⟨fun i j => ⟨red' v _ (a'.1 i j), red' v _ (a'.2 i j)⟩, fun i => red' v _ ((norm_le_pi_norm _ i).trans b)⟩
  refine ⟨fun i j => ⟨fun v => ?_, fun v => ?_⟩, fun i v => ?_⟩
  · have := ((key v).1 i j).1
    rw [map_mul, map_natCast]; exact this
  · have := ((key v).1 i j).2
    rw [← map_inv] at this
    rw [map_mul, map_natCast]; exact this
  · have := (key v).2 i
    rw [map_mul, map_natCast]; exact this
theorem isLocallyConstant_Afin (S1 : Finset (Pl K)) {Wx : ∀ v : Pl K, GLv (Fin k) v × X (Fv K v) k → ℂ} (hW : ∀ v ∈ S1, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (Wx v)) : IsLocallyConstant (FiniteProductFunction S1 Wx) := by
  have c : ∀ v, Continuous fun q : GF K k × FiniteAdelicTripleSpace K k => ((cp v q.1, cx v q.2) : GLv (Fin k) v × X (Fv K v) k) := fun v =>
    ((AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v).comp continuous_fst).prodMk ((continuous_localComponentTuple v).comp continuous_snd)
  have l := lc_prod S1 (f := fun v q => Wx v (cp v q.1, cx v q.2)) (fun v m => (hW v m).1.comp_continuous (c v)) (O_clopen (K := K) (k := k) S1)
  exact l
theorem t2_q : T2Space (GF K k × FiniteAdelicTripleSpace K k) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hasCompactSupport_Afin (S1 : Finset (Pl K)) {Wx : ∀ v : Pl K, GLv (Fin k) v × X (Fv K v) k → ℂ} (N) (N0 : 0 < N) (h : ∀ q, FiniteProductFunction S1 Wx q ≠ 0 → q.1 ∈ BoundedDenominatorGL k N ∧ q.2 ∈ BoundedDenominatorTriples k N) : HasCompactSupport (FiniteProductFunction S1 Wx) := by
  have t : T2Space (GF K k × FiniteAdelicTripleSpace K k) := t2_q
  exact HasCompactSupport.intro ((isCompact_CB N0).prod (isCompact_CX N0)) fun q hq => by
    by_contra c
    exact hq (h q c)
theorem lcc_Afin_of_lcc (S1 : Finset (Pl K)) {Wx : ∀ v : Pl K, GLv (Fin k) v × X (Fv K v) k → ℂ} (hW : ∀ v ∈ S1, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (Wx v)) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (FiniteProductFunction S1 Wx) := by
  obtain ⟨N, N0, h⟩ := exists_mem_CB_CX_of_Afin_ne_zero S1 hW
  exact ⟨isLocallyConstant_Afin S1 hW, hasCompactSupport_Afin S1 N N0 h⟩
theorem inv_par {H : Type} [TopologicalSpace H] {w : H × FiniteAdelicTripleSpace K k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ w) :
    ∃ M : ℕ, 0 < M ∧ ∀ c : FiniteAdelicTripleSpace K k, (∀ i, c i ∈ IntegralFiniteAdeles₃ K) → ∀ a b, w (a, fun i => b i + (M : FiniteAdeles₄ K) * c i) = w (a, b) := by
  have e : ∀ᶠ u in 𝓝 (0 : FiniteAdelicTripleSpace K k), ∀ x ∈ tsupport w, w (x.1, x.2 + u) = w x :=
    h.2.isCompact.eventually_forall_of_forall_eventually fun x _ => by
      have a := (h.1.comp_continuous (f := fun p : FiniteAdelicTripleSpace K k × (H × FiniteAdelicTripleSpace K k) => (p.2.1, p.2.2 + p.1)) (by fun_prop)).eventually_eq (0, x)
      have a' := (h.1.comp_continuous (f := fun p : FiniteAdelicTripleSpace K k × (H × FiniteAdelicTripleSpace K k) => p.2) (by fun_prop)).eventually_eq (0, x)
      filter_upwards [a, a'] with p h1 h2
      exact h1.trans ((congrArg w (by simp)).trans h2.symm)
  rw [nhds_pi, Filter.Eventually, Filter.mem_pi] at e
  obtain ⟨I, -, t, ht, e⟩ := e
  obtain ⟨M, M0, hM⟩ := _root_.RankinSelbergTheory.D.small (iInter_mem.2 ht)
  have key : ∀ c : FiniteAdelicTripleSpace K k, (∀ i, c i ∈ IntegralFiniteAdeles₃ K) → ∀ x ∈ tsupport w, w (x.1, fun i => x.2 i + (M : FiniteAdeles₄ K) * c i) = w x := fun c hc x hx =>
    e (fun i _ => mem_iInter.1 (hM _ (hc i)) i) x hx
  refine ⟨M, M0, fun c hc a b => ?_⟩
  by_cases m : (a, b) ∈ tsupport w
  · exact key c hc _ m
  by_cases m' : (a, fun i => b i + (M : FiniteAdeles₄ K) * c i) ∈ tsupport w
  · have := key (-c) (fun i => neg_mem (hc i)) _ m'
    simp only [Pi.neg_apply, mul_neg, add_neg_cancel_right] at this
    exact this.symm
  · rw [image_eq_zero_of_notMem_tsupport m, image_eq_zero_of_notMem_tsupport m']
end GeneralProductFunction
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace HaarProductFactorisation
section abs
variable {H H₁ ι : Type} [Fintype ι] {H₂ : ι → Type}
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H]
  [Group H₁] [TopologicalSpace H₁] [MeasurableSpace H₁] [SimpleTraceFormula.LG H₁]
  [∀ i, Group (H₂ i)] [∀ i, TopologicalSpace (H₂ i)] [∀ i, MeasurableSpace (H₂ i)] [∀ i, SimpleTraceFormula.LG (H₂ i)]
theorem haar_fact (e : H ≃ₜ* H₁ × ∀ i, H₂ i) (μ : Measure H) [μ.IsHaarMeasure] (m₁ : Measure H₁) [m₁.IsHaarMeasure]
    (m₂ : ∀ i, Measure (H₂ i)) [∀ i, (m₂ i).IsHaarMeasure] :
    ∃ c : ℝ≥0, ∀ (φ : H₁ → ℂ) (a : ∀ i, H₂ i → ℂ),
      ∫ x, φ (e x).1 * ∏ i, a i ((e x).2 i) ∂μ = (c : ℂ) * ((∫ y, φ y ∂m₁) * ∏ i, ∫ t, a i t ∂m₂ i) := by
  have : (μ.map e).IsHaarMeasure := MulEquiv.isHaarMeasure_map μ e.toMulEquiv e.continuous e.symm.continuous
  let ν : Measure (H₁ × ∀ i, H₂ i) := m₁.prod (Measure.pi m₂)
  have : ν.IsHaarMeasure := inferInstance
  obtain ⟨c, eq⟩ : ∃ c : ℝ≥0, μ.map e = c • ν := ⟨_, Measure.isMulLeftInvariant_eq_smul (μ.map e) ν⟩
  refine ⟨c, fun φ a => ?_⟩
  have h1 : ∫ x, φ (e x).1 * ∏ i, a i ((e x).2 i) ∂μ = ∫ z, φ z.1 * ∏ i, a i (z.2 i) ∂(μ.map e) :=
    (integral_map_equiv (μ := μ) e.toHomeomorph.toMeasurableEquiv (fun z => φ z.1 * ∏ i, a i (z.2 i))).symm
  have h2 : ∫ z, φ z.1 * ∏ i, a i (z.2 i) ∂ν = (∫ y, φ y ∂m₁) * ∏ i, ∫ t, a i t ∂m₂ i := by
    rw [← integral_fintype_prod_eq_prod]
    exact integral_prod_mul (μ := m₁) (ν := Measure.pi m₂) φ (fun z => ∏ i, a i (z i))
  rw [h1, eq, integral_smul_nnreal_measure, h2]
  simp [NNReal.smul_def]
end abs
end HaarProductFactorisation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace HaarProductFactorisation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
instance t2G : T2Space (GLv (Fin k) v) := (SimpleTraceFormula.Soft.locallyCompactGroup_localGL (K := K) (n := k) v).toT2Space
abbrev LocalGLVectorTriple (v : Pl K) (k : ℕ) : Type := GLv (Fin k) v × (Fin k → Fv K v) × (Fin k → Fv K v)
theorem cval : Continuous fun B : GLv (Fin k) v => B.val := Units.continuous_val
theorem continuous_val_inv : Continuous fun B : GLv (Fin k) v => (B⁻¹).val := Units.continuous_val.comp continuous_inv
def Tm : (LocalGLVectorTriple v k × GLv (Fin k) v) ≃ₜ YL v k where
  toFun q := (q.1.1 * q.2, q.2, q.1.2.1, (q.2⁻¹).val *ᵥ q.1.2.2)
  invFun x := ((x.1 * x.2.1⁻¹, x.2.2.1, x.2.1.val *ᵥ x.2.2.2), x.2.1)
  left_inv q := by
    have : q.2.val * (q.2⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simp [mulVec_mulVec, this]
  right_inv x := by
    have : (x.2.1⁻¹).val * x.2.1.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp [mulVec_mulVec, this]
  continuous_toFun := by
    refine (continuous_fst.fst.mul continuous_snd).prodMk (continuous_snd.prodMk (continuous_fst.snd.fst.prodMk ?_))
    exact Continuous.matrix_mulVec (continuous_val_inv.comp continuous_snd) continuous_fst.snd.snd
  continuous_invFun := by
    refine ((continuous_fst.mul continuous_snd.fst.inv).prodMk (continuous_snd.snd.fst.prodMk ?_)).prodMk continuous_snd.fst
    exact Continuous.matrix_mulVec (cval.comp continuous_snd.fst) continuous_snd.snd.snd
theorem norm_lc {x : Fv K v} (h : x ≠ 0) : ∀ᶠ y in 𝓝 x, ‖y‖ = ‖x‖ := by
  have : {y : Fv K v | ‖y - x‖ < ‖x‖} ∈ 𝓝 x :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
      show ‖x - x‖ < ‖x‖
      rw [sub_self, norm_zero]; exact norm_pos_iff.2 h)
  filter_upwards [this] with y hy
  have e : y = x + (y - x) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hy), max_eq_left hy.le]
def wv (C : UnitaryIdeleCharacterPair K) (B : GLv (Fin k) v) : ℂ := (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det B)) * √‖B.val.det‖ : ℂ)⁻¹
theorem localWeight_eq_of_norm_det_eq (C : UnitaryIdeleCharacterPair K) {B B' : GLv (Fin k) v} (h : ‖B'.val.det‖ = ‖B.val.det‖) : wv C B' = wv C B := by
  have n0 : ‖B.val.det‖ ≠ 0 := norm_ne_zero_iff.2 (GeneralLinearGroup.det B).ne_zero
  let u : (Fv K v)ˣ := GeneralLinearGroup.det B' / GeneralLinearGroup.det B
  have e : GeneralLinearGroup.det B' = GeneralLinearGroup.det B * u := by simp [u]
  have un : ‖u.val‖ = 1 := by
    simp only [u, Units.val_div_eq_div_val, GeneralLinearGroup.val_det_apply, norm_div, h]
    exact div_self n0
  have := (C.unr v u un).2
  simp only [wv, h]
  rw [e, localIdeleInclusion_mul, map_mul, this, mul_one]
theorem isLocallyConstant_wv (C : UnitaryIdeleCharacterPair K) : IsLocallyConstant (wv C (k := k) (v := v)) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun B => by
    have d : Continuous fun B : GLv (Fin k) v => B.val.det := Continuous.matrix_det cval
    filter_upwards [(d.tendsto B).eventually (norm_lc (GeneralLinearGroup.det B).ne_zero)] with B' h
    exact localWeight_eq_of_norm_det_eq C h
def LocalReduction (C : UnitaryIdeleCharacterPair K) (W : YL v k → ℂ) (z : LocalGLVectorTriple v k) : ℂ :=
  ∫ B, W (z.1 * B, B, z.2.1, (B⁻¹).val *ᵥ z.2.2) * wv C B ∂SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin k))
theorem lcc_Rz_of_lcc (C : UnitaryIdeleCharacterPair K) {W : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ W) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (LocalReduction C W) := by
  haveI : T2Space (LocalGLVectorTriple v k) := inferInstance
  let w : LocalGLVectorTriple v k × GLv (Fin k) v → ℂ := fun q => (W ∘ Tm) q * wv C q.2
  have l0 : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (W ∘ (Tm (v := v) (k := k))) := GeneralProductFunction.locallyConstantCompact_comp_homeomorph₂ Tm h
  have lw : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ w := ⟨l0.1.mul ((isLocallyConstant_wv C).comp_continuous continuous_snd), l0.2.mul_right⟩
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_, ?_⟩
  · filter_upwards [GeneralProductFunction.slice lw z] with a ha
    exact integral_congr_ae (.of_forall fun B => ha B)
  · have cq : IsCompact (Prod.fst '' tsupport w) := lw.2.isCompact.image continuous_fst
    refine HasCompactSupport.intro' cq cq.isClosed fun z hz => ?_
    have : ∀ B, w (z, B) = 0 := fun B => image_eq_zero_of_notMem_tsupport fun m => hz ⟨_, m, rfl⟩
    exact (integral_congr_ae (.of_forall this)).trans (by simp)
theorem red_pos (C : UnitaryIdeleCharacterPair K) (W : YL v k → ℂ) {p : X (Fv K v) k} (h : (mt p).det ≠ 0) :
    redL C W p = LocalReduction C W (GeneralLinearGroup.mkOfDetNeZero _ h, rw p, cl p) := dif_pos h
theorem red_neg (C : UnitaryIdeleCharacterPair K) (W : YL v k → ℂ) {p : X (Fv K v) k} (h : ¬ (mt p).det ≠ 0) : redL C W p = 0 := dif_neg h
theorem continuous_matrixPart_local : Continuous (mt : X (Fv K v) k → Matrix (Fin k) (Fin k) (Fv K v)) :=
  continuous_matrix fun a b => continuous_apply _
theorem c_rw : Continuous (rw : X (Fv K v) k → Fin k → Fv K v) := continuous_pi fun a => continuous_apply _
theorem c_cl : Continuous (cl : X (Fv K v) k → Fin k → Fv K v) := continuous_pi fun a => continuous_apply _
abbrev InvertibleLocus₂ (v : Pl K) (k : ℕ) : Type := {p : X (Fv K v) k // (mt p).det ≠ 0}
def sg (p : InvertibleLocus₂ v k) : LocalGLVectorTriple v k := (GeneralLinearGroup.mkOfDetNeZero _ p.2, rw p.1, cl p.1)
theorem continuous_sg₄ : Continuous (sg (v := v) (k := k)) := by
  refine Continuous.prodMk (Units.continuous_iff.2 ⟨?_, ?_⟩) ((c_rw.comp continuous_subtype_val).prodMk (c_cl.comp continuous_subtype_val))
  · exact continuous_matrixPart_local.comp continuous_subtype_val
  · have e : (fun p : InvertibleLocus₂ v k => ((GeneralLinearGroup.mkOfDetNeZero _ p.2)⁻¹ : GLv (Fin k) v).val) =
        fun p => ((mt p.1).det)⁻¹ • (mt p.1).adjugate := funext fun p => by
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    show Continuous (fun p : InvertibleLocus₂ v k => ((GeneralLinearGroup.mkOfDetNeZero _ p.2)⁻¹ : GLv (Fin k) v).val)
    rw [e]
    have c : Continuous fun p : InvertibleLocus₂ v k => mt p.1 := continuous_matrixPart_local.comp continuous_subtype_val
    exact (Continuous.inv₀ c.matrix_det fun p => p.2).smul c.matrix_adjugate
theorem lcc_redL_of_lcc (C : UnitaryIdeleCharacterPair K) {W : YL v k → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ W) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (redL C W) := by
  have lz := lcc_Rz_of_lcc C h
  let J : LocalGLVectorTriple v k → X (Fv K v) k := fun z => mk z.1.val z.2.1 z.2.2
  have cJ : Continuous J := by
    refine continuous_pi fun i => ?_
    rcases i with ⟨a, b⟩ | a | a
    · exact (continuous_apply_apply a b).comp (cval.comp continuous_fst)
    · exact (continuous_apply a).comp continuous_snd.fst
    · exact (continuous_apply a).comp continuous_snd.snd
  have Jc : IsCompact (J '' tsupport (LocalReduction C W)) := lz.2.isCompact.image cJ
  have zero : ∀ p ∉ J '' tsupport (LocalReduction C W), redL C W p = 0 := fun p hp => by
    by_cases d : (mt p).det ≠ 0
    · rw [red_pos C W d]
      refine image_eq_zero_of_notMem_tsupport fun m => hp ⟨_, m, ?_⟩
      funext i
      rcases i with ⟨a, b⟩ | a | a <;> rfl
    · exact red_neg C W d
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_, HasCompactSupport.intro Jc zero⟩
  by_cases d : (mt p).det ≠ 0
  · have o : IsOpen {p : X (Fv K v) k | (mt p).det ≠ 0} :=
      isOpen_ne_fun (Continuous.matrix_det continuous_matrixPart_local) continuous_const
    have l := (lz.1.comp_continuous continuous_sg₄).eventually_eq (⟨p, d⟩ : InvertibleLocus₂ v k)
    have : ∀ᶠ q in 𝓝 p, ∃ h : (mt q).det ≠ 0, LocalReduction C W (sg ⟨q, h⟩) = LocalReduction C W (sg ⟨p, d⟩) := by
      rw [← o.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨p, d⟩ : InvertibleLocus₂ v k), eventually_map]
      filter_upwards [l] with q hq
      exact ⟨q.2, hq⟩
    filter_upwards [this] with q ⟨hq, e⟩
    rw [red_pos C W hq, red_pos C W d]
    exact e
  · have : p ∉ J '' tsupport (LocalReduction C W) := by
      rintro ⟨z, -, rfl⟩
      exact d (GeneralLinearGroup.det z.1).ne_zero
    filter_upwards [Jc.isClosed.isOpen_compl.mem_nhds this] with q hq
    rw [zero q hq, zero p this]
end HaarProductFactorisation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace HaarProductFactorisation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
open SimpleTraceFormula.Soft (outS ins cp_outS_of_mem cp_outS_of_not_mem finiteAdelicGLSplitting cp_ins_of_mem cp_ins_of_not_mem)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
section rest
variable (S S1 : Finset (Pl K)) (W : ∀ v : Pl K, YL v k → ℂ) (A1 A2 : ArchimedeanGL₃ K k → ℂ) (P Q : ArchimedeanRowVector K (Fin k) → ℂ)
def Rest (x : Y (G K k) (AdelicRowVector K (Fin k))) : ℂ :=
  A1 x.1.1 * A2 x.2.1.1 * P (inf x.2.2.1) * Q (inf x.2.2.2) *
    (∏ v ∈ S1 \ S, W v (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2)) *
    if ∀ v ∉ S1, cp v x.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ cp v x.2.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cv v x.2.2.1‖ ≤ 1 ∧ ‖cv v x.2.2.2‖ ≤ 1
    then 1 else 0
variable {S S1}
theorem gen_rest (hS : S ⊆ S1) (x : Y (G K k) (AdelicRowVector K (Fin k))) : GeneralProductFunction.Gen S1 W A1 A2 P Q x =
    (∏ v ∈ S, W v (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2)) * Rest S S1 W A1 A2 P Q x := by
  simp only [GeneralProductFunction.Gen, Rest]
  rw [← Finset.prod_sdiff hS]
  ring
theorem rest_congr (hS : S ⊆ S1) {x x' : Y (G K k) (AdelicRowVector K (Fin k))} (h1 : x.1.1 = x'.1.1) (h2 : x.2.1.1 = x'.2.1.1)
    (h3 : inf x.2.2.1 = inf x'.2.2.1) (h4 : inf x.2.2.2 = inf x'.2.2.2)
    (h : ∀ v ∉ S, cp v x.1.2 = cp v x'.1.2 ∧ cp v x.2.1.2 = cp v x'.2.1.2 ∧ cv v x.2.2.1 = cv v x'.2.2.1 ∧ cv v x.2.2.2 = cv v x'.2.2.2) :
    Rest S S1 W A1 A2 P Q x = Rest S S1 W A1 A2 P Q x' := by
  have p : ∏ v ∈ S1 \ S, W v (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2) =
      ∏ v ∈ S1 \ S, W v (cp v x'.1.2, cp v x'.2.1.2, cv v x'.2.2.1, cv v x'.2.2.2) :=
    Finset.prod_congr rfl fun v hv => by
      obtain ⟨a, b, c, d⟩ := h v (Finset.mem_sdiff.1 hv).2
      rw [a, b, c, d]
  have q : (∀ v ∉ S1, cp v x.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ cp v x.2.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cv v x.2.2.1‖ ≤ 1 ∧ ‖cv v x.2.2.2‖ ≤ 1) ↔
      (∀ v ∉ S1, cp v x'.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ cp v x'.2.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cv v x'.2.2.1‖ ≤ 1 ∧ ‖cv v x'.2.2.2‖ ≤ 1) :=
    forall_congr' fun v => imp_congr_right fun hv => by
      obtain ⟨a, b, c, d⟩ := h v fun m => hv (hS m)
      rw [a, b, c, d]
  simp only [Rest, h1, h2, h3, h4, p, q]
end rest
section vec
theorem cv_vG_mulVec (v : Pl K) (h : G K k) (y : AdelicRowVector K (Fin k)) : cv v (adelicMatrixHom₂ h *ᵥ y) = (cp v h.2).val *ᵥ cv v y := funext fun i =>
  RingHom.map_mulVec (LocalHarmonicAnalysis.FlathNumberField.eV v) (adelicMatrixHom₂ h) y i
theorem archimedean_mulVec_congr {h h' : G K k} (e : h.1 = h'.1) {y y' : AdelicRowVector K (Fin k)} (e' : inf y = inf y') : inf (adelicMatrixHom₂ h *ᵥ y) = inf (adelicMatrixHom₂ h' *ᵥ y') := by
  have m : (adelicMatrixHom₂ h).map (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) = (adelicMatrixHom₂ h').map (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) := Matrix.ext fun a b => by
    show ((fun w => (h.1.1 w).val a b, fun w => (h.1.2 w).val a b) : ArchimedeanCompletionProduct K) = ((fun w => (h'.1.1 w).val a b, fun w => (h'.1.2 w).val a b) : ArchimedeanCompletionProduct K)
    rw [e]
  funext i
  have a := RingHom.map_mulVec (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (adelicMatrixHom₂ h) y i
  have b := RingHom.map_mulVec (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (adelicMatrixHom₂ h') y' i
  have c : (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) ∘ y = (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) ∘ y' := e'
  show (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) _ = (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) _
  rw [a, b, m, c]
theorem localComponent_mk (v : Pl K) (g : G K k) (x y : AdelicRowVector K (Fin k)) :
    cv v (mk (adelicMatrixHom₂ g) x y) = mk (cp v g.2).val (cv v x) (cv v y) := by
  funext i
  rcases i with ⟨a, b⟩ | a | a <;> rfl
end vec
section wt
variable (C : UnitaryIdeleCharacterPair K)
def th : IdeleGroup₃ K →* ℂ where
  toFun z := C.χ₂ z * ((√(abI z) : ℝ) : ℂ)
  map_one' := by simp [ideleNorm_one₂]
  map_mul' a b := by
    simp only [map_mul, ideleNorm_mul₃, Units.val_mul, Real.sqrt_mul (ideleNorm_pos₂ a).le, Complex.ofReal_mul]
    ring
def wtG (B : G K k) : ℂ := (C.χ₂ (adelicDet B) * √(ad B) : ℂ)⁻¹
theorem globalWeight_eq_inv_character_det (B : G K k) : wtG C B = (th C (adelicDet B))⁻¹ := rfl
theorem wv_eq_inv_th_det {v : Pl K} (b : GLv (Fin k) v) : wv C b = (th C (localIdeleEmbedding₂ v (GeneralLinearGroup.det b)))⁻¹ := by
  show _ = (C.χ₂ _ * ((√(abI _) : ℝ) : ℂ))⁻¹
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, GeneralLinearGroup.val_det_apply]
  rfl
theorem ev_localIdele_self (w : Pl K) (d : (Fv K w)ˣ) : ev w (localIdeleEmbedding₂ w d).2.val = d.val := ev_update_self _ _ _
theorem ev_localIdele_of_ne {v w : Pl K} (e : v ≠ w) (d : (Fv K w)ˣ) : ev v (localIdeleEmbedding₂ w d).2.val = 1 := by simp [localIdeleEmbedding₂, ev_update_ne e]
theorem detA_ins_eq_prod (S : Finset (Pl K)) (y : ∀ w : S, GLv (Fin k) w.1) :
    adelicDet ((1, ins S y) : G K k) = ∏ w : S, localIdeleEmbedding₂ w.1 (GeneralLinearGroup.det (y w)) := by
  refine Prod.ext ?_ (Units.ext (ext_ev fun v => ?_))
  · rw [Prod.fst_prod]
    simp [adelicDet, localIdeleEmbedding₂]
    exact ⟨rfl, rfl⟩
  · have a : ev v (adelicDet ((1, ins S y) : G K k)).2.val = (cp v (ins S y)).val.det := (ev v).map_det _
    rw [a, Prod.snd_prod, Units.coe_prod, map_prod]
    by_cases h : v ∈ S
    · rw [show cp v (ins S y) = y ⟨v, h⟩ from cp_ins_of_mem S y ⟨v, h⟩]
      rw [Finset.prod_eq_single (⟨v, h⟩ : S) (fun w _ n => ev_localIdele_of_ne (fun e => n (Subtype.ext e.symm)) _) (by simp), ev_localIdele_self]
      rfl
    · rw [show cp v (ins S y) = 1 from cp_ins_of_not_mem S y h, Finset.prod_eq_one fun w _ => ev_localIdele_of_ne (fun e => h (by rw [e]; exact w.2)) _]
      simp
theorem wt_split (S : Finset (Pl K)) (B : G K k) : wtG C B = wtG C (B.1, outS S B.2) * ∏ w : S, wv C (cp w.1 B.2) := by
  have e : B = (B.1, outS S B.2) * (1, ins S fun w => cp w.1 B.2) := Prod.ext (by simp) (by
    show B.2 = B.2 * (ins S fun v => SimpleTraceFormula.cp v.1 B.2)⁻¹ * ins S fun v => SimpleTraceFormula.cp v.1 B.2
    rw [inv_mul_cancel_right])
  have d : adelicDet B = adelicDet ((B.1, outS S B.2) : G K k) * ∏ w : S, localIdeleEmbedding₂ w.1 (GeneralLinearGroup.det (cp w.1 B.2)) := by
    conv_lhs => rw [e]
    rw [adelicDet_mul, detA_ins_eq_prod]
  rw [globalWeight_eq_inv_character_det, globalWeight_eq_inv_character_det, d, map_mul, mul_inv, map_prod]
  simp only [wv_eq_inv_th_det, Finset.prod_inv_distrib]
end wt
end HaarProductFactorisation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace HaarProductFactorisation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem itc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℂ) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (a : E) :
    ‖iteratedFDeriv ℝ m (fun a => f a * c) a‖ = ‖c‖ * ‖iteratedFDeriv ℝ m f a‖ := by
  have : (fun a => f a * c) = c • f := funext fun a => by simp [mul_comm]
  rw [this, iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul]
section fam
variable {α : Type} [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasureOnCompacts μ]
theorem isSchwartzBruhatWithBounds_integral (Ψ : α → AdelicRowVector K ι → ℂ) {Ω : Set α} (hΩ : IsCompact Ω) {L : ℕ} (hc : ∀ p, Continuous fun B => Ψ B p)
    (h0 : ∀ B ∉ Ω, Ψ B = 0) (hB : ∀ m N, ∃ M, ∀ B, IsSchwartzBruhatWithBounds L m N M (Ψ B)) {w : α → ℂ} (hw : Continuous w) (m N : ℕ) :
    ∃ M, IsSchwartzBruhatWithBounds L m N M (fun p => ∫ B, Ψ B p * w B ∂μ) := by
  have mΩ : MeasurableSet Ω := hΩ.measurableSet
  let ind : α → ℝ := Ω.indicator fun y => ‖w y‖
  have ii : Integrable ind μ := (integrable_indicator_iff mΩ).2 (hw.norm.continuousOn.integrableOn_compact hΩ)
  have cd : ∀ y b, ContDiff ℝ ∞ fun a => Ψ y (jn a b) := fun y b => by
    obtain ⟨M, hM⟩ := hB 0 0
    exact (hM y).2.2.1 b
  have key : ∀ i (N' : ℕ) (M : ℝ), (∀ B, ∀ a b, ‖iteratedFDeriv ℝ i (fun a => Ψ B (jn a b)) a‖ ≤ M * (1 + ‖a‖) ^ (-(N' : ℝ))) →
      ∀ y a b, ‖iteratedFDeriv ℝ i (fun a => Ψ y (jn a b) * w y) a‖ ≤ M * (1 + ‖a‖) ^ (-(N' : ℝ)) * ind y := by
    intro i N' M h y a b
    by_cases hy : y ∈ Ω
    · rw [itc _ (cd y b), show ind y = ‖w y‖ from Set.indicator_of_mem hy _, mul_comm]
      exact mul_le_mul_of_nonneg_right (h y a b) (norm_nonneg _)
    · have : (fun a => Ψ y (jn a b) * w y) = 0 := funext fun a => by simp [h0 y hy]
      have e0 : iteratedFDeriv ℝ i (fun a => Ψ y (jn a b) * w y) a = 0 := by
        rw [this]; exact congrFun (iteratedFDeriv_zero_fun (𝕜 := ℝ) (n := i)) a
      rw [e0, show ind y = 0 from Set.indicator_of_notMem hy _, mul_zero, norm_zero]
  have si : ∀ b, _ := fun b => RankinSelbergTheory.A1.smooth_int (ν := μ) (s := Set.univ) (F := fun y a => Ψ y (jn a b) * w y) isOpen_univ
    (fun y => ((cd y b).mul contDiff_const).contDiffOn)
    (fun a _ => ((hc _).mul hw).aestronglyMeasurable) (fun i => by
      obtain ⟨M, hM⟩ := hB i 0
      refine ⟨fun y => M * ind y, ii.const_mul M, fun y a _ => ?_⟩
      have := key i 0 M (fun B a b => (hM B).2.2.2 i le_rfl a b) y a b
      simpa using this)
  obtain ⟨M, hM⟩ := hB m N
  refine ⟨M * ∫ y, ind y ∂μ, fun p hp => ?_, fun a b c hc' => ?_, fun b => ?_, fun i hi a b => ?_⟩
  · by_contra n
    refine hp ?_
    have : ∀ B, Ψ B p = 0 := fun B => by
      by_contra h
      exact n ((hM B).1 p h)
    simp [this]
  · exact integral_congr_ae (.of_forall fun B => by
      show Ψ B _ * w B = Ψ B _ * w B
      rw [(hM B).2.1 a b c hc'])
  · exact contDiffOn_univ.1 (si b).1
  · obtain ⟨_, e⟩ := (si b).2 i a (Set.mem_univ _)
    rw [e]
    have kb := key i N M (fun B a b => (hM B).2.2.2 i hi a b)
    have := norm_integral_le_of_norm_le (μ := μ) (f := fun y => iteratedFDeriv ℝ i (fun a => Ψ y (jn a b) * w y) a)
      (ii.const_mul (M * (1 + ‖a‖) ^ (-(N : ℝ)))) (.of_forall fun y => kb y a b)
    rw [integral_const_mul] at this
    refine this.trans (le_of_eq (by ring))
end fam
section mix
def eS (S : Finset (Pl K)) : FiniteAdeles₄ K := FiniteAdeles₄.mk' (fun w => if w ∈ S then 0 else 1) (.of_forall fun w => by split_ifs <;> simp)
theorem ev_outsideIdempotent (S : Finset (Pl K)) (w) : ev w (eS S) = if w ∈ S then 0 else 1 := rfl
theorem outsideIdempotent_mem_integralAdeles (S : Finset (Pl K)) : eS S ∈ IntegralFiniteAdeles₃ K := mem_integralFiniteAdeles.2 fun w => by rw [ev_outsideIdempotent]; split_ifs <;> simp
def mx (S : Finset (Pl K)) (q r : FiniteAdeles₄ K) : FiniteAdeles₄ K := eS S * r + (1 - eS S) * q
theorem ev_mix_of_mem {S : Finset (Pl K)} {w} (h : w ∈ S) (q r : FiniteAdeles₄ K) : ev w (mx S q r) = ev w q := by
  simp [mx, ev_outsideIdempotent, h]
theorem ev_mix_of_not_mem {S : Finset (Pl K)} {w} (h : w ∉ S) (q r : FiniteAdeles₄ K) : ev w (mx S q r) = ev w r := by
  simp [mx, ev_outsideIdempotent, h]
def mixAdelicVector (S : Finset (Pl K)) (q p : AdelicRowVector K ι) : AdelicRowVector K ι := fun i => ((p i).1, mx S (q i).2 (p i).2)
theorem cv_mixV_of_mem {S : Finset (Pl K)} {w} (h : w ∈ S) (q p : AdelicRowVector K ι) : cv w (mixAdelicVector S q p) = cv w q :=
  funext fun i => ev_mix_of_mem h _ _
theorem cv_mixV_of_not_mem {S : Finset (Pl K)} {w} (h : w ∉ S) (q p : AdelicRowVector K ι) : cv w (mixAdelicVector S q p) = cv w p :=
  funext fun i => ev_mix_of_not_mem h _ _
theorem unitIndicator_periodic (v : Pl K) (L : ℕ) (x c : ι → FiniteAdeles₄ K) (hc : ∀ i, c i ∈ IntegralFiniteAdeles₃ K) :
    unitBallIndicator v (fun i => ev v (x i + L * c i)) = unitBallIndicator v (fun i => ev v (x i)) := by
  have nl : ∀ i, ‖ev v (L * c i)‖ ≤ 1 := fun i => mem_integralFiniteAdeles.1 (mul_mem (natCast_mem (IntegralFiniteAdeles₃ K) L) (hc i)) v
  have : ‖(fun i => ev v (x i + L * c i))‖ ≤ 1 ↔ ‖(fun i => ev v (x i))‖ ≤ 1 := by
    simp only [pi_norm_le_iff_of_nonneg zero_le_one, map_add]
    refine forall_congr' fun i => ⟨fun h => ?_, fun h => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (nl i))⟩
    have := IsUltrametricDist.norm_add_le_max (ev v (x i) + ev v (L * c i)) (-(ev v (L * c i)))
    rw [add_neg_cancel_right, norm_neg] at this
    exact this.trans (max_le h (nl i))
  simp only [unitBallIndicator, this]
theorem sch_tn_comp_mixV (S : Finset (Pl K)) (q : AdelicRowVector K ι) {Φ : AdelicRowVector K ι → ℂ} {L : ℕ} (L0 : 0 < L) (h : ∀ m N : ℕ, ∃ M, IsSchwartzBruhatWithBounds L m N M Φ) :
    IsAdelicSchwartzBruhat (tn S unitBallIndicator fun p => Φ (mixAdelicVector S q p)) := by
  obtain ⟨M₀, h₀⟩ := h 0 0
  have nc : ∀ b : ι → FiniteAdeles₄ K, ∀ a a' : ArchimedeanRowVector K ι, (∏ v ∈ S, unitBallIndicator v (cv v (jn a b))) = ∏ v ∈ S, unitBallIndicator v (cv v (jn a' b)) := fun _ _ _ => rfl
  have pr1 : ∀ p : AdelicRowVector K ι, ‖∏ v ∈ S, unitBallIndicator v (cv v p)‖ ≤ 1 := fun p => by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
    unfold unitBallIndicator; split_ifs <;> simp
  have mj : ∀ (a : ArchimedeanRowVector K ι) (b : ι → FiniteAdeles₄ K), mixAdelicVector S q (jn a b) = jn a fun i => mx S (q i).2 (b i) := fun _ _ => rfl
  refine ⟨L, L0, fun p hp => ?_, fun a b c hc => ?_, fun b => ?_, fun m N => ?_⟩
  · obtain ⟨h1, h2⟩ := (mul_ne_zero_iff.1 hp)
    have lv := h₀.1 _ h2
    intro i
    refine mem_integralFiniteAdeles.2 fun w => ?_
    by_cases hw : w ∈ S
    · have o := Finset.prod_ne_zero_iff.1 h1 w hw
      have : ‖cv w p‖ ≤ 1 := by
        by_contra n
        exact o (by simp [unitBallIndicator, n])
      have e := (pi_norm_le_iff_of_nonneg zero_le_one).1 this i
      rw [map_mul]
      rw [norm_mul]
      have := mem_integralFiniteAdeles.1 (natCast_mem (IntegralFiniteAdeles₃ K) L) w
      exact mul_le_one₀ this (norm_nonneg _) e
    · have := mem_integralFiniteAdeles.1 (lv i) w
      have e : ev w (mixAdelicVector S q p i).2 = ev w (p i).2 := ev_mix_of_not_mem hw _ _
      rw [map_mul, e] at this
      rw [map_mul]; exact this
  · have e1 : (∏ v ∈ S, unitBallIndicator v (cv v (jn a fun i => b i + L * c i))) = ∏ v ∈ S, unitBallIndicator v (cv v (jn a b)) :=
      Finset.prod_congr rfl fun v _ => unitIndicator_periodic v L b c hc
    have e2 : (fun i => mx S (q i).2 (b i + L * c i)) = fun i => mx S (q i).2 (b i) + L * (eS S * c i) := funext fun i => by
      simp only [mx]; ring
    simp only [tn, e1, mj, e2]
    rw [h₀.2.1 a _ (fun i => eS S * c i) fun i => mul_mem (outsideIdempotent_mem_integralAdeles S) (hc i)]
  · show ContDiff ℝ ∞ fun a => (∏ v ∈ S, unitBallIndicator v (cv v (jn (0 : ArchimedeanRowVector K ι) b))) * Φ (jn a fun i => mx S (q i).2 (b i))
    exact contDiff_const.mul (h₀.2.2.1 _)
  · obtain ⟨M, hM⟩ := h m N
    refine ⟨M, fun a b => ?_⟩
    have e : (fun a => tn S unitBallIndicator (fun p => Φ (mixAdelicVector S q p)) (jn a b)) =
        fun a => Φ (jn a fun i => mx S (q i).2 (b i)) * ∏ v ∈ S, unitBallIndicator v (cv v (jn (0 : ArchimedeanRowVector K ι) b)) := funext fun a => by
      simp only [tn, mj]; rw [mul_comm]; rfl
    rw [e, itc _ (hM.2.2.1 _)]
    have t := hM.2.2.2 m le_rfl a fun i => mx S (q i).2 (b i)
    exact (mul_le_of_le_one_left (norm_nonneg _) (pr1 _)).trans t
end mix
end HaarProductFactorisation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace HaarProductFactorisation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
open SimpleTraceFormula.Soft (outS ins cp_outS_of_mem cp_outS_of_not_mem finiteAdelicGLSplitting cp_ins_of_mem cp_ins_of_not_mem)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
def prodE {A B C D : Type} [Group A] [Group B] [Group C] [Group D] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (e : B ≃ₜ* C × D) : A × B ≃ₜ* (A × C) × D :=
  { toFun := fun g => ((g.1, (e g.2).1), (e g.2).2)
    invFun := fun x => (x.1.1, e.symm (x.1.2, x.2))
    left_inv := fun g => Prod.ext rfl (e.symm_apply_apply g.2)
    right_inv := fun x => by simp
    map_mul' := fun a b => by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
def eG (S : Finset (Pl K)) : G K k ≃ₜ* (ArchimedeanGL₃ K k × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ k S) × ∀ w : S, GLv (Fin k) w.1 := prodE (finiteAdelicGLSplitting S)
section pt
variable (C : UnitaryIdeleCharacterPair K) (S S1 : Finset (Pl K)) (W : ∀ v : Pl K, YL v k → ℂ) (c : ℂ) (A1 A2 : ArchimedeanGL₃ K k → ℂ) (P Q : ArchimedeanRowVector K (Fin k) → ℂ)
  (g : G K k) (x y : AdelicRowVector K (Fin k))
def phi (B : ArchimedeanGL₃ K k × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ k S) : ℂ :=
  c * Rest S S1 W A1 A2 P Q (g * (B.1, B.2.1), (B.1, B.2.1), x, adelicMatrixHom₂ ((B.1, B.2.1) : G K k)⁻¹ *ᵥ y) * wtG C (B.1, B.2.1)
def aw (w : S) (b : GLv (Fin k) w.1) : ℂ :=
  W w.1 (cp w.1 g.2 * b, b, cv w.1 x, (b⁻¹).val *ᵥ cv w.1 y) * wv C b
variable {S S1}
theorem pt (hS : S ⊆ S1) (B : G K k) :
    (c * GeneralProductFunction.Gen S1 W A1 A2 P Q (g * B, B, x, adelicMatrixHom₂ B⁻¹ *ᵥ y)) * (C.χ₂ (adelicDet B) * √(ad B) : ℂ)⁻¹ =
      phi C S S1 W c A1 A2 P Q g x y (eG S B).1 * ∏ w : S, aw C S W g x y w ((eG S B).2 w) := by
  let B' : G K k := (B.1, outS S B.2)
  have r : Rest S S1 W A1 A2 P Q (g * B, B, x, adelicMatrixHom₂ B⁻¹ *ᵥ y) = Rest S S1 W A1 A2 P Q (g * B', B', x, adelicMatrixHom₂ B'⁻¹ *ᵥ y) :=
    rest_congr W A1 A2 P Q hS rfl rfl rfl (archimedean_mulVec_congr (h := B⁻¹) (h' := B'⁻¹) rfl rfl) fun v hv => by
      have o : cp v B.2 = cp v (outS S B.2) := (cp_outS_of_not_mem S B.2 hv).symm
      refine ⟨?_, o, rfl, ?_⟩
      · show cp v (g.2 * B.2) = cp v (g.2 * outS S B.2)
        rw [map_mul, map_mul, o]
      · show cv v (adelicMatrixHom₂ B⁻¹ *ᵥ y) = cv v (adelicMatrixHom₂ B'⁻¹ *ᵥ y)
        rw [cv_vG_mulVec, cv_vG_mulVec]
        show (cp v (B.2)⁻¹).val *ᵥ _ = (cp v (outS S B.2)⁻¹).val *ᵥ _
        rw [map_inv, map_inv, o]
  have p : ∏ v ∈ S, W v (cp v (g * B).2, cp v B.2, cv v x, cv v (adelicMatrixHom₂ B⁻¹ *ᵥ y)) =
      ∏ w : S, W w.1 (cp w.1 g.2 * cp w.1 B.2, cp w.1 B.2, cv w.1 x, ((cp w.1 B.2)⁻¹).val *ᵥ cv w.1 y) := by
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [cv_vG_mulVec]
    show W w.1 (cp w.1 (g.2 * B.2), cp w.1 B.2, cv w.1 x, (cp w.1 (B.2)⁻¹).val *ᵥ _) = _
    rw [map_mul, map_inv]
  rw [gen_rest W A1 A2 P Q hS]
  show (c * ((∏ v ∈ S, W v (cp v (g * B).2, cp v B.2, cv v x, cv v (adelicMatrixHom₂ B⁻¹ *ᵥ y))) * _)) * wtG C B = _
  rw [p, r, wt_split C S B]
  show _ = (c * Rest S S1 W A1 A2 P Q (g * B', B', x, adelicMatrixHom₂ B'⁻¹ *ᵥ y) * wtG C B') *
    ∏ w : S, (W w.1 (cp w.1 g.2 * cp w.1 B.2, cp w.1 B.2, cv w.1 x, ((cp w.1 B.2)⁻¹).val *ᵥ cv w.1 y) * wv C (cp w.1 B.2))
  rw [Finset.prod_mul_distrib]
  ring
end pt
theorem red_mk (C : UnitaryIdeleCharacterPair K) {v : Pl K} (W : YL v k → ℂ) (γ : GLv (Fin k) v) (x y : Fin k → Fv K v) :
    redL C W (mk γ.val x y) = LocalReduction C W (γ, x, y) := by
  have d : (mt (mk γ.val x y : X (Fv K v) k)).det ≠ 0 := (GeneralLinearGroup.det γ).ne_zero
  rw [red_pos C W d]
  have : GeneralLinearGroup.mkOfDetNeZero _ d = γ := Units.ext rfl
  rw [this]
  rfl
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem factor (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) [μ.IsHaarMeasure] {S S1 : Finset (Pl K)} (hS : S ⊆ S1)
    (W : ∀ v : Pl K, YL v k → ℂ) (c : ℂ) (A1 A2 : ArchimedeanGL₃ K k → ℂ) (P Q : ArchimedeanRowVector K (Fin k) → ℂ) :
    ∃ H : G K k → AdelicRowVector K (Fin k) → AdelicRowVector K (Fin k) → ℂ,
      (∀ g x y, Red C μ (fun z => c * GeneralProductFunction.Gen S1 W A1 A2 P Q z) g x y =
        (∏ v ∈ S, redL C (W v) (cv v (mk (adelicMatrixHom₂ g) x y))) * H g x y) ∧
      ∀ g g' x x' y y', g.1 = g'.1 → inf x = inf x' → inf y = inf y' →
        (∀ v ∉ S, cp v g.2 = cp v g'.2 ∧ cv v x = cv v x' ∧ cv v y = cv v y') → H g x y = H g' x' y' := by
  let iS : MeasurableSpace (SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ k S) := SimpleTraceFormula.mGS S
  haveI lA : SimpleTraceFormula.LG (G K k) := SimpleTraceFormula.Soft.locallyCompactGroup_adelicGL
  haveI lI : SimpleTraceFormula.LG (ArchimedeanGL₃ K k) := SimpleTraceFormula.Soft.locallyCompactGroup_archimedeanGL
  haveI lS : SimpleTraceFormula.LG (SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ k S) := SimpleTraceFormula.Soft.locallyCompactGroup_glAwayFromS S
  haveI lv : ∀ w : S, SimpleTraceFormula.LG (GLv (Fin k) w.1) := fun w => SimpleTraceFormula.Soft.locallyCompactGroup_localGL w.1
  haveI l1 : SimpleTraceFormula.LG (ArchimedeanGL₃ K k × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ k S) := { toBorelSpace := inferInstance }
  let m₁ : Measure (ArchimedeanGL₃ K k × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ k S) := Measure.haar
  let m₂ : ∀ w : S, Measure (GLv (Fin k) w.1) := fun w => SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup w.1 (Fin k))
  haveI h₂ : ∀ w : S, (m₂ w).IsHaarMeasure := fun w => (SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open ⟨1, one_mem _⟩).1
  obtain ⟨c₀, hc₀⟩ := haar_fact (eG S) μ m₁ m₂
  refine ⟨fun g x y => (c₀ : ℂ) * ∫ B, phi C S S1 W c A1 A2 P Q g x y B ∂m₁, fun g x y => ?_, fun g g' x x' y y' e1 e2 e3 e => ?_⟩
  · have a : Red C μ (fun z => c * GeneralProductFunction.Gen S1 W A1 A2 P Q z) g x y =
        ∫ B, phi C S S1 W c A1 A2 P Q g x y (eG S B).1 * ∏ w : S, aw C S W g x y w ((eG S B).2 w) ∂μ :=
      integral_congr_ae (.of_forall fun B => pt C W c A1 A2 P Q g x y hS B)
    rw [a, hc₀]
    have b : ∀ w : S, ∫ t, aw C S W g x y w t ∂m₂ w = redL C (W w.1) (cv w.1 (mk (adelicMatrixHom₂ g) x y)) := fun w => by
      rw [localComponent_mk, red_mk]
      rfl
    simp only [b]
    rw [Finset.prod_coe_sort S fun v => redL C (W v) (cv v (mk (adelicMatrixHom₂ g) x y))]
    ring
  · have : phi C S S1 W c A1 A2 P Q g x y = phi C S S1 W c A1 A2 P Q g' x' y' := funext fun B => by
      let B' : G K k := (B.1, B.2.1)
      have rr : Rest S S1 W A1 A2 P Q (g * B', B', x, adelicMatrixHom₂ B'⁻¹ *ᵥ y) = Rest S S1 W A1 A2 P Q (g' * B', B', x', adelicMatrixHom₂ B'⁻¹ *ᵥ y') :=
        rest_congr W A1 A2 P Q hS (by show g.1 * B.1 = g'.1 * B.1; rw [e1]) rfl e2
          (show inf (adelicMatrixHom₂ B'⁻¹ *ᵥ y) = inf (adelicMatrixHom₂ B'⁻¹ *ᵥ y') from archimedean_mulVec_congr rfl e3) fun v hv => by
            obtain ⟨a, b, d⟩ := e v hv
            refine ⟨?_, rfl, b, ?_⟩
            · show cp v (g.2 * B.2.1) = cp v (g'.2 * B.2.1)
              rw [map_mul, map_mul, a]
            · show cv v (adelicMatrixHom₂ B'⁻¹ *ᵥ y) = cv v (adelicMatrixHom₂ B'⁻¹ *ᵥ y')
              rw [cv_vG_mulVec, cv_vG_mulVec, d]
      exact congrArg (fun t => c * t * wtG C B') rr
    simp only [this]
end HaarProductFactorisation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace HaarProductFactorisation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
open SimpleTraceFormula.Soft (outS ins cp_outS_of_mem cp_outS_of_not_mem finiteAdelicGLSplitting cp_ins_of_mem cp_ins_of_not_mem)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
def mixFiniteAdelicGL (S : Finset (Pl K)) (a b : GF K k) : GF K k := outS S b * ins S fun w => cp w.1 a
theorem cp_mixF_of_mem {S : Finset (Pl K)} {v : Pl K} (h : v ∈ S) (a b : GF K k) : cp v (mixFiniteAdelicGL S a b) = cp v a := by
  show SimpleTraceFormula.cp v (outS S b * ins S fun w => SimpleTraceFormula.cp w.1 a) = SimpleTraceFormula.cp v a
  rw [map_mul, cp_outS_of_mem S b h, one_mul]
  exact cp_ins_of_mem S _ ⟨v, h⟩
theorem cp_mixF_of_not_mem {S : Finset (Pl K)} {v : Pl K} (h : v ∉ S) (a b : GF K k) : cp v (mixFiniteAdelicGL S a b) = cp v b := by
  show SimpleTraceFormula.cp v (outS S b * ins S fun w => SimpleTraceFormula.cp w.1 a) = SimpleTraceFormula.cp v b
  rw [map_mul, cp_outS_of_not_mem S b h, cp_ins_of_not_mem S _ h, mul_one]
def mixAdelicGL (S : Finset (Pl K)) (a b : G K k) : G K k := (b.1, mixFiniteAdelicGL S a.2 b.2)
theorem mix_mk (S : Finset (Pl K)) (g₁ g : G K k) (x₁ y₁ x y : AdelicRowVector K (Fin k)) :
    mixAdelicVector S (mk (adelicMatrixHom₂ g₁) x₁ y₁) (mk (adelicMatrixHom₂ g) x y) = mk (adelicMatrixHom₂ (mixAdelicGL S g₁ g)) (mixAdelicVector S x₁ x) (mixAdelicVector S y₁ y) := by
  funext i
  rcases i with ⟨a, b⟩ | a | a
  · refine Prod.ext rfl (ext_ev fun w => ?_)
    show ev w (mx S (g₁.2.val a b) (g.2.val a b)) = (cp w (mixFiniteAdelicGL S g₁.2 g.2)).val a b
    by_cases h : w ∈ S
    · rw [ev_mix_of_mem h, cp_mixF_of_mem h]; rfl
    · rw [ev_mix_of_not_mem h, cp_mixF_of_not_mem h]; rfl
  · rfl
  · rfl
theorem continuous_globalWeight (C : UnitaryIdeleCharacterPair K) : Continuous (wtG C (k := k)) := by
  have c1 : Continuous fun B : G K k => ((C.χ₂ (adelicDet B) : ℂˣ) : ℂ) := Units.continuous_val.comp (C.c₂.comp continuous_adelicDet)
  have c2 : Continuous fun B : G K k => ((√(ad B) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp abDet_cont)
  refine (c1.mul c2).inv₀ fun B => mul_ne_zero (Units.ne_zero _) ?_
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (ideleNorm_pos₂ _)).ne'
theorem ext_gen (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) [μ.IsHaarMeasure] (hL : SchwartzBruhatCalculus) {S S' S1 : Finset (Pl K)} (hS : S ⊆ S1)
    (hS' : S ⊆ S') (W : ∀ v : Pl K, YL v k → ℂ) (c : ℂ) (A1 A2 : ArchimedeanGL₃ K k → ℂ) (P Q : ArchimedeanRowVector K (Fin k) → ℂ)
    (hF : Fam S' fun z => c * GeneralProductFunction.Gen S1 W A1 A2 P Q z) :
    ∃ Φ, Away S Φ ∧ IsRed C μ S' (fun z => c * GeneralProductFunction.Gen S1 W A1 A2 P Q z) (tn S (fun v => redL C (W v)) Φ) := by
  obtain ⟨-, Ψ, Ω, L, hΩ, L0, cΨ, h0, hB, hE⟩ := hF
  let Φ₁ : X (AdeleRingProduct K) k → ℂ := fun p => ∫ B, Ψ B p * wtG C B ∂μ
  have sb : ∀ m N : ℕ, ∃ M, IsSchwartzBruhatWithBounds L m N M Φ₁ := fun m N =>
    isSchwartzBruhatWithBounds_integral μ Ψ hΩ (fun p => cΨ.comp (continuous_id.prodMk continuous_const)) h0 hB (continuous_globalWeight C) m N
  have red1 : ∀ g x y, Red C μ (fun z => c * GeneralProductFunction.Gen S1 W A1 A2 P Q z) g x y = if UnS S' g then Φ₁ (mk (adelicMatrixHom₂ g) x y) else 0 := fun g x y => by
    by_cases u : UnS S' g
    · rw [if_pos u]
      exact integral_congr_ae (.of_forall fun B => by
        show _ * _ = _ * wtG C B
        rw [hE, if_pos u]; rfl)
    · rw [if_neg u]
      refine (integral_congr_ae (.of_forall fun B => ?_)).trans (integral_zero _ _)
      show _ * _ = (0 : ℂ)
      rw [hE, if_neg u, zero_mul]
  obtain ⟨H, hH, hc⟩ := factor C μ hS W c A1 A2 P Q
  have s0 := sch_tn_comp_mixV S (0 : X (AdeleRingProduct K) k) L0 sb
  by_cases z : ∀ g x y, Red C μ (fun z => c * GeneralProductFunction.Gen S1 W A1 A2 P Q z) g x y = 0
  · refine ⟨0, ⟨fun _ _ _ _ => rfl, ?_⟩, fun g x y => ?_⟩
    · have := (hL.1 K (MatrixRowColumnIndex k)).2.2.2.1 0 _ s0
      convert this using 1
      funext p
      simp [tn]
    · rw [z, show tn S (fun v => redL C (W v)) 0 (mk (adelicMatrixHom₂ g) x y) = 0 by simp [tn]]
      simp
  · push Not at z
    obtain ⟨g₁, x₁, y₁, n⟩ := z
    let q : X (AdeleRingProduct K) k := mk (adelicMatrixHom₂ g₁) x₁ y₁
    let R₁ : ℂ := ∏ v ∈ S, redL C (W v) (cv v q)
    have R0 : R₁ ≠ 0 := fun e => n (by rw [hH]; exact mul_eq_zero_of_left e _)
    refine ⟨fun p => R₁⁻¹ * Φ₁ (mixAdelicVector S q p), ⟨fun p p' e1 e2 => ?_, ?_⟩, fun g x y => ?_⟩
    · have : mixAdelicVector S q p = mixAdelicVector S q p' := funext fun i => Prod.ext (congrFun e1 i) (ext_ev fun w => by
        by_cases h : w ∈ S
        · exact (ev_mix_of_mem h _ _).trans (ev_mix_of_mem h _ _).symm
        · exact (ev_mix_of_not_mem h _ _).trans ((congrFun (e2 w h) i).trans (ev_mix_of_not_mem h _ _).symm))
      simp only [this]
    · have s1 := (hL.1 K (MatrixRowColumnIndex k)).2.2.2.1 R₁⁻¹ _ (sch_tn_comp_mixV S q L0 sb)
      convert s1 using 1
      funext p
      simp only [tn, Pi.smul_apply, smul_eq_mul]
      ring
    · by_cases u : UnS S' g
      · rw [if_pos u]
        have u' : UnS S' (mixAdelicGL S g₁ g) := fun v hv => by
          show ‖(cp v (mixFiniteAdelicGL S g₁.2 g.2)).val.det‖ = 1
          rw [cp_mixF_of_not_mem fun m => hv (hS' m)]
          exact u v hv
        have e1 := mix_mk S g₁ g x₁ y₁ x y
        have r1 := red1 (mixAdelicGL S g₁ g) (mixAdelicVector S x₁ x) (mixAdelicVector S y₁ y)
        rw [if_pos u'] at r1
        have h2 := hH (mixAdelicGL S g₁ g) (mixAdelicVector S x₁ x) (mixAdelicVector S y₁ y)
        have pp : ∏ v ∈ S, redL C (W v) (cv v (mk (adelicMatrixHom₂ (mixAdelicGL S g₁ g)) (mixAdelicVector S x₁ x) (mixAdelicVector S y₁ y))) = R₁ :=
          Finset.prod_congr rfl fun v hv => by rw [← e1, cv_mixV_of_mem hv]
        have hq := hc (mixAdelicGL S g₁ g) g (mixAdelicVector S x₁ x) x (mixAdelicVector S y₁ y) y rfl rfl rfl fun v hv =>
          ⟨cp_mixF_of_not_mem hv _ _, cv_mixV_of_not_mem hv _ _, cv_mixV_of_not_mem hv _ _⟩
        show _ = (∏ v ∈ S, redL C (W v) (cv v (mk (adelicMatrixHom₂ g) x y))) * (R₁⁻¹ * Φ₁ (mixAdelicVector S q (mk (adelicMatrixHom₂ g) x y)))
        rw [hH g x y, show mixAdelicVector S q (mk (adelicMatrixHom₂ g) x y) = _ from e1, ← r1, h2, pp, hq]
        field_simp
      · rw [if_neg u, red1, if_neg u]
end HaarProductFactorisation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em ArchimedeanFourierTransform₂)
namespace HaarProductFactorisation
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
theorem gen_ext {S' S1 : Finset (Pl K)} (h : S' ⊆ S1) (F : ∀ v : Pl K, YL v k → ℂ) (A1 A2 : ArchimedeanGL₃ K k → ℂ) (P Q : ArchimedeanRowVector K (Fin k) → ℂ)
    (x : Y (G K k) (AdelicRowVector K (Fin k))) : GeneralProductFunction.Gen S' F A1 A2 P Q x =
      GeneralProductFunction.Gen S1 (fun v => if v ∈ S' then F v else GeneralProductFunction.unitLocalDatum v) A1 A2 P Q x := by
  let cn : Pl K → Prop := fun v => cp v x.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ cp v x.2.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cv v x.2.2.1‖ ≤ 1 ∧ ‖cv v x.2.2.2‖ ≤ 1
  let W : ∀ v : Pl K, YL v k → ℂ := fun v => if v ∈ S' then F v else GeneralProductFunction.unitLocalDatum v
  have p1 : ∏ v ∈ S1 \ S', W v (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2) = if ∀ v ∈ S1 \ S', cn v then 1 else 0 := by
    have e : ∀ v ∈ S1 \ S', W v (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2) = if cn v then 1 else 0 := fun v hv => by
      simp only [W, if_neg (Finset.mem_sdiff.1 hv).2]
      rfl
    rw [Finset.prod_congr rfl e, Finset.prod_ite_zero]
    simp only [Finset.prod_const_one]
  have p2 : ∏ v ∈ S', W v (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2) =
      ∏ v ∈ S', F v (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2) :=
    Finset.prod_congr rfl fun v hv => by simp only [W, if_pos hv]
  have p3 : (if ∀ v ∉ S', cn v then (1 : ℂ) else 0) = (if ∀ v ∈ S1 \ S', cn v then 1 else 0) * if ∀ v ∉ S1, cn v then 1 else 0 := by
    by_cases a : ∀ v ∉ S', cn v
    · rw [if_pos a, if_pos fun v hv => a v (Finset.mem_sdiff.1 hv).2, if_pos fun v hv => a v fun m => hv (h m), one_mul]
    · rw [if_neg a]
      push Not at a
      obtain ⟨v, m, n⟩ := a
      by_cases b : v ∈ S1
      · rw [if_neg (show ¬ ∀ v ∈ S1 \ S', cn v from fun e => n (e v (Finset.mem_sdiff.2 ⟨b, m⟩))), zero_mul]
      · rw [if_neg (show ¬ ∀ v ∉ S1, cn v from fun e => n (e v b)), mul_zero]
  simp only [GeneralProductFunction.Gen]
  show _ * (if ∀ v ∉ S', cn v then (1 : ℂ) else 0) = _ * (∏ v ∈ S1, W v _) * if ∀ v ∉ S1, cn v then (1 : ℂ) else 0
  rw [← Finset.prod_sdiff h, p1, p2, p3]
  ring
theorem tensorLocal_congr {S : Finset (Pl K)} {ι : Type} [Fintype ι] {g g' : ∀ v : Pl K, (ι → Fv K v) → ℂ} (h : ∀ v ∈ S, g v = g' v) (Φ : AdelicRowVector K ι → ℂ) :
    tn S g Φ = tn S g' Φ := funext fun p => by
  simp only [tn]
  rw [Finset.prod_congr rfl fun v hv => by rw [h v hv]]
end HaarProductFactorisation
open HaarProductFactorisation in
theorem extR_of_extF (hL : SchwartzBruhatCalculus) (hF : TopLevelFamilyCondition) : TopLevelReductionExtension := by
  intro K _ _ k C T μ S hμ hS
  obtain ⟨f1, f2⟩ := hF K k T
  refine ⟨fun v hv => ⟨lcc_redL_of_lcc C (T.lcc v (hS hv)), lcc_redL_of_lcc C.dual (GeneralProductFunction.lcc_Fdv_of_lcc (T.lcc v (hS hv)))⟩, ?_, ?_⟩
  · have e : (fun z => (1 : ℂ) * GeneralProductFunction.Gen T.S' T.F (splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 0)) (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 1)) (T.κ 0))
        (splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 2)) (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 3)) (T.κ 1)) (T.P 0) (T.P 1) z) = T.f := by
      funext z; rw [one_mul, GeneralProductFunction.top_f]
    have := ext_gen C μ hL hS hS T.F 1 _ _ _ _ (e ▸ f1)
    rwa [e] at this
  · let A1 := splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 0)) (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 1)) (T.κ 0)
    let A2 := splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 2)) (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 3)) (T.κ 1)
    have fin : {v : Pl K | ¬ SymplecticTransfer.Unram v (psi v)}.Finite := Filter.eventually_cofinite.1 LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram
    let S1 : Finset (Pl K) := T.S' ∪ fin.toFinset
    have sub : T.S' ⊆ S1 := Finset.subset_union_left
    let W : ∀ v : Pl K, YL v k → ℂ := fun v => if v ∈ T.S' then T.F v else GeneralProductFunction.unitLocalDatum v
    have hW : ∀ v ∈ S1, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (W v) := fun v _ => by
      by_cases m : v ∈ T.S'
      · simp only [W, if_pos m]; exact T.lcc v m
      · simp only [W, if_neg m]; exact GeneralProductFunction.locConstCompactSupport_unitIndicator_four
    have hU : ∀ v ∉ S1, SymplecticTransfer.Unram v (psi v) := fun v hv => by
      by_contra n
      exact hv (Finset.mem_union_right _ (fin.mem_toFinset.2 n))
    let c : ℂ := ∏ v ∈ S1, (GeneralProductFunction.sv v k)⁻¹
    have e : DualTestFunction T.f = fun z => c * GeneralProductFunction.Gen S1 (fun v => Fdv (W v)) (fun g => A1 g⁻¹) (fun g => A2 g⁻¹) (ArchimedeanFourierTransform₂ (T.P 1)) (ArchimedeanFourierTransform₂ (T.P 0)) z := by
      have t : T.f = GeneralProductFunction.Gen S1 W A1 A2 (T.P 0) (T.P 1) := funext fun z => by
        rw [GeneralProductFunction.top_f]
        exact gen_ext sub _ _ _ _ _ z
      funext z
      rw [t]
      exact GeneralProductFunction.Fd_Gen S1 W hW hU A1 A2 (T.P 0) (T.P 1) z
    obtain ⟨Φ, a, r⟩ := ext_gen C.dual μ hL (hS.trans sub) hS (fun v => Fdv (W v)) c _ _ _ _ (e ▸ f2)
    refine ⟨Φ, a, ?_⟩
    rw [e, tensorLocal_congr (g' := fun v => redL C.dual (Fdv (W v))) fun v hv => by simp only [W, if_pos (hS hv)]]
    exact r
end CyclicBaseChange.E
end
end
