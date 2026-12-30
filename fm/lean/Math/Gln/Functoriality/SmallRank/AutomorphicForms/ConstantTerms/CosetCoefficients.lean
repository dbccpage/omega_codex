import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.UnitriangularMatrices
section

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open MeasureTheory Filter Topology

variable {N Y : Type} [Group N] [MeasurableSpace N] [MeasurableMul N] [Countable Y]
  {Γ : Subgroup N} [Countable Γ] {ν : Measure N} [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
  {D : Set N}

def Inv (σ : Γ → Y ≃ Y) (h : Y → N → ℂ) : Prop := ∀ (γ : Γ) y υ, h y (γ * υ) = h (σ γ y) υ

noncomputable def IntegralOfSum (ν : Measure N) (D : Set N) (h : Y → N → ℂ) : ℂ := ∫ υ in D, ∑' y, h y υ ∂ν

structure Cls (σ : Γ → Y ≃ Y) (b : Y → N → ℝ) (h : Y → N → ℂ) : Prop where
  meas : ∀ y, Measurable (h y)
  inv : Inv σ h
  bd : ∀ y υ, ‖h y υ‖ ≤ b y υ

omit [Countable Y] in
lemma JJ_mul_right_eq_of_invariant (hD : IsFundamentalDomain Γ D ν) {σ : Γ → Y ≃ Y} {h : Y → N → ℂ} (hi : Inv σ h)
    (u : N) : IntegralOfSum ν D (fun y υ => h y (υ * u)) = IntegralOfSum ν D h := by
  have h1 : IsFundamentalDomain Γ ((· * u⁻¹) ⁻¹' D) ν :=
    hD.preimage_of_equiv (measurePreserving_mul_right ν u⁻¹).quasiMeasurePreserving
      Function.bijective_id (fun g x => by simp [Subgroup.smul_def, mul_assoc])
  have h2 := (measurePreserving_mul_right ν u).setIntegral_preimage_emb
    (measurableEmbedding_mulRight u) (fun υ => ∑' y, h y υ) ((· * u⁻¹) ⁻¹' D)
  have h3 : (· * u) ⁻¹' ((· * u⁻¹) ⁻¹' D) = D := by ext; simp
  rw [h3] at h2
  unfold IntegralOfSum
  rw [h2]
  refine h1.setIntegral_eq hD fun g x => ?_
  rw [Subgroup.smul_def, smul_eq_mul]
  simp only [hi g]
  exact (σ g).tsum_eq (fun y => h y x)

variable {σ : Γ → Y ≃ Y} {b : Y → N → ℝ}

omit [MeasurableMul N] [Countable Γ] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] in
lemma Cls.integ (hs : ∀ υ, Summable (b · υ)) (hb : IntegrableOn (fun υ => ∑' y, b y υ) D ν)
    {h : Y → N → ℂ} (hh : Cls σ b h) : IntegrableOn (fun υ => ∑' y, h y υ) D ν :=
  Integrable.mono' hb (Measurable.tsum hh.meas).aestronglyMeasurable
    (.of_forall fun υ => tsum_of_norm_bounded (hs υ).hasSum (hh.bd · υ))

omit [MeasurableMul N] [Countable Γ] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] in
lemma JJ_eq_of_tendsto (hs : ∀ υ, Summable (b · υ)) (hb : IntegrableOn (fun υ => ∑' y, b y υ) D ν)
    {h : ℕ → Y → N → ℂ} {g : Y → N → ℂ} (hh : ∀ k, Cls σ b (h k))
    (hl : ∀ y υ, Tendsto (h · y υ) atTop (𝓝 (g y υ))) {x : ℂ} (hx : ∀ k, IntegralOfSum ν D (h k) = x) :
    IntegralOfSum ν D g = x := by
  have := tendsto_integral_of_dominated_convergence (μ := ν.restrict D)
    (F := fun k υ => ∑' y, h k y υ) (f := fun υ => ∑' y, g y υ) _
    (fun k => (Measurable.tsum (hh k).meas).aestronglyMeasurable) hb
    (fun k => .of_forall fun υ => tsum_of_norm_bounded (hs υ).hasSum ((hh k).bd · υ))
    (.of_forall fun υ => tendsto_tsum_of_dominated_convergence (hs υ) (hl · υ)
      (.of_forall fun k y => (hh k).bd y υ))
  exact tendsto_nhds_unique this (by unfold IntegralOfSum at hx; simp only [hx]; exact tendsto_const_nhds)

omit [MeasurableMul N] [Countable Γ] [Countable Y] in
lemma Cls.mul {h c : Y → N → ℂ} (hh : Cls σ b h) (cm : ∀ y, Measurable (c y)) (ci : Inv σ c)
    (cb : ∀ y υ, ‖c y υ‖ ≤ 1) : Cls σ b (fun y υ => c y υ * h y υ) :=
  ⟨fun y => (cm y).mul (hh.meas y), fun γ y υ => by simp only [ci γ, hh.inv γ], fun y υ => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (cb y υ)).trans (hh.bd y υ)⟩

lemma half_le {c : ℂ} (hc : ‖c‖ = 1) : ‖(1 + c) / 2‖ ≤ 1 := by
  have := norm_add_le 1 c
  rw [norm_div]; simp only [norm_one, hc, Complex.norm_ofNat] at *; linarith

lemma half_lt {c : ℂ} (hc : ‖c‖ = 1) (h1 : c ≠ 1) : ‖(1 + c) / 2‖ < 1 := by
  have h2 : c.re ^ 2 + c.im ^ 2 = 1 := by
    have := Complex.sq_norm c; rw [hc, Complex.normSq_apply] at this; nlinarith
  have h3 : c.re < 1 := by
    by_contra h
    have : c.re = 1 := by nlinarith [sq_nonneg c.im]
    exact h1 (Complex.ext this (by simp; nlinarith))
  have := Complex.sq_norm (1 + c)
  rw [Complex.normSq_apply] at this
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at this
  rw [norm_div, Complex.norm_ofNat, div_lt_one (by norm_num)]
  nlinarith [norm_nonneg (1 + c)]

open Classical in
lemma integralOfSum_ite_eq_one_mul (hD : IsFundamentalDomain Γ D ν) (hs : ∀ υ, Summable (b · υ))
    (hb : IntegrableOn (fun υ => ∑' y, b y υ) D ν) {h c : Y → N → ℂ} (hh : Cls σ b h)
    (cm : ∀ y, Measurable (c y)) (ci : Inv σ c) (cb : ∀ y υ, ‖c y υ‖ = 1) (u : N)
    (hu : ∀ y υ, h y (υ * u) = c y υ * h y υ) (cu : ∀ y υ, c y (υ * u) = c y υ) :
    IntegralOfSum ν D (fun y υ => (if c y υ = 1 then 1 else 0) * h y υ) = IntegralOfSum ν D h := by
  have cl : ∀ k : ℕ, Cls σ b (fun y υ => ((1 + c y υ) / 2) ^ k * h y υ) := fun k =>
    hh.mul (fun y => by have := cm y; fun_prop) (fun γ y υ => by simp only [ci γ])
      (fun y υ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (half_le (cb y υ)))
  refine JJ_eq_of_tendsto hs hb cl (fun y υ => ?_) fun k => ?_
  · refine Tendsto.mul_const _ ?_
    split_ifs with h1
    · have : (1 + c y υ) / 2 = 1 := by rw [h1]; norm_num
      rw [this]; exact tendsto_const_nhds.congr fun k => (one_pow k).symm
    · exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (half_lt (cb y υ) h1)
  · induction k with
    | zero => simp
    | succ k ih =>
      have c2 := (cl k).mul cm ci (fun y υ => (cb y υ).le)
      have e1 := JJ_mul_right_eq_of_invariant hD (cl k).inv u
      simp only [hu, cu] at e1
      have i1 := (cl k).integ hs hb
      have i2 := c2.integ hs hb
      have e2 : ∀ υ, ∑' y, ((1 + c y υ) / 2) ^ (k + 1) * h y υ =
          (∑' y, ((1 + c y υ) / 2) ^ k * h y υ) / 2 +
            (∑' y, c y υ * (((1 + c y υ) / 2) ^ k * h y υ)) / 2 := by
        intro υ
        rw [← add_div, ← Summable.tsum_add ((hs υ).of_norm_bounded ((cl k).bd · υ))
          ((hs υ).of_norm_bounded (c2.bd · υ)), ← tsum_div_const]
        exact tsum_congr fun y => by ring
      have e3 : IntegralOfSum ν D (fun y υ => c y υ * (((1 + c y υ) / 2) ^ k * h y υ)) = IntegralOfSum ν D h := by
        rw [← ih, ← e1]; congr 1; ext y υ; ring
      unfold IntegralOfSum at *
      simp only [e2]
      rw [integral_add (i1.div_const 2) (i2.div_const 2), integral_div, integral_div, ih, e3]
      ring

open Classical in
lemma JJ_indicator_mul_eq (hD : IsFundamentalDomain Γ D ν) (hs : ∀ υ, Summable (b · υ))
    (hb : IntegrableOn (fun υ => ∑' y, b y υ) D ν) {h : Y → N → ℂ} {c : ℕ → Y → N → ℂ}
    (hh : Cls σ b h) (cm : ∀ i y, Measurable (c i y)) (ci : ∀ i, Inv σ (c i))
    (cb : ∀ i y υ, ‖c i y υ‖ = 1) (u : ℕ → N) (hu : ∀ i y υ, h y (υ * u i) = c i y υ * h y υ)
    (cu : ∀ i j y υ, c i y (υ * u j) = c i y υ) :
    IntegralOfSum ν D (fun y υ => (if ∀ i, c i y υ = 1 then 1 else 0) * h y υ) = IntegralOfSum ν D h := by
  have cl : ∀ k : ℕ, Cls σ b (fun y υ => (if ∀ i < k, c i y υ = 1 then 1 else 0) * h y υ) :=
    fun k => hh.mul (fun y => Measurable.ite (by
        simp only [Set.ofPred_forall]
        exact .iInter fun i => .iInter fun _ => cm i y (measurableSet_singleton 1))
        measurable_const measurable_const) (fun γ y υ => by simp only [ci _ γ])
      (fun y υ => by split_ifs <;> simp)
  refine JJ_eq_of_tendsto hs hb cl (fun y υ => ?_) fun k => ?_
  · refine Tendsto.mul_const _ ?_
    split_ifs with h1
    · simp [h1]
    · obtain ⟨i, hi⟩ := not_forall.mp h1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop i] with k hk
      rw [if_neg fun h => hi (h i hk)]
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, ← integralOfSum_ite_eq_one_mul hD hs hb (cl k) (cm k) (ci k) (cb k) (u k)
        (fun y υ => by simp only [hu, cu]; ring) (cu k k)]
      congr 1; ext y υ
      simp only [Nat.forall_lt_succ_right]
      by_cases h1 : c k y υ = 1 <;> by_cases h2 : ∀ i < k, c i y υ = 1 <;> simp [h1, h2]

end CellEstimates.MirabolicSeriesAndConstantTerms
end
section

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open Matrix MeasureTheory

variable {F : Type} [Field F] {n : ℕ}

lemma mem_last {A : Type} [CommRing A] {a : GL (Fin (n + 1)) A} :
    ee n A ᵥ* a.1 = ee n A ↔ a ∈ rowGrp (n + 1) n A := by
  unfold ee
  rw [Matrix.single_one_vecMul]
  constructor
  · intro h i j hi _
    have : i = Fin.last n := Fin.ext (by have := i.2; simp; omega)
    subst this
    have := congrFun h j
    simpa [Pi.single_apply] using this
  · intro h; ext j
    simpa [Pi.single_apply] using h (Fin.last n) j (by simp) (Fin.le_last j)

def qMul (γ : GL (Fin n) F) : Quotient (QuotientGroup.rightRel (NN n F)) ≃
    Quotient (QuotientGroup.rightRel (NN n F)) :=
  Quotient.congr (Equiv.mulRight γ) fun a b => by
    simp [QuotientGroup.rightRel_apply, mul_assoc]

lemma out_mk (a : GL (Fin n) F) : ∃ δ ∈ NN n F,
    (Quotient.mk (QuotientGroup.rightRel (NN n F)) a).out = δ * a :=
  ⟨_, QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq
    (Quotient.mk (QuotientGroup.rightRel (NN n F)) a)).symm), by simp⟩

lemma qMul_out (γ : GL (Fin n) F) (y : Quotient (QuotientGroup.rightRel (NN n F))) :
    ∃ δ ∈ NN n F, (qMul γ y).out = δ * (y.out * γ) := by
  have : qMul γ y = Quotient.mk _ (y.out * γ) := by
    conv_lhs => rw [← Quotient.out_eq y]
    rfl
  rw [this]; exact out_mk _

lemma lastBasisRow_vecMul_unipotent_mul {δ : GL (Fin (n + 1)) F} (h : δ ∈ NN (n + 1) F) (a : GL (Fin (n + 1)) F) :
    ee n F ᵥ* (δ * a).1 = ee n F ᵥ* a.1 := by
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, mem_last.mpr (unitriangular_le_rowGrp _ h)]

def cosMul (γ : GL (Fin (n + 1)) F) {r r' : Fin (n + 1) → F} (h : r ᵥ* γ.1 = r') :
    Cos n F r ≃ Cos n F r' :=
  Equiv.subtypeEquiv (qMul γ) fun y => by
    obtain ⟨δ, hδ, e⟩ := qMul_out γ y
    rw [e, lastBasisRow_vecMul_unipotent_mul hδ, Units.val_mul, ← Matrix.vecMul_vecMul, ← h]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    have := congrArg (· ᵥ* (γ⁻¹).1) h
    simpa [Matrix.vecMul_vecMul, mul_assoc] using this

lemma cosMul_out (γ : GL (Fin (n + 1)) F) {r r' : Fin (n + 1) → F} (h : r ᵥ* γ.1 = r')
    (y : Cos n F r) : ∃ δ ∈ NN (n + 1) F, (cosMul γ h y).1.out = δ * (y.1.out * γ) :=
  qMul_out γ y.1

theorem instCountableGeneralLinearGroupFin [Countable F] : Countable (GL (Fin n) F) :=
  haveI : Countable (Matrix (Fin n) (Fin n) F) := inferInstanceAs (Countable (Fin n → Fin n → F))
  Units.val_injective.countable
instance countGLRing {R : Type} [CommRing R] [Countable R] : Countable (GL (Fin n) R) :=
  haveI : Countable (Matrix (Fin n) (Fin n) R) := inferInstanceAs (Countable (Fin n → Fin n → R))
  Units.val_injective.countable

instance [Countable F] (r : Fin (n + 1) → F) : Countable (Cos n F r) := by
  unfold Cos; infer_instance

variable {A : Type} [CommRing A] [Algebra F A]

lemma NF_spec (γ : RationalUnitriangularSubgroup n F A) : ∃ g ∈ NN n F, glAlgebraMap A g = γ.1.1 := γ.2

instance [Countable F] : Countable (RationalUnitriangularSubgroup n F A) :=
  (Function.Injective.countable (f := fun γ : RationalUnitriangularSubgroup n F A => (NF_spec γ).choose) fun a b h => by
    ext1; ext1
    rw [← (NF_spec a).choose_spec.2, ← (NF_spec b).choose_spec.2]; exact congrArg _ h)

noncomputable def sig (γ : RationalUnitriangularSubgroup (n + 1) F A) : Cos n F (ee n F) ≃ Cos n F (ee n F) :=
  cosMul (NF_spec γ).choose (mem_last.mpr (unitriangular_le_rowGrp _ (NF_spec γ).choose_spec.1))

lemma inv_of (φ : GL (Fin (n + 1)) F → GL (Fin (n + 1)) A → ℂ)
    (h1 : ∀ δ ∈ NN (n + 1) F, ∀ a, ∀ υ ∈ NN (n + 1) A, φ (δ * a) υ = φ a υ)
    (h2 : ∀ γ ∈ NN (n + 1) F, ∀ a, ∀ υ ∈ NN (n + 1) A, φ a (glAlgebraMap A γ * υ) = φ (a * γ) υ) :
    Inv (sig (F := F) (A := A)) (fun y υ => φ y.1.out υ.1) := by
  intro γ y υ
  obtain ⟨δ, hδ, e⟩ := cosMul_out (NF_spec γ).choose
    (mem_last.mpr (unitriangular_le_rowGrp _ (NF_spec γ).choose_spec.1)) y
  show φ _ (γ.1.1 * υ.1) = φ (cosMul _ _ y).1.out _
  rw [e, h1 δ hδ _ _ υ.2, ← h2 _ (NF_spec γ).choose_spec.1 _ _ υ.2, (NF_spec γ).choose_spec.2]

lemma unipotentGenericCharacter_glAlgebraMap {ψ : AddChar A ℂ} (h : ∀ x : F, ψ (algebraMap F A x) = 1) (γ : GL (Fin (n + 1)) F) :
    unipotentGenericCharacter ψ (glAlgebraMap A γ) = 1 := by
  rw [← h (∑ i : Fin n, γ i.castSucc i.succ), map_sum]; rfl

variable [TopologicalSpace A] [IsTopologicalRing A]

lemma continuous_unipotentGenericCharacter {ψ : A → ℂ} (h : Continuous ψ) : Continuous (unipotentGenericCharacter (n := n) ψ) :=
  h.comp (continuous_finsetSum _ fun _ _ => Units.continuous_val.matrix_elem _ _)

instance instSecondCountableTopologyGeneralLinearGroupFin [SecondCountableTopology A] : SecondCountableTopology (GL (Fin n) A) :=
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) A) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → A))
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) A)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

end CellEstimates.MirabolicSeriesAndConstantTerms
end
section

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open Matrix MeasureTheory

structure IsBiInvariantRowGroupSubset (n k : ℕ) (F : Type) [Field F] (S : Set (GL (Fin n) F)) : Prop where
  bi : ∀ δ ∈ NN n F, ∀ γ ∈ NN n F, ∀ a ∈ S, δ * a * γ ∈ S
  one : 1 ∈ S
  sub : ∀ a ∈ S, a ∈ rowGrp n k F

lemma IsBiInvariantRowGroupSubset.left {n k : ℕ} {F : Type} [Field F] {S : Set (GL (Fin n) F)} (h : IsBiInvariantRowGroupSubset n k F S)
    {δ : GL (Fin n) F} (hδ : δ ∈ NN n F) (a) : δ * a ∈ S ↔ a ∈ S :=
  ⟨fun H => by simpa using h.bi _ (inv_mem hδ) _ (one_mem _) _ H,
    fun H => by simpa using h.bi _ hδ _ (one_mem _) _ H⟩

lemma IsBiInvariantRowGroupSubset.right {n k : ℕ} {F : Type} [Field F] {S : Set (GL (Fin n) F)} (h : IsBiInvariantRowGroupSubset n k F S)
    {δ : GL (Fin n) F} (hδ : δ ∈ NN n F) (a) : a * δ ∈ S ↔ a ∈ S :=
  ⟨fun H => by simpa using h.bi _ (one_mem _) _ (inv_mem hδ) _ H,
    fun H => by simpa using h.bi _ (one_mem _) _ hδ _ H⟩

theorem lemma51coef : MirabolicSeriesWhittakerCoefficient := by
  classical
  intro F A _ _ _ _ _ _ _ ψ ⟨hψ, hc, hn, hF⟩ n _ _ ν D ⟨_, _, hD, hD1, _⟩ V hV cV hs ⟨B, hB⟩
  have tN : ∀ {k : ℕ} {a : GL (Fin (n + 1)) F}, a ∈ rowGrp (n + 1) k F →
      glAlgebraMap A a ∈ rowGrp (n + 1) k A := fun h => map_rowGrp _ h
  have nψ : ∀ u : GL (Fin (n + 1)) A, ‖unipotentGenericCharacter ψ u‖ = 1 := fun u => hn _
  have cψ : Continuous (unipotentGenericCharacter (n := n) ψ) := continuous_unipotentGenericCharacter hc
  let b : Cos n F (ee n F) → NN (n + 1) A → ℝ := fun y υ => ‖V (glAlgebraMap A y.1.out * υ)‖
  have hb : IntegrableOn (fun υ => ∑' y, b y υ) D ν := by
    refine Measure.integrableOn_of_bounded (M := B) (by rw [hD1]; simp)
      (Measurable.tsum fun y => (cV _).norm.measurable).aestronglyMeasurable ?_
    refine (ae_restrict_mem₀ hD.nullMeasurableSet).mono fun υ hυ => ?_
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]; exact hB υ hυ
  let g : Set (GL (Fin (n + 1)) F) → GL (Fin (n + 1)) F → GL (Fin (n + 1)) A → ℂ :=
    fun S a υ => if a ∈ S then V (glAlgebraMap A a * υ) * (unipotentGenericCharacter ψ υ)⁻¹ else 0
  have cl : ∀ k S, IsBiInvariantRowGroupSubset (n + 1) k F S → Cls sig b (fun y υ => g S y.1.out υ.1) := by
    intro k S hS
    refine ⟨fun y => ?_, inv_of _ (fun δ hδ a υ _ => ?_) (fun γ hγ a υ hυ => ?_), fun y υ => ?_⟩
    · simp only [g]; split_ifs
      · exact (cV _).measurable.mul (cψ.comp continuous_subtype_val).measurable.inv
      · exact measurable_const
    · simp only [g, hS.left hδ, map_mul, mul_assoc, hV _ (tN hδ), unipotentGenericCharacter_glAlgebraMap hF, one_mul]
    · simp only [g, hS.right hγ, map_mul, mul_assoc, unipotentGenericCharacter_mul ψ (tN hγ) hυ, unipotentGenericCharacter_glAlgebraMap hF, one_mul]
    · simp only [g, b]; split_ifs <;> simp [nψ]
  have step : ∀ k < n, ∀ S, IsBiInvariantRowGroupSubset (n + 1) (k + 1) F S → ∃ S', IsBiInvariantRowGroupSubset (n + 1) k F S' ∧
      IntegralOfSum ν D (fun (y : Cos n F (ee n F)) υ => g S' y.1.out υ.1) =
        IntegralOfSum ν D (fun (y : Cos n F (ee n F)) υ => g S y.1.out υ.1) := by
    intro k hk S hS
    have c1 : Col (k + 1) (1 : GL (Fin (n + 1)) A) := fun i j _ => by
      simp [Matrix.one_apply, eq_comm]
    have : SecondCountableTopology {u : GL (Fin (n + 1)) A // Col (k + 1) u} :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    have : Nonempty {u : GL (Fin (n + 1)) A // Col (k + 1) u} := ⟨⟨1, c1⟩⟩
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq {u : GL (Fin (n + 1)) A // Col (k + 1) u}
    let c : ℕ → GL (Fin (n + 1)) F → GL (Fin (n + 1)) A → ℂ := fun i a υ =>
      if a ∈ S then unipotentGenericCharacter ψ ((glAlgebraMap A a * υ) * (u i).1 * (glAlgebraMap A a * υ)⁻¹) * (unipotentGenericCharacter ψ (u i).1)⁻¹ else 1
    have rk : ∀ a ∈ S, ∀ υ ∈ NN (n + 1) A, glAlgebraMap A a * υ ∈ rowGrp (n + 1) (k + 1) A :=
      fun a ha υ hυ => mul_mem (tN (hS.sub a ha)) (unitriangular_le_rowGrp _ hυ)
    refine ⟨{a ∈ S | ∀ u, Col (k + 1) u → unipotentGenericCharacter ψ (glAlgebraMap A a * u * (glAlgebraMap A a)⁻¹) = unipotentGenericCharacter ψ u},
      ⟨fun δ hδ γ hγ a ⟨ha, H⟩ => ⟨hS.bi _ hδ _ hγ _ ha, fun v hv => ?_⟩,
        ⟨hS.one, fun v _ => by simp⟩, fun a ha => detect ψ hψ hk (hS.sub a ha.1) ha.2⟩, ?_⟩
    · have h1 := hv.conj (unitriangular_le_rowGrp _ (tN hγ))
      rw [← unipotentGenericCharacter_conj ψ (tN hγ) hv.mem, ← H _ h1,
        ← unipotentGenericCharacter_conj ψ (tN hδ) (h1.conj (tN (hS.sub a ha))).mem]
      congr 1; simp only [map_mul]; group
    rw [← JJ_indicator_mul_eq hD hs hb (cl _ S hS) (c := fun i y υ => c i y.1.out υ.1) ?_ ?_ ?_
      (fun i => ⟨(u i).1, (u i).2.mem⟩) ?_ ?_]
    · congr 1; ext y υ
      generalize y.1.out = a
      by_cases ha : a ∈ S
      · have : (∀ i, c i a υ = 1) ↔
            ∀ u, Col (k + 1) u → unipotentGenericCharacter ψ (glAlgebraMap A a * u * (glAlgebraMap A a)⁻¹) = unipotentGenericCharacter ψ u := by
          simp only [c, if_pos ha, mul_inv_eq_one₀ (unipotentGenericCharacter_ne_zero ψ (u _).2.mem)]
          constructor
          · intro H v hv
            have h2 := hu.induction_on (p := fun w => unipotentGenericCharacter ψ ((glAlgebraMap A a * υ.1) * w.1 *
              (glAlgebraMap A a * υ.1)⁻¹) = unipotentGenericCharacter ψ w.1) ⟨_, hv.conj (unitriangular_le_rowGrp _ (inv_mem υ.2))⟩
              (isClosed_eq (cψ.comp (by fun_prop)) (cψ.comp continuous_subtype_val)) H
            rw [unipotentGenericCharacter_conj ψ (inv_mem υ.2) hv.mem] at h2
            rw [← h2]; congr 1; simp only; group
          · intro H i
            rw [← unipotentGenericCharacter_conj ψ υ.2 (u i).2.mem, ← H _ ((u i).2.conj (unitriangular_le_rowGrp _ υ.2))]
            congr 1; group
        simp only [g, Set.mem_sep_iff, ha, true_and, this]
        split_ifs <;> simp
      · simp [g, ha]
    · intro i y
      simp only [c]; split_ifs
      · exact (cψ.comp (by fun_prop)).measurable.mul measurable_const
      · exact measurable_const
    · refine fun i => inv_of _ (fun δ hδ a υ hυ => ?_) (fun γ hγ a υ hυ => ?_)
      · simp only [c, hS.left hδ]; split_ifs with ha
        · rw [← unipotentGenericCharacter_conj ψ (tN hδ) ((u i).2.conj (rk a ha υ hυ)).mem]
          congr 2; simp only [map_mul]; group
        · rfl
      · simp only [c, hS.right hγ, map_mul, mul_assoc]
    · intro i y υ
      simp only [c]; split_ifs <;> simp [nψ]
    · intro i y υ
      simp only [c, g]; split_ifs with ha
      · have := hV _ ((u i).2.conj (rk _ ha υ υ.2)).mem (glAlgebraMap A y.1.out * υ)
        rw [inv_mul_cancel_right] at this
        rw [Subgroup.coe_mul, ← mul_assoc, this, unipotentGenericCharacter_mul ψ υ.2 (u i).2.mem, mul_inv]; ring
      · simp
    · intro i j y υ
      simp only [c]; split_ifs with ha
      · rw [← unipotentGenericCharacter_conj ψ ((u j).2.conj (rk _ ha υ υ.2)).mem ((u i).2.conj (rk _ ha υ υ.2)).mem]
        congr 2; simp only [Subgroup.coe_mul]; group
      · rfl
  have all : ∀ j ≤ n, ∃ S, IsBiInvariantRowGroupSubset (n + 1) (n - j) F S ∧
      IntegralOfSum ν D (fun (y : Cos n F (ee n F)) υ => g S y.1.out υ.1) =
        IntegralOfSum ν D (fun (y : Cos n F (ee n F)) υ => g (rowGrp (n + 1) n F) y.1.out υ.1) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨_, ⟨fun δ hδ γ hγ a ha =>
        mul_mem (mul_mem (unitriangular_le_rowGrp _ hδ) ha) (unitriangular_le_rowGrp _ hγ), one_mem _, fun a ha => ha⟩, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨S, hS, e⟩ := ih (by omega)
      rw [show n - j = n - (j + 1) + 1 by omega] at hS
      obtain ⟨S', hS', e'⟩ := step _ (by omega) S hS
      exact ⟨S', hS', e'.trans e⟩
  obtain ⟨S, hS, e⟩ := all n le_rfl
  rw [Nat.sub_self] at hS
  obtain ⟨δ, hδ, eδ⟩ := out_mk (1 : GL (Fin (n + 1)) F)
  rw [mul_one] at eδ
  let y₀ : Cos n F (ee n F) := ⟨Quotient.mk _ 1, by rw [eδ]; exact mem_last.mpr (unitriangular_le_rowGrp _ hδ)⟩
  have e1 : ∀ υ : NN (n + 1) A, ∑' y : Cos n F (ee n F), g S y.1.out υ = V 1 := by
    intro υ
    rw [tsum_eq_single y₀]
    · have := hV _ (mul_mem (tN hδ) υ.2) 1
      rw [mul_one, unipotentGenericCharacter_mul ψ (tN hδ) υ.2, unipotentGenericCharacter_glAlgebraMap hF, one_mul] at this
      have h2 : δ ∈ S := by simpa using hS.bi _ hδ _ (one_mem _) _ hS.one
      simp only [g, y₀, eδ, if_pos h2, this]
      field_simp [unipotentGenericCharacter_ne_zero ψ υ.2]
    · intro y hy
      refine if_neg fun h => hy (Subtype.ext ?_)
      rw [← Quotient.out_eq y.1]
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa using hS.sub _ h))
  unfold IntegralOfSum at e
  simp only [e1, setIntegral_const, Measure.real, hD1, ENNReal.toReal_one, one_smul] at e
  rw [e]
  congr 1; ext υ
  rw [← tsum_mul_right]
  exact tsum_congr fun y => (if_pos (mem_last.mp y.2)).symm

end CellEstimates.MirabolicSeriesAndConstantTerms
end
