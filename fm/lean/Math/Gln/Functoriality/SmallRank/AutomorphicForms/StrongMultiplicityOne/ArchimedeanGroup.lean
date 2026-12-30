import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.MatrixGroups
import Gln.Functoriality.SmallRank.RealGroups.SmoothVectors.IrreducibilityAdmissibility
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
import Gln.Functoriality.SmallRank.RealGroups.WhittakerUniqueness.Intertwiners
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
section
open Set Filter Topology MeasureTheory NormedSpace Matrix
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer IntertwinerWhittakerLemmas NumberFieldFlath
abbrev ArchimedeanGL₂ (W W' : Type) (n : ℕ) := (W → GL (Fin n) ℝ) × (W' → GL (Fin n) ℂ)
abbrev ArchimedeanMatrixAlgebra (W W' : Type) (n : ℕ) := (W → Matrix (Fin n) (Fin n) ℝ) × (W' → Matrix (Fin n) (Fin n) ℂ)
variable {W W' : Type} [Fintype W] [Fintype W'] {n : ℕ}
def IsArchimedeanUnitriangular (u : ArchimedeanGL₂ W W' n) : Prop := (∀ w, UniT (u.1 w)) ∧ ∀ w, UniT (u.2 w)
def genericUnipotentCharacter (u : ArchimedeanGL₂ W W' n) : ℂ :=
  Circle.exp (2 * Real.pi * (∑ w, supA (u.1 w).val + ∑ w, 2 * (supA (u.2 w).val).re))
variable (W W' n) in
def glL : LG (ArchimedeanGL₂ W W' n) (ArchimedeanMatrixAlgebra W W' n) where
  r := (MonoidHom.pi fun w => (Units.coeHom _).comp (Pi.evalMonoidHom _ w)).prodMap
    (MonoidHom.pi fun w => (Units.coeHom _).comp (Pi.evalMonoidHom _ w))
  emb := (IsEmbedding.piMap fun _ => val_emb).prodMap (IsEmbedding.piMap fun _ => val_emb)
  g := ⊤
  ex X t := (fun w => (Matrix.isUnit_exp (t • X.1.1 w)).unit, fun w => (Matrix.isUnit_exp (t • X.1.2 w)).unit)
  r_ex X t := Prod.ext ((funext fun w => (Pi.coe_exp (t • X.1.1) w).symm).trans (Prod.fst_exp (t • X.1)).symm)
    ((funext fun w => (Pi.coe_exp (t • X.1.2) w).symm).trans (Prod.snd_exp (t • X.1)).symm)
  ad _ _ _ := trivial
def Cc {G : Type} [TopologicalSpace G] (a : G → ℂ) : Prop := Continuous a ∧ HasCompactSupport a
structure IsWhittakerFunctionalForm {G : Type} [Group G] [TopologicalSpace G] (N : G → Prop) (χ : G → ℂ) (E : URep G)
    (Λ : (G → ℂ) → E.E → ℂ) : Prop where
  add : ∀ a b, Cc a → Cc b → ∀ x, Λ (a + b) x = Λ a x + Λ b x
  smul : ∀ (c : ℂ) a, Cc a → ∀ x, Λ (c • a) x = c * Λ a x
  add' : ∀ a, Cc a → ∀ x y, Λ a (x + y) = Λ a x + Λ a y
  smul' : ∀ a, Cc a → ∀ (c : ℂ) x, Λ a (c • x) = c * Λ a x
  bd : ∀ K, IsCompact K → ∃ C : ℝ, ∀ a, Cc a → (∀ g, a g ≠ 0 → g ∈ K) → ∀ M : ℝ, (∀ g, ‖a g‖ ≤ M) →
    ∀ x, ‖Λ a x‖ ≤ C * M * ‖x‖
  right : ∀ a, Cc a → ∀ h x, Λ (fun g => a (g * h)) x = Λ a (E.ρ h⁻¹ x)
  left : ∀ a, Cc a → ∀ u, N u → ∀ x, Λ (fun g => a (u⁻¹ * g)) x = χ u * Λ a x
variable (W W' n) in
def WhittakerFunctionalUniqueness₃ : Prop := ∀ (E : URep (ArchimedeanGL₂ W W' n)) (Λ Λ'), IsWhittakerFunctionalForm IsArchimedeanUnitriangular genericUnipotentCharacter E Λ → IsWhittakerFunctionalForm IsArchimedeanUnitriangular genericUnipotentCharacter E Λ' →
  ∀ a0 x0, (glL W W' n).Test a0 → Λ (fun g => a0 ((glL W W' n).r g)) x0 ≠ 0 → ∃ c : ℂ, ∀ a, (glL W W' n).Test a →
    ∀ x, Λ' (fun g => a ((glL W W' n).r g)) x = c * Λ (fun g => a ((glL W W' n).r g)) x
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer
variable {G G2 X T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group G2] [TopologicalSpace G2]
  [IsTopologicalGroup G2] [LocallyCompactSpace G2] [T2Space G2] [SecondCountableTopology G2]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [T2Space T]
  [SecondCountableTopology T]
theorem marg [MeasurableSpace T] [BorelSpace T] (l : Measure T) [l.IsHaarMeasure] (μ : Measure X) [μ.IsHaarMeasure]
    {K : Set (T × X)} (hK : IsCompact K) {α : T × X → ℂ} (ha : Cc α) (hs : ∀ z, α z ≠ 0 → z ∈ K) {M : ℝ}
    (hM : ∀ z, ‖α z‖ ≤ M) : Cc (fun y => ∫ t, α (t, y) ∂l) ∧ (∀ y, ∫ t, α (t, y) ∂l ≠ 0 → y ∈ Prod.snd '' K) ∧
    (∀ y, ‖∫ t, α (t, y) ∂l‖ ≤ M * l.real (Prod.fst '' K)) ∧ ∀ (π : UnitaryContinuousRep X) v,
      ∫ z, α z • π.ρ z.2 v ∂l.prod μ = ∫ y, (∫ t, α (t, y) ∂l) • π.ρ y v ∂μ := by
  have s1 := hK.image continuous_fst
  have z : ∀ y, ∀ t ∉ Prod.fst '' K, α (t, y) = 0 := fun y t ht => by_contra fun e => ht ⟨_, hs _ e, rfl⟩
  have e : ∀ y, ∫ t in Prod.fst '' K, α (t, y) ∂l = ∫ t, α (t, y) ∂l := fun y =>
    setIntegral_eq_integral_of_forall_compl_eq_zero (z y)
  have s : ∀ y, ∫ t, α (t, y) ∂l ≠ 0 → y ∈ Prod.snd '' K := fun y h => by_contra fun c =>
    h (by simp [show ∀ t, α (t, y) = 0 from fun t => by_contra fun e => c ⟨_, hs _ e, rfl⟩])
  refine ⟨⟨(continuous_parametric_integral_of_continuous (μ := l) (f := fun y t => α (t, y))
    (ha.1.comp continuous_swap) s1).congr e, HasCompactSupport.intro (hK.image continuous_snd) fun y hy =>
      by_contra fun c => hy (s y c)⟩, s, fun y => ?_, fun π v => ?_⟩
  · rw [← e]; exact norm_setIntegral_le_of_norm_le_const s1.measure_lt_top fun t _ => hM _
  · rw [integral_prod_symm (fun z => α z • π.ρ z.2 v) ((ha.1.smul ((π.cont v).comp continuous_snd)).integrable_of_hasCompactSupport ha.2.smul_right)]
    simp only [integral_smul_const]
variable (μ : Measure X) [μ.IsHaarMeasure] (ν : Measure G) [ν.IsHaarMeasure] (e : T × X ≃ₜ* G × G2)
include e in
theorem rightG [μ.IsMulRightInvariant] : ν.IsMulRightInvariant := by
  borelize T G2
  let l : Measure T := Measure.haar
  let ν' : Measure G2 := Measure.haar
  have : ((l.prod μ).map e).IsHaarMeasure := e.isHaarMeasure_map _
  have : ((l.prod μ).map e).IsMulRightInvariant := ⟨fun g => by
    have m : Measurable e := e.continuous.measurable
    conv_rhs => rw [← map_mul_right_eq_self (l.prod μ) (e.symm g)]
    rw [Measure.map_map (measurable_mul_const g) m, Measure.map_map m (measurable_mul_const _)]
    congr 1; funext z; simp⟩
  obtain ⟨c, c0, h⟩ := haar_eq_smul (ν.prod ν') ((l.prod μ).map e)
  have r : (ν.prod ν').IsMulRightInvariant := h ▸ inferInstance
  obtain ⟨J, Jc, J1⟩ := exists_compact_mem_nhds (1 : G2)
  refine ⟨fun g => Measure.ext fun A hA => ?_⟩
  have := measure_preimage_mul_right (ν.prod ν') (g, 1) (A ×ˢ J)
  rw [show (fun h => h * (g, (1 : G2))) ⁻¹' (A ×ˢ J) = ((· * g) ⁻¹' A) ×ˢ J from by ext; simp, Measure.prod_prod,
    Measure.prod_prod] at this
  rw [Measure.map_apply (measurable_mul_const g) hA]
  exact (ENNReal.mul_left_inj (Measure.measure_pos_of_mem_nhds ν' J1).ne' Jc.measure_lt_top.ne).1 this
theorem testElement {p : G × G2 →* X} (hp : ∀ z, p (e z) = z.2) {K : Set G} (hK : IsCompact K) {J : Subgroup G2}
    (Jo : IsOpen (J : Set G2)) (Jc : IsCompact (J : Set G2)) : ∃ (K' : Set X) (c : ℝ), IsCompact K' ∧ ∀ a, Cc a →
    (∀ g, a g ≠ 0 → g ∈ K) → ∀ M, (∀ g, ‖a g‖ ≤ M) → ∃ β, Cc β ∧ (∀ y, β y ≠ 0 → y ∈ K') ∧ (∀ y, ‖β y‖ ≤ c * M) ∧
      ∀ (π : UnitaryContinuousRep X) v, (∀ k ∈ J, π.ρ (p (1, k)) v = v) → ∫ g, a g • π.ρ (p (g, 1)) v ∂ν = ∫ y, β y • π.ρ y v ∂μ := by
  borelize T G2
  let l : Measure T := Measure.haar
  let ν' : Measure G2 := Measure.haar
  have : ((l.prod μ).map e).IsHaarMeasure := e.isHaarMeasure_map _
  obtain ⟨c, c0, h⟩ := haar_eq_smul (ν.prod ν') ((l.prod μ).map e)
  have k1 : IsCompact (e ⁻¹' (K ×ˢ (J : Set G2))) := e.toHomeomorph.isCompact_preimage.2 (hK.prod Jc)
  have j0 : ν'.real J ≠ 0 := (ENNReal.toReal_pos (Jo.measure_pos ν' ⟨1, J.one_mem⟩).ne' Jc.measure_lt_top.ne).ne'
  have pc : Continuous p := (continuous_snd.comp e.symm.continuous).congr fun z =>
    (hp _).symm.trans (congrArg p (e.apply_symm_apply z))
  let d : ℂ := (c : ℝ) / ν'.real J
  refine ⟨_, ‖d‖ * l.real (Prod.fst '' (e ⁻¹' (K ×ˢ J))), k1.image continuous_snd, fun a ha hs M hM => ?_⟩
  let α : G × G2 → ℂ := fun z => a z.1 * (J : Set G2).indicator 1 z.2
  have s : ∀ z, α z ≠ 0 → z ∈ K ×ˢ (J : Set G2) := fun z h =>
    ⟨hs _ (left_ne_zero_of_mul h), Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h)⟩
  have ac : Cc α := ⟨(ha.1.comp continuous_fst).mul ((IsClopen.continuous_indicator ⟨Jc.isClosed, Jo⟩
    continuous_const).comp continuous_snd), HasCompactSupport.intro (hK.prod Jc) fun z hz => by_contra fun c => hz (s z c)⟩
  obtain ⟨b1, b2, b3, b4⟩ := marg l μ k1 (α := fun z => d * α (e z)) (M := ‖d‖ * M) ⟨continuous_const.mul (ac.1.comp e.continuous),
    (ac.2.comp_homeomorph e.toHomeomorph).mul_left⟩ (fun z h => s _ (right_ne_zero_of_mul h)) fun z => by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h : (e z).2 ∈ J
      · simpa [α, h] using hM _
      · simpa [α, h] using (norm_nonneg _).trans (hM 1)
  refine ⟨_, b1, b2, fun y => (b3 y).trans_eq (by ring), fun π v hv => Eq.trans ?_ (b4 π v)⟩
  have i1 : ∫ z, α z • π.ρ (p z) v ∂ν.prod ν' = (ν'.real J : ℂ) • ∫ g, a g • π.ρ (p (g, 1)) v ∂ν := by
    rw [integral_prod (fun z => α z • π.ρ (p z) v) ((ac.1.smul ((π.cont v).comp pc)).integrable_of_hasCompactSupport ac.2.smul_right), ← integral_smul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    have : ∀ k, α (g, k) • π.ρ (p (g, k)) v = (J : Set G2).indicator (fun _ => a g • π.ρ (p (g, 1)) v) k := fun k => by
      by_cases h : k ∈ J
      · rw [show (g, k) = (g, 1) * (1, k) by simp, map_mul, π.mul, hv k h]; simp [α, h]
      · simp [α, h]
    simp only [this]
    rw [integral_indicator_const _ Jo.measurableSet, Complex.coe_smul]
  rw [h, integral_smul_nnreal_measure, show ∫ z, α z • π.ρ (p z) v ∂(l.prod μ).map e = _ from
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map _] at i1
  simp only [mul_smul, integral_smul]
  have j0' : (ν'.real J : ℂ) ≠ 0 := by exact_mod_cast j0
  rw [show d = _ from div_eq_inv_mul _ _, mul_smul, eq_inv_smul_iff₀ j0', ← i1, Complex.coe_smul, NNReal.smul_def]
  congr 2
  funext z
  exact congrArg (fun y => α (e z) • π.ρ y v) (hp z)
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer EisensteinContinuation.N IntertwinerWhittakerLemmas
variable {G G2 X T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group G2] [TopologicalSpace G2]
  [IsTopologicalGroup G2] [LocallyCompactSpace G2] [T2Space G2] [SecondCountableTopology G2]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [T2Space T]
  [SecondCountableTopology T]
  {Γ : Subgroup X} [Countable Γ] {μ : Measure X} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set X}
  (hD : IsFundamentalDomain Γ D μ) (ν : Measure G) [ν.IsHaarMeasure] (e : T × X ≃ₜ* G × G2) (p : G × G2 →* X)
abbrev AmbientHilbertSpace := HS (cuspidalL2Space_closed_invariant (𝒩 := ∅) hD)
abbrev ambientHilbertEmbedding := jH (cuspidalL2Space_closed_invariant (𝒩 := ∅) hD)
abbrev πB := lTwoClosureRep (cuspidalL2Space_closed_invariant (𝒩 := ∅) hD) hD
structure WhittakerFunctionalData₂ (W : AmbientHilbertSpace hD →ₗ[ℂ] ℂ) (N : X → Prop) (χ : X → ℂ) : Prop where
  fin : ∀ K : Set X, IsCompact K → (K ∩ Γ).Finite
  hp : ∀ z, p (e z) = z.2
  lg : HasCompactOpenSubgroupBasis G2
  bd : ∃ Ω, IsCompact Ω ∧ ∀ φ (C : ℝ), (∀ g ∈ Ω, ‖φ.1 g‖ ≤ C) → ‖W (ambientHilbertEmbedding hD φ)‖ ≤ C
  left : ∀ u, N u → ∀ φ, W ((πB hD).ρ u (ambientHilbertEmbedding hD φ)) = χ u * W (ambientHilbertEmbedding hD φ)
structure IsSeparatingEquivariantFunctional (W : AmbientHilbertSpace hD →ₗ[ℂ] ℂ) (N : X → Prop) (χ : X → ℂ) (𝒩 : Set (Subgroup X)) : Prop extends WhittakerFunctionalData₂ hD e p W N χ where
  inj : ∀ φ, φ.1 ∈ C2 Γ 𝒩 μ D → (∀ g, W ((πB hD).ρ g (ambientHilbertEmbedding hD φ)) = 0) → φ = 0
def opG (π : UnitaryContinuousRep X) (a : G → ℂ) (v : π.E) : π.E := ∫ g, a g • π.ρ (p (g, 1)) v ∂ν
variable {hD e p} {W : AmbientHilbertSpace hD →ₗ[ℂ] ℂ} {N : X → Prop} {χ : X → ℂ} (S : WhittakerFunctionalData₂ hD e p W N χ)
include S
theorem WhittakerFunctionalData₂.pc : Continuous p := (continuous_snd.comp e.symm.continuous).congr fun z =>
  (S.hp _).symm.trans (congrArg p (e.apply_symm_apply z))
theorem WhittakerFunctionalData₂.int (π : UnitaryContinuousRep X) {a} (ha : Cc a) (v) : Integrable (fun g => a g • π.ρ (p (g, 1)) v) ν :=
  (ha.1.smul ((π.cont v).comp (S.pc.comp (Continuous.prodMk_left 1)))).integrable_of_hasCompactSupport ha.2.smul_right
theorem WhittakerFunctionalData₂.mem {𝒩' σ} (hσ : ClosedInv Γ 𝒩' μ D σ) {a} (ha : Cc a) {v : HS hσ}
    (hv : ∀ᶠ k in 𝓝 (1 : G2), π0 hσ (p (1, k)) v = v) : ∃ φ, jH hσ φ = opG ν p (lTwoClosureRep hσ hD) a v := by
  obtain ⟨J, Jo, Jc, hJ⟩ := S.lg _ hv
  obtain ⟨K', c, -, h⟩ := testElement μ ν e S.hp ha.2.isCompact Jo Jc
  obtain ⟨M, hM⟩ := ha.1.bounded_above_of_compact_support ha.2
  obtain ⟨β, b1, -, -, b4⟩ := h a ha (fun g h => subset_tsupport _ h) M hM
  obtain ⟨m, r⟩ := ev_mem hσ hD S.fin b1.1 b1.2 v
  exact ⟨_, r.trans (b4 (lTwoClosureRep hσ hD) v hJ).symm⟩
theorem WhittakerFunctionalData₂.bound {J : Subgroup G2} (Jo : IsOpen (J : Set G2)) (Jc : IsCompact (J : Set G2)) {K : Set G}
    (hK : IsCompact K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a, Cc a → (∀ g, a g ≠ 0 → g ∈ K) → ∀ M : ℝ, (∀ g, ‖a g‖ ≤ M) → ∀ v : AmbientHilbertSpace hD,
      (∀ k ∈ J, (πB hD).ρ (p (1, k)) v = v) → ‖W (opG ν p (πB hD) a v)‖ ≤ C * M * ‖v‖ := by
  obtain ⟨K', c, k', h⟩ := testElement μ ν e S.hp hK Jo Jc
  obtain ⟨Ω, o, hΩ⟩ := S.bd
  obtain ⟨f, f1, -, f2, f3⟩ := exists_continuous_one_zero_of_isCompact k' isClosed_empty (disjoint_empty _)
  have fc : Continuous fun y => (f y : ℂ) := Complex.continuous_ofReal.comp f.continuous
  obtain ⟨C, C0, hC⟩ := conv_pt (cuspidalL2Space_closed_invariant (𝒩 := ∅) hD) hD S.fin fc (f2.comp_left (g := Complex.ofReal) rfl) o
  refine ⟨|c| * C, by positivity, fun a ha hs M hM v hv => ?_⟩
  obtain ⟨β, b1, b2, b3, b4⟩ := h a ha hs M hM
  have M0 := (norm_nonneg _).trans (hM 1)
  obtain ⟨m, r⟩ := ev_mem _ hD S.fin b1.1 b1.2 v
  rw [show opG ν p (πB hD) a v = _ from b4 (πB hD) v hv]
  refine (congrArg (fun x => ‖W x‖) r).ge.trans (hΩ _ _ fun g hg => ?_)
  refine (denseRange_jH _).induction_on (p := fun v => ‖ev (cuspidalL2Space_closed_invariant (𝒩 := ∅) hD) b1.1 b1.2 g v‖ ≤ |c| * C * M * ‖v‖) v
    (isClosed_le (by fun_prop) (by fun_prop)) fun φ => ?_
  let ψ : C2S Γ μ D ∅ := ⟨fun y => (‖φ.1 y‖ : ℂ), Complex.continuous_ofReal.comp φ.2.1.norm, fun γ h g => by
    simp only [φ.2.2.1 γ h g], φ.2.2.2.1.norm.ofReal, fun _ h => h.elim⟩
  have n : ‖ambientHilbertEmbedding hD ψ‖ = ‖ambientHilbertEmbedding hD φ‖ := by
    rw [norm_hilbertEmbedding, norm_hilbertEmbedding, eLpNorm_congr_norm_ae (g := φ.1) ψ.2.1.aestronglyMeasurable
      φ.2.1.aestronglyMeasurable (.of_forall fun y => by simp [ψ])]
  have i : Integrable (fun y => f y * ‖φ.1 (g * y)‖) μ := (f.continuous.mul
    (φ.2.1.comp (continuous_const_mul g)).norm).integrable_of_hasCompactSupport f2.mul_right
  have := hC ψ g hg
  rw [n, show WhittakerL2Bounds.conv μ id (fun y => (f y : ℂ)) ψ.1 g = (∫ y, f y * ‖φ.1 (g * y)‖ ∂μ : ℝ) by
    rw [← integral_complex_ofReal]; simp [WhittakerL2Bounds.conv, ψ], Complex.norm_real] at this
  rw [ev_j _ hD S.fin]
  refine (norm_integral_le_of_norm_le (i.const_mul (|c| * M)) (.of_forall fun y => ?_)).trans ?_
  · by_cases z : β y = 0
    · have := (f3 y).1; simp only [z, zero_mul, norm_zero]; positivity
    · rw [norm_mul, f1 (b2 y z), Pi.one_apply, one_mul]
      exact mul_le_mul_of_nonneg_right ((b3 y).trans (by gcongr; exact le_abs_self c)) (norm_nonneg _)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans this) (by positivity)).trans_eq (by ring)
omit S in
theorem op_l (π : UnitaryContinuousRep X) (a : G → ℂ) (u v) (i : Integrable (fun g => a g • π.ρ (p (g, 1)) v) ν) :
    opG ν p π (fun g => a (u⁻¹ * g)) v = π.ρ (p (u, 1)) (opG ν p π a v) := by
  rw [opG, ← integral_mul_left_eq_self _ u, opG]
  refine Eq.trans ?_ ((π.ρ (p (u, 1))).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm i)
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp [← π.mul, ← map_mul]
omit S in
theorem op_f (π : UnitaryContinuousRep X) (a : G → ℂ) (h v) (i : Integrable (fun g => a g • π.ρ (p (g, 1)) v) ν) :
    opG ν p π a (π.ρ (p (1, h)) v) = π.ρ (p (1, h)) (opG ν p π a v) := by
  refine Eq.trans ?_ ((π.ρ (p (1, h))).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm i)
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp [← π.mul, ← map_mul]
omit S in
theorem op_r [ν.IsMulRightInvariant] (π : UnitaryContinuousRep X) (a : G → ℂ) (h v) :
    opG ν p π (fun g => a (g * h)) v = opG ν p π a (π.ρ (p (h⁻¹, 1)) v) := by
  rw [opG, opG, ← integral_mul_right_eq_self (fun g => a g • π.ρ (p (g, 1)) (π.ρ (p (h⁻¹, 1)) v)) h]
  simp only [← π.mul, ← map_mul, Prod.mk_mul_mk, mul_one, mul_inv_cancel_right]
theorem WhittakerFunctionalData₂.wf {E : URep G} (ι : E.E →L[ℂ] AmbientHilbertSpace hD) (h1 : ∀ g x, ι (E.ρ g x) = (πB hD).ρ (p (g, 1)) (ι x))
    (h2 : ∀ᶠ k in 𝓝 (1 : G2), ∀ x, (πB hD).ρ (p (1, k)) (ι x) = ι x) {N1 : G → Prop} {χ1 : G → ℂ}
    (h3 : ∀ u, N1 u → N (p (u, 1)) ∧ χ (p (u, 1)) = χ1 u) :
    IsWhittakerFunctionalForm N1 χ1 E fun a x => W (opG ν p (πB hD) a (ι x)) where
  add a b ha hb x := by
    simp only [opG, Pi.add_apply, add_smul]; rw [integral_add (S.int ν _ ha _) (S.int ν _ hb _), map_add]
  smul c a ha x := by simp only [opG, Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul, map_smul]
  add' a ha x y := by
    simp only [opG, map_add, smul_add]; rw [integral_add (S.int ν _ ha _) (S.int ν _ ha _), map_add]
  smul' a ha c x := by simp only [opG, map_smul, smul_comm (a _) c, integral_smul, smul_eq_mul]
  bd K hK := by
    obtain ⟨J, Jo, Jc, hJ⟩ := S.lg _ h2
    obtain ⟨C, C0, hC⟩ := S.bound ν Jo Jc hK
    refine ⟨C * ‖ι‖, fun a ha hs M hM x => (hC a ha hs M hM _ fun k hk => hJ hk x).trans ?_⟩
    have := (norm_nonneg _).trans (hM 1)
    exact (mul_le_mul_of_nonneg_left (ι.le_opNorm x) (by positivity)).trans_eq (by ring)
  right a ha h x := by
    have := rightG μ ν e
    rw [h1, op_r]
  left a ha u hu x := by
    obtain ⟨φ, r⟩ := S.mem ν _ ha (h2.mono fun k h => h x)
    rw [op_l ν _ _ _ _ (S.int ν _ ha _), ← (h3 u hu).2]
    exact r ▸ S.left _ (h3 u hu).1 φ
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer EisensteinContinuation.N IntertwinerWhittakerLemmas
variable {G G2 X T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group G2] [TopologicalSpace G2]
  [IsTopologicalGroup G2] [LocallyCompactSpace G2] [T2Space G2] [SecondCountableTopology G2]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [T2Space T]
  [SecondCountableTopology T]
  {Γ : Subgroup X} [Countable Γ] {μ : Measure X} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set X}
  {hD : IsFundamentalDomain Γ D μ} (ν : Measure G) [ν.IsHaarMeasure] {e : T × X ≃ₜ* G × G2} {p : G × G2 →* X}
  {W : AmbientHilbertSpace hD →ₗ[ℂ] ℂ} {N : X → Prop} {χ : X → ℂ} {𝒩 : Set (Subgroup X)} (S : IsSeparatingEquivariantFunctional hD e p W N χ 𝒩)
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {L : LG G A}
  {E : URep (G × G2)} {E1 : URep G} {σ σ' : Submodule ℂ (X → ℂ)}
theorem test_l {a} (h : L.Test a) (x : G) : L.Test fun M => a (L.r x * M) :=
  ⟨h.1.comp (contDiff_const.mul contDiff_id), by
    simpa only [← map_mul] using! h.2.comp_homeomorph (Homeomorph.mulLeft x)⟩
theorem test_c {a} (h : L.Test a) : Cc fun g => a (L.r g) := ⟨h.cont, h.2⟩
variable (p E σ) in
structure IsRealisationEmbedding (ι : E.E →L[ℂ] AmbientHilbertSpace hD) : Prop where
  eqv : ∀ z x, ι (E.ρ z x) = (πB hD).ρ (p z) (ι x)
  inj : Function.Injective ι
  mem : ∀ a, Cc a → ∀ x, (∀ᶠ k in 𝓝 (1 : G2), E.ρ (1, k) x = x) → ∃ φ, φ.1 ∈ σ ∧ ambientHilbertEmbedding hD φ = opG ν p (πB hD) a (ι x)
include S
theorem IsSeparatingEquivariantFunctional.em (hσ : ClosedInv Γ 𝒩 μ D σ) (I : E.E →L[ℂ] HS hσ) (h1 : ∀ z x, I (E.ρ z x) = π0 hσ (p z) (I x))
    (h2 : Function.Injective I) : ∃ ι : E.E →L[ℂ] AmbientHilbertSpace hD, IsRealisationEmbedding ν p E σ ι := by
  have le : σ ≤ C2S Γ μ D ∅ := fun φ h => let c := hσ.1 h; ⟨c.1, c.2.1, c.2.2.1, fun _ h => h.elim⟩
  obtain ⟨U, -, t1, t2⟩ := RestrictedProductFlath.exists_inc hσ hD (cuspidalL2Space_closed_invariant hD) le
  refine ⟨U.toContinuousLinearMap.comp I, fun z x => (congrArg U (h1 z x)).trans (t2 _ _), U.injective.comp h2,
    fun a ha x hx => ?_⟩
  obtain ⟨φ, r⟩ := S.mem ν hσ ha (v := I x) (hx.mono fun k h => by rw [← h1, h])
  refine ⟨⟨φ.1, le φ.2⟩, φ.2, (t1 φ).symm.trans ((congrArg U r).trans
    ((U.toContinuousLinearMap.integral_comp_comm (S.int ν (lTwoClosureRep hσ hD) ha _)).symm.trans ?_))⟩
  exact integral_congr_ae (.of_forall fun g => (map_smul _ _ _).trans (congrArg _ (t2 _ _)))
theorem IsSeparatingEquivariantFunctional.main (f : Gen2 (MonoidHom.inl G G2) (MonoidHom.inr G G2)) {N1 : G → Prop} {χ1 : G → ℂ}
    (h1 : ∀ u, N1 u → N (p (u, 1)) ∧ χ (p (u, 1)) = χ1 u) {N2 : G2 → Prop} {χ2 : G2 → ℂ}
    (h2 : ∀ u, N2 u → N (p (1, u)) ∧ χ (p (1, u)) = χ2 u)
    (du : ∀ Λ Λ', IsWhittakerFunctionalForm N1 χ1 E1 Λ → IsWhittakerFunctionalForm N1 χ1 E1 Λ' → ∀ a0 x0, L.Test a0 → Λ (fun g => a0 (L.r g)) x0 ≠ 0 →
      ∃ c : ℂ, ∀ a, L.Test a → ∀ x, Λ' (fun g => a (L.r g)) x = c * Λ (fun g => a (L.r g)) x)
    (h0 : JSp E1 (ur E) (MonoidHom.inl G G2) (MonoidHom.inr G G2) ≠ ⊥)
    (fu : ∀ Λ Λ' : JSp E1 (ur E) (MonoidHom.inl G G2) (MonoidHom.inr G G2) →ₗ[ℂ] ℂ,
      (∀ u, N2 u → ∀ y, Λ (UnitaryMultiplicityRepresentation f E1 (ur E) u y) = χ2 u * Λ y) →
      (∀ u, N2 u → ∀ y, Λ' (UnitaryMultiplicityRepresentation f E1 (ur E) u y) = χ2 u * Λ' y) → Λ ≠ 0 → ∃ c : ℂ, Λ' = c • Λ)
    (hσ : ClosedInv Γ 𝒩 μ D σ) (hσ' : ClosedInv Γ 𝒩 μ D σ') {ι ι' : E.E →L[ℂ] AmbientHilbertSpace hD} (m : IsRealisationEmbedding ν p E σ ι)
    (m' : IsRealisationEmbedding ν p E σ' ι') : ∃ φ, φ ≠ 0 ∧ φ ∈ σ ∧ φ ∈ σ' := by
  have := rightG μ ν e
  let Y := JSp E1 (ur E) (MonoidHom.inl G G2) (MonoidHom.inr G G2)
  let v : (E.E →L[ℂ] AmbientHilbertSpace hD) → Y → (A → ℂ) → E1.E → AmbientHilbertSpace hD := fun ι κ a x =>
    opG ν p (πB hD) (fun g => a (L.r g)) (ι (κ.1 x))
  have wf : ∀ {σ ι}, IsRealisationEmbedding ν p E σ ι → ∀ κ : Y, IsWhittakerFunctionalForm N1 χ1 E1 fun a x => W (opG ν p (πB hD) a (ι (κ.1 x))) :=
    fun {σ ι} m κ => S.wf ν (ι.comp κ.1) (fun g x => (congrArg ι (κ.2.1 g x)).trans (m.eqv _ _))
      (κ.2.2.mono fun k h x => (m.eqv _ _).symm.trans (congrArg ι (h x))) h1
  have tr : ∀ {σ ι}, IsRealisationEmbedding ν p E σ ι → ∀ κ a x, L.Test a → ∀ g h, (πB hD).ρ (p (g, h)) (v ι κ a x) =
      v ι (UnitaryMultiplicityRepresentation f E1 (ur E) h κ) (fun M => a (L.r g⁻¹ * M)) x := fun {σ ι} m κ a x t g h => by
    have := op_l ν (p := p) (πB hD) (fun g => a (L.r g)) g _ (S.int ν _ (test_c t) ((πB hD).ρ (p (1, h)) (ι (κ.1 x))))
    rw [op_f ν _ _ _ _ (S.int ν _ (test_c t) _), ← UnitaryContinuousRep.mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul, ← m.eqv] at this
    simp only [map_mul] at this
    exact this.symm
  have nz : ∀ {σ ι}, IsRealisationEmbedding ν p E σ ι → ∀ κ a x, L.Test a → v ι κ a x = ι (κ.1 (op L ν (HarishChandraAdmissibility.boundedOperatorHom E1) a x)) :=
    fun {σ ι} m κ a x t => by
    refine Eq.trans ?_ ((ι.comp κ.1).integral_comp_comm (int_t ν t ((isoE E1).2 x)))
    refine integral_congr_ae (.of_forall fun g => Eq.trans (congrArg _ ?_) (map_smul _ _ _).symm)
    exact ((congrArg ι (κ.2.1 g x)).trans (m.eqv _ _)).symm
  obtain ⟨κ, k1, k0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨c, -, hc⟩ := hom_inner k1.1 k1.1
  have ki : ∀ x, κ x = 0 → x = 0 := fun x h => by_contra fun x0 => k0 (ContinuousLinearMap.ext fun u => by
    have := hc x x
    rw [h, inner_zero_left, eq_comm, mul_eq_zero, inner_self_eq_zero] at this
    exact inner_self_eq_zero.1 (by rw [hc, this.resolve_right x0, zero_mul]))
  have := E1.nontriv
  obtain ⟨x, x0⟩ := exists_ne (0 : E1.E)
  obtain ⟨a, t, a0⟩ : ∃ a, L.Test a ∧ op L ν (HarishChandraAdmissibility.boundedOperatorHom E1) a x ≠ 0 := by
    by_contra! c; exact x0 (sep ν (isoE E1) c)
  obtain ⟨φ, p1, p2⟩ := m.mem _ (test_c t) (κ x) (k1.2.mono fun k h => h x)
  obtain ⟨φ', p1', p2'⟩ := m'.mem _ (test_c t) (κ x) (k1.2.mono fun k h => h x)
  have n : ∀ {σ ι}, IsRealisationEmbedding ν p E σ ι → ∀ φ, ambientHilbertEmbedding hD φ = v ι ⟨κ, k1⟩ a x → φ ≠ 0 := fun {σ ι} m φ r z => by
    rw [z, map_zero, nz m _ _ _ t] at r
    exact a0 (ki _ (m.inj (r.symm.trans (map_zero _).symm)))
  have sj : ∀ y, ∃ g h, p (g, h) = y := fun y => ⟨_, _, S.hp (1, y)⟩
  obtain ⟨y, hy⟩ : ∃ y, W ((πB hD).ρ y (ambientHilbertEmbedding hD φ)) ≠ 0 := by
    by_contra! c; exact n m φ p2 (S.inj φ (hσ.1 p1) c)
  obtain ⟨g0, h0, rfl⟩ := sj y
  rw [show ambientHilbertEmbedding hD φ = v ι ⟨κ, k1⟩ a x from p2, tr m _ _ _ t] at hy
  have t0 := test_l t g0⁻¹
  set a0 := fun M => a (L.r g0⁻¹ * M)
  set κ0 := UnitaryMultiplicityRepresentation f E1 (ur E) h0 ⟨κ, k1⟩
  let Λ : (E.E →L[ℂ] AmbientHilbertSpace hD) → Y →ₗ[ℂ] ℂ := fun ι =>
    { toFun := fun κ => W (v ι κ a0 x)
      map_add' := fun κ κ' => by
        simp only [v, opG, Submodule.coe_add, add_apply, map_add, smul_add]
        rw [integral_add (S.int ν _ (test_c t0) _) (S.int ν _ (test_c t0) _), map_add]
      map_smul' := fun c κ => by
        simp only [v, opG, Submodule.coe_smul, smul_apply, map_smul, smul_comm (a0 _) c,
          integral_smul, RingHom.id_apply] }
  have wh : ∀ {σ ι}, IsRealisationEmbedding ν p E σ ι → ∀ u, N2 u → ∀ y, Λ ι (UnitaryMultiplicityRepresentation f E1 (ur E) u y) = χ2 u * Λ ι y := fun {σ ι} m u hu y => by
    obtain ⟨ψ, -, r⟩ := m.mem _ (test_c t0) (y.1 x) (y.2.2.mono fun k h => h x)
    have := tr m y a0 x t0 1 u
    simp only [inv_one, map_one, one_mul] at this
    refine (congrArg W this).symm.trans ?_
    rw [← (h2 u hu).2]
    have := S.left _ (h2 u hu).1 ψ
    rw [r] at this; exact this
  obtain ⟨d, hd⟩ := fu _ _ (wh m) (wh m') fun z => hy (LinearMap.congr_fun z κ0)
  have key : ∀ κ b, L.Test b → W (v ι' κ b x) = d * W (v ι κ b x) := fun κ b tb => by
    obtain ⟨c, hc⟩ := du _ _ (wf m κ0) (wf m κ) a0 x t0 hy
    obtain ⟨c', hc'⟩ := du _ _ (wf m κ0) (wf m' κ) a0 x t0 hy
    have : c' * W (v ι κ0 a0 x) = d * (c * W (v ι κ0 a0 x)) :=
      (hc' a0 t0 x).symm.trans ((LinearMap.congr_fun hd κ).trans (congrArg (d * ·) (hc a0 t0 x)))
    rw [← mul_assoc] at this
    exact (hc' b tb x).trans (by rw [mul_right_cancel₀ hy this, mul_assoc]; exact congrArg _ (hc b tb x).symm)
  have z := S.inj (φ' - d • φ) ((C2S Γ μ D 𝒩).sub_mem (hσ'.1 p1') ((C2S Γ μ D 𝒩).smul_mem d (hσ.1 p1))) fun y => by
    obtain ⟨g, h, rfl⟩ := sj y
    rw [map_sub, map_smul, map_sub, map_smul, map_sub, map_smul, show ambientHilbertEmbedding hD φ = v ι ⟨κ, k1⟩ a x from p2,
      show ambientHilbertEmbedding hD φ' = v ι' ⟨κ, k1⟩ a x from p2', tr m _ _ _ t, tr m' _ _ _ t, key _ _ (test_l t _), smul_eq_mul, sub_self]
  refine ⟨φ'.1, fun z => n m' φ' p2' (Subtype.ext z), ?_, p1'⟩
  rw [sub_eq_zero.1 z]; exact σ.smul_mem d p1
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
section
open Set Filter Topology MeasureTheory Matrix
open scoped Matrix.Norms.Operator ComplexConjugate InnerProductSpace NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer IntertwinerWhittakerLemmas
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] {N : G → Prop} {χ : G → ℂ} {E : URep G}
theorem Cc.cj {a : G → ℂ} (h : Cc a) : Cc fun g => conj (a g) :=
  ⟨Complex.continuous_conj.comp h.1, h.2.comp_left (g := conj) (map_zero _)⟩
theorem riesz {Λ} (h : IsWhittakerFunctionalForm N χ E Λ) : ∃ P : (G → ℂ) →ₗ[ℂ] E.E, RealWhittakerUniqueness.IsBoundedIntertwiner P ∧
    (∀ a, Cc a → ∀ x, ⟪P a, x⟫_ℂ = Λ (fun g => conj (a g)) x) ∧
    ∀ a, Cc a → ∀ u, N u⁻¹ → P (fun g => a (u * g)) = conj (χ u⁻¹) • P a := by
  borelize G
  have ex : ∀ a, Cc a → ∃ y : E.E, ∀ x, ⟪y, x⟫_ℂ = Λ (fun g => conj (a g)) x := fun a ha => by
    obtain ⟨C, hC⟩ := h.bd _ ha.cj.2.isCompact
    obtain ⟨M, hM⟩ := ha.cj.1.bounded_above_of_compact_support ha.cj.2
    exact ⟨(InnerProductSpace.toDual ℂ E.E).symm (LinearMap.mkContinuous ⟨⟨_, h.add' _ ha.cj⟩, h.smul' _ ha.cj⟩ _
      (hC _ ha.cj (fun g e => subset_tsupport _ e) M hM)), fun x => InnerProductSpace.toDual_symm_apply⟩
  choose! y hy using ex
  let S : Submodule ℂ (G → ℂ) :=
    { carrier := {a | Cc a}
      zero_mem' := ⟨continuous_const, HasCompactSupport.zero⟩
      add_mem' := fun a b => ⟨a.1.add b.1, a.2.add b.2⟩
      smul_mem' := fun c _ b => ⟨b.1.const_smul c, b.2.mul_left (f := fun _ => c)⟩ }
  let P0 : S →ₗ[ℂ] E.E :=
    { toFun := fun a => y a.1
      map_add' := fun a b => ext_inner_right ℂ fun x => by
        rw [inner_add_left, hy _ (a + b).2, hy _ a.2, hy _ b.2, ← h.add _ _ (Cc.cj a.2) (Cc.cj b.2)]
        congr 1; funext g; simp
      map_smul' := fun c a => ext_inner_right ℂ fun x => by
        rw [RingHom.id_apply, inner_smul_left, hy _ (c • a).2, hy _ a.2, ← h.smul _ _ (Cc.cj a.2)]
        congr 1; funext g; simp }
  obtain ⟨P, hP⟩ := P0.exists_extend
  have e : ∀ a, Cc a → ∀ x, ⟪P a, x⟫_ℂ = Λ (fun g => conj (a g)) x := fun a ha x => by
    rw [show P a = y a from LinearMap.congr_fun hP ⟨a, ha⟩, hy a ha]
  refine ⟨P, ⟨fun K hK => ?_, fun a ha k => ext_inner_right ℂ fun x => ?_⟩, e,
    fun a ha u hu => ext_inner_right ℂ fun x => ?_⟩
  · obtain ⟨C, hC⟩ := h.bd K hK
    refine ⟨|C|, fun a B a1 a2 a3 => ?_⟩
    have ha : Cc a := ⟨a1, HasCompactSupport.intro hK a2⟩
    have := hC _ ha.cj (fun g e => by_contra fun c => e (by simp [a2 g c])) B (by simpa using a3) (P a)
    rw [← e a ha, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at this
    have B0 := (norm_nonneg _).trans (a3 1)
    rcases (norm_nonneg (P a)).eq_or_lt with z | z
    · rw [← z]; positivity
    · exact (le_of_mul_le_mul_right this z).trans (by gcongr; exact le_abs_self C)
  · rw [e _ (RealWhittakerUniqueness.IsContinuousCompactSupport₂.cfR ha |>.cc k), RealWhittakerUniqueness.ai, e a ha, ← h.right _ (Cc.cj ha)]
  · have := h.left _ ha.cj _ hu x
    rw [inv_inv] at this
    rw [e _ (RealWhittakerUniqueness.IsContinuousCompactSupport₂.cfL ha |>.cc u), this, inner_smul_left, e a ha, Complex.conj_conj]
end gen
variable {W W' : Type} [Fintype W] [Fintype W'] {n : ℕ}
theorem isMulRightInvariant_archimedeanGL [MeasurableSpace (ArchimedeanGL₂ W W' n)] [BorelSpace (ArchimedeanGL₂ W W' n)] (μ : Measure (ArchimedeanGL₂ W W' n)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  classical
  refine right_of_mod μ fun g => ?_
  let χ := Measure.modularCharacter (G := ArchimedeanGL₂ W W' n)
  have c : ∀ {𝕜 : Type} [Field 𝕜] (c : 𝕜ˣ) (g : GL (Fin n) 𝕜), g * dg (fun _ => c) = dg (fun _ => c) * g :=
    fun c g => by ext i j; simp [diagonalGL_val, mul_comm]
  have h1 : χ.comp (MonoidHom.inl _ _) = 1 := MonoidHom.pi_ext fun w x =>
    WhittakerFunctionals.char_GL ((χ.comp (MonoidHom.inl _ _)).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w))
      (fun a => mod_central fun g => Prod.ext (funext fun u => by
        by_cases e : u = w
        · subst e; simpa using c a _
        · simp [e]) (by simp)) x
  have h2 : χ.comp (MonoidHom.inr _ _) = 1 := MonoidHom.pi_ext fun w x =>
    WhittakerFunctionals.char_GL ((χ.comp (MonoidHom.inr _ _)).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w))
      (fun a => mod_central fun g => Prod.ext (by simp) (funext fun u => by
        by_cases e : u = w
        · subst e; simpa using c a _
        · simp [e])) x
  rw [show g = (g.1, 1) * (1, g.2) by simp, map_mul]
  exact (congrArg₂ (· * ·) (DFunLike.congr_fun h1 g.1) (DFunLike.congr_fun h2 g.2)).trans (mul_one 1)
theorem graph : RealWhittakerUniqueness.Graph (glL W W' n) :=
  ⟨(ContinuousLinearMap.id ℝ _).codRestrict ⊤ fun _ => trivial, 1, .of_forall fun p => by simp; rfl⟩
theorem IsArchimedeanUnitriangular.inv {u : ArchimedeanGL₂ W W' n} (h : IsArchimedeanUnitriangular u) : IsArchimedeanUnitriangular u⁻¹ := ⟨fun w => (h.1 w).inv, fun w => (h.2 w).inv⟩
theorem IsArchimedeanUnitriangular.mul {u v : ArchimedeanGL₂ W W' n} (h : IsArchimedeanUnitriangular u) (h' : IsArchimedeanUnitriangular v) : IsArchimedeanUnitriangular (u * v) :=
  ⟨fun w => (h.1 w).mul (h'.1 w), fun w => (h.2 w).mul (h'.2 w)⟩
theorem chi_mul {u v : ArchimedeanGL₂ W W' n} (h : IsArchimedeanUnitriangular u) (h' : IsArchimedeanUnitriangular v) : genericUnipotentCharacter (u * v) = genericUnipotentCharacter u * genericUnipotentCharacter v := by
  have a := fun w => superdiagonalSum_mul (h.1 w) (h'.1 w)
  have b := fun w => superdiagonalSum_mul (h.2 w) (h'.2 w)
  simp only [genericUnipotentCharacter, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, a, b, Complex.add_re, mul_add, Finset.sum_add_distrib,
    Circle.exp_add, Circle.coe_mul]
  ring
theorem chi_one : genericUnipotentCharacter (1 : ArchimedeanGL₂ W W' n) = 1 := by simp [genericUnipotentCharacter]
theorem chi_inv {u : ArchimedeanGL₂ W W' n} (h : IsArchimedeanUnitriangular u) : conj (genericUnipotentCharacter u⁻¹) = genericUnipotentCharacter u := by
  have := chi_mul h.inv h
  rw [inv_mul_cancel, chi_one] at this
  rw [← Complex.inv_eq_conj (show ‖genericUnipotentCharacter u⁻¹‖ = 1 from Circle.norm_coe _)]
  exact (eq_inv_of_mul_eq_one_right this.symm).symm
variable (W W' n) in
def IntertwinerUniqueness : Prop := ∀ (E : URep (ArchimedeanGL₂ W W' n)) (P P' : (ArchimedeanGL₂ W W' n → ℂ) →ₗ[ℂ] E.E), RealWhittakerUniqueness.IsBoundedIntertwiner P → RealWhittakerUniqueness.IsBoundedIntertwiner P' →
  (∀ u, IsArchimedeanUnitriangular u → ∀ a, RealWhittakerUniqueness.IsContinuousCompactSupport₂ a → P (fun g => a (u * g)) = genericUnipotentCharacter u • P a) →
  (∀ u, IsArchimedeanUnitriangular u → ∀ a, RealWhittakerUniqueness.IsContinuousCompactSupport₂ a → P' (fun g => a (u * g)) = genericUnipotentCharacter u • P' a) → (∃ f ∈ RealWhittakerUniqueness.SmoothTestFunctions (glL W W' n), P f ≠ 0) →
  ∃ c : ℂ, ∀ f ∈ RealWhittakerUniqueness.SmoothTestFunctions (glL W W' n), P' f = c • P f
theorem whittakerUniqueness_of_intertwinerUniqueness (h : IntertwinerUniqueness W W' n) : WhittakerFunctionalUniqueness₃ W W' n := fun E Λ Λ' w w' a0 x0 t0 n0 => by
  obtain ⟨P, p1, p2, p3⟩ := riesz w
  obtain ⟨P', p1', p2', p3'⟩ := riesz w'
  have t : ∀ a, (glL W W' n).Test a → (fun g => conj (a ((glL W W' n).r g))) ∈ RealWhittakerUniqueness.SmoothTestFunctions (glL W W' n) := fun a t =>
    RealWhittakerUniqueness.comp_mem_smoothTestFunctions (a := fun M => conj (a M)) ⟨Complex.conjCLE.contDiff.comp t.1, (Cc.cj ⟨t.cont, t.2⟩).2⟩
  obtain ⟨c, hc⟩ := h E P P' p1 p1' (fun u hu a ha => chi_inv hu ▸ p3 a ha u hu.inv)
    (fun u hu a ha => chi_inv hu ▸ p3' a ha u hu.inv) ⟨_, t a0 t0, fun z => n0 (by
      simpa [z] using (p2 _ (RealWhittakerUniqueness.isContinuousCompactSupport_of_smoothTest (t a0 t0)) x0).symm)⟩
  refine ⟨conj c, fun a ta x => ?_⟩
  have := p2' _ (RealWhittakerUniqueness.isContinuousCompactSupport_of_smoothTest (t a ta)) x
  rw [hc _ (t a ta), inner_smul_left, p2 _ (RealWhittakerUniqueness.isContinuousCompactSupport_of_smoothTest (t a ta))] at this
  simpa using this.symm
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
section
open Set Filter Topology MeasureTheory Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer IntertwinerWhittakerLemmas RealWhittakerUniqueness
variable {W W' : Type} [Fintype W] [Fintype W'] {n : ℕ}
theorem det_uni {𝕜 : Type} [Field 𝕜] {M : Matrix (Fin n) (Fin n) 𝕜} (h : ∀ i j, j ≤ i → M i j = (1 : Matrix _ _ 𝕜) i j) :
    M.det ≠ 0 := by
  rw [det_of_isUpperTriangular fun i j c => (h i j (le_of_lt c)).trans (one_apply_ne (ne_of_gt c)),
    Finset.prod_eq_one fun i _ => (h i i le_rfl).trans (one_apply_eq _)]
  exact one_ne_zero
theorem anti_ne {s : Matrix (Fin n) (Fin n) ℂ} (hs : Anti s) (h : s.det ≠ 0) (i) : s i i.rev ≠ 0 := fun z =>
  h (det_eq_zero_of_row_eq_zero i fun j => by
    by_cases e : j = i.rev
    · rw [e, z]
    · exact hs i j e)
theorem bigCell_unipotent_unique₂ {u u' v v' s t : Matrix (Fin n) (Fin n) ℂ} (hu : Uni u) (hu' : Uni u') (hv : Uni v) (hv' : Uni v')
    (hs : Anti s) (ht : Anti t) (e : u * s * u' = v * t * v') (d : (u * s * u').det ≠ 0) : u = v ∧ u' = v' := by
  have d' := e ▸ d
  simp only [det_mul, mul_ne_zero_iff] at d d'
  let G := fun (x : Matrix (Fin n) (Fin n) ℂ) (h : Uni x) => GeneralLinearGroup.mkOfDetNeZero x (det_uni h)
  have a : UniT ((G v hv)⁻¹ * G u hu) := (UniT.inv (u := G v hv) hv).mul hu
  have b : UniT (G v' hv' * (G u' hu')⁻¹) := UniT.mul hv' (UniT.inv (u := G u' hu') hu')
  have k : ((G v hv)⁻¹ * G u hu).val * s = t * (G v' hv' * (G u' hu')⁻¹).val := by
    have := congrArg (fun x => ((G v hv)⁻¹).val * x * ((G u' hu')⁻¹).val)
      (show (G u hu).val * s * (G u' hu').val = (G v hv).val * t * (G v' hv').val from e)
    simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Units.inv_mul_cancel_left, Units.val_mul] using this
  generalize h1 : (G v hv)⁻¹ * G u hu = A at a k
  generalize h2 : G v' hv' * (G u' hu')⁻¹ = B at b k
  have k' : ∀ i j, A.val i j * s j j.rev = t i i.rev * B.val i.rev j.rev := fun i j => by
    have := congrFun (congrFun k i) j.rev
    rwa [mul_apply, mul_apply, Finset.sum_eq_single j (fun l _ h => by
      rw [hs l _ fun c => h (Fin.rev_injective c).symm, mul_zero]) (by simp),
      Finset.sum_eq_single i.rev (fun l _ h => by rw [ht i l h, zero_mul]) (by simp)] at this
  have a1 : A = 1 := Units.ext (Matrix.ext fun i j => (le_or_gt j i).elim (a i j) fun l => by
    have := k' i j
    rw [b _ _ (Fin.rev_le_rev.2 l.le), one_apply_ne (Fin.rev_injective.ne l.ne), mul_zero] at this
    exact ((mul_eq_zero.1 this).resolve_right (anti_ne hs d.1.2 j)).trans (one_apply_ne l.ne).symm)
  have b1 : B = 1 := Units.ext (Matrix.ext fun i j => (le_or_gt j i).elim (b i j) fun l => by
    have := k' i.rev j.rev
    rw [a _ _ (Fin.rev_le_rev.2 l.le), one_apply_ne (Fin.rev_injective.ne l.ne), zero_mul] at this
    simpa only [Fin.rev_rev, Units.val_one] using
      ((mul_eq_zero.1 this.symm).resolve_left (anti_ne ht d'.1.2 _)).trans (one_apply_ne l.ne).symm)
  exact ⟨congrArg Units.val (inv_mul_eq_one.1 (h1.trans a1)).symm,
    congrArg Units.val (mul_inv_eq_one.1 (h2.trans b1)).symm⟩
def archimedeanMatrixComponent : W ⊕ W' → ArchimedeanMatrixAlgebra W W' n →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ
  | .inl w => (Algebra.ofId ℝ ℂ).mapMatrix.comp ((Pi.evalAlgHom ℝ _ w).comp (AlgHom.fst ℝ _ _))
  | .inr w => (Pi.evalAlgHom ℝ _ w).comp (AlgHom.snd ℝ _ _)
@[simp] theorem rho_l (w : W) (a : ArchimedeanMatrixAlgebra W W' n) (i j) : archimedeanMatrixComponent (.inl w) a i j = (a.1 w i j : ℂ) := rfl
@[simp] theorem rho_r (w : W') (a : ArchimedeanMatrixAlgebra W W' n) (i j) : archimedeanMatrixComponent (.inr w) a i j = a.2 w i j := rfl
theorem uni_l {w : W} {a : ArchimedeanMatrixAlgebra W W' n} : Uni (archimedeanMatrixComponent (.inl w) a) ↔ ∀ i j, j ≤ i → a.1 w i j = (1 : Matrix _ _ ℝ) i j :=
  forall₃_congr fun i j _ => by
    rw [rho_l, ← Complex.ofReal_inj, one_apply, one_apply]; split_ifs <;> simp
theorem lift {u : W ⊕ W' → Matrix (Fin n) (Fin n) ℂ} (h : ∀ w, Uni (u w))
    (re : ∀ w, u (.inl w) = (u (.inl w)).map conj) : ∃ a, ∀ w, archimedeanMatrixComponent w ((glL W W' n).r a) = u w := by
  have r : ∀ w i j, ((u (.inl w) i j).re : ℂ) = u (.inl w) i j := fun w i j =>
    Complex.conj_eq_iff_re.1 (congrFun (congrFun (re w) i) j).symm
  refine ⟨(fun w => GeneralLinearGroup.mkOfDetNeZero ((u (.inl w)).map Complex.re) (det_uni fun i j l => ?_),
    fun w => GeneralLinearGroup.mkOfDetNeZero (u (.inr w)) (det_uni (h _))), ?_⟩
  · rw [map_apply, h _ i j l, one_apply, one_apply]; split_ifs <;> simp
  · rintro (w | w)
    · exact Matrix.ext (r w)
    · rfl
def sub1 (𝕜 : Type) [Zero 𝕜] (n : ℕ) (c : 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := of fun i j => if (i : ℕ) = j + 1 then c else 0
theorem sub1_rev {𝕜 : Type} [Zero 𝕜] (c : 𝕜) (i j : Fin n) : sub1 𝕜 n c j.rev i.rev = sub1 𝕜 n c i j := by
  have := i.2; have := j.2
  simp only [sub1, of_apply, Fin.val_rev]
  exact if_congr (by omega) rfl rfl
variable (W W' n) in
def archimedeanGLMatrixData : QuasiSplitMatrixData (glL W W' n) (W ⊕ W') n where
  ρ := archimedeanMatrixComponent
  inj a h := Prod.ext (funext fun w => Matrix.ext fun i j => Complex.ofReal_injective (congrFun (congrFun (h (.inl w)) i) j))
    (funext fun w => h (.inr w))
  graph := graph
  cl := by
    have : (glL W W' n).r '' {g | ∀ w, Uni (archimedeanMatrixComponent w ((glL W W' n).r g))} = {a | ∀ w, Uni (archimedeanMatrixComponent w a)} :=
      Set.ext fun a => ⟨fun ⟨g, h, e⟩ => e ▸ h, fun h =>
        ⟨(fun w => GeneralLinearGroup.mkOfDetNeZero _ (det_uni (uni_l.1 (h (.inl w)))),
          fun w => GeneralLinearGroup.mkOfDetNeZero _ (det_uni (h (.inr w)))), h, rfl⟩⟩
    rw [this]
    simp only [Uni, ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((archimedeanMatrixComponent w).toLinearMap.continuous_of_finiteDimensional.matrix_elem i j) continuous_const
  star X _ := ⟨(fun w => (X.1 w)ᵀ, fun w => (X.2 w)ᴴ), trivial, by
    rintro (w | w)
    · ext i j; simp
    · rfl⟩
  up X _ := ⟨(fun w => of fun i j => if i < j then X.1 w i j else 0, fun w => of fun i j => if i < j then X.2 w i j else 0),
    trivial, by rintro (w | w) i j <;> by_cases h : i < j <;> simp [h]⟩
  H := ⟨(fun _ => diagonal fun i => -(i : ℝ), fun _ => diagonal fun i => ((-(i : ℝ) : ℝ) : ℂ)), trivial⟩
  d _ i := -(i : ℝ)
  anti _ i j h := by simpa using h
  ρH := by
    rintro (w | w)
    · ext i j; by_cases h : i = j <;> simp [h]
    · rfl
  Y := ⟨(fun _ => sub1 ℝ n (2 * Real.pi), fun _ => sub1 ℂ n (4 * Real.pi)), trivial⟩
  ρY := by rintro (w | w) i j <;> simp [sub1]
  τ := { toFun := fun a => (fun w => (a.1 w)ᵀ.submatrix Fin.rev Fin.rev, fun w => (a.2 w)ᵀ.submatrix Fin.rev Fin.rev)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }
  e _ _ := 1
  e0 _ _ := one_ne_zero
  sign_rev _ _ := rfl
  ρτ := by rintro (w | w) a i j <;> (rw [one_mul, div_one]; rfl)
  τg _ _ := trivial
  τG g := ⟨(fun w => starGL (g.1 w)⁻¹, fun w => starGL (g.2 w)⁻¹), rfl⟩
  τY := Prod.ext (funext fun _ => Matrix.ext fun i j => sub1_rev _ i j) (funext fun _ => Matrix.ext fun i j => sub1_rev _ i j)
  big g u s u' h := by
    have c : ∀ {x : Matrix (Fin n) (Fin n) ℂ}, Uni x → Uni (x.map conj) := fun h i j l => by
      rw [map_apply, h i j l, one_apply]; split_ifs <;> simp
    have k := fun w => let ⟨a, b, c', d⟩ := h (.inl w)
      bigCell_unipotent_unique₂ a c' (c a) (c c') b (t := (s (.inl w)).map conj) (fun i j l => by rw [map_apply, b i j l, map_zero]) (by
        rw [← Matrix.map_mul, ← Matrix.map_mul, ← d]; ext i j; simp) (by
        rw [← d]; exact ((GeneralLinearGroup.map (algebraMap ℝ ℂ) (g.1 w)).det_ne_zero))
    exact ⟨lift (fun w => (h w).1) fun w => (k w).1, lift (fun w => (h w).2.2.1) fun w => (k w).2⟩
theorem matrixData_unitriangular_iff {u : ArchimedeanGL₂ W W' n} : (archimedeanGLMatrixData W W' n).InUnipotentRadical u ↔ IsArchimedeanUnitriangular u :=
  ⟨fun h => ⟨fun w => uni_l.1 (h (.inl w)), fun w => h (.inr w)⟩, fun h => Sum.rec (fun w => uni_l.2 (h.1 w)) h.2⟩
theorem tr_sub (c : ℂ) (x : Matrix (Fin n) (Fin n) ℂ) : (sub1 ℂ n c * x).trace = c * supA x := by
  rw [trace_mul_comm, superdiagonalSum_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [sub1, mul_comm]
theorem chi_eq (u : ArchimedeanGL₂ W W' n) : (archimedeanGLMatrixData W W' n).χ u = genericUnipotentCharacter u := by
  have a : ∀ w, (archimedeanMatrixComponent (.inl w) (archimedeanGLMatrixData W W' n).Y.1 * archimedeanMatrixComponent (.inl w) ((glL W W' n).r u)).trace.re =
      2 * Real.pi * supA (u.1 w).val := fun w => by
    rw [show archimedeanMatrixComponent (.inl w) (archimedeanGLMatrixData W W' n).Y.1 = sub1 ℂ n ((2 * Real.pi : ℝ) : ℂ) from Matrix.ext fun i j => by
      rw [rho_l]; exact apply_ite Complex.ofReal _ _ _, tr_sub,
      show archimedeanMatrixComponent (.inl w) ((glL W W' n).r u) = (u.1 w).val.map Complex.ofRealHom from rfl, superdiagonalSum_map₂]
    simp
  have b : ∀ w, (archimedeanMatrixComponent (.inr w) (archimedeanGLMatrixData W W' n).Y.1 * archimedeanMatrixComponent (.inr w) ((glL W W' n).r u)).trace.re =
      2 * Real.pi * (2 * (supA (u.2 w).val).re) := fun w => by
    refine (congrArg Complex.re (tr_sub (4 * Real.pi) (u.2 w).val)).trans ?_
    simp; ring
  rw [QuasiSplitMatrixData.χ, QuasiSplitMatrixData.B, Fintype.sum_sum_type, genericUnipotentCharacter, Circle.coe_exp, mul_comm, mul_add, Finset.mul_sum, Finset.mul_sum]
  exact congrArg (fun x : ℝ => Complex.exp (x * Complex.I))
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => a w) (Finset.sum_congr rfl fun w _ => b w))
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
