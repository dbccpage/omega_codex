import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.KernelTraces
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
section nuc
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
def HasTr (T : E →L[ℂ] E) (c : ℂ) : Prop := ∃ u w : ℕ → E, Summable (fun i => ‖u i‖ ^ 2) ∧
  Summable (fun i => ‖w i‖ ^ 2) ∧ (∀ v, HasSum (fun i => ⟪w i, v⟫_ℂ • u i) (T v)) ∧ HasSum (fun i => ⟪w i, u i⟫_ℂ) c
end nuc
def finiteRankTrace₃ {V : Type} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V) : ℂ :=
  LinearMap.trace ℂ (LinearMap.range f) (f.restrict fun x _ => ⟨x, rfl⟩)
def TraceCalculus : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
  (∀ (T : E →L[ℂ] E) c c', HasTr T c → HasTr T c' → c = c') ∧
  (∀ (T T' : E →L[ℂ] E) c c' (a : ℂ), HasTr T c → HasTr T' c' → HasTr (a • T + T') (a * c + c')) ∧
  (∀ (T Q : E →L[ℂ] E) c, HasTr T c → ∃ c', HasTr (Q * T) c' ∧ HasTr (T * Q) c') ∧
  (∀ (T : E →L[ℂ] E) c, HasTr T c → IsCompactOperator T ∧ HasTr (star T) (conj c)) ∧
  (∀ T : E →L[ℂ] E, FiniteDimensional ℂ (LinearMap.range (T : E →ₗ[ℂ] E)) → HasTr T (finiteRankTrace₃ (T : E →ₗ[ℂ] E))) ∧
  (∀ (T : E →L[ℂ] E) c (Q : ℕ → E →L[ℂ] E) (Q' : E →L[ℂ] E) (t : ℕ → ℂ) t' (b : ℝ), HasTr T c → (∀ m, ‖Q m‖ ≤ b) →
    (∀ v, Tendsto (fun m => Q m v) atTop (𝓝 (Q' v))) → (∀ m, HasTr (Q m * T) (t m)) → HasTr (Q' * T) t' →
    Tendsto t atTop (𝓝 t')) ∧
  (∀ (T : E →L[ℂ] E) c, HasTr (star T * T) c → 0 ≤ c.re ∧ c.im = 0 ∧ (c = 0 → T = 0)) ∧
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (j : F →L[ℂ] E) (k : E →L[ℂ] F)
    (T : E →L[ℂ] E) c, HasTr T c → ∃ c', HasTr (k ∘L T ∘L j) c' ∧ HasTr (j ∘L k ∘L T) c'
section stf
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
abbrev LC (𝒩 : Set (Subgroup H)) (hD : IsFundamentalDomain Γ D μ) : UnitaryContinuousRep H := lTwoClosureRep (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD
def Op (π : UnitaryContinuousRep H) (μ : Measure H) (a : H → ℂ) : π.E →L[ℂ] π.E :=
  open Classical in if h : Integrable a μ then π.op μ h else 0
def IsSmoothingFunction (𝒩 : Set (Subgroup H)) (hD : IsFundamentalDomain Γ D μ) (a : H → ℂ) : Prop := Integrable a μ ∧
  ∀ v, ∃ f : C2S Γ μ D 𝒩, jH (cuspidalL2Space_closed_invariant hD) f = Op (LC 𝒩 hD) μ a v ∧ ∃ C, ∀ x, ‖f.1 x‖ ≤ C
def adj (a : H → ℂ) (x : H) : ℂ := conj (a x⁻¹)
def cv (μ : Measure H) (a κ : H → ℂ) (g : H) : ℂ := ∫ y, a y * κ (y⁻¹ * g) ∂μ
def AutomorphicKernel (Γ : Subgroup H) (φ : H → ℂ) (x y : H) : ℂ := ∑' δ : Γ, φ (x⁻¹ * δ * y)
structure Adm (𝒩 : Set (Subgroup H)) (hD : IsFundamentalDomain Γ D μ) (φ : H → ℂ) : Prop where
  cont : Continuous φ
  bd : UnitaryTraceComparison.Bd Γ φ
  fac : ∃ (r : ℕ) (a κ : Fin r → H → ℂ), (∀ j, IsSmoothingFunction 𝒩 hD (a j) ∧ IsSmoothingFunction 𝒩 hD (adj (κ j))) ∧
    φ =ᵐ[μ] fun g => ∑ j, cv μ (a j) (κ j) g
  cusp : ∀ x, (fun y => conj (AutomorphicKernel Γ φ x y)) ∈ C2 Γ 𝒩 μ D
structure Aut (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (μ : Measure H) (θ : H ≃ₜ* H) : Prop where
  meas : μ.map θ = μ
  lat : ∀ γ, θ γ ∈ Γ ↔ γ ∈ Γ
  cusp : ∀ f : H → ℂ, Continuous f → (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) → (Cuspidal Γ 𝒩 (f ∘ θ) ↔ Cuspidal Γ 𝒩 f)
structure IsCompositionOperator (𝒩 : Set (Subgroup H)) (hD : IsFundamentalDomain Γ D μ) (θ : H ≃ₜ* H)
    (I : (LC 𝒩 hD).E ≃ₗᵢ[ℂ] (LC 𝒩 hD).E) : Prop where
  fn : ∀ f f' : C2S Γ μ D 𝒩, f'.1 = f.1 ∘ θ → I (jH _ f) = jH _ f'
  int : ∀ g v, I ((LC 𝒩 hD).ρ (θ g) v) = (LC 𝒩 hD).ρ g (I v)
def CuspFn (𝒩 : Set (Subgroup H)) (φ : H → ℂ) : Prop :=
  ∀ U ∈ 𝒩, ∀ ν : Measure U, ν.IsHaarMeasure → ∀ x y, ∫ u, φ (x * u.1 * y) ∂ν = 0
end stf
def Lat (P : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (Γ : Subgroup H) [Countable Γ]
    (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (D : Set H),
    Set (Subgroup H) → IsFundamentalDomain Γ D μ → Prop) : Prop :=
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (Γ : Subgroup H) [Countable Γ]
    (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (D : Set H) (𝒩 : Set (Subgroup H))
    (hD : IsFundamentalDomain Γ D μ), μ D < ⊤ → (∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) → P H Γ μ D 𝒩 hD
def TwistedKernelTraceFormula : Prop := Lat fun H _ _ _ _ _ _ _ _ Γ _ μ _ _ D 𝒩 hD => ∀ θ : H ≃ₜ* H, Aut Γ 𝒩 μ θ →
  ∃ I, IsCompositionOperator 𝒩 hD θ I ∧ ∀ φ, Adm 𝒩 hD φ → Integrable φ μ ∧ (∃ C, ∀ x y, ‖AutomorphicKernel Γ φ x y‖ ≤ C) ∧
    HasTr ((I.toContinuousLinearEquiv : _ →L[ℂ] _) * Op (LC 𝒩 hD) μ φ) (∫ x in D, AutomorphicKernel Γ φ (θ x) x ∂μ)
def AdmissibleTestFunctions : Prop := Lat fun H _ _ _ _ _ _ _ _ Γ _ μ _ _ D 𝒩 hD =>
  (∀ φ : H → ℂ, Continuous φ → HasCompactSupport φ → UnitaryTraceComparison.Bd Γ φ ∧ ((∀ U ∈ 𝒩, IsClosed (U : Set H)) → CuspFn 𝒩 φ →
    ∀ x, (fun y => conj (AutomorphicKernel Γ φ x y)) ∈ C2 Γ 𝒩 μ D)) ∧
  (∀ a b : H → ℂ, Integrable a μ → Integrable b μ → Integrable (cv μ a b) μ ∧ Integrable (adj a) μ ∧
    ∀ π : UnitaryContinuousRep H, Op π μ (cv μ a b) = Op π μ a * Op π μ b ∧ Op π μ (adj a) = star (Op π μ a) ∧
      ∀ g, Op π μ (fun x => a (g⁻¹ * x)) = π.L g * Op π μ a ∧ Op π μ (fun x => a (x * g⁻¹)) = Op π μ a * π.L g) ∧
  (∀ a b : H → ℂ, IsSmoothingFunction 𝒩 hD a → Integrable b μ → IsSmoothingFunction 𝒩 hD (cv μ a b) ∧ ∀ g, IsSmoothingFunction 𝒩 hD fun x => a (g⁻¹ * x)) ∧
  (∀ a b : H → ℂ, ∀ c : ℂ, IsSmoothingFunction 𝒩 hD a → IsSmoothingFunction 𝒩 hD b → IsSmoothingFunction 𝒩 hD (c • a + b)) ∧
  (∀ a b : H → ℂ, Continuous a → HasCompactSupport a → Continuous b → HasCompactSupport b →
    (∀ f ∈ C2 Γ 𝒩 μ D, ∃ C, ∀ g, ‖∫ x, a x * f (g * x) ∂μ‖ ≤ C) → IsSmoothingFunction 𝒩 hD (cv μ a b)) ∧
  ((∃ Q, IsCompact Q ∧ D ⊆ Q) → ∀ a : H → ℂ, Continuous a → HasCompactSupport a → IsSmoothingFunction 𝒩 hD a) ∧
  ∀ a, IsSmoothingFunction 𝒩 hD a → IsCompactOperator (Op (LC 𝒩 hD) μ a)
section sep
variable {G : Type} [Group G] [TopologicalSpace G]
def Iso (X : URep G) (π : UnitaryContinuousRep G) : Submodule ℂ π.E :=
  (⨆ j : BoundedIntertwiners X π (MonoidHom.id G), LinearMap.range (j.1 : X.E →ₗ[ℂ] π.E)).topologicalClosure
def IsotypicProjection₂ (X : URep G) (π : UnitaryContinuousRep G) : π.E →L[ℂ] π.E :=
  haveI : CompleteSpace (Iso X π) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  (Iso X π).starProjection
def onM (X : URep G) (π : UnitaryContinuousRep G) (A : π.E →L[ℂ] π.E) (h : ∀ g, Commute A (π.L g)) :
    Module.End ℂ (BoundedIntertwiners X π (MonoidHom.id G)) where
  toFun j := ⟨A ∘L j.1, fun g u => by
    have := congrArg (fun T : π.E →L[ℂ] π.E => T (j.1 u)) (h g).eq
    simp only [ContinuousLinearMap.comp_apply, j.2 g u]; exact this⟩
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.comp_add _ _ _)
  map_smul' _ _ := Subtype.ext (ContinuousLinearMap.comp_smul _ _ _)
end sep
def IsotypicSeparation : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : URep G),
  (∀ (π : UnitaryContinuousRep G) (B : π.E →L[ℂ] π.E), (∀ g, Commute B (π.L g)) → Commute B (IsotypicProjection₂ X π)) ∧
  (∀ (π : UnitaryContinuousRep G) g, Commute (π.L g) (IsotypicProjection₂ X π)) ∧
  (∀ (π π' : UnitaryContinuousRep G) (T : π.E →L[ℂ] π.E) (T' : π'.E →L[ℂ] π'.E) (t : G → ℂ),
    (∀ g, HasTr (π.L g * T) (t g) ∧ HasTr (π'.L g * T') (t g)) →
    ∃ c, HasTr (IsotypicProjection₂ X π * T) c ∧ HasTr (IsotypicProjection₂ X π' * T') c) ∧
  (∀ (π : UnitaryContinuousRep G) (A R : π.E →L[ℂ] π.E) (hA : ∀ g, Commute A (π.L g)) (r : X.E →L[ℂ] X.E),
    (∀ j : BoundedIntertwiners X π (MonoidHom.id G), R ∘L j.1 = j.1 ∘L r) →
    (r ≠ 0 → IsCompactOperator (R * A) → A * A = A → FiniteDimensional ℂ (LinearMap.range (onM X π A hA))) ∧
    (FiniteDimensional ℂ (LinearMap.range (onM X π A hA)) → ∀ c, HasTr (IsotypicProjection₂ X π * (R * A)) c →
      (onM X π A hA = 0 → c = 0) ∧ (onM X π A hA ≠ 0 → (∃ t, HasTr r t)) ∧
      ∀ t, HasTr r t → c = t * finiteRankTrace₃ (onM X π A hA)))
end SimpleTraceFormula
end
end
section
open Module LinearMap
noncomputable section
namespace SimpleTraceFormula.Iw
variable {Λ V : Type} [AddCommGroup V] [Module ℂ V]
theorem eig [FiniteDimensional ℂ V] [Nontrivial V] (θ : Λ → End ℂ V) (h : ∀ a b, Commute (θ a) (θ b)) :
    ∃ (χ : Λ → ℂ) (y : V), y ≠ 0 ∧ ∀ a, θ a y = χ a • y := by
  obtain ⟨A, ⟨a1, a2⟩, a3⟩ := (wellFounded_lt (α := Submodule ℂ V)).has_min {A | A ≠ ⊥ ∧ ∀ a, ∀ x ∈ A, θ a x ∈ A}
    ⟨⊤, top_ne_bot, fun _ _ _ => trivial⟩
  have := Submodule.nontrivial_iff_ne_bot.2 a1
  have : ∀ a, ∃ c, ∀ x ∈ A, θ a x = c • x := fun a => by
    obtain ⟨c, hc⟩ := End.exists_eigenvalue ((θ a).restrict (a2 a))
    obtain ⟨y, y1, y0⟩ := hc.exists_hasEigenvector
    have e : A ⊓ (θ a).eigenspace c = A := inf_le_left.eq_or_lt.resolve_right (a3 _ ⟨(Submodule.ne_bot_iff _).2
      ⟨y.1, ⟨y.2, End.mem_eigenspace_iff.2 (congrArg Subtype.val (End.mem_eigenspace_iff.1 y1))⟩, fun e => y0 (Subtype.ext e)⟩,
      fun b x hx => ⟨a2 b x hx.1, End.mem_eigenspace_iff.2 (by
        rw [← End.mul_apply, (h a b).eq, End.mul_apply, End.mem_eigenspace_iff.1 hx.2, map_smul])⟩⟩)
    exact ⟨c, fun x hx => End.mem_eigenspace_iff.1 (e.ge hx).2⟩
  choose χ hχ using this
  obtain ⟨y, y1, y0⟩ := (Submodule.ne_bot_iff _).1 a1
  exact ⟨χ, y, y0, fun a => hχ a y y1⟩
theorem tr_res [FiniteDimensional ℂ V] (T : End ℂ V) (W : Submodule ℂ V) (h : ∀ x, T x ∈ W) :
    trace ℂ V T = trace ℂ W (T.restrict fun x _ => h x) := trace_comp_comm' (T.codRestrict W h) W.subtype
theorem ftr_eq_trace_restrict (T : End ℂ V) (W : Submodule ℂ V) [FiniteDimensional ℂ W] (h : ∀ x, T x ∈ W) :
    finiteRankTrace₃ T = trace ℂ W (T.restrict fun x _ => h x) := by
  have l : range T ≤ W := by rintro _ ⟨x, rfl⟩; exact h x
  have := Submodule.finiteDimensional_of_le l
  exact trace_comp_comm' (Submodule.inclusion l) (T.rangeRestrict ∘ₗ W.subtype)
theorem mult (N : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (θ : Λ → End ℂ V),
    (∀ a b, Commute (θ a) (θ b)) → finrank ℂ V = N → ∃ M : Multiset (Λ → ℂ), M.card = N ∧
    (∀ a, trace ℂ V (θ a) = (M.map (· a)).sum) ∧ ∀ χ ∈ M, ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ a y, l (θ a y) = χ a * l y := by
  induction N with
  | zero =>
    intro V _ _ _ θ _ e
    have := finrank_zero_iff.1 e
    exact ⟨0, rfl, fun a => by simp [Subsingleton.elim (θ a) 0], by simp⟩
  | succ N ih =>
    intro V _ _ _ θ h e
    have := nontrivial_of_finrank_eq_succ e
    obtain ⟨χ, l, l0, hl⟩ := eig (V := Dual ℂ V) (fun a => (θ a).dualMap) fun a b => by
      show (θ a).dualMap ∘ₗ (θ b).dualMap = (θ b).dualMap ∘ₗ (θ a).dualMap
      rw [dualMap_comp_dualMap, dualMap_comp_dualMap]; exact congrArg _ (h b a).eq
    replace hl : ∀ a y, l (θ a y) = χ a * l y := fun a y => LinearMap.congr_fun (hl a) y
    have k : ∀ a, ∀ x ∈ ker l, θ a x ∈ ker l := fun a x hx => by simp_all
    have k' : ∀ a x, (θ a - χ a • 1) x ∈ ker l := fun a x => by simp [hl]
    have d : finrank ℂ (ker l) = N := by have := Dual.finrank_ker_add_one_of_ne_zero l0; omega
    obtain ⟨M, m1, m2, m3⟩ := ih (ker l) (fun a => (θ a).restrict (k a)) (fun a b =>
      LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h a b).eq x.1)) d
    refine ⟨χ ::ₘ M, by simp [m1], fun a => ?_, fun ψ hψ => ?_⟩
    · have := tr_res _ _ (k' a)
      rw [show (θ a - χ a • 1).restrict (fun x _ => k' a x) = (θ a).restrict (k a) - χ a • 1 from rfl] at this
      simp only [map_sub, map_smul, trace_one, e, d, m2, smul_eq_mul] at this
      rw [Multiset.map_cons, Multiset.sum_cons]; push_cast at this; linear_combination this
    by_cases c : ψ = χ
    · exact ⟨l, l0, c ▸ hl⟩
    obtain ⟨l', a1, a2⟩ := m3 ψ ((Multiset.mem_cons.1 hψ).resolve_left c)
    obtain ⟨a, c⟩ := Function.ne_iff.1 c
    refine ⟨l' ∘ₗ codRestrict _ _ (k' a), fun z => a1 (LinearMap.ext fun x => ?_), fun b y => ?_⟩
    · have : l' ((θ a).restrict (k a) x - χ a • x) = 0 := LinearMap.congr_fun z x.1
      rw [map_sub, a2, map_smul, smul_eq_mul, ← sub_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 c)
    · refine Eq.trans (congrArg l' (Subtype.ext ?_)) (a2 b _)
      have := LinearMap.congr_fun (h a b).eq y
      simp_all
end SimpleTraceFormula.Iw
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SimpleTraceFormulaKernel
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N UnitaryTraceComparison.Tr
section abs
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem ext_sum {ι M : Type} [AddCommMonoid M] [TopologicalSpace M] {e : ι → ℕ} (he : Function.Injective e)
    {F : ℕ → M} {f : ι → M} {c : M} (h0 : ∀ n ∉ Set.range e, F n = 0) (h1 : ∀ i, F (e i) = f i) (h : HasSum f c) :
    HasSum F c := (he.hasSum_iff h0).1 (by rwa [show F ∘ e = f from funext h1])
theorem hasTr_of {ι : Type} [Countable ι] {T : E →L[ℂ] E} {c : ℂ} (u w : ι → E) (hu : Summable fun i => ‖u i‖ ^ 2)
    (hw : Summable fun i => ‖w i‖ ^ 2) (h : ∀ v, HasSum (fun i => ⟪w i, v⟫_ℂ • u i) (T v))
    (hc : HasSum (fun i => ⟪w i, u i⟫_ℂ) c) : HasTr T c := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have z : ∀ f : ι → E, ∀ n ∉ Set.range e, Function.extend e f 0 n = 0 := fun f n hn =>
    Function.extend_apply' _ _ _ hn
  refine ⟨Function.extend e u 0, Function.extend e w 0, (ext_sum he ?_ ?_ hu.hasSum).summable,
    (ext_sum he ?_ ?_ hw.hasSum).summable, fun v => ext_sum he ?_ ?_ (h v), ext_sum he ?_ ?_ hc⟩
  all_goals first | (intro n hn; simp [z _ n hn]) | (intro i; simp only [he.extend_apply])
theorem abs_tr [SecondCountableTopology E] {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {u w : X → E} (hu : IsBoundedMeasurable ν u) (hw : IsBoundedMeasurable ν w) {S S' : E →L[ℂ] E}
    (h1 : ∀ v, ⟪S v, S v⟫_ℂ = ∫ z, ⟪v, w z⟫_ℂ * ⟪w z, v⟫_ℂ ∂ν)
    (h2 : ∀ v, ⟪S' v, S' v⟫_ℂ = ∫ z, ⟪v, u z⟫_ℂ * ⟪u z, v⟫_ℂ ∂ν)
    (h3 : ∀ v, ⟪S' v, S v⟫_ℂ = ∫ z, ⟪v, u z⟫_ℂ * ⟪w z, v⟫_ℂ ∂ν) :
    HasTr (S * star S') (∫ z, ⟪w z, u z⟫_ℂ ∂ν) := by
  obtain ⟨ι, _, ⟨b⟩⟩ := ex_basis (E := E)
  refine hasTr_of (fun i => S (b i)) (fun i => S' (b i)) ?_ ?_ (fun v => ?_) (by simpa only [h3] using hasSum_integral_inner_mul_inner b hu hw)
  · have := (Complex.hasSum_re (hasSum_integral_inner_mul_inner b hw hw)).summable
    simpa only [← h1, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex] using this
  · have := (Complex.hasSum_re (hasSum_integral_inner_mul_inner b hu hu)).summable
    simpa only [← h2, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex] using this
  · have := S.hasSum (b.hasSum_repr (star S' v))
    simpa only [b.repr_apply_apply, map_smul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.mul_apply] using this
theorem hasTr_sum (N : TraceCalculus) {ι : Type} (s : Finset ι) (T : ι → E →L[ℂ] E) (c : ι → ℂ) (h : ∀ i, HasTr (T i) (c i)) :
    HasTr (∑ i ∈ s, T i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp [summable_zero], by simp [summable_zero], by simp [hasSum_zero], by simp [hasSum_zero]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simpa using (N E).2.1 _ _ _ _ 1 (h i) ih
end abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {a b : H → ℂ}
theorem Op_eq (π : UnitaryContinuousRep H) (h : Integrable a μ) (v) : Op π μ a v = ∫ x, a x • π.ρ x v ∂μ := by
  rw [Op, dif_pos h]; rfl
theorem Op_ae (π : UnitaryContinuousRep H) (h : a =ᵐ[μ] b) : Op π μ a = Op π μ b := by
  by_cases ha : Integrable a μ
  · ext v
    rw [Op_eq π ha, Op_eq π (ha.congr h)]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx])
  · rw [Op, Op, dif_neg ha, dif_neg fun hb => ha (hb.congr h.symm)]
theorem Op_lin (π : UnitaryContinuousRep H) (ha : Integrable a μ) (hb : Integrable b μ) (c : ℂ) :
    Op π μ (c • a + b) = c • Op π μ a + Op π μ b := by
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  rw [Op_eq π ((ha.smul c).add hb), Op_eq π ha, Op_eq π hb, ← integral_smul]
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_eq_mul, mul_smul]
  exact integral_add ((π.op_int ha v).smul c) (π.op_int hb v)
theorem Op_sum (π : UnitaryContinuousRep H) {ι : Type} (s : Finset ι) {a : ι → H → ℂ} (ha : ∀ i, Integrable (a i) μ) :
    Op π μ (fun g => ∑ i ∈ s, a i g) = ∑ i ∈ s, Op π μ (a i) := by
  ext v
  rw [Op_eq π (integrable_finsetSum _ fun i _ => ha i), ContinuousLinearMap.sum_apply]
  simp only [Op_eq π (ha _), Finset.sum_smul]
  exact integral_finsetSum _ fun i _ => π.op_int (ha i) v
theorem integrable_convolution_integrand_prod (ha : Integrable a μ) (hb : Integrable b μ) :
    Integrable (fun p : H × H => a p.1 * b (p.1⁻¹ * p.2)) (μ.prod μ) :=
  (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable (ha.mul_prod hb)
theorem integrable_groupConvolution (ha : Integrable a μ) (hb : Integrable b μ) : Integrable (cv μ a b) μ :=
  (integrable_convolution_integrand_prod ha hb).integral_prod_right
theorem adj_int (ha : Integrable a μ) : Integrable (adj a) μ :=
  have : μ.IsInvInvariant := haar_inv_of_right μ
  (Complex.conjCLE.toContinuousLinearMap.integrable_comp ha).comp_inv
theorem adj_adj (a : H → ℂ) : adj (adj a) = a := funext fun x => by simp [adj]
theorem Op_left (π : UnitaryContinuousRep H) (ha : Integrable a μ) (g) : Op π μ (fun x => a (g⁻¹ * x)) = π.L g * Op π μ a := by
  ext v
  rw [ContinuousLinearMap.mul_apply, Op_eq π (ha.comp_mul_left _), Op_eq π ha,
    ← (π.L g).integral_comp_comm (π.op_int ha v), ← integral_mul_left_eq_self _ g]
  simp only [inv_mul_cancel_left, map_smul, π.L_apply, π.mul]
theorem Op_right (π : UnitaryContinuousRep H) (ha : Integrable a μ) (g) : Op π μ (fun x => a (x * g⁻¹)) = Op π μ a * π.L g := by
  ext v
  rw [ContinuousLinearMap.mul_apply, Op_eq π (ha.comp_mul_right _), Op_eq π ha, ← integral_mul_right_eq_self _ g]
  simp only [mul_inv_cancel_right, π.L_apply, π.mul]
theorem integratedOperator_convolution (π : UnitaryContinuousRep H) (ha : Integrable a μ) (hb : Integrable b μ) :
    Op π μ (cv μ a b) = Op π μ a * Op π μ b := by
  ext v
  have hp := integrable_convolution_integrand_prod ha hb
  have : Integrable (fun p : H × H => (a p.1 * b (p.1⁻¹ * p.2)) • π.ρ p.2 v) (μ.prod μ) :=
    (hp.norm.mul_const ‖v‖).mono' (hp.1.smul ((π.cont v).comp continuous_snd).aestronglyMeasurable)
      (.of_forall fun x => by rw [norm_smul, LinearIsometryEquiv.norm_map])
  rw [ContinuousLinearMap.mul_apply, Op_eq π (integrable_groupConvolution ha hb), Op_eq π ha]
  simp only [cv, ← integral_smul_const]
  rw [← integral_integral_swap (f := fun y g => (a y * b (y⁻¹ * g)) • π.ρ g v) this]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have := DFunLike.congr_fun (Op_left π hb y) v
  rw [Op_eq π (hb.comp_mul_left _)] at this
  simp only [mul_smul, integral_smul, this]; rfl
theorem Op_adj (π : UnitaryContinuousRep H) (ha : Integrable a μ) : Op π μ (adj a) = star (Op π μ a) := by
  have : μ.IsInvInvariant := haar_inv_of_right μ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [Op_eq π ha, Op_eq π (adj_int ha), ← inner_conj_symm, ← integral_inner (π.op_int ha y),
    ← integral_inner (π.op_int (adj_int ha) x), ← integral_conj, ← integral_inv_eq_self]
  simp only [inner_smul_right, adj, map_mul, inner_conj_symm, inv_inv, Complex.conj_conj, π.adj]
end SimpleTraceFormula.SimpleTraceFormulaKernel
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal BoundedContinuousFunction Pointwise
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace SimpleTraceFormula.SimpleTraceFormulaKernel
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N UnitaryTraceComparison.Tr
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} (hD : IsFundamentalDomain Γ D μ)
include hD in
theorem ae_inv {P : H → Prop} (i : ∀ γ ∈ Γ, ∀ x, P x → P (γ * x)) (h : ∀ᵐ x ∂μ.restrict D, P x) : ∀ᵐ x ∂μ, P x := by
  refine hD.measure_zero_of_invariant {x | ¬ P x} (fun g => Set.ext fun x => ?_)
    (le_zero_iff.1 ((Measure.le_restrict_apply _ _).trans (le_of_eq h)))
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  refine not_congr ⟨fun h => ?_, i _ (inv_mem g.2) x⟩
  have := i _ g.2 _ h
  rwa [show g.1 * (g⁻¹ • x) = x from mul_inv_cancel_left g.1 x] at this
include hD in
theorem eq_of_ae {f g : H → ℂ} (cf : Continuous f) (cg : Continuous g) (i : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x)
    (i' : ∀ γ ∈ Γ, ∀ x, g (γ * x) = g x) (h : f =ᵐ[μ.restrict D] g) : f = g :=
  (cf.ae_eq_iff_eq μ cg).1 (ae_inv hD (fun γ hγ x e => by rw [i γ hγ, i' γ hγ, e]) h)
def Rep (S : (LC 𝒩 hD).E →L[ℂ] (LC 𝒩 hD).E) (w : H → (LC 𝒩 hD).E) : Prop :=
  (∀ v, ∃ h : (fun x => ⟪w x, v⟫_ℂ) ∈ C2S Γ μ D 𝒩, jH (cuspidalL2Space_closed_invariant hD) ⟨_, h⟩ = S v) ∧ ∃ C, ∀ x, ‖w x‖ ≤ C
theorem ex_rep (hf : μ D < ⊤) {S : (LC 𝒩 hD).E →L[ℂ] (LC 𝒩 hD).E}
    (h : ∀ v, ∃ f : C2S Γ μ D 𝒩, jH (cuspidalL2Space_closed_invariant hD) f = S v ∧ ∃ C, ∀ x, ‖f.1 x‖ ≤ C) : ∃ w, Rep hD S w := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  choose f hf C hC using h
  have inj := hilbertEmbedding_injective (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD
  let Φ : (LC 𝒩 hD).E →ₗ[ℂ] (H →ᵇ ℂ) :=
    { toFun := fun v => .ofNormedAddCommGroup (f v).1 (f v).2.1 (C v) (hC v)
      map_add' := fun v v' => by
        have : f (v + v') = f v + f v' := inj (by rw [map_add, hf, hf, hf, map_add])
        ext x; exact congrFun (congrArg Subtype.val this) x
      map_smul' := fun c v => by
        have : f (c • v) = c • f v := inj (by rw [map_smul, hf, hf, map_smul])
        ext x; exact congrFun (congrArg Subtype.val this) x }
  let L := BoundedContinuousFunction.toLp (E := ℂ) 2 (μ.restrict D) ℂ
  have e : ∀ v, L (Φ v) = (S v).1 := fun v => Lp.ext ((BoundedContinuousFunction.coeFn_toLp _ _ _ _).trans
    (by rw [← hf]; exact (jH_ae_eq_restrict _ (f v)).symm))
  let Ψ := ContinuousLinearMap.ofSeqClosedGraph (g := Φ) fun u x y hu hy => by
    have h1 : Tendsto (fun n => L (Φ (u n))) atTop (𝓝 (L y)) := (L.continuous.tendsto y).comp hy
    have h2 : Tendsto (fun n => (S (u n)).1) atTop (𝓝 (S x).1) :=
      ((continuous_subtype_val.comp S.continuous).tendsto x).comp hu
    simp only [e] at h1
    have h3 : L y = L (Φ x) := (tendsto_nhds_unique h1 h2).trans (e x).symm
    have pt : ∀ z, Tendsto (fun n => (f (u n)).1 z) atTop (𝓝 (y z)) := fun z =>
      ((BoundedContinuousFunction.evalCLM ℂ z).continuous.tendsto y).comp hy
    refine DFunLike.coe_injective (eq_of_ae hD y.continuous (Φ x).continuous (fun γ hγ z =>
      tendsto_nhds_unique (pt _) (by simpa only [(f _).2.2.1 γ hγ] using pt z)) (f x).2.2.1 ?_)
    exact (BoundedContinuousFunction.coeFn_toLp 2 _ ℂ y).symm.trans
      (h3 ▸ BoundedContinuousFunction.coeFn_toLp 2 _ ℂ (Φ x))
  refine ⟨fun x => (InnerProductSpace.toDual ℂ _).symm (BoundedContinuousFunction.evalCLM ℂ x ∘L Ψ), fun v => ?_,
    ‖Ψ‖, fun x => ?_⟩
  · simp only [InnerProductSpace.toDual_symm_apply]
    exact ⟨(f v).2, hf v⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
      ((Ψ v).norm_coe_le_norm x).trans (Ψ.le_opNorm v)
theorem sep (hf : μ D < ⊤) : SecondCountableTopology (LC 𝒩 hD).E :=
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  inferInstanceAs (SecondCountableTopology (LinearMap.range (closedInvariantToLp (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD))).topologicalClosure)
theorem isCompactOperator_op_of_smo (hf : μ D < ⊤) {a} (h : IsSmoothingFunction 𝒩 hD a) : IsCompactOperator (Op (LC 𝒩 hD) μ a) := by
  obtain ⟨w, hw, C, hC⟩ := ex_rep hD hf h.2
  obtain ⟨M, hM⟩ := hs_bd (cuspidalL2Space_closed_invariant hD) hf (Op (LC 𝒩 hD) μ a) (fun g => innerSL ℂ (w g))
    (fun v => (hw v).imp fun _ h => h.symm) fun v => ⟨C * ‖v‖, fun g =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC g) (norm_nonneg _))⟩
  exact hs_compact _ hM
theorem smo_cv_of_bounded {a b : H → ℂ} (ca : Continuous a) (sa : HasCompactSupport a) (cb : Continuous b)
    (sb : HasCompactSupport b) (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite)
    (h : ∀ f ∈ C2 Γ 𝒩 μ D, ∃ C, ∀ g, ‖∫ x, a x * f (g * x) ∂μ‖ ≤ C) : IsSmoothingFunction 𝒩 hD (cv μ a b) := by
  have ia := ca.integrable_of_hasCompactSupport (μ := μ) sa
  have ib := cb.integrable_of_hasCompactSupport (μ := μ) sb
  refine ⟨integrable_groupConvolution ia ib, fun v => ?_⟩
  obtain ⟨m, e⟩ := ev_mem (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD hΓ cb sb v
  obtain ⟨m', e'⟩ := integral_smul_rep_jH_eq_jH_conv (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD μ continuous_id ca sa ⟨_, m⟩
  refine ⟨⟨_, m'⟩, ?_, h _ m⟩
  rw [integratedOperator_convolution _ ia ib, ContinuousLinearMap.mul_apply, Op_eq _ ia, Op_eq _ ib, ← e', e]; rfl
theorem smo_of_subset_compact {a : H → ℂ} (ca : Continuous a) (sa : HasCompactSupport a)
    (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {Q} (hQ : IsCompact Q) (hDQ : D ⊆ Q) : IsSmoothingFunction 𝒩 hD a := by
  have ia := ca.integrable_of_hasCompactSupport (μ := μ) sa
  refine ⟨ia, fun v => ?_⟩
  obtain ⟨m, e⟩ := ev_mem (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD hΓ ca sa v
  refine ⟨⟨_, m⟩, by rw [e, Op_eq _ ia]; rfl, ?_⟩
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn m.1.continuousOn
  have := ae_inv hD (P := fun g => ‖ev (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) ca sa g v‖ ≤ C)
    (fun γ hγ x h => (congrArg norm (m.2.1 γ hγ x)).trans_le h)
    ((ae_restrict_mem₀ hD.nullMeasurableSet).mono fun x hx => hC x (hDQ hx))
  exact ⟨C, fun x => (isClosed_le m.1.norm continuous_const).closure_subset_iff.2 subset_rfl
    (μ.dense_of_ae this x)⟩
theorem sum_coset {G : Type} [Group G] (S : Subgroup G) {c : G → ℂ} (hc : Summable c)
    (h : ∀ g, ∑' s : S, c (g * s) = 0) : ∑' g, c g = 0 := by
  let e : (G ⧸ S) × S ≃ G := .ofBijective (fun p => p.1.out * p.2) ⟨fun p q e => by
      have : p.1 = q.1 := by simpa using congrArg (QuotientGroup.mk (s := S)) e
      exact Prod.ext this (Subtype.ext (mul_left_cancel (e.trans (by rw [this])))), fun g => by
      obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul S g
      exact ⟨(g, s⁻¹), by simp [hs]⟩⟩
  rw [← e.tsum_eq]
  exact (e.summable_iff.2 hc).tsum_prod.trans ((tsum_congr fun q : G ⧸ S => h q.out).trans tsum_zero)
section cc
variable (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {φ : H → ℂ} (c : Continuous φ) (s : HasCompactSupport φ)
include hΓ s
theorem exists_finset_vanishing_of_isCompact {Q Q' : Set H} (hQ : IsCompact Q) (hQ' : IsCompact Q') :
    ∃ F : Finset Γ, ∀ x ∈ Q, ∀ y ∈ Q', ∀ δ ∉ F, φ (x * δ * y) = 0 := by
  have := (hΓ _ ((hQ.inv.mul s).mul hQ'.inv)).preimage (Subtype.val_injective (p := (· ∈ Γ))).injOn
  refine ⟨this.toFinset, fun x hx y hy δ hδ => not_not.1 fun e => hδ ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨⟨_, ⟨_, Set.inv_mem_inv.2 hx, _, subset_tsupport _ e, rfl⟩, _, Set.inv_mem_inv.2 hy, by simp [mul_assoc]⟩, δ.2⟩
include c
theorem bd_cc : UnitaryTraceComparison.Bd Γ φ := fun Q hQ => by
  obtain ⟨M, hM⟩ := c.bounded_above_of_compact_support s
  obtain ⟨F, hF⟩ := exists_finset_vanishing_of_isCompact hΓ s hQ hQ
  refine ⟨F.card • M, fun x hx y hy => ?_⟩
  have z : ∀ δ ∉ F, ‖φ (x * δ * y)‖ = 0 := fun δ hδ => norm_eq_zero.2 (hF x hx y hy δ hδ)
  refine ⟨summable_of_ne_finset_zero z, ?_⟩
  rw [tsum_eq_sum z]
  exact Finset.sum_le_card_nsmul _ _ _ fun _ _ => hM _
theorem continuous_Kr (x) : Continuous (AutomorphicKernel Γ φ x) := continuous_iff_continuousAt.2 fun y => by
  obtain ⟨K, hK, hy⟩ := exists_compact_mem_nhds y
  obtain ⟨F, hF⟩ := exists_finset_vanishing_of_isCompact hΓ s (isCompact_singleton (x := x⁻¹)) hK
  refine ContinuousAt.congr (f := fun y => ∑ δ ∈ F, φ (x⁻¹ * δ * y)) (by fun_prop) ?_
  filter_upwards [hy] with z hz
  exact (tsum_eq_sum (hF _ rfl z hz)).symm
theorem exists_norm_Kr_le (x) : ∃ C, ∀ y, ‖AutomorphicKernel Γ φ x y‖ ≤ C := by
  obtain ⟨M, hM⟩ := c.bounded_above_of_compact_support s
  obtain ⟨N, -, hN⟩ := count hΓ ((isCompact_singleton (x := x)).mul s)
  refine ⟨N * M, fun y => ?_⟩
  rw [AutomorphicKernel, tsum_eq_sum (s := (hN y).1.toFinset) fun δ hδ => not_not.1 fun e => hδ (by
    rw [Set.Finite.mem_toFinset]; exact ⟨x, rfl, _, subset_tsupport _ e, by simp [mul_assoc]⟩)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun _ _ => hM _).trans ?_)
  rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ (hN y).1]
  exact mul_le_mul_of_nonneg_right (hN y).2 ((norm_nonneg _).trans (hM 1))
theorem cuspidal_Kr (hc : ∀ U ∈ 𝒩, IsClosed (U : Set H)) (h : CuspFn 𝒩 φ) (x) : Cuspidal Γ 𝒩 (AutomorphicKernel Γ φ x) := by
  intro U hU ν E q g
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  have := q.1
  obtain ⟨F, hF⟩ := exists_finset_vanishing_of_isCompact hΓ s (isCompact_singleton (x := x⁻¹))
    (hK.image (continuous_subtype_val.mul (continuous_const (y := g))))
  have hE := ae_restrict_mem₀ q.2.1.nullMeasurableSet
  have z : ∀ δ ∉ F, ∫ u in E, φ (x⁻¹ * δ * (u.1 * g)) ∂ν = 0 := fun δ hδ =>
    integral_eq_zero_of_ae (hE.mono fun u hu => hF _ rfl _ ⟨u, hEK hu, rfl⟩ δ hδ)
  rw [integral_congr_ae (f := fun u : U => AutomorphicKernel Γ φ x (u.1 * g)) (g := fun u => ∑ δ ∈ F, φ (x⁻¹ * δ * (u.1 * g)))
    (hE.mono fun u hu => tsum_eq_sum (hF _ rfl _ ⟨u, hEK hu, rfl⟩)),
    integral_finsetSum _ fun (δ : Γ) _ => q_int q (φ := fun t => φ (x⁻¹ * δ * t)) (c.comp (continuous_const_mul _)) g, 
    ← tsum_eq_sum (L := .unconditional _) z]
  refine sum_coset (U.subgroupOf Γ) (summable_of_ne_finset_zero z) fun δ => ?_
  have : Countable (Γ.subgroupOf U) := (Function.Injective.countable
    (f := fun t : Γ.subgroupOf U => (⟨t.1.1, t.2⟩ : Γ)) fun a b e =>
      Subtype.ext (Subtype.ext (congrArg (fun t : Γ => t.1) e)))
  let e : Γ.subgroupOf U ≃ U.subgroupOf Γ := ⟨fun t => ⟨⟨t.1.1, t.2⟩, t.1.2⟩, fun t => ⟨⟨t.1.1, t.2⟩, t.1.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  have cs : HasCompactSupport fun u : U => φ (x⁻¹ * δ * u.1 * g) :=
    (s.comp_homeomorph ((Homeomorph.mulLeft (x⁻¹ * δ)).trans (Homeomorph.mulRight g))).comp_isClosedEmbedding
      (hc U hU).isClosedEmbedding_subtypeVal
  rw [← h U hU ν q.1 (x⁻¹ * δ) g, q.2.1.integral_eq_tsum'' _
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) cs), ← e.tsum_eq]
  refine tsum_congr fun t => integral_congr_ae (.of_forall fun u => congrArg φ ?_)
  show x⁻¹ * (δ.1 * t.1.1) * (u.1 * g) = x⁻¹ * δ * (t.1.1 * u.1) * g
  simp only [mul_assoc]
end cc
end SimpleTraceFormula.SimpleTraceFormulaKernel
namespace SimpleTraceFormula
open SimpleTraceFormulaKernel LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
theorem adm : AdmissibleTestFunctions := by
  intro H _ _ _ _ _ _ _ _ Γ _ μ _ _ D 𝒩 hD hf hΓ
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  refine ⟨fun φ c s => ⟨bd_cc hΓ c s, fun hc h x => ?_⟩, fun a b ha hb => ⟨integrable_groupConvolution ha hb, adj_int ha, fun π =>
    ⟨integratedOperator_convolution π ha hb, Op_adj π ha, fun g => ⟨Op_left π ha g, Op_right π ha g⟩⟩⟩, fun a b ha hb =>
    ⟨⟨integrable_groupConvolution ha.1 hb, fun v => by rw [integratedOperator_convolution _ ha.1 hb]; exact ha.2 _⟩, fun g => ⟨ha.1.comp_mul_left _, fun v => ?_⟩⟩,
    fun a b c ha hb => ⟨(ha.1.smul c).add hb.1, fun v => ?_⟩, fun a b ca sa cb sb h => smo_cv_of_bounded hD ca sa cb sb hΓ h,
    fun ⟨Q, hQ, e⟩ a ca sa => smo_of_subset_compact hD ca sa hΓ hQ e, fun a => isCompactOperator_op_of_smo hD hf⟩
  · have ct := Complex.continuous_conj.comp (continuous_Kr hΓ c s x)
    obtain ⟨C, hC⟩ := exists_norm_Kr_le hΓ c s x
    refine ⟨ct, fun γ hγ y => congrArg _ (UnitaryTraceComparison.Tr.K_r φ hγ x y), .of_bound ct.aestronglyMeasurable C
      (.of_forall fun y => by rw [Complex.norm_conj]; exact hC y), fun U hU ν E q g => ?_⟩
    rw [integral_conj, cuspidal_Kr hΓ c s hc h x U hU ν E q g, map_zero]
  · obtain ⟨f, e, C, hC⟩ := ha.2 v
    refine ⟨rtL (cuspidalL2Space_closed_invariant hD) g f, ?_, C, fun x => hC _⟩
    rw [Op_left _ ha.1, ContinuousLinearMap.mul_apply, ← e]
    exact (π0_j _ hD g f).symm
  · obtain ⟨f, e, C, hC⟩ := ha.2 v
    obtain ⟨f', e', C', hC'⟩ := hb.2 v
    refine ⟨c • f + f', by rw [Op_lin _ ha.1 hb.1, map_add, map_smul, e, e']; rfl, ‖c‖ * C + C', fun x => ?_⟩
    exact (norm_add_le _ _).trans (add_le_add ((norm_smul_le c (f.1 x)).trans (by gcongr; exact hC x)) (hC' x))
end SimpleTraceFormula
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal BoundedContinuousFunction Pointwise
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace SimpleTraceFormula.SimpleTraceFormulaKernel
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N UnitaryTraceComparison.Tr
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} (hD : IsFundamentalDomain Γ D μ)
section θ
variable {θ : H ≃ₜ* H} (A : Aut Γ 𝒩 μ θ)
include A
theorem mpθ : MeasurePreserving θ μ μ := ⟨θ.continuous.measurable, A.meas⟩
theorem lat' {γ} (h : γ ∈ Γ) : θ.symm γ ∈ Γ := (A.lat _).1 (by simpa using h)
include hD
theorem fdθ : IsFundamentalDomain Γ (θ ⁻¹' D) μ :=
  hD.preimage_of_equiv (mpθ A).quasiMeasurePreserving (e := fun γ => ⟨θ.symm γ, lat' A γ.2⟩)
    ⟨fun a b e => Subtype.ext (θ.symm.injective (congrArg Subtype.val e)), fun γ =>
      ⟨⟨θ γ, (A.lat _).2 γ.2⟩, Subtype.ext (θ.symm_apply_apply _)⟩⟩ fun g x => by
      show θ (θ.symm g * x) = g * θ x
      rw [map_mul, θ.apply_symm_apply]
theorem eLθ {f : H → ℂ} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) :
    eLpNorm (f ∘ θ) 2 (μ.restrict D) = eLpNorm f 2 (μ.restrict D) := by
  have hm : AEStronglyMeasurable (f ∘ θ) (μ.restrict D) ↔ AEStronglyMeasurable f (μ.restrict D) :=
    (hD.aestronglyMeasurable_on_iff (fdθ hD A) (f := f ∘ θ)
      fun g x => by show f (θ (g.1 * x)) = _; rw [map_mul, hf _ ((A.lat _).2 g.2)]; rfl).trans
      (((mpθ A).restrict_preimage_emb θ.toHomeomorph.measurableEmbedding
        D).aestronglyMeasurable_comp_iff θ.toHomeomorph.measurableEmbedding (g := f))
  by_cases h0 : AEStronglyMeasurable f (μ.restrict D); swap
  · rw [eLpNorm_of_not_aestronglyMeasurable h0, eLpNorm_of_not_aestronglyMeasurable (mt hm.1 h0)]
  rw [WhittakerL2Bounds.eL2 _ (hm.2 h0), WhittakerL2Bounds.eL2 _ h0, hD.setLIntegral_eq (fdθ hD A) (fun x => ‖(f ∘ θ) x‖ₑ ^ 2)
    fun g x => by show ‖f (θ (g.1 * x))‖ₑ ^ 2 = _; rw [map_mul, hf _ ((A.lat _).2 g.2)]; rfl]
  exact congrArg (· ^ _) ((mpθ A).setLIntegral_comp_preimage_emb θ.toHomeomorph.measurableEmbedding
    (fun x => ‖f x‖ₑ ^ 2) D)
theorem memθ {f : H → ℂ} (h : f ∈ C2S Γ μ D 𝒩) : f ∘ θ ∈ C2S Γ μ D 𝒩 :=
  have c := h.1.comp θ.continuous
  ⟨c, fun γ hγ x => by simp only [Function.comp, map_mul, h.2.1 _ ((A.lat _).2 hγ)],
    (eLθ hD A h.2.1).trans_lt h.2.2.1, (A.cusp f h.1 h.2.1).2 h.2.2.2⟩
theorem memθ' {f : H → ℂ} (h : f ∈ C2S Γ μ D 𝒩) : f ∘ θ.symm ∈ C2S Γ μ D 𝒩 := by
  have c := h.1.comp θ.symm.continuous
  have i : ∀ γ ∈ Γ, ∀ x, (f ∘ θ.symm) (γ * x) = (f ∘ θ.symm) x := fun γ hγ x => by
    simp only [Function.comp, map_mul, h.2.1 _ (lat' A hγ)]
  have e : (f ∘ θ.symm) ∘ θ = f := funext fun x => congrArg f (θ.symm_apply_apply x)
  exact ⟨c, i, (eLθ hD A i).symm.trans_lt (e.symm ▸ memLp_iff.1 h.2.2.1),
    (A.cusp _ c i).1 (e.symm ▸ h.2.2.2)⟩
theorem exI : ∃ I, IsCompositionOperator 𝒩 hD θ I := by
  let T : C2S Γ μ D 𝒩 ≃ₗ[ℂ] C2S Γ μ D 𝒩 :=
    { toFun := fun v => ⟨_, memθ hD A v.2⟩
      invFun := fun v => ⟨_, memθ' hD A v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => Subtype.ext (funext fun x => congrArg v.1 (θ.apply_symm_apply x))
      right_inv := fun v => Subtype.ext (funext fun x => congrArg v.1 (θ.symm_apply_apply x)) }
  have d := denseRange_jH (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD)
  have n : ∀ v, ‖jH (cuspidalL2Space_closed_invariant hD) (T v)‖ = ‖jH (cuspidalL2Space_closed_invariant hD) v‖ := fun v => by
    rw [norm_hilbertEmbedding, norm_hilbertEmbedding]; exact congrArg _ (eLθ hD A v.2.2.1)
  have Ij := T.extendOfIsometry_eq _ _ d d n
  refine ⟨T.extendOfIsometry _ _ d d n, fun f f' e => (Ij f).trans (congrArg _ (Subtype.ext e.symm)), fun g v => ?_⟩
  set I := T.extendOfIsometry _ _ d d n
  show I (π0 _ (θ g) v) = π0 _ g (I v)
  refine d.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  rw [Ij, π0_j _ hD, π0_j _ hD, Ij]
  exact congrArg _ (Subtype.ext (funext fun x => congrArg v.1 (map_mul θ x g).symm))
theorem Rep.I {I S w} (hI : IsCompositionOperator 𝒩 hD θ I) (h : Rep hD S w) :
    Rep (𝒩 := 𝒩) hD ((I.toContinuousLinearEquiv : _ →L[ℂ] _) * S) fun x => w (θ x) :=
  ⟨fun v => let ⟨m, e⟩ := h.1 v; ⟨memθ hD A m, (hI.fn ⟨_, m⟩ _ rfl).symm.trans (congrArg I e)⟩,
    h.2.imp fun _ h _ => h _⟩
end θ
variable {hD}
section rep
variable {S S' : (LC 𝒩 hD).E →L[ℂ] (LC 𝒩 hD).E} {w u : H → (LC 𝒩 hD).E}
theorem Rep.cont (h : Rep hD S w) (v) : Continuous fun x => ⟪w x, v⟫_ℂ := (h.1 v).1.1
theorem Rep.cont' (h : Rep hD S w) (v) : Continuous fun x => ⟪v, w x⟫_ℂ := by
  simpa only [Function.comp_def, inner_conj_symm] using Complex.continuous_conj.comp (h.cont v)
theorem Rep.inv (h : Rep hD S w) {γ} (hγ : γ ∈ Γ) (x) : w (γ * x) = w x :=
  ext_inner_right ℂ fun v => (h.1 v).1.2.1 γ hγ x
theorem Rep.inner (h : Rep hD S w) (h' : Rep hD S' u) (v) :
    ⟪S' v, S v⟫_ℂ = ∫ z in D, ⟪v, u z⟫_ℂ * ⟪w z, v⟫_ℂ ∂μ := by
  obtain ⟨m, e⟩ := h.1 v
  obtain ⟨m', e'⟩ := h'.1 v
  rw [← e, ← e']
  refine (inner_hilbertEmbedding _ _ _).trans (integral_congr_ae ((jH_ae_eq_restrict (cuspidalL2Space_closed_invariant hD) ⟨_, m'⟩).mono fun y hy => ?_))
  simp only [hy, inner_conj_symm, mul_comm]
theorem Rep.tr (hf : μ D < ⊤) (h : Rep hD S w) (h' : Rep hD S' u) :
    HasTr (S * star S') (∫ z in D, ⟪w z, u z⟫_ℂ ∂μ) ∧ Integrable (fun z => ⟪w z, u z⟫_ℂ) (μ.restrict D) := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have := sep (𝒩 := 𝒩) hD hf
  have b : IsBoundedMeasurable (μ.restrict D) w := ⟨pettis_aeStronglyMeasurable fun e => (h.cont' e).aestronglyMeasurable, h.2⟩
  have b' : IsBoundedMeasurable (μ.restrict D) u := ⟨pettis_aeStronglyMeasurable fun e => (h'.cont' e).aestronglyMeasurable, h'.2⟩
  exact ⟨abs_tr b' b (h.inner h) (h'.inner h') (h.inner h'), (b'.inn b).int⟩
end rep
variable (hD) {φ : H → ℂ}
include hD
theorem integral_eq_setIntegral_kernel (m : Measurable φ) {B : H → ℂ} (mB : Measurable B) (i : ∀ γ ∈ Γ, ∀ x, B (γ * x) = B x) {x}
    (h : Integrable (fun g => φ g * B (x * g)) μ) : ∫ g, φ g * B (x * g) ∂μ = ∫ z in D, AutomorphicKernel Γ φ x z * B z ∂μ := by
  have hF := h.comp_mul_left x⁻¹
  rw [← integral_mul_left_eq_self _ x⁻¹]
  simp only [mul_inv_cancel_left] at hF ⊢
  have mF : Measurable fun z => φ (x⁻¹ * z) * B z := (m.comp (measurable_const_mul _)).mul mB
  rw [hD.integral_eq_tsum'' _ hF]
  refine (integral_tsum (f := fun (γ : Γ) z => φ (x⁻¹ * (γ * z)) * B (γ * z))
    (fun γ => (mF.comp (measurable_const_mul γ.1)).aestronglyMeasurable)
    ((hD.lintegral_eq_tsum'' fun z => ‖φ (x⁻¹ * z) * B z‖ₑ).symm.trans_lt hF.2).ne).symm.trans ?_
  simp only [AutomorphicKernel, ← tsum_mul_right, i _ (Subtype.prop _), mul_assoc]
theorem op_ae (hf : μ D < ⊤) (m : Measurable φ) (hφ : Integrable φ μ) (f : C2S Γ μ D 𝒩) :
    ∀ᵐ x ∂μ.restrict D, ((Op (LC 𝒩 hD) μ φ (jH _ f)).1 : H → ℂ) x = ∫ z in D, AutomorphicKernel Γ φ x z * f.1 z ∂μ := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have mr := WhittakerL2Bounds.measurable_uncurry_mul_right (j := id) measurable_id f.2.1
  have hB := fun x (_ : φ x ≠ 0) => (WhittakerL2Bounds.eLpNorm_mul_right_restrict hD f.2.2.1 x).le
  have p := WhittakerL2Bounds.pair_int hφ mr f.2.2.2.1.ne hB (memLp_const (1 : ℂ))
  simp only [mul_one] at p
  have mG : MemLp (fun y => ∫ g, φ g * f.1 (y * g) ∂μ) 2 (μ.restrict D) :=
    (WhittakerL2Bounds.cs hφ.1 mr hB).trans_lt (ENNReal.mul_lt_top hφ.2 f.2.2.2.1)
  have e : (Op (LC 𝒩 hD) μ φ (jH _ f)).1 = mG.toLp _ := ext_inner_left ℂ fun e => by
    let l : (LC 𝒩 hD).E →L[ℂ] ℂ := innerSL ℂ e ∘L (LinearMap.range (closedInvariantToLp (cuspidalL2Space_closed_invariant hD))).topologicalClosure.subtypeL
    have hl : ∀ f, l (jH _ f) = ∫ y in D, f.1 y * conj (e y) ∂μ := fun f =>
      (L2.inner_def e (jH (cuspidalL2Space_closed_invariant hD) f).1).trans (integral_congr_ae ((jH_ae_eq_restrict (cuspidalL2Space_closed_invariant hD) f).mono fun y hy => by
        show inner ℂ (e y) _ = _
        rw [hy]; simp))
    refine (congrArg l (Op_eq _ hφ _)).trans ((l.integral_comp_comm ((LC 𝒩 hD).op_int hφ _)).symm.trans ?_)
    rw [L2.inner_def, integral_congr_ae (g := fun y => (∫ g, φ g * f.1 (y * g) ∂μ) * conj (e y))
      (mG.coeFn_toLp.mono fun y hy => by simp [hy])]
    refine Eq.trans ?_ (WhittakerL2Bounds.pair hφ mr f.2.2.2.1.ne hB (Lp.memLp e).star).symm
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [map_smul, smul_eq_mul]
    exact congrArg _ ((congrArg l (π0_j _ hD g f)).trans (hl _))
  filter_upwards [mG.coeFn_toLp, p.prod_left_ae] with x h1 h2
  rw [e, h1]; exact integral_eq_setIntegral_kernel hD m f.2.1.measurable f.2.2.1 h2
theorem all_of_ae (hf : μ D < ⊤) (m : Measurable φ) (hφ : Integrable φ μ) (c : ∀ x, Continuous (AutomorphicKernel Γ φ x))
    {L : H → H → ℂ} (c1 : ∀ x, Continuous (L x)) (c2 : ∀ y, Continuous fun x => L x y) {C : ℝ}
    (hC : ∀ x y, ‖L x y‖ ≤ C) (i : ∀ x, ∀ γ ∈ Γ, ∀ y, L x (γ * y) = L x y) (h : ∀ᵐ x ∂μ, AutomorphicKernel Γ φ x = L x) (x₀) :
    AutomorphicKernel Γ φ x₀ = L x₀ := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  let d := fun y => AutomorphicKernel Γ φ x₀ y - L x₀ y
  have dc : Continuous d := (c x₀).sub (c1 x₀)
  have di : ∀ γ ∈ Γ, ∀ y, d (γ * y) = d y := fun γ hγ y => congrArg₂ (· - ·) (K_r φ hγ x₀ y) (i x₀ γ hγ y)
  have pos : ∀ y, 0 < 1 + ‖d y‖ ^ 2 := fun y => by positivity
  let v := fun y => conj (d y) * ((1 + ‖d y‖ ^ 2)⁻¹ : ℝ)
  have ic : Continuous fun y => (1 + ‖d y‖ ^ 2)⁻¹ := .inv₀ (by fun_prop) fun y => (pos y).ne'
  have vc : Continuous v := (Complex.continuous_conj.comp dc).mul (Complex.continuous_ofReal.comp ic)
  have vb : ∀ y, ‖v y‖ ≤ 1 := fun y => by
    rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (pos y)).le,
      ← div_eq_mul_inv, div_le_one (pos y)]
    nlinarith [sq_nonneg (‖d y‖ - 1)]
  have lb : WhittakerL2Bounds.LocallyBoundedOnSupport id φ v := .of_bdd ⟨1, vb⟩
  have e1 : ∀ x, WhittakerL2Bounds.conv μ id φ v x = ∫ z in D, AutomorphicKernel Γ φ x z * v z ∂μ := fun x => integral_eq_setIntegral_kernel hD m vc.measurable
    (fun γ hγ y => by simp only [v, di γ hγ]) (WhittakerL2Bounds.conv_int measurable_id hφ vc lb x)
  have bL : ∀ x y, ‖L x y * v y‖ ≤ C := fun x y => by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (vb y)).trans (hC x y)
  have g2 : Continuous fun x => ∫ z in D, L x z * v z ∂μ := continuous_of_dominated (bound := fun _ => C)
    (fun x => ((c1 x).mul vc).aestronglyMeasurable) (fun x => .of_forall (bL x)) (integrable_const _)
    (.of_forall fun y => (c2 y).mul continuous_const)
  have e2 := congrFun (((WhittakerL2Bounds.conv_cont measurable_id hφ vc lb).ae_eq_iff_eq μ g2).1
    (h.mono fun x hx => by rw [e1, hx])) x₀
  let t := fun y => ‖d y‖ ^ 2 * (1 + ‖d y‖ ^ 2)⁻¹
  have t0 : ∀ y, 0 ≤ t y := fun y => mul_nonneg (sq_nonneg _) (inv_pos.2 (pos y)).le
  have ti : Integrable t (μ.restrict D) := .of_bound ((dc.norm.pow 2).mul ic).aestronglyMeasurable 1
    (.of_forall fun y => by
      rw [Real.norm_of_nonneg (t0 y)]; exact (div_le_one (pos y)).2 (by linarith))
  have e3 : ∀ y, AutomorphicKernel Γ φ x₀ y * v y = t y + L x₀ y * v y := fun y => by
    rw [← sub_eq_iff_eq_add, ← sub_mul]
    show d y * (conj (d y) * _) = _
    rw [← mul_assoc, Complex.mul_conj']; simp [t]
  rw [e1] at e2
  simp only [e3] at e2
  rw [integral_add (f := fun z => (t z : ℂ)) (g := fun z => L x₀ z * v z) ti.ofReal (.of_bound ((c1 x₀).mul vc).aestronglyMeasurable C (.of_forall (bL x₀))),
    add_eq_right, integral_complex_ofReal] at e2
  have := (integral_eq_zero_iff_of_nonneg t0 ti).1 (by exact_mod_cast e2)
  refine eq_of_ae hD (c x₀) (c1 x₀) (fun γ hγ y => K_r φ hγ x₀ y) (i x₀) (this.mono fun y hy => ?_)
  have := (mul_eq_zero.1 hy).resolve_right (inv_pos.2 (pos y)).ne'
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
theorem ker_ae (hf : μ D < ⊤) (hφ : Integrable φ μ) (c : Continuous φ)
    (hc : ∀ x, (fun y => conj (AutomorphicKernel Γ φ x y)) ∈ C2 Γ 𝒩 μ D) {r : ℕ} {S S' : Fin r → (LC 𝒩 hD).E →L[ℂ] (LC 𝒩 hD).E}
    {w u : Fin r → H → (LC 𝒩 hD).E} (h : ∀ j, Rep hD (S j) (w j)) (h' : ∀ j, Rep hD (S' j) (u j))
    (e : Op (LC 𝒩 hD) μ φ = ∑ j, S j * star (S' j)) :
    ∀ᵐ x ∂μ.restrict D, AutomorphicKernel Γ φ x = fun y => ∑ j, ⟪w j x, u j y⟫_ℂ := by
  have := sep (𝒩 := 𝒩) hD hf
  obtain ⟨t, ht, tc, td⟩ := (denseRange_jH (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD)).exists_countable_dense_subset
  have : ∀ v ∈ t, ∀ᵐ x ∂μ.restrict D, ⟪jH (cuspidalL2Space_closed_invariant hD) ⟨_, hc x⟩, v⟫_ℂ = ⟪∑ j, S' j (w j x), v⟫_ℂ := fun v hv => by
    obtain ⟨f, rfl⟩ := ht hv
    choose m hm using fun j => (h j).1 (star (S' j) (jH _ f))
    have e2 : Op (LC 𝒩 hD) μ φ (jH _ f) = jH _ (∑ j, ⟨_, m j⟩) := by
      rw [map_sum, e, ContinuousLinearMap.sum_apply]; exact Finset.sum_congr rfl fun j _ => (hm j).symm
    filter_upwards [op_ae hD hf c.measurable hφ f, jH_ae_eq_restrict (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) (∑ j, ⟨_, m j⟩)] with x h1 h2
    rw [e2, h2] at h1
    simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at h1
    rw [sum_inner, h1]
    refine (inner_hilbertEmbedding _ _ _).trans (integral_congr_ae ((jH_ae_eq_restrict (cuspidalL2Space_closed_invariant hD) ⟨_, hc x⟩).mono fun y hy => ?_))
    simp only [hy, Complex.conj_conj, mul_comm]
  filter_upwards [(ae_ball_iff tc).2 this] with x hx
  choose m hm using fun j => (h' j).1 (w j x)
  have e2 := hilbertEmbedding_injective (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD (a₁ := ⟨_, hc x⟩) (a₂ := ∑ j, ⟨_, m j⟩) (by
    rw [map_sum]; simp only [hm]
    exact ext_inner_right ℂ fun v => closure_minimal hx (isClosed_eq (by fun_prop) (by fun_prop)) (td v))
  ext y
  simpa only [Submodule.coe_sum, Finset.sum_apply, Complex.conj_conj, map_sum, inner_conj_symm] using
    congrArg conj (congrFun (congrArg Subtype.val e2) y)
end SimpleTraceFormula.SimpleTraceFormulaKernel
namespace SimpleTraceFormula
open SimpleTraceFormulaKernel LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
theorem twistedKernelTraceFormula_of_traceCalculus (N : TraceCalculus) : TwistedKernelTraceFormula := by
  intro H _ _ _ _ _ _ _ _ Γ _ μ _ _ D 𝒩 hD hf hΓ θ A
  obtain ⟨I, hI⟩ := exI hD A
  refine ⟨I, hI, fun φ ⟨c, _, ⟨r, a, κ, hs, e⟩, hc⟩ => ?_⟩
  have iκ : ∀ j, Integrable (κ j) μ := fun j => adj_adj (κ j) ▸ adj_int (hs j).2.1
  have ic := fun j => integrable_groupConvolution (hs j).1.1 (iκ j)
  have hφ : Integrable φ μ := (integrable_finsetSum _ fun j _ => ic j).congr e.symm
  choose w hw using fun j => ex_rep hD hf (hs j).1.2
  choose u hu using fun j => ex_rep hD hf (hs j).2.2
  have eo : Op (LC 𝒩 hD) μ φ = ∑ j, Op (LC 𝒩 hD) μ (a j) * star (Op (LC 𝒩 hD) μ (adj (κ j))) := by
    rw [Op_ae _ e, Op_sum _ _ ic]
    exact Finset.sum_congr rfl fun j _ => by rw [integratedOperator_convolution _ (hs j).1.1 (iκ j), Op_adj _ (iκ j), star_star]
  choose C hC using fun j => (hw j).2
  choose C' hC' using fun j => (hu j).2
  have b : ∀ x y, ‖∑ j, ⟪w j x, u j y⟫_ℂ‖ ≤ ∑ j, C j * C' j := fun x y => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => (norm_inner_le_norm _ _).trans
      (mul_le_mul (hC j x) (hC' j y) (norm_nonneg _) ((norm_nonneg _).trans (hC j x))))
  have k := all_of_ae hD hf c.measurable hφ (L := fun x y => ∑ j, ⟪w j x, u j y⟫_ℂ)
    (fun x => by simpa only [Function.comp_def, Complex.conj_conj] using Complex.continuous_conj.comp (hc x).1)
    (fun x => continuous_finsetSum _ fun j _ => (hu j).cont' _) (fun y => continuous_finsetSum _ fun j _ => (hw j).cont _)
    b (fun x γ hγ y => by simp only [(hu _).inv hγ]) (ae_inv hD (fun γ hγ x h => by
      simp only [(hw _).inv hγ, ← h]; exact funext (UnitaryTraceComparison.Tr.K_l φ hγ x)) (ker_ae hD hf hφ c hc hw hu eo))
  refine ⟨hφ, ⟨_, fun x y => by rw [k]; exact b x y⟩, ?_⟩
  have t := fun j => (Rep.I hD A hI (hw j)).tr hf (hu j)
  simp only [k]
  rw [eo, Finset.mul_sum, integral_finsetSum _ fun j _ => (t j).2]
  exact hasTr_sum N _ _ _ fun j => (t j).1
end SimpleTraceFormula
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.Glob
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N SimpleTraceFormulaKernel UnitaryTraceComparison.Tr
section ker
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} (hD : IsFundamentalDomain Γ D μ)
theorem op_ne (hf : μ D < ⊤) (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {φ : H → ℂ} (c : Continuous φ)
    (s : HasCompactSupport φ) (hc : ∀ x, (fun y => conj (AutomorphicKernel Γ φ x y)) ∈ C2 Γ 𝒩 μ D) {x₀ y₀ : H}
    (k : AutomorphicKernel Γ φ x₀ y₀ ≠ 0) : Op (LC 𝒩 hD) μ φ ≠ 0 := by
  intro e
  have hφ := c.integrable_of_hasCompactSupport (μ := μ) s
  have h0 := ker_ae hD hf hφ c hc (r := 0) (S := Fin.elim0) (S' := Fin.elim0) (w := Fin.elim0) (u := Fin.elim0)
    (fun j => j.elim0) (fun j => j.elim0) (by simpa using e)
  have h1 : ∀ᵐ x ∂μ, AutomorphicKernel Γ φ x = fun _ => 0 := ae_inv hD (P := fun x => AutomorphicKernel Γ φ x = fun _ => 0)
    (fun γ hγ x h => funext fun y => (K_l φ hγ x y).trans (congrFun h y)) (h0.mono fun x hx => by simpa using hx)
  have := all_of_ae hD hf c.measurable hφ (continuous_Kr hΓ c s) (L := fun _ _ => 0) (fun _ => continuous_const)
    (fun _ => continuous_const) (C := 0) (by simp) (fun _ _ _ _ => rfl) h1 x₀
  exact k (congrFun this y₀)
end ker
section rep
variable {H : Type} [Group H] [TopologicalSpace H]
theorem irr_ne (π : UnitaryContinuousRep H) (h : ∀ Z, π.IsClosedInvariant Z → Z ≠ ⊥ → ∃ Z' ≤ Z, π.IrrSub Z') (T : π.E →L[ℂ] π.E) (hT : T ≠ 0) :
    ∃ Z, π.IrrSub Z ∧ ∃ v ∈ Z, T v ≠ 0 := by
  by_contra hn
  push Not at hn
  let W : Submodule ℂ π.E := ⨆ Z : {Z // π.IrrSub Z}, Z.1
  have wi : ∀ g, ∀ u ∈ W, π.ρ g u ∈ W := fun g u hu => by
    have : W ≤ W.comap (π.ρ g).toLinearEquiv.toLinearMap := iSup_le fun Z z hz =>
      le_iSup (fun Z : {Z // π.IrrSub Z} => Z.1) Z (Z.2.1.2 g z hz)
    exact this hu
  have ci : π.IsClosedInvariant Wᗮ := ⟨Submodule.isClosed_orthogonal _, fun g x hx => by
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    have e : π.ρ g (π.ρ g⁻¹ u) = u := by rw [← π.mul, mul_inv_cancel, π.one]
    rw [← e, LinearIsometryEquiv.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).1 hx _ (wi _ _ hu)⟩
  have b : Wᗮ = ⊥ := by
    by_contra n
    obtain ⟨Z, hZ, i⟩ := h _ ci n
    refine i.2.1 (eq_bot_iff.2 fun z hz => ?_)
    have : z ∈ W := (le_iSup (fun Z : {Z // π.IrrSub Z} => Z.1) ⟨Z, i⟩) hz
    exact (Submodule.mem_bot ℂ).2 (inner_self_eq_zero.1 (hZ hz z this))
  have t : W.topologicalClosure = ⊤ := (Submodule.topologicalClosure_eq_top_iff).2 b
  have k : W ≤ LinearMap.ker (T : π.E →ₗ[ℂ] π.E) := iSup_le fun Z z hz => hn Z.1 Z.2 z hz
  have k' := Submodule.topologicalClosure_minimal W k T.isClosed_ker
  rw [t] at k'
  exact hT (ContinuousLinearMap.ext fun x => k' (Submodule.mem_top))
variable [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsHaarMeasure]
  [μ.IsMulRightInvariant]
theorem op_mem (π : UnitaryContinuousRep H) {Z} (hZ : π.IsClosedInvariant Z) {a : H → ℂ} (ia : Integrable a μ) {v} (hv : v ∈ Z) : Op π μ a v ∈ Z := by
  have := hZ.1.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal Z, Submodule.mem_orthogonal]
  intro w hw
  rw [Op_eq π ia, ← integral_inner (π.op_int ia v)]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  show ⟪w, a x • (π.ρ x) v⟫_ℂ = 0
  rw [inner_smul_right, (Submodule.mem_orthogonal' _ _).1 hw _ (hZ.2 x v hv), mul_zero]
theorem fix_vec (π : UnitaryContinuousRep H) {Z} (hZ : π.IsClosedInvariant Z) {a : H → ℂ} (ia : Integrable a μ) {v} (hv : v ∈ Z) (h : Op π μ a v ≠ 0)
    (K : Set H) (hK : ∀ g ∈ K, ∀ x, a (g⁻¹ * x) = a x) : ∃ x ∈ Z, x ≠ 0 ∧ ∀ g ∈ K, π.ρ g x = x := by
  refine ⟨_, op_mem π hZ ia hv, h, fun g hg => ?_⟩
  have := Op_left π ia g
  simp only [hK g hg] at this
  exact (congrArg (· v) this).symm
end rep
end SimpleTraceFormula.Glob
end
end
section
open scoped Topology InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
open LocalHarmonicAnalysis
variable {H : Type} [Group H] [TopologicalSpace H] (π : UnitaryContinuousRep H)
def Sat (P : Set ((π.E →L[ℂ] π.E) × ℂ)) (x : π.E) : Prop := ∀ p ∈ P, p.1 x = p.2 • x
def JointEigenspaceIn (Z : Submodule ℂ π.E) (P : Set ((π.E →L[ℂ] π.E) × ℂ)) : Submodule ℂ π.E :=
  Z ⊓ ⨅ p : P, LinearMap.ker ((p.1.1 - p.1.2 • (1 : π.E →L[ℂ] π.E) : π.E →L[ℂ] π.E) : π.E →ₗ[ℂ] π.E)
variable {π}
theorem mem_jointEigenspaceIn_iff {Z : Submodule ℂ π.E} {P} {x} : x ∈ JointEigenspaceIn π Z P ↔ x ∈ Z ∧ Sat π P x := by
  simp only [JointEigenspaceIn, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Sat, Subtype.forall]
  refine and_congr_right fun _ => forall₂_congr fun p _ => ?_
  simp [sub_eq_zero]
theorem isClosed_WS {Z : Submodule ℂ π.E} (hZ : IsClosed (Z : Set π.E)) (P) : IsClosed (JointEigenspaceIn π Z P : Set π.E) := by
  have : (JointEigenspaceIn π Z P : Set π.E) = (Z : Set π.E) ∩ ⋂ p : P, {x | p.1.1 x = p.1.2 • x} := by
    ext x
    simp only [SetLike.mem_coe, mem_jointEigenspaceIn_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, Sat, Subtype.forall]
  rw [this]
  exact hZ.inter (isClosed_iInter fun p => isClosed_eq p.1.1.continuous (continuous_const_smul _))
theorem meet {Z W : Submodule ℂ π.E} (hZ : π.IrrSub Z) (WZ : W ≤ Z) (W0 : W ≠ ⊥) (C : Subgroup H)
    (inv : ∀ g, (∀ c ∈ C, Commute g c) → ∀ w ∈ W, π.ρ g w ∈ W)
    (sp : ∀ g, ∃ a c, (∀ c' ∈ C, Commute a c') ∧ c ∈ C ∧ g = a * c)
    {x} (hx : x ∈ Z) (x0 : x ≠ 0) : ∃ c ∈ C, π.ρ c x ∉ Wᗮ := by
  by_contra! h
  have all : ∀ g, π.ρ g x ∈ Wᗮ := fun g => by
    obtain ⟨a, c, ha, hc, rfl⟩ := sp g
    rw [map_mul]
    refine UnitaryContinuousRep.orth_inv π (fun w hw => inv _ (fun c' h' => ?_) w hw) _ (h c hc)
    exact (ha c' h').inv_left
  let Y : Submodule ℂ π.E := ⨅ g, Wᗮ.comap (π.ρ g).toLinearEquiv.toLinearMap
  have mY : ∀ y, y ∈ Y ↔ ∀ g, π.ρ g y ∈ Wᗮ := fun y => by
    simp only [Y, Submodule.mem_iInf, Submodule.mem_comap]; rfl
  have cY : IsClosed (Y : Set π.E) := by
    have : (Y : Set π.E) = ⋂ g, (π.ρ g) ⁻¹' (Wᗮ : Set π.E) := by
      ext y; simp only [SetLike.mem_coe, mY, Set.mem_iInter, Set.mem_preimage]
    rw [this]
    exact isClosed_iInter fun g => (Submodule.isClosed_orthogonal W).preimage (π.ρ g).continuous
  have ci : π.IsClosedInvariant (Z ⊓ Y) := ⟨hZ.1.1.inter cY, fun g y hy => ⟨hZ.1.2 g y hy.1, (mY _).2 fun g' => by
    have := (mY y).1 hy.2 (g' * g)
    rwa [map_mul] at this⟩⟩
  have : Z ⊓ Y = Z := (hZ.2.2 _ inf_le_left ci).resolve_left fun e => x0 (by
    have : x ∈ Z ⊓ Y := ⟨hx, (mY x).2 all⟩
    rw [e] at this
    simpa using this)
  refine W0 ((Submodule.eq_bot_iff _).2 fun w hw => ?_)
  have hy : w ∈ Y := (inf_eq_left.1 this) (WZ hw)
  have := (mY w).1 hy 1
  simp only [map_one] at this
  exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal' _ _).1 this w hw)
theorem comm_proj {W : Submodule ℂ π.E} [W.HasOrthogonalProjection] {g : H} (h : ∀ w ∈ W, π.ρ g w ∈ W)
    (h' : ∀ w ∈ W, π.ρ g⁻¹ w ∈ W) : Commute W.starProjection (π.L g) := by
  refine ContinuousLinearMap.ext fun v => ?_
  show W.starProjection (π.ρ g v) = π.ρ g (W.starProjection v)
  refine (Submodule.eq_starProjection_of_mem_orthogonal (h _ (Submodule.starProjection_apply_mem W v)) ?_)
  rw [← map_sub]
  exact UnitaryContinuousRep.orth_inv π h' _ (Submodule.sub_starProjection_mem_orthogonal v)
theorem meet_all {Z : Submodule ℂ π.E} (hZ : π.IrrSub Z) {ι : Type} (C : ι → Subgroup H)
    (cc : ∀ i j, i ≠ j → ∀ a ∈ C i, ∀ b ∈ C j, Commute a b)
    (sp : ∀ i g, ∃ a c, (∀ c' ∈ C i, Commute a c') ∧ c ∈ C i ∧ g = a * c)
    (B : ι → Set ((π.E →L[ℂ] π.E) × ℂ))
    (hB : ∀ i, ∀ p ∈ B i, ∀ D : π.E →L[ℂ] π.E, (∀ c ∈ C i, Commute D (π.L c)) → Commute D p.1)
    (ne : ∀ i, ∃ x ∈ Z, x ≠ 0 ∧ Sat π (B i) x) (s : Finset ι) :
    ∃ x ∈ Z, x ≠ 0 ∧ ∀ i ∈ s, Sat π (B i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 hZ.2.1
    exact ⟨x, hx, x0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨x, hx, x0, hs⟩ := ih
    let W := JointEigenspaceIn π Z (B i)
    have cW : IsClosed (W : Set π.E) := isClosed_WS hZ.1.1 _
    haveI : CompleteSpace W := cW.completeSpace_coe
    have LL : ∀ a b : H, Commute a b → Commute (π.L a) (π.L b) := fun a b h => by
      refine ContinuousLinearMap.ext fun v => ?_
      show π.ρ a (π.ρ b v) = π.ρ b (π.ρ a v)
      have := congrArg (fun g => π.ρ g v) h.eq
      simp only [map_mul] at this; exact this
    have inv : ∀ g, (∀ c ∈ C i, Commute g c) → ∀ w ∈ W, π.ρ g w ∈ W := fun g hg w hw => by
      obtain ⟨h1, h2⟩ := mem_jointEigenspaceIn_iff.1 hw
      refine mem_jointEigenspaceIn_iff.2 ⟨hZ.1.2 g w h1, fun p hp => ?_⟩
      have := congrArg (fun T : π.E →L[ℂ] π.E => T w) (hB i p hp (π.L g) fun c hc => LL _ _ (hg c hc)).eq
      have e : π.L g (p.1 w) = p.1 (π.L g w) := this
      show p.1 (π.ρ g w) = _
      rw [← UnitaryContinuousRep.L_apply, ← e, h2 p hp, map_smul]
    obtain ⟨w, hw, w0⟩ := (Submodule.ne_bot_iff _).1
      (show W ≠ ⊥ from by
        obtain ⟨y, hy, y0, hy'⟩ := ne i
        exact (Submodule.ne_bot_iff _).2 ⟨y, mem_jointEigenspaceIn_iff.2 ⟨hy, hy'⟩, y0⟩)
    obtain ⟨c, hc, hn⟩ := meet hZ (inf_le_left : W ≤ Z) ((Submodule.ne_bot_iff _).2 ⟨w, hw, w0⟩) (C i) inv (sp i) hx x0
    refine ⟨W.starProjection (π.ρ c x), (mem_jointEigenspaceIn_iff.1 (Submodule.starProjection_apply_mem W _)).1, fun e => hn ?_,
      fun j hj => ?_⟩
    · have := Submodule.sub_starProjection_mem_orthogonal (K := W) (π.ρ c x)
      rwa [e, sub_zero] at this
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact (mem_jointEigenspaceIn_iff.1 (Submodule.starProjection_apply_mem W _)).2
      · have ij : j ≠ i := fun e => hi (e ▸ hj)
        intro p hp
        have c1 := hB j p hp (π.L c) fun c' h' => LL _ _ (cc i j ij.symm c hc c' h')
        have c2 := hB j p hp W.starProjection fun c' h' =>
          comm_proj (inv _ fun b hb => cc j i ij c' h' b hb) (inv _ fun b hb => (cc j i ij c' h' b hb).inv_left)
        have e1 : p.1 (W.starProjection (π.ρ c x)) = W.starProjection (p.1 (π.ρ c x)) :=
          (congrArg (fun T : π.E →L[ℂ] π.E => T (π.ρ c x)) c2.eq).symm
        have e2 : p.1 (π.ρ c x) = π.ρ c (p.1 x) := (congrArg (fun T : π.E →L[ℂ] π.E => T x) c1.eq).symm
        rw [e1, e2, hs j hj p hp, map_smul, map_smul]
end SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
end
end
