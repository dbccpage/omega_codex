import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.NonOrthogonality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Lemmas

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Least.SphericalNewform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂ GeneralLinearForms.Newforms
open GeneralLinearForms.WhittakerRays (InCuspidalClass act)
open GeneralLinearForms.GodementJacquet (ip)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry NormalisedPrincipalSeries Wf)
open GeneralLinearForms.ArchimedeanParameters (jA gA HasPrincipalSeriesWhittakerModel IsClosedInvariantFormSpace IsSmoothAtInfinity₄)
open GeneralLinearForms.Proofs₂.AdmissibilityTransfer (mul_infGroupEmbedding_comm placeProjection_placeInclusion)
open GeneralLinearForms.Proofs₂.ArchimedeanSphericalVectors (co_zero co_tr wf_tr)

variable [AdeleTopologyProperties ℚ] {m : ℕ} {F : CuspEigenformOfRank ℚ m} (X : Setup F)

theorem j_eq {n} (x : GL (Fin n) ℝ) : infinitePlaceEmbedding _ X.er x = jE (X.A.infinitePlaceEmbedding₃ X.τ x) := by rw [← X.agree]; rfl

structure Model (L : List CharacterEntry) (T : (GL (Fin (m + 1)) ℝ → ℂ) →ₗ[ℂ] G ℚ (m + 1) → ℂ) : Prop where
  mem : ∀ s ∈ NormalisedPrincipalSeries L, T s ∈ lev F X.𝔠 ∧ IsSmoothAtInfinity₄ X.A (T s)
  tr : ∀ s ∈ NormalisedPrincipalSeries L, ∀ x g, T s (g * infinitePlaceEmbedding _ X.er x) = T (fun y => s (y * x)) g
  ne : ∀ s ∈ NormalisedPrincipalSeries L, Wf X.μ 1 L s ≠ 0 → T s ≠ 0
  orth : ∀ ψ ∈ lev F X.𝔠, ψ ≠ 0 → ∃ s ∈ NormalisedPrincipalSeries L, ip (T s) ψ ≠ 0
  mean : ∀ s ∈ NormalisedPrincipalSeries L, ∀ s' ∈ NormalisedPrincipalSeries L, ∀ (ν : Measure (GL (Fin (m + 1)) ℝ)) (b : GL (Fin (m + 1)) ℝ → ℂ) (u : AdelicBoundedContinuous ℚ (m + 1)), IsCuspidalFunction₂ ⇑u →
    (∀ g, co 1 0 (⇑u) g = ∫ o, b o * co 1 0 (T s) (g * infinitePlaceEmbedding _ X.er o) ∂ν) → (∀ g, Wf X.μ 1 L s' g = ∫ o, b o * Wf X.μ 1 L s (g * o) ∂ν) → ⇑u = T s'

theorem new {L M 𝒰} (cs : IsClosedInvariantFormSpace F.f M 𝒰) (md : HasPrincipalSeriesWhittakerModel X.μ X.A 1 (fun _ => L) 𝒰) : ∃ κ : G ℚ (m + 1) → ℂ, κ ≠ 0 ∧ (∀ g x, κ (g * jE x) = κ g) ∧
    ∀ s ∈ NormalisedPrincipalSeries L, ∃ φ ∈ lev F X.𝔠, IsSmoothAtInfinity₄ X.A φ ∧ ∀ g, co 1 0 φ g = κ g * Wf X.μ 1 L s (gA X.A X.τ g) := by
  have C := adelicAnalysis_aux_three_holds ℚ (m + 1)
  obtain ⟨κ, ⟨y, y1, y0⟩, h⟩ := md
  let κ₁ g := κ (g * (jE (glInfiniteComponent g))⁻¹)
  replace h : ∀ s ∈ NormalisedPrincipalSeries L, ∃ u : AdelicBoundedContinuous ℚ (m + 1), F.V u ∧ IsSmoothAtInfinity₄ X.A u ∧ ∀ g, co 1 0 (⇑u) g = κ₁ g * Wf X.μ 1 L s (gA X.A X.τ g) := fun s hs => by
    obtain ⟨u, a, -, b, c⟩ := h (fun _ => s) fun _ => hs
    refine ⟨u, (cs.2 u a).1.imp_left (congrArg _), b, fun g => ?_⟩
    simpa [Fintype.prod_subsingleton _ X.τ, κ₁, gA] using c (g * (jE (glInfiniteComponent g))⁻¹) (glInfiniteComponent g) (by simp [(C.jE _).1])
  obtain ⟨s₀, h₀, n₀⟩ := s_ArchimedeanParameters_St_nz2 ℝ X.μ X.sd (m + 1) 1 L one_ne_zero
  obtain ⟨u₀, a, -, c⟩ := h s₀ h₀
  have u0 : ⇑u₀ ≠ 0 := fun z => by simpa [z, co_zero, κ₁, gA, y1, y0, n₀] using c y
  obtain ⟨φ, g1, g2, g3⟩ := (X.full.choose_spec.least _ (gen_stable a) ((Submodule.ne_bot_iff _).2 ⟨_, GOne.self, u0⟩) _).2 le_rfl
  obtain ⟨ν, n1, rfl⟩ := gen_iff.1 g1
  have e (s) (u : AdelicBoundedContinuous ℚ (m + 1)) (c : ∀ g, co 1 0 (⇑u) g = κ₁ g * Wf X.μ 1 L s (gA X.A X.τ g)) (g) : co 1 0 (act ν u) g = act ν κ₁ g * Wf X.μ 1 L s (gA X.A X.τ g) := by
    rw [RecurrencesAndSeparation_Lib_co.co_act (s_Rw_St_co1 _ _ _), act, act, Finsupp.sum_mul]
    exact Finsupp.sum_congr fun y hy => by simp [c, gA, n1 y hy, mul_assoc]
  have i (g x) : act ν κ₁ (g * jE x) = act ν κ₁ g := by rw [act_mul_infiniteEmbedding n1]; simp [κ₁, (C.jE _).1, mul_assoc]
  refine ⟨act ν κ₁, fun z => g2 (co_inj' (V_gen a g1) (.inl rfl) (funext fun g => by simp [e _ _ c, z, co_zero])), i, fun s hs => ?_⟩
  obtain ⟨u, a', b', c'⟩ := h s hs
  have w := V_gen a' (gen_iff.2 ⟨ν, n1, rfl⟩)
  refine ⟨_, mem_lev.2 ⟨w, fun v ϖ t x p r => congrFun (co_inj' (V_tr w _) w (funext fun g => ?_))⟩, ModelOfLevel.SmA_act_of_ginf_eq_one _ C b' ν n1, e s u c'⟩
  have := co_tr 1 0 (act ν u₀) (finitePlaceEmbedding v x) (g * jE (glInfiniteComponent g)⁻¹)
  simp only [g3 v ϖ t x p r, e _ _ c, mul_assoc, ← mul_infGroupEmbedding_comm (C.jF v x).1] at this
  rw [← mul_assoc, i, i] at this
  rw [co_tr, e _ _ c', e _ _ c']
  simp_all [gA, (C.jF v x).1, (C.jE _).1]

theorem model {L M 𝒰} (cs : IsClosedInvariantFormSpace F.f M 𝒰) (md : HasPrincipalSeriesWhittakerModel X.μ X.A 1 (fun _ => L) 𝒰) : ∃ T, Model X L T := by
  have C := adelicAnalysis_aux_three_holds ℚ (m + 1)
  have K := s_JacquetFunctionals_St_k1d ℝ (m + 1) L
  obtain ⟨κ, κ0, i, h⟩ := new X cs md
  obtain ⟨s₀, h₀, n₀⟩ := s_ArchimedeanParameters_St_nz2 ℝ X.μ X.sd (m + 1) 1 L one_ne_zero
  have z : (0 : GL (Fin (m + 1)) ℝ → ℂ) ∈ NormalisedPrincipalSeries L := by simpa using (K _ _ h₀ h₀).1 (-1)
  let I : Submodule ℂ (GL (Fin (m + 1)) ℝ → ℂ) := ⟨⟨⟨NormalisedPrincipalSeries L, fun a b => by simpa using (K _ _ a b).1 1⟩, z⟩, fun c _ a => by simpa using (K _ _ a z).1 c⟩
  choose t t1 t2 t3 using fun s : I => h s s.2
  have l (c : ℂ) (s s' : I) : t (c • s + s') = c • t s + t s' := co_inj' (t1 _).1 (add_mem (Submodule.smul_mem _ c (t1 _)) (t1 _)).1 (funext fun g => by
    rw [co_lin (t1 _).1 (t1 _).1, Pi.add_apply, Pi.smul_apply, t3, t3, t3, ← mul_smul_comm, ← mul_add, Wf, Wf, Wf, ← map_smul, ← map_add]; rfl)
  have l0 : t 0 = 0 := by simpa using l (-1) 0 0
  obtain ⟨T, hT⟩ := LinearMap.exists_extend (K := ℂ) ⟨⟨t, fun s s' => by simpa using l 1 s s'⟩, fun c s => by simpa [l0] using l c s 0⟩
  replace h : ∀ s ∈ NormalisedPrincipalSeries L, (T s ∈ lev F X.𝔠 ∧ IsSmoothAtInfinity₄ X.A (T s)) ∧ ∀ g, co 1 0 (T s) g = κ g * Wf X.μ 1 L s (gA X.A X.τ g) := fun s hs => by
    rw [show T s = t ⟨s, hs⟩ from LinearMap.congr_fun hT ⟨s, hs⟩]; exact ⟨⟨t1 _, t2 _⟩, t3 _⟩
  have tr : ∀ s ∈ NormalisedPrincipalSeries L, ∀ x, (fun g => T s (g * jE x)) = T fun y => s (y * X.A.gI X.τ x) := fun s hs x =>
    have b := h _ ((K _ _ hs hs).2.2.2.2 (X.A.gI X.τ x))
    co_inj' (V_tr (h s hs).1.1.1 _) b.1.1.1 (funext fun g => by simp [co_tr, b.2, (h s hs).2, wf_tr, i, gA, (C.jE _).1])
  have ne : ∀ s ∈ NormalisedPrincipalSeries L, Wf X.μ 1 L s ≠ 0 → T s ≠ 0 := fun s hs n e => by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 n
    obtain ⟨y, hy⟩ := Function.ne_iff.1 κ0
    have := (h s hs).2 (y * jE ((glInfiniteComponent y)⁻¹ * X.A.infinitePlaceEmbedding₃ X.τ x))
    rw [i] at this
    simp_all [co_zero, gA, (C.jE _).1, placeProjection_placeInclusion]
  refine ⟨T, fun s hs => (h s hs).1, fun s hs x g => ?_, ne, fun ψ a ψ0 => ?_, fun s hs s' hs' ν b u c e e' => co_inj c (h s' hs').1.1.1 (funext fun g => ?_)⟩
  · simpa only [j_eq, placeProjection_placeInclusion] using congrFun (tr s hs (X.A.infinitePlaceEmbedding₃ X.τ x)) g
  · obtain ⟨b, c⟩ := mem_lev.1 (h s₀ h₀).1.1
    obtain ⟨x, hx⟩ := orth X.full.choose_spec.dimension (b.resolve_left (ne _ h₀ (Function.ne_iff.2 ⟨1, n₀⟩))) c (a.1.resolve_left ψ0) (mem_lev.1 a).2
    exact ⟨_, (K _ _ h₀ h₀).2.2.2.2 _, tr _ h₀ x ▸ hx⟩
  · simp [e, e', (h s hs).2, (h s' hs').2, ← integral_const_mul, j_eq, i, gA, (C.jE _).1, placeProjection_placeInclusion, mul_left_comm]

end GeneralLinearForms.Least.SphericalNewform
