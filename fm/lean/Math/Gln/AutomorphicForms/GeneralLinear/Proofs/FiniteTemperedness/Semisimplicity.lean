import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.Irreducibility
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InvariantPairing.SimpleSubmodule
import Gln.AutomorphicForms.GeneralLinear.FiniteTemperedness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.Semisimplicity₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LevelMeanOnSpan GeneralLinearForms.Proofs₂.LocalZetaSimpleSpan

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem semisimple_of₂ {v : Pl k} {M : (Ad k)ˣ} {φ ψ : G k n → ℂ} (h : IsSimpleVector v M φ) (hψ : ψ ∈ LevelPartOfTranslateSpan v M φ) : IsSimpleVector v M ψ :=
  ⟨hψ.2, fun χ hχ h0 => translateSpan_le_of_mem {v} χ φ (h.2 χ ⟨translateSpan_le_of_mem {v} φ ψ hψ.1 hχ.1, hχ.2⟩ h0) hψ.1⟩

theorem perp {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (b : E → E →ₗ[ℂ] ℂ) (hs : ∀ x y, conj (b x y) = b y x) (U : Submodule ℂ E) (hU : U ≠ ⊤) :
    ∃ x, x ≠ 0 ∧ ∀ u ∈ U, b u x = 0 := by
  let β := Module.finBasis ℂ U
  obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi fun i => b (β i)) (by simpa using Submodule.finrank_lt hU))
  refine ⟨x, h0, fun u hu => ?_⟩
  have : (b x).comp U.subtype = 0 := β.ext fun i => by
    have : b (β i) x = 0 := congrFun (LinearMap.mem_ker.1 hx) i
    show b x (β i) = 0
    rw [← hs, this, map_zero]
  have e : b x u = 0 := LinearMap.congr_fun this ⟨u, hu⟩
  rw [← hs, e, map_zero]

theorem main : WhittakerRays.LevelVectorsFiniteDimensional → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.St_cau → LocalZetaFunction.St_pi → LocalZetaFunction.St_eM → LocalZetaFunction.SimpleVectorExists → LocalZetaFunction.WhittakerFactorsAtPlace → LocalZetaFunction.FactorizationUnderCharacterScaling → FiniteTemperedness.LevelVectorSumOfSimpleVectors := by
  intro hadm1 hclsp hcau hpi heM hsmp hfk1 hfkc k _ _ _ v f φ M hCl hM1 hLev
  have hfd : FiniteDimensional ℂ (emSub v M φ) := by
    have h1 := hadm1 k f φ {v} M hCl
    have h2 : {ψ | ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) M ψ} = (emSub v M φ : Set (G k f.n → ℂ)) := by
      ext ψ; simp only [Finset.coe_singleton]; rfl
    rw [h2, Submodule.span_eq] at h1
    exact h1
  obtain ⟨ω, hω, hAu⟩ := hcau k f φ {v} hCl
  obtain ⟨p1, p2, -, -⟩ := matrixCoefficient_one_sesquilinear hpi f.pos ω hω (spn {v} φ) hAu
  let b : emSub v M φ → emSub v M φ →ₗ[ℂ] ℂ := fun y =>
    { toFun := fun x => TranslatedInnerProduct x.1 y.1 1, map_add' := fun x x' => p1 _ _ _ x.2.1 x'.2.1 y.2.1, map_smul' := fun c x => p2 c _ _ x.2.1 y.2.1 }
  have hU : Submodule.span ℂ {x : emSub v M φ | IsSimpleVector v M x.1} = ⊤ := by
    by_contra hn
    obtain ⟨χ, h0, hχ⟩ := perp b (fun x y => by
      show conj (TranslatedInnerProduct y.1 x.1 1) = TranslatedInnerProduct x.1 y.1 1
      simpa using (hpi k f.n ω y.1 y.1 x.1 f.pos hω (hAu _ y.2.1) (hAu _ y.2.1) (hAu _ x.2.1)).2.2.1 1) _ hn
    have h0' : χ.1 ≠ 0 := fun e => h0 (Subtype.ext e)
    obtain ⟨ψ, hψ, hψ0, hS⟩ := hsmp k v f χ.1 M (hclsp k f φ _ {v} hCl χ.2.1 h0') χ.2.2
    have l1 : spn {v} χ.1 ≤ spn {v} φ := translateSpan_le_of_mem {v} φ _ χ.2.1
    have l2 : spn {v} ψ ≤ spn {v} φ := translateSpan_le_of_mem {v} φ _ (l1 hψ.1)
    have g0 : ∀ a ∈ spn {v} ψ, TranslatedInnerProduct χ.1 a 1 = 0 := by
      intro a ha
      obtain ⟨a', ha', hP⟩ := heM k v f ψ M ω (hclsp k f φ _ {v} hCl (l1 hψ.1) hψ0) hM1 a ha
      rw [hP χ.1 (hAu _ χ.2.1) (hAu a (l2 ha)) hω χ.2.2]
      exact hχ ⟨a', l2 ha'.1, ha'.2⟩ (Submodule.subset_span (semisimple_of₂ hS ha'))
    have h1 : ∀ a ∈ spn {v} χ.1, TranslatedInnerProduct a ψ 1 = 0 := by
      intro a ha
      refine Submodule.span_induction (p := fun a _ => TranslatedInnerProduct a ψ 1 = 0) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨y, hy, rfl⟩
        have hyi : IsTrivialOffPlaces {v} y⁻¹ := ⟨by rw [map_inv, hy.1, inv_one], fun u hu => by rw [map_inv, hy.2 u hu, inv_one]⟩
        have hb : (fun g => ψ (g * y⁻¹)) ∈ spn {v} ψ := Submodule.subset_span ⟨y⁻¹, hyi, rfl⟩
        have := (hpi k f.n ω χ.1 χ.1 (fun g => ψ (g * y⁻¹)) f.pos hω (hAu _ χ.2.1) (hAu _ χ.2.1) (hAu _ (l2 hb))).2.2.2.2.2 y 1
        simp only [mul_one, mul_inv_cancel, mul_inv_cancel_right] at this
        rw [this]; exact g0 _ hb
      · simp [TranslatedInnerProduct, per]
      · intro a a' ha ha' e e'
        rw [p1 a a' ψ (l1 ha) (l1 ha') (l1 hψ.1), e, e', add_zero]
      · intro c a ha e
        rw [p2 c a ψ (l1 ha) (l1 hψ.1), e, mul_zero]
    exact hψ0 ((hpi k f.n ω ψ ψ ψ f.pos hω (hAu ψ (l1 hψ.1)) (hAu ψ (l1 hψ.1)) (hAu ψ (l1 hψ.1))).2.2.2.2.1 (h1 ψ hψ.1))
  have key : ∀ x : emSub v M φ, ∃ l : List (G k f.n → ℂ), l.sum = x.1 ∧ ∀ y ∈ l, y ≠ 0 ∧ y ∈ spn {v} φ ∧ IsSimpleVector v M y := fun x => by
    have hx : x ∈ Submodule.span ℂ {x : emSub v M φ | IsSimpleVector v M x.1} := hU ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x h =>
      by_cases e : x.1 = 0
      · exact ⟨[], e.symm, by simp⟩
      · exact ⟨[x.1], by simp, by simpa using ⟨by simpa using e, x.2.1, h⟩⟩
    | zero => exact ⟨[], rfl, by simp⟩
    | add x y _ _ h h' =>
      obtain ⟨l, a, b⟩ := h
      obtain ⟨l', a', b'⟩ := h'
      exact ⟨l ++ l', by rw [List.sum_append, a, a']; rfl, fun y hy => (List.mem_append.1 hy).elim (b y) (b' y)⟩
    | smul c x _ h =>
      obtain ⟨l, a, b⟩ := h
      by_cases e : c = 0
      · exact ⟨[], by simp [e], by simp⟩
      refine ⟨l.map (c • ·), by rw [← List.smul_sum, a]; rfl, fun y hy => ?_⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact ⟨smul_ne_zero e (b z hz).1, Submodule.smul_mem _ _ (b z hz).2.1, semisimple_of₂ (b z hz).2.2 ((emSub v M z).smul_mem c ⟨self_mem_translateSpan {v} z, (b z hz).2.2.1⟩)⟩
  obtain ⟨l, a, hl⟩ := key ⟨φ, self_mem_translateSpan {v} φ, hLev⟩
  refine ⟨l.length, fun r => l[r.1], by rw [Fin.sum_univ_getElem, a], fun r => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hl l[r.1] (List.getElem_mem _)
  have hC := hclsp k f φ _ {v} hCl b2 b1
  refine ⟨hC, b3, fun c hc => ?_⟩
  obtain ⟨w, κ, hF⟩ := hfk1 k v f _ M hC hM1 b3
  exact hfkc k v f.n c _ w κ hc hC.1.cont (fun γ g _ => hC.1.inv γ g) hF

end GeneralLinearForms.Proofs₂.Semisimplicity₂
