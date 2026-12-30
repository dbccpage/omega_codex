import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.MeanIdempotent
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.CommutingOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalCommonLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalLevelBound GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.MultiplicityOneKernelFactorization GeneralLinearForms.Proofs₂.LevelMeanIdempotent GeneralLinearForms.Proofs₂.SphericalHeckeTranslates

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem lvl (C : AdelicGLComponentProperties k n) (S : Set (Pl k)) (M₀ : (Ad k)ˣ) (ν : G k n →₀ ℂ) : ∃ M, ∀ F : G k n → ℂ, Lev S M₀ F → Lev S M (WhittakerRays.act ν F) := by
  have hN := C.opn 1 M₀ one_pos
  have hU : (⋂ y ∈ ν.support, {κ : G k n | y⁻¹ * κ * y ∈ {z : G k n | Near Set.univ 1 M₀ z}}) ∈ 𝓝 (1 : G k n) := by
    refine (Filter.biInter_finset_mem ν.support).2 fun y _ => ?_
    have c : Continuous fun κ : G k n => y⁻¹ * κ * y := (continuous_const.mul continuous_id).mul continuous_const
    exact c.continuousAt.preimage_mem_nhds (by simpa using hN)
  obtain ⟨ε₁, M, hε, hM, h⟩ := C.nhd' _ hU
  refine ⟨M, fun F hF κ g hκ => ?_⟩
  unfold WhittakerRays.act
  refine Finsupp.sum_congr fun y hy => ?_
  have m : Near Set.univ 1 M₀ (y⁻¹ * κ * y) := Set.mem_iInter₂.1 (h κ ⟨hκ.1.trans hε.le, fun w hw => absurd (Set.mem_univ w) hw, hκ.2.2⟩) y hy
  have z : Near S 0 M₀ (y⁻¹ * κ * y) := by
    refine ⟨?_, fun w hw => ?_, m.2.2⟩
    · rw [map_mul, map_mul, GeneralLinearForms.Proofs₂.AdjointIdempotent.infinitePart_eq_one_of_near_zero hκ, mul_one, map_inv, inv_mul_cancel]; simp
    · rw [map_mul, map_mul, hκ.2.1 w hw, mul_one, map_inv, inv_mul_cancel]
  have := hF _ (g * y) z
  rw [← this]
  congr 2
  group

theorem On_of_mem_support_cv {S : Finset (Pl k)} {μ μ' : G k n →₀ ℂ} (h : ∀ y ∈ μ.support, IsTrivialOffPlaces S y) (h' : ∀ y ∈ μ'.support, IsTrivialOffPlaces S y) : ∀ y ∈ (cv μ μ').support, IsTrivialOffPlaces S y := by
  intro y hy
  obtain ⟨a, ha, hy⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hy)
  obtain ⟨b, hb, hy⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hy)
  have : y = a * b := by simpa using Finsupp.support_single_subset hy
  rw [this]
  exact GeneralLinearForms.Proofs₂.AdjointIdempotent.on_mul (h a ha) (h' b hb)

theorem act_s1 {H : Type} [Group H] (x : H) (F : H → ℂ) : WhittakerRays.act (Finsupp.single x 1) F = fun g => F (g * x) := by
  funext g
  simp [WhittakerRays.act]

theorem act_z {H : Type} [Group H] (μ : H →₀ ℂ) : WhittakerRays.act μ (0 : H → ℂ) = 0 := by
  funext g
  simp [WhittakerRays.act]

theorem main : ConverseTheoremPreliminaries.St_base → WhittakerRays.LevelAnnihilatorDependsOnClass → LocalZetaFunction.St_cau → LocalZetaFunction.St_pi → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ModulusWithGivenComponent → ClassAdmissibility.St_eM → St_adm := by
  intro hb hadm hcau hpi _ _ heM k _ _ _ _ v f φ ψ M ν hφ hψ hν hkill hLψ
  obtain ⟨ω, hω, hAu⟩ := hcau k f ψ {v} hψ
  obtain ⟨p1, p2, -, -⟩ := matrixCoefficient_one_sesquilinear hpi f.pos ω hω (automorphicSubmodule ω) fun x hx => hx
  have hψm : ψ ∈ spn {v} ψ := Submodule.subset_span ⟨1, ⟨map_one _, fun w _ => map_one _⟩, by simp⟩
  have aψ : Au ω ψ := hAu ψ hψm
  have A : ∀ ν' : G k f.n →₀ ℂ, (∀ y ∈ ν'.support, IsTrivialOffPlaces {v} y) → (∀ φ' ∈ LevelPartOfTranslateSpan v M φ, WhittakerRays.act ν' φ' = 0) → TranslatedInnerProduct (WhittakerRays.act ν' ψ) ψ 1 = 0 := by
    intro ν' hν' hk
    obtain ⟨M', hM'⟩ := lvl (hb.cmp k f.n) {v} M ν'
    obtain ⟨ε, hε, h1, h2⟩ := heM k f.n {v} M M'
    simp only [Finset.coe_singleton] at hε h1 h2
    have hεOn : ∀ y ∈ ε.support, IsTrivialOffPlaces {v} y := fun y hy => ⟨GeneralLinearForms.Proofs₂.AdjointIdempotent.infinitePart_eq_one_of_near_zero (hε y hy), by simpa only [Finset.coe_singleton] using (hε y hy).2.1⟩
    have h0 : WhittakerRays.act ε (WhittakerRays.act ν' ψ) = 0 := by
      rw [← act_convolution₄]
      refine hadm k v f φ ψ M (cv ε ν') hφ hψ (On_of_mem_support_cv hεOn hν') (fun F hF => ?_) (fun φ' m l => ?_) hLψ
      · rw [act_convolution₄]; exact (h1 _ (hM' F hF)).1
      · rw [act_convolution₄, hk φ' ⟨m, l⟩, act_z]
    have ab : Au ω (WhittakerRays.act ν' ψ) := hAu _ (act_mem_translateSpan {v} ψ ψ hψm ν' hν')
    have hsum : ∑ y ∈ ε.support, ε y = 1 := by
      have := congrFun (h2 (fun _ => 1) fun y g _ => rfl) 1
      simpa [WhittakerRays.act, Finsupp.sum] using this
    have hterm : ∀ y ∈ ε.support, TranslatedInnerProduct (fun g => WhittakerRays.act ν' ψ (g * y)) ψ 1 = TranslatedInnerProduct (WhittakerRays.act ν' ψ) ψ 1 := by
      intro y hy
      have e : (fun g => ψ (g * y)) = ψ := funext fun g => hLψ y g (hε y hy)
      have := (hpi k f.n ω (WhittakerRays.act ν' ψ) ψ ψ f.pos hω ab aψ aψ).2.2.2.2.2 y 1
      rwa [e, mul_one, mul_inv_cancel] at this
    have hs : ∀ s : Finset (G k f.n), TranslatedInnerProduct (∑ y ∈ s, ε y • fun g => WhittakerRays.act ν' ψ (g * y)) ψ 1 = ∑ y ∈ s, ε y * TranslatedInnerProduct (fun g => WhittakerRays.act ν' ψ (g * y)) ψ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using p2 0 ψ ψ aψ aψ
      | insert y s hy ih =>
        rw [Finset.sum_insert hy, Finset.sum_insert hy, ← ih]
        have m1 : (fun g => WhittakerRays.act ν' ψ (g * y)) ∈ automorphicSubmodule (n := f.n) ω := automorphic_translate ab y
        have m2 : (∑ x ∈ s, ε x • fun g => WhittakerRays.act ν' ψ (g * x)) ∈ automorphicSubmodule (n := f.n) ω := Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (automorphic_translate ab x)
        rw [p1 _ _ _ (Submodule.smul_mem _ _ m1) m2 aψ, p2 _ _ _ m1 aψ]
    have eb : WhittakerRays.act ε (WhittakerRays.act ν' ψ) = ∑ y ∈ ε.support, ε y • fun g => WhittakerRays.act ν' ψ (g * y) := by
      funext g
      conv_lhs => unfold WhittakerRays.act
      rw [Finsupp.sum, Finset.sum_apply]; rfl
    have := hs ε.support
    rw [← eb, h0, Finset.sum_congr rfl fun y hy => by rw [hterm y hy], ← Finset.sum_mul, hsum, one_mul] at this
    rw [← this]
    simpa using p2 0 ψ ψ aψ aψ
  have hu : WhittakerRays.act ν ψ ∈ spn {v} ψ := act_mem_translateSpan {v} ψ ψ hψm ν hν
  have au : Au ω (WhittakerRays.act ν ψ) := hAu _ hu
  have B : ∀ a ∈ spn {v} ψ, TranslatedInnerProduct a (WhittakerRays.act ν ψ) 1 = 0 := by
    intro a ha
    refine Submodule.span_induction (p := fun a _ => Au ω a ∧ TranslatedInnerProduct a (WhittakerRays.act ν ψ) 1 = 0) ?_ ?_ ?_ ?_ ha |>.2
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨automorphic_translate aψ y, ?_⟩
      have hy' := GeneralLinearForms.Proofs₂.AdjointIdempotent.on_inv hy
      have s1 : ∀ z ∈ (Finsupp.single y⁻¹ (1 : ℂ)).support, IsTrivialOffPlaces {v} z := fun z hz => by
        have : z = y⁻¹ := by simpa using Finsupp.support_single_subset hz
        rw [this]; exact hy'
      have a0 := A (cv (Finsupp.single y⁻¹ 1) ν) (On_of_mem_support_cv s1 hν) fun φ' h => by rw [act_convolution₄, hkill φ' h, act_z]
      rw [act_convolution₄, act_s1] at a0
      have c := (hpi k f.n ω (fun g => WhittakerRays.act ν ψ (g * y⁻¹)) ψ ψ f.pos hω (automorphic_translate au _) aψ aψ).2.2.1 1
      rw [a0, map_zero, inv_one] at c
      have := (hpi k f.n ω (fun g => ψ (g * y)) ψ (WhittakerRays.act ν ψ) f.pos hω (automorphic_translate aψ y) aψ au).2.2.2.2.2 y⁻¹ 1
      simp only [mul_one, mul_inv_cancel, inv_mul_cancel_right] at this
      rw [← this, ← c]
    · exact ⟨(automorphicSubmodule (n := f.n) ω).zero_mem, by simpa using p2 0 ψ _ aψ au⟩
    · rintro a b _ _ ⟨h1, h2⟩ ⟨h3, h4⟩
      exact ⟨(automorphicSubmodule (n := f.n) ω).add_mem h1 h3, by rw [p1 _ _ _ h1 h3 au, h2, h4, add_zero]⟩
    · rintro c a _ ⟨h1, h2⟩
      exact ⟨(automorphicSubmodule (n := f.n) ω).smul_mem c h1, by rw [p2 _ _ _ h1 au, h2, mul_zero]⟩
  exact (hpi k f.n ω _ ψ ψ f.pos hω au aψ aψ).2.2.2.2.1 (B _ hu)

end GeneralLinearForms.Proofs₂.LocalCommonLevel
