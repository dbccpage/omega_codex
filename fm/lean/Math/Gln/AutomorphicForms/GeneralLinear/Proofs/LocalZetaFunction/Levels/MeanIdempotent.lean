import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Classes.SpanClosure
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.RankOneKernel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelMeanIdempotent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.MultiplicityOneKernelFactorization GeneralLinearForms.Proofs₂.LocalZetaClassSpan GeneralLinearForms.Proofs₂.ClassClosureUnderAction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def automorphicSubmodule (ω : (Ad k)ˣ → ℂ) : Submodule ℂ (G k n → ℂ) where
  carrier := {a | Au ω a}
  add_mem' := by
    rintro a b ⟨⟨ca, Ca, ha⟩, ia, za⟩ ⟨⟨cb, Cb, hb⟩, ib, zb⟩
    refine ⟨⟨ca.add cb, Ca + Cb, fun g => (norm_add_le _ _).trans (add_le_add (ha g) (hb g))⟩, fun γ g hγ => ?_, fun z g => ?_⟩
    · show a _ + b _ = a g + b g
      rw [ia γ g hγ, ib γ g hγ]
    · show a _ + b _ = ω z * (a g + b g)
      rw [za, zb]; ring
  zero_mem' := ⟨⟨continuous_zero, 0, fun g => by simp⟩, fun γ g _ => rfl, fun z g => by simp⟩
  smul_mem' := by
    rintro c a ⟨⟨ca, Ca, ha⟩, ia, za⟩
    refine ⟨⟨ca.const_smul c, ‖c‖ * Ca, fun g => by show ‖c • a g‖ ≤ _; rw [norm_smul]; exact mul_le_mul_of_nonneg_left (ha g) (norm_nonneg _)⟩, fun γ g hγ => ?_, fun z g => ?_⟩
    · show c • a _ = c • a g
      rw [ia γ g hγ]
    · show c • a _ = ω z * (c • a g)
      rw [za, smul_eq_mul, smul_eq_mul]; ring

theorem automorphic_translate {ω : (Ad k)ˣ → ℂ} {a : G k n → ℂ} (h : Au ω a) (y : G k n) : Au ω fun g => a (g * y) := by
  obtain ⟨⟨ca, Ca, ha⟩, ia, za⟩ := h
  refine ⟨⟨ca.comp (continuous_mul_const y), Ca, fun g => ha _⟩, fun γ g hγ => ?_, fun z g => ?_⟩
  · show a (rat γ * g * y) = a (g * y)
    rw [mul_assoc]; exact ia γ _ hγ
  · show a (blockScalarDiagonal n z * g * y) = ω z * a (g * y)
    rw [mul_assoc]; exact za z _

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → LevelIffLocalLevel → St_pi → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → ClassAdmissibility.St_eM → LocalZetaFunction.St_eM := by
  intro _ hcmp _ hpi _ _ _ _ _ _ _ heM k _ _ _ v f φ M ω hCl _ b hb
  obtain ⟨-, -, M₀, -, hL₀⟩ := id hCl
  obtain ⟨μ, hμ, rfl⟩ := exists_act_eq_of_mem_translateSpan {v} φ b hb
  obtain ⟨M'', -, hL''⟩ := lvl_univ (hcmp k f.n) M₀ μ fun y hy => (hμ y hy).1
  have hLb : Lev {v} M'' (WhittakerRays.act μ φ) := fun y g hy => hL'' φ hL₀ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  obtain ⟨ε, hε, h1, h2⟩ := heM k f.n {v} M M''
  simp only [Finset.coe_singleton] at hε h1 h2
  have hεOn : ∀ y ∈ ε.support, IsTrivialOffPlaces {v} y := fun y hy => ⟨Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (hε y hy).1)), by simpa only [Finset.coe_singleton] using (hε y hy).2.1⟩
  refine ⟨WhittakerRays.act ε (WhittakerRays.act μ φ), ⟨act_mem_translateSpan {v} φ _ hb ε hεOn, (h1 _ hLb).1⟩, fun a ha hbA hω hLa => ?_⟩
  obtain ⟨-, -, p3, p4⟩ := matrixCoefficient_one_sesquilinear hpi f.pos ω hω (automorphicSubmodule ω) fun x hx => hx
  have hsum : ∑ y ∈ ε.support, ε y = 1 := by
    have := congrFun (h2 (fun _ => 1) fun y g _ => rfl) 1
    simpa [WhittakerRays.act, Finsupp.sum] using this
  have hterm : ∀ y ∈ ε.support, TranslatedInnerProduct a (fun g => WhittakerRays.act μ φ (g * y)) 1 = TranslatedInnerProduct a (WhittakerRays.act μ φ) 1 := by
    intro y hy
    have ea : (fun g => a (g * y⁻¹)) = a := by
      funext g
      have := hLa y (g * y⁻¹) (hε y hy)
      rw [inv_mul_cancel_right] at this
      exact this.symm
    have := (hpi k f.n ω (fun g => a (g * y⁻¹)) a (WhittakerRays.act μ φ) f.pos hω (automorphic_translate ha _) ha hbA).2.2.2.2.2 y 1
    simp only [mul_one, mul_inv_cancel, mul_inv_cancel_right] at this
    rw [this, ea]
  have hs2 : ∀ s : Finset (G k f.n), TranslatedInnerProduct a (∑ y ∈ s, ε y • fun g => WhittakerRays.act μ φ (g * y)) 1 = ∑ y ∈ s, conj (ε y) * TranslatedInnerProduct a (fun g => WhittakerRays.act μ φ (g * y)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [TranslatedInnerProduct, per]
    | insert y s hy ih =>
      rw [Finset.sum_insert hy, Finset.sum_insert hy, ← ih]
      have m1 : (fun g => WhittakerRays.act μ φ (g * y)) ∈ automorphicSubmodule (n := f.n) ω := automorphic_translate hbA y
      have m2 : (∑ x ∈ s, ε x • fun g => WhittakerRays.act μ φ (g * x)) ∈ automorphicSubmodule (n := f.n) ω := Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (automorphic_translate hbA x)
      rw [p3 _ _ _ ha (Submodule.smul_mem _ _ m1) m2, p4 _ _ _ ha m1]
  have eb : WhittakerRays.act ε (WhittakerRays.act μ φ) = ∑ y ∈ ε.support, ε y • fun g => WhittakerRays.act μ φ (g * y) := by
    funext g
    conv_lhs => unfold WhittakerRays.act
    rw [Finsupp.sum, Finset.sum_apply]; rfl
  rw [eb, hs2, Finset.sum_congr rfl fun y hy => by rw [hterm y hy], ← Finset.sum_mul, ← map_sum, hsum, map_one, one_mul]

end GeneralLinearForms.Proofs₂.LevelMeanIdempotent
