import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.MatrixCoefficientIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantPairingSchurLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

section
variable (hpi : St_pi) (hn : 0 < n) (ω : (Ad k)ˣ → ℂ) (hω : ∀ z, ‖ω z‖ = 1) (W : Submodule ℂ (G k n → ℂ)) (hW : ∀ a ∈ W, Au ω a)
include hpi hn hω hW

theorem matrixCoefficient_smul_add_left {a a' b : G k n → ℂ} (ha : a ∈ W) (ha' : a' ∈ W) (hb : b ∈ W) (c : ℂ) (y : G k n) : TranslatedInnerProduct (c • a + a') b y = c * TranslatedInnerProduct a b y + TranslatedInnerProduct a' b y :=
  congrFun ((hpi k n ω a a' b hn hω (hW a ha) (hW a' ha') (hW b hb)).2.1 c) y

theorem cj {a b : G k n → ℂ} (ha : a ∈ W) (hb : b ∈ W) (y : G k n) : conj (TranslatedInnerProduct a b y) = TranslatedInnerProduct b a y⁻¹ :=
  (hpi k n ω a a b hn hω (hW a ha) (hW a ha) (hW b hb)).2.2.1 y

theorem matrixCoefficient_smul_add_right {a b b' : G k n → ℂ} (ha : a ∈ W) (hb : b ∈ W) (hb' : b' ∈ W) (c : ℂ) (y : G k n) : TranslatedInnerProduct a (c • b + b') y = conj c * TranslatedInnerProduct a b y + TranslatedInnerProduct a b' y := by
  have hB : c • b + b' ∈ W := W.add_mem (W.smul_mem c hb) hb'
  have h1 := cj hpi hn ω hω W hW hB ha y⁻¹
  rw [inv_inv, matrixCoefficient_smul_add_left hpi hn ω hω W hW hb hb' ha, map_add, map_mul, cj hpi hn ω hω W hW hb ha, cj hpi hn ω hω W hW hb' ha, inv_inv] at h1
  exact h1.symm

theorem zero1 {b : G k n → ℂ} (hb : b ∈ W) (y : G k n) : TranslatedInnerProduct 0 b y = 0 := by
  have := matrixCoefficient_smul_add_left hpi hn ω hω W hW W.zero_mem W.zero_mem hb 1 y
  simp at this; exact this

theorem zero2 {a : G k n → ℂ} (ha : a ∈ W) (y : G k n) : TranslatedInnerProduct a 0 y = 0 := by
  have := matrixCoefficient_smul_add_right hpi hn ω hω W hW ha W.zero_mem W.zero_mem 1 y
  simp at this; exact this

theorem matrixCoefficient_add_left {a a' b : G k n → ℂ} (ha : a ∈ W) (ha' : a' ∈ W) (hb : b ∈ W) (y : G k n) : TranslatedInnerProduct (a + a') b y = TranslatedInnerProduct a b y + TranslatedInnerProduct a' b y := by
  have := matrixCoefficient_smul_add_left hpi hn ω hω W hW ha ha' hb 1 y
  simpa using this

theorem matrixCoefficient_smul_left {a b : G k n → ℂ} (ha : a ∈ W) (hb : b ∈ W) (c : ℂ) (y : G k n) : TranslatedInnerProduct (c • a) b y = c * TranslatedInnerProduct a b y := by
  have := matrixCoefficient_smul_add_left hpi hn ω hω W hW ha W.zero_mem hb c y
  rw [add_zero, zero1 hpi hn ω hω W hW hb, add_zero] at this; exact this

theorem matrixCoefficient_sum_right {ι : Type} (s : Finset ι) (c : ι → ℂ) (b : ι → G k n → ℂ) (hb : ∀ i, b i ∈ W) {a : G k n → ℂ} (ha : a ∈ W) (y : G k n) :
    TranslatedInnerProduct a (∑ i ∈ s, c i • b i) y = ∑ i ∈ s, conj (c i) * TranslatedInnerProduct a (b i) y := by
  induction s using Finset.induction_on with
  | empty => simpa using zero2 hpi hn ω hω W hW ha y
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, matrixCoefficient_smul_add_right hpi hn ω hω W hW ha (hb j) (W.sum_mem fun i _ => W.smul_mem _ (hb i)), ih]

theorem eq_zero_of_matrixCoefficient_self_one {a : G k n → ℂ} (ha : a ∈ W) (h : TranslatedInnerProduct a a 1 = 0) : a = 0 :=
  (hpi k n ω a a a hn hω (hW a ha) (hW a ha) (hW a ha)).2.2.2.2.1 h

theorem eig (E : Submodule ℂ (G k n → ℂ)) (hE : E ≤ W) [FiniteDimensional ℂ E] [Nontrivial E] (y : G k n) :
    ∃ (l : ℂ) (ψ : G k n → ℂ), ψ ∈ E ∧ ψ ≠ 0 ∧ ∀ b ∈ E, TranslatedInnerProduct ψ b y = l * TranslatedInnerProduct ψ b 1 := by
  let bs := Module.finBasis ℂ E
  have hbs : ∀ j, ((bs j : E) : G k n → ℂ) ∈ W := fun j => hE (bs j).2
  let Gm : G k n → E →ₗ[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := fun y =>
    { toFun := fun a j => TranslatedInnerProduct (a : G k n → ℂ) (bs j) y
      map_add' := fun a a' => funext fun j => matrixCoefficient_add_left hpi hn ω hω W hW (hE a.2) (hE a'.2) (hbs j) y
      map_smul' := fun c a => funext fun j => matrixCoefficient_smul_left hpi hn ω hω W hW (hE a.2) (hbs j) c y }
  have hrep : ∀ (a : E) (b : E) (y : G k n), TranslatedInnerProduct (a : G k n → ℂ) b y = ∑ j, conj (bs.repr b j) * Gm y a j := fun a b y => by
    have : (b : G k n → ℂ) = ∑ j, bs.repr b j • ((bs j : E) : G k n → ℂ) := by
      have h := congrArg (Subtype.val) (bs.sum_repr b)
      rw [← h, Submodule.coe_sum]
      rfl
    rw [this, matrixCoefficient_sum_right hpi hn ω hω W hW _ _ _ hbs (hE a.2)]
    rfl
  have hinj : Function.Injective (Gm 1) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have : TranslatedInnerProduct (a : G k n → ℂ) a 1 = 0 := by rw [hrep a a 1, ha]; simp
    exact Subtype.ext (eq_zero_of_matrixCoefficient_self_one hpi hn ω hω W hW (hE a.2) this)
  let e := LinearMap.linearEquivOfInjective (Gm 1) hinj (by simp)
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((e.symm : _ →ₗ[ℂ] E).comp (Gm y))
  obtain ⟨ψ, hψ⟩ := hl.exists_hasEigenvector
  have h1 : e.symm (Gm y ψ) = l • ψ := Module.End.mem_eigenspace_iff.1 hψ.1
  have h2 : Gm y ψ = l • Gm 1 ψ := by
    have := congrArg e h1
    rw [LinearEquiv.apply_symm_apply, map_smul] at this
    exact this
  refine ⟨l, ψ, ψ.2, fun h => hψ.2 (Subtype.ext h), fun b hb => ?_⟩
  rw [hrep ψ ⟨b, hb⟩ y, hrep ψ ⟨b, hb⟩ 1, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

end

end GeneralLinearForms.Proofs₂.InvariantPairingSchurLemma
