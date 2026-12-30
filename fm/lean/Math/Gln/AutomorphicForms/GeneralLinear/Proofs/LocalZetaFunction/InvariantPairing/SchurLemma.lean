import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InvariantPairing.EigenvectorExistence
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.IwahoriEigenvectors.HeckeOperators
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantPairingSchurLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def LevelSubmodule (v : Pl k) (M : (Ad k)ˣ) (n : ℕ) : Submodule ℂ (G k n → ℂ) where
  carrier := {F | Lev {v} M F}
  add_mem' := fun {a b} ha hb y g hy => by simp only [Pi.add_apply, ha y g hy, hb y g hy]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c a ha y g hy => by simp only [Pi.smul_apply, ha y g hy]

theorem automorphic_rightTranslate {ω : (Ad k)ˣ → ℂ} {a : G k n → ℂ} (h : Au ω a) (y : G k n) : Au ω fun g => a (g * y) := by
  obtain ⟨⟨h1, C₀, h2⟩, h3, h4⟩ := h
  exact ⟨⟨h1.comp (continuous_mul_const y), C₀, fun g => h2 _⟩, fun γ g hγ => by
    show a (rat γ * g * y) = a (g * y)
    rw [mul_assoc]; exact h3 γ _ hγ, fun z g => by
    show a (blockScalarDiagonal n z * g * y) = ω z * a (g * y)
    rw [mul_assoc]; exact h4 z _⟩

theorem comm (C : AdelicGLComponentProperties k n) {v : Pl k} {x y : G k n} (hx : x ∈ OnG v n) (hy : gv v y = 1) : x * y = y * x := by
  refine C.ext _ _ (by rw [map_mul, map_mul, hx.1, one_mul, mul_one]) fun u => ?_
  rw [map_mul, map_mul]
  by_cases hu : u = v
  · subst hu; rw [hy, one_mul, mul_one]
  · rw [hx.2 u (by simpa using hu), one_mul, mul_one]

theorem span_le_of_mem (v : Pl k) {φ ψ : G k n → ℂ} (h : ψ ∈ spn {v} φ) : spn {v} ψ ≤ spn {v} φ := by
  rw [spn, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact translate_mem_translateSpan_singleton v φ (y := x) hx h

theorem main : AdelicAnalysis.St_bas → WhittakerRays.LevelVectorsFiniteDimensional → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.St_cau → LocalZetaFunction.St_pi → LocalZetaFunction.St_eM → LocalZetaFunction.LevelIffLocalLevel → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → AdelicAnalysis.AllIdeleLogNormProperties → LocalZetaFunction.St_schur := by
  intro hbas hadm1 hclsp hcau hpi heM hlevj hcmp _ _ _ _ _ _ _ _ k _ _ _ _ v f φ M hCl hM hSmp a ha b hb y hy
  have C := hcmp k f.n
  have hn := f.pos
  obtain ⟨ω, hω, hW⟩ := hcau k f φ {v} hCl
  let W := spn {v} φ
  let E : Submodule ℂ (G k f.n → ℂ) := W ⊓ LevelSubmodule v M f.n
  have hEW : E ≤ W := inf_le_left
  have hfd : FiniteDimensional ℂ E := by
    have h1 := hadm1 k f φ {v} M hCl
    rw [Finset.coe_singleton] at h1
    exact Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ Lev {v} M ψ}) fun x hx => Submodule.subset_span ⟨hx.1, hx.2⟩
  have hφW : φ ∈ W := Submodule.subset_span ⟨1, (OnG v f.n).one_mem, by simp⟩
  have hφE : φ ∈ E := ⟨hφW, hSmp.1⟩
  have hφ0 : φ ≠ 0 := hCl.choose.ne
  have hnt : Nontrivial E := ⟨⟨⟨φ, hφE⟩, 0, fun h => hφ0 (congrArg Subtype.val h)⟩⟩
  let y' : G k f.n := y * (finitePlaceEmbedding v (gv v y))⁻¹
  have hy' : gv v y' = 1 := by simp only [y', map_mul, map_inv, (C.jF v _).2.1, mul_inv_cancel]
  have hred : ∀ a b : G k f.n → ℂ, Lev {v} M a → TranslatedInnerProduct a b y = TranslatedInnerProduct a b y' := fun a b hl => by
    have h1 := (hlevj k v f.n M a).1 hl (gv v y) hy
    simp only [TranslatedInnerProduct]
    congr 1
    funext h
    rw [← h1 (h * y')]
    simp only [y', mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨l, ψ, hψE, hψ0, hψ⟩ := eig hpi hn ω hω W hW E hEW y'
  have hψW := hEW hψE
  have hone : ∀ B : G k f.n → ℂ, TranslatedInnerProduct (fun g => ψ (g * y')) B 1 = TranslatedInnerProduct ψ B y' := fun B => by simp only [TranslatedInnerProduct, mul_one]
  have hRl : Lev {v} M fun g => ψ (g * y') := fun κ g hκ => by
    have hκO : κ ∈ OnG v f.n := ⟨Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hκ.1)), fun u hu => hκ.2.1 u (by simpa using hu)⟩
    show ψ (g * κ * y') = ψ (g * y')
    rw [mul_assoc, comm C hκO hy', ← mul_assoc]
    exact hψE.2 κ _ hκ
  have hst : ∀ B ∈ W, TranslatedInnerProduct ψ B y' = l * TranslatedInnerProduct ψ B 1 := fun B hB => by
    obtain ⟨B', hB'E, hB'⟩ := heM k v f φ M ω hCl hM B hB
    have e1 := hB' _ (automorphic_rightTranslate (hW ψ hψW) y') (hW B hB) hω hRl
    have e2 := hB' ψ (hW ψ hψW) (hW B hB) hω hψE.2
    rw [hone, hone] at e1
    rw [e1, e2]
    exact hψ B' ⟨hB'E.1, hB'E.2⟩
  have hψφ : spn {v} ψ ≤ W := span_le_of_mem v hψW
  have hQ : ∀ a' ∈ spn {v} ψ, ∀ B ∈ W, TranslatedInnerProduct a' B y' = l * TranslatedInnerProduct a' B 1 := fun a' ha' => by
    induction ha' using Submodule.span_induction with
    | mem a' h =>
      obtain ⟨x, hx, rfl⟩ := h
      intro B hB
      have hxi : x⁻¹ ∈ OnG v f.n := (OnG v f.n).inv_mem hx
      have hB' : (fun g => B (g * x⁻¹)) ∈ W := translate_mem_translateSpan_singleton v φ hxi hB
      have h6 := (hpi k f.n ω ψ ψ (fun g => B (g * x⁻¹)) hn hω (hW ψ hψW) (hW ψ hψW) (hW _ hB')).2.2.2.2.2 x
      have eB : (fun g => (fun g => B (g * x⁻¹)) (g * x)) = B := by funext g; simp
      have a1 := h6 y'
      have a2 := h6 1
      rw [eB, comm C hx hy', mul_inv_cancel_right] at a1
      rw [eB, mul_one, mul_inv_cancel] at a2
      rw [a1, a2]; exact hst _ hB'
    | zero => intro B hB; rw [zero1 hpi hn ω hω W hW hB, zero1 hpi hn ω hω W hW hB, mul_zero]
    | add p p' hp hp' ih ih' =>
      intro B hB
      rw [matrixCoefficient_add_left hpi hn ω hω W hW (hψφ hp) (hψφ hp') hB, matrixCoefficient_add_left hpi hn ω hω W hW (hψφ hp) (hψφ hp') hB, ih B hB, ih' B hB]; ring
    | smul c p hp ih =>
      intro B hB
      rw [matrixCoefficient_smul_left hpi hn ω hω W hW (hψφ hp) hB, matrixCoefficient_smul_left hpi hn ω hω W hW (hψφ hp) hB, ih B hB]; ring
  have hφψ : W ≤ spn {v} ψ := span_le_of_mem v (hSmp.2 ψ ⟨hψE.1, hψE.2⟩ hψ0)
  rw [hred a b ha.2, hred φ φ hSmp.1, hQ a (hφψ ha.1) b hb.1, hQ φ (hφψ hφW) φ hφW]
  ring

end GeneralLinearForms.Proofs₂.InvariantPairingSchurLemma
