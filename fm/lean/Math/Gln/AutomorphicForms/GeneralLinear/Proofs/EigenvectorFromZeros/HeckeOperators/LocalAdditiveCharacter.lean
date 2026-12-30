import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.NormalisedWhittakerAction
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.BasePointUnipotentConjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.ElementFromComponents

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeWhittakerAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.ShintaniRecursionProof

variable {k : Type} [Field k] [NumberField k] {m : ℕ} (v : Pl k)

theorem ev_add (B : AdeleComponentProperties k) (a b : v.adicCompletion k) : ev v (a + b) = ev v a + ev v b :=
  B.ext _ _ (by simp [(B.ev v _).1]) fun w => by
    by_cases h : w = v
    · subst h; simp [(B.ev w _).2.1]
    · simp [(B.ev v _).2.2 w h]
theorem ev_zero (B : AdeleComponentProperties k) : ev v 0 = 0 :=
  B.ext _ _ (by simp [(B.ev v _).1]) fun w => by
    by_cases h : w = v
    · subst h; simp [(B.ev w _).2.1]
    · simp [(B.ev v _).2.2 w h]
theorem mul_ev (B : AdeleComponentProperties k) (x : Ad k) (t : v.adicCompletion k) : x * ev v t = ev v (pv v x * t) :=
  B.ext _ _ (by simp [(B.ev v _).1]) fun w => by
    by_cases h : w = v
    · subst h; simp [(B.ev w _).2.1]
    · simp [(B.ev v _).2.2 w h]

def evH (B : AdeleComponentProperties k) : v.adicCompletion k →+ Ad k := ⟨⟨ev v, ev_zero v B⟩, ev_add v B⟩

def chi (B : AdeleComponentProperties k) (P : St_psi) (c : k) : AddChar (v.adicCompletion k) ℂ where
  toFun t := psi (algebraMap k (Ad k) c * ev v t)
  map_zero_eq_one' := by
    have := (P k).2.2.2.1 0
    rwa [ev_zero v B, mul_zero, ← map_zero (algebraMap k (Ad k))]
  map_add_eq_mul' a b := by rw [ev_add v B, mul_add, (P k).1]

theorem superdiagSum_finEmbed (B : AdeleComponentProperties k) (y : GL (Fin m) (v.adicCompletion k)) : sup 0 (finitePlaceEmbedding v y : G k m) = ev v (sup 0 y) := by
  have : ∀ a b : Fin m, (if 0 ≤ a.val ∧ a.val + 1 = b.val then (finitePlaceEmbedding v y : G k m).val a b else 0) =
      evH v B (if 0 ≤ a.val ∧ a.val + 1 = b.val then y.val a b else 0) := fun a b => by
    split_ifs with h
    · have ne : a ≠ b := fun e => by rw [e] at h; omega
      rw [GeneralLinearForms.Proofs₂.AdelicGroupComponents.finiteEmbeddingGL_val_apply, Matrix.one_apply_ne ne, zero_add, Matrix.sub_apply, Matrix.one_apply_ne ne, sub_zero]; rfl
    · exact (map_zero _).symm
  simp only [sup, this, ← map_sum]; rfl

variable {v}
theorem key (B : AdeleComponentProperties k) {D : (Ad k)ˣ} (c : k) (t : v.adicCompletion k) :
    algebraMap k (Ad k) c * ev v t = D.val * ev v (pv v (algebraMap k (Ad k) c) / pv v D.val * t) := by
  have d0 : pv v D.val ≠ 0 := (D.isUnit.map (pv v)).ne_zero
  rw [mul_ev v B, mul_ev v B]; congr 1; field_simp

theorem eps {D : (Ad k)ˣ} {c : k} (hc : ‖pv v (algebraMap k (Ad k) c)‖ = ‖pv v D.val‖) :
    ‖pv v (algebraMap k (Ad k) c) / pv v D.val‖ = 1 := by
  have d0 : pv v D.val ≠ 0 := (D.isUnit.map (pv v)).ne_zero
  rw [norm_div, hc, div_self (norm_ne_zero_iff.2 d0)]

theorem localChar_eq_one_of_integer (B : AdeleComponentProperties k) (P : St_psi) {D : (Ad k)ˣ} (hD : IsDif D) {c : k} (hc : ‖pv v (algebraMap k (Ad k) c)‖ = ‖pv v D.val‖) :
    ∀ x ∈ v.adicCompletionIntegers k, chi v B P c x = 1 := fun x hx => by
  show psi (algebraMap k (Ad k) c * ev v x) = 1
  rw [key B (D := D)]
  exact (hD.2.2 v _).2 (eps hc).le x ((B.nrm v x).1.2 hx)

theorem exists_localChar_div_uniformizer_ne_one (B : AdeleComponentProperties k) (P : St_psi) (hq : 2 ≤ q v) {D : (Ad k)ˣ} (hD : IsDif D) {c : k}
    (hc : ‖pv v (algebraMap k (Ad k) c)‖ = ‖pv v D.val‖) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) :
    ∃ x ∈ v.adicCompletionIntegers k, chi v B P c (x / ϖ) ≠ 1 := by
  by_contra h
  push Not at h
  have := (hD.2.2 v (pv v (algebraMap k (Ad k) c) / pv v D.val / ϖ)).1 fun x hx => by
    rw [← h x ((B.nrm v x).1.1 hx)]
    show _ = psi (algebraMap k (Ad k) c * ev v (x / ϖ))
    rw [key B (D := D)]
    congr 3
    ring
  rw [norm_div, eps hc, ((B.nrm v ϖ).2.1 1).1 hϖ, _root_.zpow_neg, _root_.zpow_one, one_div, inv_inv] at this
  linarith

end GeneralLinearForms.Proofs₂.HeckeWhittakerAction
