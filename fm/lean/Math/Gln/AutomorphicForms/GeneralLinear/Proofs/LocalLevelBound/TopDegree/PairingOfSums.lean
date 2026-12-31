import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.TopDegree.DiagonalTranslate
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.MeanOnSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelTopDegree
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalLevelBound GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LevelMeanOnSpan

theorem conj_extendByZero {K : Type} [NormedField K] {n : ℕ} (f : GL (Fin n) K → ℂ) (x : Mx n K) : conj (ex0 f x) = ex0 (fun y => conj (f y)) x := by
  unfold ex0
  split_ifs
  · rfl
  · exact map_zero _

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem on_j (C : AdelicGLComponentProperties k n) (x : GL (Fin n) (v.adicCompletion k)) : IsTrivialOffPlaces {v} (finitePlaceEmbedding v x) :=
  ⟨(C.jF v x).1, fun u hu => (C.jF v x).2.2 u fun h => hu (by simp [h])⟩

theorem lev_pi [AdeleTopologyProperties k] {t : v.adicCompletion k} {a : G k n → ℂ} (b : G k n → ℂ) (ha : HasLevelAlong v (finitePlaceEmbedding v) t a) : HasLevelAlong v (finitePlaceEmbedding v) t (TranslatedInnerProduct a b) := by
  intro κ hκ g
  simp only [TranslatedInnerProduct, ← mul_assoc, ha κ hκ]

theorem lev_cl (levj : LocalZetaFunction.LevelIffLocalLevel) (f : Form k) (ψ : G k f.n → ℂ) (h : InCuspidalClass f ψ) : ∃ t₁ : v.adicCompletion k, t₁ ≠ 0 ∧ HasLevelAlong v (finitePlaceEmbedding v) t₁ ψ := by
  obtain ⟨-, -, M, -, hL⟩ := h
  refine ⟨pv v M.val, (M.isUnit.map (pv v)).ne_zero, (levj k v _ M ψ).1 fun y g hN => hL y g ⟨hN.1, fun u hu => absurd (Set.mem_univ u) hu, hN.2.2⟩⟩

theorem sum_mem (C : AdelicGLComponentProperties k n) (φ a : G k n → ℂ) (ha : a ∈ spn {v} φ) (s : Finset (GL (Fin n) (v.adicCompletion k))) (cf : GL (Fin n) (v.adicCompletion k) → ℂ)
    (w : GL (Fin n) (v.adicCompletion k) → GL (Fin n) (v.adicCompletion k)) : (fun g => ∑ z ∈ s, cf z * a (g * finitePlaceEmbedding v (w z))) ∈ spn {v} φ := by
  have e : (fun g => ∑ z ∈ s, cf z * a (g * finitePlaceEmbedding v (w z))) = ∑ z ∈ s, cf z • fun g => a (g * finitePlaceEmbedding v (w z)) := by
    funext g; simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (translate_mem_translateSpan {v} φ a _ (on_j C _) ha)

theorem pairing_sum_translates [AdeleTopologyProperties k] (hpi : LocalZetaFunction.St_pi) (C : AdelicGLComponentProperties k n) (hn : 0 < n) (ω : (Ad k)ˣ → ℂ) (hω : ∀ z, ‖ω z‖ = 1) (φ : G k n → ℂ) (hV : ∀ a ∈ spn {v} φ, Au ω a)
    (a b : G k n → ℂ) (ha : a ∈ spn {v} φ) (hb : b ∈ spn {v} φ) (cf : GL (Fin n) (v.adicCompletion k) → ℂ)
    (w : GL (Fin n) (v.adicCompletion k) → GL (Fin n) (v.adicCompletion k)) (s : Finset (GL (Fin n) (v.adicCompletion k))) :
    TranslatedInnerProduct (fun g => ∑ z ∈ s, cf z * a (g * finitePlaceEmbedding v (w z))) b 1 = ∑ z ∈ s, cf z * TranslatedInnerProduct a b (finitePlaceEmbedding v (w z)) := by
  obtain ⟨p1, p2, -, -⟩ := matrixCoefficient_one_sesquilinear hpi hn ω hω (spn {v} φ) hV
  induction s using Finset.induction_on with
  | empty => simp [TranslatedInnerProduct, per]
  | insert z s hz ih =>
    have e : (fun g => ∑ z ∈ insert z s, cf z * a (g * finitePlaceEmbedding v (w z))) = (cf z • fun g => a (g * finitePlaceEmbedding v (w z))) + fun g => ∑ z ∈ s, cf z * a (g * finitePlaceEmbedding v (w z)) := by
      funext g; simp [Finset.sum_insert hz]
    have hz' := translate_mem_translateSpan {v} φ a _ (on_j C (w z)) ha
    rw [e, p1 _ _ b (Submodule.smul_mem _ _ hz') (sum_mem C φ a ha s cf w) hb, p2 _ _ b hz' hb, ih, Finset.sum_insert hz]
    congr 2
    simp only [TranslatedInnerProduct, mul_one]

end GeneralLinearForms.Proofs₂.LocalLevelTopDegree
