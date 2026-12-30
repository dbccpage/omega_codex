import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.CapelliTransposeInverse
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.Conjugate
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.FormOperations.Dual

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterListDuality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂

section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem inf_t (capR : ArchimedeanModels.CapelliOperatorRowDeterminant) {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (θ : H → H) (hm : ∀ a b, θ (a * b) = θ a * θ b) (hj : ∀ x, θ (j x) = j (transposeInverse₃ x))
    (φ : H → ℂ) (l : Multiset ℂ) (h : InfAt j φ l) : InfAt j (fun y => φ (θ y)) (l.map fun z => -z) := by
  refine ⟨by rw [Multiset.card_map]; exact h.1, smoothAt_comp_theta j θ hm hj φ h.2.1, fun u g => ?_⟩
  have e1 := GeneralLinearForms.Proofs₂.InfinitesimalCharacterTransport.cap_tr j u (fun y => φ (θ y)) g 1
  rw [map_one, mul_one] at e1
  have e2 : (fun y => (fun y => φ (θ y)) (g * j y)) = fun y => (fun z => φ (θ g * j z)) (transposeInverse₃ y) := by
    funext y; simp only [hm, hj]
  rw [e1, e2, cap_t capR _ (GeneralLinearForms.Proofs₂.InfinitesimalCharacterTransport.smoothAt_translate₂ j φ h.2.1 (θ g)), transpose_inv_one_of_commRing, ← GeneralLinearForms.Proofs₂.InfinitesimalCharacterTransport.cap_tr, map_one, mul_one, h.2.2, ← mul_assoc]
  congr 1
  have e3 := Multiset.prod_map_neg (l.map fun z => -u + z)
  rw [Multiset.card_map, h.1, Multiset.map_map] at e3
  rw [← e3, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; ring

variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι]

theorem transposeInv_jA (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : GL (Fin n) 𝕜) : transposeInverse₃ (jA A i x : G k n) = jA A i (transposeInverse₃ x) := by
  show transposeInverse₃ (emb infiniteInclusion (emb (A.s i) x)) = emb infiniteInclusion (emb (A.s i) (transposeInverse₃ x))
  rw [GeneralLinearForms.Proofs₂.WhittakerTransposeInverse.transpose_inv_embedding, GeneralLinearForms.Proofs₂.WhittakerTransposeInverse.transpose_inv_embedding]

def tw (w : List (ι × Fin n × Fin n × Bool)) : List (ι × Fin n × Fin n × Bool) := w.map fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2)

theorem wd_t (A : UniformInfinitePlaces k 𝕜 ι) (w : List (ι × Fin n × Fin n × Bool)) (v : G k n → ℂ) :
    archVectorFieldWord A w (fun g => v (transposeInverse₃ g)) = fun g => (-1) ^ w.length * archVectorFieldWord A (tw w) v (transposeInverse₃ g) := by
  induction w with
  | nil => simp [archVectorFieldWord, tw]
  | cons p w ih =>
    show lie (jA A p.1) _ (archVectorFieldWord A w fun g => v (transposeInverse₃ g)) = _
    rw [ih]
    funext g
    rw [lie_c (jA A p.1) _ _ (fun y => archVectorFieldWord A (tw w) v (transposeInverse₃ y)), lie_t (jA A p.1) transposeInverse₃ transpose_inv_mul (transposeInv_jA A p.1), transpose_single, List.length_cons, pow_succ]
    show _ = _ * lie (jA A p.1) _ (archVectorFieldWord A (tw w) v) (transposeInverse₃ g)
    ring

theorem smooth_comp_transpose_inv (A : UniformInfinitePlaces k 𝕜 ι) (v : G k n → ℂ) (hct : Continuous (transposeInverse₃ : G k n → G k n)) (h : IsSmoothAtInfinity₄ A v) : IsSmoothAtInfinity₄ A fun g => v (transposeInverse₃ g) := by
  intro w
  rw [wd_t]
  obtain ⟨h1, ⟨C, h2⟩, h3⟩ := h (tw w)
  refine ⟨continuous_const.mul (h1.comp hct), ⟨C, fun g => by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact h2 _⟩, fun i g => ?_⟩
  obtain ⟨Φ, a1, a2⟩ := smoothAt_comp_theta (jA A i) transposeInverse₃ transpose_inv_mul (transposeInv_jA A i) _ (h3 i) g
  exact ⟨fun x => (-1) ^ w.length * Φ x, contDiffOn_const.mul a1, fun x => congrArg _ (a2 x)⟩
end

end GeneralLinearForms.Proofs₂.ParameterListDuality
