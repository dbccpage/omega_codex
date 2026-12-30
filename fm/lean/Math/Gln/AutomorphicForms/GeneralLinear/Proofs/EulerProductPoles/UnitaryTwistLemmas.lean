import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistFiniteness
open GeneralLinearForms.SatakeSystemBackground

variable {F : Type} [Field F] [NumberField F]

theorem tensor_map_mul_right₂ (a b : Multiset ℂ) (t : ℂ) : ten a (b.map (· * t)) = (ten a b).map (· * t) := by
  simp only [ten, Multiset.map_bind, Multiset.map_map]
  congr 1; funext z; congr 1; funext w; simp [Function.comp]; ring

theorem terms_tw (S : Finset (Pl F)) (A Bc : Sys F) (m : Multiset (ℝ × Sys F)) (ce : Pl F → ℂ)
    (h : Terms S A Bc m) :
    Terms S A (fun v => (Bc v).map (· * ce v)) (m.map fun x => (x.1, tw x.2 ce)) := by
  intro v hv
  rw [tensor_map_mul_right₂, h v hv, Multiset.map_bind, Multiset.bind_map]
  congr 1; funext x
  simp only [tw, Multiset.map_map, Function.comp]
  congr 1; funext w; ring

theorem conj_twist_apply (a : Sys F) (e : Pl F → ℂ) (v : Pl F) :
    cj (tw a e) v = (cj a v).map (· * conj (e v)) := by
  simp only [cj, tw, Multiset.map_map, Function.comp, map_mul]

theorem eq_of_tw_one (s : Multiset ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (h : s.map (· * conj z) = {1}) : s = {z} := by
  obtain ⟨w, rfl, hw⟩ := Multiset.map_eq_singleton.mp h
  congr 1
  have hz0 : conj z ≠ 0 := by
    intro h0; rw [map_eq_zero] at h0; rw [h0, norm_zero] at hz; exact zero_ne_one hz
  have h2 : z * conj z = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hz]; norm_num
  exact mul_right_cancel₀ hz0 (hw.trans h2.symm)

end GeneralLinearForms.Proofs₂.TwistFiniteness
