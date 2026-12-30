import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineSlopes.InversePeriodMatrix
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped TensorProduct Matrix
open Polynomial

noncomputable section
namespace ArtinGaloisProofs.UnramifiedSlopeZero
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def Plus (y : TT p) : Prop := ∀ l, ∃ w : B0 p, co q1 l y = W.bT p _ w

theorem plus_φ {y : TT p} (h : Plus y) : Plus (algClosureTensorMap φT y) := fun l => by
  obtain ⟨w, hw⟩ := h l
  exact ⟨(mφ p _).B w, by rw [co_tmap_eq_map_co, hw]; exact φm_b 1 w⟩

theorem plus_φi {y : TT p} (h : Plus y) (m : ℕ) : Plus ((algClosureTensorMap φT)^[m] y) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply']; exact plus_φ ih

theorem plus_add {y z : TT p} (hy : Plus y) (hz : Plus z) : Plus (y + z) := fun l => by
  obtain ⟨w, hw⟩ := hy l
  obtain ⟨w', hw'⟩ := hz l
  exact ⟨w + w', by rw [map_add, hw, hw', map_add]⟩

theorem co_alg (l : Qp p →ₗ[ℚ_[p]] ℚ_[p]) (a : Qp p) (x : TT p) :
    co q1 l (algebraMap _ _ a * x) = co q1 (l ∘ₗ LinearMap.mulLeft ℚ_[p] a) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, TensorProduct.smul_tmul', co_tmul, co_tmul]
    rfl
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]

theorem plus_smul {y : TT p} (h : Plus y) (a : Qp p) : Plus (algebraMap _ _ a * y) := fun l => by
  rw [co_alg]
  exact h _

theorem plus_sum {ι : Type} (s : Finset ι) (y : ι → TT p) (h : ∀ i ∈ s, Plus (y i)) : Plus (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun l => ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact plus_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem tmap_iterate_tmul (m : ℕ) (a : Qp p) (b : B1 p) : (algClosureTensorMap φT)^[m] (a ⊗ₜ[ℤ_[p]] b) = a ⊗ₜ (φT^[m] b) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]; rfl

theorem plus_of {x : TT p} (hx : ∀ m, (algClosureTensorMap φT)^[m] x ∈ F0 p) : ∃ J, Plus ((algClosureTensorMap φT)^[J] x) := by
  obtain ⟨ι, s, c, l, e⟩ := co_rep q1 x
  choose j w hw using fun l => to_plus (y := co q1 l x) fun m => by rw [← φm_co]; exact F0_iff.1 (hx m) l
  refine ⟨s.sup fun i => j (l i), ?_⟩
  rw [e, ← AlgHom.coe_pow, map_sum]
  simp only [AlgHom.coe_pow]
  refine plus_sum _ _ fun i hi => ?_
  rw [tmap_iterate_tmul]
  have hle := Finset.le_sup (f := fun i => j (l i)) hi
  have : φT^[s.sup fun i => j (l i)] (co q1 (l i) x) = W.bT p _ ((mφ p _).B^[(s.sup fun i => j (l i)) - j (l i)] (w (l i))) := by
    rw [← φm_b, ← hw, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [this]
  intro l'
  refine ⟨padicToBmaxPlus (l' (c i)) * (mφ p _).B^[(s.sup fun i => j (l i)) - j (l i)] (w (l i)), ?_⟩
  rw [co_tmul, map_mul]
  rfl

end ArtinGaloisProofs.UnramifiedSlopeZero
