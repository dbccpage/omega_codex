import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.HeisenbergGroup.Clauses

noncomputable section

namespace PadicSections.G.HeisenbergCommutatorScalar
open PadicSections.G.ThetaVarieties PadicSections.G.HeisenbergRepresentation

variable {k G V : Type} [Field k] [AddCommGroup G] [AddCommGroup V] [Module k V]
  {e : G → G → kˣ} {T : G → V ≃ₗ[k] V}

theorem scal_eq {x y : k} {u : V} (hu : u ≠ 0) (h : x • u = y • u) : x = y :=
  smul_left_injective k hu h

theorem ex_ne [Nontrivial V] : ∃ u : V, u ≠ 0 := _root_.exists_ne (0 : V)

theorem e_skew [Nontrivial V] (hy : Hy e T) (a b : G) : e a b * e b a = 1 := by
  obtain ⟨u, hu⟩ := ex_ne (V := V)
  set v := (T b).symm ((T a).symm u)
  have hv : T a (T b v) = u := by simp [v]
  have h1 := hy.cm a b v
  rw [hy.cm b a v, smul_smul, hv] at h1
  have := scal_eq hu (h1.symm.trans (one_smul k u).symm)
  ext; simpa using this

theorem e_mul_left [Nontrivial V] (hy : Hy e T) (a a' b : G) :
    e (a + a') b = e a b * e a' b := by
  obtain ⟨u, hu⟩ := ex_ne (V := V)
  obtain ⟨c, hc⟩ := hy.ml a a'
  set v := (T a').symm ((T a).symm ((T b).symm u))
  have hv : T b (T a (T a' v)) = u := by simp [v]
  have h1 := hy.cm (a + a') b v
  rw [hc, hc, map_smul, hy.cm a' b, map_smul, hy.cm a b] at h1
  rw [smul_smul, smul_smul, smul_smul, hv] at h1
  have := scal_eq hu h1
  have hc0 : (c : k) ≠ 0 := c.ne_zero
  ext
  simp only [Units.val_mul]
  have h2 : (e (a + a') b : k) * c = (e a b * e a' b) * c := by rw [← this]; ring
  exact mul_right_cancel₀ hc0 h2

theorem e_mul_right [Nontrivial V] (hy : Hy e T) (a b b' : G) :
    e a (b + b') = e a b * e a b' := by
  have h1 := e_skew hy a (b + b')
  rw [e_mul_left hy] at h1
  rw [eq_inv_of_mul_eq_one_left h1, eq_inv_of_mul_eq_one_left (e_skew hy a b),
    eq_inv_of_mul_eq_one_left (e_skew hy a b'), mul_inv]

theorem e_zero_left [Nontrivial V] (hy : Hy e T) (b : G) : e 0 b = 1 := by
  have := e_mul_left hy 0 0 b
  simp only [add_zero] at this
  have h := congrArg (· * (e 0 b)⁻¹) this
  simpa using h.symm

theorem t_zero (hy : Hy e T) : ∃ c : kˣ, ∀ v, T 0 v = (c : k) • v := by
  obtain ⟨c, hc⟩ := hy.ml 0 0
  refine ⟨c⁻¹, fun v => ?_⟩
  have h := hc ((T 0).symm v)
  simp only [add_zero, LinearEquiv.apply_symm_apply] at h
  have h3 : ((c⁻¹ : kˣ) : k) • v = T 0 v := by
    nth_rewrite 1 [h]
    rw [smul_smul]; simp
  exact h3.symm

end PadicSections.G.HeisenbergCommutatorScalar
