import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ClassNonvanishing.DifferenceEquation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cl_key {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] {R B B' : Subgroup Φ}
    (hR : R.Normal) (hRB : R ≤ B) (lam : B →* Multiplicative (ZMod (p ^ 2)))
    (hlR : ∀ y : B, (y : Φ) ∈ R → lam y = 1) (hB'B : B' ≤ B)
    (hmem : ∀ y : B, (y : Φ) ∈ B' ↔ (p : ZMod (p ^ 2)) ∣ (lam y).toAdd) (t : B)
    (ht : (lam t).toAdd = 1) (vec : Φ → ZMod (p ^ 2) → ZMod p)
    (hva : ∀ r ∈ R, ∀ r' ∈ R, vec (r * r') = vec r + vec r')
    (hvc : ∀ a, ContinuousOn (fun r => vec r a) R)
    (hve : ∀ y : B, ∀ r ∈ R, ∀ a, vec ((y : Φ) * r * (y : Φ)⁻¹) a = vec r (a - (lam y).toAdd))
    (ph : B → ZMod (p ^ 2) → ZMod p) (hpc : Continuous ph)
    (hpx : ∀ y z : B, ∀ a, ph (y * z) a = ph y a + ph z (a - (lam y).toAdd))
    (hs : ∀ (r : Φ) (hr : r ∈ R), ∑ a, vec r a = ∑ a, ph ⟨r, hRB hr⟩ a) :
    ∃ γ : Φ → ZMod p, Inv R B' γ ∧ ∀ (r : Φ) (hr : r ∈ R),
      cl_fib p (vec r) 0 = cl_fib p (ph ⟨r, hRB hr⟩) 0 + (γ ((t : Φ) * r * (t : Φ)⁻¹) - γ r) := by
  classical
  let w : Φ → ZMod (p ^ 2) → ZMod p := fun r => vec r - if h : r ∈ B then ph ⟨r, h⟩ else 0
  have hw : ∀ (r : Φ) (hr : r ∈ R), w r = vec r - ph ⟨r, hRB hr⟩ := fun r hr => by simp only [w, dif_pos (hRB hr)]
  have s0 : ∀ r ∈ R, ∑ a, w r a = 0 := fun r hr => by
    rw [hw r hr]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hs r hr, sub_self]
  have p1 : ∀ a, ph 1 a = 0 := fun a => by simpa using hpx 1 1 a
  have eqv : ∀ y : B, ∀ r ∈ R, ∀ a, w ((y : Φ) * r * (y : Φ)⁻¹) a = w r (a - (lam y).toAdd) := fun y r hr a => by
    rw [hw r hr, hw _ (hR.conj_mem r hr y), Pi.sub_apply, Pi.sub_apply, hve y r hr]
    have e1 := hpx (y * ⟨r, hRB hr⟩) y⁻¹ a
    have e2 := hpx y ⟨r, hRB hr⟩ a
    have e3 := hpx y y⁻¹ a
    rw [mul_inv_cancel, p1] at e3
    rw [map_mul, hlR ⟨r, hRB hr⟩ hr, mul_one, e2] at e1
    have e4 : (⟨(y : Φ) * r * (y : Φ)⁻¹, hRB (hR.conj_mem r hr y)⟩ : B) = y * ⟨r, hRB hr⟩ * y⁻¹ := rfl
    rw [e4, e1]
    linear_combination e3
  refine ⟨fun r => cl_fib p (differenceSolution p (w r)) 0, ⟨⟨?_, fun r hr r' hr' => ?_⟩, fun u hu r hr => ?_⟩, fun r hr => ?_⟩
  · refine (continuous_of_discreteTopology (f := fun v : ZMod (p ^ 2) → ZMod p =>
      cl_fib p (differenceSolution p v) 0)).comp_continuousOn ?_
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun r : R => vec r - ph ⟨r, hRB r.2⟩) ?_ fun r => (hw r r.2).symm
    exact (continuous_pi fun a => (hvc a).domRestrict).sub (hpc.comp (continuous_subtype_val.subtype_mk _))
  · have : w (r * r') = w r + w r' := by
      rw [hw r hr, hw r' hr', hw _ (R.mul_mem hr hr'), hva r hr r' hr']
      funext a
      have := hpx ⟨r, hRB hr⟩ ⟨r', hRB hr'⟩ a
      rw [hlR ⟨r, hRB hr⟩ hr, toAdd_one, sub_zero] at this
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [show ph ⟨r * r', _⟩ a = _ from this]
      ring
    beta_reduce
    rw [this, differenceSolution_add, cl_fib_add]
  · beta_reduce
    rw [fiberSum_differenceSolution_translate p (w r) _ (s0 r hr) (s0 _ (hR.conj_mem r hr u)) _ (eqv ⟨u, hB'B hu⟩ r hr), sub_eq_add_neg,
      cl_fib_dvd p _ _ _ (dvd_neg.2 ((hmem ⟨u, hB'B hu⟩).1 hu))]
  · beta_reduce
    rw [fiberSum_differenceSolution_translate p (w r) _ (s0 r hr) (s0 _ (hR.conj_mem r hr t)) _ (eqv t r hr), ht, ← sub_eq_iff_eq_add',
      ← cl_fib_sub, ← hw r hr]
    simp only [cl_fib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← differenceSolution_sub_one_sub p (w r) (s0 r hr), add_sub_assoc]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
