import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualInvariants.DeterminantAndTrace

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Matrix B CurveTraceFormula GeometricTowerFields

theorem dualInvariantsVanish_of (hcore : TraceSqEqFourOfPowFixedRowVector) : DualInvariantsVanish := by
  intro l p _ hp hlp ka K _ _ _ _ _ hF pi hpi E _ _ _ _ _ j W hW hD s hsc hs2 hs1 f ch et h3f hH hG
    L' _ SL O _ ι ρ act Ψ U Γ _ _ lift σΓ ph0 hS v hv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hι, -, -, hact, hρW, -, -, -, hUb, -, -, -, hUin, -,
    hlsurj, -, -, -, -⟩ := hS
  by_contra hv0
  have hvinv : ∀ g x, v (ρ g x) = v x := by
    intro g x
    have := congrArg (fun φ : Module.Dual O (Fin 2 → O) => φ x) (hv g⁻¹)
    simpa [dualRep] using this
  let e : Fin 2 → (Fin 2 → O) := fun i => fun k => if i = k then 1 else 0
  let w : Fin 2 → EllAdicAlgClosure l := fun i => ι (v (e i))
  have hw0 : w ≠ 0 := by
    intro h
    apply hv0
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    have hi := congrFun h i
    simp only [w, Pi.zero_apply] at hi
    have : v (e i) = 0 := hι (by rw [hi, map_zero])
    have he : e i = Pi.single i 1 := by
      funext k; by_cases h : i = k <;> simp [e, Pi.single_apply, h, eq_comm]
    rw [he] at this
    simpa using this
  have hfix : ∀ u ∈ U, w ᵥ* normalizedRepMatrix j W s u = w := by
    intro u hu
    obtain ⟨g0, hg0⟩ := hUin u hu
    have hc := hρW g0 u (fun x => by rw [← hg0 x]; exact hact u x)
    funext k
    have hk := hc (e k)
    have hcol : ∀ i, ι (ρ g0 (e k) i) = normalizedRepMatrix j W s u i k := by
      intro i
      have := congrFun hk i
      rw [this]
      simp [e, Matrix.mulVec, dotProduct, apply_ite ι]
    have hlin : v (ρ g0 (e k)) = ∑ i, ρ g0 (e k) i * v (e i) := by
      rw [LinearMap.pi_apply_eq_sum_univ v (ρ g0 (e k))]
      simp [e, smul_eq_mul]
    simp only [Matrix.vecMul, dotProduct, w]
    rw [← hvinv g0 (e k), hlin, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hcol, mul_comm]
  apply hD
  intro g hg
  obtain ⟨N, hN, hgN⟩ := exists_pow_mem_of_finite_cosets U lift (HE.barPart p ⊤)
    (fun g hg n => dualInvariantsVanishOpen_barPow p g hg n) hlsurj g hg
  have hA := hcore l (normalizedRepMatrix j W s g) (dualInvariantsVanishOpen_det j W s hs2 g)
    (dualInvariantsVanishOpen_close j W hW s hs1 g) w hw0 N hN (by rw [← dualInvariantsVanishOpen_W0pow, hfix _ hgN])
  apply (j : E →+* EllAdicAlgClosure l).injective
  have hs0 : (s g : EllAdicAlgClosure l) ≠ 0 := (s g).ne_zero
  simp only [HE.tau, RingHom.coe_coe, map_div₀, map_pow, dualInvariantsVanishOpen_tr j W s g, ← hs2 g, map_ofNat]
  rw [mul_pow, hA]
  field_simp

end FunctionFieldLFunctionRoots
end G
end PadicSections
