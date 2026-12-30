import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.SpecialFibreReduction
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem residueField_isAlgClosed_of_constants (b : ConstantFieldWithResidueMap l Ω κ) : IsAlgClosed κ := b.ok.1.2.1
theorem uV {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (i : Fin M.n) : u ∈ M.V i := by
  rcases hu with rfl | rfl
  · exact IntegralClosureSubalgebra.t_mem i
  · exact IntegralClosureSubalgebra.u_mem i
theorem itV (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {a : F} (ha : a ∈ IntegralOverChart b u) (i : Fin M.n) : a ∈ M.V i :=
  (((hM1 l Ω κ F b M u hu).1 a).1 ha).1 i
theorem red_zero (i : Fin M.n) : M.red i 0 = 0 :=
  (IntegralClosureSubalgebra.red_of (M.V i).zero_mem).trans (map_zero (M.R i))
theorem red_add {i : Fin M.n} {a c : F} (ha : a ∈ M.V i) (hc : c ∈ M.V i) : M.red i (a + c) = M.red i a + M.red i c := by
  rw [IntegralClosureSubalgebra.red_of (add_mem ha hc), IntegralClosureSubalgebra.red_of ha, IntegralClosureSubalgebra.red_of hc, ← map_add]; rfl
theorem red_neg {i : Fin M.n} {a : F} (ha : a ∈ M.V i) : M.red i (-a) = -M.red i a := by
  rw [IntegralClosureSubalgebra.red_of (neg_mem ha), IntegralClosureSubalgebra.red_of ha, ← map_neg]; rfl
theorem red_alg (i : Fin M.n) (c : b.O) : M.red i (algebraMap Ω F c) = algebraMap κ (M.Fb i) (b.r c) := by
  rw [IntegralClosureSubalgebra.red_of (IntegralClosureSubalgebra.alg_mem i c)]; exact (M.rd i).2.2.2 c _
def rh (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (i : Fin M.n) : IntegralClosureSubalgebra.I b u →+* M.Fb i where
  toFun x := M.red i x.1
  map_one' := IntegralClosureSubalgebra.red_one i
  map_mul' x y := IntegralClosureSubalgebra.red_mul (itV M hM1 hu x.2 i) (itV M hM1 hu y.2 i)
  map_zero' := red_zero M i
  map_add' x y := red_add M (itV M hM1 hu x.2 i) (itV M hM1 hu y.2 i)
theorem rh_eq_red (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (i : Fin M.n) (x : IntegralClosureSubalgebra.I b u) :
    rh M hM1 hu i x = M.red i x.1 := rfl
theorem reg {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {i : Fin M.n} {a : F} (haV : a ∈ M.V i) (ha : a ∈ IntegralOverChart b u)
    (W : HPlace κ (M.Fb i)) (huW : M.red i u ∈ W.1) : M.red i a ∈ W.1 := by
  have hRV : ∀ x ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))), x ∈ M.V i ∧ M.red i x ∈ W.1 := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨c, hc, rfl⟩
      · exact ⟨uV M hu i, huW⟩
      · refine ⟨IntegralClosureSubalgebra.alg_mem i ⟨c, hc⟩, ?_⟩
        rw [red_alg M i ⟨c, hc⟩]; exact W.2.1 _
    | zero => exact ⟨zero_mem _, by rw [red_zero]; exact zero_mem _⟩
    | one => exact ⟨one_mem _, by rw [IntegralClosureSubalgebra.red_one]; exact one_mem _⟩
    | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by rw [red_add M hx.1 hy.1]; exact add_mem hx.2 hy.2⟩
    | neg x _ hx => exact ⟨neg_mem hx.1, by rw [red_neg M hx.1]; exact neg_mem hx.2⟩
    | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, by rw [IntegralClosureSubalgebra.red_mul hx.1 hy.1]; exact mul_mem hx.2 hy.2⟩
  set R := Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))
  let ψV : R →+* M.V i :=
    { toFun := fun x => ⟨x.1, (hRV x.1 x.2).1⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let ψW : R →+* W.1.toSubring :=
    { toFun := fun x => ⟨M.R i (ψV x), by
        have := (hRV x.1 x.2).2; rwa [IntegralClosureSubalgebra.red_of (hRV x.1 x.2).1] at this⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp }
  obtain ⟨p, hpm, hp⟩ := ha
  have hint : IsIntegral W.1.toSubring (M.red i a) := by
    refine ⟨p.map ψW, hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have e1 : (algebraMap W.1.toSubring (M.Fb i)).comp ψW = (M.R i).comp ψV := RingHom.ext fun _ => rfl
    have e2 : (M.V i).subtype.comp ψV = algebraMap R F := RingHom.ext fun _ => rfl
    rw [e1, IntegralClosureSubalgebra.red_of haV, ← Polynomial.hom_eval₂]
    have h0 : Polynomial.eval₂ ψV ⟨a, haV⟩ p = 0 := by
      apply Subtype.val_injective
      have := Polynomial.hom_eval₂ p ψV (M.V i).subtype ⟨a, haV⟩
      rw [e2] at this
      simpa using this.trans hp
    rw [h0, map_zero]
  have hv : (W.1.valuation).Integers W.1.toSubring :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun r => (W.1.valuation_le_one_iff _).2 r.2
      exists_of_le_one := fun x hx => ⟨⟨x, (W.1.valuation_le_one_iff _).1 hx⟩, rfl⟩ }
  exact (W.1.valuation_le_one_iff _).1 (hv.isIntegral_iff_v_le_one.1 hint)
theorem aeval_red_ne_zero {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (i : Fin M.n) {p : Polynomial κ} (hp : p ≠ 0) :
    aeval (M.red i u) p ≠ 0 := by
  have ht : M.red i M.t = M.R i ⟨M.t, param_mem_partValuationRing M i⟩ := IntegralClosureSubalgebra.red_of _
  rcases hu with rfl | rfl
  · rw [ht]; exact aeval_reduced_param_ne_zero M i p hp
  · intro h0
    have hinv : M.red i M.t⁻¹ = (M.red i M.t)⁻¹ := by
      have h1 : M.red i M.t * M.red i M.t⁻¹ = 1 := by
        rw [← IntegralClosureSubalgebra.red_mul (IntegralClosureSubalgebra.t_mem i) (IntegralClosureSubalgebra.u_mem i), mul_inv_cancel₀ (IntegralClosureSubalgebra.t_ne M), IntegralClosureSubalgebra.red_one]
      exact eq_inv_of_mul_eq_one_right h1
    have halg : IsAlgebraic κ (M.red i M.t⁻¹) := ⟨p, hp, h0⟩
    rw [hinv] at halg
    obtain ⟨q, hq, hq0⟩ := inv_inv (M.red i M.t) ▸ halg.inv
    exact aeval_reduced_param_ne_zero M i q hq (ht ▸ hq0)
end M
end ZeroSetFiniteness
end PadicSections.G.LocalCurveModels
