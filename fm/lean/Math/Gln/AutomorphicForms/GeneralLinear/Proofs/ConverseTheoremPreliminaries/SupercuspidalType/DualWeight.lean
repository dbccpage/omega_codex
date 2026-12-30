import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DualWhittakerFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

section alg
variable (hW : InverseTransposeLongWeylRules) {R : Type} [CommRing R] {n : ℕ}
include hW

theorem invTranspose_mul_eq (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := ((hW R n).1 g h).1
theorem invTranspose_involutive₂ (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g := ((hW R n).1 g g).2.1
theorem invTranspose_one_gl : transposeInverse₃ (1 : GL (Fin n) R) = 1 := by
  have h := ((hW R n).1 1 1).1
  rw [one_mul] at h
  exact mul_left_cancel (a := transposeInverse₃ (1 : GL (Fin n) R)) (h.symm.trans (mul_one _).symm)
theorem ww : (wl n : GL (Fin n) R) * wl n = 1 := (hW R n).2.2.1
theorem tw : transposeInverse₃ (wl n : GL (Fin n) R) = wl n := (hW R n).2.1
theorem weyl_inverse_transpose_involutive (g : GL (Fin n) R) : wl n * transposeInverse₃ (wl n * transposeInverse₃ g) = g := by
  rw [invTranspose_mul_eq hW, tw hW, invTranspose_involutive₂ hW, ← mul_assoc, ww hW, one_mul]
theorem weyl_inverse_transpose_mul (y g : GL (Fin n) R) : wl n * transposeInverse₃ (y * g) = (wl n * transposeInverse₃ y * wl n) * (wl n * transposeInverse₃ g) := by
  rw [invTranspose_mul_eq hW, mul_assoc (wl n * transposeInverse₃ y), ← mul_assoc (wl n) (wl n), ww hW, one_mul, mul_assoc]
end alg

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem localComponent_invTranspose (hW : InverseTransposeLongWeylRules) (v : Pl k) (g : G k m) : gv v (transposeInverse₃ g) = transposeInverse₃ (gv v g) :=
  ((hW (Ad k) m).2.2.2.2.2 (v.adicCompletion k) (pv v)).2 g
theorem localComponent_longWeylElement (hW : InverseTransposeLongWeylRules) (v : Pl k) : gv v (wl m : G k m) = wl m := ((hW (Ad k) m).2.2.2.2.2 (v.adicCompletion k) (pv v)).1
theorem archComponent_invTranspose (hW : InverseTransposeLongWeylRules) (g : G k m) : glInfiniteComponent (transposeInverse₃ g) = transposeInverse₃ (glInfiniteComponent g) := ((hW (Ad k) m).2.2.2.2.2 (EE k) pinf).2 g
theorem archComponent_longWeylElement (hW : InverseTransposeLongWeylRules) : glInfiniteComponent (wl m : G k m) = wl m := ((hW (Ad k) m).2.2.2.2.2 (EE k) pinf).1
theorem gvF (hW : InverseTransposeLongWeylRules) (v : Pl k) (z : G k m) : gv v (wl m * transposeInverse₃ z) = wl m * transposeInverse₃ (gv v z) := by
  rw [map_mul, localComponent_longWeylElement hW, localComponent_invTranspose hW]

theorem on_conj (hW : InverseTransposeLongWeylRules) {T : Finset (Pl k)} {y : G k m} (h : IsTrivialOffPlaces T y) : IsTrivialOffPlaces T (wl m * transposeInverse₃ y * wl m) :=
  ⟨by rw [map_mul, map_mul, archComponent_longWeylElement hW, archComponent_invTranspose hW, h.1, invTranspose_one_gl hW, mul_one, ww hW],
   fun v hv => by rw [map_mul, map_mul, localComponent_longWeylElement hW, localComponent_invTranspose hW, h.2 v hv, invTranspose_one_gl hW, mul_one, ww hW]⟩

theorem lev_tr (C : AdelicGLComponentProperties k m) {T : Finset (Pl k)} {M : (Ad k)ˣ} (θ : G k m → G k m) (hθ : ContinuousAt θ 1) (h1 : θ 1 = 1)
    (hθT : ∀ y, glInfiniteComponent y = 1 → IsTrivialOff (↑T) y → glInfiniteComponent (θ y) = 1 ∧ IsTrivialOff (↑T) (θ y)) :
    ∃ M' : (Ad k)ˣ, IsModulus₂ (↑T) M' ∧ ∀ y, Near (↑T) 0 M' y → Near (↑T) 0 M (θ y) := by
  have hU : {z : G k m | Near Set.univ 1 M (θ z)} ∈ 𝓝 (1 : G k m) := by
    have := C.opn 1 M one_pos
    rw [← h1] at this
    exact hθ.preimage_mem_nhds this
  obtain ⟨ε, M', hε, hM', hN⟩ := C.nhd _ hU T
  refine ⟨M', hM', fun y hy => ?_⟩
  have hy' : Near (↑T) ε M' y := ⟨hy.1.trans hε.le, hy.2.1, hy.2.2⟩
  have hz : Near Set.univ 1 M (θ y) := hN y hy'
  have g1 : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
  obtain ⟨a1, a2⟩ := hθT y g1 hy.2.1
  exact ⟨by simp [a1], a2, hz.2.2⟩

theorem tr (hb : St_base) {T : Finset (Pl k)} {c : k} {a : G k m → ℂ} (ha : IsWhittakerTypeWeight T c a) (C0 : ℂ) (y0 : G k m) (hy : IsTrivialOffPlaces T y0) :
    IsWhittakerTypeWeight T c fun h : G k m => C0 * a (h * y0) where
  dep g h e := by
    have : a (g * y0) = a (h * y0) := ha.dep _ _ fun v hv => by rw [map_mul, map_mul, e v hv]
    simp only [this]
  eqv y g hu ho := by
    show C0 * a (y * g * y0) = _ * (C0 * a (g * y0))
    rw [mul_assoc y, ha.eqv y (g * y0) hu ho]; ring
  lev := by
    obtain ⟨M, hM, hL⟩ := ha.lev
    obtain ⟨M', hM', hN⟩ := lev_tr (hb.cmp k m) (T := T) (M := M) (fun z => y0⁻¹ * z * y0)
      ((continuous_const.mul continuous_id).mul continuous_const).continuousAt (by simp)
      (fun y g1 hA => ⟨by simp [g1, hy.1], fun v hv => by simp [hA v hv, hy.2 v hv]⟩)
    refine ⟨M', hM', fun y g hN' => ?_⟩
    show C0 * a (g * y * y0) = C0 * a (g * y0)
    have := hL (y0⁻¹ * y * y0) (g * y0) (hN y hN')
    rw [show g * y0 * (y0⁻¹ * y * y0) = g * y * y0 by group] at this
    rw [this]
  cpt := by
    obtain ⟨K, hK, hKa⟩ := ha.cpt
    refine ⟨(· * y0⁻¹) '' K, hK.image (continuous_mul_const _), fun g hg => ?_⟩
    obtain ⟨u, x, hx, hu, e⟩ := hKa _ (right_ne_zero_of_mul hg)
    refine ⟨u, x * y0⁻¹, ⟨x, hx, rfl⟩, hu, fun v hv => ?_⟩
    calc gv v g = gv v (g * y0) * (gv v y0)⁻¹ := by rw [map_mul, mul_inv_cancel_right]
      _ = gv v (u * x) * (gv v y0)⁻¹ := by rw [e v hv]
      _ = gv v (u * (x * y0⁻¹)) := by rw [← mul_assoc, map_mul _ (u * x), map_inv]

theorem dw (hb : St_base) (hW : InverseTransposeLongWeylRules) {T : Finset (Pl k)} {c : k} {a : G k m → ℂ} (ha : IsWhittakerTypeWeight T c a) : IsWhittakerTypeWeight T (-c) (du a) := by
  have := hb.adl k
  have ct : Continuous (transposeInverse₃ : G k m → G k m) := (hb.unimodular₂ k m).2.1
  exact
  { dep := fun g h e => by
      show a (wl m * transposeInverse₃ g) = a (wl m * transposeInverse₃ h)
      exact ha.dep _ _ fun v hv => by rw [gvF hW, gvF hW, e v hv]
    eqv := fun y g hu ho => by
      show a (wl m * transposeInverse₃ (y * g)) = psi (algebraMap k _ (-c) * sup 0 y) * a (wl m * transposeInverse₃ g)
      obtain ⟨hu2, hs⟩ := (hW (Ad k) m).2.2.2.1 y hu
      rw [weyl_inverse_transpose_mul hW, ha.eqv _ _ hu2 (on_conj hW ho), hs, map_neg, neg_mul, mul_neg]
    lev := by
      obtain ⟨M, hM, hL⟩ := ha.lev
      obtain ⟨M', hM', hN⟩ := lev_tr (hb.cmp k m) (T := T) (M := M) transposeInverse₃ ct.continuousAt (invTranspose_one_gl hW)
        (fun y g1 hA => ⟨by rw [archComponent_invTranspose hW, g1, invTranspose_one_gl hW], fun v hv => by rw [localComponent_invTranspose hW, hA v hv, invTranspose_one_gl hW]⟩)
      refine ⟨M', hM', fun y g hN' => ?_⟩
      show a (wl m * transposeInverse₃ (g * y)) = a (wl m * transposeInverse₃ g)
      rw [invTranspose_mul_eq hW, ← mul_assoc]
      exact hL (transposeInverse₃ y) (wl m * transposeInverse₃ g) (hN y hN')
    cpt := by
      obtain ⟨K, hK, hKa⟩ := ha.cpt
      refine ⟨(fun x => wl m * transposeInverse₃ x) '' K, hK.image (continuous_const.mul ct), fun g hg => ?_⟩
      obtain ⟨u, x, hx, hu, e⟩ := hKa _ hg
      refine ⟨wl m * transposeInverse₃ u * wl m, wl m * transposeInverse₃ x, ⟨x, hx, rfl⟩, ((hW (Ad k) m).2.2.2.1 u hu).1, fun v hv => ?_⟩
      rw [← weyl_inverse_transpose_mul hW, gvF hW, ← e v hv, ← gvF hW, weyl_inverse_transpose_involutive hW] }

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.St_base → GeneralLinearForms.ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → GeneralLinearForms.ConverseTheoremPreliminaries.WhittakerWeightDual := fun hb hW _ _ _ _ _ _ _ ha =>
  ⟨dw hb hW ha, fun C y hy => tr hb ha C y hy⟩

end
end GeneralLinearForms.Proofs₂.DualWhittakerFunction
