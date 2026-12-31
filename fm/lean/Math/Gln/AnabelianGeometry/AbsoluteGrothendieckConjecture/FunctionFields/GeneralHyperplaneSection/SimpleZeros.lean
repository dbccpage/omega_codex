import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.GeneralHyperplaneSection.OrdersOfCombinations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.GeneralHyperplaneSection.IndependenceOnHyperplane

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {F' : Type} [Field F']
  [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F']
  [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'}

theorem dx_sum_constant_mul_constExt (hι : IsConstExt k k' ι) {n : ℕ} (c : Fin n → k') (g : Fin n → F) :
    dx k' F' (∑ i, algebraMap k' F' (c i) * ι (g i)) =
      ∑ i, algebraMap k' F' (c i) * ι (dx k F (g i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul, dx_constExt_comm hι]

theorem exists_const_mul_of_wronskian_eq {f0 f1 : F} (h1 : f1 ≠ 0) (h : f1 * dx k F f0 = dx k F f1 * f0) :
    ∃ c : k, f0 = algebraMap k F c * f1 := by
  have hq : f0 = f0 / f1 * f1 := (div_mul_cancel₀ f0 h1).symm
  have hd : dx k F (f0 / f1) = 0 := by
    have h2 := congrArg (dx k F) hq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
    have e : f1 * f1 * dx k F (f0 / f1) = 0 := by
      have e1 : f1 * f1 * dx k F (f0 / f1) = f1 * dx k F f0 - (f0 / f1 * f1) * dx k F f1 := by
        rw [h2]; ring
      rw [e1, ← hq, h]; ring
    exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero h1 h1)
  obtain ⟨c, hc⟩ := exists_const_of_dx_eq_zero hd
  exact ⟨c, by rw [← hc]; exact hq⟩

theorem not_prop {n : ℕ} (f : Fin (n + 2) → F) (hf : LinearIndependent k f) (c : k)
    (h : f 0 = algebraMap k F c * f 1) : False := by
  have hsum : ∑ i, (Pi.single 0 1 - Pi.single 1 c : Fin (n + 2) → k) i • f i = 0 := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [h, Algebra.smul_def, sub_self]
  have := Fintype.linearIndependent_iff.1 hf _ hsum 0
  simp at this

theorem ord_eq_one_of_hyperplane_embedding (hι : IsConstExt k k' ι) {r m : ℕ} (f : Fin (r + 2) → F) (θ : Fin (r + 2) → k')
    (τ : Fin m → k') (hf : LinearIndependent k f) (h0 : θ 0 = 1)
    (hθτ : AlgebraicIndependent k (Sum.elim (fun i : Fin (r + 1) => θ i.succ) τ))
    {V' : Place k' F'} {φ : F →ₐ[k] k'} (hφ : IsVal ι V' φ) (hw1 : formOrder₂ V' (1 : F') = 0)
    (s : F') (hs : s = ∑ i, algebraMap k' F' (θ i) * ι (f i)) (hsne : s ≠ 0)
    (hZφ : ∑ i, θ i * φ (f i) = 0) : ord V' s = 1 := by
  have h1 : 1 ≤ ord V' s := by
    have := (ord_new hι hφ θ f).2 hZφ
    rw [← hs] at this
    exact this.resolve_left hsne
  by_contra hne
  have h2 : 2 ≤ ord V' s := by omega
  obtain ⟨hds0, hdsw⟩ := ordw_dx_eq_ord_sub_one V' (f := s) (by omega)
  rw [ordw_eq_ord_add_ordw_one V' hds0, hw1, add_zero] at hdsw
  have hds : dx k' F' s = ∑ i, algebraMap k' F' (θ i) * ι (dx k F (f i)) := by
    rw [hs]; exact dx_sum_constant_mul_constExt hι θ f
  have hdz : ∑ i, θ i * φ (dx k F (f i)) = 0 := by
    by_contra hne'
    have h3 := (ord_new hι hφ θ (fun i => dx k F (f i))).1 hne'
    rw [← hds] at h3
    omega
  have hTK := algebraicIndependent_fieldRange_of_hyperplane θ τ h0 hθτ f hf φ hZφ
  have he := cross_mul_eq_of_two_hyperplane_relations θ τ h0 φ hTK f (fun i => dx k F (f i)) hZφ hdz
  obtain ⟨c, hc⟩ := exists_const_mul_of_wronskian_eq (hf.ne_zero 1) he
  exact not_prop f hf c hc

theorem coeffs_proportional_of_divisor_le (hι : IsConstExt k k' ι) {n : ℕ} (f : Fin n → F) (hf : LinearIndependent k f)
    (θ w : Fin n → k') (s : F') (hs : s = ∑ i, algebraMap k' F' (θ i) * ι (f i)) (hsne : s ≠ 0)
    (hle : ∀ V' : Place k' F', ∑ i, algebraMap k' F' (w i) * ι (f i) = 0 ∨
      ord V' s ≤ ord V' (∑ i, algebraMap k' F' (w i) * ι (f i))) :
    ∃ c : k', ∀ i, w i = c * θ i := by
  by_cases h0 : ∑ i, algebraMap k' F' (w i) * ι (f i) = 0
  · exact ⟨0, fun i => by rw [zero_mul]; exact indep_img hι f hf w h0 i⟩
  · obtain ⟨c, hc⟩ := const_of_regular (k := k') (F := F')
      (f := (∑ i, algebraMap k' F' (w i) * ι (f i)) / s) (fun V' => by
        rw [ord_div V' h0 hsne]
        have := (hle V').resolve_left h0
        omega)
    refine ⟨c, fun i => sub_eq_zero.1 (indep_img hι f hf (fun i => w i - c * θ i) ?_ i)⟩
    have e : ∑ i, algebraMap k' F' (w i) * ι (f i) = algebraMap k' F' c * s := by
      rw [← hc, div_mul_cancel₀ _ hsne]
    have e2 : ∑ i, algebraMap k' F' (w i - c * θ i) * ι (f i) =
        ∑ i, algebraMap k' F' (w i) * ι (f i) - algebraMap k' F' c * s := by
      rw [hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sub, map_mul]; ring
    rw [e2, e, sub_self]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
