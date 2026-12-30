import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Cocycles

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q]
def leftTranslateTestFn {R : Type} (s : Q) (φ : LocallyConstant Q R) : LocallyConstant Q R := φ.comap ⟨(s * ·), by fun_prop⟩
theorem leftTranslateTestFn_apply {R : Type} (s : Q) (φ : LocallyConstant Q R) (t : Q) : leftTranslateTestFn s φ t = φ (s * t) := rfl
theorem e2_zero {X : Type} [TopologicalSpace X] {m : TestFunctionFunctional p X} (h : IsPadicMeasure₂ m) (k : ℕ) : m k 0 = 0 := by
  have := h.1 k 0 0
  simpa using this
theorem e2_uniq {R : Type} [AddCommGroup R] (S : ProPSurfaceGroup p g 0 Q) (d d' : Q → Q → R) (h1 : ∀ s, IsLocallyConstant (d · s)) (h1' : ∀ s, IsLocallyConstant (d' · s))
    (h2 : ∀ x y s, d (x * y) s = d x s + d y (s * x)) (h2' : ∀ x y s, d' (x * y) s = d' x s + d' y (s * x))
    (ha : ∀ i s, d (S.a i) s = d' (S.a i) s) (hb : ∀ i s, d (S.b i) s = d' (S.b i) s) (x s : Q) : d x s = d' x s := by
  have o1 : ∀ s, d 1 s = 0 := fun s => by simpa using h2 1 1 s
  have o2 : ∀ s, d' 1 s = 0 := fun s => by simpa using h2' 1 1 s
  have key : ∀ x ∈ Subgroup.closure (Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1)), ∀ s, d x s = d' x s := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      exacts [ha i, hb i, i.elim0]
    | one => intro s; rw [o1, o2]
    | mul x y _ _ hx hy => intro s; rw [h2, h2', hx, hy]
    | inv x _ hx =>
      intro s
      have e1 := h2 x⁻¹ x s
      have e2 := h2' x⁻¹ x s
      rw [inv_mul_cancel, o1, hx] at e1
      rw [inv_mul_cancel, o2] at e2
      exact add_right_cancel (e1.symm.trans e2)
  have hc : IsClosed {x | d x s - d' x s = 0} := ((h1 s).sub (h1' s)).isClosed_fiber 0
  have := hc.closure_subset_iff.2 (fun x hx => sub_eq_zero.2 (key x hx s)) (S.dense x)
  exact sub_eq_zero.1 this
theorem e2_char (hK : SurfaceGroupBasicProperties) (S : ProPSurfaceGroup p g 0 Q) (u v : Fin g → ℤ_[p]) :
    ∃ l : Q →ₜ* Multiplicative ℤ_[p], (∀ i, l (S.a i) = ofAdd (u i)) ∧ ∀ i, l (S.b i) = ofAdd (v i) := by
  obtain ⟨h1, h2, -⟩ := hK.2.2.1 p
  obtain ⟨l, ⟨a, b, -⟩, -⟩ := hK.2.1 p g 0 Q S (Multiplicative ℤ_[p]) h2 (fun i => ofAdd (u i)) (fun i => ofAdd (v i)) (fun i => i.elim0)
    (by simp [rel])
  exact ⟨l, a, b⟩
theorem e2_ret (hK : SurfaceGroupBasicProperties) (S : ProPSurfaceGroup p (g + 2) 0 Q) (q : Q) (hq : SameAbelianizationClass p q (S.a 0)) :
    ∃ r : C(Q, Q), (∀ t, r (t * q) = r t) ∧ ∀ (R : Type) (φ : LocallyConstant Q R), (∀ t, φ (t * q) = φ t) → ∀ t, φ (r t) = φ t := by
  obtain ⟨l, ha, -⟩ := e2_char hK S (fun _ => 1) 0
  obtain ⟨w, hw, -⟩ := (hK.2.2.1 p).2.2 Q S.pro q
  refine ⟨⟨fun t => t * (w (l t))⁻¹, by fun_prop⟩, fun t => ?_, fun R φ h t => ?_⟩
  · change t * q * (w (l (t * q)))⁻¹ = t * (w (l t))⁻¹
    rw [map_mul, hq l, ha, map_mul, hw]; group
  · change φ (t * (w (l t))⁻¹) = φ t
    rw [← map_inv]
    have hc : IsClosed {y : ℤ_[p] | φ (t * w (ofAdd y)) = φ t} :=
      (φ.isLocallyConstant.isClosed_fiber (φ t)).preimage (f := fun y : ℤ_[p] => t * w (ofAdd y)) (by fun_prop)
    refine (PadicInt.denseRange_natCast (p := p)).induction_on (p := fun y => φ (t * w (ofAdd y)) = φ t) (toAdd (l t)⁻¹) hc fun n => ?_
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ofAdd_add, map_mul w, hw, ← mul_assoc, h, ih]
theorem e2_meas (hK : SurfaceGroupBasicProperties) (hX : FunctionalsExtendToMeasures) (hC : CyclesFromUniqueCocycles) (S : ProPSurfaceGroup p (g + 2) 0 Q) (q : Q) (hq : SameAbelianizationClass p q (S.a 0)) :
    ∃ ma mb : Fin (g + 2) → TestFunctionFunctional p Q, (∀ i, IsPadicMeasure₂ (ma i)) ∧ (∀ i, IsPadicMeasure₂ (mb i)) ∧
      (∀ k (ξ : LocallyConstant Q (ZMod (p ^ k))) ψ ω, (∀ t, ξ (t * q) = ξ t) → IsDualChain₂ S.a S.b (fun x t => ξ t - ξ (x⁻¹ * t)) ψ ω →
        ∑ i, (ma i k (ψ i) + mb i k (ω i)) = 0) ∧
      (∀ i k r, ma i k (LocallyConstant.const _ r) = 0) ∧ ∀ i k r, mb i k (LocallyConstant.const _ r) = if i = 0 then r else 0 := by
  obtain ⟨m, hm, H⟩ := hX p Q (Fin (g + 2) ⊕ Fin (g + 2))
    (fun k Ψ r => ∃ z, IsCosetFunctionCocycle q z ∧ IsDualChain₂ S.a S.b z (fun i => Ψ (.inl i)) (fun i => Ψ (.inr i)) ∧ r = - z q 1)
    (by
      rintro k r ⟨z, h1, h2, rfl⟩
      have := (hC p _ Q S q k 0 0 (by simp) (by simp) (by simp)).unique ⟨h1, h2⟩ (y₂ := fun _ _ => 0)
        ⟨⟨IsLocallyConstant.const _, by simp, by simp⟩, fun i t => by simp⟩
      simp [this])
    (by
      rintro k ψ ψ' r r' ⟨z, h1, h2, rfl⟩ ⟨z', h1', h2', rfl⟩
      refine ⟨fun x t => z x t + z' x t, ⟨h1.1.add h1'.1, fun x t => by simp only [h1.2.1, h1'.2.1], fun x y t => ?_⟩, fun i t => ?_, by ring⟩
      · simp only [h1.2.2, h1'.2.2]; ring
      · simp only [(h2 i t).1, (h2 i t).2, (h2' i t).1, (h2' i t).2, Pi.add_apply, LocallyConstant.add_apply]
        exact ⟨by ring, trivial⟩)
    (by
      rintro k k' θ ψ ψ' r ⟨z, h1, h2, rfl⟩ h
      refine ⟨fun x t => θ (z x t), ⟨h1.1.comp θ, fun x t => by simp only [h1.2.1], fun x y t => ?_⟩, fun i t => ?_, by simp⟩
      · simp only [h1.2.2, map_add]
      · simp only [(h2 i t).1, (h2 i t).2, h, map_neg, and_self])
  have H' : ∀ k z ψ ω, IsCosetFunctionCocycle q z → IsDualChain₂ S.a S.b z ψ ω → ∑ i, (m (.inl i) k (ψ i) + m (.inr i) k (ω i)) = - z q 1 := by
    intro k z ψ ω h1 h2
    have := H k (Sum.elim ψ ω) _ ⟨z, h1, h2, rfl⟩
    rwa [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at this
  have Hc : ∀ k r (u v : Fin (g + 2) → ℤ_[p]), ∑ i, (m (.inl i) k (LocallyConstant.const _ (PadicInt.toZModPow k (v i) * r)) +
      m (.inr i) k (LocallyConstant.const _ (PadicInt.toZModPow k (u i) * r))) = PadicInt.toZModPow k (u 0) * r := by
    intro k r u v
    obtain ⟨l, ha, hb⟩ := e2_char hK S (-u) v
    rw [H' k (fun x _ => PadicInt.toZModPow k (toAdd (l x)) * r)]
    · simp [hq l, ha]
    · refine ⟨((isLocallyConstant_toZModPow₉ k).comp_continuous (f := fun y : Q × Q => toAdd (l y.1)) (by fun_prop)).comp (· * r), fun _ _ => rfl, fun x y t => ?_⟩
      simp [add_mul]
    · intro i t
      simp [dA, dB, ha, hb]; constructor <;> ring
  have c0 : ∀ i k, m i k (LocallyConstant.const _ 0) = 0 := fun i k => e2_zero (hm i) k
  refine ⟨fun i => m (.inl i), fun i => m (.inr i), fun _ => hm _, fun _ => hm _, fun k ξ ψ ω h1 h2 => ?_, fun i k r => ?_, fun i k r => ?_⟩
  · rw [H' k _ ψ ω ⟨?_, fun x t => ?_, fun x y t => ?_⟩ h2]
    · have := h1 q⁻¹
      simp at this
      simp [this]
    · exact (ξ.isLocallyConstant.comp_continuous continuous_snd).sub
        (ξ.isLocallyConstant.comp_continuous (f := fun y : Q × Q => y.1⁻¹ * y.2) (by fun_prop))
    · simp only [← mul_assoc, h1]
    · simp [mul_assoc]
  · have := Hc k r 0 (Pi.single i 1)
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj, c0]) (by simp)] at this
    simpa [c0] using this
  · have := Hc k r (Pi.single i 1) 0
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj, c0]) (by simp)] at this
    split_ifs with h
    · subst h; simpa [c0] using this
    · simpa [c0, Pi.single_eq_of_ne' h] using this
end
end ProPGrothendieck.CuspidalExtension
