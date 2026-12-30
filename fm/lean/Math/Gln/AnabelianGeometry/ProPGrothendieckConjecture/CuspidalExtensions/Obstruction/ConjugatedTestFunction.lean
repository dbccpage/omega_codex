import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Obstruction.FixedTupleFormula

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical
variable {p : ℕ} [Fact p.Prime] {g n j : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F]
def conjTestFunction {R : Type} (x : F) (φ : LocallyConstant (Fin j → F) R) : LocallyConstant (Fin j → F) R :=
  ⟨fun t => φ (MulAut.conj x ∘ t), φ.2.comp_continuous (continuous_conj_comp_tuple.comp (continuous_const.prodMk continuous_id))⟩
theorem conjTestFunction_apply {R : Type} (x : F) (φ : LocallyConstant (Fin j → F) R) (t) : conjTestFunction x φ t = φ (MulAut.conj x ∘ t) := rfl
theorem sum_measureCocycle_eq_zero_of_cycle (hC : NoInvariantFunctional) (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) (a : ℕ) {o : F → TestFunctionFunctional p (Fin j → F)} (ho : ∀ x, IsPadicMeasure₂ (o x)) {m : TestFunctionFunctional p (Fin j → F)} (hm : IsPadicMeasure₂ m)
    (hb : ∀ x k (φ χ : LocallyConstant (Fin j → F) (ZMod (p ^ k))), (∀ t, χ t = ((p ^ a : ℕ) : ZMod (p ^ k)) * φ t) → o x k χ = m k (conjTestFunction x φ) - m k φ)
    {l k : ℕ} (x : Fin l → F) (ψ : Fin l → LocallyConstant (Fin j → F) (ZMod (p ^ k))) (hc : ∀ t, ∑ i, (ψ i (MulAut.conj (x i) ∘ t) - ψ i t) = 0) :
    ∑ i, o (x i) k (ψ i) = 0 := by
  have hp : ∀ k, p ^ k ≠ 0 := fun k => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨κ, κi, κe⟩ := exists_injective_zmod_addMonoidHom_mul (p ^ k) (p ^ a) (p ^ (k + a)) (hp _) (pow_add _ _ _)
  obtain ⟨ι, -, ιe⟩ := exists_injective_zmod_addMonoidHom_mul (p ^ a) (p ^ k) (p ^ (k + a)) (hp _) (by rw [pow_add, mul_comm])
  let M : ∀ k, LocallyConstant (Fin j → F) (ZMod (p ^ k)) →+ ZMod (p ^ k) := fun k => AddMonoidHom.mk' (m k) (hm.1 k)
  have h0 := hC p g n F S j a (M a) h fun y φ φ' e => by
    have := hb y a φ 0 fun t => by rw [ZMod.natCast_self, zero_mul]; rfl
    rw [show o y a 0 = 0 from (AddMonoidHom.mk' (o y a) ((ho y).1 a)).map_zero, eq_comm, sub_eq_zero] at this
    rw [show φ' = conjTestFunction y φ from LocallyConstant.ext e]
    exact this.symm
  let v : Fin l → LocallyConstant (Fin j → F) ℤ := fun i => (ψ i).map fun r => (r.val : ℤ)
  let N : LocallyConstant (Fin j → F) ℤ := ∑ i, (conjTestFunction (x i) (v i) - v i)
  have ev : ∀ {R : Type} [AddCommGroup R] (f : Fin l → LocallyConstant (Fin j → F) R) t, (∑ i, f i) t = ∑ i, f i t := fun f t => by
    have := map_sum (LocallyConstant.coeFnAddMonoidHom) f Finset.univ
    exact (congrFun this t).trans (Finset.sum_apply _ _ _)
  have Ne : ∀ t, N t = ∑ i, (((ψ i (MulAut.conj (x i) ∘ t)).val : ℤ) - (ψ i t).val) := fun t => ev _ t
  have Nd : ∀ t, ((p ^ k : ℕ) : ℤ) ∣ N t := fun t => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Ne, ← hc t]
    push_cast
    simp
  apply κi
  rw [map_zero, map_sum]
  have : ∀ i, κ (o (x i) k (ψ i)) = M _ (conjTestFunction (x i) ((v i).map Int.cast) - (v i).map Int.cast) := fun i => by
    rw [← (ho _).2 _ _ κ (ψ i) ((ψ i).map κ) fun _ => rfl, map_sub]
    refine hb _ _ _ _ fun t => ?_
    refine Eq.trans ?_ (κe _)
    simp [v]
  simp only [this]
  rw [← map_sum]
  refine (hm.2 _ _ ι (N.map fun r => ((r / (p ^ k : ℕ) : ℤ) : ZMod (p ^ a))) _ fun t => ?_).trans ?_
  · rw [ev, LocallyConstant.map_apply, Function.comp, ιe, ← Int.cast_natCast, ← Int.cast_mul, Int.mul_ediv_cancel' (Nd t), Ne, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (Int.cast_sub _ _).symm
  · refine (congrArg ι (h0 _ ?_)).trans (map_zero ι)
    have e1 : ∀ y : F, MulAut.conj y ∘ (1 : Fin j → F) = 1 := fun y => by ext; simp
    simp [Ne, e1]
def obC (ε : LocallyConstant (Fin j → F) ℤ_[p]) (o : F → TestFunctionFunctional p (Fin j → F)) : F → TestFunctionFunctional p (Fin j → F) :=
  fun x k φ => o x k (ε.map (PadicInt.toZModPow k) * φ)
omit [Pf F] in
theorem isParabolicMeasureCocycle_cutoff (S : ProPSurfaceGroup p g n F) (ε : LocallyConstant (Fin j → F) ℤ_[p]) (h : ∀ (x : F) t, ε (MulAut.conj x ∘ t) = ε t) {o : F → TestFunctionFunctional p (Fin j → F)}
    (ho : IsParabolicMeasureCocycle S o) : IsParabolicMeasureCocycle S (obC ε o) := by
  refine ⟨⟨fun x => ⟨fun k φ ψ => ?_, fun k k' θ φ ψ e => (ho.1.1 x).2 _ _ _ _ _ fun t => ?_⟩, fun k φ => ho.1.2.1 _ _,
    fun x y k φ ψ e => ho.1.2.2 _ _ _ _ _ fun t => ?_⟩, fun i k φ e => ho.2 _ _ _ fun t => ?_⟩
  · simp only [obC, mul_add, (ho.1.1 x).1]
  · simp only [LocallyConstant.mul_apply, LocallyConstant.map_apply, Function.comp, e]
    rw [mul_comm, mul_comm _ (φ t), addMonoidHom_zmod_mul_toZModPow]
  · change PadicInt.toZModPow k (ε t) * ψ t = _ * (PadicInt.toZModPow k (ε _) * φ _)
    rw [e t, h, mul_left_comm]
  · change PadicInt.toZModPow k (ε _) * φ _ = PadicInt.toZModPow k (ε _) * φ _
    rw [e t, h]
omit [Pf F] in
theorem isMeasureCoboundary_of_exists_measure {o : F → TestFunctionFunctional p (Fin j → F)} (h : ∃ m, IsPadicMeasure₂ m ∧ ∀ x, Bd 1 (MulAut.conj x ∘ ·) (o x) m) : IsMeasureCoboundary₂ o := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨fun k φ => m k φ - m k (LocallyConstant.const _ (φ 1)), ⟨⟨fun k φ ψ => ?_, fun k k' θ φ ψ e => ?_⟩, fun k r => sub_self _⟩, fun x k φ ψ e => ?_⟩
  · have : LocallyConstant.const (Fin j → F) ((φ + ψ) 1) = LocallyConstant.const _ (φ 1) + LocallyConstant.const _ (ψ 1) := rfl
    simp only [this, hm.1]
    ring
  · simp only [map_sub]
    rw [hm.2 _ _ θ φ ψ e, hm.2 _ _ θ (LocallyConstant.const _ (φ 1)) _ fun t => e 1]
  · have e1 : MulAut.conj x ∘ (1 : Fin j → F) = 1 := by ext; simp
    have := e 1
    simp only [e1, map_one, one_mul] at this
    simp only [this, h x k φ ψ e]
    ring
end ProPGrothendieck.CuspidalExtension
