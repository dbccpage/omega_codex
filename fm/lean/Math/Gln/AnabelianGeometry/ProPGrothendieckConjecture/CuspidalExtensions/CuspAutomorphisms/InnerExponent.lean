import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Shuffles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.CharacterLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n j : ℕ} {F : Type} [Group F] [TopologicalSpace F]

theorem exists_Tv_of_continuous {X : Type} [TopologicalSpace X] {k : ℕ} (b : ℤ_[p]) (τ : X → X) (h : Continuous τ) (φ : LocallyConstant X (ZMod (p ^ k))) : ∃ ψ, IsScaledPullback b τ φ ψ :=
  ⟨⟨fun t => PadicInt.toZModPow k b * φ (τ t), (φ.isLocallyConstant.comp_continuous h).comp (PadicInt.toZModPow k b * ·)⟩, fun _ => rfl⟩

theorem continuous_comp_left_tuple (σ : F → F) (h : Continuous σ) : Continuous fun t : Fin j → F => σ ∘ t := continuous_pi fun i => h.comp (continuous_apply i)

theorem Mz_map_const_mul {X : Type} [TopologicalSpace X] {m : TestFunctionFunctional p X} (h : IsPadicMeasure₂ m) {k : ℕ} (r : ZMod (p ^ k)) (φ ψ : LocallyConstant X (ZMod (p ^ k)))
    (e : ∀ t, ψ t = r * φ t) : m k ψ = r * m k φ := h.2 k k (AddMonoidHom.mulLeft r) φ ψ e

theorem exists_Mv_of_continuous (σ : MulAut F) (h : Continuous σ) (u : ℤ_[p]ˣ) (o : F → TestFunctionFunctional p (Fin j → F)) : ∃ o', IsScaledTransportOf σ u o o' := by
  choose T hT using fun k φ => exists_Tv_of_continuous (k := k) ((u : ℤ_[p]) ^ j) (σ ∘ · : (Fin j → F) → _) (continuous_comp_left_tuple σ h) φ
  refine ⟨fun f k φ => o (σ⁻¹ f) k (T k φ), fun x k φ ψ e => ?_⟩
  have : T k φ = ψ := LocallyConstant.ext fun t => (hT k φ t).trans (e t).symm
  simp [this]

theorem Mv_trans₂ {σ τ : MulAut F} (h : Continuous τ) {u v : ℤ_[p]ˣ} {o o' o'' : F → TestFunctionFunctional p (Fin j → F)} (a : IsScaledTransportOf σ u o o') (b : IsScaledTransportOf τ v o' o'') :
    IsScaledTransportOf (τ * σ) (v * u) o o'' := fun x k φ ψ e => by
  obtain ⟨ξ, hξ⟩ := exists_Tv_of_continuous ((v : ℤ_[p]) ^ j) (τ ∘ · : (Fin j → F) → _) (continuous_comp_left_tuple τ h) φ
  refine (b (σ x) k φ ξ hξ).trans (a x k ξ ψ fun t => ?_)
  rw [e, hξ, Units.val_mul, mul_pow, map_mul, mul_comm (PadicInt.toZModPow k _), mul_assoc]
  rfl

theorem isScaledTransportOf_sub {σ : MulAut F} {u : ℤ_[p]ˣ} {o o' q q' : F → TestFunctionFunctional p (Fin j → F)} (a : IsScaledTransportOf σ u o o') (b : IsScaledTransportOf σ u q q') :
    IsScaledTransportOf σ u (o - q) (o' - q') := fun x k φ ψ e => by
  simp only [Pi.sub_apply, a x k φ ψ e, b x k φ ψ e]

theorem aut_comp_conj_comp (σ : MulAut F) (y : F) (t : Fin j → F) : σ ∘ MulAut.conj y ∘ t = MulAut.conj (σ y) ∘ σ ∘ t := by
  funext i; simp

theorem Tv_conj_invariant {σ : MulAut F} {y : F} {b : ℤ_[p]} {k : ℕ} {φ ψ : LocallyConstant (Fin j → F) (ZMod (p ^ k))} (h : IsScaledPullback b (σ ∘ ·) φ ψ)
    (e : ∀ t, φ (MulAut.conj (σ y) ∘ t) = φ t) (t : Fin j → F) : ψ (MulAut.conj y ∘ t) = ψ t := by
  rw [h, h]; beta_reduce; rw [aut_comp_conj_comp, e]

theorem Bc_sum_eq_zero_of_cycle {o : F → TestFunctionFunctional p (Fin j → F)} [IsTopologicalGroup F] (h : IsMeasureCoboundary₂ o) {k l : ℕ} (x : Fin l → F) (ψ : Fin l → LocallyConstant (Fin j → F) (ZMod (p ^ k)))
    (e : ∀ t, ∑ i, (ψ i (MulAut.conj (x i) ∘ t) - ψ i t) = 0) : ∑ i, o (x i) k (ψ i) = 0 := by
  obtain ⟨m, hm, h⟩ := h
  choose T hT using fun i => exists_Tv_of_continuous 1 (MulAut.conj (x i) ∘ · : (Fin j → F) → _) (continuous_comp_left_tuple _ (by simp only [MulAut.conj]; show Continuous fun z => x i * z * (x i)⁻¹; fun_prop)) (ψ i)
  let M := AddMonoidHom.mk' (m k) (hm.1.1 k)
  have : ∑ i, (T i - ψ i) = 0 := LocallyConstant.ext fun t => by
    rw [← LocallyConstant.evalRingHom_apply, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (e t)
    show T i t - _ = _
    rw [hT, map_one, one_mul]
  calc _ = ∑ i, M (T i - ψ i) := Finset.sum_congr rfl fun i _ => by rw [map_sub]; exact h _ k _ _ (hT i)
    _ = 0 := by rw [← map_sum, this, map_zero]

variable [Pf F]
theorem continuous_mulAut_conj₂ (y : F) : Continuous (MulAut.conj y) := by show Continuous fun z => y * z * y⁻¹; fun_prop

theorem conj_invariant_of_invariant_generator (c : Multiplicative ℤ_[p] →ₜ* F) {R : Type} (φ : LocallyConstant (Fin j → F) R) (h : ∀ t, φ (MulAut.conj (c (ofAdd 1)) ∘ t) = φ t)
    (s : Multiplicative ℤ_[p]) (t : Fin j → F) : φ (MulAut.conj (c s) ∘ t) = φ t := by
  have : ∀ s : ℤ_[p], φ (MulAut.conj (c (ofAdd s)) ∘ t) = φ t := fun s => by
    refine (PadicInt.denseRange_natCast (p := p)).induction_on s ?_ fun a => ?_
    · refine ((φ.isLocallyConstant.comp_continuous (f := fun s : ℤ_[p] => MulAut.conj (c (ofAdd s)) ∘ t) ?_).isClosed_fiber _)
      refine continuous_pi fun i => ?_
      show Continuous fun s : ℤ_[p] => c (ofAdd s) * t i * (c (ofAdd s))⁻¹
      fun_prop
    · induction a with
      | zero => simp
      | succ a ih => rw [Nat.cast_succ, add_comm, ofAdd_add, map_mul, map_mul, ← ih, ← h (MulAut.conj _ ∘ t)]; rfl
  exact this s

theorem cocycle_cusp_eq_toZModPow_mul {o : F → TestFunctionFunctional p (Fin j → F)} (ho : Zce o) (c : Multiplicative ℤ_[p] →ₜ* F) {k : ℕ} (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k)))
    (h : ∀ t, φ (MulAut.conj (c (ofAdd 1)) ∘ t) = φ t) (s : ℤ_[p]) : o (c (ofAdd s)) k φ = PadicInt.toZModPow k s * o (c (ofAdd 1)) k φ := by
  have H : ∀ y, o (c (ofAdd 1) * y) k φ = o (c (ofAdd 1)) k φ + o y k φ := fun y => ho.1.2.2 _ y k φ φ fun t => by simp [h]
  refine (PadicInt.denseRange_natCast (p := p)).induction_on s ?_ fun a => ?_
  · have := (((ho.1.2.1 k φ).comp_continuous (f := fun s : ℤ_[p] => c (ofAdd s)) (by fun_prop)).comp₂ (isLocallyConstant_toZModPow₉ k)
      fun a b => a - b * o (c (ofAdd 1)) k φ).isClosed_fiber 0
    simpa [sub_eq_zero] using this
  · induction a with
    | zero => simpa using H 1
    | succ a ih => rw [Nat.cast_succ, add_comm, ofAdd_add, map_mul, H, ih]; simp [add_mul]

variable (S : ProPSurfaceGroup p g n F)
def vanishesOnCuspGroups (o : F → TestFunctionFunctional p (Fin j → F)) : Prop := ∀ i y s k (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))),
  (∀ s' t, φ (MulAut.conj (y * S.c i s' * y⁻¹) ∘ t) = φ t) → o (y * S.c i s * y⁻¹) k φ = 0
variable {S} {o o' : F → TestFunctionFunctional p (Fin j → F)}
theorem Kc_of_vanishesOnCuspGroups (h : vanishesOnCuspGroups S o) : IsCoboundaryOnCusps S o := fun i k φ e => by
  simpa using h i 1 (ofAdd 1) k φ fun s t => by simpa using conj_invariant_of_invariant_generator (S.c i) φ e s t

theorem vanishesOnCuspGroups_of_Kc (ho : Zce o) (h : IsCoboundaryOnCusps S o) : vanishesOnCuspGroups S o := fun i y s k φ e => by
  obtain ⟨ψ, hψ⟩ := exists_Tv_of_continuous 1 (MulAut.conj y ∘ · : (Fin j → F) → _) (continuous_comp_left_tuple _ (continuous_mulAut_conj₂ y)) φ
  have h1 := ho.1.2.2 y (S.c i s) k φ ψ hψ
  have h2 := ho.1.2.2 (y * S.c i s * y⁻¹) y k φ φ fun t => by simp only [e, map_one, one_mul]
  have h3 : ∀ t, ψ (MulAut.conj (S.c i (ofAdd 1)) ∘ t) = ψ t := Tv_conj_invariant hψ (e _)
  have h4 := cocycle_cusp_eq_toZModPow_mul ho (S.c i) ψ h3 (toAdd s)
  rw [h i k ψ h3, ofAdd_toAdd] at h4
  rw [inv_mul_cancel_right] at h2
  linear_combination h1 - h2 + h4

omit [Pf F] in
theorem vanishesOnCuspGroups_of_Bc (h : IsMeasureCoboundary₂ o) : vanishesOnCuspGroups S o := fun i y s k φ e => by
  obtain ⟨m, -, h⟩ := h
  rw [h _ k φ φ fun t => by simp only [e, map_one, one_mul], sub_self]

omit [Pf F] in
theorem vanishesOnCuspGroups_sub (a : vanishesOnCuspGroups S o) (b : vanishesOnCuspGroups S o') : vanishesOnCuspGroups S (o - o') := fun i y s k φ e => by
  simp only [Pi.sub_apply, a i y s k φ e, b i y s k φ e, sub_self]

theorem Bc_sub_of_Mv_conj (ho : Zce o) (y : F) (h : IsScaledTransportOf (MulAut.conj y) 1 o o') : IsMeasureCoboundary₂ (o' - o) := by
  refine ⟨o y, ho.2 y, fun f k φ ψ e => ?_⟩
  obtain ⟨ξ, hξ⟩ := exists_Tv_of_continuous 1 (MulAut.conj y ∘ · : (Fin j → F) → _) (continuous_comp_left_tuple _ (continuous_mulAut_conj₂ y)) φ
  have h1 := h (y⁻¹ * f * y) k φ ξ (by simpa using hξ)
  have h2 := ho.1.2.2 f y k φ ψ e
  have h3 := ho.1.2.2 y (y⁻¹ * f * y) k φ ξ hξ
  rw [show MulAut.conj y (y⁻¹ * f * y) = f by simp [mul_assoc]] at h1
  rw [show y * (y⁻¹ * f * y) = f * y by group] at h3
  simp only [Pi.sub_apply]
  linear_combination h1 - h3 + h2

theorem unit_eq_one_of_inner (hC : HyperbolicSurfaceCuspLemma) (hK : SurfaceGroupBasicProperties) (hg : 2 < 2 * g + n) (y : F) (u : ℤ_[p]ˣ) (h : S.HasCuspExponent (MulAut.conj y) u) : u = 1 := by
  rcases n with _ | n
  · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    obtain ⟨l, m, e⟩ := pairing_exists_cupForm_eq_one hK S
    have H : ∀ l : F →ₜ* Multiplicative ℤ_[p], l ∘ MulAut.conj y = l := fun l => by funext z; simp
    have := h.2 l m (fun i => i.elim0) fun i => i.elim0
    rw [H, H, e, mul_one] at this
    exact Units.ext this.symm
  · obtain ⟨i, hi⟩ := h.1 0
    exact (((hC p g _ F S hg).2.2 0).2.2 i u (hi.trans (isConj_iff.2 ⟨y⁻¹, by simp [mul_assoc]⟩))).2
end
end ProPGrothendieck.CuspidalExtension
