import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.EigenspaceDuality.Form
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.SemilinearEigenfunctions

namespace AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂ AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {g m : ℕ} {E : Type} [Group E] [TopologicalSpace E]

def AdditiveMapHasWeight (r : E →* padicAbsGaloisGroup p) (κ : E →* MulAut F) (k : ℤ) (φ : F → ℂ_[p]) : Prop :=
  ∃ W : Subgroup E, IsOpen (W : Set E) ∧ ∀ e ∈ W, ∀ v : F, φ (κ e v) = chi p (r e) ^ k * r e • φ v
def Sk (r : E →* padicAbsGaloisGroup p) (κ : E →* MulAut F) (x : Fin (m + 1) → F) (k : ℤ) : Set (F → ℂ_[p]) :=
  {φ | IsContinuousAdditiveMap₃ φ ∧ (∀ c, φ (x c) = 0) ∧ AdditiveMapHasWeight r κ k φ}
def ActsCyclotomicallyOnCusps (r : E →* padicAbsGaloisGroup p) (κ : E →* MulAut F) (x : Fin (m + 1) → F) : Prop :=
  ∃ (e : Fin (m + 1) → Multiplicative ℤ_[p] →* F) (W : Subgroup E), (∀ c, Continuous (e c)) ∧
    (∀ c, e c (Multiplicative.ofAdd 1) = x c) ∧ IsOpen (W : Set E) ∧ ∀ d ∈ W, ∀ c, ∃ s : F,
      κ d (x c) = s * e c (Multiplicative.ofAdd ((padicCyclotomicChar (r d) : ℤ_[p]ˣ) : ℤ_[p])) * s⁻¹

variable [IsTopologicalGroup F] {α β : Fin g → F} {x : Fin (m + 1) → F} {r : E →* padicAbsGaloisGroup p} {κ : E →* MulAut F}

theorem additive_apply_padic_one_param [T2Space F] {φ : F → ℂ_[p]} (h : IsContinuousAdditiveMap₃ φ) (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (a : ℤ_[p]) :
    φ (e (Multiplicative.ofAdd a)) = GaussFieldAbelConverse.zc p a * φ (e (Multiplicative.ofAdd 1)) := by
  obtain ⟨hu, h1⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.hom_conj_padic_power_mul p ⊤ isOpen_univ (isHom_top_of_isContinuousAdditiveMap h) e he 1 1 (Subgroup.mem_top _) a
  simp only [one_mul, mul_one, inv_one] at h1
  exact h1

theorem mem_span_cuspidal_weight_zero_one [T2Space F] (hp : p ≠ 2) (hr : ∀ W : Subgroup E, IsOpen (W : Set E) → IsOpen (W.map r : Set (padicAbsGaloisGroup p)))
    (hk : ActsCyclotomicallyOnCusps r κ x) {φ : F → ℂ_[p]} (hc : ∀ c, φ (x c) = 0)
    (hW : φ ∈ Submodule.span ℂ_[p] {ψ : F → ℂ_[p] | IsContinuousAdditiveMap₃ ψ ∧ (AdditiveMapHasWeight r κ 0 ψ ∨ AdditiveMapHasWeight r κ 1 ψ)}) :
    φ ∈ Submodule.span ℂ_[p] (Sk r κ x 0 ∪ Sk r κ x 1) := by
  classical
  obtain ⟨n, c, ψ, rfl⟩ := Submodule.mem_span_set'.1 hW
  clear hW
  obtain ⟨e, W0, he, he1, hW0, hx⟩ := hk
  have h1 : ∀ i, ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ AdditiveMapHasWeight r κ k (ψ i : F → ℂ_[p]) := fun i =>
    (ψ i).2.2.elim (fun h => ⟨0, .inl rfl, h⟩) fun h => ⟨1, .inr rfl, h⟩
  choose k hk W hW hW' using h1
  have hm : ∀ i, IsContinuousAdditiveMap₃ (ψ i : F → ℂ_[p]) := fun i => (ψ i).2.1
  have ho : IsOpen ((W0 ⊓ ⨅ i, W i : Subgroup E) : Set E) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hW0.inter (isOpen_iInter_of_finite hW)
  have hcore := relation_mem_span_invariant_relations hp _ (hr _ ho) (X := Fin (m + 1)) (fun i => k i - 1) (fun i b => (ψ i : F → ℂ_[p]) (x b))
    (by
      rintro _ ⟨d, hd, rfl⟩ b
      refine ⟨b, fun i => ?_⟩
      obtain ⟨s, hs⟩ := hx d hd.1 b
      have h2 := hW' i d (Subgroup.mem_iInf.1 hd.2 i) (x b)
      rw [hs, continuousAdditiveMap_conj (hm i), additive_apply_padic_one_param (hm i) _ (he b), he1] at h2
      refine mul_left_cancel₀ (cyclotomicChar_ne_zero (r d)) (h2.trans ?_)
      rw [← mul_assoc, zpow_sub_one₀ (cyclotomicChar_ne_zero _), mul_comm (chi p (r d)), inv_mul_cancel_right₀ (cyclotomicChar_ne_zero _)])
    _ c le_rfl (fun b => by simpa using hc b)
  clear hc
  induction hcore using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact add_mem ha hb
  | smul a b _ hb =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    exact Submodule.smul_mem _ _ hb
  | mem d hd =>
    obtain ⟨hd, k0, hk0, hfix⟩ := hd
    by_cases hz : ∀ i, d i = 0
    · simp [hz]
    obtain ⟨i0, hi0⟩ := not_forall.1 hz
    have ev : ∀ v, (∑ i, d i • (ψ i : F → ℂ_[p])) v = ∑ i, d i * (ψ i : F → ℂ_[p]) v := fun v => by simp
    have hE : (∑ i, d i • (ψ i : F → ℂ_[p])) ∈ Sk r κ x (k i0) := by
      refine ⟨⟨?_, fun u v => ?_⟩, fun b => (ev _).trans (hd b), _, ho, fun e he v => ?_⟩
      · exact (continuous_finsetSum _ fun i _ => continuous_const.mul (hm i).1).congr fun v => (ev v).symm
      · simp only [ev, (hm _).2, mul_add, Finset.sum_add_distrib]
      · rw [ev, ev, absGalois_smul_finset_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [absGalois_smul_mul₂, hfix _ ⟨e, he, rfl⟩ i, hW' i e (Subgroup.mem_iInf.1 he.2 i)]
        by_cases hi : d i = 0
        · rw [hi, zero_mul, zero_mul, mul_zero]
        · have h1 : k i - 1 = k0 := hk0 i hi
          have h2 : k i0 - 1 = k0 := hk0 i0 hi0
          rw [show k i = k i0 by omega]
          ring
    refine Submodule.subset_span ?_
    rcases hk i0 with h | h
    · rw [h] at hE; exact .inl hE
    · rw [h] at hE; exact .inr hE

theorem cuspidalSymplecticForm_weight_zero_eq_zero [CompactSpace F] (hp : p ≠ 2) (hM : MarkSys p α β x)
    (hr : ∀ W : Subgroup E, IsOpen (W : Set E) → IsOpen (W.map r : Set (padicAbsGaloisGroup p))) (hk : ActsCyclotomicallyOnCusps r κ x)
    {φ ψ : F → ℂ_[p]} (hφ : φ ∈ Sk r κ x 0) (hψ : ψ ∈ Sk r κ x 0) : cuspidalSymplecticForm α β φ ψ = 0 := by
  obtain ⟨e, W0, he, he1, hW0, hx⟩ := hk
  obtain ⟨a1, a2, W1, a3, a4⟩ := hφ
  obtain ⟨b1, b2, W2, b3, b4⟩ := hψ
  refine tate_twist_invariant_eq_zero hp _ (hr (W0 ⊓ W1 ⊓ W2) ((hW0.inter a3).inter b3)) 1 one_ne_zero _ ?_
  rintro _ ⟨d, hd, rfl⟩
  have h := cuspidalSymplecticForm_comp_eq_mul hM a1 b1 a2 b2 e he he1 (κ d).toMonoidHom _ (Equiv.refl _) (hx d hd.1.1)
  rw [zpow_one]
  refine Eq.trans ?_ h
  simp only [cuspidalSymplecticForm, MulEquiv.coe_toMonoidHom, a4 d hd.1.2, b4 d hd.2, zpow_zero, one_mul, padicAbsGalois_smul_def, map_sum,
    map_sub, map_mul]

end
end AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
