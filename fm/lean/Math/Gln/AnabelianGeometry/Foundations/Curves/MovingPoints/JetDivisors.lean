import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.JetVanishing

namespace PadicSections
namespace G

open PadicSections.B PadicSections.K.PlaceFunctionValue

variable {k F : Type} [Field k] [Field F] [Algebra k F]

open Classical in
theorem movingPointsDivisor_one_apply {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ}
    (zP : Fin N → HPlace k K₁ → HPlace k F) (P : HPlace k K₁) (w : HPlace k F) :
    (MovingPointsDivisor zP (fun _ => 1) P) w = ∑ j, if zP j P = w then (1 : ℤ) else 0 := by
  classical
  unfold MovingPointsDivisor
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finsupp.single_apply]

theorem movingPointsDivisor_apply_self_eq_one {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ}
    {zP : Fin N → HPlace k K₁ → HPlace k F} {P : HPlace k K₁}
    (hinj : Function.Injective (fun j => zP j P)) (j : Fin N) :
    (MovingPointsDivisor zP (fun _ => 1) P) (zP j P) = 1 := by
  classical
  rw [movingPointsDivisor_one_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (hinj h)
  · intro h; exact absurd (Finset.mem_univ j) h

theorem movingPointsDivisor_apply_eq_zero {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ}
    {zP : Fin N → HPlace k K₁ → HPlace k F} {P : HPlace k K₁} {w : HPlace k F}
    (hw : ∀ j, zP j P ≠ w) : (MovingPointsDivisor zP (fun _ => 1) P) w = 0 := by
  classical
  rw [movingPointsDivisor_one_apply]
  exact Finset.sum_eq_zero fun j _ => if_neg (hw j)

theorem OOpMvD_unif_eq {w : HPlace k F} {u u' : F} (hu : IsUnif w u) (hu' : IsUnif w u') :
    w.1.valuation u = w.1.valuation u' :=
  le_antisymm (hu'.2 _ hu.1) (hu.2 _ hu'.1)

theorem OOpMvD_mem {E : HDiv k F} {f : F} (hf : InL E f) {w : HPlace k F} {u : F}
    (hu : IsUnif w u) (hE : E w = 0) : f ∈ w.1 := by
  have h := hf w u hu
  rw [hE, neg_zero, zpow_zero] at h
  exact (w.1.valuation_le_one_iff _).1 h

theorem OOpMvD_ord_of_jet {t : F} {n : ℕ} {J : Fin n → (F →ₗ[k] F)} (hJ : OOpMvC_Spec t n J)
    {w : HPlace k F} {c : k} (hc : IsUnif w (t - algebraMap k F c)) {g : F} (hg : g ∈ w.1)
    (h0 : ∀ i, PlaceValue w (J i g) = 0) :
    w.1.valuation g ≤ w.1.valuation (t - algebraMap k F c) ^ n := by
  obtain ⟨-, a, ha, hle⟩ := hJ w c hc g hg
  have hz : ∀ i, a i = 0 := fun i => by rw [← placeValue_eq (ha i), h0 i]
  simpa [hz] using hle

theorem OOpMvD_jet_of_ord {t : F} {n : ℕ} {J : Fin n → (F →ₗ[k] F)} (hJ : OOpMvC_Spec t n J)
    {w : HPlace k F} {c : k} (hc : IsUnif w (t - algebraMap k F c)) {g : F} (hg : g ∈ w.1)
    (hle : w.1.valuation g ≤ w.1.valuation (t - algebraMap k F c) ^ n) :
    ∀ i, PlaceValue w (J i g) = 0 := by
  obtain ⟨-, a, ha, hle'⟩ := hJ w c hc g hg
  have hu0 : t - algebraMap k F c ≠ 0 := by
    intro h; apply Voc_unif_ne_zero w hc; rw [h, map_zero]
  have hs : w.1.valuation (∑ i, algebraMap k F (a i) * (t - algebraMap k F c) ^ (i : ℕ)) ≤
      w.1.valuation (t - algebraMap k F c) ^ n := by
    have e : ∑ i, algebraMap k F (a i) * (t - algebraMap k F c) ^ (i : ℕ) =
        g - (g - ∑ i, algebraMap k F (a i) * (t - algebraMap k F c) ^ (i : ℕ)) := by ring
    rw [e]; exact (w.1.valuation.map_sub _ _).trans (max_le hle hle')
  have := OOpMvC_poly_zero w hc.1 hu0 n a hs
  intro i
  rw [placeValue_eq (ha i), this]; rfl

theorem inL_sub_movingPointsDivisor_of_jets_eq_zero {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ}
    {zP : Fin N → HPlace k K₁ → HPlace k F} {E : HDiv k F} {t : F} {P : HPlace k K₁}
    {n : ℕ} {J : Fin n → (F →ₗ[k] F)} (hJ : OOpMvC_Spec t n J) (hadm : IsAdmissibleMovingPlace zP E t P)
    {f : F} (hf : InL E f) (h0 : ∀ j i, PlaceValue (zP j P) (J i f) = 0) :
    InL (E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P) f := by
  intro w u hu
  by_cases hw : ∃ j, zP j P = w
  · obtain ⟨j, rfl⟩ := hw
    obtain ⟨c, hc⟩ := hadm.2.2 j
    have hfm : f ∈ (zP j P).1 := OOpMvD_mem hf hc (hadm.2.1 j)
    have h := OOpMvD_ord_of_jet hJ hc hfm (h0 j)
    rw [OOpMvD_unif_eq hc hu] at h
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hadm.2.1 j, movingPointsDivisor_apply_self_eq_one hadm.1 j]
    simpa using h
  · push_neg at hw
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      movingPointsDivisor_apply_eq_zero hw, mul_zero, sub_zero]
    exact hf w u hu

theorem OOpMvD_jet {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ}
    {zP : Fin N → HPlace k K₁ → HPlace k F} {E : HDiv k F} {t : F} {P : HPlace k K₁}
    {n : ℕ} {J : Fin n → (F →ₗ[k] F)} (hJ : OOpMvC_Spec t n J) (hadm : IsAdmissibleMovingPlace zP E t P)
    {f : F} (hf : InL (E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P) f) :
    ∀ j i, PlaceValue (zP j P) (J i f) = 0 := by
  intro j
  obtain ⟨c, hc⟩ := hadm.2.2 j
  have h := hf _ _ hc
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hadm.2.1 j, movingPointsDivisor_apply_self_eq_one hadm.1 j] at h
  have h' : (zP j P).1.valuation f ≤ (zP j P).1.valuation (t - algebraMap k F c) ^ n := by
    simpa using h
  have hfm : f ∈ (zP j P).1 := by
    refine (ValuationSubring.valuation_le_one_iff _ _).1 (h'.trans ?_)
    exact pow_le_one₀ zero_le hc.1.le
  exact OOpMvD_jet_of_ord hJ hc hfm h'

end G
end PadicSections
