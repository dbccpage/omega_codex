import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.JetDivisors
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas

namespace PadicSections
namespace G

open PadicSections.B PadicSections.K.PlaceFunctionValue

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem OOpMvE_adm [IsAlgClosed k] (hF : IsFunField k F) {K₁ : Type} [Field K₁] [Algebra k K₁]
    (hK : IsFunField k K₁) {N : ℕ} {z : Fin N → F →ₐ[k] K₁}
    {zP : Fin N → HPlace k K₁ → HPlace k F} (hz : ∀ j P, (zP j P).1 = P.1.comap (z j).toRingHom)
    {E : HDiv k F} {t : F} {P₀ : HPlace k K₁} (hadm : IsAdmissibleMovingPlace zP E t P₀)
    (hpar : {Q : HPlace k F | ¬ ∃ c : k, IsUnif Q (t - algebraMap k F c)}.Finite) :
    {P : HPlace k K₁ | ¬ IsAdmissibleMovingPlace zP E t P}.Finite := by
  set S : Set (HPlace k F) := ↑E.support ∪ {Q | ¬ ∃ c : k, IsUnif Q (t - algebraMap k F c)}
  have hS : S.Finite := E.support.finite_toSet.union hpar
  have h1 : (⋃ j, {P | zP j P ∈ S}).Finite :=
    Set.finite_iUnion fun j => OOpMvB_preimage hK (hz j) hS
  have h2 : (⋃ j, ⋃ j', ⋃ (_ : j ≠ j'), {P | zP j P = zP j' P}).Finite :=
    Set.finite_iUnion fun j => Set.finite_iUnion fun j' => Set.finite_iUnion fun hjj =>
      OOpMvB_dist hF hK (hz j) (hz j') (P₀ := P₀) fun h => hjj (hadm.1 h)
  refine (h1.union h2).subset fun P hP => ?_
  simp only [Set.mem_setOf_eq] at hP
  by_contra hout
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists] at hout
  apply hP
  refine ⟨fun j j' h => ?_, fun j => ?_, fun j => ?_⟩
  · by_contra hne; exact hout.2 j j' hne h
  · have := hout.1 j
    simp only [S, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, not_or] at this
    push_neg at this; exact this.1
  · have := hout.1 j
    simp only [S, Set.mem_union, Set.mem_setOf_eq, not_or] at this
    push_neg at this; exact this.2

theorem OOpMvE_deg {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ}
    (hd1 : ∀ V : HPlace k F, V.deg = 1) (zP : Fin N → HPlace k K₁ → HPlace k F) (P : HPlace k K₁)
    (E : HDiv k F) (n : ℕ) :
    (E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P).deg = E.deg - n * N := by
  have e : ∀ D : HDiv k F, D.deg = degHom k F D := fun _ => rfl
  rw [e, e, map_sub, map_zsmul]
  unfold MovingPointsDivisor
  rw [map_sum]
  have : ∀ j, degHom k F (((1 : ℕ) : ℤ) • Finsupp.single (zP j P) (1 : ℤ)) = 1 := by
    intro j
    rw [map_zsmul, ← e, divisor_deg_single_one₃ _ (hd1 _)]; simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp

theorem OOpMvE_ev_comb [IsAlgClosed k] (hF : IsFunField k F) {t : F} {n : ℕ}
    {J : Fin n → (F →ₗ[k] F)} (hJ : OOpMvC_Spec t n J) {w : HPlace k F} {c : k}
    (hc : IsUnif w (t - algebraMap k F c)) {r : ℕ} (b : Fin r → F) (hb : ∀ q, b q ∈ w.1)
    (s : Fin r → k) (i : Fin n) :
    PlaceValue w (J i (∑ q, s q • b q)) = ∑ q, PlaceValue w (J i (b q)) * s q := by
  have e : J i (∑ q, s q • b q) = ∑ q ∈ Finset.univ, algebraMap k F (s q) * J i (b q) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun q _ => ?_; rw [map_smul, Algebra.smul_def]
  rw [e, placeValue_eq (OOpMvC_val_sum w Finset.univ s _ _
    fun q _ => fontaineMazurCompatibleSystem₂_value hF ((hJ w c hc (b q) (hb q)).1 i))]
  simp [mul_comm]

end G
end PadicSections
