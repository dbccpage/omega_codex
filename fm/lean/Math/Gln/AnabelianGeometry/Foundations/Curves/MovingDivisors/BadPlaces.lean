import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Part11
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem eq_of_Ov_of_Gd (h2 : M2) (M : GaussModel b F) {w v : M.SpecialFibrePlace} (hw : M.Gd w) {R : HPlace Ω F}
    (hRw : M.PlaceReducesTo₂ R w) (hRv : M.PlaceReducesTo₂ R v) : v = w :=
  hw.1 v ((((h2 l Ω κ F b M).2.2 w).2.1 R v hRw).1 hRv)

theorem degree_over_good_place_eq_order_scaled (hc : ModelConstantsStatement) (h2 : M2) (M : GaussModel b F) (f : F) (E : HDiv Ω F) (hE : IsPrincipalDivisorOf f E) (c : Fin M.n → Ω)
    (e : ∀ j, HDiv κ (M.Fb j)) (he : ∀ j, IsPrincipalDivisorOf (M.red j (algebraMap Ω F (c j) * f)) (e j)) (v : M.SpecialFibrePlace)
    (hv : M.Gd v) : (E.sum fun R n => if M.PlaceReducesTo₂ R v then n else 0) = e v.1 v.2 := by
  rw [hc l Ω κ F b M f E c e v hE he]
  obtain ⟨i0, W0⟩ := v
  have hsm : ∀ j W, M.SameChartValues ⟨i0, W0⟩ ⟨j, W⟩ ↔ (⟨j, W⟩ : M.SpecialFibrePlace) = ⟨i0, W0⟩ := fun j W =>
    ⟨fun h => hv.1 _ h, fun h => by rw [h]; exact (h2 l Ω κ F b M).1.refl _⟩
  have hz : ∀ j, j ≠ i0 → ((e j).sum fun W m => if M.SameChartValues ⟨i0, W0⟩ ⟨j, W⟩ then m else 0) = 0 := by
    intro j hj
    simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun W _ => ?_
    rw [if_neg]
    intro h; exact hj (congrArg Sigma.fst ((hsm j W).1 h))
  rw [Fintype.sum_eq_single i0 hz]
  simp only [Finsupp.sum]
  by_cases hW0 : W0 ∈ (e i0).support
  · rw [Finset.sum_eq_single W0]
    · rw [if_pos ((h2 l Ω κ F b M).1.refl _)]
    · intro W _ hW
      rw [if_neg]
      intro h; exact hW (eq_of_heq (Sigma.mk.inj_iff.1 ((hsm i0 W).1 h)).2)
    · intro h; exact absurd hW0 h
  · rw [Finsupp.notMem_support_iff.1 hW0]
    refine Finset.sum_eq_zero fun W hW => ?_
    rw [if_neg]
    intro h
    have := eq_of_heq (Sigma.mk.inj_iff.1 ((hsm i0 W).1 h)).2
    subst this; exact hW0 hW

theorem gaussModel_red_sub₂ (M : GaussModel b F) (i : Fin M.n) {a c : F} (ha : a ∈ M.V i) (hc : c ∈ M.V i) :
    M.red i (a - c) = M.red i a - M.red i c := by
  unfold GaussModel.red; rw [dif_pos (sub_mem ha hc), dif_pos ha, dif_pos hc, ← map_sub]; rfl

theorem gaussModel_red_add₃ (M : GaussModel b F) (i : Fin M.n) {a c : F} (ha : a ∈ M.V i) (hc : c ∈ M.V i) :
    M.red i (a + c) = M.red i a + M.red i c := by
  unfold GaussModel.red; rw [dif_pos (add_mem ha hc), dif_pos ha, dif_pos hc, ← map_add]; rfl

theorem gaussModel_red_mul₄ (M : GaussModel b F) (i : Fin M.n) {a c : F} (ha : a ∈ M.V i) (hc : c ∈ M.V i) :
    M.red i (a * c) = M.red i a * M.red i c := by
  unfold GaussModel.red; rw [dif_pos (mul_mem ha hc), dif_pos ha, dif_pos hc, ← map_mul]; rfl

theorem gaussModel_red_one₃ (M : GaussModel b F) (i : Fin M.n) : M.red i 1 = 1 := by
  unfold GaussModel.red; rw [dif_pos (M.V i).one_mem]; exact map_one _

theorem algebraMap_mem_V_of_mem_O (M : GaussModel b F) (i : Fin M.n) {c : Ω} (hc : c ∈ b.O) : algebraMap Ω F c ∈ M.V i :=
  (((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 c).2 hc

theorem gaussModel_red_algebraMap (M : GaussModel b F) (i : Fin M.n) {c : Ω} (hc : c ∈ b.O) :
    M.red i (algebraMap Ω F c) = algebraMap κ (M.Fb i) (b.r ⟨c, hc⟩) := by
  unfold GaussModel.red; rw [dif_pos (algebraMap_mem_V_of_mem_O M i hc)]; exact (M.rd i).2.2.2 ⟨c, hc⟩ _

theorem gaussModel_red_eq_zero_of_valuation_lt_one (M : GaussModel b F) (i : Fin M.n) {a : F} (ha : a ∈ M.V i)
    (hlt : (M.V i).valuation a < 1) : M.red i a = 0 := by
  unfold GaussModel.red; rw [dif_pos ha]
  by_contra hne
  have : IsLocalHom (M.R i) := (M.rd i).2.1
  have hu := isUnit_of_map_unit (M.R i) _ (Ne.isUnit hne)
  exact absurd (((M.V i).valuation_eq_one_iff _).1 hu) (ne_of_lt hlt)

theorem degree_over_place_eq_sum_reduction_orders (hc : ModelConstantsStatement) (M : GaussModel b F) (f : F) (E : HDiv Ω F) (hE : IsPrincipalDivisorOf f E)
    (e : ∀ j, HDiv κ (M.Fb j)) (he : ∀ j, IsPrincipalDivisorOf (M.red j f) (e j)) (v : M.SpecialFibrePlace) :
    (E.sum fun R n => if M.PlaceReducesTo₂ R v then n else 0) =
      ∑ j, (e j).sum fun W m => if M.SameChartValues v ⟨j, W⟩ then m else 0 :=
  hc l Ω κ F b M f E (fun _ => 1) e v hE (fun j => by simpa only [map_one, one_mul] using he j)

theorem degree_over_good_place_eq_order (hc : ModelConstantsStatement) (h2 : M2) (M : GaussModel b F) (f : F) (E : HDiv Ω F) (hE : IsPrincipalDivisorOf f E)
    (e : ∀ j, HDiv κ (M.Fb j)) (he : ∀ j, IsPrincipalDivisorOf (M.red j f) (e j)) (v : M.SpecialFibrePlace) (hv : M.Gd v) :
    (E.sum fun R n => if M.PlaceReducesTo₂ R v then n else 0) = e v.1 v.2 := by
  rw [degree_over_place_eq_sum_reduction_orders hc M f E hE e he v]
  obtain ⟨i0, W0⟩ := v
  have hsm : ∀ j W, M.SameChartValues ⟨i0, W0⟩ ⟨j, W⟩ ↔ (⟨j, W⟩ : M.SpecialFibrePlace) = ⟨i0, W0⟩ := fun j W =>
    ⟨fun h => hv.1 _ h, fun h => by rw [h]; exact (h2 l Ω κ F b M).1.refl _⟩
  have hz : ∀ j, j ≠ i0 → ((e j).sum fun W m => if M.SameChartValues ⟨i0, W0⟩ ⟨j, W⟩ then m else 0) = 0 := by
    intro j hj
    simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun W _ => ?_
    rw [if_neg]
    intro h; exact hj (congrArg Sigma.fst ((hsm j W).1 h))
  rw [Fintype.sum_eq_single i0 hz]
  simp only [Finsupp.sum]
  by_cases hW0 : W0 ∈ (e i0).support
  · rw [Finset.sum_eq_single W0]
    · rw [if_pos ((h2 l Ω κ F b M).1.refl _)]
    · intro W _ hW
      rw [if_neg]
      intro h; exact hW (eq_of_heq (Sigma.mk.inj_iff.1 ((hsm i0 W).1 h)).2)
    · intro h; exact absurd hW0 h
  · rw [Finsupp.notMem_support_iff.1 hW0]
    refine Finset.sum_eq_zero fun W hW => ?_
    rw [if_neg]
    intro h
    have := eq_of_heq (Sigma.mk.inj_iff.1 ((hsm i0 W).1 h)).2
    subst this; exact hW0 hW

theorem not_good_of_placeEquiv_of_not_good (h2 : M2) (M : GaussModel b F) {v x : M.SpecialFibrePlace} (hv : ¬ M.Gd v) (hs : M.SameChartValues v x) : ¬ M.Gd x := by
  intro hx
  apply hv
  have := hx.1 v ((h2 l Ω κ F b M).1.symm hs)
  rw [this]; exact hx

end
end PadicSections.G.LocalCurveModels
