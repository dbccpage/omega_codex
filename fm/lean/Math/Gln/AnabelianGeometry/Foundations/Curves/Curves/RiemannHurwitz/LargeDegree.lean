import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero

namespace PadicSections
namespace V

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem divisor_deg_nonneg_of_nonneg₆ {X : HDiv k F} (h : ∀ V, 0 ≤ X V) : 0 ≤ HDiv.deg X := by
  unfold HDiv.deg Finsupp.sum
  exact Finset.sum_nonneg (fun V _ => mul_nonneg (h V) (Nat.cast_nonneg _))

noncomputable def PoleDivisor₅ (X : HDiv k F) : HDiv k F :=
  X.mapRange (fun n => max (-n) 0) (by simp)

theorem poleDivisor_apply₂ (X : HDiv k F) (V : HPlace k F) : PoleDivisor₅ X V = max (-X V) 0 :=
  Finsupp.mapRange_apply (hf := by simp)

end

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem finrank_riemannRochSpace_eq_zero_of_deg_neg₃ (hB : CurveBasicProperties.{0}) (hRR : RiemannRochAlgClosed.{0}) (hF : IsFunField k F) (A : HDiv k F)
    (hA : HDiv.deg A < 0) : Module.finrank k (LSp A) = 0 := by
  obtain ⟨-, hU, hD, -, -, -, -⟩ := hB k F hF
  have hP := principal_degree_zero_of_riemannRoch hB hRR k F hF
  have hbot : LSp A = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 (fun x hx => ?_)
    by_contra hx0
    obtain ⟨X, hX⟩ := hD x hx0
    have h1 := (inL_iff_neg_le_placeOrder hU hD A hx0).1 ((mem_riemannRochSpace_iff_inL₂ A x).1 hx)
    have h2 : ∀ V, 0 ≤ (A + X) V := fun V => by
      have := h1 V
      rw [placeOrder_eq_of_isDivOf hU hX V] at this
      rw [Finsupp.add_apply]; omega
    have h3 := divisor_deg_nonneg_of_nonneg₆ h2
    have h4 : HDiv.deg X = 0 := hP X ⟨x, hx0, hX⟩
    have h5 : HDiv.deg (A + X) = HDiv.deg A + HDiv.deg X := (degHom k F).map_add A X
    omega
  rw [hbot, finrank_bot]

theorem riemannRoch_of_large_degree (hB : CurveBasicProperties.{0}) (hRR : RiemannRochAlgClosed.{0}) (hF : IsFunField k F) (g : ℕ)
    (hg : IsGenus k F g) (E : HDiv k F) (hE : 2 * (g : ℤ) - 1 ≤ HDiv.deg E) :
    (Module.finrank k (LSp E) : ℤ) = HDiv.deg E + 1 - g := by
  obtain ⟨-, -, -, hL0, -, -, -⟩ := hB k F hF
  obtain ⟨K, hK⟩ := hRR k F hF g hg
  have a0 := hK 0
  have aK := hK K
  have aE := hK E
  rw [sub_zero, hL0] at a0
  rw [sub_self, hL0] at aK
  have d0 : HDiv.deg (0 : HDiv k F) = 0 := (degHom k F).map_zero
  rw [d0] at a0
  have dKE : HDiv.deg (K - E) = HDiv.deg K - HDiv.deg E := (degHom k F).map_sub K E
  have z := finrank_riemannRochSpace_eq_zero_of_deg_neg₃ hB hRR hF (K - E) (by push_cast at a0 aK; omega)
  rw [z] at aE
  push_cast at aE
  omega

theorem deg_poleDivisor_pos (hB : CurveBasicProperties.{0}) (hF : IsFunField k F) {h : F}
    (hh : h ∉ Set.range (algebraMap k F)) {X : HDiv k F} (hX : IsDivOf k F h X) :
    0 < HDiv.deg (PoleDivisor₅ X) := by
  obtain ⟨-, hU, hD, hL0, -, hdeg1, -⟩ := hB k F hF
  have h0 : h ≠ 0 := fun e => hh ⟨0, by rw [e, map_zero]⟩
  have hnn : ∀ V, 0 ≤ PoleDivisor₅ X V := fun V => by rw [poleDivisor_apply₂]; exact le_max_right _ _
  rcases (divisor_deg_nonneg_of_nonneg₆ hnn).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hall : ∀ V, PoleDivisor₅ X V = 0 := by
      intro V
      by_contra hV
      have hmem : V ∈ (PoleDivisor₅ X).support := Finsupp.mem_support_iff.2 hV
      have hpos : 0 < PoleDivisor₅ X V := lt_of_le_of_ne (hnn V) (Ne.symm hV)
      have : 0 < HDiv.deg (PoleDivisor₅ X) := by
        unfold HDiv.deg Finsupp.sum
        refine Finset.sum_pos' (fun W _ => mul_nonneg (hnn W) (Nat.cast_nonneg _))
          ⟨V, hmem, ?_⟩
        show 0 < PoleDivisor₅ X V * (V.deg : ℤ)
        rw [hdeg1 V]; simpa using hpos
      omega
    have hin : InL (0 : HDiv k F) h := by
      refine (inL_iff_neg_le_placeOrder hU hD 0 h0).2 (fun V => ?_)
      have := hall V
      rw [poleDivisor_apply₂] at this
      rw [placeOrder_eq_of_isDivOf hU hX V, Finsupp.zero_apply]
      omega
    have one_in : (1 : F) ∈ LSp (0 : HDiv k F) := by
      refine (mem_riemannRochSpace_iff_inL₂ 0 1).2 (fun V t ht => ?_)
      rw [map_one, Finsupp.zero_apply, neg_zero, zpow_zero]
    have hne : (⟨1, one_in⟩ : LSp (0 : HDiv k F)) ≠ 0 := fun e => one_ne_zero (congrArg Subtype.val e)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hL0 ⟨h, Submodule.subset_span hin⟩
    apply hh
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul] at this
    rw [Algebra.algebraMap_eq_smul_one]
    exact this

end

end V
end PadicSections
