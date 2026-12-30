import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.TwoPoles
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.MonomialBasis

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

def KloostermanPoleDivisor (P0 Pi : HPlace K Y) (m : ℤ) : HDiv K Y :=
  Finsupp.single P0 (2 * m) + Finsupp.single Pi (2 * m)

theorem bounds_of_mem_kloostermanExponentSet {m : ℤ} {k : ℤ × Fin 2} (hk : k ∈ KloostermanExponentSet m) :
    (k.2 = 0 ∧ -m ≤ k.1 ∧ k.1 ≤ m) ∨ (k.2 = 1 ∧ -(m - 11) ≤ k.1 ∧ k.1 ≤ m - 11) := by
  unfold KloostermanExponentSet at hk
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton] at hk
  rcases hk with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨h3, h1, h2⟩
  · exact Or.inr ⟨h3, h1, h2⟩

theorem inL_kloostermanPoleDivisor_kloostermanMonomial {a : K} {z y : Y} (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    {P0 Pi : HPlace K Y} (hd : IsKloostermanPolePair K z y P0 Pi) (m : ℤ) (k : ℤ × Fin 2)
    (hk : k ∈ KloostermanExponentSet m) : InL (KloostermanPoleDivisor P0 Pi m) (KloostermanMonomial z y k) := by
  obtain ⟨hne, -, hzoff, -, hzioff, hvPi, hvP0⟩ := hd
  have hT := bounds_of_mem_kloostermanExponentSet hk
  intro V t ht
  by_cases hVi : V = Pi
  · subst hVi
    have hD : KloostermanPoleDivisor P0 V m V = 2 * m := by
      simp [KloostermanPoleDivisor, Finsupp.single_apply, hne]
    obtain ⟨h1, h2⟩ := hvPi t ht
    rw [hD, valuation_kloostermanMonomial V ht h1 h2]
    apply valuation_unif_zpow_le_zpow_of_le V ht
    rcases hT with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;> rw [h3] <;> simp <;> omega
  by_cases hV0 : V = P0
  · subst hV0
    have hD : KloostermanPoleDivisor V Pi m V = 2 * m := by
      simp [KloostermanPoleDivisor, Finsupp.single_apply, Ne.symm hne, hne]
    obtain ⟨h1, h2⟩ := hvP0 t ht
    rw [hD, valuation_kloostermanMonomial V ht h1 h2]
    apply valuation_unif_zpow_le_zpow_of_le V ht
    rcases hT with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;> rw [h3] <;> simp <;> omega
  · have hD : KloostermanPoleDivisor P0 Pi m V = 0 := by
      simp [KloostermanPoleDivisor, Finsupp.single_apply, Ne.symm hVi, Ne.symm hV0]
    rw [hD, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff _).2
      (kloostermanMonomial_mem_place hy V (hzoff V hVi) (hzioff V hV0) k)

theorem linearIndependent_kloostermanMonomial {z y : Y} {Pi : HPlace K Y} {t : Y} (ht : IsUnif Pi t)
    (hv : Pi.1.valuation z = Pi.1.valuation t ^ (-2 : ℤ) ∧
      Pi.1.valuation y = Pi.1.valuation t ^ (-21 : ℤ)) (m : ℤ) :
    LinearIndependent K (fun x : (KloostermanExponentSet m) => KloostermanMonomial z y x) := by
  rw [linearIndependent_iff']
  intro s g hs i hi
  exact coeff_eq_zero_of_sum_smul_eq_zero_of_distinct_orders Pi ht (fun x : (KloostermanExponentSet m) => KloostermanMonomial z y x)
    (fun x => MonomialOrderAtInfty x.1) (monomialOrderAtInfty_inj.comp Subtype.val_injective)
    (fun x => valuation_kloostermanMonomial Pi ht hv.1 hv.2 x.1) s g hs i hi

theorem card_kloostermanExponentSet {m : ℤ} (hm : 11 ≤ m) : ((KloostermanExponentSet m).card : ℤ) = 4 * m - 20 := by
  unfold KloostermanExponentSet
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton,
      Int.card_Icc, Int.card_Icc]
    push_cast
    omega
  · rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    rw [h1.2] at h2
    exact absurd h2.2 (by decide)

theorem finrank_span_kloostermanMonomial {z y : Y} {Pi : HPlace K Y} {t : Y} (ht : IsUnif Pi t)
    (hv : Pi.1.valuation z = Pi.1.valuation t ^ (-2 : ℤ) ∧
      Pi.1.valuation y = Pi.1.valuation t ^ (-21 : ℤ)) {m : ℤ} (hm : 11 ≤ m) :
    (Module.finrank K (Submodule.span K (Set.range fun x : (KloostermanExponentSet m) => KloostermanMonomial z y x)) : ℤ) =
      4 * m - 20 := by
  rw [finrank_span_eq_card (linearIndependent_kloostermanMonomial ht hv m), Fintype.card_coe, card_kloostermanExponentSet hm]

end G
end PadicSections
