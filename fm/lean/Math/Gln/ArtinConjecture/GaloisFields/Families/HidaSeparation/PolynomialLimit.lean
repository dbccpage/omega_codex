import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.PolynomialStatements
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.LimitAndFiniteness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PointSeparation
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.PointSeparation
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

lemma iwasawaUltralimit_of_eventually_eq {O G : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] {p : ℕ} {x : ℕ → ArtinSoluble.Iwasawa O G}
    {z : ArtinSoluble.Iwasawa O G} (h : ∀ᶠ n in NatHyperfilter₂, x n = z) : IsIwasawaUltralimit p x z := by
  intro U k
  filter_upwards [h] with n hn
  rw [hn, sub_self, map_zero]
  exact zero_mem _

lemma lim_poly {R : Type} [CommRing R] (L : (ℕ → R) → R → Prop)
    (hconst : ∀ x z, (∀ᶠ n in NatHyperfilter₂, x n = z) → L x z) (hex : ∀ x, ∃ z, L x z) (a : ℕ → R[X]) (m : ℕ)
    (hev : ∀ᶠ n in NatHyperfilter₂, (a n).Monic ∧ (a n).natDegree = m) :
    ∃ P : R[X], P.Monic ∧ P.natDegree = m ∧ ∀ i, L (fun n => (a n).coeff i) (P.coeff i) := by
  choose P0 hP0 using fun i => hex fun n => (a n).coeff i
  rcases subsingleton_or_nontrivial R with hs | hs
  · have hm : m = 0 := by
      obtain ⟨n, hn⟩ := hev.exists
      rw [← hn.2, Subsingleton.elim (a n) 0, natDegree_zero]
    subst hm
    exact ⟨1, monic_one, natDegree_one, fun i => hconst _ _ (Eventually.of_forall fun n => Subsingleton.elim _ _)⟩
  · have hc : ∀ i, (∑ j ∈ Finset.range m, monomial j (P0 j)).coeff i = if i < m then P0 i else 0 := by
      intro i
      simp [finsetSum_coeff, coeff_monomial]
    have hdeg : (∑ j ∈ Finset.range m, monomial j (P0 j)).degree < m := by
      rw [degree_lt_iff_coeff_zero]
      intro i hi
      rw [hc, if_neg (by omega)]
    refine ⟨X ^ m + ∑ j ∈ Finset.range m, monomial j (P0 j), monic_X_pow_add hdeg, ?_, ?_⟩
    · rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
    · intro i
      rw [coeff_add, hc, coeff_X_pow]
      rcases lt_trichotomy i m with h | h | h
      · rw [if_neg (by omega), if_pos h, zero_add]
        exact hP0 i
      · subst h
        rw [if_pos rfl, if_neg (lt_irrefl _), add_zero]
        refine hconst _ _ (hev.mono fun n hn => ?_)
        rw [← hn.2]
        exact hn.1.coeff_natDegree
      · rw [if_neg (by omega), if_neg (by omega), add_zero]
        exact hconst _ _ (hev.mono fun n hn => coeff_eq_zero_of_natDegree_lt (by omega))

theorem polynomial_limit_holds : MonicPolynomialLimit := by
  unfold MonicPolynomialLimit
  intro ha B D c b a m hev
  obtain ⟨⟨k, ⟨e⟩⟩, -, -, -, -, -, hlim⟩ := ha B D b.c'
  have := ArtinGaloisProofs.EisensteinLimitFiniteness.isFiniteZpModule_Wg e
  exact lim_poly (R := WeightIwasawaAlgebra D b.c') (IsIwasawaUltralimit B.p) (fun x z h => iwasawaUltralimit_of_eventually_eq h) (fun x => (hlim (WeightGroup D) x).exists) a m hev

end ArtinGaloisProofs.PointSeparation
