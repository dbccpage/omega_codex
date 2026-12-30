import Gln.Functoriality.Statements.LFunctions.JacquetShalika.PoleOrders
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality.JacquetShalikaCriterion
variable {F : Type} [Field F] [NumberField F]

theorem unit_of (hO : FamilyOperations) (hL : SatakeFamilyIdentities₂ F) (hD : DecompositionFacts F) (hR : RankinSelbergFacts) (P : RealIsobaricSum F) (a : Fam F)
    (hs : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v))
    (hc : ∀ᶠ v in cofinite, (a v).map star = (a v).map (·⁻¹)) :
    (P.r = 1 → P.Unitary) ∧ (∀ m, Pole (hom a a) m → P.Unitary) := by
  have hB := sum_rank_mul_exponent_eq_zero hO hL hD P a hs hc
  constructor
  · intro hr i
    have hall : ∀ j : Fin P.r, j = i := fun j => Fin.ext (by have := j.2; have := i.2; omega)
    rw [Finset.sum_eq_single i (fun j _ hj => absurd (hall j) hj) (by simp)] at hB
    have hn : (0 : ℝ) < (P.f i).n := by exact_mod_cast (P.f i).pos
    rcases mul_eq_zero.1 hB with h | h
    · exact absurd h hn.ne'
    · exact h
  · intro m hp i
    have hnn := exponent_nonneg_of_pole hO hL hR P a hs hc m hp
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (hnn j))).1 hB i (Finset.mem_univ i)
    have hn : (0 : ℝ) < (P.f i).n := by exact_mod_cast (P.f i).pos
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h hn.ne'
    · exact h

end TransferCuspidality.JacquetShalikaCriterion

namespace TransferCuspidality

theorem jacquetShalika_criterion : All SatakeFamilyIdentities₂ → RankinSelbergFacts → FamilyOperations → PoleOrderCalculus → All DecompositionFacts → All Pairing → JacquetShalikaCuspidalityCriterion := by
  intro hL hR hO _ hD hP F _ _ P a hs hor
  have hU : (IsCuspidalFamily a → P.Unitary) ∧ (Pole (hom a a) 1 → P.Unitary) ∧ (P.r = 1 → P.Unitary) := by
    rcases hor with hu | hc
    · exact ⟨fun _ => hu, fun _ => hu, fun _ => hu⟩
    · obtain ⟨h1, h2⟩ := JacquetShalikaCriterion.unit_of hO (hL F) (hD F) hR P a hs hc
      exact ⟨fun h => h2 1 (((hP F).critP a ((hD F).ofCusp a h)).1 h), h2 1, h1⟩
  have hA := fun hu => JacquetShalikaCriterion.cuspidal_iff_simple_pole_of_unitary hO (hL F) (hD F) (hP F) P a hs hu
  exact ⟨⟨fun h => (hA (hU.1 h)).1.1 h, fun h => (hA (hU.2.2 h)).1.2 h⟩,
    ⟨fun h => (hA (hU.1 h)).2.1 h, fun h => (hA (hU.2.1 h)).2.2 h⟩, hU.2.2⟩

theorem exa : FamilyOperations → JacquetShalikaCuspidalityCriterion → CuspidalSumSingleton := by
  intro hO hJ F _ _ S b hs hb
  have hc : ∀ᶠ v in cofinite, (b v).map star = (b v).map (·⁻¹) :=
    ((hO F).2.2 b hb).2.2.2.mono fun v h => h.2
  obtain ⟨⟨h1, -⟩, -, h3⟩ := hJ F S b hs (Or.inr hc)
  have hr : S.r = 1 := h1 hb
  have hu : S.Unitary := h3 hr
  obtain ⟨r, f, x⟩ := S
  simp only at hr
  subst hr
  have hx : x 0 = 0 := hu 0
  refine ⟨f 0, ?_, ?_, ?_⟩
  · simp [RealIsobaricSum.rank]
  · rintro v c ⟨bb, hbb, rfl⟩
    simpa [hx] using hbb 0
  · rintro τ l ⟨bb, hbb, rfl⟩
    simpa [hx] using hbb 0

end TransferCuspidality
