import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.TripleMatching
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.CoverInvariantsReduction
import Gln.AnabelianGeometry.Foundations.Curves.KummerTower.NonPower

noncomputable section

namespace PadicSections
namespace G

open B IntermediateField

def PicTorsionCardConstantsChange : Prop :=
  ∀ (K₁ K₂ F : Type) [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F],
    SameAlgebraMapRange K₁ K₂ F → ∀ n : ℕ, Nat.card (Pic0Tors K₁ F n) = Nat.card (Pic0Tors K₂ F n)

theorem card_picTors_eq_card_pic0Tors {K F : Type} [Field K] [Field F] [Algebra K F] (n : ℕ) :
    Nat.card (picTors K F n) = Nat.card (Pic0Tors K F n) := rfl

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem stabilizerIn_stabilizerIn_pow (H : Subgroup (fullTowerGaloisGroup k L A l)) (y : maximalProLExtension k L A l) (m : ℕ) :
    stabilizerIn₂ (stabilizerIn₂ H (y ^ m)) y = stabilizerIn₂ H y := by
  ext g
  simp only [stabilizerIn₂, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨⟨h, -⟩, hy⟩
    exact ⟨h, hy⟩
  · rintro ⟨h, hy⟩
    refine ⟨⟨h, ?_⟩, hy⟩
    show g (y ^ m) = y ^ m
    rw [map_pow]
    exact congrArg (· ^ m) hy

theorem stabilizerIn_le_stabilizerIn_pow (H : Subgroup (fullTowerGaloisGroup k L A l)) (y : maximalProLExtension k L A l) (m : ℕ) :
    stabilizerIn₂ H y ≤ stabilizerIn₂ H (y ^ m) := by
  rw [← stabilizerIn_stabilizerIn_pow H y m]
  exact inf_le_left

theorem isOntoLayerConstants_of_le (H H₁ : Subgroup (fullTowerGaloisGroup k L A l)) (hle : fixedLayer H ≤ fixedLayer H₁) (k₀ : Type)
    [Field k₀] [Algebra k₀ (fixedLayer H)] (hk : isOntoLayerConstants H k₀) :
    @isOntoLayerConstants _ _ _ _ _ _ _ _ _ H₁ k₀ _
      (((IntermediateField.inclusion hle).toRingHom.comp (algebraMap k₀ (fixedLayer H))).toAlgebra) := by
  intro x
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨a, ha⟩ := (hk (algebraMap k₀ (fixedLayer H) c)).1 ⟨c, rfl⟩
    refine ⟨a, Subtype.ext ?_⟩
    have e := congrArg (fun y : fixedLayer H => (y : maximalProLExtension k L A l)) ha
    exact e
  · rintro ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := (hk (algebraMap L (fixedLayer H) (algebraMap k L a))).2 ⟨a, rfl⟩
    refine ⟨c, Subtype.ext ?_⟩
    have e := congrArg (fun y : fixedLayer H => (y : maximalProLExtension k L A l)) hc
    exact e

theorem exists_sq_eq_neg_one_fixedLayer (hac : IsAlgClosed k) (H : Subgroup (fullTowerGaloisGroup k L A l)) :
    ∃ i : fixedLayer H, i ^ 2 = -1 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 2) two_pos
  refine ⟨algebraMap L (fixedLayer H) (algebraMap k L i), ?_⟩
  rw [← map_pow, ← map_pow, hi, map_neg, map_neg, map_one, map_one]

theorem not_exists_pow_prime_eq_root_in_adjoin (hl : l.Prime) (hac : IsAlgClosed k) (H : Subgroup (fullTowerGaloisGroup k L A l)) (h : fixedLayer H)
    (hnot : ¬ ∃ c : fixedLayer H, c ^ l = h) : ∀ (i : ℕ) (w : maximalProLExtension k L A l), w ^ (l ^ i) = h →
      ¬ ∃ c : adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {w}), (c : maximalProLExtension k L A l) ^ l = w := by
  intro i
  induction i with
  | zero =>
    rintro w hw ⟨c, hc⟩
    rw [pow_zero, pow_one] at hw
    have hle : adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {w}) ≤ fixedLayer H := by
      rw [adjoin_le_iff]
      rintro x (hx | hx)
      · exact hx
      · rw [Set.mem_singleton_iff] at hx; subst hx; rw [hw]; exact h.2
    exact hnot ⟨⟨c, hle c.2⟩, Subtype.ext (by simpa [hw] using hc)⟩
  | succ i ih =>
    rintro w hw ⟨c, hc⟩
    have hu : (w ^ l) ^ (l ^ i) = h := by rw [← hw, pow_succ', pow_mul]
    have hFu : ((fixedLayer H : Set (maximalProLExtension k L A l))) ⊆
        (adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {w ^ l}) : Set (maximalProLExtension k L A l)) :=
      fun x hx => subset_adjoin _ _ (Or.inl hx)
    have huE : w ^ l ∈ adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {w ^ l}) :=
      subset_adjoin _ _ (Or.inr rfl)
    refine not_pow_adjoin_root_of_not_pow (F := adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {w ^ l}))
      (E := maximalProLExtension k L A l) hl ?_ (a := ⟨w ^ l, huE⟩) ?_ (α := w) rfl ?_
    · intro hl2
      subst hl2
      obtain ⟨j, hj⟩ := exists_sq_eq_neg_one_fixedLayer hac H
      exact ⟨⟨j, hFu j.2⟩, Subtype.ext (by simpa using congrArg Subtype.val hj)⟩
    · intro b hb
      exact ih (w ^ l) hu ⟨b, by simpa using congrArg Subtype.val hb⟩
    · have hle : adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {w}) ≤
          restrictScalars L
            (adjoin (adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {w ^ l})) {w}) := by
        rw [restrictScalars_adjoin]
        exact adjoin.mono _ _ _ (Set.union_subset_union_left _ hFu)
      refine ⟨⟨c, hle c.2⟩, Subtype.ext ?_⟩
      simpa using hc

end

end G
end PadicSections

end
