import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.RankOne
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Characters.MainConjecture
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.RankOne.Main
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {K : LimitField p} [B.Over K.toSubgroup] {S : Set (Place p)}
  [Fact (IsLevel K.toSubgroup S)] {𝒞 : Coef p} {ν : Ch K} {V : Values B .one} {π : ℕ → Z.Form} {Θ : Bool → (edge B K S).𝔸 𝒞.WW}

attribute [local instance] FamilyRankOne.cnl

theorem Values.IsStd.rankOne (hV : V.IsStd) (hK : CharacterCase.Ground B K) {hπ : IsLim B .one K π (pPlaces p) 𝒞} (one : ∀ m, (π m).IsPadicAvatar B.ι 1)
    (h : V.IsΘ hπ.forms ν S Θ) (X : Xi₁ B K S 𝒞 ν) :
    (∀ t, Associated (Θ t) (X.val t)) ∧ ((∀ t, (X.val t).Primitive) → Agree₁ _ Θ X.val) := by
  obtain ⟨_, le, k⟩ := hV.exists_agree (fun _ => CharacterCase.mainConj) CharacterCase.Big.mono hK one h X
  exact k.descend le

theorem Values.IsStd.rankOne_mul (hV : V.IsStd) (hK : CharacterCase.Ground B K) {hπ : IsLim B .one K π (pPlaces p) 𝒞} (one : ∀ m, (π m).IsPadicAvatar B.ι 1)
    (h : V.IsΘ hπ.forms ν S Θ) (X : Xi₁ B K S 𝒞 ν) :
    ∃ e : (Iwasawa 𝒞.WW (Cl K.toSubgroup S))ˣ, Θ true * Θ false = algebraMap _ _ e.1 * (X.val true * X.val false) := by
  obtain ⟨𝒞', le, b, e, pr, k⟩ := hV.exists_agree (fun _ => CharacterCase.mainConj) CharacterCase.Big.mono hK one h X
  refine Coef.descend_unit le (e true * e false) ?_
  simp only [Function.comp_apply] at k
  rw [map_mul, (k true).2, (k false).2, mul_mul_mul_comm, mul_mul_mul_comm ((edge B K S).ofD _ _), ← map_mul, pr, map_one, one_mul, Units.val_mul, map_mul, map_mul]

end ArtinSoluble.L.Fam
