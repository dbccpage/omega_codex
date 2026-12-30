import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Spanning
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.CuspInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Surjective

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace HR

open B

theorem kummerCharactersOfPuncturedLine_holds : kummerCharactersOfPuncturedLine := by
  intro k' _ _ l _ hl0 n hn a ha
  have hl : l.Prime := Fact.out
  have hb := towerBase_ratFunc (k' := k') l hl hl0
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k') l hl hl0
  have h2 : a ⟨2, by omega⟩ = none := (ha.2 ⟨2, by omega⟩).2.2 rfl
  have hne : ∀ i : {i : Fin n // i.1 ≠ 2}, a i.1 ≠ none := fun i h =>
    i.2 (by rw [ha.1 (h.trans h2.symm)])
  let c : {i : Fin n // i.1 ≠ 2} → k' := fun i => (a i.1).getD 0
  have hc : ∀ i, a i.1 = some (c i) := fun i => by
    cases h : a i.1 with
    | none => exact absurd h (hne i)
    | some x => simp [c, h]
  have hcinj : Function.Injective c := fun i j hij =>
    Subtype.ext (ha.1 (by rw [hc i, hc j, hij]))
  have hroots : ∀ i : {i : Fin n // i.1 ≠ 2}, ∃ r : ℕ → MarkedLineTower l a, r 0 = tM l a - cM l a (c i) ∧
      (∀ m, r (m + 1) ^ l = r m) ∧ ∀ m, r m ≠ 0 := fun i =>
    exists_compatible_roots_coordinate_sub_cusp hl0 hn a ha z hz (c i) ⟨i.1, hc i⟩
  choose r hr00 hrs hr0 using hroots
  have hζ : ∀ m, IsPrimitiveRoot (cM l a (z m)) (l ^ m) := fun m =>
    (hz m).1.map_of_injective (f := (algebraMap (RatFunc k') (MarkedLineTower l a)).comp (algebraMap k' _))
      (RingHom.injective _)
  have hζs : ∀ m, cM l a (z (m + 1)) ^ l = cM l a (z m) := fun m => by
    simp only [cM, ← map_pow, (hz m).2]
  have hζR : ∀ m, ∃ x : RatFunc k', algebraMap (RatFunc k') (MarkedLineTower l a) x = cM l a (z m) :=
    fun m => ⟨algebraMap k' _ (z m), rfl⟩
  have hrR : ∀ i, ∃ x : RatFunc k', algebraMap (RatFunc k') (MarkedLineTower l a) x = r i 0 := fun i =>
    ⟨RatFunc.X - algebraMap k' _ (c i), by rw [hr00 i, tM_sub_cM_eq_algebraMap_X_sub]⟩
  let ch : {i : Fin n // i.1 ≠ 2} → MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l] := fun i =>
    PadicKummerCharacter.kummerCharHom (fun m => cM l a (z m)) hζ hζs hζR (r i) (hr0 i) (hrs i) (hrR i)
  have hrel : ∀ i (σ : MarkedLineGaloisGroup l a) m, σ (r i m) =
      cM l a (z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch i σ))).val) * r i m := by
    intro i σ m
    rw [PadicKummerCharacter.kummerCharHom_spec (fun m => cM l a (z m)) hζ hζs hζR (r i) (hr0 i) (hrs i) (hrR i) σ m]
    simp only [cM, map_pow]
    rfl
  refine ⟨z, r, ch, fun m => (hz m).1, fun m => (hz m).2, ?_, hrs, hrel, ?_, ?_, ?_⟩
  · intro i c' hc' m
    rw [PadicKummerCharacter.root_pow (r i) (hrs i) m, hr00 i]
    rw [hc i] at hc'
    cases hc'
    rfl
  · exact kummerCharacter_toZMod_surjective hl0 a ha z hz c hc r hr0 hrs hr00 ch hrel
  · exact fun χ hχ => exists_eq_combination_kummerCharacter hl0 a ha z hz c hc hcinj r hr0 hrs hr00 ch hrel χ hχ
  · exact fun j W hW σ hσ => kummerCharacter_on_cusp_inertia hl0 hn a ha z hz c hc r hr0 hrs hr00 ch hrel j W hW σ hσ

end HR
end G
end PadicSections
