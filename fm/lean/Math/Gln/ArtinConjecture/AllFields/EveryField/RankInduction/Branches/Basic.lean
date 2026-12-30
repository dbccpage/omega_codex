import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Branches.Branch
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing LocalRingUniversalProperty
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {m : ℕ}
  {I : ℕ → Ideal (𝕋 O D.K n)} {Y 𝔭 : Ideal (𝒰 O D.K n)} {G G' : ℕ → Ideal (𝒰 O D.K n)} {r : 𝕋 O D.K n} {C : Cut n} {P : ℕ → Ideal (C.𝕋₃ O D.K)}

theorem Branches₂.data_w : data O D.K n (uT O D.K n).w = (uS O D.K n).w := congrArg (·.w) (map_data (O := O) (F := D.K) (n := n))
theorem Branches₂.ribbonData (g : IsRibbon (uS O D.K n).w G Y) : IsRibbon ((data O D.K n).toRingHom (uT O D.K n).w) G Y := by rwa [← data_w] at g
theorem Branches₂.flat (g : FlatAt (uS O D.K n).w G Y) : FlatAt ((data O D.K n).toRingHom (uT O D.K n).w) G Y := by rwa [← data_w] at g

namespace Branch
variable (β : Branch I Y 𝔭) (q : Y.IsPrime) (l : Y ≤ 𝔭)
include q l

theorem isBranch : haveI := β.prime; IsBranch (uT O D.K n).w I (data O D.K n).toRingHom Y 𝔭
    ((Ideal.Quotient.mk (Y.map (algebraMap _ (Localization.AtPrime 𝔭)))).comp (algebraMap _ (Localization.AtPrime 𝔭))) β.π :=
  have pr := β.prime
  have : Nontrivial (Localization.AtPrime 𝔭 ⧸ Y.map (algebraMap _ (Localization.AtPrime 𝔭))) := Ideal.Quotient.nontrivial_iff.2 <|
    ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top ((Ideal.map_mono l).trans (germ_bot pr).max.le)
  ⟨β.unram, q, (germ_bot pr).quot bot_le, β.comm, β.ker, β.reg, β.mem, β.birat⟩

include β in
theorem defAt_err (g : IsRibbon (uS O D.K n).w G Y) (fl : FlatAt (uS O D.K n).w G 𝔭) (m0 : 0 < m) (le : I m ≤ hecke (G m)) (hr : r ∈ I 1) :
    DefAt (Err (uT O D.K n).w I (data O D.K n) G m r) 𝔭 := (β.isBranch q l).defAt_err (Branches₂.ribbonData g) (Branches₂.flat fl) m0 le hr

variable {β} (M : β.Meets C P)
include M

theorem Meets.isMeet : haveI := β.prime; letI := (C.in₀ O D.K).toRingHom.toAlgebra; ∃ (ε : _ →+* 𝔭.ResidueField) (φ : _),
    IsMeet (uT O D.K n).w (data O D.K n).toRingHom 𝔭
      ((Ideal.Quotient.mk (Y.map (algebraMap _ (Localization.AtPrime 𝔭)))).comp (algebraMap _ (Localization.AtPrime 𝔭))) β.π (C.data₃ O D.K).toRingHom P ε φ := by
  have pr := β.prime
  let := (C.in₀ O D.K).toRingHom.toAlgebra
  obtain ⟨φ, a, b, c⟩ := M
  refine ⟨Ideal.Quotient.lift _ (residue _) fun x h => (residue_eq_zero_iff _).2 ((germ_bot pr).max.le (Ideal.map_mono l h)), φ,
    AlgHom.congr_fun C.data₃_comp.1, fun _ => Ideal.algebraMap_residueField_eq_zero, fun x => ?_, b, c⟩
  obtain ⟨y, e⟩ := Ideal.Quotient.mk_surjective (β.π x)
  rw [← e]; exact a x y e.symm

theorem Meets.jet (hr : r ∈ I m) : ∃ a, ∃ b ∉ 𝔭, JetOn (uT O D.K n).w I (data O D.K n) Y m r a b ∧
    JetOn (C.in₀ O _ (uT O D.K n).w) P (C.data₃ O D.K) 𝔭 m (C.in₀ O _ r) a b := by
  let := (C.in₀ O D.K).toRingHom.toAlgebra
  obtain ⟨ε, φ, h⟩ := M.isMeet q l
  exact h.jet (β.isBranch q l) hr

theorem Meets.err (g : IsRibbon (uS O D.K n).w G Y) (fl : FlatAt (uS O D.K n).w G 𝔭) (m0 : 0 < m) (i : I m ≤ hecke (G m)) (g' : IsRibbon (uS O D.K n).w G' 𝔭)
    (le : ∀ m, G m ≤ G' m) (i' : P m ≤ (G' m).comap (C.data₃ O D.K)) (hr : r ∈ I 1) :
    ∃ a, ∃ b ∉ 𝔭, Err (uT O D.K n).w I (data O D.K n) G m r a b ∧ Err (C.in₀ O _ (uT O D.K n).w) P (C.data₃ O D.K) G' m (C.in₀ O _ r) a b := by
  let := (C.in₀ O D.K).toRingHom.toAlgebra
  obtain ⟨ε, φ, h⟩ := M.isMeet q l
  exact h.err (β.isBranch q l) (Branches₂.ribbonData g) (Branches₂.flat fl) m0 i (Branches₂.ribbonData g') le i' hr
end Branch
end ArtinAllFields.EF.RankInduction₂
