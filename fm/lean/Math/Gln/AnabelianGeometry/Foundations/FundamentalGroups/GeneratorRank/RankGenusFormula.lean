import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.KummerCharacterCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem mem_unitsDivisible_toFinset_iff {F : Type} [Field F] [Algebra k F] {S : Set (HPlace k F)}
    (hS : S.Finite) (n : ℕ) (f : Fˣ) : f ∈ twU k F hS.toFinset n ↔ f ∈ twUSet k F S n := by
  constructor
  · rintro ⟨D, hD, h⟩; exact ⟨D, hD, fun V hV => h V (by rwa [Set.Finite.mem_toFinset])⟩
  · rintro ⟨D, hD, h⟩; exact ⟨D, hD, fun V hV => h V (by rwa [Set.Finite.mem_toFinset] at hV)⟩

def characterPowOneEquiv {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    CgChar l H ≃ {ch : H →* Multiplicative (ZMod (l ^ 1)) // IsOpen (ch.ker : Set H)} :=
  let e : Multiplicative (ZMod l) ≃* Multiplicative (ZMod (l ^ 1)) :=
    AddEquiv.toMultiplicative (ZMod.ringEquivCongr (pow_one l).symm).toAddEquiv
  { toFun := fun f => ⟨e.toMonoidHom.comp f.1, by
      have : (e.toMonoidHom.comp f.1).ker = f.1.ker := by
        ext x; simp [MonoidHom.mem_ker]
      rw [this]; exact f.2⟩
    invFun := fun f => ⟨e.symm.toMonoidHom.comp f.1, by
      have : (e.symm.toMonoidHom.comp f.1).ker = f.1.ker := by
        ext x; simp [MonoidHom.mem_ker]
      rw [this]; exact f.2⟩
    left_inv := fun f => by apply Subtype.ext; ext x; simp
    right_inv := fun f => by apply Subtype.ext; ext x; simp }

theorem rank_eq_two_mul_genus_add_card_sub_one (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hB : twBase k L A l)
    (z : ℕ → k) (hz : twRoots k l z) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (hk : PadicSections.V.IsAlgebraicOverFiniteField k) :
    letI := layerConstantAlgebra H
    ∀ (hfin : (layerPlaces₂ H).Finite) (g : ℕ), IsFunField k (towerLayerField H) → IsGenus k (towerLayerField H) (g : ℤ) →
      CgD l H (2 * g + (hfin.toFinset.card - 1)) := by
  letI := layerConstantAlgebra H
  intro hfin g hF hg
  have hl : l.Prime := hB.2.2.2.2.1
  have hl0 : l ≠ 0 := hl.ne_zero
  obtain ⟨hi, hii, hiii, hiv, hv, -⟩ := hK k L A l S hB z hz H hH 1
  let U := twU k (towerLayerField H) hfin.toFinset (l ^ 1)
  have hmem : ∀ f, f ∈ U ↔ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ 1) :=
    fun f => mem_unitsDivisible_toFinset_iff (k := k) hfin (l ^ 1) f
  have huniq : ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ 1), ∀ ch ch',
      IsLayerKummerCharacter z 1 H (f : towerLayerField H) ch → IsLayerKummerCharacter z 1 H (f : towerLayerField H) ch' → ch = ch' :=
    fun f hf ch ch' h h' => isKummerCharacter_unique₃ z hz hl0 1 H f f.ne_zero (hi f hf) ch ch' h h'
  let φ : U → (H →* Multiplicative (ZMod (l ^ 1))) :=
    fun f => Classical.choose (hiv f.1 ((hmem f.1).1 f.2))
  have hφ : ∀ f : U, IsOpen ((φ f).ker : Set H) ∧ IsLayerKummerCharacter z 1 H (f.1 : towerLayerField H) (φ f) :=
    fun f => Classical.choose_spec (hiv f.1 ((hmem f.1).1 f.2))
  have h1 : (1 : (towerLayerField H)ˣ) ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ 1) := (hmem 1).1 U.one_mem
  let Φ : U →* (H →* Multiplicative (ZMod (l ^ 1))) :=
    { toFun := φ
      map_one' := by
        refine huniq 1 h1 _ _ (hφ 1).2 ?_
        exact (hiii 1 h1).2 (twPow (towerLayerField H) (l ^ 1)).one_mem
      map_mul' := fun f g => by
        have hf := (hmem f.1).1 f.2
        have hg := (hmem g.1).1 g.2
        have hfg := (hmem (f * g).1).1 (f * g).2
        refine huniq _ hfg _ _ (hφ (f * g)).2 ?_
        exact hv f.1 hf g.1 hg _ _ (hφ f).2 (hφ g).2 }
  have hrange : ∀ ch, ch ∈ Φ.range ↔ IsOpen (ch.ker : Set H) := by
    intro ch
    constructor
    · rintro ⟨f, rfl⟩; exact (hφ f).1
    · intro ho
      obtain ⟨f, hf, hrel⟩ := hii ch ho
      exact ⟨⟨f, (hmem f).2 hf⟩, huniq f hf _ _ (hφ ⟨f, (hmem f).2 hf⟩).2 hrel⟩
  have hker : Φ.ker = (twPow (towerLayerField H) (l ^ 1)).subgroupOf U := by
    ext f
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    have hf := (hmem f.1).1 f.2
    constructor
    · intro he
      apply (hiii f.1 hf).1
      have := (hφ f).2
      change φ f = 1 at he
      rwa [he] at this
    · intro hp; exact huniq f.1 hf _ _ (hφ f).2 ((hiii f.1 hf).2 hp)
  have hS2 := twS2Count k (towerLayerField H) hfin.toFinset g (l ^ 1)
    ⟨hB.1, hF, hg, Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hl0), by
      rw [pow_one]; exact hB.2.2.2.2.2⟩ hk
  unfold CgD
  rw [Nat.card_congr (characterPowOneEquiv H)]
  have e1 : Nat.card {ch : H →* Multiplicative (ZMod (l ^ 1)) // IsOpen (ch.ker : Set H)} =
      Nat.card Φ.range :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun ch => (hrange ch).symm))
  rw [e1, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv]
  have e2 : Nat.card (U ⧸ Φ.ker) = Nat.card (U ⧸ (twPow (towerLayerField H) (l ^ 1)).subgroupOf U) := by
    rw [hker]
  rw [e2, hS2.2, pow_one]

end G
end PadicSections

end
