import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.PicardTorsionBound
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.RankGenusFormula
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.RankBijectivityStatement

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem genBCStepUpperB_count (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hB : twBase k L A l)
    (z : ℕ → k) (hz : twRoots k l z) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    ∀ (hfin : (layerPlaces₂ H).Finite) (g : ℕ), IsFunField k (towerLayerField H) → IsGenus k (towerLayerField H) (g : ℤ) →
      Nat.card (Pic0Tors k (towerLayerField H) l) = l ^ (2 * g) →
      Finite (GenModLHom l H) ∧
        Nat.card (GenModLHom l H) ≤ l ^ (2 * g + (hfin.toFinset.card - 1)) := by
  let _ := layerConstantAlgebra H
  intro hfin g hF hg hpic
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
  have hS2 := genBCStepUpperA_s2 k (towerLayerField H) hfin.toFinset g (l ^ 1)
    ⟨hB.1, hF, hg, Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hl0), by
      rw [pow_one]; exact hB.2.2.2.2.2⟩ (by rw [pow_one]; exact hpic)
  have eAll : GenModLHom l H ≃ (U ⧸ (twPow (towerLayerField H) (l ^ 1)).subgroupOf U) :=
    ((characterPowOneEquiv (l := l) H).trans
      ((Equiv.subtypeEquivRight (fun ch => (hrange ch).symm)).trans
        (QuotientGroup.quotientKerEquivRange Φ).toEquiv.symm)).trans
      (QuotientGroup.quotientMulEquivOfEq hker).toEquiv
  have hfq := hS2.1
  refine ⟨Finite.of_equiv _ eAll.symm, ?_⟩
  rw [Nat.card_congr eAll]
  calc _ ≤ (l ^ 1) ^ (2 * g + (hfin.toFinset.card - 1)) := hS2.2
    _ = _ := by rw [pow_one]

end G
end PadicSections

end
