import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.RankGenusFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.KummerGroupFinite

noncomputable section

namespace PadicSections
namespace G
namespace FiniteCharactersOpenSubgroup

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem finite_characters_of_isOpen (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hB : twBase k L A l)
    (z : ℕ → k) (hz : twRoots k l z) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    ∀ (hfin : (layerPlaces₂ H).Finite), IsFunField k (towerLayerField H) → PicHyp k (towerLayerField H) →
      Finite {ch : H →* Multiplicative (ZMod (l ^ 1)) // IsOpen (ch.ker : Set H)} := by
  letI := layerConstantAlgebra H
  intro hfin hF hP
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
  have hS : Finite (U ⧸ (twPow (towerLayerField H) (l ^ 1)).subgroupOf U) :=
    KummerSelmerFiniteness.finite_selmer_quotient_powers hB.1 hF hP hfin.toFinset (l ^ 1) (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hl0))
  have hQ : Finite (U ⧸ Φ.ker) := by rw [hker]; exact hS
  have hR : Finite Φ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange Φ).toEquiv
  exact Finite.of_equiv _ (Equiv.subtypeEquivRight (fun ch => hrange ch))

end FiniteCharactersOpenSubgroup
end G
end PadicSections
