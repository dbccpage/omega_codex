import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.KummerCharacterCount

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem exists_character_ker_eq_subgroupOf {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hl : l.Prime) (R H : Subgroup G) (hH : IsOpen (H : Set G)) (hnor : (H.subgroupOf R).Normal)
    (hidx : H.relIndex R = l) :
    ∃ ch : R →* Multiplicative (ZMod (l ^ 1)), IsOpen (ch.ker : Set R) ∧ ch.ker = H.subgroupOf R := by
  have : Fact l.Prime := ⟨hl⟩
  have hQ : Nat.card (R ⧸ H.subgroupOf R) = l := by
    rw [← hidx]; rfl
  have hM : Nat.card (Multiplicative (ZMod (l ^ 1))) = l := by
    rw [pow_one]; simp
  let e := mulEquivOfPrimeCardEq hQ hM
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' (H.subgroupOf R)), ?_, ?_⟩
  · have hk : (e.toMonoidHom.comp (QuotientGroup.mk' (H.subgroupOf R))).ker = H.subgroupOf R := by
      ext x; simp
    rw [hk]
    exact hH.preimage continuous_subtype_val
  · ext x; simp

theorem indexPrimeStep_exists_kummer_root (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hB : twBase k L A l)
    (z : ℕ → k) (hz : twRoots k l z) (R H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hle : H ≤ R) (hnor : (H.subgroupOf R).Normal) (hidx : H.relIndex R = l) :
    letI := layerConstantAlgebra R
    ∃ (f : (towerLayerField R)ˣ) (y : twT k L A l S), f ∈ twUSet k (towerLayerField R) (layerPlaces₂ R) l ∧
      f ∉ twPow (towerLayerField R) l ∧ y ^ l = ((f : towerLayerField R) : twT k L A l S) ∧
      (∀ σ : towerGaloisGroup₂ k L A l S, σ ∈ R → σ y = y → σ ∈ H) ∧ (∀ σ ∈ H, σ y = y) := by
  letI := layerConstantAlgebra R
  have hl : l.Prime := hB.2.2.2.2.1
  have hl0 : l ≠ 0 := hl.ne_zero
  obtain ⟨hi, hii, hiii, -, -, -⟩ := hK k L A l S hB z hz R hR 1
  obtain ⟨ch, hcho, hchk⟩ := exists_character_ker_eq_subgroupOf hl R H hH hnor hidx
  obtain ⟨f, hf, hrel⟩ := hii ch hcho
  obtain ⟨y, hy⟩ := hi f hf
  have hprim : IsPrimitiveRoot (algebraMap L (twT k L A l S) (algebraMap k L (z 1))) (l ^ 1) :=
    (hz 1).1.map_of_injective ((algebraMap L (twT k L A l S)).comp (algebraMap k L)).injective
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply f.ne_zero
    have : (((f : towerLayerField R)) : twT k L A l S) = 0 := by rw [← hy, zero_pow (pow_ne_zero _ hl0)]
    exact Subtype.ext this
  have hker : ∀ g : R, ch g = 1 ↔ (g : towerGaloisGroup₂ k L A l S) ∈ H := by
    intro g
    rw [← MonoidHom.mem_ker, hchk, Subgroup.mem_subgroupOf]
  refine ⟨f, y, by simpa using hf, ?_, by simpa using hy, ?_, ?_⟩
  · intro hp
    have h1 : IsLayerKummerCharacter z 1 R (f : towerLayerField R) 1 := (hiii f hf).2 (by simpa using hp)
    have h2 := isKummerCharacter_unique₃ z hz hl0 1 R f f.ne_zero (hi f hf) _ _ hrel h1
    have htop : H.subgroupOf R = ⊤ := by
      rw [← hchk, h2, MonoidHom.ker_one]
    have : H.relIndex R = 1 := by
      unfold Subgroup.relIndex; rw [htop, Subgroup.index_top]
    rw [hidx] at this
    exact hl.one_lt.ne' this
  · intro σ hσ hfix
    have e1 := hrel ⟨σ, hσ⟩ y hy
    change σ y = _ at e1
    rw [hfix] at e1
    have e2 : algebraMap L (twT k L A l S) (algebraMap k L (z 1)) ^
        (Multiplicative.toAdd (ch ⟨σ, hσ⟩)).val = 1 := by
      have := e1.symm
      calc _ = (algebraMap L (twT k L A l S) (algebraMap k L (z 1)) ^
          (Multiplicative.toAdd (ch ⟨σ, hσ⟩)).val * y) * y⁻¹ := by field_simp
        _ = 1 := by rw [this, mul_inv_cancel₀ hy0]
    have hn : NeZero (l ^ 1) := ⟨pow_ne_zero _ hl0⟩
    have e3 := (hprim.pow_eq_one_iff_dvd _).1 e2
    have e4 : (Multiplicative.toAdd (ch ⟨σ, hσ⟩)).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt e3 (ZMod.val_lt _)
    have e5 : ch ⟨σ, hσ⟩ = 1 := by
      have : Multiplicative.toAdd (ch ⟨σ, hσ⟩) = 0 := (ZMod.val_eq_zero _).1 e4
      exact this
    exact (hker ⟨σ, hσ⟩).1 e5
  · intro σ hσ
    have e1 := hrel ⟨σ, hle hσ⟩ y hy
    have e5 : ch ⟨σ, hle hσ⟩ = 1 := (hker ⟨σ, hle hσ⟩).2 hσ
    change σ y = _ at e1
    rw [e1, e5]
    simp

end G
end PadicSections

end
