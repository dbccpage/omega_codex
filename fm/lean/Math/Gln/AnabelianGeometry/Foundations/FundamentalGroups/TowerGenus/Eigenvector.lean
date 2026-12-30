import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.KummerStep
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Resolvent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem ptTwGenusUpD_y {S : Set (HPlace k L)} (hS : twTowHyp k L A l S)
    (R H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) (hle : H ≤ R)
    (hnor : (H.subgroupOf R).Normal) (hidx : H.relIndex R = l) :
    ∃ y : twT k L A l S, (∀ σ ∈ H, σ y = y) ∧ (∀ σ ∈ R, σ y = y → σ ∈ H) ∧
      (∀ σ ∈ R, σ (y ^ l) = y ^ l) ∧ ∃ σ ∈ R, σ ∉ H := by
  have hk : IsAlgClosed k := hS.1
  have hl : l.Prime := hS.2.2.2.2.2.1
  have hlk : (l : k) ≠ 0 := hS.2.2.2.2.2.2.1
  have hl0 : l ≠ 0 := hl.ne_zero
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ l hl hlk
  obtain ⟨ch, hcho, hchk⟩ := exists_character_ker_eq_subgroupOf hl R H hH hnor hidx
  obtain ⟨y, hy0, hy⟩ := exists_resolvent_eigenvector_tower_of_isOpen_ker (A := A) (S := S) hl hz 1 R hR ch hcho
  have hprim := isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz 1
  set ζ := algebraMap L (twT k L A l S) (algebraMap k L (z 1))
  have hker : ∀ g : R, ch g = 1 ↔ (g : towerGaloisGroup₂ k L A l S) ∈ H := by
    intro g
    rw [← MonoidHom.mem_ker, hchk, Subgroup.mem_subgroupOf]
  have hn : NeZero (l ^ 1) := ⟨pow_ne_zero _ hl0⟩
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    have e1 := hy ⟨σ, hle hσ⟩
    have e5 : ch ⟨σ, hle hσ⟩ = 1 := (hker ⟨σ, hle hσ⟩).2 hσ
    change σ y = _ at e1
    rw [e1, e5]
    simp
  · intro σ hσ hfix
    have e1 := hy ⟨σ, hσ⟩
    change σ y = _ at e1
    rw [hfix] at e1
    have e2 : ζ ^ (Multiplicative.toAdd (ch ⟨σ, hσ⟩)).val = 1 := by
      have h3 : ζ ^ (Multiplicative.toAdd (ch ⟨σ, hσ⟩)).val * y = 1 * y := by rw [one_mul]; exact e1.symm
      exact mul_right_cancel₀ hy0 h3
    have e3 := (hprim.pow_eq_one_iff_dvd _).1 e2
    have e4 : (Multiplicative.toAdd (ch ⟨σ, hσ⟩)).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt e3 (ZMod.val_lt _)
    have e5 : ch ⟨σ, hσ⟩ = 1 := by
      have : Multiplicative.toAdd (ch ⟨σ, hσ⟩) = 0 := (ZMod.val_eq_zero _).1 e4
      exact this
    exact (hker ⟨σ, hσ⟩).1 e5
  · intro σ hσ
    have e1 := hy ⟨σ, hσ⟩
    change σ y = _ at e1
    rw [map_pow, e1, mul_pow, ← pow_mul, mul_comm _ l, pow_mul]
    have : ζ ^ l = 1 := by simpa using hprim.pow_eq_one
    rw [this, one_pow, one_mul]
  · by_contra hno
    push_neg at hno
    have htop : H.subgroupOf R = ⊤ := by
      rw [eq_top_iff]
      intro g _
      exact hno g g.2
    have : H.relIndex R = 1 := by
      unfold Subgroup.relIndex; rw [htop, Subgroup.index_top]
    rw [hidx] at this
    exact hl.one_lt.ne' this

end G
end PadicSections

end
