import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs
import Gln.ArtinConjecture.AllFields.PadicFamilies.RefinedPairs.Characters.Basic
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantAtPoint
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk PadicHodge
variable {p : ℕ} [Fact p.Prime] (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦]

theorem deg_iff (g : PadicAbsoluteGaloisGroup₂ p) (n : ℕ) : PadicHodge.Deg g 0 n ↔ HasDeg g n := by simp [PadicHodge.Deg, HasDeg]

theorem resDeg_spec : 0 < ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 ∧ (∃ s ∈ 𝒦.fixingSubgroup, HasDeg s (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦)) ∧
    (∀ s ∈ 𝒦.fixingSubgroup, ∀ k, HasDeg s k → ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 ∣ k) ∧
    ∀ w : weil 𝒦, (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) ∣ deg w.1 := by
  obtain ⟨Φ, pos, dvd⟩ := exists_isFrob 𝒦
  obtain ⟨f, hf⟩ := Int.eq_ofNat_of_zero_le pos.le
  have deg' : ∀ s ∈ 𝒦.fixingSubgroup, ∀ k, HasDeg s k → f ∣ k := fun s hs k h => by
    obtain ⟨w, rfl, e⟩ := (exists_weil_iff s k).2 h
    have := dvd ⟨w, hs⟩
    rw [hf, show deg w = (k : ℤ) from e] at this
    exact Int.natCast_dvd_natCast.1 this
  have f0 : 0 < f := by omega
  have mem : f ∈ {n : ℕ | 0 < n ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s n} :=
    ⟨f0, gal Φ.1, Φ.2, (exists_weil_iff _ _).1 ⟨Φ.1, rfl, hf⟩⟩
  have eq : ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 = f := by
    refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨f, mem⟩ ?_)
    rintro n ⟨n0, s, hs, h⟩
    exact Nat.le_of_dvd n0 (deg' s hs n h)
  rw [eq]
  exact ⟨f0, mem.2, deg', fun w => hf ▸ dvd w⟩

@[reducible] def baseK : ArtinAllFields.SL.Loc.Base p where
  H := 𝒦.fixingSubgroup
  isOpen := 𝒦.fixingSubgroup_isOpen
  f := ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦
  f_pos := (resDeg_spec 𝒦).1
  frob := ⟨(resDeg_spec 𝒦).2.1.choose, (resDeg_spec 𝒦).2.1.choose_spec.1⟩
  deg_frob := (deg_iff _ _).2 (resDeg_spec 𝒦).2.1.choose_spec.2
  f_dvd g hg k h := (resDeg_spec 𝒦).2.2.1 g hg k ((deg_iff g k).1 h)

theorem exists_weil_frob : ∃ Φ : weil 𝒦, weilToGalois Φ = (baseK 𝒦).frob ∧ deg Φ.1 = (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) := by
  obtain ⟨w, e, d⟩ := (exists_weil_iff _ _).2 ((deg_iff _ _).1 (baseK 𝒦).deg_frob)
  exact ⟨⟨w, show gal w ∈ 𝒦.fixingSubgroup from e ▸ (baseK 𝒦).frob.2⟩, Subtype.ext e, d⟩

theorem deg_zero (w : weil 𝒦) (h : deg w.1 = 0) : PadicHodge.Deg (weilToGalois w).1 0 0 :=
  (deg_iff _ _).2 ((exists_weil_iff _ _).1 ⟨w.1, rfl, by simpa using h⟩)

theorem galois_unramified_character_weil_eq_zpow {χ : (baseK 𝒦).H →ₜ* (Qp p)ˣ} {x : Qp p} (h : (baseK 𝒦).IsCrysChar χ 0 x) (w : weil 𝒦) (m : ℤ)
    (hm : deg w.1 = (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * m) : (χ (weilToGalois w) : Qp p) = x ^ m := by
  obtain ⟨Φ, e, d⟩ := exists_weil_frob 𝒦
  have d0 : deg (w * (Φ ^ m)⁻¹).1 = 0 := by simp [hm, d, mul_comm]
  have := h.unramified (weilToGalois (w * (Φ ^ m)⁻¹)) (deg_zero 𝒦 _ d0)
  rw [map_mul, map_inv, map_zpow, e, map_mul, map_inv, map_zpow, mul_inv_eq_one] at this
  rw [this, Units.val_zpow_eq_zpow_val, h.apply_frob]

end ArtinAllFieldsProofs.DeterminantAtPoint
