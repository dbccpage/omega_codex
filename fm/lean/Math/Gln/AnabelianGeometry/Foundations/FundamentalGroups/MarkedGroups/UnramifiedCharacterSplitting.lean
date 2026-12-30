import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.SumsOverPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.ProcyclicTorsionFree

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedCharacterSplitting

open QuotientSectionOrbits CharacterValueAtPlace PlaceRepresentativeSums

variable {l : ℕ} (D : SdDatum l) (N : Subgroup (DatumQuotientGroup D)) [N.Normal]

theorem placeElement_mem_and_minimal (hN : IsOpen (N : Set (DatumQuotientGroup D))) (g w : DatumQuotientGroup D) :
    placeElement₂ N g w ∈ N ∧ placeElement₂ N g w = (w * g * w⁻¹) ^ sInf {e : ℕ | 1 ≤ e ∧ w * g ^ e * w⁻¹ ∈ N} ∧
      1 ≤ sInf {e : ℕ | 1 ≤ e ∧ w * g ^ e * w⁻¹ ∈ N} ∧
      ∀ k, 0 < k → k < sInf {e : ℕ | 1 ≤ e ∧ w * g ^ e * w⁻¹ ∈ N} → (w * g * w⁻¹) ^ k ∉ N := by
  have := fin D N hN
  have hfi : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hne : (N.index) ∈ {e : ℕ | 1 ≤ e ∧ w * g ^ e * w⁻¹ ∈ N} := by
    refine ⟨Nat.one_le_iff_ne_zero.2 hfi, ?_⟩
    rw [← conj_pow]; exact Subgroup.pow_index_mem N _
  have hmem := Nat.sInf_mem ⟨_, hne⟩
  refine ⟨hmem.2, ?_, hmem.1, fun k hk0 hk h => ?_⟩
  · unfold placeElement₂; rw [conj_pow]
  · rw [conj_pow] at h
    exact Nat.notMem_of_lt_sInf hk ⟨hk0, h⟩

theorem split (hN : IsOpen (N : Set (DatumQuotientGroup D))) (x₁ : Option (Fin D.r) × D.E)
    (χ : N →* Multiplicative (ZMod l)) (hχo : IsOpen (χ.ker : Set N)) (hχ1 : χ ≠ 1)
    (hv : val D N χ x₁ = 0) :
    ∃ N' : Subgroup (DatumQuotientGroup D), N'.Normal ∧ IsOpen (N' : Set (DatumQuotientGroup D)) ∧ N' ≤ N ∧
      ∃ n : D.E, QuotientGroup.mk' (sdJ D) n ∈ N ∧
        ¬ definesSamePlace (sdGen D) (N'.comap (QuotientGroup.mk' (sdJ D))) x₁ (x₁.1, n * x₁.2) := by
  have : TotallyDisconnectedSpace (DatumQuotientGroup D) := quotientTotallyDisconnected_holds l D
  have ht2 := DatumCharacterDescent.t2Space_datumQuotientGroup D
  obtain ⟨y, hy⟩ : ∃ y : N, χ y ≠ 1 := by
    by_contra h; push Not at h; exact hχ1 (MonoidHom.ext h)
  obtain ⟨n, hn⟩ := QuotientGroup.mk'_surjective (sdJ D) (y : DatumQuotientGroup D)
  set K : Subgroup (DatumQuotientGroup D) := χ.ker.map N.subtype
  have hmemK : ∀ a (ha : a ∈ N), a ∈ K ↔ χ ⟨a, ha⟩ = 1 := by
    intro a ha
    constructor
    · rintro ⟨⟨a', ha'N⟩, ha', rfl⟩; exact ha'
    · intro h; exact ⟨⟨a, ha⟩, h, rfl⟩
  have hKo : IsOpen (K : Set (DatumQuotientGroup D)) := by
    have : (K : Set (DatumQuotientGroup D)) = Subtype.val '' (χ.ker : Set N) := by
      ext a; simp [K, Subgroup.coe_map]
    rw [this]; exact hN.isOpenMap_subtype_val _ hχo
  have hKc : IsClosed (K : Set (DatumQuotientGroup D)) := Subgroup.isClosed_of_isOpen K hKo
  have hKN : K ≤ N := fun a ⟨b, _, hb⟩ => hb ▸ b.2
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hKo K.one_mem
  refine ⟨H.toSubgroup, H.isNormal', H.isOpen', fun a ha => hKN (hH ha), n, ?_, ?_⟩
  · rw [hn]; exact y.2
  · rintro ⟨-, h, hh, z, hz, e⟩
    set π := QuotientGroup.mk' (sdJ D)
    set g := π (sdGen D x₁.1)
    set w := π x₁.2
    have e2 : π n * w = π h * w * π z := by
      have := congrArg π e; simpa [map_mul] using this
    have hz' : π z ∈ (Subgroup.zpowers g).topologicalClosure :=
      ClosedProcyclicSubgroups.map_mem π QuotientGroup.continuous_mk _ z hz
    have hu : w * π z * w⁻¹ ∈ (Subgroup.zpowers (w * g * w⁻¹)).topologicalClosure :=
      ClosedProcyclicSubgroups.conj_mem w g _ hz'
    have hpn : π n = π h * (w * π z * w⁻¹) := by
      rw [← mul_assoc, ← mul_assoc, ← e2]; group
    have hhK : π h ∈ K := hH hh
    have huN : w * π z * w⁻¹ ∈ N := by
      have := N.mul_mem (N.inv_mem (hKN hhK)) (show π n ∈ N by rw [hn]; exact y.2)
      rw [hpn] at this; simpa using this
    obtain ⟨hPN, hPeq, he1, hmin⟩ := placeElement_mem_and_minimal D N hN g w
    have hu2 := ClosedProcyclicSubgroups.inter N (Subgroup.isClosed_of_isOpen N hN) (w * g * w⁻¹)
      (by omega) (by rw [← hPeq]; exact hPN) hmin _ hu huN
    rw [← hPeq] at hu2
    have hPK : placeElement₂ N g w ∈ K := by
      rw [hmemK _ hPN]
      unfold val sdEval at hv
      rw [dif_pos hPN] at hv
      exact toAdd_eq_zero.1 hv
    have huK : w * π z * w⁻¹ ∈ K :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hPK) hKc hu2
    have hnK : π n ∈ K := by rw [hpn]; exact K.mul_mem hhK huK
    rw [hmemK _ (show π n ∈ N by rw [hn]; exact y.2)] at hnK
    apply hy
    have : (⟨π n, by rw [hn]; exact y.2⟩ : N) = y := Subtype.ext hn
    rw [← this]; exact hnK

end UnramifiedCharacterSplitting
end G
end PadicSections

end
