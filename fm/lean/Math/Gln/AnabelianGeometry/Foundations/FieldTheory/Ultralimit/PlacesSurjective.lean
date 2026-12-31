import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Places

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField
namespace LimitPlacesAE

open UltraproductMembership UltraproductValuationSubring UltraproductCommonPole UltraproductPoleCombination LimitPlaceSurjectivity

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] {S : IntermediateField (UP U k) (UP U L)}

theorem limitPlace_surjective₂ (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) {N : ℕ} (h1 : OnePoleAE U k L N)
    (h0 : ∀ i, Nonempty (B.HPlace (k i) (L i))) (hpb : PoleBound k L) (h3 : PoleCount k L)
    (h4 : RelNoPole k L) (h5 : Comb k L) : Function.Surjective (ultralimitPlaceOfSequenceAE (U := U) hS h1) := by
  intro W
  have hK : ∀ c, algebraMap (UP U k) S c ∈ W.1 := W.2.1
  obtain ⟨t, ht⟩ := exists_out W
  obtain ⟨ft, hft⟩ := rep (U := U) (t : UP U L)
  obtain ⟨Nt, hNt⟩ := rep_bdd hS t hft
  let PZ : (∀ i, L i) → ∀ i, Set (B.HPlace (k i) (L i)) :=
    fun f i => {Q | ft i ∉ Q.1 ∧ f i ∉ Q.1}
  have hfin : ∀ f i, (PZ f i).Finite := fun f i => (h3 i (ft i)).1.subset (fun Q hQ => hQ.1)
  have hP : ∃ m, ∃ y : S, y ∉ W.1 ∧ ∃ f, mk U f = (y : UP U L) ∧
      ∀ᶠ i in (U : Filter ℕ), (PZ f i).ncard ≤ m := by
    refine ⟨Nt, t, ht, ft, hft, ?_⟩
    filter_upwards [hNt] with i hi
    have : PZ ft i = {Q | ft i ∉ Q.1} := by ext Q; simp [PZ]
    rw [this]; exact (h3 i (ft i)).2.trans hi
  classical
  obtain ⟨ys, hys, fs, hfs, hms⟩ := Nat.find_spec hP
  have key : ∀ y : S, y ∉ W.1 → ∀ fy, mk U fy = (y : UP U L) →
      ∀ᶠ i in (U : Filter ℕ), PZ fs i ⊆ {Q | fy i ∉ Q.1} := by
    intro y hy fy hfy
    by_contra hc
    have hn := U.eventually_not.2 hc
    obtain ⟨z, hz, fz, hfz, hzq⟩ := comb_step h5 W.1 hK ft ys y hys hy hfs hfy
    have hlt : ∀ᶠ i in (U : Filter ℕ), (PZ fz i).ncard < Nat.find hP := by
      filter_upwards [hn, hzq, hms] with i hni hzi hmi
      refine lt_of_lt_of_le (Set.ncard_lt_ncard ?_ (hfin fs i)) hmi
      have hsub : PZ fz i ⊆ PZ fs i := fun Q hQ => ⟨hQ.1, ((hzi Q hQ.1).1 hQ.2).1⟩
      refine HasSubset.Subset.ssubset_of_not_subset hsub fun hsup => hni fun Q hQ => ?_
      exact ((hzi Q hQ.1).1 (hsup hQ).2).2
    have hm0 : 0 < Nat.find hP := by
      obtain ⟨i, hi⟩ := hlt.exists
      omega
    have : Nat.find hP ≤ Nat.find hP - 1 := Nat.find_min' hP ⟨z, hz, fz, hfz, by
      filter_upwards [hlt] with i hi
      omega⟩
    omega
  have hne : ∀ᶠ i in (U : Filter ℕ), ∃ Q, Q ∈ PZ fs i :=
    common_pole hS h4 W.1 hK t ys ht hys hft hfs
  obtain ⟨Q, hQ⟩ := choose_ae _ hne
  have sub1 : PlaceSequenceValuationSubring hS Q ≤ W.1 := by
    intro x hx
    by_contra hxw
    obtain ⟨fx, hfx⟩ := rep (U := U) (x : UP U L)
    rw [mem_limitValuationSubring_iff hS Q x hfx] at hx
    obtain ⟨i, hi1, hi2, hi3⟩ := ((key x hxw fx hfx).and (hQ.and hx)).exists
    exact hi1 hi2 hi3
  have sub2 : W.1 ≤ PlaceSequenceValuationSubring hS Q := by
    intro x hxw
    by_contra hx
    obtain ⟨fx, hfx⟩ := rep (U := U) (x : UP U L)
    have hxn : ∀ᶠ i in (U : Filter ℕ), fx i ∉ (Q i).1 :=
      U.eventually_not.2 (by rwa [mem_limitValuationSubring_iff hS Q x hfx] at hx)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ (PlaceSequenceValuationSubring hS Q).zero_mem)
    apply W.2.2
    ext y
    refine ⟨fun _ => ValuationSubring.mem_top y, fun _ => ?_⟩
    obtain ⟨fy, hfy⟩ := rep (U := U) (y : UP U L)
    obtain ⟨Ny, hNy⟩ := rep_bdd hS y hfy
    have hw : y * x⁻¹ ^ Ny ∈ W.1 := by
      apply sub1
      have hr : mk U (fy * (fun i => (fx i)⁻¹) ^ Ny) = ((y * x⁻¹ ^ Ny : S) : UP U L) := by
        rw [mk_mul, mk_pow, mk_inv, hfy, hfx, IntermediateField.coe_mul,
          IntermediateField.coe_pow, IntermediateField.coe_inv]
      rw [mem_limitValuationSubring_iff hS Q _ hr]
      filter_upwards [hxn, hNy] with i hi1 hi2
      have hi3 := hpb i (Q i) (fx i) (fy i) hi1
      have hi4 : (fx i)⁻¹ ∈ (Q i).1 := ((Q i).1.mem_or_inv_mem _).resolve_left hi1
      show fy i * ((fx i)⁻¹) ^ Ny ∈ (Q i).1
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hi2
      rw [he, pow_add, ← mul_assoc]
      exact (Q i).1.mul_mem _ _ hi3 (pow_mem hi4 e)
    have hxp : x ^ Ny ∈ W.1 := pow_mem hxw Ny
    have : y = y * x⁻¹ ^ Ny * x ^ Ny := by
      rw [inv_pow, inv_mul_cancel_right₀ (pow_ne_zero _ hx0)]
    rw [this]
    exact W.1.mul_mem _ _ hw hxp
  refine ⟨Q, Subtype.ext ?_⟩
  show PlaceSequenceValuationSubring hS Q = W.1
  exact le_antisymm sub1 sub2


theorem a3 {g : ℤ} (hs : EventualGenusHypotheses (k := k) (L := L) U g) (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) :
    ∃ pl, A3 S pl := by
  have h1 : OnePoleAE U k L (g + 1).toNat := by
    filter_upwards [hs.2] with i hi
    exact fun Q => onePole_hypothesis_holds g (k i) (L i) (hs.1 i).1 (hs.1 i).2 hi Q
  have h0 : ∀ i, Nonempty (B.HPlace (k i) (L i)) := fun i => by
    obtain ⟨n, hn⟩ := genus_at hs i
    exact places_hypothesis_holds (n : ℤ) (k i) (L i) (hs.1 i).1 (hs.1 i).2 hn
  have hpb : PoleBound k L := fun i => by
    obtain ⟨n, hn⟩ := genus_at hs i
    exact poleBound_hypothesis_holds (n : ℤ) (k i) (L i) (hs.1 i).1 (hs.1 i).2 hn
  have h3 : PoleCount k L := fun i => by
    obtain ⟨n, hn⟩ := genus_at hs i
    exact poleCount_hypothesis_holds (n : ℤ) (k i) (L i) (hs.1 i).1 (hs.1 i).2 hn
  have h4 : RelNoPole k L := fun i => by
    obtain ⟨n, hn⟩ := genus_at hs i
    exact relation_hypothesis_holds (n : ℤ) (k i) (L i) (hs.1 i).1 (hs.1 i).2 hn
  have h5 : Comb k L := fun i => by
    obtain ⟨n, hn⟩ := genus_at hs i
    exact combination_hypothesis_holds (n : ℤ) (k i) (L i) (hs.1 i).1 (hs.1 i).2 hn
  exact ⟨ultralimitPlaceOfSequenceAE hS h1, fun P x => Iff.rfl, limitPlace_surjective₂ hS h1 h0 hpb h3 h4 h5, limitPlace_eq_iff hS h1⟩

end LimitPlacesAE
end UltralimitFunctionField
end G
end PadicSections
