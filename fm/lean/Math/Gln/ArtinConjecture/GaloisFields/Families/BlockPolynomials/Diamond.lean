import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.Existence
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_blocks
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (WD)
variable {B : Base} {D : Datum B} (c : Coef B) [CanP]

theorem exists_isDiamondElement (hC : LocalCorrespondence.LLC) {ar : LocalCorrespondence.ArtinMapFamily} (hA : LocalCorrespondence.IsArt ar) (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (hw : OvR D i w)
    (τ : ∀ n, (LocalCorrespondence.lf (w n)).W) (hτ : ∀ n, LocalCorrespondence.LF.deg (τ n) = 0) : ∃ δ, IsDiamondElement c ar i w τ δ := by
  have ht : ∀ n, ∃ t, PlaceLiesAbove (w n) (D.q i n) → Res ar i n (w n) (τ n) t := fun n => by
    by_cases h : PlaceLiesAbove (w n) (D.q i n)
    · obtain ⟨t, ht⟩ := res_ex hC hA h (τ n) (hτ n)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose t ht using ht
  let a : ℕ → ℤ_[B.p] := fun n => ((Multiplicative.toAdd (D.lg i n (t n))).val : ℕ)
  obtain ⟨l, -, hl⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map a) (by simp)
  refine ⟨_, t, l, ?_, fun k => ?_, rfl⟩
  · filter_upwards [hw] with n hn
    exact ht n hn
  · have h1 : Tendsto a NatHyperfilter₂ (𝓝 l) := hl
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1
    filter_upwards [h1.eventually (eventually_le_nhds (show (0 : ℝ) < (B.p : ℝ) ^ (-(k : ℤ)) from
      zpow_pos (by exact_mod_cast B.fp.out.pos) _))] with n hn
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hn
    rw [← hn]
    exact (map_natCast _ _).symm

theorem delta_eq (χ : Arith D) {n0 : ℕ} (h : χ.Lev n0) (i : Fin D.r) (a l : ℤ_[B.p])
    (ha : PadicInt.toZModPow n0 a = PadicInt.toZModPow n0 l) :
    χ.δ (Multiplicative.ofAdd (Pi.single i a)) = χ.δ (Multiplicative.ofAdd (Pi.single i l)) := by
  have h1 : a - l ∈ RingHom.ker (PadicInt.toZModPow n0 : ℤ_[B.p] →+* ZMod (B.p ^ n0)) := by
    rw [RingHom.mem_ker, map_sub, ha, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  obtain ⟨z, hz⟩ := h1
  have h2 : a = l + (B.p : ℤ_[B.p]) ^ n0 * z := by rw [← hz]; ring
  rw [h2, Pi.single_add, ofAdd_add, map_mul]
  have h3 : Pi.single i ((B.p : ℤ_[B.p]) ^ n0 * z) = (B.p : ℤ_[B.p]) ^ n0 • (Pi.single i z : Fin D.r → ℤ_[B.p]) := by
    ext j
    by_cases hj : j = i <;> simp [Pi.single_apply, hj]
  rw [h3, h, mul_one]

variable {c}
variable {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

theorem eventually_secondBlockCharacterValue_eq_diamond {χ : Arith D} {x : 𝓕.TT →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (hx : 𝓕.Appr χ x Fs) (i : Fin D.r)
    (w : ℕ → RamanujanSelberg.Pl D.K) {ar : LocalCorrespondence.ArtinMapFamily} {τ : ∀ n, (LocalCorrespondence.lf (w n)).W} {δ : WeightDiamondIwasawaAlgebra D c} (hδ : IsDiamondElement c ar i w τ δ) :
    ∀ᶠ n in NatHyperfilter₂, ∃ t, Res ar i n (w n) (τ n) t ∧ secondBlockCharacterValue χ i n (w n) t = x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT δ) := by
  obtain ⟨t, l, h1, h2, rfl⟩ := hδ
  obtain ⟨f, hf, -⟩ := hx.2.1
  obtain ⟨n0, hn0⟩ := hf.exists
  have hval : ∀ a : Dg D, x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (ArtinSoluble.Iwasawa.of c.O ((1 : WeightGroup D), a))) = (χ.δ a : Ql B.p) := fun a => by
    refine (hx.1.2.2.2.1 ((1 : WeightGroup D), a)).trans ?_
    simp
  rw [hval]
  by_cases hq : ∀ᶠ n in NatHyperfilter₂, PlaceLiesAbove (w n) (D.qt i n)
  · rw [if_pos hq]
    filter_upwards [h1, h2 n0, hq] with n h3 h4 h5
    refine ⟨t n, h3, ?_⟩
    rw [secondBlockCharacterValue, if_pos h5, Arith.dl, delta_eq χ hn0.1.2.1 i _ l (by rw [map_natCast]; exact h4)]
  · rw [if_neg hq]
    have hq' : ∀ᶠ n in NatHyperfilter₂, ¬ PlaceLiesAbove (w n) (D.qt i n) := Ultrafilter.eventually_not.2 hq
    filter_upwards [h1, h2 n0, hq'] with n h3 h4 h5
    refine ⟨t n, h3, ?_⟩
    rw [secondBlockCharacterValue, if_neg h5, Arith.dl, delta_eq χ hn0.1.2.1 i _ l (by rw [map_natCast]; exact h4), ← Units.val_inv_eq_inv_val,
      ← map_inv, ← ofAdd_neg, ← Pi.single_neg]

theorem eventually_weilCharacterValue_eq_diamond (hC : LocalCorrespondence.LLC) (hS : StrongMultiplicityOneHypothesis) {χ : Arith D} {x : 𝓕.TT →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ}
    (hx : 𝓕.Appr χ x Fs) {i : Fin D.r} {w : ℕ → RamanujanSelberg.Pl D.K} (hA : ∀ᶠ n in NatHyperfilter₂, At χ (Fs n) i n (w n))
    {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {Φ : ∀ n, (LocalCorrespondence.lf (w n)).W}
    {U : ∀ n, Fin D.N → WD (LocalCorrespondence.lf (w n)) 1} (hU : ∀ᶠ n in NatHyperfilter₂, LocalCorrespondence.LF.deg (Φ n) = -1 ∧ Blocks r (Φ n) (Fs n) (U n))
    {τ : ∀ n, (LocalCorrespondence.lf (w n)).W} (hτ : ∀ n, LocalCorrespondence.LF.deg (τ n) = 0) {δ : WeightDiamondIwasawaAlgebra D c} (hδ : IsDiamondElement c ar i w τ δ) :
    ∀ᶠ n in NatHyperfilter₂, ∀ j : Fin D.N, B.iC.symm (weilCharacterValue (U n j) (τ n)) =
      if j.val < B.b + 1 then 1 else x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT δ) := by
  filter_upwards [hA, hU, eventually_secondBlockCharacterValue_eq_diamond 𝓕 hx i w hδ] with n hn hu ht j
  obtain ⟨t, ht1, ht2⟩ := ht
  obtain ⟨g1, g2, -⟩ := blocks_good hC hS hL hn hu.1 hu.2 j
  by_cases hj : j.val < B.b + 1
  · rw [if_pos hj, g1 hj _ (hτ n), map_one]
  · rw [if_neg hj, g2 (by omega) _ t (hτ n) ht1, RingEquiv.symm_apply_apply, ht2]

end ArtinGaloisProofs.F8_blocks
