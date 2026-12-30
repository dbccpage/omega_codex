import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LinkedSums
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TiedLocusFrames.BasePoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.TiedLocalLift
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k b : ℕ}

theorem local_lift {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ k)
    {d₁ : 𝒰 O D.K k →ₗ[O] 𝒰 O D.K (k + k + 1) ⧸ (tied₀ D b k).locus 𝔶 S}
    (hd : d₁ ∈ Tan ((mkₐ O ((tied₀ D b k).locus 𝔶 S)).comp (subMap O _ _ 0 k)) (RankInduction₂.summand ((tied₀ D b k).locus 𝔶 S) 0 k))
    (hv : ∀ v ∈ DistinguishedWildPrimes D, ∀ g i l, d₁ (((uS O _ k).c v g).y i l) = 0) :
    ∃ u ∉ (tied₀ D b k).locus 𝔶 S, ∃ L ∈ Tan (mkₐ O ((tied₀ D b k).locus 𝔶 S)) ((tied₀ D b k).locus 𝔶 S),
      (∀ a, L (subMap O _ _ 0 k (toLoc O D.K k a)) = mkₐ O _ u * d₁ (toLoc O D.K k a)) ∧
      ∀ a, L (subMap O _ _ (k + 1) k (toLoc O D.K k a)) = 0 := by
  have hn : (k + k + 1) / 2 = k := by omega
  have hAt : (tied₀ D b k).At 𝔶 :=
    U.at_of_std (b := b) ⟨fun v i _ => rfl, fun v hv => ⟨hv, ⟨k, by ring⟩, id, Or.inl (by rw [hn]; exact h)⟩⟩
  have N := U.nice hAt
  have hq := N.prime
  have := U.isCompleteNoetherianLocal_locus hAt
  have : Nontrivial (𝒰 O D.K (k + k + 1) ⧸ (tied₀ D b k).locus 𝔶 S) := Ideal.Quotient.nontrivial_iff.2 hq.ne_top
  have := FlaggedLoci.local_mk (O := O) ((tied₀ D b k).locus 𝔶 S)
  have : IsLocalHom ((mkₐ O ((tied₀ D b k).locus 𝔶 S)).comp (toLoc O D.K (k + k + 1))) :=
    ⟨fun _ x => .of_map (toLoc O D.K _) _ (.of_map (mkₐ O _) _ x)⟩
  have lg : (tied₀ D b k).loc O (k + k + 1) ≤ RingHom.ker ((mkₐ O ((tied₀ D b k).locus 𝔶 S)).comp (toLoc O D.K (k + k + 1))) :=
    fun r m => eq_zero_iff_mem.2 (U.loc_le hAt m)
  have hZ : ∀ v ∈ (tied₀ D b k).tie, (fun _ : WildPrime D.K => ({k} : Set ℕ)) v ⊆ {(k + k + 1) / 2} ∨
      (fun _ : WildPrime D.K => ({k} : Set ℕ)) v = .univ := fun v _ => .inl (by rw [hn])
  have SE := hAt.toValid.smooth_erase (O := O) D.f1 (Ideal.IsPrime.comap _) (U.loc_le hAt) (FlaggedLoci.avoids_comap.2 N.avoids) _ hZ
  obtain ⟨s, hs, HS⟩ := SE.exists_tan
  obtain ⟨u, hu, HL⟩ := U.lift_tan hAt ⟨hq, le_rfl, N.le, N.avoids⟩
  obtain ⟨d, hd0, e0, e1⟩ := GluedLocalLift.seed h (le_sup_left.trans N.ge) (le_sup_right.trans N.ge) (U.loc_le hAt) hd hv
  obtain ⟨d', hd', ed'⟩ := HS _ lg d hd0
  obtain ⟨L, hL, eL⟩ := HL (mkₐ O ((tied₀ D b k).locus 𝔶 S)) (fun r m => eq_zero_iff_mem.2 m) d' hd'
  have K0 (c) (hc : c + k ≤ k + k + 1) (a) := congrArg (fun φ => φ a) (GluedLocalLift.subMap_toLoc (O := O) (D := D) hc)
  have KE (c) (hc : c = 0 ∨ c = k + 1) (a) := congrArg (fun φ => φ a) (GluedLocalLift.erase_comp_sub (O := O) (D := D) k c hc)
  refine ⟨u * toLoc O D.K _ s, hq.mul_notMem hu hs, L, hL, fun a => ?_, fun a => ?_⟩
  · have k0 := K0 0 (by omega) a
    have ke := KE 0 (.inl rfl) a
    simp only [AlgHom.comp_apply] at k0 ke
    rw [k0, eL, ← ke, ed', e0, map_mul]
    simp only [AlgHom.comp_apply]
    ring
  · have k0 := K0 (k + 1) (by omega) a
    have ke := KE (k + 1) (.inr rfl) a
    simp only [AlgHom.comp_apply] at k0 ke
    rw [k0, eL, ← ke, ed', e1, mul_zero, mul_zero]

end ArtinAllFieldsProofs.TiedLocalLift
