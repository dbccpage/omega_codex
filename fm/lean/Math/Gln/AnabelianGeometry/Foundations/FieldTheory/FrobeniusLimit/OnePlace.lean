import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusLimit.UltrafilterLimit
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusLimit.PlaceCount
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusLimit.MultiplicativeOrder
import Gln.AnabelianGeometry.Foundations.Valuations.Extension.IntermediateField

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

theorem onePlace_red {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]
    [CharP (HR.kF (K := K) p) p] (u : ValuationSubring (HE.Cl K)) (Fb : HR.kF (K := K) p ≃+* HR.kF (K := K) p)
    (m D : ℕ) (hFb : ∀ y : HR.kF (K := K) p, y ^ (p ^ D) = y → Fb y = y ^ (p ^ m))
    (zi : Option (HE.Cl K)) (bi : Option (HR.kF (K := K) p))
    (hfix : ∀ β, bi = some β → β ^ (p ^ D) = β)
    (hR : GenusZeroPrimeToP.RedEq p u (zi.map fun w => w ^ (p ^ m)) bi) : GenusZeroPrimeToP.RedEq p u zi (bi.map Fb.symm) := by
  rcases zi with _ | w <;> rcases hb : bi with _ | β
  · trivial
  · simp [GenusZeroPrimeToP.RedEq, hb] at hR
  · simp only [GenusZeroPrimeToP.RedEq, Option.map, hb] at hR ⊢
    rw [map_pow] at hR
    by_contra hle
    push Not at hle
    exact absurd hR (not_lt.2 (pow_le_one₀ zero_le' hle))
  · simp only [GenusZeroPrimeToP.RedEq, Option.map, hb] at hR ⊢
    set γ := Fb.symm β with hγ
    have hβ := hfix β hb
    have hγD : γ ^ (p ^ D) = γ := by
      apply Fb.injective
      rw [map_pow, hγ, RingEquiv.apply_symm_apply, hβ]
    have hβγ : β = γ ^ (p ^ m) := by
      rw [← hFb γ hγD, hγ, RingEquiv.apply_symm_apply]
    rw [hβγ, SubmonoidClass.coe_pow, ← sub_pow_char_pow, map_pow] at hR
    by_contra hle
    push Not at hle
    exact absurd hR (not_lt.2 (one_le_pow₀ hle))

theorem existsReductionPlace_holds : ExistsReductionPlace := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK hC S hS bU kl hB z Si hT Fb hFb
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : CharP (HR.kF (K := K) p) p := ConstantFieldCharP.charP_constantField p
  obtain ⟨⟨-, -, hSi, hSSi, hun⟩, -⟩ := hT
  obtain ⟨⟨bc, f, hf, hfb⟩, -⟩ := hC
  obtain ⟨N0, hN0⟩ := s3CntU_holds p hp ka K hK Si hSi f hf
  set b1 := bc + p ^ N0 with hb1
  have hb1o : N0 ≤ orderOf (p : ZMod (l ^ b1)) := by
    by_contra hlt
    push Not at hlt
    have h1 := pow_le_pow_orderOf_zmod p l b1 hp hl hpl
    have h2 : p ^ orderOf (p : ZMod (l ^ b1)) < p ^ N0 := Nat.pow_lt_pow_right hp.one_lt hlt
    have h3 : b1 < l ^ b1 := Nat.lt_pow_self hl.one_lt
    omega
  have hfo : f ∣ orderOf (p : ZMod (l ^ b1)) := hfb.trans (orderOf_zmod_pow_dvd p l (Nat.le_add_right bc _))
  obtain ⟨X, hXc, hX⟩ := hN0 _ hb1o hfo
  have hXp : 0 < X.card := by
    have : (0 : ℝ) < (p : ℝ) ^ orderOf (p : ZMod (l ^ b1)) / 2 := by
      have : (0 : ℝ) < p := by exact_mod_cast hp.pos
      positivity
    exact_mod_cast this.trans_le hXc
  obtain ⟨v, hv⟩ := Finset.card_pos.1 hXp
  obtain ⟨hvt, hvu⟩ := hX v hv
  obtain ⟨u, hu⟩ := CrossedMapsToPoints.nrQLUp_holds K (ConstantFieldCompositum₃ ka K) v
  obtain ⟨hSiu, d, hd, hdo⟩ := hvu u hu
  have hne : u ≠ ⊤ := by
    rintro rfl
    apply hvt
    rw [← hu]
    ext x
    simp
  obtain ⟨b, hbb, m, hPt, hFbm⟩ := hFb b1
  have huSi : u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si := ⟨hne, hSiu⟩
  refine ⟨u, ⟨hne, fun h => hSiu (hSSi h)⟩, hun u huSi, fun i => ?_⟩
  have hR := hPt u huSi d hd (hdo.trans (orderOf_zmod_pow_dvd p l hbb)) i
  obtain ⟨⟨d', hd', hfix⟩, -, -⟩ := hB u ⟨hne, fun h => hSiu (hSSi h)⟩
  have hdd : d' = d := Nat.pow_right_injective hp.two_le (hd'.symm.trans hd)
  subst hdd
  refine onePlace_red p u Fb m _ hFbm (z i) (bU u i) (fun β hβ => ?_) hR
  have h1 := hfix i
  rw [hβ] at h1
  simp only [Option.map, Option.some.injEq] at h1
  rw [pow_pow_eq_of_mod_eq h1 (a := orderOf (p : ZMod (l ^ b1))) (b := 0) (by simp [Nat.mod_eq_zero_of_dvd hdo]),
    pow_zero, pow_one]

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
