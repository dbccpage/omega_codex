import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.DegreePower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteFibres.ProEllImage

noncomputable section

namespace PadicSections
namespace G

theorem hitDegreePositive_holds : HitDegreePositive := by
  intro p l _ _ hpl F K' _ _ _ _ _ hK th a hin H hHo E _ _ _ _ _ V hVc hVi hVl r s W hr hrp hh
    z hz n hFr hkeep
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CompactSpace (HE.GK (RatFunc (ZMod p))) := absoluteGaloisCompact_holds _
  obtain ⟨dg, hdg, hdgD⟩ := constantDegreeExists_holds p (RatFunc (ZMod p))
  have hl : l.Prime := Fact.out
  have hp : p.Prime := Fact.out
  have hzn : ActsOnConstantsWithDegree p z (ProfiniteInteger.ofNat n) := frobeniusHasDegree_holds p K' z s n hFr
  have hxe : ActsOnConstantsWithDegree p (th z) (dg (th z)) := hdg (th z)
  have hze := hin.deg z (dg (th z)) hxe
  have huniq : ProfiniteInteger.mul a (dg (th z)) = ProfiniteInteger.ofNat n := constantDegreeUnique_holds p K' z _ _ hze hzn
  have hae : ∀ m : ℕ+, a.1 m * (dg (th z)).1 m = (n : ZMod m) := fun m =>
    congrArg (fun u : ProfiniteInteger => u.1 m) huniq
  have hel : ∀ j : ℕ, (dg (th z)).1 ⟨l ^ j, pow_pos hl.pos j⟩ = (n : ZMod (l ^ j)) := by
    intro j
    obtain ⟨b, hb, hopos, hdv⟩ := exists_prime_pow_dvd_orderOf_zmod_pow p l hp hl hpl j
    have hd := hin.degree_modEq z (dg (th z)) (ProfiniteInteger.ofNat n) hxe hzn b hb ⟨_, hopos⟩ rfl
    have hc := (dg (th z)).2 ⟨l ^ j, pow_pos hl.pos j⟩ ⟨_, hopos⟩ hdv
    rw [← hc, hd]
    show ZMod.castHom hdv (ZMod (l ^ j)) ((n : ℕ) : ZMod (orderOf (p : ZMod (l ^ b)))) = _
    rw [map_natCast]
  obtain ⟨y, hy⟩ := ProfiniteIntIdempotent.powEx (th z) (profiniteOneAtPrime l hl a)
  have hyd : dg y = ProfiniteInteger.ofNat n := Subtype.ext (funext fun m => by
    rw [freeT8_deg_epow hdgD hy m]
    exact profiniteOneAtPrime_mul_eq_natCast l hl a _ n hae hel m)
  have hyC : ActsOnConstantsWithDegree p y (ProfiniteInteger.ofNat n) := hyd ▸ hdg y
  obtain ⟨N1, hN1, hN1p, hN1H⟩ := exists_open_normal_le_of_isOpen H hHo
  obtain ⟨k1, -, hk1⟩ := hy N1 hN1 hN1p
  have hyH : y ∈ H := by
    have h1 : (th z) ^ k1 ∈ H := H.pow_mem hz k1
    have h2 : y⁻¹ * (th z) ^ k1 ∈ H := hN1H hk1
    have e : y = (th z) ^ k1 * (y⁻¹ * (th z) ^ k1)⁻¹ := by group
    rw [e]; exact H.mul_mem h1 (H.inv_mem h2)
  have hyW : ∀ t, y t ∈ W ↔ t ∈ W := KeptPlacesProfinitePow.keeps_of_isProfinitePow hkeep hy
  have hW : W ≠ ⊤ := by
    rintro rfl
    obtain ⟨ta, -, -, -, -, -, hne, hinW, -⟩ := hh
    exact hne (eq_one_of_inertAt_top₃ _ hinW)
  have hV : V ⟨y, hyH⟩ = V ⟨th z, hz⟩ := by
    have hw := ladicCongruenceElementEqOne_holds p l H hHo E V hVc hVl ((⟨th z, hz⟩ : H)⁻¹ * ⟨y, hyH⟩) ?_
    · rw [map_mul, map_inv] at hw
      exact (inv_mul_eq_one.1 hw).symm
    · intro N hN
      have hNo : IsOpen ((N.map H.subtype : Subgroup (HE.GK (RatFunc (ZMod p)))) :
          Set (HE.GK (RatFunc (ZMod p)))) := by
        rw [Subgroup.coe_map]; exact hHo.isOpenMap_subtype_val _ hN
      obtain ⟨N0, hN0, hN0p, hN0N⟩ := exists_open_normal_le_of_isOpen _ hNo
      obtain ⟨k, hk, hkN⟩ := exists_coprime_inv_mul_pow_mem l hl a (th z) y hy N0 hN0 hN0p
      refine ⟨k, hk, ((⟨th z, hz⟩ : H)⁻¹ * ⟨y, hyH⟩) ^ k, ?_, by rw [map_pow]⟩
      obtain ⟨u, huN, hu⟩ := Subgroup.mem_map.1 (hN0N hkN)
      have e : u = ((⟨th z, hz⟩ : H)⁻¹ * ⟨y, hyH⟩) ^ k := by
        apply Subtype.ext
        have hu' : (u : HE.GK (RatFunc (ZMod p))) = ((th z)⁻¹ * y) ^ k := hu
        rw [hu']
        simp
      rw [← e]; exact huN
  have hact : HE.act ((1 : H) : HE.GK (RatFunc (ZMod p))) W = W := by
    ext t; simp only [HE.act, ValuationSubring.mem_comap]; exact Iff.rfl
  refine ⟨1, ⟨y, hyH⟩, ?_, 1, 1, le_rfl, le_rfl, by rw [pow_one, pow_one, hV]⟩
  rw [hact]
  refine ⟨hyW, 1, n, le_rfl, hFr.1, ?_⟩
  rw [pow_one]
  exact valuation_sub_pow_lt_one_of_actsOnConstantsWithDegree p W hW y hyW n hyC

end G
end PadicSections
