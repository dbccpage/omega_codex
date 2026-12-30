import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.CommonResidue
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.RamifiedCharacters
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.InertiaResidueField

noncomputable section

namespace PadicSections
namespace G

def KummerPrimePowTameRamification : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ →
    ∀ β : HE.Cl K', β ≠ 0 → s.valuation β ≠ 1 →
    ∃ x : HE.GK K', HE.InertAt x s ∧ HE.IsProLElement l x ∧
      ∃ (k : ℕ) (w' : HE.Cl K'), w' ^ (l ^ k) = β ∧ x w' ≠ w'

namespace InertiaGeometricNontrivialPlace

theorem geo {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP (HE.Cl K) p]
    (s : ValuationSubring (HE.Cl K)) (x : HE.GK K) (hx : HE.InertAt x s) :
    x ∈ HE.barPart (K := K) p ⊤ := by
  refine ⟨Subgroup.mem_top x, fun y hy => ?_⟩
  have hxy : x y ∈ HE.kSet (K := K) p := by
    obtain ⟨n, hn, hyn⟩ := hy
    exact ⟨n, hn, by rw [← map_pow, hyn]⟩
  exact InertialPairKummerValue.const_eq s hxy hy (hx.2 y (InertialPairKummerValue.const_mem (Fact.out : p.Prime) s hy))

theorem ne_top {K : Type} [Field K] (s : ValuationSubring (HE.Cl K)) (x : HE.GK K)
    (hx : HE.InertAt x s) (h1 : x ≠ 1) : s ≠ ⊤ := by
  rintro rfl
  apply h1
  refine AlgEquiv.ext fun y => ?_
  rw [AlgEquiv.one_apply]
  by_contra hne
  have h2 := hx.2 y (ValuationSubring.mem_top y)
  exact (valuation_lt_one_iff_inv_notMem₆ _ _ (sub_ne_zero.2 hne)).1 h2 (ValuationSubring.mem_top _)

end InertiaGeometricNontrivialPlace

end G
end PadicSections

namespace PadicSections
namespace G

open InertialPairKummerValue InertiaGeometricNontrivialPlace in
theorem unitAtInertialPair_of_tameRamification (hR : KummerPrimePowTameRamification) : UnitAtInertialPair := by
  intro h1a h1b h1c hVH hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin ha j b hAt c hc s W
    hhit hWc
  have hch : CharP (HE.Cl K') p :=
    charP_of_injective_ringHom ((algebraMap K' (HE.Cl K')).comp (algebraMap F K')).injective p
  have hchF : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_ringHom ((algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).injective p
  have hp : p.Prime := Fact.out
  obtain ⟨hbij, hjm, hbk, hgeo⟩ := hAt c hc
  obtain ⟨ta, ph, m, hpro, hinert, hsyl, hth1, hthW, -, -⟩ := hhit
  have h0k : (0 : HE.Cl (RatFunc (ZMod p))) ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    ⟨1, le_rfl, by rw [zero_pow (pow_ne_zero _ hp.ne_zero)]⟩
  have h1k : (1 : HE.Cl (RatFunc (ZMod p))) ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    ⟨1, le_rfl, one_pow _⟩
  have hβ0 : b c ≠ 0 := by
    intro h; apply hbk; rw [h]; exact ⟨1, le_rfl, by rw [zero_pow (pow_ne_zero _ hp.ne_zero)]⟩
  have hta1 : ta ≠ 1 := by rintro rfl; exact hth1 (map_one th)
  have hs : s ≠ ⊤ := ne_top s ta hinert hta1
  have hj0 : j 0 = 0 := by
    have := (hjm 0 h0k 0 h0k).1
    rw [add_zero] at this
    exact left_eq_add.1 this
  have hj1 : j 1 = 1 := by
    have h1 := (hjm 1 h1k 1 h1k).2
    rw [mul_one] at h1
    have hne : j 1 ≠ 0 := by
      rw [← hj0]; exact fun h => one_ne_zero (hbij.injOn h1k h0k h)
    have := mul_left_cancel₀ hne (h1.symm.trans (mul_one (j 1)).symm)
    exact this
  by_contra hv
  obtain ⟨x, hxI, hxP, k, w', hw', hxw⟩ := hR p l hl hpl F K' hK s hs (b c) hβ0 hv
  have htag := geo (p := p) s ta hinert
  have hthc : ∀ y ∈ HE.kSet (K := RatFunc (ZMod p)) p, th ta y = y := (hin.ker ta).2 htag.2
  have hlk : 0 < l ^ k := pow_pos hl.pos k
  have hpk : ¬ p ∣ l ^ k := fun h =>
    hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h))
  have hfix : ∀ y : HE.Cl K', y ^ (l ^ k) = b c → ta y = y := by
    intro y hy
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((HE.ratFuncVariableInClosure (F := ZMod p)) - c) hlk
    have hcmp := (hgeo ta htag).2 (l ^ k) hlk hpk w y hw hy
    have hzc0 : (HE.ratFuncVariableInClosure (F := ZMod p)) - c ≠ 0 := by
      intro h; rw [h, map_zero] at hWc; exact zero_ne_one hWc
    have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow hlk.ne'] at hw; exact hzc0 hw.symm
    have hwv : W.valuation w = 1 :=
      val_one_of_pow W (n := l ^ k) hlk.ne' (by rw [← map_pow, hw, hWc])
    have hwW : w ∈ W := (W.valuation_le_one_iff w).1 (le_of_eq hwv)
    have hζ1 : W.valuation (th ta w / w - 1) < 1 := by
      have h2 := hthW.2 w hwW
      have e : th ta w - w = (th ta w / w - 1) * w := by field_simp
      rwa [e, map_mul, hwv, mul_one] at h2
    have hthz : th ta (HE.ratFuncVariableInClosure (F := ZMod p)) = HE.ratFuncVariableInClosure (F := ZMod p) := (th ta).commutes _
    have hζn : (th ta w / w) ^ (l ^ k) = 1 := by
      rw [div_pow, ← map_pow, hw, map_sub, hthz, hthc c hc, div_self hzc0]
    have hζ : th ta w / w = 1 := by
      rcases Nat.lt_or_ge (l ^ k) 2 with hk1 | hk1
      · have : l ^ k = 1 := by omega
        rw [this, pow_one] at hζn; exact hζn
      have hcop : Nat.Coprime p (l ^ k) :=
        Nat.Coprime.pow_right k ((Nat.coprime_primes hp hl).2 hpl)
      have hM := Nat.ModEq.pow_totient hcop
      have hM' : p ^ Nat.totient (l ^ k) % l ^ k = 1 := by
        rw [hM, Nat.one_mod_eq_one.2 (by omega)]
      have htot : 1 ≤ Nat.totient (l ^ k) := Nat.totient_pos.2 hlk
      have hq := pow_eq_self_of_pow_eq_one_of_mod_eq_one (l ^ k) _ (th ta w / w) hζn hM'
      exact const_eq W ⟨_, htot, hq⟩ h1k hζ1
    rw [hζ, hj1] at hcmp
    have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hlk.ne'] at hy; exact hβ0 hy.symm
    exact ((div_eq_one_iff_eq hy0).1 hcmp.symm)
  have hcl : ∀ y : HE.Cl K', y ^ (l ^ k) = b c →
      ∀ z ∈ closure (Subgroup.zpowers ta : Set (HE.GK K')), z y = y := by
    intro y hy z hz
    have hop := stabilizer_isOpen_of_isIntegral (K := K') (L := HE.Cl K') y
    have hcl' : IsClosed (MulAction.stabilizer (HE.GK K') y : Set (HE.GK K')) :=
      Subgroup.isClosed_of_isOpen _ hop
    have hsub : (Subgroup.zpowers ta : Set (HE.GK K')) ⊆ MulAction.stabilizer (HE.GK K') y := by
      intro z' hz'
      have : Subgroup.zpowers ta ≤ MulAction.stabilizer (HE.GK K') y :=
        (Subgroup.zpowers_le).2 (by rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact hfix y hy)
      exact this hz'
    have := closure_minimal hsub hcl' hz
    rwa [SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
  obtain ⟨g, hgI, hgc⟩ := hsyl x hxI hxP
  have hgg := geo (p := p) s g hgI
  have hgb : g (b c) = b c := (hgeo g hgg).1
  have hgw : (g w') ^ (l ^ k) = b c := by rw [← map_pow, hw', hgb]
  have h3 := hcl (g w') hgw _ hgc
  have hgi : g⁻¹ (g w') = w' := by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hgi] at h3
  exact hxw (g.injective h3)

end G
end PadicSections
