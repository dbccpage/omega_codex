import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.ProfiniteIntegerResidues

namespace PadicSections
namespace G

theorem kummerCharOnCyclotomicSubgroup_of_approximation (hA : FixedFieldApproximation) : KummerCharOnCyclotomicSubgroup := by
  intro p _ N hN W hI hS
  obtain ⟨r₁, hr₁⟩ := hA p N hN W hI hS
  refine ⟨max r₁ p, fun r hr hrl => ?_⟩
  have hr1 : r₁ < r := lt_of_le_of_lt (le_max_left _ _) hrl
  have hrp : p < r := lt_of_le_of_lt (le_max_right _ _) hrl
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Fact r.Prime := ⟨hr⟩
  have hpP : p.Prime := Fact.out
  have : CharP (HE.RatFuncZModClosure p) p := HE.charP_algClosure_of_algebra (K := RatFunc (ZMod p)) (ka := ZMod p) p
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hpP hr).2 (by omega)
  have hne : (r : HE.RatFuncZModClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (HE.RatFuncZModClosure p) p]
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hpP hr).1 hd
    omega
  have : NeZero (r : HE.RatFuncZModClosure p) := ⟨hne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.RatFuncZModClosure p) r
  have hZn := RootsOfUnityStabilizer.stab_normal (E := RatFunc (ZMod p)) hζ
  have hZo := RootsOfUnityStabilizer.stab_open (E := RatFunc (ZMod p)) ζ
  obtain ⟨hZi0, hZi⟩ := RootsOfUnityStabilizer.stab_index (E := RatFunc (ZMod p)) hr hζ
  set Z := MulAction.stabilizer (HE.RatFuncZModGaloisGroup p) ζ with hZd
  set N₁ := Z ⊓ N with hN₁d
  have hN₁ : IsOpenNormalSubgroup N₁ := OpenNormalIntersection.openNormal_inf ⟨hZo, hZn⟩ hN
  have hle : N₁ ≤ N := inf_le_right
  have hrel : N₁.relIndex N = Z.relIndex N := Subgroup.inf_relIndex_right Z N
  have hdvd : Z.relIndex N ∣ Z.index := Subgroup.relIndex_dvd_index_of_normal Z N
  have hrpos : 0 < N₁.relIndex N := by rw [hrel]; exact Nat.pos_of_dvd_of_pos hdvd hZi0
  have hrlt : N₁.relIndex N < r := by
    rw [hrel]; exact lt_of_le_of_lt (Nat.le_of_dvd hZi0 hdvd) hZi
  have hroots : ∀ σ ∈ N₁, ∀ z : HE.RatFuncZModClosure p, z ^ r = 1 → σ z = z := by
    intro σ hσ z hz
    have h1 := (Subgroup.mem_inf.1 hσ).1
    rw [hZd, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at h1
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [← hi, map_pow, h1]
  have hrk : ∀ z : HE.RatFuncZModClosure p, z ^ r = 1 → z ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    fun z hz => RootsOfUnityConstants.root_kSet p hr.pos hcop hz
  obtain ⟨c₀, f, hc₀k, hc₀0, hc₀r, hfN, hfW, hf1⟩ := hr₁ r hr hr1 N₁ hN₁ hle hrlt hroots
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, zero_sub, Valuation.map_neg, HE.valuation_of_mem_kSet p W hc₀k hc₀0] at hfW
    exact lt_irrefl _ hfW
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq f hr.pos
  have hα0 : α ≠ 0 := by
    rintro rfl; rw [zero_pow hr.ne_zero] at hα; exact hf0 hα.symm
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq c₀ hr.pos
  have hβ₀0 : β₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hr.ne_zero] at hβ₀; exact hc₀0 hβ₀.symm
  obtain ⟨m, hm1, hc₀m⟩ := hc₀k
  have hpm : 1 ≤ p ^ m := Nat.one_le_pow _ _ hpP.pos
  have hc₀1 : c₀ ^ (p ^ m - 1) = 1 := by
    have : c₀ ^ (p ^ m - 1) * c₀ = 1 * c₀ := by
      rw [← pow_succ, Nat.sub_add_cancel hpm, hc₀m, one_mul]
    exact mul_right_cancel₀ hc₀0 this
  set L := r * (p ^ m - 1) with hLd
  have hβL : β₀ ^ L = 1 := by rw [hLd, pow_mul, hβ₀, hc₀1]
  have hcL : Nat.Coprime p L := Nat.Coprime.mul_right hcop (RootsOfUnityFrobeniusFixed.coprime_sub p m hpP.one_lt hm1)
  have hL0 : 0 < L := by
    have : 1 < p ^ m := Nat.one_lt_pow (by omega) hpP.one_lt
    exact Nat.mul_pos hr.pos (by omega)
  set Nβ : ℕ+ := ⟨L.totient * r, Nat.mul_pos (Nat.totient_pos.2 hL0) hr.pos⟩ with hNβd
  have hβN : β₀ ^ (p ^ (Nβ : ℕ)) = β₀ := RootsOfUnityFrobeniusFixed.root_fix hβL hcL r
  refine ⟨N₁, hN₁, hle, hrpos, hrlt, fun σ => KummerCharacterOfRadical.kummerExponent₂ hζ α σ,
    fun a => KummerFromApproximation.kummerLogOfDegree p r ζ β₀ Nβ a, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy
    exact KummerCharacterOfRadical.kummerChar_mul hζ hα0 (hroots x hx) (by rw [hα]; exact hfN x hx)
      (by rw [hα]; exact hfN y hy)
  · have e : {x | x ∈ N₁ ∧ KummerCharacterOfRadical.kummerExponent₂ hζ α x = 0} =
        (N₁ : Set (HE.RatFuncZModGaloisGroup p)) ∩ (MulAction.stabilizer (HE.RatFuncZModGaloisGroup p) α : Set (HE.RatFuncZModGaloisGroup p)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
        MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      constructor
      · rintro ⟨hx, h0⟩
        exact ⟨hx, (KummerCharacterOfRadical.kummerChar_eq_zero_iff hζ hα0 (by rw [hα]; exact hfN x hx)).1 h0⟩
      · rintro ⟨hx, h0⟩
        exact ⟨hx, (KummerCharacterOfRadical.kummerChar_eq_zero_iff hζ hα0 (by rw [hα]; exact hfN x hx)).2 h0⟩
    rw [e]
    exact hN₁.1.inter (RootsOfUnityStabilizer.stab_open (E := RatFunc (ZMod p)) α)
  · intro a har
    show KummerFromApproximation.kummerLogOfDegree p r ζ β₀ Nβ a ≠ 0
    unfold KummerFromApproximation.kummerLogOfDegree
    split_ifs with hx
    · intro h0
      have hs : ζ ^ hx.choose.val = β₀ ^ (p ^ (a.1 Nβ).val - 1) := hx.choose_spec
      rw [h0, ZMod.val_zero, pow_zero] at hs
      have hpA : 1 ≤ p ^ (a.1 Nβ).val := Nat.one_le_pow _ _ hpP.pos
      have hfix : β₀ ^ (p ^ (a.1 Nβ).val) = β₀ := by
        rw [← Nat.sub_add_cancel hpA, pow_succ, ← hs, one_mul]
      have hdiv := hc₀r β₀ _ hβ₀ hfix
      apply har
      exact (ProfiniteIntResidues.profiniteInteger_residue_of_dvd a ⟨r, hr.pos⟩ Nβ (dvd_mul_left r _)).trans
        ((ZMod.natCast_eq_zero_iff _ r).2 hdiv)
    · exact one_ne_zero
  · intro h y hy hyK
    have hyα : y α = ζ ^ (KummerCharacterOfRadical.kummerExponent₂ hζ α y).val * α :=
      KummerCharacterOfRadical.apply_eq_pow_kummerChar_mul hζ hα0 (KummerCharacterOfRadical.ratio_pow hα0 (by rw [hα]; exact hfN y hy))
    have hζk : ζ ^ (KummerCharacterOfRadical.kummerExponent₂ hζ α y).val ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
      hrk _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
    constructor
    · intro hnot
      have hv := hf1 h hnot
      have hv' : (HE.act h W).valuation (α ^ r - 1 ^ r) < 1 := by rw [one_pow, hα]; exact hv
      obtain ⟨z, hzr, hz⟩ := ClosureValuationMaximalIdeal.exists_close _ hr.pos hζ α 1 hv'
      rw [mul_one] at hz
      have hzk := hrk z hzr
      have hs := RootsOfUnityConstants.step p hyK hz hyα (hroots y hy z hzr) hζk hzk hzk
      have hz0 : z ≠ 0 := by
        rintro rfl; rw [zero_pow hr.ne_zero] at hzr; exact zero_ne_one hzr
      have h1 : ζ ^ (KummerCharacterOfRadical.kummerExponent₂ hζ α y).val = ζ ^ 0 := by
        rw [pow_zero]
        exact mul_right_cancel₀ hz0 (hs.trans (one_mul z).symm)
      exact ZMod.val_injective _ ((hζ.pow_inj (ZMod.val_lt _) hr.pos h1).trans ZMod.val_zero.symm)
    · intro hh a ha
      have hfh : (HE.act h W).valuation (f - h c₀) < 1 := by
        rw [ClosureValuationMaximalIdeal.act_lt, map_sub, hfN _ (N₁.inv_mem hh), ← AlgEquiv.mul_apply, inv_mul_cancel,
          AlgEquiv.one_apply]
        exact hfW
      set β := h β₀ with hβd
      have hβr : β ^ r = h c₀ := by rw [hβd, ← map_pow, hβ₀]
      have hv' : (HE.act h W).valuation (α ^ r - β ^ r) < 1 := by rw [hα, hβr]; exact hfh
      obtain ⟨z, hzr, hz⟩ := ClosureValuationMaximalIdeal.exists_close _ hr.pos hζ α β hv'
      have hzk := hrk z hzr
      have hβNh : β ^ (p ^ (Nβ : ℕ)) = β := by rw [hβd, ← map_pow, hβN]
      have hβk : β ∈ HE.kSet (K := RatFunc (ZMod p)) p := ⟨Nβ, Nβ.pos, hβNh⟩
      have hyβ : y β = β ^ (p ^ (a.1 Nβ).val) := ha Nβ β hβk hβNh
      have hyw : y (z * β) = z * β ^ (p ^ (a.1 Nβ).val) := by
        rw [map_mul, hroots y hy z hzr, hyβ]
      have hs := RootsOfUnityConstants.step p hyK hz hyα hyw hζk (HE.constants_closed_add_mul p hzk hβk).2.1
        (HE.constants_closed_add_mul p hzk (HE.pow_of_mem_kSet p hβk _)).2.1
      have hz0 : z ≠ 0 := by
        rintro rfl; rw [zero_pow hr.ne_zero] at hzr; exact zero_ne_one hzr
      have hβ0 : β ≠ 0 := by
        rw [hβd]; exact fun h0 => hβ₀0 ((map_eq_zero h).1 h0)
      have hs2 : ζ ^ (KummerCharacterOfRadical.kummerExponent₂ hζ α y).val * β = β ^ (p ^ (a.1 Nβ).val) := by
        apply mul_left_cancel₀ hz0
        rw [← hs]; ring
      have hpA : 1 ≤ p ^ (a.1 Nβ).val := Nat.one_le_pow _ _ hpP.pos
      have hs3 : ζ ^ (KummerCharacterOfRadical.kummerExponent₂ hζ α y).val = β ^ (p ^ (a.1 Nβ).val - 1) := by
        apply mul_right_cancel₀ hβ0
        rw [hs2, ← pow_succ, Nat.sub_add_cancel hpA]
      have hs4 : ζ ^ (KummerCharacterOfRadical.kummerExponent₂ hζ α y).val = β₀ ^ (p ^ (a.1 Nβ).val - 1) := by
        have := congrArg (⇑(h⁻¹ : HE.RatFuncZModGaloisGroup p)) hs3
        rw [hroots _ (N₁.inv_mem hh) _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
          one_pow]), hβd, ← map_pow, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
          at this
        exact this
      exact (KummerFromApproximation.kummerLogOfDegree_eq hζ β₀ Nβ a _ hs4).symm

end G
end PadicSections
