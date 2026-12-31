import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.WitnessReduction

noncomputable section

namespace PadicSections
namespace G

theorem pow_pow_totient_eq_self_of_coprime (p M : ℕ) (hM : 1 ≤ M) (hc : Nat.Coprime p M) {R : Type} [Monoid R] (x : R)
    (hx : x ^ M = 1) : 1 ≤ Nat.totient M ∧ x ^ (p ^ Nat.totient M) = x := by
  refine ⟨Nat.totient_pos.2 (by omega), ?_⟩
  have h1 := Nat.ModEq.pow_totient hc
  rw [← Nat.div_add_mod (p ^ Nat.totient M) M, pow_add, pow_mul, hx, one_pow, one_mul]
  rw [show p ^ Nat.totient M % M = 1 % M from h1]
  rcases Nat.lt_or_ge 1 M with h | h
  · rw [Nat.mod_eq_of_lt h, pow_one]
  · have hM1 : M = 1 := by omega
    subst hM1
    simp only [pow_one] at hx
    simp [hx]

theorem mem_adjRoots_fixing_iff {K : Type} [Field K] (l b : ℕ) (g : HE.GK K) :
    g ∈ (HE.adjRoots (K := K) l b).fixingSubgroup ↔ ∀ y : HE.Cl K, y ^ (l ^ b) = 1 → g y = y := by
  refine ⟨fun hg y hy => ?_, mem_adjRoots_fixing_of_fixes_roots l b g⟩
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg y
    (IntermediateField.subset_adjoin _ _ hy)

theorem GLa_normal {K : Type} [Field K] (l : ℕ) (D : HE.Datum K) (hOm : HE.OmAx l D)
    (m b : ℕ) : (HE.GLa l D m b).Normal := by
  unfold HE.GLa
  rw [IntermediateField.fixingSubgroup_sup]
  have h1 : (D.Km m).fixingSubgroup.Normal := by
    have : Normal K (D.Km m) := (hOm.2.2.2.2.2.2.2.1 m).2.to_normal
    rw [← IntermediateField.restrictNormalHom_ker]
    exact MonoidHom.normal_ker _
  have h2 : (HE.adjRoots (K := K) l b).fixingSubgroup.Normal := by
    constructor
    intro g hg s
    rw [mem_adjRoots_fixing_iff] at hg ⊢
    intro y hy
    have hy' : (s⁻¹ y) ^ (l ^ b) = 1 := by rw [← map_pow, hy, map_one]
    simp only [AlgEquiv.mul_apply]
    rw [hg _ hy']
    exact AlgEquiv.apply_symm_apply s y
  exact Subgroup.normal_inf_normal _ _

theorem coprime_Qb_sub_one {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K) (hp : p.Prime) (hl : l.Prime)
    (hpl : p ≠ l) [CharP D.Om p] (b : ℕ) (hb : 1 ≤ b) (hOm : HE.OmAx l D) :
    Nat.Coprime p (HE.Qb l D b - 1) := by
  have hpQ : p ∣ HE.Qb l D b := by
    have := finite_rootsField_of_one_le p l D hp hl hpl _ hb
    have : Fintype (HE.rootsField D.Om l b) := Fintype.ofFinite _
    have h0 := FiniteField.cast_card_eq_zero (K := HE.rootsField D.Om l b)
    have h1 : ((Fintype.card (HE.rootsField D.Om l b) : ℕ) : D.Om) = 0 := by
      have h2 := congrArg (HE.rootsField D.Om l b).subtype h0
      rw [map_natCast, map_zero] at h2
      exact h2
    unfold HE.Qb
    rw [Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff D.Om p _).1 h1
  have hQPositive := (prime_pow_dvd_Qb_sub_one p l D hp hl hpl hOm b hb).1
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have h1 := Nat.dvd_sub hpQ hd
  rw [Nat.sub_sub_self (by omega)] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

theorem kummerCharacterOnCommutator_holds : KummerCharacterOnCommutator := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m m' b hmm hb h hh w hw hw0 ζ hζ hhw γ hγ v hv
  have hClp : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have hOmp : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  have hOm : HE.OmAx l D := hR.2.1
  have hio := hKo.1
  have hζl : ζ ^ l = 1 := hζ.pow_eq_one
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hl.ne_zero
  have hz1 : ζ ∈ HE.algebraicConstants p D := by
    simpa using (root_of_unity_pow_mem_algebraicConstants p l D hp hl hpl io hio ζ hζl 1).1
  have hiol : io ζ ^ l = 1 := by
    rw [← (root_of_unity_pow_mem_algebraicConstants p l D hp hl hpl io hio ζ hζl l).2, hζl, hio.2.2.1]
  have hhy : ∀ y ∈ HE.kSet (K := K) p, h y = y := hh.2
  have hhinv : ∀ y ∈ HE.kSet (K := K) p, h⁻¹ y = y := fun y hy => by
    conv_lhs => rw [← hhy y hy]
    exact AlgEquiv.symm_apply_apply h y
  have hhζ : h • ζ = ζ := by
    obtain ⟨N, hN, hNe⟩ := hz1
    have hk' : h • ζ ∈ HE.algebraicConstants p D := ⟨N, hN, by rw [← smul_pow', hNe]⟩
    apply hio.1 hk' ⟨N, hN, hNe⟩
    rw [hio.2.2.2.2 h ζ ⟨N, hN, hNe⟩]
    exact hhy _ (hio.2.1 ⟨N, hN, hNe⟩)
  have hhiζ : h⁻¹ • ζ = ζ := by
    conv_lhs => rw [← hhζ]
    exact inv_smul_smul h ζ
  have hsw : h⁻¹ • w = ζ⁻¹ * w := by
    have h1 : w = h⁻¹ • (ζ * w) := by rw [← hhw]; exact (inv_smul_smul h w).symm
    rw [smul_mul', hhiζ] at h1
    calc h⁻¹ • w = ζ⁻¹ * (ζ * (h⁻¹ • w)) := by rw [← mul_assoc, inv_mul_cancel₀ hζ0, one_mul]
      _ = ζ⁻¹ * w := by rw [← h1]
  have hζF : ζ ∈ HE.rootsField D.Om l b := Subfield.subset_closure (show ζ ^ (l ^ b) = 1 by
    rw [show l ^ b = l * l ^ (b - 1) by rw [← pow_succ']; congr 1; omega, pow_mul, hζl, one_pow])
  have hζL : ζ ∈ HE.LevelCompositumField l D m' b := (le_sup_right : HE.rootsField D.Om l b ≤ HE.LevelCompositumField l D m' b) hζF
  have hζiL : ζ⁻¹ ∈ HE.LevelCompositumField l D m' b := Subfield.inv_mem _ hζL
  have hwL : w ∈ HE.LevelCompositumField l D m' b := (le_sup_left : D.Omm m' ≤ HE.LevelCompositumField l D m' b) hw
  have hGn := GLa_normal l D hOm m' b
  have hg' : h⁻¹ * γ * h ∈ HE.GLa l D m' b := by
    have := hGn.conj_mem γ hγ h⁻¹
    rwa [inv_inv] at this
  have hγi : γ⁻¹ ∈ HE.GLa l D m' b := Subgroup.inv_mem _ hγ
  have hChw := hKo.2.1 m' b hb w hwL hw0
  obtain ⟨hQPositive, -⟩ := prime_pow_dvd_Qb_sub_one p l D hp hl hpl hOm b hb
  have hQcop := coprime_Qb_sub_one p l D hp hl hpl b hb hOm
  have hne : ∀ g ∈ HE.GLa l D m' b, ch m' b w g ≠ 0 := by
    intro g hg h0
    have := hChw.2.2.1 g hg
    rw [h0, zero_pow hQPositive.ne'] at this
    exact zero_ne_one this
  have hw1 : ch m' b w 1 = 1 := by
    have h1 := hChw.1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [mul_one] at h1
    have h2 := hne 1 (Subgroup.one_mem _)
    exact (mul_right_eq_self₀.1 h1.symm).resolve_right h2
  have hinvγ : ch m' b w γ⁻¹ = (ch m' b w γ)⁻¹ := by
    have h1 := hChw.1 γ hγ γ⁻¹ hγi
    rw [mul_inv_cancel, hw1] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm
  have hvk : v ∈ HE.kSet (K := K) p := by
    have hvM : v ^ (l * (HE.Qb l D b - 1)) = 1 := by rw [mul_comm, pow_mul, hv, hiol]
    have hc : Nat.Coprime p (l * (HE.Qb l D b - 1)) :=
      Nat.Coprime.mul_right ((Nat.coprime_primes hp hl).2 hpl) hQcop
    obtain ⟨h1, h2⟩ := pow_pow_totient_eq_self_of_coprime p _ (Nat.mul_pos hl.pos hQPositive) hc v hvM
    exact ⟨_, h1, h2⟩
  have hγv : γ v ∈ HE.kSet (K := K) p := apply_mem_kSet p γ v hvk
  have hg'v : (h⁻¹ * γ * h) v = γ v := by
    simp only [AlgEquiv.mul_apply]
    rw [hhy v hvk, hhinv _ hγv]
  have E3 := hKo.2.2.2.2.2 m' b hb ζ hζL hz1 hζ0 _ hg' v hv
  rw [hg'v] at E3
  have hC1 := hKo.2.2.2.2.2 m' b hb 1 (Subfield.one_mem _) ⟨1, le_rfl, one_pow _⟩ one_ne_zero _ hg'
    1 (by rw [one_pow, hio.2.2.1])
  rw [map_one, div_one] at hC1
  have E2 := hKo.2.2.1 m' b hb ζ⁻¹ hζiL ζ hζL (inv_ne_zero hζ0) hζ0 _ hg'
  rw [inv_mul_cancel₀ hζ0, hC1] at E2
  have E1 := hKo.2.2.1 m' b hb ζ⁻¹ hζiL w hwL (inv_ne_zero hζ0) hw0 _ hg'
  have Eq := hKo.2.2.2.1 m' b hb w hwL hw0 h⁻¹ γ hγ
  rw [inv_inv, hsw, E1] at Eq
  have hcwγ : ch m' b w γ ∈ HE.kSet (K := K) p := by
    obtain ⟨h1, h2⟩ := pow_pow_totient_eq_self_of_coprime p _ hQPositive hQcop _ (hChw.2.2.1 γ hγ)
    exact ⟨_, h1, h2⟩
  rw [hhinv _ hcwγ] at Eq
  rw [hChw.1 _ hg' _ hγi, hinvγ, ← Eq, mul_inv, ← mul_assoc,
    mul_comm (ch m' b w (h⁻¹ * γ * h)) (ch m' b ζ⁻¹ (h⁻¹ * γ * h))⁻¹, mul_assoc,
    mul_inv_cancel₀ (hne _ hg'), mul_one, ← eq_inv_of_mul_eq_one_right E2.symm]
  exact E3

end G
end PadicSections
