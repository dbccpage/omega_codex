import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.WeilPairingBilinear
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.PadicLimits

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace WeilPairingData

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.WeilPairingBilinear₂

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) {l : ℕ} [hl : Fact l.Prime]
  (ζ : ℕ → Ω) {n : Type} [Fintype n] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)

structure WeilPairingHypotheses : Prop where
  ker : ∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1
  ran : ∀ y, y ∈ ι.range ↔ ∃ j : ℕ, l ^ j • y = 0
  zt : IsCompatibleRootsOfUnity₄ l ζ
  bil : ∀ j, Bil T (l ^ j)
  pw : ∀ j A B, A ∈ T.TorsionPreimageSubgroup (l ^ j) → B ∈ T.TorsionPreimageSubgroup (l ^ j) → T.ee (l ^ j) A B ^ (l ^ j) = 1
  pairing_self₂ : ∀ j, ∀ A ∈ T.TorsionPreimageSubgroup (l ^ j), T.ee (l ^ j) A A = 1
  mn : ∀ j A B, A ∈ T.TorsionPreimageSubgroup (l * l ^ j) → B ∈ T.TorsionPreimageSubgroup (l ^ j) → T.ee (l * l ^ j) A B = T.ee (l ^ j) (l • A) B
  nd : ∀ A ∈ T.TorsionPreimageSubgroup (l ^ 1), (∀ B ∈ T.TorsionPreimageSubgroup (l ^ 1), T.ee (l ^ 1) A B = 1) → A ∈ T.Λ

variable {T ζ ι}

theorem zeta_congr (hz : IsCompatibleRootsOfUnity₄ l ζ) (j N N' : ℕ) (h : (N : ZMod (l ^ j)) = N') : ζ j ^ N = ζ j ^ N' := by
  have hz1 := (hz j).1.pow_eq_one
  have e : ∀ M, ζ j ^ M = ζ j ^ (M % l ^ j) := fun M => by
    conv_lhs => rw [← Nat.mod_add_div M (l ^ j)]
    rw [pow_add, pow_mul, hz1, one_pow, mul_one]
  rw [e N, e N', (ZMod.natCast_eq_natCast_iff' _ _ _).1 h]

theorem zeta_appr (hz : IsCompatibleRootsOfUnity₄ l ζ) (j N : ℕ) (z : ℤ_[l]) (h : (N : ℤ_[l]) - z ∈ Ideal.span {(l : ℤ_[l]) ^ j}) :
    ζ j ^ N = ζ j ^ z.appr j := by
  apply zeta_congr hz
  apply PadicInt.zmod_congr_of_sub_mem_span j z
  · rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 h
  · exact PadicInt.appr_spec j z

def vv (j : ℕ) (i : n) : n → ℚ_[l] := ((l : ℚ_[l]) ^ j)⁻¹ • Pi.single i 1

def TorsionBasisLift₂ (j : ℕ) (i : n) : T.M := Classical.choose (QuotientAddGroup.mk_surjective (ι (vv j i)))

theorem Apt_cl (j : ℕ) (i : n) : cl T (TorsionBasisLift₂ (ι := ι) j i) = ι (vv j i) :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective (ι (vv j i)))

theorem mem_torsion_of_norm_pow_mul_le_one (hP : WeilPairingHypotheses T ζ ι) {A : T.M} {w : n → ℚ_[l]} (hA : cl T A = ι w) (j : ℕ)
    (hw : ∀ i, ‖(l : ℚ_[l]) ^ j * w i‖ ≤ 1) : A ∈ T.TorsionPreimageSubgroup (l ^ j) := by
  show l ^ j • A ∈ T.Λ
  rw [← QuotientAddGroup.eq_zero_iff]
  have : ((l ^ j • A : T.M) : ThetaQuotientGroup T) = ι ((l ^ j : ℕ) • w) := by
    rw [map_nsmul, ← hA]; rfl
  rw [this, hP.ker]
  intro i
  simpa [nsmul_eq_mul] using hw i

theorem lvv (j : ℕ) (i : n) (i' : n) : (l : ℚ_[l]) ^ j * vv j i i' = (Pi.single i (1 : ℚ_[l]) : n → ℚ_[l]) i' := by
  have hne : ((l : ℚ_[l]) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
  simp only [vv, Pi.smul_apply, smul_eq_mul]
  rw [mul_inv_cancel_left₀ hne]

theorem Apt_mem (hP : WeilPairingHypotheses T ζ ι) (j : ℕ) (i : n) : TorsionBasisLift₂ (ι := ι) j i ∈ T.TorsionPreimageSubgroup (l ^ j) := by
  refine mem_torsion_of_norm_pow_mul_le_one hP (Apt_cl j i) j fun i' => ?_
  rw [lvv]
  by_cases h : i' = i
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem nsmul_levelVector (j : ℕ) (i : n) : (l : ℕ) • vv (l := l) (j + 1) i = vv j i := by
  have hne : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero
  funext i'
  simp only [vv, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, pow_succ, mul_inv]
  field_simp

theorem Apt_succ (j : ℕ) (i : n) : l • TorsionBasisLift₂ (ι := ι) (j + 1) i - TorsionBasisLift₂ (ι := ι) j i ∈ T.Λ := by
  rw [← QuotientAddGroup.eq_zero_iff]
  have : ((l • TorsionBasisLift₂ (ι := ι) (j + 1) i - TorsionBasisLift₂ (ι := ι) j i : T.M) : ThetaQuotientGroup T) =
      l • cl T (TorsionBasisLift₂ (ι := ι) (j + 1) i) - cl T (TorsionBasisLift₂ (ι := ι) j i) := rfl
  rw [this, Apt_cl, Apt_cl, ← map_nsmul, nsmul_levelVector, sub_self]

end WeilPairingData
end G
end PadicSections
