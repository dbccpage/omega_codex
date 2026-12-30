import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.WeilPairingData

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace PairingDiscreteLogarithmMatrix

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.WeilPairingBilinear₂ PadicSections.G.WeilPairingData

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {l : ℕ} [hl : Fact l.Prime]
  {ζ : ℕ → Ω} {n : Type} [Fintype n] {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T}

theorem zeta_inj (hz : IsCompatibleRootsOfUnity₄ l ζ) (j a b : ℕ) (h : ζ j ^ a = ζ j ^ b) : (l : ℤ) ^ j ∣ (b : ℤ) - a := by
  have hz1 := (hz j).1.pow_eq_one
  have e : ∀ M, ζ j ^ M = ζ j ^ (M % l ^ j) := fun M => by
    conv_lhs => rw [← Nat.mod_add_div M (l ^ j)]
    rw [pow_add, pow_mul, hz1, one_pow, mul_one]
  have hpos : 0 < l ^ j := pow_pos hl.out.pos j
  rw [e a, e b] at h
  have := (hz j).1.pow_inj (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) h
  have hm : a ≡ b [MOD l ^ j] := this
  have := hm.dvd
  exact_mod_cast this

variable (ι ζ) in
def kk (j : ℕ) (i i' : n) : ℕ :=
  if h : ∃ m, ζ j ^ m = T.ee (l ^ j) (TorsionBasisLift₂ (ι := ι) j i) (TorsionBasisLift₂ (ι := ι) j i') then Nat.find h else 0

theorem pow_pairingExponent_eq_weilPairing (hP : WeilPairingHypotheses T ζ ι) (j : ℕ) (i i' : n) :
    ζ j ^ kk ζ ι j i i' = T.ee (l ^ j) (TorsionBasisLift₂ (ι := ι) j i) (TorsionBasisLift₂ (ι := ι) j i') := by
  haveI : NeZero (l ^ j) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  have hex : ∃ m, ζ j ^ m = T.ee (l ^ j) (TorsionBasisLift₂ (ι := ι) j i) (TorsionBasisLift₂ (ι := ι) j i') := by
    obtain ⟨m, -, hm⟩ := (hP.zt j).1.eq_pow_of_pow_eq_one
      (hP.pw j _ _ (Apt_mem hP j i) (Apt_mem hP j i'))
    exact ⟨m, hm⟩
  unfold kk
  rw [dif_pos hex]
  exact Nat.find_spec hex

theorem weilPairing_succ (hP : WeilPairingHypotheses T ζ ι) (j : ℕ) (i i' : n) :
    T.ee (l ^ (j + 1)) (TorsionBasisLift₂ (ι := ι) (j + 1) i) (TorsionBasisLift₂ (ι := ι) (j + 1) i') ^ l =
      T.ee (l ^ j) (TorsionBasisLift₂ (ι := ι) j i) (TorsionBasisLift₂ (ι := ι) j i') := by
  have m1 := Apt_mem hP (j + 1) i
  have m1' := Apt_mem hP (j + 1) i'
  have m0 := Apt_mem hP j i
  have m0' := Apt_mem hP j i'
  have s1 := Apt_succ (ι := ι) j i
  have s1' := Apt_succ (ι := ι) j i'
  have hmn := hP.mn j (TorsionBasisLift₂ (ι := ι) (j + 1) i) (TorsionBasisLift₂ (ι := ι) j i') (by rw [← pow_succ']; exact m1) m0'
  calc T.ee (l ^ (j + 1)) (TorsionBasisLift₂ (ι := ι) (j + 1) i) (TorsionBasisLift₂ (ι := ι) (j + 1) i') ^ l
      = T.ee (l ^ (j + 1)) (TorsionBasisLift₂ (ι := ι) (j + 1) i) (l • TorsionBasisLift₂ (ι := ι) (j + 1) i') :=
        (weilPairing_nsmul_right (hP.bil (j + 1)) m1 m1' l).symm
    _ = T.ee (l ^ (j + 1)) (TorsionBasisLift₂ (ι := ι) (j + 1) i) (TorsionBasisLift₂ (ι := ι) j i') := by
        refine (weilPairing_congr (hP.bil (j + 1)) m1 (WeilPairingBilinear₂.nsmul_mem m1' l) (by simp) ?_).symm
        rw [← neg_sub]; exact T.Λ.neg_mem s1'
    _ = T.ee (l * l ^ j) (TorsionBasisLift₂ (ι := ι) (j + 1) i) (TorsionBasisLift₂ (ι := ι) j i') := by rw [pow_succ']
    _ = T.ee (l ^ j) (l • TorsionBasisLift₂ (ι := ι) (j + 1) i) (TorsionBasisLift₂ (ι := ι) j i') := hmn
    _ = T.ee (l ^ j) (TorsionBasisLift₂ (ι := ι) j i) (TorsionBasisLift₂ (ι := ι) j i') :=
        weilPairing_congr (hP.bil j) m0 m0' s1 (by simp)

theorem pow_dvd_kk_succ_sub_kk (hP : WeilPairingHypotheses T ζ ι) (j : ℕ) (i i' : n) :
    (l : ℤ) ^ j ∣ ((kk ζ ι (j + 1) i i' : ℕ) : ℤ) - (kk ζ ι j i i' : ℕ) := by
  apply zeta_inj hP.zt
  have h1 : ζ j ^ kk ζ ι (j + 1) i i' = ζ j ^ kk ζ ι j i i' := by
    calc ζ j ^ kk ζ ι (j + 1) i i' = (ζ (j + 1) ^ l) ^ kk ζ ι (j + 1) i i' := by rw [(hP.zt j).2]
      _ = (ζ (j + 1) ^ kk ζ ι (j + 1) i i') ^ l := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = T.ee (l ^ (j + 1)) (TorsionBasisLift₂ (ι := ι) (j + 1) i) (TorsionBasisLift₂ (ι := ι) (j + 1) i') ^ l := by
          rw [pow_pairingExponent_eq_weilPairing hP]
      _ = T.ee (l ^ j) (TorsionBasisLift₂ (ι := ι) j i) (TorsionBasisLift₂ (ι := ι) j i') := weilPairing_succ hP j i i'
      _ = ζ j ^ kk ζ ι j i i' := (pow_pairingExponent_eq_weilPairing hP j i i').symm
  exact h1.symm

variable (ι ζ) in
def Psi (i i' : n) : ℤ_[l] :=
  if h : ∃ x : ℤ_[l], ∀ j, x - (((kk ζ ι j i i' : ℕ) : ℤ) : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ j}
  then Classical.choose h else 0

theorem Psi_spec (hP : WeilPairingHypotheses T ζ ι) (j : ℕ) (i i' : n) :
    Psi ζ ι i i' - ((kk ζ ι j i i' : ℕ) : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ j} := by
  have hex := PadicSections.G.PadicSpanTelescoping.padicInt_exists_limit_of_int_compatible (l := l) (fun j => ((kk ζ ι j i i' : ℕ) : ℤ))
    (fun j => pow_dvd_kk_succ_sub_kk hP j i i')
  unfold Psi
  rw [dif_pos hex]
  have := Classical.choose_spec hex j
  simpa using this

end PairingDiscreteLogarithmMatrix
end G
end PadicSections
