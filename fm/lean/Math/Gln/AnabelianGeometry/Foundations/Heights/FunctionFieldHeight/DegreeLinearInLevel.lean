import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.PolarDegreeExtension
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Divisibility

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω]

def ExistsFamilyOfPolarDegree (F : IntermediateField k Ω) (T : ThetaVarietyData K Ω) (y : T.M) (n : ℕ) (A : T.M) (d : ℤ) : Prop :=
  ∃ (N : ℕ) (ψ : Fin N → T.M → Ω), IsBasePointFreeFamily k T n A ψ ∧ IsPolarDegree F T y ψ d

theorem two_mul_polarDegree_eq (hC0 : C0) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hSp0 : RingHomExtendsToSpecialization) (hPj : PolarDivisorStatement)
    (hDv : Dv) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (F : IntermediateField k Ω) (hF : IsFunField k F) (y : T.M) (hfl : ∀ a ∈ T.fl y, a ∈ F)
    (d0 : ℤ) (h0 : ExistsFamilyOfPolarDegree F T y 2 0 d0) :
    ∀ (n : ℕ) (A : T.M) (d : ℤ), ExistsFamilyOfPolarDegree F T y n A d → 2 * d = n * d0 := by
  set L := k0 K k Ω
  have hu : ∀ n A d d', ExistsFamilyOfPolarDegree F T y n A d → ExistsFamilyOfPolarDegree F T y n A d' → d = d' := by
    rintro n A d d' ⟨N, ψ, hψ, hd⟩ ⟨N', φ, hφ, hd'⟩
    exact isPolarDegree_eq_of_basePointFree hC0 hS0b hSp0 hPj hp hU T hT F hF y hfl hψ hφ hd hd'
  have he : ∀ n A, 2 ≤ n → T.IsFixedOverSubfield L A → ∃ d, ExistsFamilyOfPolarDegree F T y n A d := by
    intro n A hn hA
    obtain ⟨N, ψ, hψ⟩ := exists_basePointFree_family hC0 hS0a hp hU T hT n A hn hA
    obtain ⟨d, hd⟩ := exists_isPolarDegree hC0 hS0a hPj hp hU T hT F hF y hfl hψ
    exact ⟨d, N, ψ, hψ, hd⟩
  have hadd : ∀ n n' A A' d d', ExistsFamilyOfPolarDegree F T y n A d → ExistsFamilyOfPolarDegree F T y n' A' d' →
      ExistsFamilyOfPolarDegree F T y (n + n') (A + A') (d + d') := by
    rintro n n' A A' d d' ⟨N, ψ, hψ, hd⟩ ⟨N', φ, hφ, hd'⟩
    obtain ⟨h1, h2⟩ := isPolarDegree_productFamily hC0 hS0a hPj hp hU T hT F hF y hψ hφ hd hd'
    exact ⟨_, _, h1, h2⟩
  have hsh : ∀ n A d l, ExistsFamilyOfPolarDegree F T y n A d → l ∈ T.Λ → T.IsFixedOverSubfield L l → ExistsFamilyOfPolarDegree F T y n (A + l) d := by
    rintro n A d l ⟨N, ψ, hψ, hd⟩ hl hlF
    obtain ⟨h1, h2⟩ := isPolarDegree_thetaCharacter_mul hC0 hS0c hp hU T hT F y hψ l hl hlF hd
    exact ⟨_, _, h1, h2⟩
  have hQfx : ∀ n A d, ExistsFamilyOfPolarDegree F T y n A d → 2 ≤ n ∧ T.IsFixedOverSubfield L A := by
    rintro n A d ⟨N, ψ, hψ, -⟩; exact ⟨hψ.1, hψ.2.1⟩
  let f : ℕ → T.M → ℤ := fun n A => if hh : ∃ d, ExistsFamilyOfPolarDegree F T y n A d then hh.choose else 0
  have hf : ∀ n A d, ExistsFamilyOfPolarDegree F T y n A d → f n A = d := by
    intro n A d hd
    have hh : ∃ d, ExistsFamilyOfPolarDegree F T y n A d := ⟨d, hd⟩
    simp only [f, dif_pos hh]
    exact hu n A _ _ hh.choose_spec hd
  have hfQ : ∀ n A, 2 ≤ n → T.IsFixedOverSubfield L A → ExistsFamilyOfPolarDegree F T y n A (f n A) := by
    intro n A hn hA
    obtain ⟨d, hd⟩ := he n A hn hA
    rw [hf n A d hd]; exact hd
  have hfadd : ∀ n n' A A', 2 ≤ n → 2 ≤ n' → T.IsFixedOverSubfield L A → T.IsFixedOverSubfield L A' →
      f (n + n') (A + A') = f n A + f n' A' := fun n n' A A' hn hn' hA hA' =>
    hf _ _ _ (hadd _ _ _ _ _ _ (hfQ n A hn hA) (hfQ n' A' hn' hA'))
  have hFx0 : T.IsFixedOverSubfield L 0 := fun σ _ => smul_zero σ
  have hFxadd : ∀ A A', T.IsFixedOverSubfield L A → T.IsFixedOverSubfield L A' → T.IsFixedOverSubfield L (A + A') := fun A A' hA hA' σ hσ => by
    rw [smul_add, hA σ hσ, hA' σ hσ]
  have hfd0 : f 2 0 = d0 := hf 2 0 d0 h0
  set ε : T.M → ℤ := fun A => f 2 A - f 2 0 with hεdef
  have hεadd : ∀ A A', T.IsFixedOverSubfield L A → T.IsFixedOverSubfield L A' → ε (A + A') = ε A + ε A' := by
    intro A A' hA hA'
    have h1 := hfadd 2 2 A A' le_rfl le_rfl hA hA'
    have h2 := hfadd 2 2 (A + A') 0 le_rfl le_rfl (hFxadd A A' hA hA') hFx0
    rw [add_zero] at h2
    simp only [hεdef]
    linarith
  have hε0 : ε 0 = 0 := by simp [hεdef]
  have hεl : ∀ l, l ∈ T.Λ → T.IsFixedOverSubfield L l → ε l = 0 := by
    intro l hl hlF
    have := hf 2 (0 + l) _ (hsh 2 0 _ l (hfQ 2 0 le_rfl hFx0) hl hlF)
    rw [zero_add] at this
    simp [hεdef, this]
  have hFxsmul : ∀ (m : ℕ) B, T.IsFixedOverSubfield L B → T.IsFixedOverSubfield L (m • B) := by
    intro m B hB
    induction m with
    | zero => simpa using hFx0
    | succ m ih => rw [succ_nsmul]; exact hFxadd _ _ ih hB
  have hεsmul : ∀ (m : ℕ) B, T.IsFixedOverSubfield L B → ε (m • B) = m * ε B := by
    intro m B hB
    induction m with
    | zero => simp [hε0]
    | succ m ih => rw [succ_nsmul, hεadd _ _ (hFxsmul m B hB) hB, ih]; push_cast; ring
  have hεz : ∀ A, T.IsFixedOverSubfield L A → ε A = 0 := by
    intro A hA
    set m := p * (ε A).natAbs + 1 with hm
    have hpm : ¬ p ∣ m := by
      intro hd
      have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p _)).1 hd
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    obtain ⟨B, l, hB, hl, hlF, hAe⟩ := exists_galoisFixed_eq_nsmul_add_period hC0 hDv hp hU T hT A hA m hpm
    have h1 : ε A = m * ε B := by
      rw [hAe, hεadd _ _ (hFxsmul m B hB) hlF, hεl l hl hlF, add_zero, hεsmul m B hB]
    have hdvd : (m : ℤ) ∣ ε A := ⟨ε B, h1⟩
    have hlt : (ε A).natAbs < m := by
      have : (ε A).natAbs ≤ p * (ε A).natAbs := Nat.le_mul_of_pos_left _ hp.pos
      omega
    have := Int.natAbs_dvd_natAbs.2 hdvd
    rw [Int.natAbs_natCast] at this
    by_contra hne
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hne) this
    omega
  have hf2n : ∀ n, 1 ≤ n → f (2 * n) 0 = n * f 2 0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · have := hfadd (2 * n) 2 0 0 (by omega) le_rfl hFx0 hFx0
        rw [add_zero, show 2 * n + 2 = 2 * (n + 1) by ring] at this
        rw [this, ih hpos]; push_cast; ring
  have hfn0 : ∀ n, 2 ≤ n → 2 * f n 0 = n * f 2 0 := by
    intro n hn
    have h1 := hfadd n n 0 0 hn hn hFx0 hFx0
    rw [add_zero, ← two_mul, hf2n n (by omega)] at h1
    linarith
  intro n A d hd
  obtain ⟨hn, hA⟩ := hQfx n A d hd
  have h1 := hfadd n 2 A 0 hn le_rfl hA hFx0
  have h2 := hfadd 2 n A 0 le_rfl hn hA hFx0
  rw [add_comm 2 n] at h2
  have h3 := hεz A hA
  simp only [hεdef] at h3
  rw [← hf n A d hd, ← hfd0]
  have := hfn0 n hn
  linarith

end PadicSections.G.ZarhinThetaJacobians
