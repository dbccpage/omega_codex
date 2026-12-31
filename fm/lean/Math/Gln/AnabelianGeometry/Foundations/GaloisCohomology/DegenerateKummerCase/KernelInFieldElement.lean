import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.KernelStatements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.TorsionFreeRoots
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.CommutatorValue
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main02
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G

theorem kummerKerClosedInFieldElement_holds : KummerKerClosedInFieldElement := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m g hg
  have hClp : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have hOmp : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  have hOm : HE.OmAx l D := hR.2.1
  have hio := hKo.1
  have L : ∀ b, ∀ x ∈ D.Omm m, x ∈ HE.LevelCompositumField l D m b :=
    fun b x hx => (le_sup_left : D.Omm m ≤ HE.LevelCompositumField l D m b) hx
  have hG := fun b (hb : 1 ≤ b) => mem_levelGroup_of_mem_barPart (D := D) p l hp hl hpl m b hb g hg
  have hcore := fun b hb x hx hx0 =>
    kummerKerIffCharacterPow_holds p l hp hl hpl ka K hK D hR io ch hKo m b hb x hx hx0 g hg
  have hQ := fun b (hb : 1 ≤ b) => (prime_pow_dvd_Qb_sub_one p l D hp hl hpl hOm b hb).1
  have hone : ∀ b, 1 ≤ b → ch m b 1 g = 1 := by
    intro b hb
    have := hKo.2.2.2.2.2 m b hb 1 (HE.LevelCompositumField l D m b).one_mem ⟨1, le_rfl, one_pow _⟩ one_ne_zero g
      (hG b hb) 1 (by rw [one_pow, hio.2.2.1])
    rw [map_one, div_one] at this
    exact this
  have hmul : ∀ b, 1 ≤ b → ∀ x ∈ D.Omm m, ∀ y ∈ D.Omm m, x ≠ 0 → y ≠ 0 →
      ch m b (x * y) g = ch m b x g * ch m b y g := fun b hb x hx y hy hx0 hy0 =>
    hKo.2.2.1 m b hb x (L b x hx) y (L b y hy) hx0 hy0 g (hG b hb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy hx0 hy0 hkx hky
    rw [kummerKerAtLevel_iff] at hkx hky ⊢
    intro b hb
    rw [hcore b hb _ ((D.Omm m).mul_mem hx hy) (mul_ne_zero hx0 hy0), hmul b hb x hx y hy hx0 hy0,
      mul_pow, (hcore b hb x hx hx0).1 (hkx b hb), (hcore b hb y hy hy0).1 (hky b hb), one_mul]
  · intro x hx hx0 hkx
    rw [kummerKerAtLevel_iff] at hkx ⊢
    intro b hb
    rw [hcore b hb _ ((D.Omm m).inv_mem hx) (inv_ne_zero hx0)]
    have h1 := hmul b hb x⁻¹ ((D.Omm m).inv_mem hx) x hx (inv_ne_zero hx0) hx0
    rw [inv_mul_cancel₀ hx0, hone b hb] at h1
    have h2 := congrArg (· ^ ((HE.Qb l D b - 1) / l ^ padicValNat l (HE.Qb l D b - 1))) h1
    simp only [one_pow, mul_pow] at h2
    rw [(hcore b hb x hx hx0).1 (hkx b hb), mul_one] at h2
    exact h2.symm
  · intro x hx hx0 N hN hkx
    rw [kummerKerAtLevel_iff] at hkx ⊢
    have hpw : ∀ b, 1 ≤ b → ∀ k, ch m b (x ^ k) g = ch m b x g ^ k := by
      intro b hb k
      induction k with
      | zero => rw [pow_zero, pow_zero, hone b hb]
      | succ k ih =>
        rw [pow_succ, hmul b hb _ ((D.Omm m).pow_mem hx k) x hx (pow_ne_zero _ hx0) hx0, ih,
          pow_succ]
    have hr := primeToPart_pow_eq_one_of_pow_compatible l hl (fun b => HE.Qb l D b) (fun b => ch m b x g)
      (fun b hb => prime_pow_dvd_Qb_sub_one p l D hp hl hpl hOm b hb)
      (fun b b' hb hbb => Qb_sub_one_dvd_of_le p l D hp hl hpl b b' hb hbb)
      (fun b hb => (hKo.2.1 m b hb x (L b x hx) hx0).2.2.1 g (hG b hb))
      (fun b b' hb hbb => hKo.2.2.2.2.1 m b m b' hb le_rfl hbb x (L b x hx) hx0 g
        (hG b' (le_trans hb hbb))) N hN
      (fun b hb => by
        have := (hcore b hb _ ((D.Omm m).pow_mem hx N) (pow_ne_zero _ hx0)).1 (hkx b hb)
        rw [hpw b hb N] at this
        exact this)
    intro b hb
    exact (hcore b hb x hx hx0).2 (hr b hb)
  · intro c hc hck hc0
    rw [kummerKerAtLevel_iff]
    intro b hb
    rw [hcore b hb c hc hc0]
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (io c) (hQ b hb)
    have hE := hKo.2.2.2.2.2 m b hb c (L b c hc) hck hc0 g (hG b hb) w hw
    obtain ⟨n, hn, hcn⟩ := hio.2.1 hck
    have h00 : (0 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
    have hio0 : io 0 = 0 := by
      have := (hio.2.2.2.1 0 h00 0 h00).1
      rw [add_zero] at this
      exact (add_eq_left.1 this.symm)
    have hic0 : io c ≠ 0 := fun h0 => hc0 (hio.1 hck h00 (by rw [h0, hio0]))
    have hicp : io c ^ (p ^ n - 1) = 1 := by
      have h1 : io c ^ (p ^ n - 1) * io c = 1 * io c := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), one_mul]; exact hcn
      exact mul_right_cancel₀ hic0 h1
    have hwM : w ^ ((HE.Qb l D b - 1) * (p ^ n - 1)) = 1 := by rw [pow_mul, hw, hicp]
    have hcop1 : Nat.Coprime p (p ^ n - 1) := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      have h1 := Nat.dvd_sub (dvd_pow_self p (by omega : n ≠ 0)) hd
      rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.pos)] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
    have hpn : 1 ≤ p ^ n - 1 := by
      have := Nat.pow_le_pow_right hp.pos hn
      have := hp.two_le
      rw [pow_one] at *
      omega
    obtain ⟨h1, h2⟩ := pow_pow_totient_eq_self_of_coprime p _ (Nat.mul_pos (hQ b hb) hpn)
      (Nat.Coprime.mul_right (coprime_Qb_sub_one p l D hp hl hpl b hb hOm) hcop1) w hwM
    have hgw : g w = w := hg.2 w ⟨_, h1, h2⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_pow (Nat.mul_pos (hQ b hb) hpn).ne'] at hwM
      exact zero_ne_one hwM
    rw [hE, hgw, div_self hw0, one_pow]

end G
end PadicSections
