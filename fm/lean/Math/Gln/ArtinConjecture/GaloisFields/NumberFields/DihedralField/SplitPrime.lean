import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.SignMinusOne

set_option autoImplicit false
open scoped NumberField Pointwise
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_i6lin

variable {d1 : I1} {p : ℕ} [Fact p.Prime]

lemma ω_conj (d2 : I2 d1) (τ g : AbsGaloisRat) : d2.ω (τ⁻¹ * g * τ) = d2.ω g := by
  rw [ArtinGaloisProofs.DihedralFieldConstruction.ω_mul, ArtinGaloisProofs.DihedralFieldConstruction.ω_mul]
  calc d2.ω τ⁻¹ * d2.ω g * d2.ω τ = d2.ω g * (d2.ω τ⁻¹ * d2.ω τ) := by ring
    _ = d2.ω g := by rw [← ArtinGaloisProofs.DihedralFieldConstruction.ω_mul, inv_mul_cancel, ArtinGaloisProofs.DihedralCocycleKernel.omega_one, mul_one]

lemma vanish_conj (d2 : I2 d1) {c : AbsGaloisRat → ZMod p}
    (hc : ∀ a ∈ Gal d2.kp, ∀ b ∈ Gal d2.kp, c (a * b) = c a + (d2.ω a : ZMod p) * c b)
    {τ : AbsGaloisRat} (hτ : τ ∈ Gal d2.kp) {P' : Ideal Zb}
    (h0 : ∀ a ∈ DecompositionGroupAt P' ⊓ Gal d2.kp, d2.ω a = 1 → c a = 0) :
    ∀ g ∈ DecompositionGroupAt (τ • P') ⊓ Gal d2.kp, d2.ω g = 1 → c g = 0 := by
  intro g hg hg1
  have hh : τ⁻¹ * g * τ ∈ DecompositionGroupAt P' ⊓ Gal d2.kp :=
    ⟨(ArtinGaloisProofs.b1_b21.dec_conj g).1 hg.1, (Gal d2.kp).mul_mem ((Gal d2.kp).mul_mem ((Gal d2.kp).inv_mem hτ) hg.2) hτ⟩
  have hh1 : d2.ω (τ⁻¹ * g * τ) = 1 := by rw [ω_conj]; exact hg1
  have e := ArtinGaloisProofs.DihedralFieldConstruction.cocycle_conj₅ (Gal d2.kp) d2.ω c (fun a _ b _ => ArtinGaloisProofs.DihedralFieldConstruction.ω_mul d2 a b)
    (fun a _ => ArtinGaloisProofs.DihedralFieldConstruction.ω_val d2 a) hc hτ hh.2 hh1
  rw [h0 _ hh hh1, mul_zero] at e
  have : τ * (τ⁻¹ * g * τ) * τ⁻¹ = g := by group
  rw [this] at e; exact e

lemma onto_of (d2 : I2 d1) {c : AbsGaloisRat → ZMod p}
    (hc : ∀ a ∈ Gal d2.kp, ∀ b ∈ Gal d2.kp, c (a * b) = c a + (d2.ω a : ZMod p) * c b)
    {g0 : AbsGaloisRat} (hg0 : g0 ∈ Gal d2.kp) (hg01 : d2.ω g0 = 1) (hc0 : c g0 ≠ 0) :
    ∀ (a : ZMod p) (e : ℤ), (e = 1 ∨ e = -1) → ∃ g ∈ Gal d2.kp, c g = a ∧ d2.ω g = e := by
  have hfix : g0 ∈ Gal (sqrtF (d2.l1 : ℚ)) :=
    ArtinGaloisProofs.DihedralFieldConstruction.mem_Gal_sqrt.2 (ArtinGaloisProofs.DihedralFieldConstruction.quad_eq_one.1 hg01)
  have hpow : ∀ n : ℕ, c (g0 ^ n) = n * c g0 := ArtinGaloisProofs.DihedralCocycleKernel.dihedralCocycle_pow hc hg0 hfix
  have hω : ∀ n : ℕ, d2.ω (g0 ^ n) = 1 := fun n => ArtinGaloisProofs.DihedralCocycleKernel.omega_fix (pow_mem hfix n)
  obtain ⟨s, hs, hs1⟩ := exists_neg d2
  intro a e he
  rcases he with rfl | rfl
  · refine ⟨g0 ^ (a * (c g0)⁻¹).val, pow_mem hg0 _, ?_, hω _⟩
    rw [hpow, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  · refine ⟨g0 ^ ((a - c s) * (c g0)⁻¹).val * s, mul_mem (pow_mem hg0 _) hs, ?_, ?_⟩
    · rw [hc _ (pow_mem hg0 _) s hs, hω, hpow, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc0]
      push_cast; ring
    · rw [ArtinGaloisProofs.DihedralFieldConstruction.ω_mul, hω, hs1]; ring

lemma exists_prime_split_dvd_sub_one (hC : CharactersWithLocalConditions.Chebotarev) (N : Fld) [FiniteDimensional ℚ N]
    (hμ : cyc p ≤ N) (B : Finset ℕ) (hB : ∀ l ∈ B, l.Prime) :
    ∃ (l6 : ℕ) (Q : Ideal Zb), l6.Prime ∧ l6 ∉ B ∧ l6 ≠ p ∧ Q.IsMaximal ∧ (l6 : Zb) ∈ Q ∧
      UnrIn N l6 ∧ SplitIn N l6 ∧ (∀ P, Over l6 P → DecompositionGroupAt P ≤ Gal N) ∧ p ∣ l6 - 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨N', hfd, hle, hn⟩ := CharactersWithLocalConditions.exists_normal N
  obtain ⟨n, hn0, hun⟩ := ArtinGaloisProofs.b1_b21.unr_of N'
  have hB' : ∀ l ∈ B ∪ {p} ∪ n.primeFactors, l.Prime := by
    intro l hl
    simp only [Finset.mem_union, Finset.mem_singleton, Nat.mem_primeFactors] at hl
    rcases hl with (h | rfl) | h
    · exact hB l h
    · exact hp
    · exact h.1
  have := CharactersWithLocalConditions.nf (⊥ : Fld)
  obtain ⟨Q, hQ, hQB, hsp, -⟩ := CharactersWithLocalConditions.exists_t hC (k := ⊥) (N := N') bot_le _ hB' 0
  have := hQ
  obtain ⟨l6, hl6, hlQ⟩ := CharactersWithLocalConditions.exists_prime_under Q
  have hnot : l6 ∉ B ∪ {p} ∪ n.primeFactors := fun h => hQB l6 h hlQ
  simp only [Finset.mem_union, Finset.mem_singleton, Nat.mem_primeFactors, not_or, not_and] at hnot
  have hDQ : DecompositionGroupAt Q ≤ Gal N' := fun g hg => hsp ⟨hg, AutomorphyLiftingStatement.Gal_bot g⟩
  have hDall : ∀ P, Over l6 P → DecompositionGroupAt P ≤ Gal N' := by
    intro P hP g hg
    obtain ⟨τ, rfl⟩ := AutomorphyLiftingStatement.same_bot hl6 hQ hP.1 hlQ hP.2
    have h1 := hn τ _ (hDQ ((ArtinGaloisProofs.b1_b21.dec_conj g).1 hg))
    have e : τ * (τ⁻¹ * g * τ) * τ⁻¹ = g := by group
    rwa [e] at h1
  have hunr : UnrIn N' l6 := hun l6 hl6 (fun hd => hnot.2 hl6 hd hn0)
  refine ⟨l6, Q, hl6, hnot.1.1, hnot.1.2, hQ, hlQ, ?_, ?_, ?_, ?_⟩
  · intro P hP hlP g hg σ x hx; exact hunr P hP hlP g hg σ x (hle hx)
  · intro P hP hlP g hg σ x hx
    have hgN : g ∈ Gal N' := hDall P ⟨hP, hlP⟩ hg
    have h2 := hn σ⁻¹ g hgN
    rw [inv_inv] at h2
    have h3 := CharactersWithLocalConditions.mem_Gal.1 h2 x (hle hx)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h3
    have h4 := congrArg σ h3
    simpa using h4
  · exact fun P hP => (hDall P hP).trans (CharactersWithLocalConditions.Gal_anti hle)
  · have hpQ : (p : Zb) ∉ Q := hQB p (by simp)
    have h := ArtinGaloisProofs.DihedralFieldConstruction.dvd_q (k := ⊥) (N := N') (P := Q) hp hpQ (fun g hg => hsp hg)
      (fun z hz => hle (hμ (IntermediateField.subset_adjoin ℚ {z : Qb | z ^ p = 1} hz)))
    rwa [ArtinGaloisProofs.DihedralFieldConstruction.qq, AutomorphyLiftingStatement.card_bot hl6 hQ hlQ] at h

end ArtinGaloisProofs.b1_i6lin
