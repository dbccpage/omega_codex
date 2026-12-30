import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.ClassFunctions.BesselInequality

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.X
open AbsoluteGrothendieck.VirtualCharacterLemmas
open scoped ComplexConjugate

theorem conv_zero (hC : CharacterInvEqConj) {G : Type} [Group G] [Fintype G] (f : G → ℂ)
    (hf : ∀ g h, f (g * h * g⁻¹) = f h) {ξ : G → ℂ} (hξ : Irr ξ) (h0 : ip f ξ = 0) (h : G) :
    ∑ g, f g * ξ (g⁻¹ * h) = 0 := by
  have hc := hC G ξ (isMatrixRepCharacter_of_irreducible hξ)
  obtain ⟨d, ρ, hρ, e⟩ := hξ
  obtain ⟨c, hT⟩ := CompactGroupCharacters.schurLemmaMatrix_holds₂ G d ρ (∑ g, f g • ρ g⁻¹) hρ (by
    intro k
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (MulAut.conj k⁻¹).toEquiv _ _ fun g => ?_
    have := hf k⁻¹ g
    simp only [inv_inv, mul_assoc] at this
    simp [this, ← map_mul, mul_assoc])
  have ht := congrArg Matrix.trace hT
  have hs : ∑ g, f g * conj (ξ g) = 0 := by
    have hG : (Fintype.card G : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
    exact (mul_eq_zero.mp h0).resolve_left hG
  simp only [Matrix.trace_sum, Matrix.trace_smul, ← e, hc, smul_eq_mul, hs, Matrix.trace_one,
    Fintype.card_fin] at ht
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
  have hc0 : c = 0 := (mul_eq_zero.mp ht.symm).resolve_right hd
  have h2 := congrArg (fun M => Matrix.trace (M * ρ h)) hT
  simpa [hc0, Finset.sum_mul, Matrix.trace_sum, ← map_mul, ← e] using h2

theorem comp_of (hC : CharacterInvEqConj) (hV : VirtualCharacterConstituents) : IrreducibleCharactersComplete := by
  classical
  intro G _ _ f hf h0
  obtain ⟨s, m, h1, h2, -⟩ := hV G _ (virtualCharacter_of_isMatrixRepCharacter isMatrixRepCharacter_regular)
  funext h
  have key : ∑ g, f g * (if g⁻¹ * h = 1 then (Fintype.card G : ℂ) else 0) = 0 := by
    simp_rw [h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ξ hξ => ?_
    have := conv_zero hC f hf (h1 ξ hξ).1 (h0 ξ (h1 ξ hξ).1) h
    calc _ = (m ξ : ℂ) * ∑ g, f g * ξ (g⁻¹ * h) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by ring
      _ = 0 := by rw [this, mul_zero]
  simpa [inv_mul_eq_one] using key

theorem int_of (hO : IrreducibleCharactersOrthonormal) (hV : VirtualCharacterConstituents) (hK : IrreducibleCharactersComplete) : IntegralityStatement := by
  classical
  intro G _ _ f hf hk
  choose! k hk using hk
  obtain ⟨s, m, h1, -, -, h4, -⟩ := hV G _ (virtualCharacter_of_isMatrixRepCharacter isMatrixRepCharacter_regular)
  have hs : ∀ η, Irr η → η ∈ s := by
    intro η hη
    by_contra hn
    have h5 := h4 η hη hn
    obtain ⟨d, ρ, hρ, e⟩ := hη
    have hd : d ≠ 0 := hρ.1.ne'
    simp [ip, e, hd] at h5
  have hz := hK G (f - ∑ ξ ∈ s, k ξ • ξ) (by
    intro g h
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hf]
    congr 1
    exact Finset.sum_congr rfl fun ξ hξ => by rw [isMatrixRepCharacter_conj (isMatrixRepCharacter_of_irreducible (h1 ξ hξ).1)]) (by
    intro η hη
    have : ip (f - ∑ ξ ∈ s, k ξ • ξ) η = ip f η - ∑ ξ ∈ s, (k ξ : ℂ) * ip ξ η := by
      simp only [ip, Pi.sub_apply, Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
        sub_mul,
        Finset.sum_sub_distrib, mul_sub, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this, Finset.sum_congr rfl fun ξ hξ => by rw [hO G ξ η (h1 ξ hξ).1 hη], hk η hη]
    simp [hs η hη])
  rw [sub_eq_zero.mp hz]
  exact (vcGroup G).sum_mem fun ξ hξ =>
    (vcGroup G).zsmul_mem (virtualCharacter_of_isMatrixRepCharacter (isMatrixRepCharacter_of_irreducible (h1 ξ hξ).1)) _

end AbsoluteGrothendieck.VirtualCharacterLemmas.X
