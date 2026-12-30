import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.ReciprocityStatements
import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.SmallEmbeddings
set_option autoImplicit false
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.RamifiedPrimeReciprocity
open DworkFamily.St (Fld Zb AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep IsRep Ql)

def IdealSelfConjugate : Prop := ArtinGalois.Fam.AxisWeightMapUnique → ∀ (B : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum B) (A : ArtinGalois.Fam.F0 D) (L : Fld),
  FiniteDimensional ℚ L → A.TildeCompositumField ≤ L → ∀ (P : Ideal Zb) (f : AbsGaloisRat), P.IsMaximal → (B.p : Zb) ∉ P →
  IsFrob L P f → ∀ i j : Fin B.p, i ≠ j → A.xj i f = A.xj j f → ∀ c : AbsGaloisRat, RegularReciprocity.St.IsComplexConjugationElement c →
    (∃ σ ∈ Gal (D.kF ⊔ A.M), σ • ((A.t j)⁻¹ • P) = (A.t i)⁻¹ • P) ∨
    ((∃ σ ∈ Gal (D.kF ⊔ A.M), σ • (c • ((A.t i)⁻¹ • P)) = (A.t i)⁻¹ • P) ∧
     (∃ σ ∈ Gal (D.kF ⊔ A.M), σ • (c • ((A.t j)⁻¹ • P)) = (A.t j)⁻¹ • P))

lemma smul_max (g : AbsGaloisRat) {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

lemma p_not_mem (g : AbsGaloisRat) {P : Ideal Zb} {p : ℕ} (hp : (p : Zb) ∉ P) : (p : Zb) ∉ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : g⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb g⁻¹) p
  rw [e]; exact hp

def ActsAsPowerModIdeal (R : Ideal Zb) (q : ℕ) (g : AbsGaloisRat) : Prop := ∀ x : Zb, g • x - x ^ q ∈ R

lemma powerCongruence_conj {R : Ideal Zb} {q : ℕ} {g : AbsGaloisRat} (h : ActsAsPowerModIdeal R q g) (s : AbsGaloisRat) : ActsAsPowerModIdeal (s • R) q (s * g * s⁻¹) := by
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : s⁻¹ • ((s * g * s⁻¹) • x - x ^ q) = g • (s⁻¹ • x) - (s⁻¹ • x) ^ q := by
    rw [smul_sub, smul_pow', ← mul_smul, ← mul_smul]
    simp [mul_assoc]
  rw [e]; exact h _

lemma mem_decomposition_of_powerCongruence {R : Ideal Zb} (hR : R.IsMaximal) {q : ℕ} {g : AbsGaloisRat} (h : ActsAsPowerModIdeal R q g) : g ∈ DecompositionGroupAt R := by
  have le : g • R ≤ R := by
    intro y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
    have h1 := h (g⁻¹ • y)
    have h2 : (g⁻¹ • y) ^ q ∈ R := by
      rcases Nat.eq_zero_or_pos q with hq | hq
      · subst hq
        exfalso
        have h3 := h 0
        simp at h3
        exact hR.ne_top ((Ideal.eq_top_iff_one R).2 h3)
      · exact Ideal.pow_mem_of_mem R hy q hq
    have : g • (g⁻¹ • y) = y := by rw [smul_inv_smul]
    rw [this] at h1
    simpa using R.add_mem h1 h2
  exact (smul_max g hR).eq_of_le hR.ne_top le

lemma gl_one_mul_comm₆ {R : Type} [CommRing R] (a b : GL (Fin 1) R) : a * b = b * a := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

section chi
variable {p : ℕ} [Fact p.Prime] {k : Fld} {χ : Rep p 1}

lemma chi_one (hχ : IsRep k χ) : χ 1 = 1 := by
  have h := hχ.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

lemma chi_inv (hχ : IsRep k χ) {g : AbsGaloisRat} (hg : g ∈ Gal k) : χ g⁻¹ = (χ g)⁻¹ := by
  have h := hχ.1 g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, chi_one hχ] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma chi_eq (hχ : IsRep k χ)
    (hun : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → ∀ g ∈ Ine Q ⊓ Gal k, χ g = 1)
    {R R' : Ideal Zb} (hR : R.IsMaximal) (hp : (p : Zb) ∉ R) {q : ℕ} {g g' : AbsGaloisRat}
    (hg : g ∈ Gal k) (hg' : g' ∈ Gal k) (h : ActsAsPowerModIdeal R q g) (h' : ActsAsPowerModIdeal R' q g')
    {σ : AbsGaloisRat} (hσ : σ ∈ Gal k) (e : σ • R' = R) : χ g = χ g' := by
  set y := σ * g' * σ⁻¹
  have hy : y ∈ Gal k := mul_mem (mul_mem hσ hg') (inv_mem hσ)
  have hpy : ActsAsPowerModIdeal R q y := e ▸ powerCongruence_conj h' σ
  have hdec := mem_decomposition_of_powerCongruence hR h
  have hin : g⁻¹ * y ∈ Ine R ⊓ Gal k := by
    refine Subgroup.mem_inf.2 ⟨?_, mul_mem (inv_mem hg) hy⟩
    show ∀ x : Zb, (g⁻¹ * y) • x - x ∈ R
    intro x
    have d : y • x - g • x ∈ R := by
      have := R.sub_mem (hpy x) (h x)
      simpa using this
    have hm : g⁻¹ • (y • x - g • x) ∈ R := by
      have hd' : g⁻¹ ∈ DecompositionGroupAt R := inv_mem hdec
      have : g⁻¹ • R = R := hd'
      rw [← this]
      exact Ideal.smul_mem_pointwise_smul _ _ _ d
    rw [smul_sub, inv_smul_smul, ← mul_smul] at hm
    exact hm
  have h1 := hun R hR hp _ hin
  rw [hχ.1 _ (inv_mem hg) _ hy, chi_inv hχ hg] at h1
  have hyv : χ y = χ g' := by
    rw [hχ.1 _ (mul_mem hσ hg') _ (inv_mem hσ), hχ.1 _ hσ _ hg', chi_inv hχ hσ, gl_one_mul_comm₆ (χ σ) (χ g'),
      mul_assoc, mul_inv_cancel, mul_one]
  rw [← hyv]
  exact (inv_mul_eq_one.1 h1)
end chi

end ArtinGaloisProofs.RamifiedPrimeReciprocity
