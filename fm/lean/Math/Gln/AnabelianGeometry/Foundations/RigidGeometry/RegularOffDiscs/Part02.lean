import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Defs
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section D1KrG
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}

theorem isRegularOffDiscs_mul (X : DiscExpansionDatum M k τ r) {a a' : F} (ha : IsRegularOffDiscs X a) (ha' : IsRegularOffDiscs X a') : IsRegularOffDiscs X (a * a') := by
  intro P hP
  by_cases h : a ∈ P.1
  · exact ha' P (fun h' => hP (mul_mem h h'))
  · exact ha P h

theorem hasFinitePolarPart_mul (X : DiscExpansionDatum M k τ r) {a a' : F} (hm : ∀ j n, X.e (a * a') j n = ∑ᶠ i : ℤ, X.e a j i * X.e a' j (n - i))
    (ha : HasFinitePolarPart X a) (ha' : HasFinitePolarPart X a') : HasFinitePolarPart X (a * a') := by
  obtain ⟨N, hN⟩ := ha
  obtain ⟨N', hN'⟩ := ha'
  refine ⟨N + N', fun j i hi => ?_⟩
  rw [hm j i]
  apply finsum_eq_zero_of_forall_eq_zero
  intro m
  by_cases hm' : m < -(N : ℤ)
  · rw [hN j m hm', zero_mul]
  · have : i - m < -(N' : ℤ) := by push_cast at hi; omega
    rw [hN' j _ this, mul_zero]

theorem integerSubring_coe_finsum (g : ℤ → IntegerSubring₃ k) (hg : (Function.support g).Finite) :
    (((∑ᶠ i, g i : IntegerSubring₃ k)) : ℂ_[l]) = ∑ᶠ i, (g i : ℂ_[l]) :=
  (IntegerSubring₃ k).subtype.toAddMonoidHom.map_finsum hg

def DatumOfEchelon (X : DiscExpansionDatum M k τ r) (Γ : Finset (PolarIndex r)) (fn : PolarIndex r → F) (h : IsEchelonDatum X Γ fn)
    (hMu : ∀ p p' j n, X.e (fn p * fn p') j n = ∑ᶠ i : ℤ, X.e (fn p) j i * X.e (fn p') j (n - i))
    (hRs : ∀ p p', ∑ j, ∑ᶠ i : ℤ, (i : ℂ_[l]) * (X.e (fn p) j (-i) * X.e (fn p') j i) = 0)
    (hSn : ∀ a, IsRegularOffDiscs X a → ∀ j n, HasSum (fun p => po (X.e a) p * X.e (fn p) j n)
      (X.e a j n - if n = 0 then X.e a 0 0 else 0)) : PolarGapData r (IntegerSubring₃ k) where
  Γ := Γ
  a p j i := ⟨X.e (fn p) j i, h.2.2.2.2.1 p j i⟩
  ec p := by
    refine ⟨fun hp => ?_, Subtype.ext (by show X.e (fn p) 0 0 = 0; exact h.2.2.1 p), fun p' hp' hp => ?_, fun j i => h.2.2.2.2.2.1 p j i⟩
    · funext j i; apply Subtype.ext; show X.e (fn p) j i = 0; rw [h.2.1 p hp]; rfl
    · apply Subtype.ext
      have := h.2.2.2.1 p' hp' p hp
      simp only [po] at this ⊢
      rw [this]; split_ifs <;> simp
  ml p p' f hf j n := by
    obtain ⟨N, hN⟩ := h.2.2.2.2.2.2 p
    obtain ⟨N', hN'⟩ := h.2.2.2.2.2.2 p'
    have hx : ∀ j n, ((f j n : IntegerSubring₃ k) : ℂ_[l]) = X.e (fn p * fn p') j n := by
      intro j n
      rw [hf j n, integerSubring_coe_finsum, hMu]
      · rfl
      · apply (Set.finite_Icc (-(N : ℤ)) (n + N')).subset
        intro i hi
        simp only [Function.mem_support] at hi
        simp only [Set.mem_Icc]
        by_contra hc
        apply hi
        apply Subtype.ext
        show X.e (fn p) j i * X.e (fn p') j (n - i) = 0
        rcases not_and_or.mp hc with h1 | h1
        · rw [hN j i (by omega), zero_mul]
        · rw [hN' j (n - i) (by omega), mul_zero]
    have hA : IsRegularOffDiscs X (fn p * fn p') := isRegularOffDiscs_mul X (h.1 p) (h.1 p')
    obtain ⟨Nx, hNx⟩ := hasFinitePolarPart_mul X (hMu p p') (h.2.2.2.2.2.2 p) (h.2.2.2.2.2.2 p')
    let T : Finset (PolarIndex r) := Finset.univ ×ˢ Finset.range Nx
    have hT : ∀ s ∉ T, po (X.e (fn p * fn p')) s * X.e (fn s) j n = 0 := by
      intro s hs
      have : Nx ≤ s.2 := by simpa [T] using hs
      have h0 : po (X.e (fn p * fn p')) s = 0 := by simp only [po]; exact hNx _ _ (by omega)
      rw [h0, zero_mul]
    have hsum := (hSn _ hA j n).unique (hasSum_sum_of_ne_finset_zero hT)
    have hc : ∀ s, ((po f s * (⟨X.e (fn s) j n, h.2.2.2.2.1 s j n⟩ : IntegerSubring₃ k) : IntegerSubring₃ k) : ℂ_[l]) =
        po (X.e (fn p * fn p')) s * X.e (fn s) j n := by
      intro s
      show ((po f s : IntegerSubring₃ k) : ℂ_[l]) * X.e (fn s) j n = _
      simp only [po]; rw [hx]
    apply Subtype.ext
    rw [finsum_eq_sum_of_support_subset (s := T)]
    · rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl (fun s _ => hc s), ← hsum]
      split_ifs <;> simp [hx]
    · intro s hs
      by_contra hc'
      apply hs
      apply Subtype.ext
      rw [hc s]
      exact hT s hc'
  rs p p' := by
    obtain ⟨N, hN⟩ := h.2.2.2.2.2.2 p
    obtain ⟨N', hN'⟩ := h.2.2.2.2.2.2 p'
    have key : ∀ j, ((∑ᶠ i : ℤ, ((i : IntegerSubring₃ k) * ((⟨X.e (fn p) j (-i), h.2.2.2.2.1 p j (-i)⟩ : IntegerSubring₃ k) *
        (⟨X.e (fn p') j i, h.2.2.2.2.1 p' j i⟩ : IntegerSubring₃ k))) : IntegerSubring₃ k) : ℂ_[l]) =
        ∑ᶠ i : ℤ, (i : ℂ_[l]) * (X.e (fn p) j (-i) * X.e (fn p') j i) := by
      intro j
      rw [integerSubring_coe_finsum]
      · refine finsum_congr fun i => ?_
        push_cast; rfl
      · apply (Set.finite_Icc (-(N' : ℤ)) N).subset
        intro i hi
        simp only [Function.mem_support] at hi
        simp only [Set.mem_Icc]
        by_contra hc
        apply hi
        apply Subtype.ext
        show ((i : IntegerSubring₃ k) : ℂ_[l]) * (X.e (fn p) j (-i) * X.e (fn p') j i) = 0
        rcases not_and_or.mp hc with h1 | h1
        · rw [hN' j i (by omega), mul_zero, mul_zero]
        · rw [hN j (-i) (by omega), zero_mul, mul_zero]
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl (fun j _ => key j)]
    exact hRs p p'

end D1KrG

theorem existsGapPolarDatum_isAwayFromConstantTerms (hE : EchelonDatumExists) (hM : ExpansionMultiplicative) (hR : ResidueSumVanishes) (hS : EchelonSpanning) (hA : AlgebraicityOfEchelonSum) : ExistsGapPolarDatum := by
  intro l _ Ω κ F _ _ _ _ b M k τ _ hG
  refine ⟨k, fun k' _ r X => ?_⟩
  obtain ⟨Γ, fn, h⟩ := hE l Ω κ F b M k' τ hG r X
  exact ⟨DatumOfEchelon X Γ fn h (fun p p' => hM l Ω κ F b M k' τ hG r X _ _ (h.2.2.2.2.2.2 p) (h.2.2.2.2.2.2 p'))
    (fun p p' => hR l Ω κ F b M k' τ hG r X _ _ (h.1 p) (h.1 p') (h.2.2.2.2.2.2 p) (h.2.2.2.2.2.2 p'))
    (hS l Ω κ F b M k' τ hG r X Γ fn h), fn, fun p => rfl,
    fun a => ⟨hA l Ω κ F b M k' τ hG r X Γ fn h a, hS l Ω κ F b M k' τ hG r X Γ fn h a⟩⟩

end PadicSections.G.LocalCurveModels
