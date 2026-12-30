import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Existence
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField Pointwise
open IsDedekindDomain NumberField

noncomputable section
namespace ArtinGaloisProofs.CoboundaryFieldConstruction
open CharactersWithLocalConditions

lemma conj_cob {p : ℕ} (H : Subgroup G) (ω : G → ℤ) (c : G → ZMod p)
    (hω : ∀ a ∈ H, ∀ b ∈ H, ω (a * b) = ω a * ω b) (hv : ∀ a ∈ H, ω a = 1 ∨ ω a = -1)
    (hc : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + (ω a : ZMod p) * c b)
    {σ g : G} (hσ : σ ∈ H) (hg : g ∈ H) (m : ZMod p)
    (hm : c (σ⁻¹ * g * σ) = (ω (σ⁻¹ * g * σ) : ZMod p) * m - m) :
    c g = (ω g : ZMod p) * ((ω σ : ZMod p) * m - c σ) - ((ω σ : ZMod p) * m - c σ) := by
  set a := σ⁻¹ * g * σ with ha
  have haH : a ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hσ) hg) hσ
  have hsi : σ⁻¹ ∈ H := H.inv_mem hσ
  have e : g = σ * a * σ⁻¹ := by rw [ha]; group
  have w1 : ω 1 = 1 := by
    have := hω 1 H.one_mem 1 H.one_mem
    simp only [mul_one] at this
    rcases hv 1 H.one_mem with h | h <;> rw [h] at this ⊢ <;> norm_num at this
  have c1 : c 1 = 0 := by
    have := hc 1 H.one_mem 1 H.one_mem
    simp only [mul_one] at this
    rw [w1] at this; push_cast at this
    linear_combination -this
  have wsi : ω σ⁻¹ = ω σ := by
    have := hω σ hσ σ⁻¹ hsi
    rw [mul_inv_cancel, w1] at this
    rcases hv σ hσ with h | h <;> rw [h] at this ⊢ <;> linarith
  have csi : c σ⁻¹ = -(ω σ : ZMod p) * c σ := by
    have := hc σ hσ σ⁻¹ hsi
    rw [mul_inv_cancel, c1] at this
    rcases hv σ hσ with h | h
    · rw [h] at this ⊢; push_cast at this ⊢; linear_combination -this
    · rw [h] at this ⊢; push_cast at this ⊢; linear_combination this
  have hsa : σ * a ∈ H := H.mul_mem hσ haH
  have cg : c g = c σ + (ω σ : ZMod p) * c a + (ω σ : ZMod p) * (ω a : ZMod p) * c σ⁻¹ := by
    rw [e, hc _ hsa _ hsi, hc _ hσ _ haH, hω _ hσ _ haH]; push_cast; ring
  have wg : ω g = ω a := by
    rw [e, hω _ hsa _ hsi, hω _ hσ _ haH, wsi]
    rcases hv σ hσ with h | h <;> rw [h] <;> ring
  rw [cg, csi, hm, wg]
  rcases hv σ hσ with h | h <;> rw [h] <;> push_cast <;> ring

lemma mem_Gal_bot (g : G) : g ∈ Gal (⊥ : Fld) :=
  mem_Gal.2 fun x hx => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact g.commutes q

lemma fix_field (H : Subgroup G) (F : Fld) [FiniteDimensional ℚ F] (hF : Gal F ≤ H) :
    ∃ M : Fld, ∀ g, g ∈ Gal M ↔ g ∈ H := by
  have hopen : IsOpen (H : Set G) := Subgroup.isOpen_mono hF (IntermediateField.fixingSubgroup_isOpen F)
  refine ⟨IntermediateField.fixedField H, fun g => ?_⟩
  have e : Gal (IntermediateField.fixedField H) = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hopen⟩
  rw [e]

lemma bot_int (z : 𝓞 (⊥ : Fld)) : ∃ m : ℤ, algebraMap (𝓞 (⊥ : Fld)) Zb z = (m : Zb) := by
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 (z : (⊥ : Fld)).2
  have hint : IsIntegral ℤ (algebraMap ℚ Qb q) := by
    rw [hq]; exact (NumberField.RingOfIntegers.isIntegral_coe z).map (IntermediateField.val _).toRingHom.toIntAlgHom
  have hq' : IsIntegral ℤ q := (isIntegral_algHom_iff (Algebra.ofId ℚ Qb).toRingHom.toIntAlgHom
    (algebraMap ℚ Qb).injective).1 hint
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq'
  refine ⟨m, RingOfIntegers.ext ?_⟩
  show ((z : (⊥ : Fld)) : Qb) = ((m : Zb) : Qb)
  rw [← hq, ← hm]
  simp

lemma intCast_mem_iff {R : Ideal Zb} [R.IsPrime] {p : ℕ} (hp : p.Prime) (hpR : (p : Zb) ∈ R) (m : ℤ) :
    (m : Zb) ∈ R ↔ (p : ℤ) ∣ m := by
  constructor
  · intro hm
    by_contra hd
    have hc : IsCoprime (p : ℤ) m := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 hd
    obtain ⟨a, b, hab⟩ := hc
    have h1 : ((a * p + b * m : ℤ) : Zb) ∈ R := by
      push_cast
      exact R.add_mem (R.mul_mem_left _ (by exact_mod_cast hpR)) (R.mul_mem_left _ hm)
    rw [hab, Int.cast_one] at h1
    exact Ideal.IsPrime.ne_top' (R.eq_top_of_isUnit_mem h1 isUnit_one)
  · rintro ⟨k, rfl⟩
    push_cast
    exact R.mul_mem_right _ (by exact_mod_cast hpR)

lemma under_bot {P Q : Ideal Zb} [P.IsPrime] [Q.IsPrime] {p : ℕ} (hp : p.Prime) (hP : (p : Zb) ∈ P)
    (hQ : (p : Zb) ∈ Q) : P.under (𝓞 (⊥ : Fld)) = Q.under (𝓞 (⊥ : Fld)) := by
  ext z
  obtain ⟨m, hm⟩ := bot_int z
  show algebraMap _ Zb z ∈ P ↔ algebraMap _ Zb z ∈ Q
  rw [hm, intCast_mem_iff hp hP, intCast_mem_iff hp hQ]

lemma dec_le {N : Fld} (hn : ∀ g h : G, h ∈ Gal N → g * h * g⁻¹ ∈ Gal N) {P₀ : Ideal Zb} [P₀.IsMaximal]
    {l : ℕ} (hl : l.Prime) (hlP : (l : Zb) ∈ P₀) (hD : Dec P₀ ⊓ Gal (⊥ : Fld) ≤ Gal N)
    {P : Ideal Zb} (hP : P.IsMaximal) (hlP' : (l : Zb) ∈ P) : Dec P ≤ Gal N := by
  have := hP.isPrime
  obtain ⟨σ, -, e⟩ := trans_primes ⊥ P₀ P (under_bot hl hlP hlP')
  intro g hg
  have h1 : σ⁻¹ * g * σ ∈ Dec P₀ := by
    rw [mem_Dec] at hg ⊢
    rw [e] at hg
    rw [mul_smul, mul_smul, hg, inv_smul_smul]
  have h2 := hn σ _ (hD ⟨h1, mem_Gal_bot _⟩)
  have e2 : σ * (σ⁻¹ * g * σ) * σ⁻¹ = g := by group
  rwa [e2] at h2

lemma fix_conj {N F : Fld} (hn : ∀ g h : G, h ∈ Gal N → g * h * g⁻¹ ∈ Gal N) (hF : F ≤ N) {g : G}
    (hg : g ∈ Gal N) (σ : G) {x : Qb} (hx : x ∈ F) : g (σ x) = σ x := by
  have h1 := hn σ⁻¹ g hg
  rw [inv_inv] at h1
  have := mem_Gal.1 h1 x (hF hx)
  simp only [AlgEquiv.mul_apply] at this
  have := congrArg σ this
  simpa using this

end ArtinGaloisProofs.CoboundaryFieldConstruction
