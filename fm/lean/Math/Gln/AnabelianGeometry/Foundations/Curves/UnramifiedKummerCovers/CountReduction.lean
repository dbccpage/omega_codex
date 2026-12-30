import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummerCovers.CountStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem GrdR1CntGlue_prim (κ₀ : Type) [Field κ₀] [IsAlgClosed κ₀] (l : ℕ) (hl : l.Prime)
    (hl0 : (l : κ₀) ≠ 0) : ∃ ζ : κ₀, IsPrimitiveRoot ζ l := by
  haveI : NeZero (l : κ₀) := ⟨hl0⟩
  haveI : NeZero l := ⟨hl.ne_zero⟩
  have hdeg : (Polynomial.cyclotomic l κ₀).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.2 hl.pos).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).1 hζ⟩

theorem GrdR1CntGlue_quot {κ : Type} [Field κ] (l : ℕ) {m : ℕ} (f : Fin m → κˣ) (y y' : κˣ)
    (c c' : Fin m → ℕ) (hc : y * ∏ i, f i ^ c i ∈ twPow κ l)
    (hc' : y' * ∏ i, f i ^ c' i ∈ twPow κ l) (he : ∀ i, c i % l = c' i % l) :
    y * y'⁻¹ ∈ twPow κ l := by
  set P := twPow κ l
  have hf : ∀ i, QuotientGroup.mk (s := P) (f i) ^ l = 1 := fun i => by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨f i, rfl⟩
  have e : ∀ d : Fin m → ℕ, QuotientGroup.mk (s := P) (∏ i, f i ^ d i) =
      ∏ i, QuotientGroup.mk (s := P) (f i) ^ (d i % l) := fun d => by
    rw [QuotientGroup.mk_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [QuotientGroup.mk_pow, ← pow_eq_pow_mod _ (hf i)]
  rw [← QuotientGroup.eq_one_iff] at hc hc' ⊢
  rw [QuotientGroup.mk_mul, e] at hc hc'
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  have h1 := eq_inv_of_mul_eq_one_left hc
  have h2 := eq_inv_of_mul_eq_one_left hc'
  rw [h1, h2, Finset.prod_congr rfl fun i _ => by rw [he i], mul_inv_cancel]

theorem GrdR1Cnt_of (hPic : UltralimitFunctionField.PicAll) (hH : KummerBasisPicTorsion) (hK : KummerRadicalsOfExponentExtension)
    (hR : UnramifiedRadicalDivisorDivisible) : UnramifiedExponentExtensionDegreeBound := by
  intro κ₀ κ κ₁ _ _ _ _ _ _ _ _ p l g hp hch hl hlp hF hg hfd hgal hcomm hexp hun
  have hl0 : (l : κ₀) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff κ₀ p l).1 h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 this).symm
  obtain ⟨ζ₀, hζ₀⟩ := GrdR1CntGlue_prim κ₀ l hl hl0
  have hζ : IsPrimitiveRoot (algebraMap κ₀ κ ζ₀) l :=
    hζ₀.map_of_injective (algebraMap κ₀ κ).injective
  obtain ⟨y, hyd, hyr⟩ := hK κ κ₁ l hl ⟨_, hζ⟩ hfd hgal hcomm hexp
  have hdiv : ∀ i, ∃ D : HDiv κ₀ κ, IsDivOf κ₀ κ (y i : κ) D ∧ ∀ V, (l : ℤ) ∣ D V := fun i => by
    obtain ⟨z, hz⟩ := hyr i
    exact hR κ₀ κ κ₁ l hl hl0 hF hfd hgal hun (y i) z hz
  obtain ⟨f, -, -, hspan⟩ := hH hPic κ₀ κ p l g ‹_› hp hch hl hlp hF hg
  choose c hc using fun i => hspan (y i) (hdiv i)
  let Φ : Fin (Module.finrank κ κ₁) → (Fin (2 * g.toNat) → ZMod l) :=
    fun i k => (c i k : ZMod l)
  have hinj : Function.Injective Φ := by
    intro i j hij
    apply hyd i j
    refine GrdR1CntGlue_quot l f (y i) (y j) (c i) (c j) (hc i) (hc j) fun k => ?_
    have := congrFun hij k
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  haveI : NeZero l := ⟨hl.ne_zero⟩
  have := Fintype.card_le_of_injective Φ hinj
  simpa [Fintype.card_fin, ZMod.card] using this

end G
end PadicSections
