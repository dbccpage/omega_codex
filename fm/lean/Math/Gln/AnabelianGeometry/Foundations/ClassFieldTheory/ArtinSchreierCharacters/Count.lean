import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacters.GaloisCharacter

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

theorem X_pow_sub_X_sub_C_ne_zero {F : Type} [Field F] (p : ℕ) (hp : 2 ≤ p) (c : F) : (X ^ p - X - C c : F[X]) ≠ 0 := by
  intro h0
  have h1 : (X ^ p - X : F[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp <;> omega
  have h2 : (X ^ p - X - C c : F[X]).natDegree = p := by
    rw [natDegree_sub_C, h1]
  rw [h0, natDegree_zero] at h2
  omega

theorem artinSchreierCountModConst_of (hR : ArtinReciprocityCharacters) : ArtinSchreierCountModConst := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK norms_le_uniformBound
  obtain ⟨V, hVf, hVi, hVu, hHf, hHc, -⟩ := norms_le_uniformBound
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨ζ, hζ⟩ := exists_padicAlgCl_unit_orderOf_eq l p hp.pos
  obtain ⟨c0, hc0⟩ : ∃ c0 : ka, ∀ z : ka, z ^ p - z ≠ c0 := by
    by_contra hcon
    push Not at hcon
    have hs : Function.Surjective (fun z : ka => z ^ p - z) := fun c => hcon c
    have hi := Finite.injective_iff_surjective.2 hs
    have : (0 : ka) = 1 := hi (by simp [zero_pow hp.ne_zero])
    exact zero_ne_one this
  let cst : ZMod p →+* ka := ZMod.castHom (dvd_refl p) ka
  let b : V × ZMod p → K := fun q => (q.1 : K) + algebraMap ka K (cst q.2 * c0)
  have hex : ∀ q, ∃ y : HE.Cl K, y ^ p - y = algebraMap K (HE.Cl K) (b q) := by
    intro q
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ p - X - C (algebraMap K (HE.Cl K) (b q)))
      (by
        rw [degree_eq_natDegree (X_pow_sub_X_sub_C_ne_zero p hp2 _)]
        have : (X ^ p - X : (HE.Cl K)[X]).natDegree = p := by
          rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp <;> omega
        rw [natDegree_sub_C, this]
        exact_mod_cast hp.ne_zero)
    refine ⟨y, ?_⟩
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hy
    exact sub_eq_zero.1 hy
  choose y hy using hex
  have hyr : ∀ q, y q ^ p - y q ∈ (algebraMap K (HE.Cl K)).range := fun q => ⟨b q, (hy q).symm⟩
  have hU : ∀ q, ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ →
      ∃ b' : K, y q - algebraMap K (HE.Cl K) b' ∈ w := by
    intro q w hw
    let x : B.HPlace ka K := ⟨HE.below w, fun c => algebraMap_finiteField_mem_valuationSubring₃ hp _ c, below_ne_top₂ w hw⟩
    obtain ⟨b'', hb''⟩ := hVu q.1.1 q.1.2 x
    refine ⟨b'', mem_valuationSubring_of_artinSchreier_mem w p hp2 _ ?_⟩
    have e : (y q - algebraMap K (HE.Cl K) b'') ^ p - (y q - algebraMap K (HE.Cl K) b'') =
        algebraMap K (HE.Cl K) (((q.1 : K) - (b'' ^ p - b'')) + algebraMap ka K (cst q.2 * c0)) := by
      rw [sub_pow_char]
      have h := hy q
      simp only [b] at h
      rw [map_add, map_sub, map_sub, map_pow]
      rw [map_add] at h
      linear_combination h
    rw [e]
    exact (HE.below w).add_mem _ _ hb'' (algebraMap_finiteField_mem_valuationSubring₃ hp _ _)
  let E : V × ZMod p → HE.GK K →* (PadicAlgCl l)ˣ := fun q => artinSchreierCharacter ζ hζ (y q) (hyr q)
  have hE : ∀ q, E q ∈ GaloisCharacterSet l (∅ : Finset (B.HPlace ka K)) p := fun q =>
    ⟨isOpen_ker_artinSchreierCharacter ζ hζ (y q) (hyr q) (isSeparable_of_artinSchreier_root (y q) (b q) (hy q)).isIntegral,
     fun w hw _ i hi => artinSchreierCharacter_eq_one_of_inertAt ζ hζ (y q) (hyr q) (hU q) w hw i hi,
     artinSchreierCharacter_pow_char ζ hζ (y q) (hyr q)⟩
  have hinj : Function.Injective
      (fun q => (⟨E q, hE q⟩ : GaloisCharacterSet l (∅ : Finset (B.HPlace ka K)) p)) := by
    intro q q' hqq
    have hEq : E q = E q' := congrArg Subtype.val hqq
    have hfix : ∀ σ : HE.GK K, σ (y q - y q') = y q - y q' := by
      intro σ
      have h1 : ζ ^ (artinSchreierExponent (y q) (hyr q) σ).val = ζ ^ (artinSchreierExponent (y q') (hyr q') σ).val :=
        congrArg (fun f => f σ) hEq
      have hj : artinSchreierExponent (y q) (hyr q) σ = artinSchreierExponent (y q') (hyr q') σ := by
        apply ZMod.val_injective
        exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hζ]; exact ZMod.val_lt _)
          (by rw [Set.mem_Iio, hζ]; exact ZMod.val_lt _) h1
      have e1 := artinSchreierExponent_spec (y q) (hyr q) σ
      have e2 := artinSchreierExponent_spec (y q') (hyr q') σ
      rw [hj] at e1
      rw [map_sub]
      linear_combination e2 - e1
    have hdd : (y q - y q') ^ p - (y q - y q') = algebraMap K (HE.Cl K) (b q - b q') := by
      rw [sub_pow_char, map_sub, ← hy q, ← hy q']; ring
    obtain ⟨e, he⟩ := mem_range_algebraMap_of_isSeparable_of_fixed₃ _ (isSeparable_of_artinSchreier_root _ _ hdd) hfix
    have hee : e ^ p - e = b q - b q' := by
      apply (algebraMap K (HE.Cl K)).injective
      rw [map_sub, map_pow, he, hdd]
    have hV : (q.1 : K) - q'.1 = 0 := by
      refine hVi _ (V.sub_mem q.1.2 q'.1.2) e (cst q'.2 * c0 - cst q.2 * c0) ?_
      simp only [b] at hee
      rw [map_sub]
      linear_combination hee
    have h1 : q.1 = q'.1 := Subtype.ext (sub_eq_zero.1 hV)
    have hc : algebraMap ka K (cst q.2 * c0 - cst q'.2 * c0) = e ^ p - e := by
      rw [hee]; simp only [b]; rw [h1, map_sub]; ring
    have halg : IsAlgebraic ka e :=
      ⟨X ^ p - X - C (cst q.2 * c0 - cst q'.2 * c0), X_pow_sub_X_sub_C_ne_zero p hp2 _, by
        rw [map_sub, map_sub, aeval_X_pow, aeval_X, aeval_C, hc, sub_self]⟩
    obtain ⟨f, hf⟩ := hK.2.2 e halg
    have hcf : cst (q.2 - q'.2) * c0 = f ^ p - f := by
      apply (algebraMap ka K).injective
      rw [map_sub cst, sub_mul, hc, ← hf, map_sub, map_pow]
    have h2 : q.2 = q'.2 := by
      by_contra hne
      have hu : q.2 - q'.2 ≠ 0 := sub_ne_zero.2 hne
      have hm : (cst (q.2 - q'.2)⁻¹) ^ p = cst (q.2 - q'.2)⁻¹ := by rw [← map_pow, ZMod.pow_card]
      apply hc0 (cst (q.2 - q'.2)⁻¹ * f)
      rw [mul_pow, hm, ← mul_sub, ← hcf, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
    exact Prod.ext h1 h2
  have hB := base_holds ka K hK
  choose t ht using hB.1
  have ht0 : ∀ V, t V ≠ 0 := fun V h0 => B.Voc_unif_ne_zero V (ht V) (by rw [h0, map_zero])
  let pi : B.HPlace ka K → Kˣ := fun V => Units.mk0 (t V) (ht0 V)
  have hpi : ∀ V, B.IsUnif V (pi V : K) := fun V => ht V
  have hR' := hR l p hp hlp ka K hK pi hpi ∅ p hp.pos (Or.inr rfl)
  have : Finite (HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) p) := hHf.to_subtype
  let fR : GaloisCharacterSet l (∅ : Finset (B.HPlace ka K)) p → HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) p :=
    fun et => ⟨(hR' et.1 et.2).choose, (hR' et.1 et.2).choose_spec.1⟩
  have finj : Function.Injective fR := by
    intro a a' h
    apply Subtype.ext
    have ha := (hR' a.1 a.2).choose_spec.2
    have hb := (hR' a'.1 a'.2).choose_spec.2
    have e : (hR' a.1 a.2).choose = (hR' a'.1 a'.2).choose := congrArg Subtype.val h
    rw [← e] at hb
    exact cFInjL_holds l p hp hlp ka K hK pi hpi ∅ _ _ _ ha hb
  have : Finite (GaloisCharacterSet l (∅ : Finset (B.HPlace ka K)) p) := Finite.of_injective fR finj
  calc Nat.card (HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) p) ≤ p * Nat.card V := hHc
    _ = Nat.card (V × ZMod p) := by rw [Nat.card_prod, Nat.card_zmod, mul_comm]
    _ ≤ Nat.card (GaloisCharacterSet l (∅ : Finset (B.HPlace ka K)) p) :=
        Nat.card_le_card_of_injective _ hinj

end FunctionFieldLFunctionRoots
end G
end PadicSections
