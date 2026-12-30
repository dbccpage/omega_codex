import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.FixedAdjoin
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.KummerRatio
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Kummer
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Automorphism

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial

section LocC

variable {K Om : Type} [Field K] [Field Om] [Algebra K Om]

theorem resLocC_fix_basis (E : IntermediateField K Om) [FiniteDimensional K E]
    (g : Om ≃ₐ[K] Om) (hg : ∀ i, g ((Module.finBasis K E i : E) : Om) = (Module.finBasis K E i : Om)) :
    ∀ x ∈ E, g x = x := by
  intro x hx
  set b := Module.finBasis K E
  have h := congrArg E.val (b.sum_repr ⟨x, hx⟩)
  simp only [map_sum, map_smul] at h
  have hx' : E.val ⟨x, hx⟩ = x := rfl
  rw [hx'] at h
  rw [← h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  exact hg i

def resLocC_H (p : ℕ) (y : Om) : Subgroup (Om ≃ₐ[K] Om) where
  carrier := {g | FixesRootAndConstants p y g}
  one_mem' := ⟨rfl, fun _ _ => rfl⟩
  mul_mem' := fun {a b} ha hb => ⟨by
      show a (b y) = y; rw [hb.1, ha.1], fun x hx => by
      show a (b x) = x; rw [hb.2 x hx, ha.2 x hx]⟩
  inv_mem' := fun {a} ha => ⟨by
      show a⁻¹ y = y
      conv_lhs => rw [← ha.1]
      exact resBas_inv_mul a y, fun x hx => by
      show a⁻¹ x = x
      conv_lhs => rw [← ha.2 x hx]
      exact resBas_inv_mul a x⟩

theorem resLocC_main : InertiaConjugationActsByPower := by
  intro p _ kk K _ _ _ _ Om _ _ hAC hAlg om Q l io ep y S' hl hlp ka hka w τ M hnorm hτw hτ σ hσH hσI
  have : Fact l.Prime := ⟨hl⟩
  have hinj : Function.Injective ((algebraMap K Om).comp (algebraMap kk K)) := RingHom.injective _
  have : CharP Om p := charP_of_injective_ringHom hinj p
  have : IsAlgClosed Om := hAC
  set L1 : IntermediateField K Om := IntermediateField.adjoin K (kO Om p ∪ {y}) with hL1
  have hfix : ∀ g : Om ≃ₐ[K] Om, FixesRootAndConstants p y g → ∀ x ∈ L1, g x = x := by
    intro g hg
    refine resLocB_fix_adjoin g _ ?_
    rintro z (hz | hz)
    · exact hg.2 z hz
    · rw [Set.mem_singleton_iff.1 hz]; exact hg.1
  have hAC1 : IsAlgClosure L1 Om := ⟨hAC, Algebra.IsAlgebraic.tower_top (K := K) L1⟩
  have hl0 : (l : Om) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff Om p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hl).1 h).symm
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_natCast_ne_zero₂ (k := Om) hl0
  have hζk : ζ ∈ kO Om p := mem_kO_of_pow_prime_eq_one hl hlp hζ.pow_eq_one
  have hζL : ζ ∈ L1 := IntermediateField.subset_adjoin K _ (Or.inl hζk)
  have hζL' : IsPrimitiveRoot (⟨ζ, hζL⟩ : L1) l := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  have hres : ∀ s : Om ≃ₐ[L1] Om, FixesRootAndConstants p y (s.restrictScalars K) := by
    intro s
    refine ⟨s.commutes ⟨y, IntermediateField.subset_adjoin K _ (Or.inr rfl)⟩, fun x hx => ?_⟩
    exact s.commutes ⟨x, IntermediateField.subset_adjoin K _ (Or.inl hx)⟩
  have hka1 : ka 1 = 0 := by
    have := hka.2.1 1 1 ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ => rfl⟩
    rw [mul_one] at this
    exact (add_eq_left.1 this.symm)
  let χ : (Om ≃ₐ[L1] Om) →* Multiplicative (ZMod l) :=
    { toFun := fun s => Multiplicative.ofAdd (ka (s.restrictScalars K))
      map_one' := by
        show Multiplicative.ofAdd (ka ((1 : Om ≃ₐ[L1] Om).restrictScalars K)) = 1
        have : (1 : Om ≃ₐ[L1] Om).restrictScalars K = 1 := by ext; rfl
        rw [this, hka1]; rfl
      map_mul' := fun s t => by
        show Multiplicative.ofAdd (ka ((s * t).restrictScalars K)) =
          Multiplicative.ofAdd (ka (s.restrictScalars K)) * Multiplicative.ofAdd (ka (t.restrictScalars K))
        have : (s * t).restrictScalars K = s.restrictScalars K * t.restrictScalars K := by ext; rfl
        rw [this, hka.2.1 _ _ (hres s) (hres t)]; rfl }
  obtain ⟨E, hEfin, hE⟩ := hka.2.2.1
  classical
  let sE : Finset Om := Finset.image (fun i => ((Module.finBasis K E i : E) : Om)) Finset.univ
  have hχ : ∃ s : Finset Om, ∀ s' : Om ≃ₐ[L1] Om, (∀ a ∈ s, s' a = a) → χ s' = 1 := by
    refine ⟨sE, fun s' hs' => ?_⟩
    show Multiplicative.ofAdd (ka (s'.restrictScalars K)) = 1
    rw [hE _ (resLocC_fix_basis E _ fun i => hs' _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    rfl
  obtain ⟨W, hW0, ⟨F', hF'⟩, hWσ⟩ := kummerTheoryOrderDividing_holds L1 Om hAC1 l hl.one_lt.le ⟨ζ, hζL⟩ hζL' χ hχ
  have hact : ∀ x : Om ≃ₐ[K] Om, FixesRootAndConstants p y x → x W = ζ ^ (ka x).val * W := by
    intro x hx
    let xL : Om ≃ₐ[L1] Om := { x with commutes' := fun c => hfix x hx c c.2 }
    have h1 : xL.restrictScalars K = x := by ext; rfl
    have := hWσ xL
    have h2 : χ xL = Multiplicative.ofAdd (ka x) := by
      show Multiplicative.ofAdd (ka (xL.restrictScalars K)) = _
      rw [h1]
    rw [h2] at this
    exact this
  have := hAlg
  set A := τ * σ * τ⁻¹ with hAdef
  have hA : FixesRootAndConstants p y A := hnorm σ hσH
  have eA := hact A hA
  have eS := hact σ hσH
  have hFL : W ^ l ∈ L1 := by rw [← hF']; exact F'.2
  have hσF : σ (W ^ l) = W ^ l := hfix σ hσH _ hFL
  have hAF : A (W ^ l) = W ^ l := hfix A hA _ hFL
  have hconj : ∀ z, σ (τ⁻¹ z) = τ⁻¹ (A z) := fun z => by
    rw [hAdef]; simp only [AlgEquiv.mul_apply]; rw [resBas_inv_mul]
  have hσF' : σ (τ⁻¹ (W ^ l)) = τ⁻¹ (W ^ l) := by rw [hconj, hAF]
  have hW'0 : τ⁻¹ W ≠ 0 := by
    intro h; apply hW0; rw [← resBas_mul_inv τ W, h, map_zero]
  set r := τ⁻¹ W / W with hrdef
  have hr0 : r ≠ 0 := div_ne_zero hW'0 hW0
  have hrl : r ^ l = τ⁻¹ (W ^ l) / W ^ l := by rw [hrdef, div_pow, map_pow]
  have hσrl : σ (r ^ l) = r ^ l := by rw [hrl, map_div₀, hσF, hσF']
  have hξ : (σ r / r) ^ l = 1 := by rw [div_pow, ← map_pow, hσrl, div_self (pow_ne_zero _ hr0)]
  have hξk := mem_kO_of_pow_prime_eq_one hl hlp hξ
  have hτ' : ∀ a, τ⁻¹ a ∈ w ↔ a ∈ w := fun a => by rw [← hτw (τ⁻¹ a), resBas_mul_inv]
  have hvF : w.valuation (τ⁻¹ (W ^ l)) = w.valuation (W ^ l) := resLocA_val w τ⁻¹ hτ' _
  have hv0 : w.valuation (W ^ l) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hW0)
  have hu : w.valuation (r ^ l) = 1 := by rw [hrl, map_div₀, hvF, div_self hv0]
  have hrw : r ∈ w := (valuationSubring_pow_mem_iff w hl.ne_zero r).1 ((w.valuation_le_one_iff _).1 hu.le)
  have hrw' : r⁻¹ ∈ w := (valuationSubring_pow_mem_iff w hl.ne_zero r⁻¹).1
    ((w.valuation_le_one_iff _).1 (by rw [inv_pow, map_inv₀, hu, inv_one]))
  have hv1 := resLocB_val_one_of_mem w hr0 hrw hrw'
  have hσr : σ r = r := resLocB_fix w σ hσI hv1 hξk
  have hσW' : σ (τ⁻¹ W) = τ⁻¹ ζ ^ (ka A).val * τ⁻¹ W := by rw [hconj, eA, map_mul, map_pow]
  have hσW'2 : σ (τ⁻¹ W) = ζ ^ (ka σ).val * τ⁻¹ W := by
    have e : τ⁻¹ W = r * W := by rw [hrdef, div_mul_cancel₀ _ hW0]
    rw [e, map_mul, hσr, eS]; ring
  have h1 : τ⁻¹ ζ ^ (ka A).val = ζ ^ (ka σ).val := mul_right_cancel₀ hW'0 (hσW'.symm.trans hσW'2)
  have h2 : ζ ^ (ka A).val = ζ ^ (M * (ka σ).val) := by
    have := congrArg τ h1
    rw [map_pow, resBas_mul_inv, map_pow, hτ ζ hζk, ← pow_mul] at this
    exact this
  have h3 : (ka A).val % l = (M * (ka σ).val) % l := by
    refine hζ.pow_inj (Nat.mod_lt _ hl.pos) (Nat.mod_lt _ hl.pos) ?_
    rw [← pow_eq_pow_mod (ka A).val hζ.pow_eq_one, ← pow_eq_pow_mod (M * (ka σ).val) hζ.pow_eq_one]
    exact h2
  have h4 : (((ka A).val : ℕ) : ZMod l) = ((M * (ka σ).val : ℕ) : ZMod l) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 h3
  rw [ZMod.natCast_zmod_val] at h4
  rw [h4]; push_cast; rw [ZMod.natCast_zmod_val]

end LocC

end LFunctionModPrime
end G
end PadicSections
