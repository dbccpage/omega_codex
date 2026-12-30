import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.UnramifiedCompositum.Transport

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace TameExtensionRoots

open IntermediateFieldPreimage TameExtensionGenerators

variable {F : Type} [Field F]

theorem pow_mod_of {M : Type*} [Monoid M] {z : M} {n : ℕ} (h : z ^ n = 1) (a : ℕ) :
    z ^ a = z ^ (a % n) := by
  conv_lhs => rw [← Nat.div_add_mod a n]
  rw [pow_add, pow_mul, h, one_pow, one_mul]

theorem mem_kSet_of_pow_eq_one₃ {K : Type} [Field K] (p n : ℕ) (hn : 0 < n) (hc : Nat.Coprime p n)
    (z : HE.Cl K) (hz : z ^ n = 1) : z ∈ HE.kSet (K := K) p := by
  refine ⟨Nat.totient n, Nat.totient_pos.2 hn, ?_⟩
  have hm : p ^ Nat.totient n % n = 1 % n := Nat.ModEq.pow_totient hc
  rw [pow_mod_of hz, hm, ← pow_mod_of hz, pow_one]

theorem chosenElement_ne : (HE.ratFuncVariableInClosure (F := F)) ≠ 0 := by
  simp [HE.ratFuncVariableInClosure, RatFunc.X_ne_zero]

theorem chosenElement_mem₂ (p : ℕ) : (HE.ratFuncVariableInClosure (F := F)) ∈ HE.kz (F := F) p :=
  IntermediateField.algebraMap_mem _ _

theorem constantSet_le_constantExtension (p : ℕ) {x : HE.Cl (RatFunc F)} (hx : x ∈ HE.kSet (K := RatFunc F) p) :
    x ∈ HE.kz (F := F) p :=
  IntermediateField.subset_adjoin _ _ hx

theorem inert_root (p : ℕ) [Fact p.Prime] [CharP (HE.Cl (RatFunc F)) p] (n : ℕ) (hn : 0 < n)
    (hc : Nat.Coprime p n) (w : ValuationSubring (HE.Cl (RatFunc F)))
    (hw : w.valuation (HE.ratFuncVariableInClosure (F := F)) = 1) (g : HE.GK (RatFunc F))
    (hfix : ∀ x ∈ HE.kz (F := F) p, g x = x) (hin : HE.InertAt g w)
    (r : HE.Cl (RatFunc F)) (hr : r ^ n = HE.ratFuncVariableInClosure) : g r = r := by
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hr; exact chosenElement_ne hr.symm
  have hvr : w.valuation r = 1 := by
    have h1 : w.valuation r ^ n = 1 := by rw [← map_pow, hr, hw]
    rcases lt_trichotomy (w.valuation r) 1 with h | h | h
    · exact absurd h1 (pow_lt_one₀ zero_le' h hn.ne').ne
    · exact h
    · exact absurd h1 (one_lt_pow₀ h hn.ne').ne'
  have hs : (g r) ^ n = HE.ratFuncVariableInClosure := by rw [← map_pow, hr, hfix _ (chosenElement_mem₂ p)]
  set ζ := g r / r with hζdef
  have hgr : g r = ζ * r := by rw [hζdef, div_mul_cancel₀ _ hr0]
  have hζn : ζ ^ n = 1 := by rw [hζdef, div_pow, hs, hr, div_self chosenElement_ne]
  have hrw : r ∈ w := (w.valuation_le_one_iff r).1 hvr.le
  have hlt := hin.2 r hrw
  rw [hgr, show ζ * r - r = (ζ - 1) * r by ring, map_mul, hvr, mul_one] at hlt
  by_contra hne
  have hx0 : ζ - 1 ≠ 0 := by
    intro h; apply hne; rw [hgr, sub_eq_zero.1 h, one_mul]
  obtain ⟨k, hk, hkz⟩ := mem_kSet_of_pow_eq_one₃ p n hn hc ζ hζn
  have hxk : (ζ - 1) ^ (p ^ k) = ζ - 1 := by rw [sub_pow_char_pow, hkz, one_pow]
  have hpk : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hpk1 : p ^ k - 1 ≠ 0 := by
    have : 1 < p ^ k := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
    omega
  have h1 : (ζ - 1) ^ (p ^ k - 1) = 1 := by
    have := pow_sub_one_mul hpk (ζ - 1)
    rw [hxk] at this
    exact mul_right_cancel₀ hx0 (this.trans (one_mul _).symm)
  have h2 : w.valuation (ζ - 1) ^ (p ^ k - 1) = 1 := by rw [← map_pow, h1, map_one]
  exact absurd h2 (pow_lt_one₀ zero_le' hlt hpk1).ne

theorem root_mem (p : ℕ) [Fact p.Prime] [CharP (HE.Cl (RatFunc F)) p]
    (P : ValuationSubring (HE.Cl (RatFunc F)) → Prop)
    (hP : ∀ w, P w → w.valuation (HE.ratFuncVariableInClosure (F := F)) = 1)
    (n : ℕ) (hn : 0 < n) (hpn : ¬ p ∣ n) (y : HE.Cl (RatFunc F)) (hy : y ^ n = HE.ratFuncVariableInClosure) :
    y ∈ gen p P := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpn
  let K := HE.kz (F := F) p
  let zk : K := ⟨HE.ratFuncVariableInClosure, chosenElement_mem₂ p⟩
  let f : K[X] := X ^ n - C zk
  have hf0 : f ≠ 0 := X_pow_sub_C_ne_zero hn zk
  have hroot : ∀ r : HE.Cl (RatFunc F), r ∈ f.rootSet (HE.Cl (RatFunc F)) ↔ r ^ n = HE.ratFuncVariableInClosure := by
    intro r
    rw [mem_rootSet_of_ne hf0]
    simp [f, zk, sub_eq_zero]
  let E := IntermediateField.adjoin K (f.rootSet (HE.Cl (RatFunc F)))
  have hspl : (f.map (algebraMap K (HE.Cl (RatFunc F)))).Splits := IsAlgClosed.splits _
  haveI : f.IsSplittingField K E := IntermediateField.adjoin_rootSet_isSplittingField hspl
  have hnK : (n : K) ≠ 0 := by
    intro h
    have : (n : HE.Cl (RatFunc F)) = 0 := by
      have := congrArg (algebraMap K (HE.Cl (RatFunc F))) h; simpa using this
    exact hpn ((CharP.cast_eq_zero_iff _ p n).1 this)
  have hzk : zk ≠ 0 := fun h => chosenElement_ne (congrArg Subtype.val h)
  have hsep : f.Separable := separable_X_pow_sub_C zk hnK hzk
  haveI : FiniteDimensional K E := Polynomial.IsSplittingField.finiteDimensional E f
  haveI : IsGalois K E := IsGalois.of_separable_splitting_field hsep
  have hsc : ∀ (σ : E ≃ₐ[K] E) (r : HE.Cl (RatFunc F)) (hr : r ∈ f.rootSet (HE.Cl (RatFunc F))),
      ∃ a : K, a ^ n = 1 ∧ σ ⟨r, IntermediateField.subset_adjoin K _ hr⟩ =
        algebraMap K E a * ⟨r, IntermediateField.subset_adjoin K _ hr⟩ := by
    intro σ r hr
    have hrn := (hroot r).1 hr
    have hr0 : r ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hrn; exact chosenElement_ne hrn.symm
    set x : E := ⟨r, IntermediateField.subset_adjoin K _ hr⟩ with hxdef
    have hxn : x ^ n = algebraMap K E zk := Subtype.ext (by simp [x, hrn, zk])
    have hsn : ((σ x : E) : HE.Cl (RatFunc F)) ^ n = HE.ratFuncVariableInClosure := by
      have h' : (σ x) ^ n = algebraMap K E zk := by rw [← map_pow, hxn, σ.commutes]
      have := congrArg Subtype.val h'
      simpa [zk] using this
    set ζ := ((σ x : E) : HE.Cl (RatFunc F)) / r with hζdef
    have hζn : ζ ^ n = 1 := by rw [hζdef, div_pow, hsn, hrn, div_self chosenElement_ne]
    have hζK : ζ ∈ K := constantSet_le_constantExtension p (mem_kSet_of_pow_eq_one₃ p n hn hc ζ hζn)
    refine ⟨⟨ζ, hζK⟩, Subtype.ext (by simpa using hζn), Subtype.ext ?_⟩
    simp [x, ζ, div_mul_cancel₀ _ hr0]
  have hext : ∀ σ τ : E ≃ₐ[K] E, (∀ r (hr : r ∈ f.rootSet (HE.Cl (RatFunc F))),
      σ ⟨r, IntermediateField.subset_adjoin K _ hr⟩ = τ ⟨r, IntermediateField.subset_adjoin K _ hr⟩) →
      σ = τ := by
    intro σ τ h
    have := IntermediateField.algHom_ext_of_eq_adjoin K (S := E) (K := E) rfl
      (φ₁ := σ.toAlgHom) (φ₂ := τ.toAlgHom) (fun x hx => h x hx)
    exact AlgEquiv.ext fun x => DFunLike.congr_fun this x
  have hcomm : ∀ σ τ : E ≃ₐ[K] E, σ * τ = τ * σ := by
    intro σ τ
    apply hext
    intro r hr
    obtain ⟨a, -, ha⟩ := hsc σ r hr
    obtain ⟨b, -, hb⟩ := hsc τ r hr
    simp only [AlgEquiv.mul_apply, ha, hb, map_mul, AlgEquiv.commutes]
    ring
  have hpow : ∀ σ : E ≃ₐ[K] E, σ ^ n = 1 := by
    intro σ; apply hext; intro r hr
    obtain ⟨a, han, ha⟩ := hsc σ r hr
    set x : E := ⟨r, IntermediateField.subset_adjoin K _ hr⟩ with hxdef
    have hm : ∀ m : ℕ, (σ ^ m) x = algebraMap K E a ^ m * x := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, AlgEquiv.mul_apply, ha, map_mul, AlgEquiv.commutes, ih, pow_succ]; ring
    rw [hm n, ← map_pow, han, map_one, one_mul, AlgEquiv.one_apply]
  have hcop : Nat.Coprime (Module.finrank K E) p := by
    rw [← IsGalois.card_aut_eq_finrank]
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun hd => ?_)
    obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p hd
    exact hpn (hσ ▸ orderOf_dvd_of_pow_eq_one (hpow σ))
  have hram : ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → P w →
      ∀ g : HE.GK (RatFunc F), (∀ x ∈ HE.kz (F := F) p, g x = x) → HE.InertAt g w →
        ∀ x ∈ E, g x = x := by
    intro w _ hPw g hfix hin
    let Fx : IntermediateField K (HE.Cl (RatFunc F)) :=
      { (g.toRingEquiv.toRingHom).eqLocusField (RingHom.id _) with
        algebraMap_mem' := fun k => hfix _ k.2 }
    have hle : E ≤ Fx := IntermediateField.adjoin_le_iff.2 fun r hr =>
      inert_root p n hn hc w (hP w hPw) g hfix hin r ((hroot r).1 hr)
    exact fun x hx => hle hx
  have hyE : y ∈ E := IntermediateField.subset_adjoin K _ ((hroot y).2 hy)
  exact (le_iSup (fun E : {E : IntermediateField (HE.kz (F := F) p) (HE.Cl (RatFunc F)) //
      FiniteDimensional (HE.kz (F := F) p) E ∧ IsGalois (HE.kz (F := F) p) E ∧
      Group.IsSolvable (E ≃ₐ[HE.kz (F := F) p] E) ∧
      Nat.Coprime (Module.finrank (HE.kz (F := F) p) E) p ∧
      ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → P w →
        ∀ g : HE.GK (RatFunc F), (∀ x ∈ HE.kz (F := F) p, g x = x) → HE.InertAt g w →
          ∀ x ∈ E.1, g x = x} => E.1.restrictScalars (RatFunc F))
    ⟨E, inferInstance, inferInstance, Group.isSolvable_of_comm hcomm, hcop, hram⟩) hyE

end TameExtensionRoots
end G
end PadicSections
