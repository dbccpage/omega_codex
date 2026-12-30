import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
import Gln.AnabelianGeometry.Foundations.Curves.Residues.ExactDifferentialDivisor
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.Reciprocity
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.TraceInTower
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldCharacters.Part01

noncomputable section
open scoped Classical
namespace PadicSections.G
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ BoundedPoleProjection FunctionFieldResidues₂ ResidueLogDerivSum

theorem exists_addChar_of_trace {ka L R : Type} [Field ka] [Finite ka] [Field L] [CommMonoid R] (p : ℕ) [hp : Fact p.Prime]
    [CharP ka p] (j : ka →+* L) (ψ₀ : AddChar L R) (h : ψ₀ 1 ≠ 1) : ∃ ψ : AddChar ka R, ψ⁻¹ ≠ 1 ∧
      ∀ z (n : ℕ), (n : ka) = ∑ i ∈ Finset.range (Nat.log p (Nat.card ka)), z ^ (p ^ i) → ψ z = ψ₀ n := by
  let T : ka →+ ka := AddMonoidHom.mk' (fun z => ∑ i ∈ Finset.range (Nat.log p (Nat.card ka)), z ^ (p ^ i))
    fun a b => by simp only [add_pow_char_pow, Finset.sum_add_distrib]
  have h2 : ∀ z (n : ℕ), (n : ka) = ∑ i ∈ Finset.range (Nat.log p (Nat.card ka)), z ^ (p ^ i) →
      ψ₀.compAddMonoidHom (j.toAddMonoidHom.comp T) z = ψ₀ n := fun z n hn => by
    show ψ₀ (j (∑ i ∈ Finset.range (Nat.log p (Nat.card ka)), z ^ (p ^ i))) = _
    rw [← hn, map_natCast]
  refine ⟨_, fun e => h ?_, h2⟩
  let := ZMod.algebra ka p
  have : Module.Finite (ZMod p) ka := Module.Finite.of_finite
  obtain ⟨z, hz⟩ := Algebra.trace_surjective (ZMod p) ka 1
  have hc : Nat.card ka = Nat.card (ZMod p) ^ Module.finrank (ZMod p) ka := Module.natCard_eq_pow_finrank
  have h3 := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) ka z
  rw [Nat.card_zmod] at hc h3
  have := h2 z 1 (by rw [hc, Nat.log_pow hp.out.one_lt, ← h3, hz, map_one, Nat.cast_one])
  rw [inv_eq_one.1 e, Nat.cast_one] at this
  exact this.symm

theorem artinSchreier_local_form : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.A0 := by
  rintro l p _ ka K _ _ _ ⟨hp, -, _, _, hK⟩ pi M φ y ψ₀ η hpi hM hδ hy hψ hη
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  have hB := base_holds ka K hK
  obtain ⟨τ, hτ⟩ := exists_res hK
  obtain ⟨g, K0, om, hW, hom, hK0⟩ := ExactWeilDifferential.diff p hK hτ φ hδ
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_addChar_of_trace p ((algebraMap K (HE.Cl K)).comp (algebraMap ka K)) ψ₀ hψ
  obtain ⟨E, hE0, hE⟩ := pole hB φ
  have hM' : ∀ v ∉ M, φ ∈ v.1 := fun v hv => by_contra fun e => hv ((hM v).2 e)
  have hon : ∀ a : B.HPlace ka K → ℤ, (∀ v ∈ M, 1 ≤ a v) → ∃ m : B.HDiv ka K, 0 ≤ m ∧ m.support = M ∧
      ∀ v ∈ M, m v = a v := fun a ha => by
    refine ⟨Finsupp.onFinset M (fun w => if w ∈ M then a w else 0) fun w hw => by
      by_contra e; simp [e] at hw, fun v => ?_, ?_, fun v hv => by simp [hv]⟩
    · by_cases hv : v ∈ M
      · have := ha v hv
        simp only [Finsupp.onFinset_apply, if_pos hv, Finsupp.coe_zero, Pi.zero_apply]; omega
      · simp [hv]
    · ext v
      by_cases hv : v ∈ M
      · have := ha v hv
        simp only [Finsupp.mem_support_iff, Finsupp.onFinset_apply, hv, if_true, iff_true]; omega
      · simp [hv]
  obtain ⟨m, hm0, hms, hm⟩ := hon (fun v => 2 * (E v + 1)) fun v _ => by have := hE0 v; omega
  let h : B.HDiv ka K → (PadicAlgCl l)ˣ := fun D =>
    ψ.toMonoidHom.toHomUnits (Multiplicative.ofAdd (la M φ D))
  have hv : ∀ D, (h D : PadicAlgCl l) = ψ (la M φ D) := fun _ => rfl
  have hh : ∀ D D', h (D + D') = h D * h D' := fun D D' => by
    simp only [h, residueSum_add_divisor, ofAdd_add, map_mul]
  have hn : ∀ D, h D ^ p = 1 := fun D => Units.ext (by
    rw [Units.val_pow_eq_pow_val, hv, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero,
      zero_mul, AddChar.map_zero_eq_one, Units.val_one])
  have hk : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ m.support, Og v (a - 1) (m v)) → h D = 1 := fun a D a0 hD ha => Units.ext (by
    rw [hv, key hτ hB.1 M (fun _ => 1) (fun v => E v + 1) D a0 (fun v hv => ?_) fun v hv => ⟨hM' v hv, hD v⟩]
    · simp
    · have := hE0 v
      refine ⟨by omega, by simpa using zero, mono (hE v) (by omega), ?_⟩
      rw [mul_one, ← hm v hv]; exact ha v (hms ▸ hv))
  have hap := rayClassIdeleChar_eq_of_isDivisorOfMulIdele hB pi hpi m hm0 h hh hk
  generalize rayClassIdeleChar hB pi hpi m hm0 h hh hk = c at hap
  have h0 := divisor_map_zero_eq_one_of_map_add h hh
  let ζ : (PadicAlgCl l)ˣ := ψ₀.toMonoidHom.toHomUnits (Multiplicative.ofAdd 1)
  have hζ' : ∀ n : ℕ, ((ζ ^ n : (PadicAlgCl l)ˣ) : PadicAlgCl l) = ψ₀ n := fun n => by
    rw [Units.val_pow_eq_pow_val, ← nsmul_one, AddChar.map_nsmul_eq_pow]; rfl
  have hζ : ζ ^ p = 1 := Units.ext (by rw [hζ', CharP.cast_eq_zero]; simp)
  have hη' : ∀ g, (η g : PadicAlgCl l) = ψ₀ ((artinSchreierShift p φ y hy g).val : ℕ) := fun g => by
    rw [hη, sub_eq_of_eq_add' (galois_apply_eq_add_artinSchreierShift p φ y hy g)]
  have eη : η = artinSchreierChar p φ y hy ζ hζ := MonoidHom.ext fun g => Units.ext ((hη' g).trans (hζ' _).symm)
  refine ⟨g, K0, om, ψ⁻¹, m, c, ⟨hK, hW, hψ1, hpi⟩, fun V δ => hK0 V _ δ (hpi V),
    ⟨hm0, ⟨p, hp.pos, fun x => ?_⟩, ?_, fun x hx => ?_⟩, hms.subset,
    ⟨eη ▸ artinSchreierChar_open, fun w hw hwM i hi => ?_, fun x hx g hg => ?_⟩, fun u k hu => ?_⟩
  · obtain ⟨a, ha0, hga⟩ := exists_ne_zero_isOneModModulus hB pi hpi m hm0 x
    obtain ⟨D, hD⟩ := exists_isDivisorOfMulIdele hB x a ha0
    rw [hap x a D ha0 hga hD]
    exact hn D
  · rintro x ⟨b, hc⟩
    have e : ∀ v, ((((b⁻¹ : Kˣ) : K)) * ((x : B.HPlace ka K → Kˣ) v : K)) = 1 := fun v => by
      rw [hc v]; simp
    rw [hap x _ 0 (Units.ne_zero _) (fun v _ => by rw [e v]; simp [Og]) (fun V t ht => by rw [e V]; simp), h0]
  · have hle : UnitIdelesOneModDivisor m ≤ c.ker := by
      refine (Subgroup.closure_le _).2 fun y hy => ?_
      rw [SetLike.mem_coe, MonoidHom.mem_ker, hap y 1 0 one_ne_zero
          (fun v _ => by rw [one_mul]; exact hy.2 v) (fun V t ht => by rw [one_mul, hy.1 V]; simp), h0]
    exact MonoidHom.mem_ker.1 (hle hx)
  · rw [eη]
    refine artinSchreierChar_inert w (artinSchreierChar_int hp.two_le hy w ?_) i hi
    show φ ∈ HE.below w
    by_cases hb : HE.below w = ⊤
    · rw [hb]; exact ValuationSubring.mem_top _
    · have hka : ∀ c' : ka, algebraMap ka K c' ∈ HE.below w := by
        intro c'
        have := Fintype.ofFinite ka
        refine mem_valuationSubring_of_pow_eq_self₆ (HE.below w) (N := Fintype.card ka) (Fintype.one_lt_card) ?_
        rw [← map_pow, FiniteField.pow_card]
      exact hM' ⟨HE.below w, hka, hb⟩ fun e => hwM _ e rfl
  · rw [hap _ 1 (Finsupp.single x 1) one_ne_zero (fun v hv => ?_) (fun V t ht => ?_)]
    · apply Units.ext
      rw [hη', hv, ← hψ2 _ _ (absoluteTraceTower_holds p hp ka K hK x φ (hM' x hx) _
        (asSh_holds p hp ka K hK φ y hy x (of_mem (hM' x hx)) g hg _ (galois_apply_eq_add_artinSchreierShift p φ y hy g)))]
      simp [la, hx]
    · rw [piE_apply₂, Finsupp.single_eq_of_ne fun e => hx (by rw [← hms, ← e]; exact hv)]; simp [Og]
    · rw [piE_apply₂, one_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, valuation_eq_of_isUnif₁₆ V (hpi V) ht]
  · have hu1 : ∀ v ∈ M, Og v (ideleComponentFamily u v - 1) (k v) ∧ Og v φ (1 - 2 * k v) := fun v hv => by
      have := hu v; rwa [if_pos hv] at this
    have hu2 : ∀ v ∉ M, ideleComponentFamily u v = 1 := fun v hv => by
      have := hu v; rwa [if_neg hv] at this
    have hk1 : ∀ v ∈ M, 1 ≤ k v := fun v hv => by_contra fun e =>
      (hM v).1 hv (mem (hB.1 v) (mono (hu1 v hv).2 (by omega)))
    have hm1 : ∀ v, 0 ≤ m v := hm0
    obtain ⟨m', hm0', hms', hm'⟩ := hon (fun v => m v + 2 * k v) fun v hv => by
      have := hm1 v; have := hk1 v hv; omega
    obtain ⟨a, ha0, hga⟩ := exists_ne_zero_isOneModModulus hB pi hpi m' hm0' u
    obtain ⟨D, hD⟩ := exists_isDivisorOfMulIdele hB u a ha0
    have e : (fun v => ideleComponentFamily u v - 1) = ∑ v ∈ M, Pi.single v (ideleComponentFamily u v - 1) := by
      funext w
      by_cases hw : w ∈ M
      · simp [Finset.sum_apply, Pi.single_apply, hw]
      · simp [Finset.sum_apply, Pi.single_apply, hw, hu2 w hw]
    rw [hap u a D ha0 (fun v hv => ?_) hD, hv, AddChar.inv_apply, e, map_sum,
      key hτ hB.1 M (ideleComponentFamily u) k D ha0 (fun v hv => ⟨hk1 v hv, (hu1 v hv).1, (hu1 v hv).2, ?_⟩)
        fun v hv => ⟨hM' v hv, fun t ht => ?_⟩]
    · simp only [hom]
    · have := hm1 v; have := hm' v hv
      exact mono (hga v (hms' ▸ hv)) (by omega)
    · have := hD v t ht
      rwa [show ((u : B.HPlace ka K → Kˣ) v : K) = 1 from hu2 v hv, mul_one] at this
    · rw [hms] at hv
      have := hk1 v hv; have := hm' v hv
      exact mono (hga v (hms' ▸ hv)) (by omega)
end PadicSections.G
