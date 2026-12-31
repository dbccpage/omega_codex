import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Regular
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Kummer
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Cartier
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Hasse

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y : X.Cover} {v z : ValuationSubring X.Ω} {g n : ℕ}
  {s f : X.Ω} {γ : X.Galois}

namespace Ordinary

structure IsIntegers (Y : X.Cover) (v : ValuationSubring X.Ω) {O : Type} [CommRing O] [IsLocalRing O]
    (ι : O →+* X.Ω) : Prop where
  injective : Function.Injective ι
  mem_cover : ∀ a, ι a ∈ Y ⊔ X.geometric
  mem : ∀ a, ι a ∈ v
  surjective : ∀ {f}, f ∈ Y ⊔ X.geometric → f ∈ v → ∃ a, ι a = f
  mem_maximalIdeal : ∀ {a}, a ∈ maximalIdeal O ↔ ι a ∈ v.nonunits

theorem isIntegers (Y : X.Cover) (v : ValuationSubring X.Ω) :
    IsIntegers Y v ((algebraMap _ X.Ω).comp (integers X Y v).subtype) where
  injective := Subtype.val_injective.comp Subtype.val_injective
  mem_cover a := a.1.2
  mem a := a.2
  surjective hf hv := ⟨⟨⟨_, hf⟩, hv⟩, rfl⟩
  mem_maximalIdeal {a} := by
    rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
      ValuationSubring.mem_nonunits_iff_or]
    exact or_congr Subtype.ext_iff Iff.rfl

theorem isCartierOperator {O κ : Type} [CommRing O] [IsLocalRing O] [Field κ] [IsAlgClosed κ] [CharP κ p]
    [Algebra κ (ResidueField O)] (hC : CartierStep) (hκ : IsCurve κ (ResidueField O))
    {d : Derivation ℤ O O} {t : O} (ht : d t = 1) {ψ : O → Ω[ResidueField O⁄κ]} {ω : Ω[ResidueField O⁄κ]}
    (hψ : ∀ a, ψ a = residue O a • ω) (hs : Function.Surjective ψ)
    (h₀ : ∀ {a}, ψ a = 0 ↔ a ∈ maximalIdeal O)
    (hd : ∀ f, ψ (d f) = KaehlerDifferential.D κ _ (residue O f)) :
    ∃ (φ : O →+ Ω[ResidueField O⁄κ]) (C : _), (∀ a, φ a = ψ a) ∧ IsCartierOperator p d t φ C ∧
      ∀ ω ∈ regular κ (ResidueField O), C ω ∈ regular κ (ResidueField O) := by
  obtain ⟨C, h₁, h₂, h₃, h₄⟩ := hC p κ _ hκ
  have mul (a b : O) : ψ (a * b) = residue O a • ψ b := by rw [hψ, hψ, map_mul, mul_smul]
  refine ⟨.mk' ψ fun a b => by simp only [hψ, map_add, add_smul], C, fun _ => rfl,
    ⟨Nat.Prime.pos Fact.out, ht, hs, h₀, fun f h => ?_, ?_⟩, h₄⟩
  · simp only [AddMonoidHom.mk'_apply, mul_assoc, mul, hd, map_pow, h₁, h₂]
  · simp only [AddMonoidHom.mk'_apply, h₃, hd, residue_surjective.exists, implies_true]

theorem apply_mem_nonunits (hY : IsGoodAt X Y v g) (hγY : ∀ f ∈ Y, γ f ∈ Y) (hf : f ∈ Y ⊔ X.geometric)
    (hv : f ∈ v.nonunits) : γ f ∈ v.nonunits :=
  (mem_nonunits_of_mem_fibre (hY.unique γ) (apply_mem_sup_geometric hγY f hf)).1
    (apply_mem_nonunits_smul.2 hv)

variable (D : ResidueDisc Y v z)

theorem apply_derivation_mul (γ : X.Galois) (f : X.Ω) :
    γ (derivation D.coord f) * derivation D.coord (γ D.coord) = derivation D.coord (γ f) := by
  rw [apply_derivation,
    ← derivation_chain fun h => D.isParameter.transcendental ((isAlgebraic_apply_iff γ).1 h)]

namespace IsIntegers
variable {O M : Type} [CommRing O] [IsLocalRing O] [AddCommGroup M] {ι : O →+* X.Ω}
  (hι : IsIntegers Y v ι)
include hι

theorem exists_derivation : ∃ d : Derivation ℤ O O, ∀ a, ι (d a) = derivation D.coord (ι a) := by
  choose d hd using fun a => hι.surjective (D.derivation_mem_cover (hι.mem_cover a))
    ((v.valuation_le_one_iff _).1 ((D.valuation_derivation_le (hι.mem_cover a)).trans
      ((v.valuation_le_one_iff _).2 (hι.mem a))))
  exact ⟨.mk' (AddMonoidHom.mk' d fun a b => hι.injective (by simp [hd])).toIntLinearMap
    fun a b => hι.injective (by simp [hd]), hd⟩

variable {d : Derivation ℤ O O} {t : O} {φ : O →+ M} {C : M →+ M} (hC : IsCartierOperator p d t φ C)
  (hd : ∀ a, ι (d a) = derivation D.coord (ι a))
include hC hd

theorem exists_iterate_eq_zero (hf : f ∈ Y ⊔ X.geometric) (hv : f - 1 ∈ v.nonunits) {x : X.Ω}
    (hx : IsAlgebraic X.k x) {a : O} (ha : ι a = x * logDerivative D.coord f) : ∃ m, C^[m] (φ a) = 0 := by
  have := hι.injective.isDomain
  have := ι.charZero
  have hp : (p : X.Ω) ∈ v.nonunits := D.isPadic.natCast_mem_nonunits.2 dvd_rfl
  have lift {f : X.Ω} (hf : f ∈ Y ⊔ X.geometric) (hv : f ∈ v.nonunits) : ∃ a ∈ maximalIdeal O, ι a = f := by
    obtain ⟨a, rfl⟩ := hι.surjective hf (v.nonunits_subset hv)
    exact ⟨a, hι.mem_maximalIdeal.2 hv, rfl⟩
  obtain ⟨h, hh, hr⟩ := D.exists_approximate_primitive hf hv hx
  obtain ⟨m, hm⟩ := D.exists_pow_mul_mem_nonunits (natCast_mem _ p) hp hh
  obtain ⟨H, hH, eH⟩ := lift (mul_mem (pow_mem (natCast_mem _ p) m) hh) hm
  obtain ⟨r, hr, er⟩ := lift (sub_mem (hι.mem_cover a) (D.derivation_mem_cover hh)) (ha ▸ hr)
  rw [show φ a = φ (a - r) from hC.eq_iff.2 (by rwa [sub_sub_cancel])]
  refine ⟨m, hC.iterate_eq_zero (hι.mem_maximalIdeal.2 (by rwa [map_natCast])) (fun n b hb => ?_) hH
    (hι.injective (by simp [hd, eH, er]))⟩
  have e : ι (d^[n] b) = (derivation D.coord)^[n] (ι b) := Function.Semiconj.iterate_right hd n b
  obtain ⟨c, hc, ec⟩ := lift (div_mem (e ▸ hι.mem_cover _) (natCast_mem _ _))
    (D.hasse_mem_nonunits (hι.mem_cover b) (hι.mem_maximalIdeal.1 hb) n)
  refine ⟨c, hc, hι.injective ?_⟩
  rw [map_mul, map_natCast, ec, e, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

theorem reduction_eq_zero (ht : ι t = D.coord) (hY : IsGoodAt X Y v g) (hγ : γ ∈ X.geometric.fixingSubgroup)
    (hγY : ∀ f ∈ Y, γ f ∈ Y) (hl : ∃ l, ¬ p ∣ l ∧ γ ^ l ∈ Y.fixingSubgroup) {S : Set M}
    (hS : ∀ ω ∈ S, C ω ∈ S) (ho : ∀ b b', ι b' = γ (ι b) → φ (d b) ∈ S → φ (d b') = φ (d b))
    (hf : f ∈ Y ⊔ X.geometric) (hv : f - 1 ∈ v.nonunits) {x : X.Ω} (hx : IsAlgebraic X.k x) {a : O}
    (ha : ι a = x * logDerivative D.coord (γ f / f)) (haS : φ a ∈ S) : φ a = 0 := by
  obtain ⟨l, hpl, hl⟩ := hl
  have hW := apply_mem_sup_geometric hγY
  have hf₁ : v.valuation f = 1 := by simpa using v.valuation.map_one_add_of_lt (v.mem_nonunits_iff.1 hv)
  have hf₀ : f ≠ 0 := by rintro rfl; simp at hf₁
  obtain ⟨m, hm⟩ := hι.exists_iterate_eq_zero D hC hd (div_mem (hW f hf) hf) (by
    simpa [div_sub_one hf₀, v.mem_nonunits_iff, hf₁] using
      sub_mem (apply_mem_nonunits hY hγY (sub_mem hf (one_mem _)) hv) hv) hx ha
  obtain ⟨δ, hδ⟩ : ∃ δ : O →+* O, ∀ b, ι (δ b) = γ (ι b) := by
    choose δ hδ using fun b => hι.surjective (hW _ (hι.mem_cover b))
      ((hY.unique γ _ (hW _ (hι.mem_cover b))).1 (apply_mem_smul.2 (hι.mem b)))
    refine ⟨⟨⟨⟨δ, ?_⟩, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩, hδ⟩ <;> exact hι.injective (by simp [hδ])
  have conj (i : ℕ) : ι ((fun b => δ b * d (δ t))^[i] a) =
      x * (logDerivative D.coord ((γ ^ (i + 1)) f) - logDerivative D.coord ((γ ^ i) f)) := by
    induction i with
    | zero => simp [ha, logDerivative_div _ ((map_ne_zero γ).2 hf₀) hf₀]
    | succ i ih =>
      have e (j : ℕ) : logDerivative D.coord ((γ ^ (j + 1)) f) =
          γ (logDerivative D.coord ((γ ^ j) f)) * derivation D.coord (γ D.coord) := by
        rw [pow_succ', AlgEquiv.mul_apply, logDerivative, logDerivative, map_div₀, div_mul_eq_mul_div,
          apply_derivation_mul D γ (_ : X.Ω)]
      rw [Function.iterate_succ_apply', map_mul, hd, hδ, hδ, ih, ht, map_mul, map_sub,
        mem_fixingSubgroup_geometric.1 hγ x hx, mul_assoc, sub_mul, ← e, ← e]
  refine hC.eq_zero_of_sum_eq_zero δ (fun b hb => ?_) (fun b => hι.injective ?_) hS (fun b => ho _ _ (hδ b))
    (l := l) ?_ (fun i => (fun b => δ b * d (δ t))^[i] a) (fun i => by rw [Function.iterate_succ_apply'])
    ?_ haS hm
  · rw [hι.mem_maximalIdeal, hδ]
    exact apply_mem_nonunits hY hγY (hι.mem_cover b) (hι.mem_maximalIdeal.1 hb)
  · simp only [map_mul, hd, hδ, ht, apply_derivation_mul]
  · rwa [hι.mem_maximalIdeal, map_natCast, D.isPadic.natCast_mem_nonunits]
  · rw [← map_sum, ← φ.map_zero]
    refine congrArg φ (hι.injective ?_)
    simp only [map_sum, conj]
    rw [← Finset.mul_sum, Finset.sum_range_sub fun i => logDerivative D.coord ((γ ^ i) f),
      mem_iff_forall_fixed.1 hf _ (mem_fixingSubgroup_sup.2 ⟨hl, pow_mem hγ l⟩)]
    simp

end IsIntegers
end Ordinary

theorem logDerivative_mem_of_isNewOrdinary (hC : CartierStep) (hY : IsGoodAt X Y v g)
    (hD : HasResidueDiscs Y v) (D : ResidueDisc Y v z) (hγ : γ ∈ X.geometric.fixingSubgroup)
    (hγY : ∀ f ∈ Y, γ f ∈ Y) (hl : ∃ l, ¬ p ∣ l ∧ γ ^ l ∈ Y.fixingSubgroup) (ho : IsNewOrdinary X Y v γ)
    (hs : s ∈ X.universalCover) (hn : n ≠ 0) (hsn : s ^ n ∈ Y ⊔ X.geometric)
    (h₁ : s ^ n - 1 ∈ v.nonunits) : logDerivative D.coord (γ s / s) ∈ v := by
  have e : (γ s / s) ^ n = γ (s ^ n) / s ^ n := by rw [div_pow, map_pow]
  have hpow : (γ s / s) ^ n ∈ Y ⊔ X.geometric := e ▸ div_mem (apply_mem_sup_geometric hγY _ hsn) hsn
  have hL := logDerivative_mem (D.mem_cover D.coord_mem) hn hpow
  by_contra hv
  obtain ⟨ε, hε, hεv, hunit⟩ : ∃ ε : X.Ω, IsAlgebraic X.k ε ∧ ε ∈ v.nonunits ∧
      v.valuation (ε * logDerivative D.coord (γ s / s)) = 1 := by
    obtain ⟨ε, hε⟩ := D.exists_valuation_eq (inv_mem hL)
    rw [← v.valuation_le_one_iff, not_le] at hv
    refine ⟨ε, mem_algebraicClosure_iff.1 ε.2, ?_, ?_⟩
    · rw [v.mem_nonunits_iff, ← hε, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hv
    · rw [map_mul, ← hε, map_inv₀, inv_mul_cancel₀ (zero_lt_one.trans hv).ne']
  have hmul : ε * logDerivative D.coord (γ s / s) =
      ε * (n : X.Ω)⁻¹ * logDerivative D.coord (γ (s ^ n) / s ^ n) := by
    rw [← e, logDerivative_pow, mul_assoc, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)]
  have hι := Ordinary.isIntegers Y v
  obtain ⟨a, ha⟩ := hι.surjective (mul_mem (le_sup_right (a := Y) (mem_geometric_of_isAlgebraic hε)) hL)
    ((v.valuation_le_one_iff _).1 hunit.le)
  obtain ⟨d, hd⟩ := hι.exists_derivation D
  have := charP_primeClosure Y D.isPadic
  have := isAlgClosed_primeClosure Y D.isPadic
  have hform (b : integers X Y v) := D.reducedForm_derivation hY (f := b) (hd b)
  obtain ⟨φ, C, hφ, hC, hreg⟩ := Ordinary.isCartierOperator (p := p) hC hY.isCurve (d := d)
    (t := D.integralCoord) (hι.injective ((hd _).trans (derivation_self D.isParameter.transcendental)))
    (ψ := D.reducedForm) (fun _ => rfl) (D.reducedForm_surjective hY)
    (D.reducedForm_eq_zero.trans hι.mem_maximalIdeal.symm) hform
  have hexact (b : integers X Y v) := (hφ (d b)).trans (hform b)
  have h₀ := hι.reduction_eq_zero D hC hd rfl hY hγ hγY hl hreg
    (fun b b' h hb => (hexact b').trans ((ho b b' h (Set.mem_of_eq_of_mem (hexact b).symm hb)).trans
      (hexact b).symm)) hsn h₁
    (hε.mul (mem_algebraicClosure_iff.1 (natCast_mem X.constants n)).inv) (ha.trans hmul)
    (Set.mem_of_eq_of_mem (hφ a)
      (reducedForm_mem_regular hY hD D (div_mem (apply_mem_of_normal γ hs) hs) hn hpow hε hεv ha))
  exact (v.mem_nonunits_iff.1 (hι.mem_maximalIdeal.1 (hC.eq_zero_iff.1 h₀))).ne (ha ▸ hunit)

end MainClauses.AnabelianReciprocity.PadicSection.Forms
