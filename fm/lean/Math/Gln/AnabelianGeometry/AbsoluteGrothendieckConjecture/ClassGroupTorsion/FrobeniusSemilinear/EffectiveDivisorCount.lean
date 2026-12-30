import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusSemilinear.InvariantVectorCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
noncomputable section

theorem pt_fib {α β : Type} {A : Set α} (hA : A.Finite) (π : α → β) (m : ℕ)
    (h : ∀ a ∈ A, {y | y ∈ A ∧ π y = π a}.ncard = m) : (π '' A).ncard * m = A.ncard := by
  classical
  lift A to Finset α using hA
  rw [← Finset.coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_eq_sum_card_image π A,
    ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  rw [← h a ha, ← Set.ncard_coe_finset, Finset.coe_filter]
  rfl

theorem pt_const {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {y z : F} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : ∀ V : Place k F, ord V y = ord V z) : ∃ c : k, c ≠ 0 ∧ y = c • z := by
  obtain ⟨c, hc⟩ := C.const_of_regular (k := k) (f := y / z) fun V => by rw [C.ord_div V hy hz, h, sub_self]
  have h1 : y = c • z := by rw [Algebra.smul_def, ← hc, div_mul_cancel₀ _ hz]
  exact ⟨c, fun h0 => hy (by rw [h1, h0, zero_smul]), h1⟩

theorem pt_cnt (l : ℕ) [Fact l.Prime] {F : Type} [Field F] [Algebra (RatFunc (Fb l)) F]
    [FiniteDimensional (RatFunc (Fb l)) F] [Algebra (Fb l) F] [IsScalarTower (Fb l) (RatFunc (Fb l)) F]
    (n : ℕ) (hn : 1 ≤ n) (σ : F ≃+* F)
    (hσ : ∀ c : Fb l, σ (algebraMap (Fb l) F c) = algebraMap (Fb l) F (c ^ l ^ n))
    (hper : ∀ y : F, ∃ m : ℕ, 1 ≤ m ∧ (σ ^ m) y = y) (τ : Equiv.Perm (Place (Fb l) F))
    (hτ : ∀ (V : Place (Fb l) F) (y : F), ord (τ V) (σ y) = ord V y) (g : ℕ) (hg : IsRiemannGenus (Fb l) F g)
    (Pr : AddSubgroup (Place (Fb l) F →₀ ℤ)) (hPr : ∀ E, E ∈ Pr ↔ ∃ y : F, y ≠ 0 ∧ E = C.dv (Fb l) y) :
    Cnt τ Pr (l ^ n) g := by
  classical
  intro E hE hdeg
  have hQ : 1 < l ^ n := Nat.one_lt_pow (by omega) (Fact.out : l.Prime).one_lt
  have hfd := C.finiteDimensional_riemannRochSpace₂ E
  have hW : ∀ y ∈ C.RiemannRochSubmodule₅ E, σ y ∈ C.RiemannRochSubmodule₅ E := by
    intro y hy
    rw [C.mem_riemannRochSpace] at hy ⊢
    refine hy.imp (fun h => by rw [h, map_zero]) fun h V => ?_
    obtain ⟨U, rfl⟩ := τ.surjective V
    rw [hτ, hE U]
    exact h U
  obtain ⟨hfin, hcard⟩ := ncard_invariant_eq_pow_finrank l n hn σ hσ hper (C.RiemannRochSubmodule₅ E) hW
  obtain ⟨R, hRc, hR⟩ := exists_finset_pow_prime_pow_eq_self l hn
  set A0 := {y : F | y ∈ C.RiemannRochSubmodule₅ E ∧ σ y = y} with hA0
  have h0 : (0 : F) ∈ A0 := ⟨Submodule.zero_mem _, map_zero σ⟩
  have hA : (A0 \ {0}).ncard + 1 = (l ^ n) ^ Module.finrank (Fb l) (C.RiemannRochSubmodule₅ E) := by
    rw [← hcard]
    exact Set.ncard_sdiff_singleton_add_one h0 hfin
  have hdv : ∀ (c : Fb l) (y : F), c ≠ 0 → C.dv (Fb l) (c • y) = C.dv (Fb l) y := fun c y hc =>
    Finsupp.ext fun V => C.ord_smul V hc y
  have exists_place_above₆ := pt_fib (hfin.sdiff (t := {0})) (fun y => E + C.dv (Fb l) y) (l ^ n - 1) (by
    rintro a ⟨ha, ha0⟩
    have ha1 : a ≠ 0 := ha0
    have hs : {y | y ∈ A0 \ {0} ∧ E + C.dv (Fb l) y = E + C.dv (Fb l) a} =
        (fun c : Fb l => c • a) '' (R.erase 0 : Finset (Fb l)) := by
      ext y
      constructor
      · rintro ⟨⟨hy, hy0⟩, he⟩
        obtain ⟨c, hc, rfl⟩ := pt_const (k := Fb l) hy0 ha1 fun V => DFunLike.congr_fun (add_left_cancel he) V
        refine ⟨c, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hc, (hR c).2 ?_⟩), rfl⟩
        have h1 := hy.2
        rw [semilinear_map_smul hσ, ha.2] at h1
        exact smul_left_injective (Fb l) ha1 h1
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨hc0, hc1⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hc)
        refine ⟨⟨⟨Submodule.smul_mem _ _ ha.1, ?_⟩, smul_ne_zero hc0 ha1⟩, by rw [hdv c a hc0]⟩
        rw [semilinear_map_smul hσ, ha.2, (hR c).1 hc1]
    rw [hs, Set.ncard_image_of_injective _ (smul_left_injective (Fb l) ha1), Set.ncard_coe_finset,
      Finset.card_erase_of_mem ((hR 0).2 (zero_pow (by omega))), hRc])
  have him : (fun y => E + C.dv (Fb l) y) '' (A0 \ {0}) = {E' | 0 ≤ E' ∧ Inv τ E' ∧ E' - E ∈ Pr} := by
    ext E2
    constructor
    · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
      refine ⟨fun V => ?_, fun V => ?_, (hPr _).2 ⟨y, hy0, add_sub_cancel_left _ _⟩⟩
      · have := ((C.mem_riemannRochSpace _ _).1 hy.1).resolve_left hy0 V
        rw [Finsupp.add_apply, C.principalDivisor_apply₂, Finsupp.zero_apply]
        omega
      · rw [Finsupp.add_apply, Finsupp.add_apply, C.principalDivisor_apply₂, C.principalDivisor_apply₂, hE V, ← hτ V y, hy.2]
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨y, hy0, hy⟩ := (hPr _).1 h3
      obtain rfl : E2 = E + C.dv (Fb l) y := by rw [← hy, add_sub_cancel]
      obtain ⟨c, hc, hcy⟩ := pt_const (k := Fb l) ((map_ne_zero σ).2 hy0) hy0 fun V => by
        obtain ⟨U, rfl⟩ := τ.surjective V
        have := h2 U
        rw [Finsupp.add_apply, Finsupp.add_apply, C.principalDivisor_apply₂, C.principalDivisor_apply₂, hE U] at this
        rw [hτ]
        omega
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (show 0 < l ^ n - 1 by omega)
      have hd0 : d ≠ 0 := fun h => inv_ne_zero hc (by rw [← hd, h, zero_pow (by omega)])
      refine ⟨d • y, ⟨⟨Submodule.smul_mem _ _ ((C.mem_riemannRochSpace _ _).2 (Or.inr fun V => ?_)), ?_⟩,
        smul_ne_zero hd0 hy0⟩, by show E + _ = _; rw [hdv d y hd0]⟩
      · have := h1 V
        rw [Finsupp.add_apply, C.principalDivisor_apply₂, Finsupp.zero_apply] at this
        omega
      · rw [semilinear_map_smul hσ, hcy, smul_smul, show l ^ n = l ^ n - 1 + 1 by omega, pow_succ, hd,
          mul_right_comm, inv_mul_cancel₀ hc, one_mul]
  rw [him] at exists_place_above₆
  have hrr := C.riemannRoch_of_two_mul_genus_sub_one_le_deg hg (D := E) hdeg
  have he : (dg E + 1 - g).toNat = Module.finrank (Fb l) (C.RiemannRochSubmodule₅ E) := by
    rw [C.riemannRochDim_eq_finrank] at hrr
    have : dg E = deg E := rfl
    omega
  rw [he]
  have h5 := congrArg (Nat.cast : ℕ → ℤ) exists_place_above₆
  have h6 := congrArg (Nat.cast : ℕ → ℤ) hA
  rw [Nat.cast_mul, Nat.cast_sub hQ.le] at h5
  push_cast at h5 h6 ⊢
  omega

end
end AbsoluteGrothendieck.ClassGroupPTorsion
