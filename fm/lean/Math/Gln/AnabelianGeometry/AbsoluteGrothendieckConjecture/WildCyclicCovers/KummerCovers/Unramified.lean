import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WildCyclicCovers.KummerCovers.FundamentalEquality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.ValuationComap

namespace AbsoluteGrothendieck.WildCyclicCovers.Cy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {F' : Type} [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

def placeComapAlgEquiv (P : Place k F') (s : F' ≃ₐ[F] F') : Place k F' :=
  ⟨P.1.comap s.toRingEquiv.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap, IsScalarTower.algebraMap_apply k F F']
      change s _ ∈ _
      rw [s.commutes, ← IsScalarTower.algebraMap_apply]
      exact P.2.1 c,
    fun h => P.2.2 (eq_top_iff.2 fun z _ => by
      have h1 : s.symm z ∈ P.1.comap s.toRingEquiv.toRingHom := by
        rw [h]
        exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      change s _ ∈ _ at h1
      rwa [s.apply_symm_apply] at h1)⟩

theorem placeComapAlgEquiv_mem (P : Place k F') (s : F' ≃ₐ[F] F') (z : F') : z ∈ (placeComapAlgEquiv P s).1 ↔ s z ∈ P.1 := Iff.rfl

theorem placeComapAlgEquiv_below (P : Place k F') (s : F' ≃ₐ[F] F') : restrictedPlace (F := F) (placeComapAlgEquiv P s) = restrictedPlace P :=
  Subtype.ext (ValuationSubring.ext _ _ fun a => by
    change s (algebraMap F F' a) ∈ P.1 ↔ algebraMap F F' a ∈ P.1
    rw [s.commutes])

theorem algEquiv_pow_apply_eigenvector {y : F'} {ω : k} {s : F' ≃ₐ[F] F'} (hs : s y = algebraMap k F' ω * y) (j : ℕ) :
    (s ^ j) y = algebraMap k F' (ω ^ j) * y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, hs, IsScalarTower.algebraMap_apply k F F' (ω ^ j), s.commutes,
      ← IsScalarTower.algebraMap_apply, pow_succ, map_mul, mul_assoc]

theorem ord_kummer_generator {y : F'} {f : F} {N : ℕ} {E : Dv k F} (hN : N ≠ 0) (hy : y ^ N = algebraMap F F' f)
    (hf : ∀ V : Place k F, ord V f = N * E V) {P : Place k F'} {V : Place k F}
    (h : P.1.comap (algebraMap F F') = V.1) {t : F} (ht : IsUnif V t) :
    ord P y = ord P (algebraMap F F' t) * E V := by
  have h1 := ord_aux h ht f
  rw [← hy, ord_pow, hf] at h1
  exact mul_left_cancel₀ (show (N : ℤ) ≠ 0 by exact_mod_cast hN) (by linear_combination h1)

theorem ord_algebraMap_unif_eq_one_of_kummer_cover {y : F'} {f : F} {N : ℕ} {E : Dv k F} {ω : k} {s : F' ≃ₐ[F] F'} (hN : N ≠ 0)
    (hy : y ^ N = algebraMap F F' f) (hf0 : f ≠ 0) (hf : ∀ V : Place k F, ord V f = N * E V)
    (hω : IsPrimitiveRoot ω N) (hs : s y = algebraMap k F' ω * y) (hr : Module.finrank F F' = N)
    {P : Place k F'} {V : Place k F} (h : P.1.comap (algebraMap F F') = V.1) {t : F} (ht : IsUnif V t) :
    ord P (algebraMap F F' t) = 1 := by
  classical
  have hy0 : y ≠ 0 := fun e => hf0 (by simpa [e, hN] using hy.symm)
  have ht0 : algebraMap F F' (t ^ E V) ≠ 0 := (_root_.map_ne_zero _).2 (zpow_ne_zero _ ht.1)
  set u := y / algebraMap F F' (t ^ E V) with hu
  have hu0 : u ≠ 0 := div_ne_zero hy0 ht0
  have hou : ord P u = 0 := by
    rw [hu, ord_div P hy0 ht0, map_zpow₀, ord_zpow, ord_kummer_generator hN hy hf h ht]
    ring
  obtain ⟨β, hβ⟩ := exists_value_thm P ((mem_iff_ord P u).2 hou.ge)
  have hβ0 : β ≠ 0 := fun e => by
    rw [e, map_zero, sub_zero, val_lt_one_iff] at hβ
    rcases hβ with h1 | h1
    · exact hu0 h1
    · omega
  let Q : Fin N → Place k F' := fun j => placeComapAlgEquiv P (s ^ (j : ℕ))
  have hQ : ∀ j : Fin N, (Q j).1.valuation (algebraMap k F' (ω ^ (j : ℕ))⁻¹ * u - algebraMap k F' β) < 1 := fun j => by
    refine (FunctionFieldAdelesRiemannRoch.comap_valuation_lt_one_iff₆ _ P.1 _).2 ?_
    change P.1.valuation ((s ^ (j : ℕ)) _) < 1
    have hc : ∀ c : k, (s ^ (j : ℕ)) (algebraMap k F' c) = algebraMap k F' c := fun c => by
      rw [IsScalarTower.algebraMap_apply k F F', AlgEquiv.commutes]
    rw [map_sub, map_mul, hc, hc, hu, map_div₀, AlgEquiv.commutes, algEquiv_pow_apply_eigenvector hs, mul_div_assoc, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (pow_ne_zero _ (hω.ne_zero hN)), map_one, one_mul]
    exact hβ
  have hQ' : ∀ j : Fin N, (Q j).1.valuation (u - algebraMap k F' (ω ^ (j : ℕ) * β)) < 1 := fun j => by
    have h0 := pow_ne_zero (j : ℕ) (hω.ne_zero hN)
    have h1 := hQ j
    rw [← one_mul ((Q j).1.valuation _), ← places_val_const (Q j) h0, ← map_mul, mul_sub, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ h0, map_one, one_mul, ← map_mul, places_val_const (Q j) h0] at h1
    exact h1
  have hinj : Function.Injective Q := fun i j e => by
    by_contra hne
    have h1 := hQ' i
    rw [e] at h1
    have h2 := (Q j).1.valuation.map_sub_lt h1 (hQ' j)
    rw [sub_sub_sub_cancel_left, ← map_sub, places_val_const (Q j) (sub_ne_zero.2 fun e' =>
      hne (Fin.ext (hω.pow_inj i.2 j.2 (mul_right_cancel₀ hβ0 e').symm)))] at h2
    exact lt_irrefl _ h2
  obtain ⟨hfin, hpos, hsum⟩ := fund_one F' V t ht
  have hV : ∀ j : Fin N, (Q j).1.comap (algebraMap F F') = V.1 := fun j =>
    comap_eq_iff_restrictedPlace_eq.2 ((placeComapAlgEquiv_below P _).trans (comap_eq_iff_restrictedPlace_eq.1 h))
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hr] at hsum
  have h3 : ∑ j : Fin N, ord (Q j) (algebraMap F F' t) ≤ N := by
    rw [← hsum, ← Finset.sum_image (f := fun W : Place k F' => ord W (algebraMap F F' t)) hinj.injOn]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun W hW => ?_) fun W hW _ => ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hW
      exact hfin.mem_toFinset.2 (hV j)
    · have := hpos W (hfin.mem_toFinset.1 hW)
      omega
  have h4 : ∑ j : Fin N, (ord (Q j) (algebraMap F F' t) - 1) = 0 := le_antisymm (by
    rw [Finset.sum_sub_distrib]
    simpa using h3) (Finset.sum_nonneg fun j _ => sub_nonneg.2 (hpos _ (hV j)))
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hpos _ (hV j))).1 h4
    ⟨0, Nat.pos_of_ne_zero hN⟩ (Finset.mem_univ _)
  have h6 : Q ⟨0, Nat.pos_of_ne_zero hN⟩ = P := Subtype.ext (ValuationSubring.ext _ _ fun z => by
    change (s ^ 0) z ∈ P.1 ↔ _
    rw [pow_zero, AlgEquiv.one_apply])
  rw [h6] at h5
  omega

end
end AbsoluteGrothendieck.WildCyclicCovers.Cy
