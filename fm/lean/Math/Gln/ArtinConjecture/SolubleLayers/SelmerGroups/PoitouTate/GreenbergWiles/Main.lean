import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.OverRationals
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.ChangeOfConditions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.Devissage
noncomputable section
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃
open Function Filter
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} {B : M →+ M' →+ A} {H U : Subgroup GQ} {J : Set GQ} {v : ι → QPlace} {n : ℕ}
  {inv : Subgroup GQ → QPlace → InvMap GQ} [Fintype ι]

namespace Base
variable (b : Base p inv) (hv : ALevel p U v)
include b hv

theorem eq_of_le (d : IsDual (ratCyclotomicCharacter p) U ρ ρ' B) (t : Triv ρ (InertiaOutsidePlaces U v))
    (l : Nat.card (ZcS ρ U v) * ar U (res U ρ') ≤ Nat.card (LevelCocycles ρ' U v))
    (l' : Nat.card (ZcS ρ' U v) * ar U (res U ρ) ≤ Nat.card (LevelCocycles ρ U v)) :
    Nat.card (ZcS ρ U v) * ar U (res U ρ') = Nat.card (LevelCocycles ρ' U v) ∧ ∀ x, OneAt ρ ρ' B U v inv x := by
  have du := dual_res d t (out_eps hv)
  have := finite_Z hv.isOpen du.left; have := finite_Z hv.isOpen du.right; have := U.quotient_finite_of_isOpen hv.isOpen
  obtain ⟨r, r0, e, h⟩ := b.relaxed hv d t
  have := d.finiteA; have := d.cyclic
  rw [← (archimedeanFactor_dual hv.complex d.tors du d.card_eq).1, mul_mul_mul_comm] at e
  obtain rfl : r = 1 := by
    have := (mul_le_iff_le_one_right (mul_pos Nat.card_pos Nat.card_pos)).1 (e.trans_le (Nat.mul_le_mul l l')); omega
  rw [mul_one] at e
  exact ⟨l.antisymm (Nat.le_of_mul_le_mul_right (e.trans_le (Nat.mul_le_mul_left _ l')) Nat.card_pos), h rfl⟩

theorem eq_of_tors (d : IsDual (ratCyclotomicCharacter p) U ρ ρ' B) (t : Triv ρ (InertiaOutsidePlaces U v)) (hM : ∀ m : M, p • m = 0) :
    Nat.card (ZcS ρ U v) * ar U (res U ρ') = Nat.card (LevelCocycles ρ' U v) := by
  obtain ⟨a, ha⟩ := QPlace.exists_ram_bound hv.isOpen
  obtain ⟨c, hc⟩ := Finite.exists_le fun i => (v i).char
  obtain ⟨κ, _, w, hw, sat⟩ := exists_enlarge (n := a + c + p) hv fun i => by have := hc i; omega
  have t₁ : Triv ρ (InertiaOutsidePlaces U (Sum.elim v w)) := fun j hj => t j (out_subset hj)
  obtain ⟨e, one⟩ := b.eq_of_le hw d t₁ (le_of_saturated hw (by omega) (fun w h => ha w (by omega)) sat d t₁ hM)
    (le_of_saturated hw (by omega) (fun w h => ha w (by omega)) sat d.flip (triv_dual d t₁ (out_eps hw)) ((dual_res d t (out_eps hv)).tors hM))
  exact b.descend hv hw d t one e

theorem ctx [Finite A] [IsAddCyclic A] (tA : IsTorsionKilledByPow p A) :
    Ctx p (ar U) (fil U (InertiaOutsidePlaces U v)) (dec U v) (res U (tw (ratCyclotomicCharacter p) A)) where
  twist := (mod_tw tA fun j hj => (out_eps hv j hj).2).res U
  card := card_eq_pow tA
  factor := factor
  fin := finite_Z hv.isOpen
  pos _ := have := U.quotient_finite_of_isOpen hv.isOpen; ar_pos
  mul s m := have := U.quotient_finite_of_isOpen hv.isOpen; archimedeanFactor_mul hv.complex tA s m
  eq du hM := by
    obtain ⟨ρ, ρ', d, t, rfl, rfl⟩ := du.exists_isDual tA fun _ h => h.1
    exact b.eq_of_tors hv d t hM

theorem greenberg_wiles_formula [DecidableEq ι] (d : IsDual (ratCyclotomicCharacter p) U ρ ρ' B) (t : Triv ρ (InertiaOutsidePlaces U v)) (S : Finset ι)
    (H : Nat.card (ZcS ρ U v) * ar U (res U ρ') = Nat.card (LevelCocycles ρ' U v) ∧ ∀ x, OneAt ρ ρ' B U v inv x) :
    numClasses ρ U (SelmerCocycles₃ ρ U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) S) * Nat.card (H0 ρ' U) *
        ar U (res U ρ') * ∏ i, Nat.card (H0 ρ ((v i).D ⊓ U)) =
      numClasses ρ' U (SelmerCocycles₃ ρ' U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) Sᶜ) * Nat.card (H0 ρ U) *
        ∏ i ∈ Sᶜ, numClasses ρ ((v i).D ⊓ U) {h | Z1 ρ ((v i).D ⊓ U) h} := by
  choose β hβ using fun i => exists_pair (b.loc U hv.isOpen (v i)) (d.mono inf_le_right)
  let L (i : ι) := if i ∈ S then (cob _ ρ).range else Loc ((v i).D ⊓ U) ρ
  let L' (i : ι) := if i ∈ S then ⊤ else (cob ((v i).D ⊓ U) ρ').range
  obtain ⟨r, -, e, h⟩ := b.switch hv d t hβ (L := L) (L' := L') fun i => by
    unfold L L'; split_ifs
    exacts [(hβ i).strict (d.mono inf_le_right), (hβ i).relaxed (d.mono inf_le_right)]
  have e1 (h : U → M) : (h ∈ LevelCocycles ρ U v ∧ ∀ i, lz _ h ∈ L i) ↔ h ∈ LevelCocycles ρ U v ∧ ∀ i ∈ S, lz (v i) h ∈ (cob _ ρ).range :=
    and_congr_right fun z => forall_congr' fun i => by by_cases hi : i ∈ S <;> simp [L, hi, localization_mem_Loc z]
  have e2 (h : U → M') (i : ι) : lz _ h ∈ L' i ↔ i ∈ Sᶜ → lz (v i) h ∈ (cob _ ρ').range := by by_cases hi : i ∈ S <;> simp [L', hi]
  have e3 : (∏ i, Nat.card (L i)) * ∏ i, Nat.card (H0 ρ ((v i).D ⊓ U)) =
      (∏ i ∈ Sᶜ, numClasses ρ ((v i).D ⊓ U) {h | Z1 ρ ((v i).D ⊓ U) h}) * Nat.card M ^ Fintype.card ι := by
    rw [← Fintype.prod_ite_mem Sᶜ, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [show L i = _ from if_pos hi, if_neg (by simpa), card_cob, one_mul]
    · rw [show L i = _ from if_neg hi, if_pos (by simpa), numClasses_loc (d.left.mono inf_le_right)]
  rw [h.2 fun x _ => H.2 x, ← H.1] at e
  simp only [e1, e2] at e
  have n2 := numClasses_eq d.right (triv_dual d t (out_eps hv)) (fun _ h => h.1) v Sᶜ
  rw [d.card_eq] at n2
  have alg {N N' s s' h h' m k c δ l x y : ℕ} (n1 : N * m = s * h) (n2 : N' * m = s' * h') (e : s * k * (c * δ) * 1 = s' * l * c)
      (e3 : l * x = y * k) (h0 : m * k * c ≠ 0) : N * h' * δ * x = N' * h * y := mul_left_cancel₀ h0 (by
    linear_combination k * c * h' * δ * x * n1 + k * c * h * y * n2.symm + h * h' * x * e + h * h' * s' * c * e3)
  have := d.left.finite; have := finite_Z hv.isOpen (dual_res d t (out_eps hv)).right
  exact alg (numClasses_eq d.left t (fun _ h => h.1) v S) n2 e e3
    (mul_ne_zero (mul_pos Nat.card_pos (pow_pos Nat.card_pos _)).ne' (left_ne_zero_of_mul (H.1.trans_ne Nat.card_pos.ne')))

end Base
end ArtinSoluble.PoitouTate₃.GreenbergWiles₃
