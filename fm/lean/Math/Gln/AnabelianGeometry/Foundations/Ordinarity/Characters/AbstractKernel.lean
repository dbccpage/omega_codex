import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements

universe u

namespace PadicSections
namespace O

def NsmulTorsionAddSubgroup {X : Type u} [AddCommGroup X] (N : ℕ) : AddSubgroup X where
  carrier := {x | N • x = 0}
  add_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [nsmul_add, ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := by intro a ha; simp only [Set.mem_ofPred_eq] at *; simp [ha]

theorem character_kernel_abstract : SkewPairingKernelAbstract.{u} := by
  intro X _ k _ _ P N Q e hPb hN hNk hfin he1 hlin hskew heq hnd b hb hM
  classical
  let A := NsmulTorsionAddSubgroup (X := X) N
  have : Finite A := hfin.to_subtype
  have hne : ∀ x y : X, N • x = 0 → N • y = 0 → e x y ≠ 0 := by
    intro x y hx hy h0
    have := he1 x y hx hy
    rw [h0, zero_pow (by omega)] at this
    exact zero_ne_one this
  have hlin2 : ∀ x y y' : X, N • x = 0 → N • y = 0 → N • y' = 0 →
      e x (y + y') = e x y * e x y' := by
    intro x y y' hx hy hy'
    have hyy : N • (y + y') = 0 := by rw [nsmul_add, hy, hy', add_zero]
    rw [hskew (y + y') x hyy hx, hlin y y' x hy hy' hx, mul_inv, ← hskew y x hy hx,
      ← hskew y' x hy' hx]
  have h0r : ∀ x : X, N • x = 0 → e x 0 = 1 := by
    intro x hx
    have h := hlin2 x 0 0 hx (by simp) (by simp)
    rw [add_zero] at h
    have hn := hne x 0 hx (by simp)
    have : e x 0 * e x 0 = e x 0 * 1 := by rw [← h, mul_one]
    exact mul_left_cancel₀ hn this
  have hdiv : ∀ x x' y : X, N • x = 0 → N • x' = 0 → N • y = 0 → e x y = e x' y →
      e (x - x') y = 1 := by
    intro x x' y hx hx' hy hxy
    have hxx : N • (x - x') = 0 := by rw [nsmul_sub, hx, hx', sub_zero]
    have h := hlin (x - x') x' y hxx hx' hy
    rw [sub_add_cancel, hxy] at h
    have hn := hne x' y hx' hy
    have : e x' y * e (x - x') y = e x' y * 1 := by rw [mul_comm, ← h, mul_one]
    exact mul_left_cancel₀ hn this
  let Ψ : A → (Multiplicative A →* kˣ) := fun l =>
    { toFun := fun a => Units.mk0 (e l (Multiplicative.toAdd a : A)) (hne _ _ l.2 (Multiplicative.toAdd a).2)
      map_one' := by ext; simp [h0r l l.2]
      map_mul' := by
        intro a a'; ext
        simp only [toAdd_mul, AddSubgroup.coe_add, Units.val_mk0, Units.val_mul]
        exact hlin2 _ _ _ l.2 (Multiplicative.toAdd a).2 (Multiplicative.toAdd a').2 }
  have hΨ : ∀ (l : A) (a : A), ((Ψ l (Multiplicative.ofAdd a) : kˣ) : k) = e l a := fun _ _ => rfl
  have hΨinj : Function.Injective Ψ := by
    intro l l' hll
    have h1 : ∀ y : X, N • y = 0 → e ((l : X) - l') y = 1 := by
      intro y hy
      have := congrArg (fun φ : Multiplicative A →* kˣ =>
        ((φ (Multiplicative.ofAdd (⟨y, hy⟩ : A)) : kˣ) : k)) hll
      simp only [hΨ] at this
      exact hdiv _ _ _ l.2 l'.2 hy this
    by_contra hne'
    have hx : N • ((l : X) - l') = 0 := by
      rw [nsmul_sub, show N • (l : X) = 0 from l.2, show N • (l' : X) = 0 from l'.2, sub_zero]
    have hx0 : (l : X) - l' ≠ 0 := fun h => hne' (Subtype.ext (sub_eq_zero.mp h))
    obtain ⟨y, hy, hey⟩ := hnd _ hx hx0
    exact hey (h1 y hy)
  have : NeZero (N : k) := ⟨hNk⟩
  have : NeZero N := ⟨by omega⟩
  have hexp : Monoid.exponent (Multiplicative A) ∣ N := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro g
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_one]
    exact Subtype.ext (by rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact (Multiplicative.toAdd g).2)
  have : HasEnoughRootsOfUnity k (Monoid.exponent (Multiplicative A)) :=
    HasEnoughRootsOfUnity.of_dvd k hexp
  have hcard : Nat.card (Multiplicative A →* kˣ) = Nat.card A := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; rfl
  have : Finite (Multiplicative A →* kˣ) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  have hΨsurj := (hΨinj.bijective_of_nat_card_le (le_of_eq hcard)).2
  let PA : A → A := fun a => ⟨P a, by
    show N • P a = 0
    rw [← map_nsmul, show N • (a : X) = 0 from a.2, map_zero]⟩
  have hPAinj : Function.Injective PA := fun a a' h => Subtype.ext (hPb.1 (congrArg Subtype.val h))
  have hPAsurj := Finite.injective_iff_surjective.mp hPAinj
  let D : A →+ A := AddMonoidHom.mk' (fun a => ⟨P a - a, by
      show N • (P a - a) = 0
      rw [nsmul_sub, ← map_nsmul, show N • (a : X) = 0 from a.2, map_zero, sub_zero]⟩)
    (by intro a a'; ext; simp only [AddSubgroup.coe_add, map_add]; abel)
  let R : Subgroup (Multiplicative A) := (AddMonoidHom.toMultiplicative D).range
  have hwmem : N • (P b - b) = 0 := by rw [nsmul_sub, ← map_nsmul, hb, sub_self]
  let w : A := ⟨P b - b, hwmem⟩
  have hpow : ∀ (n : ℕ) (x y : X), N • x = 0 → N • y = 0 → e (n • x) y = e x y ^ n := by
    intro n x y hx hy
    induction n with
    | zero =>
      have h := hlin 0 0 y (by simp) (by simp) hy
      rw [add_zero] at h
      have hn := hne 0 y (by simp) hy
      have : e 0 y * e 0 y = e 0 y * 1 := by rw [← h, mul_one]
      simpa using mul_left_cancel₀ hn this
    | succ n ih =>
      have hnx : N • (n • x) = 0 := by rw [smul_comm, hx, smul_zero]
      rw [succ_nsmul, hlin (n • x) x y hnx hx hy, ih, pow_succ]
  have hwR : Multiplicative.ofAdd w ∈ R := by
    rw [← CommGroup.forall_monoidHom_apply_eq_one_iff (M := k)]
    intro φ hφ
    obtain ⟨l, rfl⟩ := hΨsurj φ
    obtain ⟨Mm, hMm⟩ := hPAsurj l
    have hlX : (l : X) = P Mm := (congrArg Subtype.val hMm).symm
    have hl : ∀ z : A, e l (P z - z) = 1 := by
      intro z
      have h := congrArg Units.val (hφ (Multiplicative.ofAdd (D z)) ⟨Multiplicative.ofAdd z, rfl⟩)
      rw [hΨ] at h
      exact h
    have hQ : ∀ y : X, N • y = 0 → e (P Mm) y = e (Q • (Mm : X)) y := by
      intro y hy
      let y' : A := ⟨y, hy⟩
      have h2 : e l (P y) = e l y := by
        have := hlin2 l (P y - y) y l.2 (D y').2 hy
        rw [sub_add_cancel, hl y', one_mul] at this
        exact this
      rw [← hlX, ← h2, hlX, heq Mm y Mm.2 hy, hpow Q Mm y Mm.2 hy]
    have hMA : N • (Mm : X) = 0 := Mm.2
    have hPM : N • P (Mm : X) = 0 := by rw [← map_nsmul, hMA, map_zero]
    have hQM : N • (Q • (Mm : X)) = 0 := by rw [smul_comm, hMA, smul_zero]
    have hPQ : P Mm = Q • (Mm : X) := by
      by_contra hc
      have hx : N • (P (Mm : X) - Q • (Mm : X)) = 0 := by rw [nsmul_sub, hPM, hQM, sub_zero]
      obtain ⟨y, hy, hey⟩ := hnd _ hx (sub_ne_zero.mpr hc)
      exact hey (hdiv _ _ _ hPM hQM hy (hQ y hy))
    have hfin' := hM Mm hMA hPQ
    ext
    rw [Units.val_one, hΨ]
    show e (l : X) (P b - b) = 1
    rw [hlX]
    exact hfin'
  obtain ⟨g, hg⟩ := hwR
  let z : A := Multiplicative.toAdd g
  have hz : P (z : X) - z = P b - b :=
    congrArg (fun t : Multiplicative A => ((Multiplicative.toAdd t : A) : X)) hg
  refine ⟨b - z, ?_, ?_⟩
  · have : P b = P (z : X) - z + b := by rw [hz]; abel
    rw [map_sub, this]; abel
  · rw [nsmul_sub, show N • (z : X) = 0 from z.2, sub_zero]
end O
end PadicSections
