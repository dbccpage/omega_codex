import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.FiniteCarriers
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Homomorphisms
import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Main

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter

variable {I : Index}

def Index.Z.nat (N : I.Z) (i : I) : ℕ := max (N.out i).natAbs 1

instance (N : I.Z) (i) : NeZero (N.nat i) := ⟨by simp [Index.Z.nat]⟩

theorem Index.Z.nat_eq {N : I.Z} (h : N ≠ 0) : ∀ᶠ i in I.𝒰, N.nat i = (N.out i).natAbs :=
  (ne_zero_iff.1 h).mono fun i h => by rw [nat]; omega

theorem Index.Z.is_log_nat (N : I.Z) : I.IsTameRepresentative (fun i => Real.log (N.nat i) / I.U i) N.size :=
  N.is_size.congr <| .of_forall fun i => by
    obtain h | h := eq_or_ne (N.out i) 0
    · simp [nat, h]
    · simp [show N.nat i = (N.out i).natAbs by rw [nat]; omega]

abbrev FinAb.residues (N : I.Z) : FinAb I := ⟨⟨fun i => ZMod (N.nat i), by simpa using N.is_log_nat.tame⟩⟩

def FinAb.order (B : FinAb I) : I.Z := .mk fun i => Nat.card (B i)

theorem FinAb.out_order (B : FinAb I) : ∀ᶠ i in I.𝒰, B.order.out i = Nat.card (B i) :=
  Index.Z.out_mk (by simpa [Index.Short] using B.tame)

theorem FinAb.order_ne_zero (B : FinAb I) : B.order ≠ 0 :=
  Index.Z.ne_zero_iff.2 (B.out_order.mono fun _ h => h ▸ mod_cast Nat.card_pos.ne')

namespace Carrier
variable (A : Carrier I) {B C : FinAb I}

abbrev To (B : FinAb I) := ∀ i, A i →+ B i

abbrev mod (N : I.Z) : FinAb I := ⟨⟨fun i => A.J i → ZMod (N.nat i),
  by simpa [Nat.card_fun, mul_div_assoc] using A.tame.mul N.is_log_nat.tame⟩⟩

def red (N : I.Z) : A.To (A.mod N) := fun i => .mk' (fun a j => (A.coord i a j : ZMod (N.nat i))) fun _ _ => by ext; simp

open Classical in
def unit (i : I) (j : Option (A.J i)) : A i := j.elim 0 fun k => (A.coord i).symm (Pi.single k 1)

def Separates (π : A.To B) (t : I.K) : Prop :=
  ∃ N : I.Z, N ≠ 0 ∧ t ≤ N.size ∧ ∀ᶠ i in I.𝒰, ∀ a, π i a = 0 → ∃ b, a = N.out i • b

theorem red_apply (N i a j) : A.red N i a j = (A.coord i a j : ZMod (N.nat i)) := rfl

theorem red_surjective (N i) : Function.Surjective (A.red N i) := fun x =>
  ⟨(A.coord i).symm fun j => (x j).val, funext fun j => (A.red_apply ..).trans (by simp)⟩

theorem red_eq_zero {N : I.Z} (h : N ≠ 0) : ∀ᶠ i in I.𝒰, ∀ a, A.red N i a = 0 ↔ ∃ b, a = N.out i • b :=
  (N.nat_eq h).mono fun i e a => by
    trans ∀ j, ∃ c, A.coord i a j = N.out i * c
    · exact funext_iff.trans (forall_congr' fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).trans (e ▸ Int.natAbs_dvd))
    · rw [Classical.skolem, (A.coord i).surjective.exists]
      exact exists_congr fun b => by rw [← (A.coord i).injective.eq_iff, funext_iff]; simp

theorem separates_red {N : I.Z} {t} (h : N ≠ 0) (le : t ≤ N.size) : A.Separates (A.red N) t :=
  ⟨N, h, le, (A.red_eq_zero h).mono fun _ h a => (h a).1⟩

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Index.Z.exists_long (t : I.K) : ∃ N : I.Z, N ≠ 0 ∧ t ≤ N.size :=
  let ⟨N, h, e⟩ := Index.Z.exists_size (abs_nonneg t); ⟨N, h, e ▸ le_abs_self t⟩

theorem exists_separates (t : I.K) : ∃ (B : FinAb I) (π : A.To B), A.Separates π t :=
  let ⟨_, h, le⟩ := Index.Z.exists_long t; ⟨_, _, A.separates_red h le⟩

@[simp] theorem unit_none (i) : A.unit i none = 0 := rfl

open Classical in
theorem coord_unit (i j k) : A.coord i (A.unit i j) k = if j = some k then 1 else 0 := by
  cases j <;> simp [unit, Pi.single_apply, eq_comm]

theorem sum_unit (i a) : ∑ j, A.coord i a j • A.unit i (some j) = a :=
  (A.coord i).injective <| funext fun k => by classical simp [coord_unit]

theorem short_unit (j : ∀ i, Option (A.J i)) : A.Short fun i => A.unit i (j i) :=
  ⟨_, I.short_const 1, .of_forall fun i k => by rw [coord_unit]; split_ifs <;> simp⟩

variable {A}

theorem Separates.mono {π : A.To B} {π' : A.To C} {t t'} (h : A.Separates π t) (le : t' ≤ t)
    (k : ∀ᶠ i in I.𝒰, ∀ a, π' i a = 0 → π i a = 0) : A.Separates π' t' :=
  let ⟨N, ne, l, h⟩ := h; ⟨N, ne, le.trans l, (h.and k).mono fun _ h a e => h.1 a (h.2 a e)⟩

def induced {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] (π : X →+ Y) (π' : X →+ Z) : Y →+ Z :=
  Classical.epsilon fun g => ∀ a, g (π a) = π' a

theorem induced_apply {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] {π : X →+ Y} {π' : X →+ Z}
    (h : Function.Surjective π) (k : ∀ a, π a = 0 → π' a = 0) : ∀ a, induced π π' (π a) = π' a :=
  Classical.epsilon_spec (p := fun g : Y →+ Z => ∀ a, g (π a) = π' a) ⟨π.liftOfSurjective h ⟨π', k⟩, by simp⟩

theorem exists_factor {π : A.To B} {π' : A.To C} (h : ∀ᶠ i in I.𝒰, Function.Surjective (π i))
    (k : ∀ᶠ i in I.𝒰, ∀ a, π i a = 0 → π' i a = 0) : ∃ g : B.Hom C, ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i a :=
  ⟨_, (h.and k).mono fun _ h => induced_apply h.1 h.2⟩

theorem induced_red {N : I.Z} (h : N ≠ 0) (d : B.order ∣ N) (π : A.To B) :
    ∀ᶠ i in I.𝒰, ∀ a, induced (A.red N i) (π i) (A.red N i a) = π i a := by
  filter_upwards [A.red_eq_zero h, Index.Z.dvd_iff_out.1 d, B.out_order] with i h ⟨c, d⟩ e
  refine induced_apply (A.red_surjective N i) fun a k => ?_
  obtain ⟨b, rfl⟩ := (h a).1 k
  rw [map_zsmul, d, e, mul_zsmul, natCast_zsmul, card_nsmul_eq_zero']

theorem Hom.exists_bound {A' : Carrier I} {J} {f : I.Seq J → A.Hom A'} (h : Internal f) : ∃ t : I.K,
    ∀ s (k : ∀ i, Option (A.J i)) (l : ∀ i, Option (A'.J i)), ∃ N : I.Z, N.size ≤ t ∧
      ∀ᶠ i in I.𝒰, N.out i = (l i).elim 0 (A'.coord i ((f s).out i (A.unit i (k i)))) := by
  obtain _ | ⟨⟨s₀⟩⟩ := isEmpty_or_nonempty (I.Seq J)
  · simp
  have (i : I) : Nonempty (J i) := ⟨s₀ i⟩
  obtain ⟨g, e⟩ := h.isPlot
  let n (i) (x : J i × Option (A.J i) × Option (A'.J i)) := x.2.2.elim 0 (A'.coord i (g i x.1 (A.unit i x.2.1)))
  have short (x : ∀ i, _) : I.Short fun i => n i (x i) :=
    (short_int.1 ((Hom.proj A' fun i => (x i).2.2).short ((f fun i => (x i).1).short (A.short_unit fun i => (x i).2.1)))).mono
      ((e fun i => (x i).1).mono fun i (e : (f _).out i = _) => by rw [Hom.proj_out, e])
  obtain ⟨t, ht, -, le⟩ := Index.tame_uniform (e := fun i x => Real.log (n i x) / I.U i) short
  refine ⟨I.st t, fun s k l => ?_⟩
  have o := Index.Z.out_mk (short fun i => (s i, k i, l i))
  exact ⟨_, (Index.Z.is_size _).le ht.is ((o.and le).mono fun i h => h.1 ▸ le_of_abs_le (h.2 _)),
    (o.and (e s)).mono fun i ⟨a, (b : (f s).out i = _)⟩ => by rw [a, b]⟩

end Carrier
end FiniteCoverTheory.DivisibilityMarkings
