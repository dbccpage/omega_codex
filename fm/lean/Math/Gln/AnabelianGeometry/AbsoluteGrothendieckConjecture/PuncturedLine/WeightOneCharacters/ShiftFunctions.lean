import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Group.MinimalAxioms

namespace AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters
noncomputable section

@[ext] structure ShiftSemidirectProduct (M : ℕ) (A : Type) : Type where
  r : ZMod M → A
  z : ZMod M

variable {M : ℕ} {A B : Type} [AddCommGroup A] [AddCommGroup B]

instance : Mul (ShiftSemidirectProduct M A) := ⟨fun u v => ⟨fun j => u.r j + v.r (j - u.z), u.z + v.z⟩⟩
instance : One (ShiftSemidirectProduct M A) := ⟨⟨fun _ => 0, 0⟩⟩
instance : Inv (ShiftSemidirectProduct M A) := ⟨fun u => ⟨fun j => - u.r (j + u.z), - u.z⟩⟩
@[simp] theorem tw_mul_r (u v : ShiftSemidirectProduct M A) (j : ZMod M) : (u * v).r j = u.r j + v.r (j - u.z) := rfl
@[simp] theorem tw_mul_z (u v : ShiftSemidirectProduct M A) : (u * v).z = u.z + v.z := rfl
@[simp] theorem tw_one_r (j : ZMod M) : (1 : ShiftSemidirectProduct M A).r j = 0 := rfl
@[simp] theorem tw_one_z : (1 : ShiftSemidirectProduct M A).z = 0 := rfl
@[simp] theorem tw_inv_r (u : ShiftSemidirectProduct M A) (j : ZMod M) : u⁻¹.r j = - u.r (j + u.z) := rfl
@[simp] theorem tw_inv_z (u : ShiftSemidirectProduct M A) : u⁻¹.z = - u.z := rfl

instance : Group (ShiftSemidirectProduct M A) := Group.ofLeftAxioms
  (fun u v w => by ext <;> simp [add_assoc, sub_sub]) (fun u => by ext <;> simp) fun u => by ext <;> simp

instance [NeZero M] [Finite A] : Finite (ShiftSemidirectProduct M A) :=
  Finite.of_injective (fun u : ShiftSemidirectProduct M A => (u.r, u.z)) fun _ _ h => ShiftSemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

def twMap (φ : A →+ B) : ShiftSemidirectProduct M A →* ShiftSemidirectProduct M B :=
  MonoidHom.mk' (fun u => ⟨fun j => φ (u.r j), u.z⟩) fun u v => by ext <;> simp
def shiftProjectionHom : ShiftSemidirectProduct M A →* Multiplicative (ZMod M) := MonoidHom.mk' (fun u => Multiplicative.ofAdd u.z) fun _ _ => rfl

variable {p : ℕ} [Fact p.Prime]

theorem tw_lim (c : ∀ n : ℕ, ZMod (p ^ n))
    (h : ∀ (a b : ℕ) (hab : a ≤ b), ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) (c b) = c a) :
    ∃ z : ℤ_[p], ∀ n : ℕ, PadicInt.toZModPow n z = c n := by
  let S : Subring (∀ n : ℕ, ZMod (p ^ n)) :=
    { carrier := {c | ∀ (a b : ℕ) (hab : a ≤ b), ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) (c b) = c a}
      mul_mem' := fun hu hv a b hab => by rw [Pi.mul_apply, Pi.mul_apply, map_mul, hu a b hab, hv a b hab]
      one_mem' := fun a b hab => by rw [Pi.one_apply, Pi.one_apply, map_one]
      add_mem' := fun hu hv a b hab => by rw [Pi.add_apply, Pi.add_apply, map_add, hu a b hab, hv a b hab]
      zero_mem' := fun a b hab => by rw [Pi.zero_apply, Pi.zero_apply, map_zero]
      neg_mem' := fun hu a b hab => by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hu a b hab] }
  let f : ∀ n : ℕ, S →+* ZMod (p ^ n) := fun n => (Pi.evalRingHom _ n).comp S.subtype
  have hf : ∀ (a b : ℕ) (hab : a ≤ b), (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))).comp (f b) = f a :=
    fun a b hab => RingHom.ext fun s => s.2 a b hab
  exact ⟨PadicInt.lift hf ⟨c, h⟩, fun n => congrArg (fun g : S →+* ZMod (p ^ n) => g ⟨c, h⟩) (PadicInt.lift_spec hf n)⟩

theorem tw_cont {X : Type} [TopologicalSpace X] (c : X → ℤ_[p])
    (h : ∀ n : ℕ, IsLocallyConstant fun u : X => PadicInt.toZModPow n (c u)) : Continuous c := by
  refine continuous_iff_continuousAt.2 fun u => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  filter_upwards [(h n).eventually_eq u] with v hv
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 ?_) hn
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hv, sub_self]

end
end AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters
