import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology Subgroup IntermediateField
open ProPGrothendieck.CurveTowers.R (PadicElementCondition)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem tc_mono {F : Type} [Field F] [Algebra (Qb p) F] {Γ Γ' : Set (RingAut F)} (sub : Γ ⊆ Γ') {C : IntermediateField (Qb p) F} {d : RingAut F} {m n : ℕ} (t : CurveTowers.M.HasConjugateTails Γ C d m n) : CurveTowers.M.HasConjugateTails Γ' C d m n := by
  obtain ⟨r, hr, w, hw, U, h1, h2, h3, h4, h5, h6, γ, h7⟩ := t
  exact ⟨r, hr, w, hw, U, h1, h2, h3, h4, h5, h6, fun i => ⟨(γ i).1, sub (γ i).2⟩, fun i k ne => let ⟨σ, hσ, a, x⟩ := h7 i k ne; ⟨σ, sub hσ, a, x⟩⟩
section
variable {E : Type} [Field E]
def lfF (Γ : Set (RingAut E)) : Subfield E where
  carrier := {z | ∀ γ ∈ Γ, γ z = z}
  mul_mem' := fun ha hb d hd => by rw [map_mul, ha d hd, hb d hd]
  one_mem' := fun d _ => map_one _
  add_mem' := fun ha hb d hd => by rw [map_add, ha d hd, hb d hd]
  zero_mem' := fun d _ => map_zero _
  neg_mem' := fun ha d hd => by rw [map_neg, ha d hd]
  inv_mem' := fun a ha d hd => by rw [map_inv₀, ha d hd]
theorem exists_resolvent_ne_zero (M : Subfield E) (τ : RingAut E) {q : ℕ} (q0 : q ≠ 0) (w : E) (dist : ∀ i < q, ∀ j < q, i ≠ j → ∃ a ∈ M, (τ ^ i) a ≠ (τ ^ j) a) :
    ∃ a ∈ M, ∑ i ∈ Finset.range q, w ^ i * (τ ^ i) a ≠ 0 := by
  let χ : Fin q → (M →* E) := fun i => (((τ ^ i.1 : RingAut E) : E →+* E).comp M.subtype : M →+* E)
  have inj : Function.Injective χ := fun i j e => by
    by_contra ne
    obtain ⟨a, ha, n⟩ := dist i i.2 j j.2 fun o => ne (Fin.ext o)
    exact n (DFunLike.congr_fun e ⟨a, ha⟩)
  have li := (linearIndependent_monoidHom M E).comp χ inj
  by_contra no
  push_neg at no
  have := Fintype.linearIndependent_iff.1 li (fun i => w ^ i.1) (funext fun a => by
    have := no a.1 a.2
    rw [Finset.sum_range] at this
    simpa [χ] using this) ⟨0, Nat.pos_of_ne_zero q0⟩
  simp at this
theorem map_lagrangeResolvent_eq_mul (τ : RingAut E) {q : ℕ} {z a : E} (z0 : z ≠ 0) (zq : z ^ q = 1) (τz : τ z = z) (τa : (τ ^ q) a = a) :
    τ (∑ i ∈ Finset.range q, z⁻¹ ^ i * (τ ^ i) a) = z * ∑ i ∈ Finset.range q, z⁻¹ ^ i * (τ ^ i) a := by
  have e := (Finset.sum_range_succ' (fun i => z⁻¹ ^ i * (τ ^ i) a) q).symm.trans (Finset.sum_range_succ (fun i => z⁻¹ ^ i * (τ ^ i) a) q)
  rw [τa, show z⁻¹ ^ q = 1 by rw [inv_pow, zq, inv_one], one_mul, pow_zero, pow_zero, one_mul, RingAut.one_apply] at e
  conv_rhs => rw [← add_right_cancel e]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_inv₀, τz, show (τ ^ (i + 1)) a = τ ((τ ^ i) a) by rw [pow_succ', RingAut.mul_apply], pow_succ, ← mul_assoc, ← mul_assoc, mul_comm z, mul_assoc (z⁻¹ ^ i) z, mul_inv_cancel₀ z0, mul_one]
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
