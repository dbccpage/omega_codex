import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CommutatorInKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open Multiplicative Module ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (Y : MovingFourthPointWithInvolution χ)
theorem exists_conj_action_cusp_eq_conj {d : Y.D} (h : χ (Y.M.π (Y.A.N.π d)) = 1) (i) : ∃ k, KernelConj Y.A.N d (Y.A.N.S.c i (ofAdd 1)) = k * Y.A.N.S.c i (ofAdd 1) * k⁻¹ := by
  obtain ⟨k, e⟩ := Y.fix d i
  exact ⟨k, Y.A.N.inj (by rw [j_kernelConj, e, h, Units.val_one])⟩
theorem continuous_cusp_conj_action (d : Y.D) : Continuous (KernelConj Y.A.N d) := continuous_kernelConj_apply Y.A.N continuous_const continuous_id
theorem pb_inv {d : Y.D} (h : χ (Y.M.π (Y.A.N.π d)) = 1) {M : Type} [CommMonoid M] [TopologicalSpace M] [T2Space M] {κ : Y.Q →* M} (c : Continuous κ) (q) :
    κ (KernelConj Y.A.N d q) = κ q := by
  have : ∀ i, κ.comp (KernelConj Y.A.N d).toMonoidHom (Y.A.N.S.c i (ofAdd 1)) = κ (Y.A.N.S.c i (ofAdd 1)) := fun i => by
    obtain ⟨k, e⟩ := exists_conj_action_cusp_eq_conj Y h i
    show κ (KernelConj Y.A.N d _) = _
    rw [e, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  exact p0_ext Y.A.N.S (f := κ.comp (KernelConj Y.A.N d).toMonoidHom) (c.comp (continuous_cusp_conj_action Y d)) c (this 0) (this 1) (this 3) q
theorem exists_lift_fixing_last_cusp {e : Y.E} (h : χ (Y.M.π e) = 1) : ∃ d, Y.A.N.π d = e ∧ Y.A.f d = e ∧ KernelConj Y.A.N d (Y.A.N.S.c 3 (ofAdd 1)) = Y.A.N.S.c 3 (ofAdd 1) := by
  obtain ⟨d, a, b, c⟩ := Y.A.pt e
  rw [MonoidHom.id_apply, h, Units.val_one] at c
  exact ⟨d, a, b, Y.A.N.inj ((j_kernelConj _ _ _).trans c)⟩
section
variable {ψ : Y.Q →* ℂ_[p]}
def pbR (d : Y.D) (T : End ℂ_[p] (Y.KernelEigenHomomorphismSpan ψ)) (a : ℂ_[p]) : Prop := χ (Y.M.π (Y.A.N.π d)) = 1 ∧ ∀ l (y z : ψ.ker), z.1 = KernelConj Y.A.N d y → l.1 y = a * (T l).1 z
theorem forgetfulDescent_on {d : Y.D} (h : χ (Y.M.π (Y.A.N.π d)) = 1) {T} (o : Y.LiftActsBy ψ (Y.A.N.π d) T) : ∃ a, pbR Y d T a := by
  obtain ⟨e, he, o⟩ := o
  obtain ⟨q, hq⟩ := (Y.A.N.ex (e * d⁻¹)).1 (by rw [map_mul, map_inv, he, mul_inv_cancel])
  refine ⟨ψ q, h, fun l y z k => ?_⟩
  rw [← ((p0_mem Y).1 (T l).2).2.2 q z, o l y]
  rw [MulAut.conjNormal_apply, map_mul, map_mul, map_inv, hq, k, j_kernelConj]
  group
theorem forgetfulDescent_mu (c : Continuous ψ) {d d' : Y.D} {T T' : End ℂ_[p] (Y.KernelEigenHomomorphismSpan ψ)} {a a'} (h : pbR Y d T a) (h' : pbR Y d' T' a') : pbR Y (d * d') (T * T') (a * a') := by
  refine ⟨by rw [map_mul, map_mul, map_mul, h.1, h'.1, mul_one], fun l y z k => ?_⟩
  rw [h'.2 l y ⟨_, (pb_inv Y h'.1 c y).trans y.2⟩ rfl, h.2 (T' l) _ z (by rw [k, map_mul]; rfl), End.mul_apply]
  ring
theorem cocycle_conj_action_eq_on_ker (c : Continuous ψ) {d d' : Y.D} {T : End ℂ_[p] (Y.KernelEigenHomomorphismSpan ψ)} {a} (h : pbR Y d T a) (h' : pbR Y d' T a) {z : Y.Q → ℂ_[p]} (cz : Continuous z)
    (hz : ∀ u v, z (u * v) = z u + ψ u * z v) (w : ψ.ker) : z (KernelConj Y.A.N d w) = z (KernelConj Y.A.N d' w) := by
  let l : Y.KernelEigenHomomorphismSpan ψ := ⟨_, p0_res Y (c := fun q => z (KernelConj Y.A.N d q)) (cz.comp (continuous_cusp_conj_action Y d)) fun u v => by rw [map_mul, hz, pb_inv Y h.1 c]⟩
  have m : KernelConj Y.A.N d' w ∈ ψ.ker := (pb_inv Y h'.1 c w).trans w.2
  have n : (KernelConj Y.A.N d).symm (KernelConj Y.A.N d' w) ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, ← pb_inv Y h.1 c, MulEquiv.apply_symm_apply]; exact m
  have := (h'.2 l w ⟨_, m⟩ rfl).trans (h.2 l ⟨_, n⟩ ⟨_, m⟩ (MulEquiv.apply_symm_apply _ _).symm).symm
  simpa [l] using this
theorem forgetfulDescent_cm {β m : ℕ} (s : Y.IsCharacterOfSlopeAndLevel ψ β m) {d d' : Y.D} (h : χ (Y.M.π (Y.A.N.π d)) = 1) (h' : χ (Y.M.π (Y.A.N.π d')) = 1)
    (k : KernelConj Y.A.N d (Y.A.N.S.c 3 (ofAdd 1)) = Y.A.N.S.c 3 (ofAdd 1)) (k' : KernelConj Y.A.N d' (Y.A.N.S.c 3 (ofAdd 1)) = Y.A.N.S.c 3 (ofAdd 1))
    {z : Y.Q → ℂ_[p]} (cz : Continuous z) (hz : ∀ u v, z (u * v) = z u + ψ u * z v) (z3 : z (Y.A.N.S.c 3 (ofAdd 1)) = 0)
    (ne : z (KernelConj Y.A.N (d * d * (d' * d')) (Y.A.N.S.c 0 (ofAdd 1))) ≠ z (KernelConj Y.A.N (d' * d' * (d * d)) (Y.A.N.S.c 0 (ofAdd 1)))) :
    Y.SquaresOfActionsDoNotCommute ψ (Y.A.N.π d) (Y.A.N.π d') := by
  intro T T' o o' cm
  obtain ⟨lc, θ, -, e3, -, e0⟩ := s
  have c := lc.continuous
  obtain ⟨a, r⟩ := forgetfulDescent_on Y h o
  obtain ⟨a', r'⟩ := forgetfulDescent_on Y h' o'
  have u := forgetfulDescent_mu Y c (forgetfulDescent_mu Y c r r) (forgetfulDescent_mu Y c r' r')
  have v := forgetfulDescent_mu Y c (forgetfulDescent_mu Y c r' r') (forgetfulDescent_mu Y c r r)
  rw [sq, sq] at cm
  rw [← cm.eq, mul_comm (a' * a')] at v
  have pw : ∀ n : ℕ, z (Y.A.N.S.c 3 (ofAdd 1) ^ n) = 0 := fun n => by
    induction n with
    | zero => rw [pow_zero, IR.twistedCocycle_one hz]
    | succ n ih => rw [pow_succ, hz, ih, z3]; simp
  have := cocycle_conj_action_eq_on_ker Y c u v cz hz ⟨Y.A.N.S.c 0 (ofAdd 1) * (Y.A.N.S.c 3 (ofAdd 1) ^ β)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, e0, ← e3, ← map_pow, character_mul_character_inv_eq_one]⟩
  apply ne
  simpa only [map_mul, map_inv, map_pow, MulAut.mul_apply, k, k', hz, IR.twistedCocycle_inv hz, pw, mul_zero, neg_zero, add_zero] using this
end
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
theorem cocycle_action_triangular_form {κ : Y.Q →* R} {z : Y.Q → R} (c : Continuous κ) (cz : Continuous z) (hz : ∀ u v, z (u * v) = z u + κ u * z v)
    (k1 : κ (Y.A.N.S.c 1 (ofAdd 1)) = 1) (k3 : κ (Y.A.N.S.c 3 (ofAdd 1)) = 1) (z0 : z (Y.A.N.S.c 0 (ofAdd 1)) = 0) (z3 : z (Y.A.N.S.c 3 (ofAdd 1)) = 0)
    {d : Y.D} (h : χ (Y.M.π (Y.A.N.π d)) = 1) (k : KernelConj Y.A.N d (Y.A.N.S.c 3 (ofAdd 1)) = Y.A.N.S.c 3 (ofAdd 1)) :
    ∃ u b, ∀ q, z (KernelConj Y.A.N d q) = κ u * z q + b * (κ q - 1) := by
  obtain ⟨u, e0⟩ := exists_conj_action_cusp_eq_conj Y h 0
  obtain ⟨v, e1⟩ := exists_conj_action_cusp_eq_conj Y h 1
  have i : ∀ u, κ u * κ u⁻¹ = 1 := fun u => by rw [← map_mul, mul_inv_cancel, map_one]
  have := cz.comp (continuous_cusp_conj_action Y d)
  refine ⟨v, -z u, fun q => sub_eq_zero.1 (cocycle_eq_zero_of_cusps_eq_zero Y.A.N.S (ψ := κ) (c := fun q => z (KernelConj Y.A.N d q) - (κ v * z q + -z u * (κ q - 1)))
    (this.sub (by fun_prop)) (fun a b => ?_) ?_ ?_ ?_ q)⟩
  · rw [map_mul, hz, hz, pb_inv Y h c, map_mul]; ring
  · simp only [e0, hz, IR.twistedCocycle_inv hz, map_mul, z0]
    linear_combination (-κ (Y.A.N.S.c 0 (ofAdd 1)) * z u) * i u
  · simp only [e1, hz, IR.twistedCocycle_inv hz, map_mul, k1]
    linear_combination (-z v) * i v
  · simp only [k, k3, z3]; ring
omit [IsTopologicalRing R] in
theorem cocycle_eq_zero_on_commutator_closure {P : Type} [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) {κ : P →* R} {z : P → R} (c : Continuous κ) (cz : Continuous z)
    (h : ∀ u v, z (u * v) = z u + κ u * z v) (hy : κ (A.y (ofAdd 1)) = 1) {n : P} (hn : n ∈ ⁅A.N, A.N⁆.topologicalClosure) : z n = 0 := by
  have k : ∀ u ∈ A.N, κ u = 1 := fun u m => by
    have := congrFun (Continuous.ext_on A.gen c (c.comp (A.x.continuous.comp A.ex.continuous)) (MonoidHom.eqOn_closure (f := κ)
      (g := κ.comp (A.x.toMonoidHom.comp A.ex.toMonoidHom)) (by rintro _ (rfl | rfl) <;> simp [A.xx, A.xy, hy]))) u
    simpa [show A.ex u = 1 from m] using this
  let D : Subgroup P :=
    { carrier := {u | z u = 0}
      one_mem' := IR.twistedCocycle_one h
      mul_mem' := fun {u v} (a : z u = 0) (b : z v = 0) => show z _ = 0 by rw [h, a, b]; simp
      inv_mem' := fun {u} (a : z u = 0) => show z _ = 0 by rw [IR.twistedCocycle_inv h, a]; simp }
  refine Subgroup.topologicalClosure_minimal _ (t := D) (Subgroup.commutator_le.2 fun u a v b => show z _ = 0 from ?_) (isClosed_eq cz continuous_const) hn
  simp only [commutatorElement_def, h, IR.twistedCocycle_inv h, map_mul, k u a, k v b, k _ (inv_mem a), k _ (inv_mem b)]
  ring
end ProPGrothendieck.FourPuncturedLine
