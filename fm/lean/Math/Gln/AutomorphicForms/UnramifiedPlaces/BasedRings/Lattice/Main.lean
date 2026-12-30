import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Lattice.SpanOverInvariants
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Lattice.BlockMap
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
namespace L
abbrev T2 (n : ℕ) := AddMonoidAlgebra (WeightLaurentPolynomials n) (WeightLattice n)
def op : T2 n →ₐ[WeightLaurentPolynomials n] Module.End (WeightLaurentPolynomials n) (WeightLattice n → WeightLaurentPolynomials n) := AddMonoidAlgebra.lift _ _ _ ⟨⟨fun ν => LinearMap.funLeft _ _ (· + ν.toAdd), by ext; simp⟩, fun _ _ => by ext; simp [add_assoc]⟩
def sg : WeightLaurentPolynomials n →+* T2 n := (AddMonoidAlgebra.lift ℤ _ _ (AddMonoidAlgebra.of (WeightLaurentPolynomials n) (WeightLattice n))).toRingHom
abbrev ct : WeightLaurentPolynomials n →+* T2 n := algebraMap _ _
theorem op_s (ν : WeightLattice n) (g F a) : op (.single ν g) F a = g * F (a + ν) := by simp [op]
theorem op_eq_shiftAction (F) (a : WeightLattice n) : ∀ g, op (sg g) F a = shA F a g :=
  laurent_induction (fun ν => by simp only [shiftAction_monomial]; simp [sg, tm, op_s]) (fun f g p q => by simp [p, q]) fun r f p => by simp only [map_zsmul, LinearMap.smul_apply, Pi.smul_apply, p]
theorem op_c (g F) (a : WeightLattice n) : op (ct g) F a = g * F a := by simp [op_s]
theorem op_act (w : CoordinatePermutations n) (G : WeightLattice n → WeightLaurentPolynomials n) (S : Finset (Σ _ : Fin n, Fin n)) : ∀ a, op (∏ p ∈ S, (sg (tv p.1) - ct (tv (w p.2)))) (fun a => (gl n).act w (G a)) a = (gl n).act w (op (∏ p ∈ S, (sg (tv p.1) - ct (tv p.2))) G a) :=
  S.induction_on (by simp) fun p S m q a => by
    simp only [Finset.prod_insert m, map_mul, map_sub, Module.End.mul_apply, LinearMap.sub_apply, Pi.sub_apply, op_eq_shiftAction, op_c, act_variable, show ∀ F : WeightLattice n → WeightLaurentPolynomials n, shA F a (tv p.1) = F (a + e1 p.1) from fun F => shiftAction_monomial F a _, q]
def an (hd : BasedRingDeepChamberStatement) (F : WeightLattice n → WeightLaurentPolynomials n) : Ideal (T2 n) where
  carrier := {P | ∀ᶠ a in deep n, op P F a = 0}
  zero_mem' := .of_forall (by simp)
  add_mem' p q := (p.and q).mono fun a x => by simp [x.1, x.2]
  smul_mem' P R p := by
    show ∀ᶠ a in deep n, op (P * R) F a = 0
    rw [map_mul, Module.End.mul_apply]
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ u v => exact (u.and v).mono fun a x => by simp [x.1, x.2]
    | single ν g => exact (hd.sh p ν).mono fun a x => by rw [op_s, x, mul_zero]
theorem _root_.UnramifiedPlaces.BasedRingRigidity.lat (hd : BasedRingDeepChamberStatement) (ta : BasedRingLatticeTheorem₂) (gg : GG) : BasedRingLatticeStatement := fun n B Φ g => by
  have := (hd n).1
  obtain ⟨io, h⟩ := ta n B Φ g
  obtain ⟨Ψ, g, hs⟩ := psi hd n B Φ io g h
  obtain ⟨al, fr⟩ := gg n B Ψ g
  let F := fun a => Ψ (B.b (io a))
  let π := Ideal.Quotient.mk (an hd F)
  have eq : ∀ {P R}, π P = π R ↔ ∀ᶠ a in deep n, op P F a = op R F a := Ideal.Quotient.eq.trans (eventually_congr (.of_forall fun a => by simp [sub_eq_zero]))
  have tf : ∀ f ≠ 0, ∀ m, π.comp ct f * m = 0 → m = 0 := fun f z m e => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective m
    exact (eq (R := 0)).2 (((eq (P := ct f * P) (R := 0)).1 e).mono fun a x => by simpa [z, op_s] using x)
  have hr : ∀ r, π.comp sg (Ψ r) = π.comp ct (Ψ r) := fun r => eq.2 ((hs.2 r).mono fun a x => by rw [op_eq_shiftAction, op_c, ← map_mul, x, sh_eq, map_shiftAction])
  have he : ∀ k, π.comp sg (es n k) = π.comp ct (es n k) := fun k => let ⟨q, r, z, e⟩ := fr k; sub_eq_zero.1 (tf _ z _ (by rw [mul_sub, ← map_mul, ← hr, ← map_mul, e, hr, sub_self]))
  have pp : ∀ w, PermutationElement₃ (π.comp sg) (π.comp ct) w = π (PermutationElement₃ sg ct w) := fun w => by simp only [PermutationElement₃, map_prod, map_sub, RingHom.comp_apply]
  let W : Subgroup (CoordinatePermutations n) := {
    carrier := {w | ∀ r, (gl n).act w (Ψ r) = Ψ r}
    one_mem' _ := act_one (y := gl n) _
    mul_mem' := fun {a c} p q r => (((gl n).act_act a c _).symm.trans (congrArg _ (q r))).trans (p r)
    inv_mem' := fun {a} p r => ((congrArg _ (p r).symm).trans ((gl n).act_act a⁻¹ a _)).trans ((congrArg ((gl n).act · _) (inv_mul_cancel a)).trans (act_one (y := gl n) _)) }
  obtain ⟨h, e⟩ := (hd n).2.2.2 (fun a => op (PermutationElement₃ sg ct 1) F a * tm (-a)) (eventually_all.2 fun i =>
    ((eq (P := sg (tv i) * PermutationElement₃ sg ct 1) (R := ct (tv i) * PermutationElement₃ sg ct 1)).1 (by have := mul_Pw_eq_act_mul_Pw tf he 1 (tv i); rw [pp, act_variable] at this; exact this)).mono fun a x => by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, op_eq_shiftAction, op_c, tv, shiftAction_monomial] at x
      rw [e1, x, mul_right_comm, ← monomial_add_weight, mul_comm]; congr 2; abel)
  let A : WeightLaurentPolynomials n →ₗ[(gl n).R0] WeightLaurentPolynomials n := ⟨⟨fun f => ∑ w : W, (w.1.sign : ℤ) • (gl n).act w.1 (h * f), by simp [mul_add, Finset.sum_add_distrib]⟩, fun r f => by
    simp only [Subring.smul_def, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm h, map_mul _ r.1, fun w : CoordinatePermutations n => act_r (y := gl n) w r, mul_smul_comm]⟩
  have v : ∀ᶠ a in deep n, van n * F a = A (tm a) := (e.and ((eq (P := ct (van n)) (R := ∑ w : W, (w.1.sign : ℤ) • PermutationElement₃ sg ct w.1)).1 (by
      refine (apply_van_eq_sum_sign_smul_Pw tf he).trans ?_
      simp only [map_sum, map_zsmul, ← pp]
      rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ W)) (by simp) fun w => (w.sign : ℤ) • PermutationElement₃ (π.comp sg) (π.comp ct) w]
      refine (Finset.sum_filter_of_ne fun w _ z r => by_contra fun q => z ?_).symm
      rw [tf _ (sub_ne_zero.2 q) (PermutationElement₃ (π.comp sg) (π.comp ct) w) (by rw [map_sub, sub_mul, ← mul_Pw_eq_act_mul_Pw tf he, hr, sub_self]), smul_zero]))).mono fun a x => by
    rw [← op_c, x.2]
    simp only [map_sum, map_zsmul, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun w _ => congrArg _ ?_
    rw [← x.1, mul_assoc, ← monomial_add_weight, neg_add_cancel, monomial_zero_weight, mul_one, PermutationElement₃, PermutationElement₃, Finset.prod_sigma', Finset.prod_sigma', ← show (fun a => (gl n).act w.1 (F a)) = F from funext fun a => w.2 _, op_act, show (fun a => (gl n).act w.1 (F a)) = F from funext fun a => w.2 _]; rfl
  have z := (gl_alt (n := n)).2.1
  obtain ⟨S, bx⟩ := box (n := n)
  obtain ⟨a, x, y⟩ := (v.and (hd.all v S)).exists
  choose j hj using fun f => Ideal.mem_span_singleton.1 (bx (((Ideal.span {van n}).restrictScalars _).comap A) a (fun ν m => Ideal.mem_span_singleton.2 ⟨_, (y ν m).symm⟩) f)
  exact ⟨⟨Ψ, g, io, hs, W, h, fun q => mul_ne_zero z (g.ne _) (x.trans (by simp [A, q])), .mk' j fun f f' => mul_left_cancel₀ z (by rw [mul_add, ← hj, ← hj, ← hj, map_add]), fun f => (hj f).symm,
    v.mono fun a x => mul_left_cancel₀ z (x.trans (hj _)), fun r w m => m r, al⟩⟩
end L
end UnramifiedPlaces.BasedRingRigidity
