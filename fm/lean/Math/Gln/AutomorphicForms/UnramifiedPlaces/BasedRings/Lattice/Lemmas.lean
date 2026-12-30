import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Defs
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
theorem xn_ind {p : WeightLattice n → Prop} (z : p 0) (s : ∀ a i, p a → p (a + e1 i) ∧ p (a - e1 i)) (a) : p a := by
  have (i) (k : ℤ) : ∀ a, p a → p (a + k • e1 i) := k.induction_on (by simp) (fun k q a h => by simpa [add_smul, add_assoc] using (s _ i (q a h)).1) fun k q a h => by
    simpa [sub_smul, add_sub_assoc] using (s _ i (q a h)).2
  have e : a = ∑ i, a i • e1 i := by ext j; simp [e1, Pi.single_apply]
  rw [e]; exact Finset.univ.induction_on (by simpa) fun i S m q => by rw [Finset.sum_insert m, add_comm]; exact this _ _ _ q
theorem es1 : es n 1 = ∑ i, tm (e1 i) := by simp [es, Multiset.esymm, Multiset.powersetCard_one, List.sum_ofFn]; rfl
section
variable {M M' : Type} [AddCommGroup M] [AddCommGroup M'] (F : WeightLattice n → M)
def shA (a : WeightLattice n) : WeightLaurentPolynomials n →+ M := (Finsupp.liftAddHom fun ν => zmultiplesHom M (F (a + ν))).comp (AddMonoidHom.mk' (·.coeff) fun _ _ => by simp)
theorem sh_eq (f a) : sh f F a = shA F a f := rfl
@[simp] theorem shiftAction_monomial (a ν) : shA F a (tm ν) = F (a + ν) := by rw [← sh_eq]; simp [sh, tm]
theorem shiftAction_one (a) : shA F a 1 = F a := (shiftAction_monomial F a 0).trans (by rw [add_zero])
theorem shiftAction_monomial_mul (a ν f) : shA F a (tm ν * f) = shA F (a + ν) f :=
  laurent_addHom_ext (f := (shA F a).comp (AddMonoidHom.mulLeft (tm ν))) (fun c => by simp [← monomial_add_weight, add_assoc]) f
theorem shiftAction_mul (a f g) : shA F a (f * g) = shA (fun c => shA F c g) a f :=
  laurent_addHom_ext (f := (shA F a).comp (AddMonoidHom.mulRight g)) (fun c => by simp [shiftAction_monomial_mul]) f
theorem map_shiftAction {H : Type} [FunLike H M M'] [AddMonoidHomClass H M M'] (θ : H) (a f) : θ (shA F a f) = shA (fun c => θ (F c)) a f :=
  laurent_addHom_ext (f := (θ : M →+ M').comp (shA F a)) (fun c => by simp) f
theorem shiftAction_addHom_monomial (j : WeightLaurentPolynomials n →+ M) (a f) : shA (fun c => j (tm c)) a f = j (tm a * f) :=
  laurent_addHom_ext (g := j.comp (AddMonoidHom.mulLeft (tm a))) (fun c => by simp [monomial_add_weight]) f
variable {F}
theorem shiftAction_congr {G : WeightLattice n → M} {a f} (h : ∀ ν ∈ f.coeff.support, F (a + ν) = G (a + ν)) : shA F a f = shA G a f := Finset.sum_congr rfl fun ν m => congrArg (f.coeff ν • ·) (h ν m)
theorem BasedRingDeepChamberStatement.sh (h : BasedRingDeepChamberStatement) {p : WeightLattice n → Prop} (e : ∀ᶠ a in deep n, p a) (ν) : ∀ᶠ a in deep n, p (a + ν) := ((h n).2.1 ν).eventually e
theorem BasedRingDeepChamberStatement.all (h : BasedRingDeepChamberStatement) {p : WeightLattice n → Prop} (e : ∀ᶠ a in deep n, p a) (S : Finset (WeightLattice n)) : ∀ᶠ a in deep n, ∀ ν ∈ S, p (a + ν) := (eventually_all_finset S).2 fun ν _ => h.sh e ν
theorem BasedRingDeepChamberStatement.congr (h : BasedRingDeepChamberStatement) {G : WeightLattice n → M} (e : ∀ᶠ a in deep n, F a = G a) (f) : ∀ᶠ a in deep n, shA F a f = shA G a f := (h.all e _).mono fun _ => shiftAction_congr
end
theorem eval_monomial_circle (g : Fin n → Circle) (a) : ev g (tm a) = mon g a := by simp [ev, tm, pushforward_single₃, tr]; rfl
theorem ev1 (f : WeightLaurentPolynomials n) : ev 1 f = shA (fun _ => (1 : ℤ)) 0 f := laurent_addHom_ext (f := (ev 1).toAddMonoidHom) (g := (Int.castAddHom ℂ).comp _) (fun a => by simp [eval_monomial_circle, mon]) f
namespace Br
variable (B : Br)
def εA : B.A →ₗ[ℤ] ℤ := B.b.coord B.o
theorem ε_eq (v) : B.ε v = B.εA v := rfl
theorem trace_mul_star_basis_eq_repr (v u) : B.ε (v * B.s (B.b u)) = B.b.repr v u :=
  LinearMap.congr_fun (B.b.ext (f₁ := B.εA.comp (LinearMap.mulRight ℤ (B.s (B.b u)))) (f₂ := B.b.coord u) fun e => (B.ort e u).trans (by simp [Finsupp.single_apply])) v
theorem eq_sum (v) : v = ∑ u ∈ (B.b.repr v).support, B.b.repr v u • B.b u := by
  conv_lhs => rw [← B.b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
theorem trace_mul_star_eq_sum_repr (v v') : B.ε (v * B.s v') = ∑ u ∈ (B.b.repr v').support, B.b.repr v u * B.b.repr v' u := by
  conv_lhs => rw [B.eq_sum v']
  simp only [map_sum, Finset.mul_sum, map_zsmul, mul_smul_comm, ε_eq, smul_eq_mul]
  exact Finset.sum_congr rfl fun u _ => by rw [← ε_eq, trace_mul_star_basis_eq_repr, mul_comm]
theorem ε_s (v) : B.ε (B.s v) = B.ε v :=
  LinearMap.congr_fun (B.b.ext (f₁ := B.εA.comp B.s.toAddMonoidHom.toIntLinearMap) (f₂ := B.εA) fun e => by
    have := B.ort B.o e; rw [B.one, one_mul] at this; exact this.trans (by simp [εA, Finsupp.single_apply, eq_comm])) v
@[simp] theorem s_s (v) : B.s (B.s v) = v := B.b.repr.injective (Finsupp.ext fun u => by
  obtain ⟨u', e⟩ := B.du u
  obtain ⟨u'', e'⟩ := B.du u'
  have : u'' = u := by_contra fun q => by
    have a := B.ort u' u'; have b := B.ort u'' u
    rw [e', if_pos rfl] at a; rw [e, if_neg q, mul_comm, a] at b; exact one_ne_zero b
  rw [← trace_mul_star_basis_eq_repr, ← map_mul, ε_s, ← this, ← e', ← map_mul, ε_s, ← e, trace_mul_star_basis_eq_repr, this])
theorem trace_mul_star_symm (v v') : B.ε (v * B.s v') = B.ε (v' * B.s v) := by rw [← ε_s, map_mul, s_s, mul_comm]
theorem eq_zero_of_trace_mul_star_eq_zero {v} (z : B.ε (v * B.s v) = 0) : v = 0 := by
  rw [trace_mul_star_eq_sum_repr, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _] at z
  exact B.b.repr.injective (Finsupp.ext fun u => by_contra fun q => q (by simpa using z u (by simpa using q)))
theorem repr_mul_basis_reciprocity (r u v) : B.b.repr (r * B.b u) v = B.b.repr (B.s r * B.b v) u := by rw [← trace_mul_star_basis_eq_repr, ← trace_mul_star_basis_eq_repr, trace_mul_star_symm, map_mul, mul_left_comm, mul_assoc]
theorem ind {p : B.A → Prop} (t : ∀ u, p (B.b u)) (z : p 0) (a : ∀ f g, p f → p g → p (f + g)) (s : ∀ (k : ℤ) f, p f → p (k • f)) (v) : p v := by
  rw [B.eq_sum v]; exact Finset.sum_induction _ p a z fun u _ => s _ _ (t u)
variable {B}
theorem nn_ind {p : B.A → Prop} (t : ∀ u, p (B.b u)) (z : p 0) (a : ∀ f g, p f → p g → p (f + g)) {v} (h : 0 ≤ B.b.repr v) : p v := by
  rw [B.eq_sum v]; refine Finset.sum_induction _ p a z fun u _ => ?_
  obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (h u)
  rw [e, natCast_zsmul]; exact k.rec (by simpa) fun k q => succ_nsmul (B.b u) k ▸ a _ _ q (t u)
theorem nn_b (u) : 0 ≤ B.b.repr (B.b u) := fun v => by simp [Finsupp.single_apply]; positivity
theorem nn_mul {v w} (a : 0 ≤ B.b.repr v) (c : 0 ≤ B.b.repr w) : 0 ≤ B.b.repr (v * w) :=
  nn_ind (p := fun v => 0 ≤ B.b.repr (v * w)) (fun u => nn_ind (p := fun w => 0 ≤ B.b.repr (B.b u * w)) (B.pos u) (by simp) (fun _ _ p q => by rw [mul_add, map_add]; exact add_nonneg p q) c)
    (by simp) (fun _ _ p q => by rw [add_mul, map_add]; exact add_nonneg p q) a
theorem nn_pow {v} (a : 0 ≤ B.b.repr v) (k : ℕ) : 0 ≤ B.b.repr (v ^ k) := k.rec (by rw [pow_zero, ← B.one]; exact nn_b _) fun k q => pow_succ v k ▸ nn_mul q a
theorem nn_s {v} (a : 0 ≤ B.b.repr v) : 0 ≤ B.b.repr (B.s v) :=
  nn_ind (p := fun v => 0 ≤ B.b.repr (B.s v)) (fun u => let ⟨_, e⟩ := B.du u; e ▸ nn_b _) (by simp) (fun _ _ p q => by rw [map_add, map_add]; exact add_nonneg p q) a
theorem nn_x : 0 ≤ B.b.repr B.x := let ⟨_, e⟩ := B.hx; e ▸ nn_b _
theorem nn_sub {v u} (a : 0 ≤ B.b.repr v) (c : B.b.repr v u ≠ 0) : 0 ≤ B.b.repr (v - B.b u) := fun w => by
  have := a w; have := lt_of_le_of_ne (a u) c.symm
  simp only [map_sub, B.b.repr_self, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply] at *; split_ifs with q
  · subst q; omega
  · omega
theorem le_gen (u) : ∃ a c : ℕ, 0 ≤ B.b.repr (B.x ^ a * B.s B.x ^ c - B.b u) := let ⟨a, c, e⟩ := B.gen u; ⟨a, c, nn_sub (nn_mul (nn_pow nn_x a) (nn_pow (nn_s nn_x) c)) e⟩
theorem nn_d {v} (a : 0 ≤ B.b.repr v) : 0 ≤ B.d v := nn_ind (p := fun v => 0 ≤ B.d v) (fun u => (B.dp u).le) (by simp) (fun _ _ p q => by rw [map_add]; exact add_nonneg p q) a
variable {Φ : B.A →+* WeightLaurentPolynomials n} (g : B.IsGenericMap₂ Φ)
include g
theorem IsGenericMap₂.ne (u) : Φ (B.b u) ≠ 0 := fun z => by have := g.2.2.2 (B.b u); rw [z, map_zero] at this; exact (B.dp u).ne (by exact_mod_cast this)
theorem IsGenericMap₂.nn {v} (a : 0 ≤ B.b.repr v) (η) : 0 ≤ (Φ v).coeff η := nn_ind (p := fun v => 0 ≤ (Φ v).coeff η) (g.2.2.1 · η) (by simp) (fun _ _ p q => by rw [map_add]; exact add_nonneg p q) a
theorem IsGenericMap₂.dx : B.d B.x = n := by have := g.2.2.2 B.x; rw [g.1, es1] at this; simp [eval_monomial_circle, mon] at this; exact_mod_cast this.symm
end Br
end UnramifiedPlaces.BasedRingRigidity
