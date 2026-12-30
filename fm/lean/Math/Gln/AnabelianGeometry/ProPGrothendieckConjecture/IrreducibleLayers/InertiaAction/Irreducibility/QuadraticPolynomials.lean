import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Irreducibility

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
@[ext] structure c1G (R : Type) where
  z : R
  a : R
  c : R
  b : R
section
variable {R : Type} [CommRing R]
instance c1M : Mul (c1G R) := ⟨fun x y => ⟨x.z + y.z, x.a + y.a, x.c + y.c + 2 * x.z * y.a, x.b + y.b + x.z * y.c + x.z ^ 2 * y.a⟩⟩
instance c1O : One (c1G R) := ⟨⟨0, 0, 0, 0⟩⟩
instance c1I : Inv (c1G R) := ⟨fun x => ⟨-x.z, -x.a, -x.c + 2 * x.z * x.a, -x.b + x.z * x.c - x.z ^ 2 * x.a⟩⟩
theorem c1_m (x y : c1G R) : x * y = ⟨x.z + y.z, x.a + y.a, x.c + y.c + 2 * x.z * y.a, x.b + y.b + x.z * y.c + x.z ^ 2 * y.a⟩ := rfl
theorem c1_o : (1 : c1G R) = ⟨0, 0, 0, 0⟩ := rfl
theorem c1_i (x : c1G R) : x⁻¹ = ⟨-x.z, -x.a, -x.c + 2 * x.z * x.a, -x.b + x.z * x.c - x.z ^ 2 * x.a⟩ := rfl
instance quadraticPolynomial_group : Group (c1G R) := Group.ofLeftAxioms (fun _ _ _ => by ext <;> simp only [c1_m] <;> ring) (fun _ => by ext <;> simp only [c1_m, c1_o] <;> ring)
  fun _ => by ext <;> simp only [c1_m, c1_o, c1_i] <;> ring
def quadraticGroupCoordEquiv : c1G R ≃ R × R × R × R := ⟨fun x => (x.z, x.a, x.c, x.b), fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
end
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {P : Type} [Group P] [TopologicalSpace P]
instance c1F : Finite (c1G (ZMod p)) := .of_equiv _ quadraticGroupCoordEquiv.symm
omit hp in
theorem isPGroup_quadraticPolynomial_group : IsPGroup p (c1G (ZMod p)) := .of_card (n := 4) (by rw [Nat.card_congr quadraticGroupCoordEquiv]; simp only [Nat.card_prod, Nat.card_zmod]; ring)
theorem c1_rel (S : CuspidalExtension.ProPSurfaceGroup p g n P) {A : Type} [CommGroup A] (f : P →* A) : ∏ i, f (S.c i (ofAdd 1)) = 1 := by
  simpa [CuspidalExtension.rel, map_list_prod, List.map_ofFn, List.prod_ofFn, Function.comp_def] using congrArg f S.one
theorem c1_eq (S : CuspidalExtension.ProPSurfaceGroup p g 2 P) {f f' : P →* Multiplicative (ZMod p)} (l : IsLocallyConstant f) (l' : IsLocallyConstant f') (a : ∀ i, f (S.a i) = f' (S.a i)) (b : ∀ i, f (S.b i) = f' (S.b i))
    (c : f (S.c 0 (ofAdd 1)) = f' (S.c 0 (ofAdd 1))) : f = f' := by
  have r := c1_rel S f
  have r' := c1_rel S f'
  refine (S.univ _ (.of_card (n := 1) (by simp)) (fun i => f' (S.a i)) (fun i => f' (S.b i)) (fun i => f' (S.c i (ofAdd 1))) (by
    rw [CuspidalExtension.rel, List.prod_ofFn, List.prod_ofFn, r']; simp)).unique ⟨l, a, b, Fin.forall_fin_two.2 ⟨c, ?_⟩⟩ ⟨l', fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rw [Fin.prod_univ_two] at r r'
  exact mul_left_cancel ((c ▸ r).trans r'.symm)
theorem c1_b (S : CuspidalExtension.ProPSurfaceGroup p g 2 P) {z c : P →* Multiplicative (ZMod p)} (l : IsLocallyConstant z) (l' : IsLocallyConstant c) : ∃ b : P → ZMod p, ∀ x y, b (x * y) = b x + b y + (z x).toAdd * (c y).toAdd := by
  let k : P → c1G (ZMod p) := fun y => ⟨(z y).toAdd, 0, (c y).toAdd, 0⟩
  obtain ⟨t, ⟨o, ta, tb, tc⟩, -⟩ := S.univ _ isPGroup_quadraticPolynomial_group (fun i => k (S.a i)) (fun i => k (S.b i))
    ![k (S.c 0 (ofAdd 1)), ((List.ofFn fun i => k (S.a i) * k (S.b i) * (k (S.a i))⁻¹ * (k (S.b i))⁻¹).prod * k (S.c 0 (ofAdd 1)))⁻¹] (by simp [CuspidalExtension.rel])
  have e : ∀ (π : c1G (ZMod p) → ZMod p) (f : P →* Multiplicative (ZMod p)), IsLocallyConstant f → (∀ x y, π (t x * t y) = π (t x) + π (t y)) → (∀ y, ofAdd (π (k y)) = f y) → ∀ y, π (t y) = (f y).toAdd :=
    fun π f q m h y => congrArg toAdd (DFunLike.congr_fun (c1_eq S (f := .mk' (fun y => ofAdd (π (t y))) fun x y => by rw [map_mul, m, ofAdd_add]) (o.comp fun x => ofAdd (π x)) q
      (fun i => (congrArg (fun x => ofAdd (π x)) (ta i)).trans (h _)) (fun i => (congrArg (fun x => ofAdd (π x)) (tb i)).trans (h _)) ((congrArg (fun x => ofAdd (π x)) (tc 0)).trans (h _))) y)
  have e1 := e (·.z) z l (fun _ _ => rfl) fun _ => rfl
  have e2 : ∀ y, (t y).a = 0 := e (·.a) 1 (.const _) (fun _ _ => rfl) fun _ => rfl
  have e3 := e (·.c) c l' (fun _ _ => by simp only [c1_m, e2, mul_zero, add_zero]) fun _ => rfl
  exact ⟨fun y => (t y).b, fun x y => by simp only [map_mul, c1_m, e1, e2, e3, mul_zero, add_zero]⟩
theorem c1_two (p2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 o))
theorem c1_z (p2 : p ≠ 2) (S : CuspidalExtension.ProPSurfaceGroup p (g + 1) 1 P) : ∃ z : P →* Multiplicative (ZMod p), IsLocallyConstant z ∧ (z (S.a 0)).toAdd = 1 ∧ ∀ v y, IsConj (S.c 0 (ofAdd 1)) y → Commute v y → z v = 1 := by
  obtain ⟨t, ⟨o, ta, -, tc⟩, -⟩ := S.univ _ isPGroup_quadraticPolynomial_group (Fin.cons ⟨1, 0, 0, 0⟩ 1) (Fin.cons ⟨0, 1, 0, 0⟩ 1) ![⟨0, 0, -2, -1⟩] (by
    simp only [CuspidalExtension.rel, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Pi.one_apply, mul_one, inv_one, List.ofFn_const, List.prod_cons, List.prod_replicate, one_pow, List.ofFn_zero, List.prod_nil, Matrix.cons_val_zero]
    ext <;> simp only [c1_m, c1_o, c1_i] <;> ring)
  refine ⟨.mk' (fun y => ofAdd (t y).z) fun x y => by rw [map_mul]; rfl, o.comp fun x => ofAdd x.z, congrArg (·.z) (ta 0), fun v y h c => ?_⟩
  obtain ⟨q, rfl⟩ := isConj_iff.1 h
  have := congrArg (fun y => (t y).b) c.eq
  simp only [map_mul, map_inv, tc, Matrix.cons_val_zero, c1_m, c1_i] at this
  exact congrArg ofAdd (show (t v).z = 0 from (mul_eq_zero.1 (by linear_combination -this)).resolve_left (c1_two p2))
theorem c1_holds : C1 := by
  intro p _ g n X D O p2 g2 _ _ n1 ph U c cc h
  have k1 : U.A.φ (U.A.N.S.c (Fin.last n) (ofAdd 1)) = 1 := U.A.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl))
  suffices s : c (U.A.N.S.c (Fin.last n) (ofAdd 1)) = 1 by
    have k : U.A.φ.toMonoidHom.ker ≤ c.ker := fun y m => closure_minimal (Subgroup.normalClosure_le_normal (N := c.ker) (Set.singleton_subset_iff.2 s)) (isClosed_singleton.preimage cc) (U.A.ker.le m)
    obtain ⟨f, e⟩ : ∃ f : X.F →* Multiplicative (ZMod p), ∀ y, f (U.A.φ y) = c y := ⟨_, U.A.φ.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv U.A.onto) ⟨c, k⟩⟩
    exact fun y m => (e y).symm.trans (ph f ((U.A.φ.continuous.isClosedMap.isQuotientMap U.A.φ.continuous U.A.onto).continuous_iff.2 (cc.congr fun y => (e y).symm)) m)
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact (Fin.prod_univ_one _).symm.trans (c1_rel U.A.N.S c)
  obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  obtain ⟨z, l, z1, z2⟩ := c1_z p2 X.M.S
  obtain ⟨b, hb⟩ := c1_b U.A.N.S (z := z.comp U.A.φ.toMonoidHom) (l.comp_continuous U.A.φ.continuous) ((IsLocallyConstant.iff_continuous c).2 cc)
  replace hb : ∀ x y, b (x * y) = b x + b y + (z (U.A.φ x)).toAdd * (c y).toAdd := hb
  obtain ⟨a, ha⟩ := U.A.onto (X.M.S.a 0)
  obtain ⟨e, e1, e2, e3⟩ := U.A.pt (X.M.j (U.A.φ a))
  simp only [MonoidHom.id_apply, Mx_proj_comp_j, map_one, Units.val_one] at e2 e3
  have e4 : X.M.π (U.A.N.π (e * (U.A.N.j a)⁻¹)) = 1 := by rw [map_mul, map_inv, Mx_proj_comp_j, e1, inv_one, mul_one, Mx_proj_comp_j]
  have mk := (U.A.N.mark _ _ (j_kernelConj U.A.N (e * (U.A.N.j a)⁻¹))).1 0
  have s1 : ∀ y, U.A.φ (KernelConj U.A.N (e * (U.A.N.j a)⁻¹) y) = U.A.φ y := fun y => X.M.inj (by rw [← U.A.fj, j_kernelConj]; simp only [map_mul, map_inv, e2, U.A.fj]; group)
  have s2 := h _ e4
  have s3 : KernelConj U.A.N (e * (U.A.N.j a)⁻¹) (a * U.A.N.S.c 1 (ofAdd 1) * a⁻¹) = U.A.N.S.c 1 (ofAdd 1) := U.A.N.inj (.trans (by rw [j_kernelConj]; simp only [map_mul, map_inv]; group) (show e * U.A.N.j (U.A.N.S.c 1 (ofAdd 1)) * e⁻¹ = _ from e3))
  rw [show (X.χ.comp (X.M.π.toMonoidHom.comp (MonoidHom.id X.E))) (U.A.N.π (e * (U.A.N.j a)⁻¹)) = 1 from (congrArg X.χ e4).trans (map_one _), Units.val_one] at mk
  generalize KernelConj U.A.N (e * (U.A.N.j a)⁻¹) = σ at mk s1 s2 s3
  replace k1 : U.A.φ (U.A.N.S.c 1 (ofAdd 1)) = 1 := k1
  have r := congrArg toAdd ((Fin.prod_univ_two _).symm.trans (c1_rel U.A.N.S c))
  rw [toAdd_mul, toAdd_one] at r
  refine congrArg ofAdd (show (c (U.A.N.S.c 1 (ofAdd 1))).toAdd = 0 from ?_)
  obtain mk | mk := Fin.exists_fin_two.1 mk
  swap
  · have := (isConj_iff_eq.1 (c.map_isConj mk)).trans (s2 _)
    rw [← this, ← two_mul] at r
    exact (mul_eq_zero.1 r).resolve_left (c1_two p2)
  obtain ⟨v, hv⟩ := isConj_iff.1 mk
  have cj : ∀ q y, z (U.A.φ y) = 1 → b (q * y * q⁻¹) = b y + (z (U.A.φ q)).toAdd * (c y).toAdd := fun q y o => by
    have := hb (q * y * q⁻¹) q
    simp only [inv_mul_cancel_right, hb q y, map_mul, map_inv, o, mul_one, mul_inv_cancel, toAdd_one] at this
    linear_combination -this
  let d : U.P →* Multiplicative (ZMod p) := .mk' (fun y => ofAdd (b (σ y) - b y)) fun x y => by
    rw [map_mul, hb, hb, s1, s2, ← ofAdd_add]; congr 1; ring
  have od : IsConj _ (U.A.φ (U.A.N.S.c 0 (ofAdd 1))) := U.A.old 0
  have d0 : d (U.A.N.S.c 0 (ofAdd 1)) = 1 := congrArg ofAdd (show b _ - b _ = 0 by
    rw [← hv, cj _ _ (z2 _ _ od (.refl _)), z2 (U.A.φ v) _ od (mul_inv_eq_iff_eq_mul.1 (by rw [← map_inv, ← map_mul, ← map_mul]; exact (congrArg _ hv).trans (s1 _)))]
    simp)
  have d1 := (Fin.prod_univ_two _).symm.trans (c1_rel U.A.N.S d)
  rw [d0, one_mul] at d1
  have d2 : b _ - b _ = 0 := congrArg toAdd (show d (a * U.A.N.S.c 1 (ofAdd 1) * a⁻¹) = 1 by rw [map_mul, map_mul, map_inv, d1, mul_one, mul_inv_cancel])
  rw [s3, cj _ _ (by rw [k1, map_one]), ha, z1] at d2
  linear_combination -d2
end ProPGrothendieck.IR.LogKillsPowerClasses
