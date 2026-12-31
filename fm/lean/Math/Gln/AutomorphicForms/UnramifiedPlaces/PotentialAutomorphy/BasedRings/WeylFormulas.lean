import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremGroupRings
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.VandermondeDivisibility

open MeasureTheory
open scoped Classical

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
namespace BasedRingLatticeTheorem
open ChamberAlternants
open N.BasedRingsWithPoints.PointedBasedRing (PointCoefficients tr ad ms)
variable {n : ℕ}

abbrev toBasedRing (D : Based n) : BasedRingRigidity.Br where
  A := D.A
  s := D.bar
  E := D.O
  b := D.b
  o := D.one
  one := D.b_one
  pos := D.nonneg
  du u := ⟨_, D.bar_b u⟩
  ort u v := by rw [D.bar_b]; exact D.adj u v
  d := D.rk
  dp u := (D.rk_pos u).1
  ds := addMonoidHom_ext_basis D (D.rk.comp D.bar).toAddMonoidHom D.rk.toAddMonoidHom fun o => (congrArg D.rk (D.bar_b o)).trans (D.rk_pos o).2
  x := D.b D.x
  hx := ⟨_, rfl⟩
  gen u := by rw [D.bar_b]; exact D.gen u
  gr a c h := by rw [D.bar_b]; exact by_contra fun z => h (D.graded a c z)

theorem bar_multisetSum_eq_map_neg (s : Multiset (WeightLattice n)) : bar (sm s) = sm (s.map (-·)) := by
  simp only [sm, map_multiset_sum, Multiset.map_map, Function.comp_def]
  exact congrArg _ (Multiset.map_congr rfl fun t _ => bar_monomial₂ t)
theorem ev_one_multisetSum_eq_card (s : Multiset (WeightLattice n)) : BasedRingRigidity.ev 1 (sm s) = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetSum_zero₂]
  | cons a s h => rw [multisetSum_cons, map_add, h, show AddMonoidAlgebra.single a 1 = tm a from rfl, BasedRingRigidity.eval_monomial_circle]; simp [N.BasedRingsWithPoints.PointedBasedRing.mon, add_comm]
theorem multisetSum_single_eq_esymm_one : sm (Finset.univ.val.map fun i : Fin n => (Pi.single i 1 : WeightLattice n)) = es n 1 := by rw [multisetSum_univ_map, BasedRingRigidity.es1]; rfl
theorem toBasedRing_generic_of_generic {D : Based n} (Ψ : D.Map (WeightLattice n)) (h : Ψ.Generic) : (toBasedRing D).IsGenericMap₂ (n := n) (iφ Ψ) :=
  ⟨(iφ_b Ψ D.x).trans (h ▸ multisetSum_single_eq_esymm_one),
    addMonoidHom_ext_basis D ((iφ Ψ).comp D.bar).toAddMonoidHom (bar.comp (iφ Ψ)).toAddMonoidHom fun o => by
      show iφ Ψ (D.bar _) = bar (iφ Ψ _)
      rw [D.bar_b, iφ_b, iφ_b, Ψ.dual, bar_multisetSum_eq_map_neg],
    fun (u : D.O) η => by
      show 0 ≤ (iφ Ψ (D.b u)).coeff η
      rw [iφ_b, coeff_multisetSum_eq_count]; exact Nat.cast_nonneg _,
    addMonoidHom_ext_basis D ((BasedRingRigidity.ev 1).comp (iφ Ψ)).toAddMonoidHom ((Int.castRingHom ℂ).comp D.rk).toAddMonoidHom fun o => by
      show BasedRingRigidity.ev 1 (iφ Ψ _) = ((D.rk _ : ℤ) : ℂ)
      rw [iφ_b, ev_one_multisetSum_eq_card, ← Ψ.card, Int.cast_natCast]⟩
theorem exists_generic_map_of_ringHom {D : Based n} (Φ : D.A →+* WeightLaurentPolynomials n) (h : (toBasedRing D).IsGenericMap₂ Φ) : ∃ Ψ : D.Map (WeightLattice n), Ψ.Generic ∧ ∀ r, Ψ.φ r = cst _ (Φ r) := by
  choose w hw using fun o : D.O => exists_multisetSum_eq_of_coeff_nonneg (f := Φ (D.b o)) (h.2.2.1 o)
  refine ⟨⟨(cst _).comp Φ, w, fun o => ?_, fun o => ?_, fun o => multisetSum_injective ?_⟩, multisetSum_injective ((hw _).trans (h.1.trans multisetSum_single_eq_esymm_one.symm)), fun _ => rfl⟩
  · rw [← intCast_multisetSum_eq_sum_single, hw]; rfl
  · have : BasedRingRigidity.ev 1 (Φ (D.b o)) = ((D.rk (D.b o) : ℤ) : ℂ) := h.2.2.2 (D.b o)
    rw [← hw, ev_one_multisetSum_eq_card] at this; exact_mod_cast this
  · rw [← bar_multisetSum_eq_map_neg, hw, hw, ← D.bar_b]; exact h.2.1 _

def tc : Multiplicative UnitAddCircle →* Circle := ⟨⟨fun t => t.toAdd.toCircle, AddCircle.toCircle_zero⟩, fun _ _ => AddCircle.toCircle_add _ _⟩
def kap : AddMonoidAlgebra ℤ UnitAddCircle →+* PointCoefficients := (AddMonoidAlgebra.lift ℤ PointCoefficients UnitAddCircle ((MonoidAlgebra.of ℤ Circle).comp tc)).toRingHom
theorem kap_s (t r) : kap (.single t r) = .single t.toCircle r := by simp [kap]; rfl
theorem tr_s (z : Circle) (r : ℤ) : tr (.single z r) = r * z := by simp [tr]; exact .inl rfl
theorem ad_s (k) (z : Circle) (r : ℤ) : ad k (.single z r) = .single (z ^ k) r := by simp [ad]
theorem tr_kap (f) : tr (kap f) = ev circlePoint₂ (cst _ f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [ev_zero]
  | add f g p q => simp only [map_add, ev_add, p, q]
  | single t r => rw [kap_s, tr_s, cst_s, ev_s]; rfl
def pt {D : Based n} (Q : D.Point) : D.A →+* PointCoefficients := kap.comp (iφ Q)
theorem tr_pt {D : Based n} (Q : D.Point) (r) : tr (pt Q r) = Q.tr r := (tr_kap _).trans (congrArg _ (cst_iφ Q r))
theorem pt_b {D : Based n} (Q : D.Point) (o) : pt Q (D.b o) = kap (sm (Q.wt o)) := congrArg kap (iφ_b Q o)
theorem character_negated_multiset_spec (s : Multiset UnitAddCircle) : kap (sm (s.map (-·))) = ad (-1) (kap (sm s)) ∧ (∀ c, 0 ≤ (kap (sm s)).coeff c) ∧ tr (ad 0 (kap (sm s))) = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetSum_zero₂]
  | cons a s h =>
    simp only [Multiset.map_cons, multisetSum_cons, map_add, kap_s, ad_s, tr_s, h.1, h.2.2]
    refine ⟨by simp [AddCircle.toCircle_neg], fun c => ?_, by simp [add_comm]⟩
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
    refine add_nonneg ?_ (h.2.1 c)
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]; positivity
theorem isPt {D : Based n} (Q : D.Point) {α : Fin n → UnitAddCircle} (h : Q.wt D.x = Finset.univ.val.map α) : (toBasedRing D).IsPt (pt Q) fun i => (α i).toCircle :=
  ⟨(pt_b Q D.x).trans (by rw [h, multisetSum_univ_map, map_sum]; simp only [kap_s]; rfl),
    addMonoidHom_ext_basis D ((pt Q).comp D.bar).toAddMonoidHom ((ad (-1)).comp (pt Q)).toAddMonoidHom fun o => by
      show pt Q (D.bar _) = ad (-1) (pt Q _)
      rw [D.bar_b, pt_b, pt_b, Q.dual, (character_negated_multiset_spec _).1],
    fun (u : D.O) c => by
      show 0 ≤ (pt Q (D.b u)).coeff c
      rw [pt_b]; exact (character_negated_multiset_spec _).2.1 c,
    addMonoidHom_ext_basis D (tr.comp ((ad 0).comp (pt Q))).toAddMonoidHom ((Int.castRingHom ℂ).comp D.rk).toAddMonoidHom fun o => by
      show tr (ad 0 (pt Q _)) = ((D.rk _ : ℤ) : ℂ)
      rw [pt_b, (character_negated_multiset_spec _).2.2, ← Q.card, Int.cast_natCast]⟩
theorem exists_weights_eq_map {D : Based n} (Q : D.Point) : ∃ α : Fin n → UnitAddCircle, Q.wt D.x = Finset.univ.val.map α :=
  list_ex (by have := Q.card D.x; rw [D.rk_x] at this; exact_mod_cast this)
theorem toCircle_sum_eq_prod (α : Fin n → UnitAddCircle) : (Finset.univ.val.map α).sum.toCircle = ∏ i, (α i).toCircle :=
  map_prod tc (fun i => Multiplicative.ofAdd (α i)) Finset.univ

abbrev toDimensionData (D : Based n) (𝒬 : Set D.Point) (h : Based.Points 𝒬) : BasedRingRigidity.BasedRingWithPoints n where
  toBr := toBasedRing D
  Pt := {p | ∃ Q ∈ 𝒬, ∃ α : Fin n → UnitAddCircle, Q.wt D.x = Finset.univ.val.map α ∧ p = (pt Q, fun i => (α i).toCircle)}
  pt := by rintro _ ⟨Q, _, α, e, rfl⟩; exact isPt Q e
  nn r p := h.nn r fun Q m => by
    obtain ⟨α, e⟩ := exists_weights_eq_map Q
    rw [← tr_pt]
    exact p (pt Q, fun i => (α i).toCircle) ⟨Q, m, α, e, rfl⟩
  om r r' c z l p := by
    obtain ⟨o, v, w, a, b, d, e⟩ := h.om r r' c z l fun Q m => by
      obtain ⟨α, e⟩ := exists_weights_eq_map Q
      rw [← tr_pt, ← tr_pt, e, circlePoint₂, toCircle_sum_eq_prod]
      exact p (pt Q, fun i => (α i).toCircle) ⟨Q, m, α, e, rfl⟩
    refine ⟨o, v, w, b, d, by rw [← D.bar_b] at e; exact e, ?_⟩
    rintro _ ⟨Q, m, α, e, rfl⟩
    refine (pt_b Q o).trans ?_
    rw [a Q m, e, ← Multiset.cons_zero, multisetSum_cons, multisetSum_zero₂, add_zero, kap_s, toCircle_sum_eq_prod]; rfl

theorem ev_cst (α : Fin n → UnitAddCircle) (f : WeightLaurentPolynomials n) : ev (mon fun i => circlePoint₂ (α i)) (cst _ f) = BasedRingRigidity.ev (fun i => (α i).toCircle) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [ev_zero]
  | add f g p q => simp only [map_add, ev_add, p, q]
  | single t r =>
    rw [cst_s, ev_s, BasedRingRigidity.ev, RingHom.comp_apply, N.BasedRingsWithPoints.PointedBasedRing.pushforward_single₃, tr_s]
    congr 1
    exact ((map_prod Circle.coeHom (fun i => (α i).toCircle ^ t i) _).trans (Finset.prod_congr rfl fun i _ => Circle.coe_zpow (α i).toCircle (t i))).symm
theorem prm_cst_eq_cst_act (γ : Equiv.Perm (Fin n)) (f : WeightLaurentPolynomials n) : permuteVariables γ (cst _ f) = cst _ ((gl n).act γ f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [permuteVariables]
  | add f g p q => simp only [map_add, ← p, ← q]; exact AddMonoidAlgebra.mapDomain_add _ _ _
  | single t r =>
    rw [cst_s, permuteVariables, AddMonoidAlgebra.mapDomain_single, ← cst_s]
    exact congrArg (cst _) (AddMonoidAlgebra.mapDomain_single (f := fun κ : WeightLattice n => κ ∘ γ.symm) (a := t) (r := r)).symm
theorem intCast_monomial_eq_single (a : WeightLattice n) : cst _ (tm a) = .single a 1 := (cst_s a 1).trans (by rw [Int.cast_one])
theorem exists_vandermonde_eq_int_mul : ∃ e : ℤ, torusVandermondeDet n = cst _ ((e : WeightLaurentPolynomials n) * van n) := ⟨∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1), by
  simp only [torusVandermondeDet, Matrix.det_vandermonde, van, Int.cast_prod, ← Finset.prod_mul_distrib, map_prod, Int.cast_neg, Int.cast_one, neg_one_mul, neg_sub, map_sub, tv, intCast_monomial_eq_single, tX]⟩
theorem intCast_elementary_eq_esymm (k) : cst _ (es n k) = (Finset.univ.val.map tX).esymm k := by
  simp only [es, Finset.esymm_map_val, map_sum, map_prod, tv, intCast_monomial_eq_single]; rfl
end BasedRingLatticeTheorem
open BasedRingLatticeTheorem ChamberAlternants

theorem lattice : Lattice := fun n _ D 𝒬 h ⟨Ψ₀, g₀⟩ => by
  obtain ⟨L, g, ⟨δ, d1, d2⟩, fac, int, sy, a, a1, a2, a3⟩ := BasedRingRigidity.weyl (toDimensionData D 𝒬 h) (iφ Ψ₀) (toBasedRing_generic_of_generic Ψ₀ g₀)
  obtain ⟨Ψ, gn, e⟩ := exists_generic_map_of_ringHom (D := D) L.Ψ L.gn
  obtain ⟨ε, v⟩ := exists_vandermonde_eq_int_mul (n := n)
  have z : ∀ r, L.Ψ r ≠ 0 → Ψ.φ r ≠ 0 := fun r p => by rw [e]; exact (map_ne_zero_iff _ cst_inj).2 p
  refine ⟨Ψ, L.W, cst _ ((ε : WeightLaurentPolynomials n) * L.h), cst _ g, gn, fun γ m r => ?_, ⟨a, L.io, a1, fun a' m => ?_⟩, symm_of _ fun k => ?_, ⟨δ, z _ d1, fun Q q => ?_⟩, ?_, fun r p => ?_⟩
  · rw [e, prm_cst_eq_cst_act]; exact congrArg _ (L.inv r γ m)
  · have : L.Ψ (D.b (L.io a')) = L.j (tm a') := by
      rcases m with rfl | ⟨i, rfl⟩
      exacts [a2, a3 i]
    rw [e, v, ← map_mul]
    erw [this]
    rw [mul_assoc, L.hj, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← intCast_monomial_eq_single, ← map_mul, prm_cst_eq_cst_act, mul_smul_comm, map_zsmul, mul_assoc, map_mul ((gl n).act γ.1) (ε : WeightLaurentPolynomials n), map_intCast]
  · obtain ⟨r, r', p, q⟩ := sy k
    refine ⟨r, r', z r p, ?_⟩
    rw [e, e, ← intCast_elementary_eq_esymm, ← map_mul, mul_comm]; exact congrArg _ q.symm
  · obtain ⟨α, s⟩ := exists_weights_eq_map Q
    obtain ⟨w, t⟩ := d2 _ _ (isPt Q s) (by rw [tr_pt]; exact q)
    refine ⟨α ∘ w, ?_, fun r => ?_⟩
    · rw [s, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    · rw [e, ev_cst, ← tr_pt]; exact t r
  · rw [v, fac, ← map_mul, mul_left_comm]
  · refine le_trans (le_of_eq ?_) (int r (by rintro _ ⟨Q, m, α, _, rfl⟩; exact (p Q m).trans_eq (congrArg Complex.re (tr_pt Q r).symm)))
    have := congrArg Complex.re (int_ev (cst _ (g * bar g * L.Ψ r)))
    rw [cst_co, Complex.intCast_re] at this
    rw [← this, ← RCLike.re_to_complex, ← integral_re (ev_i _)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [e, ev_cst]
    rw [map_mul, BasedRingRigidity.TorusDensity.ev_sq, RCLike.re_to_complex, Complex.re_ofReal_mul]
end UnramifiedPlaces.PotentialAutomorphy
