import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.W Finset
section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharP K p]
theorem exists_int_norm_sub_le_artinSchreier (b : K) : ∃ j : ℤ, ‖b - j‖ ≤ ‖b ^ p - b‖ := by
  by_cases h : ∃ j : ℤ, ‖b - j‖ < 1
  · obtain ⟨j, h⟩ := h
    refine ⟨j, le_of_eq ?_⟩
    have e : b ^ p - b = (b - j) * ((b - j) ^ (p - 1) + -1) := by
      rw [mul_add, mul_pow_sub_one hp.1.ne_zero, sub_pow_char, ← frobenius_def p (j : K), map_intCast]; ring
    have l : ‖(b - j) ^ (p - 1)‖ < ‖(-1 : K)‖ := by
      rw [norm_pow, norm_neg, norm_one]; exact pow_lt_one₀ (norm_nonneg _) h (Nat.sub_ne_zero_of_lt hp.1.one_lt)
    rw [e, norm_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne, max_eq_right l.le]; simp
  · push Not at h
    have r := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rw [ZMod.card] at r
    have q := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (p := (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)))
      (Polynomial.monic_X_pow_sub (by simpa using hp.1.one_lt)) (by rw [r, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.1.one_lt]; simp)
    have e := congrArg (Polynomial.eval₂RingHom (ZMod.castHom dvd_rfl K) b) q
    rw [r, ← Finset.prod_eq_multiset_prod] at e
    simp only [map_prod, map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C] at e
    refine ⟨0, ?_⟩
    rw [← e, norm_prod, ← mul_prod_erase _ _ (mem_univ 0), map_zero, Int.cast_zero]
    refine le_mul_of_one_le_right (norm_nonneg _) (prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => ?_)
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective i
    rw [map_intCast]; exact h n
end
variable {M K : Type} [Field M] (D : Derivation ℤ M M)
def intEndomorphismOfElement (g : M) : Module.End ℤ M := D.toLinearMap + LinearMap.mulLeft ℤ g
theorem intEndomorphismOfElement_apply (g h : M) : intEndomorphismOfElement D g h = D h + g * h := rfl
variable {D}
theorem intEndomorphismOfElement_add_const_pow {p : ℕ} (hp : p.Prime) (p0 : (p : M) = 0) (g : M) {b : M} (h : D b = 0) : (intEndomorphismOfElement D (g + b) ^ p) 1 = (intEndomorphismOfElement D g ^ p) 1 + b ^ p := by
  have c : Commute (intEndomorphismOfElement D g) (LinearMap.mulLeft ℤ b) := LinearMap.ext fun z => by simp [intEndomorphismOfElement_apply, h]; ring
  obtain ⟨r, e⟩ := Commute.exists_add_pow_prime_eq hp c
  rw [show intEndomorphismOfElement D (g + b) = intEndomorphismOfElement D g + LinearMap.mulLeft ℤ b from LinearMap.ext fun z => by simp [intEndomorphismOfElement_apply]; ring, e]
  simp [mul_assoc, p0, LinearMap.pow_mulLeft]
theorem iterate_const_smul_derivation {c : M} (h : D c = 0) (n : ℕ) (z : M) : (c • D)^[n] z = c ^ n * D^[n] z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [Function.iterate_succ_apply', h, Derivation.leibniz_pow]; ring
section
variable [Field K] {j : M →+* K}
theorem derivation_mem_subfield_closure {S : Set K} (h : ∀ s ∈ S, ∃ m, j m = s ∧ j (D m) ∈ Subfield.closure S) (m : M) (hm : j m ∈ Subfield.closure S) : j (D m) ∈ Subfield.closure S := by
  let Z : Subfield M :=
    { carrier := {m | j m ∈ Subfield.closure S ∧ j (D m) ∈ Subfield.closure S}
      mul_mem' := fun u v => ⟨by rw [map_mul]; exact mul_mem u.1 v.1, by simpa using add_mem (mul_mem u.1 v.2) (mul_mem v.1 u.2)⟩
      one_mem' := by simp
      add_mem' := fun u v => ⟨by rw [map_add]; exact add_mem u.1 v.1, by rw [map_add, map_add]; exact add_mem u.2 v.2⟩
      zero_mem' := by simp
      neg_mem' := fun u => by simpa using u
      inv_mem' := fun a u => ⟨by simpa using u.1, by simpa [Derivation.leibniz_inv] using mul_mem (inv_mem (pow_mem u.1 2)) u.2⟩ }
  obtain ⟨z, hz, e⟩ := Subfield.closure_le (t := Z.map j).2 (fun s hs => (h s hs).elim fun z o => Subfield.mem_map.2 ⟨z, ⟨o.1 ▸ Subfield.subset_closure hs, o.2⟩, o.1⟩) hm
  exact j.injective e ▸ hz.2
variable (ld : NormedFieldAuxiliaryLemma) {C : Subfield K} (alg : ∀ z, IsAlgebraic C z → z ∈ C) (hC : ∀ c ∈ C, ∃ m, j m = c ∧ D m = 0) (n2 : (2 : K) ≠ 0)
  {f : Cubic K} {x y : M} (on : LiesOnCubicCurve f (j x) (j y)) (xC : j x ∉ C) (dx : D x = 2 * y)
include alg hC n2 on xC dx
theorem ne_zero_and_deriv_eq_cubic_derivative (fb : f.b ∈ C) (fc : f.c ∈ C) (fd : f.d ∈ C) : y ≠ 0 ∧ j (D y) = 3 * j x ^ 2 + 2 * f.b * j x + f.c := by
  have q := (w2_on.1 on).2.2
  have y0 : y ≠ 0 := fun y0 => xC (alg _ (IsIntegral.isAlgebraic ⟨Polynomial.X ^ 3 + Polynomial.C ⟨_, fb⟩ * Polynomial.X ^ 2 + Polynomial.C ⟨_, fc⟩ * Polynomial.X + Polynomial.C ⟨_, fd⟩, by monicity!, by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact q.symm.trans (by simp [y0])⟩))
  obtain ⟨b, b1, b2⟩ := hC _ fb
  obtain ⟨c, c1, c2⟩ := hC _ fc
  obtain ⟨d, d1, d2⟩ := hC _ fd
  have r : y ^ 2 = x ^ 3 + b * x ^ 2 + c * x + d := j.injective (by simp [q, b1, c1, d1])
  have s := congrArg (j ∘ D) r
  simp only [Function.comp, map_add, Derivation.leibniz, Derivation.leibniz_pow, b2, c2, d2, dx, smul_eq_mul, nsmul_eq_mul, map_mul, map_pow, map_natCast, map_ofNat, map_zero, b1, c1] at s
  refine ⟨y0, mul_left_cancel₀ (mul_ne_zero n2 ((map_ne_zero j).2 y0)) ?_⟩
  push_cast at s
  linear_combination s
include ld
theorem exists_derivation_stable_subfield {E : Subfield K} (le : E ≤ C) (fb : f.b ∈ E) (fc : f.c ∈ E) (fd : f.d ∈ E) : ∃ N : Subfield M, x ∈ N ∧ y ∈ N ∧ (∀ m, j m ∈ E → m ∈ N) ∧ (∀ m ∈ N, D m ∈ N) ∧ ∀ m ∈ N, j m ∈ C → j m ∈ E := by
  have hx : j x ∈ Subfield.closure (↑E ∪ {j x, j y}) := Subfield.subset_closure (by simp)
  have hy : j y ∈ Subfield.closure (↑E ∪ {j x, j y}) := Subfield.subset_closure (by simp)
  have hE : ∀ z ∈ E, z ∈ Subfield.closure (↑E ∪ {j x, j y}) := fun z h => Subfield.subset_closure (.inl h)
  have h1 : LinearIndependent C fun _ : Fin 1 => (1 : K) := linearIndependent_unique_iff.2 one_ne_zero
  refine ⟨(Subfield.closure (↑E ∪ {j x, j y})).comap j, ?_⟩
  simp only [Subfield.mem_comap]
  refine ⟨hx, hy, fun _ => hE _, derivation_mem_subfield_closure ?_, fun m h h' =>
    ld K E C f _ _ 1 (fun _ => j m) (fun _ => 1) le on fb fc fd (fun o => xC (alg _ o)) h1 (fun _ => ⟨h', one_mem _⟩) (by rwa [Fin.sum_univ_one, mul_one]) 0⟩
  rintro s (h | rfl | rfl)
  · exact (hC s (le h)).imp fun m o => ⟨o.1, by simp [o.2]⟩
  · exact ⟨x, rfl, by rw [dx, map_mul, map_ofNat]; exact mul_mem (ofNat_mem _ 2) hy⟩
  · refine ⟨y, rfl, ?_⟩
    rw [(ne_zero_and_deriv_eq_cubic_derivative alg hC n2 on xC dx (le fb) (le fc) (le fd)).2]
    exact add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hx 2)) (mul_mem (mul_mem (ofNat_mem _ 2) (hE _ fb)) hx)) (hE _ fc)
theorem isAlgebraic_closure_div_of_iterate_eq [IsAlgClosed K] {p : ℕ} (hp : 1 < p) {a b : K} (hf : f = ⟨1, -a - b, a * b, 0⟩) (ha : a ∈ C) (hb : b ∈ C) (dp : ∀ m, D^[p] m = D m) : IsAlgebraic (Subfield.closure {b / a}) a := by
  subst hf
  obtain ⟨-, d, q⟩ := w2_on.1 on
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  have sC : s ∈ C := alg _ (IsAlgebraic.of_pow two_pos (isAlgebraic_algebraMap (⟨_, ha⟩ : C)))
  have s0 : s ≠ 0 := fun o => d (by simp [Cubic.discr, o])
  obtain ⟨τ, t1, t2⟩ := hC _ (inv_mem sC)
  have m : b / s ^ 2 ∈ Subfield.closure {b / s ^ 2} := Subfield.subset_closure rfl
  have y0 := (ne_zero_and_deriv_eq_cubic_derivative alg hC n2 on xC dx (sub_mem (neg_mem ha) hb) (mul_mem ha hb) (zero_mem _)).1
  have τ0 : τ ≠ 0 := (map_ne_zero j).1 (t1 ▸ inv_ne_zero s0)
  have e : (τ • D) (τ ^ 2 * x) = 2 * (τ ^ 3 * y) := by simp [t2, Derivation.leibniz_pow, dx]; ring
  obtain ⟨N, n1, n3, -, n4, n5⟩ := exists_derivation_stable_subfield (D := τ • D) (f := ⟨1, -1 - b / s ^ 2, b / s ^ 2, 0⟩) ld alg (fun c h => (hC c h).imp fun m o => ⟨o.1, by simp [o.2]⟩) n2
    (w2_on.2 ⟨rfl, fun o => d (by simp only [Cubic.discr] at o ⊢; field_simp at o; linear_combination s ^ 4 * o), by simp only [map_mul, map_pow, t1, mul_pow, q]; field_simp; ring⟩)
    (fun o => xC (by simpa [t1, s0] using mul_mem ha o)) e (Subfield.closure_le.2 (Set.singleton_subset_iff.2 (div_mem hb ha))) (sub_mem (neg_mem (one_mem _)) m) m (zero_mem _)
  have o : (τ • D)^[p] (τ ^ 2 * x) ∈ N := Set.MapsTo.iterate (s := (N : Set M)) n4 p n1
  rw [iterate_const_smul_derivation t2, dp, ← pow_sub_one_mul (by omega) τ, mul_assoc, show τ * D (τ ^ 2 * x) = _ from e] at o
  have n2' : (2 : M) ≠ 0 := (map_ne_zero j).1 (by rwa [map_ofNat])
  have r := n5 (τ ^ (p - 1)) (by simpa [n2', τ0, y0] using div_mem o (mul_mem (ofNat_mem N 2) n3)) (by rw [map_pow, t1]; exact pow_mem (inv_mem sC) _)
  rw [map_pow, t1, inv_pow, inv_mem_iff] at r
  exact (IsAlgebraic.of_pow (n := p - 1) (by omega) (isAlgebraic_algebraMap (⟨_, r⟩ : Subfield.closure {b / s ^ 2}))).pow 2
end
variable {p : ℕ} [hp : Fact p.Prime] [NontriviallyNormedField K] [IsUltrametricDist K] [CharP K p] {j : M →+* K}
theorem norm_div_le_one_and_slope_add_div_le {R : ℝ} (r1 : 1 ≤ R) {x y a b u w : K} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hu : R < ‖u‖) (on : LiesOnCubicCurve ⟨1, -a - b, a * b, 0⟩ u w) :
    ‖u / w‖ ≤ 1 ∧ ‖ph x y u w + w / u‖ ≤ R * ‖u / w‖ := by
  have k : ∀ z : K, ‖z‖ ≤ R → ‖z - u‖ = ‖u‖ := fun z h => by
    have : ‖z‖ < ‖-u‖ := by rw [norm_neg]; exact h.trans_lt hu
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le, norm_neg]
  have q : ‖w‖ ^ 2 = ‖u‖ ^ 3 := by rw [← norm_pow, (w2_on.1 on).2.2, show u ^ 3 + (-a - b) * u ^ 2 + a * b * u + 0 = u * (a - u) * (b - u) by ring, norm_mul, norm_mul, k a ha, k b hb]; ring
  have u1 : 1 < ‖u‖ := r1.trans_lt hu
  have u0 : 0 < ‖u‖ := one_pos.trans u1
  have uw : ‖u‖ ≤ ‖w‖ := le_of_sq_le_sq (q ▸ pow_le_pow_right₀ u1.le (by norm_num)) (norm_nonneg _)
  have w0 : 0 < ‖w‖ := u0.trans_le uw
  have n : x - u ≠ 0 := norm_pos_iff.1 ((k x hx).symm ▸ u0)
  have n' := norm_pos_iff.1 u0
  refine ⟨by rwa [norm_div, div_le_one w0], ?_⟩
  rw [show ph x y u w + w / u = (y * u + x * w) / (u * (x - u)) by rw [ph]; field_simp; ring, norm_div, norm_mul, k x hx, norm_div, show ‖u‖ / ‖w‖ = ‖w‖ / (‖u‖ * ‖u‖) by field_simp; exact q.symm, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) (by positivity) <;> rw [norm_mul] <;> gcongr
theorem isAlgebraic_two_pole_constant_and_near_int (ld : NormedFieldAuxiliaryLemma) {C : Subfield K} (alg : ∀ z, IsAlgebraic C z → z ∈ C) (hC : ∀ c ∈ C, ∃ m, j m = c ∧ D m = 0) (n2 : (2 : K) ≠ 0) {a b u w β : K} {x y g : M} (on : LiesOnCubicCurve ⟨1, -a - b, a * b, 0⟩ (j x) (j y))
    (xC : j x ∉ C) (dx : D x = 2 * y) {R : ℝ} (r1 : 1 ≤ R) (hx : ‖j x‖ ≤ R) (hy : ‖j y‖ ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (nb : ∀ m, ‖j (D m)‖ ≤ R * ‖j m‖) (ou : LiesOnCubicCurve ⟨1, -a - b, a * b, 0⟩ u w) (hβ : β ∈ C)
    (hg : j g = ph (j x) (j y) u w + β) (tg : (intEndomorphismOfElement D g ^ p) 1 = g) {E : Subfield K} (le : E ≤ C) (aE : a ∈ E) (bE : b ∈ E) (uE : u ∈ E) :
    IsAlgebraic E β ∧ (R ^ p < ‖u‖ → ∃ i : ℤ, ‖β - i - w / u‖ ≤ R ^ p * ‖u / w‖) := by
  have p0 : (p : M) = 0 := j.injective (by simp)
  have k : ∀ c ∈ C, ∃ ψ, j ψ = j g - c ∧ c ^ p - c = j (ψ - (intEndomorphismOfElement D ψ ^ p) 1) := fun c h => by
    obtain ⟨m, rfl, o⟩ := hC c h
    have := intEndomorphismOfElement_add_const_pow hp.1 p0 (g - m) o
    rw [sub_add_cancel, tg] at this
    exact ⟨g - m, map_sub .., by rw [← map_pow, ← map_sub]; congr 1; linear_combination -this⟩
  let E' := (algebraicClosure E K).toSubfield
  have mE : ∀ z, z ∈ E' ↔ IsAlgebraic E z := fun z => mem_algebraicClosure_iff
  have eE : ∀ z ∈ E, z ∈ E' := fun z h => (mE z).2 (isAlgebraic_algebraMap (⟨z, h⟩ : E))
  have le' : E' ≤ C := fun z h => alg z (by
    let := (Subfield.inclusion le).toAlgebra
    have : IsScalarTower E C K := .of_algebraMap_eq fun _ => rfl
    exact ((mE z).1 h).tower_top C)
  have wE : w ∈ E' := (mE w).2 (IsAlgebraic.of_pow two_pos ((mE _).1 (eE _ (by
    rw [(w2_on.1 ou).2.2]
    exact add_mem (add_mem (add_mem (pow_mem uE 3) (mul_mem (sub_mem (neg_mem aE) bE) (pow_mem uE 2))) (mul_mem (mul_mem aE bE) uE)) (zero_mem _)))))
  refine ⟨?_, fun hu => ?_⟩
  · obtain ⟨N, n1, n3, n0, n4, n5⟩ := exists_derivation_stable_subfield ld alg hC n2 on xC dx le' (eE _ (sub_mem (neg_mem aE) bE)) (eE _ (mul_mem aE bE)) (zero_mem _)
    obtain ⟨ψ, s1, s2⟩ := k β hβ
    obtain ⟨u', rfl, -⟩ := hC u (le uE)
    obtain ⟨w', rfl, -⟩ := hC w (le' wE)
    have m : ψ ∈ N := by
      rw [show ψ = (y + w') / (x - u') from j.injective (by simp [s1, hg, ph])]
      exact div_mem (add_mem n3 (n0 _ wE)) (sub_mem n1 (n0 _ (eE _ uE)))
    have o : (intEndomorphismOfElement D ψ ^ p) 1 ∈ N := by
      rw [Module.End.pow_apply]
      exact Set.MapsTo.iterate (s := (N : Set M)) (fun z h => add_mem (n4 z h) (mul_mem m h)) p (one_mem N)
    have r := (mE _).1 (n5 _ (sub_mem m o) (s2 ▸ sub_mem (pow_mem hβ p) hβ))
    have d := FiniteField.X_pow_card_sub_X_natDegree_eq E hp.1.one_lt
    exact IsAlgebraic.of_aeval (Polynomial.X ^ p - Polynomial.X) (d.trans_ne hp.1.ne_zero) (mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.2 (FiniteField.X_pow_card_sub_X_ne_zero E hp.1.one_lt))) (by simpa [← s2] using r)
  · obtain ⟨z1, z2⟩ := norm_div_le_one_and_slope_add_div_le r1 hx hy ha hb ((le_self_pow₀ r1 hp.1.ne_zero).trans_lt hu) ou
    obtain ⟨ψ, s1, s2⟩ := k _ (sub_mem hβ (le' (div_mem wE (eE _ uE))))
    rw [show ph (j x) (j y) u w + w / u = j ψ by rw [s1, hg]; ring] at z2
    have z3 : ‖j ψ‖ ≤ R := z2.trans (mul_le_of_le_one_right (by positivity) z1)
    have o n : ‖j ((intEndomorphismOfElement D ψ ^ (n + 1)) 1)‖ ≤ R ^ (n + 1) * ‖u / w‖ := by
      induction n with
      | zero => simpa [intEndomorphismOfElement_apply] using z2
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, intEndomorphismOfElement_apply, map_add, map_mul, pow_succ' R, mul_assoc]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((nb _).trans (by gcongr)) ?_)
        rw [norm_mul]; gcongr
    refine (exists_int_norm_sub_le_artinSchreier (p := p) (β - w / u)).imp fun i h => ?_
    have := o (p - 1)
    rw [Nat.sub_add_cancel hp.1.one_le] at this
    rw [sub_right_comm]
    refine h.trans ?_
    rw [s2, map_sub, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (z2.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ r1 hp.1.ne_zero) (norm_nonneg _))) (by rwa [norm_neg]))
end ProPGrothendieck.CurveTowers.U.M
