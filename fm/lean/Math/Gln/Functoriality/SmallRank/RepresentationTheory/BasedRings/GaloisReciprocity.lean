import Gln.Functoriality.SmallRank.Statements.SatoTate.GaloisData
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace GaloisDataRecurrence
variable {R B : Type} [CommRing R] (D : Dat R B)

theorem hom_ext {A : Type} [AddCommGroup A] (f g : R →+ A) (h : ∀ a, f (D.b a) = g (D.b a)) (x : R) :
    f x = g x := by
  have e := D.b.ext (f₁ := f.toIntLinearMap) (f₂ := g.toIntLinearMap) h
  exact DFunLike.congr_fun e x

theorem theta_theta (x : R) : D.θ (D.θ x) = x :=
  hom_ext D (D.θ.comp D.θ).toAddMonoidHom (AddMonoidHom.id R) (fun a => by simp [D.θb, D.dd]) x

theorem d_inj : Function.Injective D.d := Function.LeftInverse.injective D.dd

theorem d_o : D.d D.o = D.o := by
  have h := D.tr D.o D.o
  rw [D.bo, one_mul, ← D.bo, Module.Basis.repr_self, Finsupp.single_eq_same] at h
  split_ifs at h with h1
  · exact h1.symm
  · exact absurd h one_ne_zero

theorem repr_theta (x : R) (a : B) : D.b.repr (D.θ x) (D.d a) = D.b.repr x a :=
  hom_ext D ((D.b.coord (D.d a)).toAddMonoidHom.comp D.θ.toAddMonoidHom) (D.b.coord a).toAddMonoidHom
    (fun e => by
      simp [D.θb, Module.Basis.coord_apply, Finsupp.single_apply, (d_inj D).eq_iff]) x

theorem repr_o_theta (y : R) : D.b.repr (D.θ y) D.o = D.b.repr y D.o := by
  have h := repr_theta D y D.o
  rwa [d_o] at h

theorem theta_pi_nonneg (c : B) : 0 ≤ D.b.repr (D.θ D.π) c := by
  rw [← D.dd c, repr_theta]; exact D.πp _

theorem inner_basis_right (x : R) (a : B) : D.ip x (D.b a) = D.b.repr x a :=
  hom_ext D ((D.b.coord D.o).toAddMonoidHom.comp (AddMonoidHom.mulRight (D.θ (D.b a))))
    (D.b.coord a).toAddMonoidHom (fun e => by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight, LinearMap.toAddMonoidHom_coe,
        Module.Basis.coord_apply, D.θb, D.tr, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : e = a
      · simp [h]
      · have : ¬ D.d a = D.d e := fun h' => h ((d_inj D h').symm)
        simp [h, this]) x

def ipR (x : R) : R →+ ℤ := (D.b.coord D.o).toAddMonoidHom.comp
  ((AddMonoidHom.mulLeft x).comp D.θ.toAddMonoidHom)

theorem innerRight_apply (x y : R) : ipR D x y = D.ip x y := rfl

def fR (x : R) : R →+ ℤ where
  toFun y := (D.b.repr x).sum fun a c => c * D.b.repr y a
  map_zero' := by simp
  map_add' y y' := by simp [Finsupp.sum, mul_add, Finset.sum_add_distrib]

theorem inner_eq_sum_repr_mul (x y : R) : D.ip x y = (D.b.repr x).sum fun a c => c * D.b.repr y a :=
  hom_ext D (ipR D x) (fR D x) (fun e => by
    rw [innerRight_apply, inner_basis_right]
    show _ = (D.b.repr x).sum fun a c => c * D.b.repr (D.b e) a
    simp only [Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finsupp.sum]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · simpa using h) y

theorem recip (x : R) (a c : B) : D.b.repr (x * D.b a) c = D.b.repr (D.θ x * D.b c) a := by
  rw [← inner_basis_right, ← inner_basis_right, Dat.ip, Dat.ip, ← repr_o_theta]
  congr 2
  simp only [map_mul, theta_theta]
  ring

theorem sh_act (n : ℕ) (φ : R →+* IntLaurentPolynomialRing n) (s : Perm (Fin n)) (h : D.Sh φ) : D.Sh ((act s).comp φ) := by
  unfold Dat.Sh Based.Sheet at *
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ⟨(h1 a).1.act s, ?_⟩, ?_, ?_⟩
  · simpa using (map_ne_zero_iff _ (act_injective s)).2 (h1 a).2
  · simp [h2]
  · simp [h3, act_bar]

theorem basedRing_inner_symm (x y : R) : D.ip x y = D.ip y x := by
  rw [Dat.ip, Dat.ip, ← repr_o_theta]
  congr 2
  simp only [map_mul, theta_theta]
  ring

theorem basedRing_inner_sub_sub_self (y t : R) : D.ip (y - t) (y - t) = D.ip y y - 2 * D.ip y t + D.ip t t := by
  have h := basedRing_inner_symm D t y
  simp only [Dat.ip, map_sub, sub_mul, mul_sub, Finsupp.sub_apply] at h ⊢
  linarith

theorem eq_zero_of_basedRing_inner_self_nonpos (z : R) (h : D.ip z z ≤ 0) : z = 0 := by
  rw [inner_eq_sum_repr_mul, Finsupp.sum] at h
  have hn : ∀ a ∈ (D.b.repr z).support, 0 ≤ D.b.repr z a * D.b.repr z a := fun a _ => mul_self_nonneg _
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 (le_antisymm h (Finset.sum_nonneg hn))
  have hz : D.b.repr z = 0 := by
    ext a
    by_cases ha : a ∈ (D.b.repr z).support
    · simpa using h0 a ha
    · simpa using ha
  simpa using hz

theorem basedRing_inner_sum_right {ι : Type} (s : Finset ι) (x : R) (y : ι → R) :
    D.ip x (∑ r ∈ s, y r) = ∑ r ∈ s, D.ip x (y r) := by
  simp only [← innerRight_apply, map_sum]

theorem ip_sum_basis_self_eq_card {n : ℕ} (f : Fin n → B) (hf : Function.Injective f) :
    D.ip (∑ r, D.b (f r)) (∑ r, D.b (f r)) = n := by
  rw [basedRing_inner_sum_right]
  simp only [inner_basis_right, map_sum, Finsupp.finsetSum_apply, Module.Basis.repr_self, Finsupp.single_apply,
    hf.eq_iff]
  simp

theorem lead_unique {n : ℕ} {f : IntLaurentPolynomialRing n} {M M' : W n} (h : Lead f M) (h' : Lead f M') : M = M' :=
  toLex.injective (le_antisymm (h'.2 _ (by rw [h.1]; simp)) (h.2 _ (by rw [h'.1]; simp)))

theorem unitVector_injective {n : ℕ} : Function.Injective (er : Fin n → W n) := by
  intro r s h
  by_contra hrs
  have := congrFun h r
  simp [er, hrs] at this

theorem down {n : ℕ} {φ : R →+* IntLaurentPolynomialRing n} {v : W n → B} {M : W n}
    (h0 : D.π * D.b (v M) = ∑ r, D.b (v (M + er r)))
    (hp : ∀ r, Lead (φ (D.b (v (M + er r)))) (M + er r))
    (hm : ∀ r, Lead (φ (D.b (v (M - er r)))) (M - er r) ∧
      D.π * D.b (v (M - er r)) = ∑ s, D.b (v (M - er r + er s))) :
    D.θ D.π * D.b (v M) = ∑ r, D.b (v (M - er r)) := by
  have ip' : Function.Injective fun r => v (M + er r) := fun r s h => by
    have h' : v (M + er r) = v (M + er s) := h
    have h2 := hp s
    rw [← h'] at h2
    exact unitVector_injective (add_left_cancel (lead_unique (hp r) h2))
  have im' : Function.Injective fun r => v (M - er r) := fun r s h => by
    have h' : v (M - er r) = v (M - er s) := h
    have h2 := (hm s).1
    rw [← h'] at h2
    exact unitVector_injective (sub_right_injective (lead_unique (hm r).1 h2))
  set y := D.θ D.π * D.b (v M) with hy
  set t := ∑ r, D.b (v (M - er r)) with ht
  have hyy : D.ip y y = n := by
    have e : D.ip y y = D.ip (D.π * D.b (v M)) (D.π * D.b (v M)) := by
      rw [Dat.ip, Dat.ip, hy]
      congr 2
      simp only [map_mul, theta_theta]
      ring
    rw [e, h0]
    exact ip_sum_basis_self_eq_card D _ ip'
  have htt : D.ip t t = n := ip_sum_basis_self_eq_card D _ im'
  have hyt : (n : ℤ) ≤ D.ip y t := by
    rw [ht, basedRing_inner_sum_right]
    simp only [inner_basis_right]
    have h1 : ∀ r ∈ (Finset.univ : Finset (Fin n)), (1 : ℤ) ≤ D.b.repr y (v (M - er r)) := fun r _ => by
      rw [hy, ← recip, (hm r).2, map_sum, Finsupp.finsetSum_apply]
      have hnn : ∀ s ∈ (Finset.univ : Finset (Fin n)), 0 ≤ D.b.repr (D.b (v (M - er r + er s))) (v M) := fun s _ => by
        rw [Module.Basis.repr_self, Finsupp.single_apply]
        split_ifs <;> simp
      have := Finset.single_le_sum hnn (Finset.mem_univ r)
      simpa using this
    simpa using Finset.sum_le_sum h1
  have hz : D.ip (y - t) (y - t) ≤ 0 := by
    rw [basedRing_inner_sub_sub_self, hyy, htt]
    linarith
  exact sub_eq_zero.1 (eq_zero_of_basedRing_inner_self_nonpos D _ hz)

end GaloisDataRecurrence
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem gDat : BasedRingDualityBasics := by
  intro R B _ D
  refine ⟨GaloisDataRecurrence.theta_theta D, GaloisDataRecurrence.theta_pi_nonneg D, GaloisDataRecurrence.repr_theta D, GaloisDataRecurrence.inner_basis_right D,
    GaloisDataRecurrence.inner_eq_sum_repr_mul D, GaloisDataRecurrence.recip D, GaloisDataRecurrence.sh_act D, ?_⟩
  intro n φ v h
  have h' : ∀ᶠ M in deep n, Lead (φ (D.b (v M))) M ∧ D.π * D.b (v M) = ∑ r, D.b (v (M + er r)) := h
  have hp : ∀ r, ∀ᶠ M in deep n, Lead (φ (D.b (v (M + er r)))) (M + er r) ∧
      D.π * D.b (v (M + er r)) = ∑ s, D.b (v (M + er r + er s)) :=
    fun r => (deep_shift (er r)).eventually h'
  have hm : ∀ r, ∀ᶠ M in deep n, Lead (φ (D.b (v (M - er r)))) (M - er r) ∧
      D.π * D.b (v (M - er r)) = ∑ s, D.b (v (M - er r + er s)) := fun r => by
    simpa only [sub_eq_add_neg] using (deep_shift (-er r)).eventually h'
  filter_upwards [h', eventually_all.2 hp, eventually_all.2 hm] with M a b c
  exact GaloisDataRecurrence.down D a.2 (fun r => (b r).1) c

end SchurFunctorLifts
end
end
section
open Filter Equiv Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace GaloisDataConditions
variable {n : ℕ}

theorem zz0 : laurentMonomial₃ (0 : W n) = 1 := rfl

def mg (G : Subgroup (Perm (Fin n))) (l : W n) : IntLaurentPolynomialRing n := ∑ s : G, act s (laurentMonomial₃ l)

theorem orbitSum_eq_sum_monomial (G : Subgroup (Perm (Fin n))) (l : W n) : mg G l = ∑ s : G, laurentMonomial₃ (pw s l) := by
  simp [mg]

theorem bar_orbitSum (G : Subgroup (Perm (Fin n))) (l : W n) : bar (mg G l) = ∑ s : G, laurentMonomial₃ (-(pw s l)) := by
  simp [mg, map_sum]

def PP (G : Subgroup (Perm (Fin n))) (w : W n) : (IntLaurentPolynomialRing n)[X] :=
  ∏ p ∈ (Finset.univ : Finset G).offDiag, (X - C (laurentMonomial₃ (pw p.1 w - pw p.2 w)))

theorem eval_PP_monomial_sub_eq_zero (G : Subgroup (Perm (Fin n))) (w : W n) {s s' : G} (h : s ≠ s') :
    (PP G w).eval (laurentMonomial₃ (pw s w - pw s' w)) = 0 := by
  rw [PP, eval_prod]
  refine Finset.prod_eq_zero (i := (s, s')) (by simp [h]) ?_
  simp

theorem orbitPolynomial_eval_one_ne_zero (G : Subgroup (Perm (Fin n))) {w : W n} (hw : ∀ s s' : G, pw s w = pw s' w → s = s') :
    (PP G w).eval 1 ≠ 0 := by
  rw [PP, eval_prod, Finset.prod_ne_zero_iff]
  rintro ⟨s, s'⟩ hp
  have hne : s ≠ s' := by simpa using hp
  simp only [eval_sub, eval_X, eval_C]
  intro h0
  have h1 : laurentMonomial₃ (0 : W n) = laurentMonomial₃ (pw s w - pw s' w) := by rw [zz0]; exact sub_eq_zero.1 h0
  exact hne (hw _ _ (sub_eq_zero.1 (laurentMonomial_injective h1).symm))

theorem orbitPolynomial_map_act (G : Subgroup (Perm (Fin n))) (w : W n) {t : Perm (Fin n)} (ht : t ∈ G) :
    (PP G w).map (act t) = PP G w := by
  rw [PP, Polynomial.map_prod]
  refine Finset.prod_equiv ((Equiv.mulLeft (⟨t, ht⟩ : G)).prodCongr (Equiv.mulLeft (⟨t, ht⟩ : G))) ?_ ?_
  · intro p; simp
  · intro p _
    simp [permWeight_mul]

theorem act_coeff_PP_of_mem (G : Subgroup (Perm (Fin n))) (w : W n) (i : ℕ) {t : Perm (Fin n)} (ht : t ∈ G) :
    act t ((PP G w).coeff i) = (PP G w).coeff i := by
  rw [← coeff_map, orbitPolynomial_map_act G w ht]

theorem act_eval_one_PP_of_mem (G : Subgroup (Perm (Fin n))) (w : W n) {t : Perm (Fin n)} (ht : t ∈ G) :
    act t ((PP G w).eval 1) = (PP G w).eval 1 := by
  rw [eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, act_coeff_PP_of_mem G w i ht]; simp

theorem key (G : Subgroup (Perm (Fin n))) (w : W n) (M M' : W n) :
    ∑ i ∈ Finset.range ((PP G w).natDegree + 1),
      (PP G w).coeff i * (mg G (M + i • w) * bar (mg G (M' + i • w))) = (PP G w).eval 1 * mg G (M - M') := by
  have h1 : ∀ i : ℕ, mg G (M + i • w) * bar (mg G (M' + i • w)) =
      ∑ s : G, ∑ s' : G, laurentMonomial₃ (pw s M - pw s' M') * laurentMonomial₃ (pw s w - pw s' w) ^ i := by
    intro i
    rw [orbitSum_eq_sum_monomial, bar_orbitSum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [← LaurentMonomialExponents.laurent_monomial_nsmul, ← laurentMonomial_add, ← laurentMonomial_add]
    congr 1
    simp only [map_add, map_nsmul, smul_sub]
    abel
  have h2 : ∀ s s' : G, ∑ i ∈ Finset.range ((PP G w).natDegree + 1),
      (PP G w).coeff i * (laurentMonomial₃ (pw s M - pw s' M') * laurentMonomial₃ (pw s w - pw s' w) ^ i) =
      laurentMonomial₃ (pw s M - pw s' M') * (PP G w).eval (laurentMonomial₃ (pw s w - pw s' w)) := by
    intro s s'
    rw [eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [orbitSum_eq_sum_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  simp_rw [h2]
  rw [Finset.sum_eq_single s]
  · rw [sub_self, zz0, map_sub, mul_comm]
  · intro s' _ hne
    rw [eval_PP_monomial_sub_eq_zero G w hne.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ s) h

def w0 (n : ℕ) : W n := fun i => (i.val : ℤ)

theorem w0_reg (G : Subgroup (Perm (Fin n))) (s s' : G) (h : pw s (w0 n) = pw s' (w0 n)) : s = s' := by
  apply Subtype.ext
  apply inv_injective
  ext i
  have := congrFun h i
  have h2 : (((s : Perm (Fin n))⁻¹ i).val : ℤ) = (((s' : Perm (Fin n))⁻¹ i).val : ℤ) := this
  exact_mod_cast h2

section
variable {R B : Type} [CommRing R] {D : Dat R B} {p : Pre D n} {G : Subgroup (Perm (Fin n))}

theorem den (hF : Fix p G) (S : Finset ℕ) (α : ℕ → IntLaurentPolynomialRing n) (hα : ∀ i ∈ S, ∀ s ∈ G, act s (α i) = α i) :
    ∃ c, p.k c ≠ 0 ∧ ∀ i ∈ S, p.k c * α i ∈ p.k.range := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert a S _ ih =>
    obtain ⟨c, hc, hcS⟩ := ih fun i hi => hα i (Finset.mem_insert_of_mem hi)
    obtain ⟨y, y', hy, e⟩ := hF.2 (α a) (hα a (Finset.mem_insert_self _ _))
    refine ⟨c * y, by rw [map_mul]; exact mul_ne_zero hc hy, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · refine ⟨c * y', ?_⟩
      rw [map_mul, map_mul, ← e, mul_assoc]
    · obtain ⟨x, hx⟩ := hcS i hi
      refine ⟨x * y, ?_⟩
      rw [map_mul, map_mul, hx]; ring

theorem step1 (hF : Fix p G) (h : IntLaurentPolynomialRing n) (m : ℕ) (h0 : h ≠ 0)
    (H : ∀ᶠ M in deep n, Del n ^ m * p.k (D.b (p.v M)) = ∑ s : G, act s (h * laurentMonomial₃ M)) :
    ∃ f, p.k f ≠ 0 ∧ ∀ᶠ M in deep n, p.k f * mg G M ∈ p.k.range := by
  obtain ⟨N, hNdef⟩ : ∃ N : IntLaurentPolynomialRing n, N = ∏ s : G, act s h := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : IntLaurentPolynomialRing n, h' = ∏ s ∈ Finset.univ.erase (1 : G), act s h := ⟨_, rfl⟩
  have hN : h * h' = N := by
    have := Finset.mul_prod_erase Finset.univ (fun s : G => act s h) (Finset.mem_univ (1 : G))
    rw [hNdef, hh', ← this]; simp
  have hInvariantUnderN : ∀ t ∈ G, act t N = N := by
    intro t ht
    rw [hNdef, map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft (⟨t, ht⟩ : G)) _ _ fun s => ?_
    simp [act_mul]
  have hN0 : N ≠ 0 := by
    rw [hNdef, Finset.prod_ne_zero_iff]
    intro s _ hz
    exact h0 (act_injective s (by rw [hz, map_zero]))
  have hDel : ∀ s ∈ G, act s (Del n ^ m) = Del n ^ m := fun s _ => by rw [map_pow, act_Del]
  have hd1 := hF.2 _ hDel
  obtain ⟨y₁, y₁', hy₁, e₁⟩ := hd1
  obtain ⟨y₂, y₂', hy₂, e₂⟩ := hF.2 N hInvariantUnderN
  have hy₂' : p.k y₂' ≠ 0 := by rw [← e₂]; exact mul_ne_zero hy₂ hN0
  refine ⟨y₁ * y₂', by rw [map_mul]; exact mul_ne_zero hy₁ hy₂', ?_⟩
  have hexp : h' = ∑ w ∈ h'.coeff.support, h'.coeff w • laurentMonomial₃ w := eq_sum_smul_laurentMonomial h'
  have hD : ∀ᶠ M in deep n, ∀ w ∈ h'.coeff.support,
      Del n ^ m * p.k (D.b (p.v (M + w))) = ∑ s : G, act s (h * laurentMonomial₃ (M + w)) :=
    (Filter.eventually_all_finset _).2 fun w _ => deep_shift_ev w H
  filter_upwards [hD] with M hM
  obtain ⟨x, hx⟩ : ∃ x : R, x = ∑ w ∈ h'.coeff.support, h'.coeff w • D.b (p.v (M + w)) := ⟨_, rfl⟩
  have hs : ∀ s : G, ∑ w ∈ h'.coeff.support, h'.coeff w • act s (h * laurentMonomial₃ (M + w)) = N * act s (laurentMonomial₃ M) := by
    intro s
    have : act s (h * laurentMonomial₃ M * h') = N * act s (laurentMonomial₃ M) := by
      rw [mul_right_comm, hN, map_mul, hInvariantUnderN s s.2]
    rw [← this]
    conv_rhs => rw [hexp]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_smul_comm, map_zsmul, laurentMonomial_add, mul_assoc]
  have hxk : Del n ^ m * p.k x = N * mg G M := by
    rw [hx, map_sum, Finset.mul_sum]
    have : ∀ w ∈ h'.coeff.support, Del n ^ m * p.k (h'.coeff w • D.b (p.v (M + w))) =
        ∑ s : G, h'.coeff w • act s (h * laurentMonomial₃ (M + w)) := by
      intro w hw
      rw [map_zsmul, mul_smul_comm, hM w hw, Finset.smul_sum]
    rw [Finset.sum_congr rfl this, Finset.sum_comm, mg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => hs s
  refine ⟨y₂ * y₁' * x, ?_⟩
  rw [map_mul, map_mul, map_mul, ← e₁, ← e₂]
  linear_combination (p.k y₂ * p.k y₁) * hxk

theorem main (hF : Fix p G) (h : IntLaurentPolynomialRing n) (m : ℕ) (h0 : h ≠ 0)
    (H : ∀ᶠ M in deep n, Del n ^ m * p.k (D.b (p.v M)) = ∑ s : G, act s (h * laurentMonomial₃ M)) :
    ∃ f : R, p.k f ≠ 0 ∧ ∀ l, ∃ y, p.k y = p.k f * ∑ s : G, act s (laurentMonomial₃ l) := by
  obtain ⟨f₁, hf₁, hE⟩ := step1 hF h m h0 H
  have hw := w0_reg (n := n) G
  obtain ⟨c, hc, hcα⟩ := den hF (Finset.range ((PP G (w0 n)).natDegree + 1)) (PP G (w0 n)).coeff
    (fun i _ s hs => act_coeff_PP_of_mem G _ i hs)
  obtain ⟨y, y', hy, ey⟩ := hF.2 ((PP G (w0 n)).eval 1) (fun s hs => act_eval_one_PP_of_mem G _ hs)
  have hy' : p.k y' ≠ 0 := by rw [← ey]; exact mul_ne_zero hy (orbitPolynomial_eval_one_ne_zero G hw)
  have hbar : ∀ u ∈ p.k.range, bar u ∈ p.k.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨D.θ x, p.star x⟩
  refine ⟨f₁ * D.θ f₁ * c * y', ?_, fun l => ?_⟩
  · simp only [map_mul, p.star]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hf₁ (fun hz => hf₁ (bar_injective (by rw [hz, map_zero])))) hc) hy'
  have hD : ∀ᶠ M in deep n, ∀ i ∈ Finset.range ((PP G (w0 n)).natDegree + 1),
      p.k f₁ * mg G (M + i • w0 n) ∈ p.k.range :=
    (Filter.eventually_all_finset _).2 fun i _ => deep_shift_ev (i • w0 n) hE
  obtain ⟨M', h1, h2⟩ := deep_diff hD l
  have hk := key G (w0 n) (M' + l) M'
  rw [add_sub_cancel_left] at hk
  have hmem : p.k y * ∑ i ∈ Finset.range ((PP G (w0 n)).natDegree + 1),
      (p.k c * (PP G (w0 n)).coeff i) *
        ((p.k f₁ * mg G (M' + l + i • w0 n)) * bar (p.k f₁ * mg G (M' + i • w0 n))) ∈ p.k.range :=
    mul_mem ⟨y, rfl⟩ (sum_mem fun i hi => mul_mem (hcα i hi) (mul_mem (h2 i hi) (hbar _ (h1 i hi))))
  have hsum : ∑ i ∈ Finset.range ((PP G (w0 n)).natDegree + 1),
      (p.k c * (PP G (w0 n)).coeff i) *
        ((p.k f₁ * mg G (M' + l + i • w0 n)) * bar (p.k f₁ * mg G (M' + i • w0 n))) =
      p.k c * p.k f₁ * bar (p.k f₁) * ((PP G (w0 n)).eval 1 * mg G l) := by
    rw [← hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; ring
  rw [hsum] at hmem
  obtain ⟨Y, hY⟩ := hmem
  refine ⟨Y, ?_⟩
  rw [hY]
  simp only [map_mul, p.star]
  rw [← ey]
  change _ = _ * mg G l
  ring

end
end GaloisDataConditions
end SchurFunctorLifts
end
end
section
namespace SchurFunctorLifts
theorem gCond (_hr : RelationsHoldOnDeepSets) : GCond := fun _ _ _ _ _ _ _ _ hF h m h0 H => GaloisDataConditions.main hF h m h0 H
end SchurFunctorLifts
end
section
open Filter Equiv Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LineRecurrenceExtension

theorem line {n : ℕ} (hn : 0 < n) (p : ℤ → Prop)
    (hf : ∀ j, (∀ l : ℕ, l < n → p (j + l)) → p (j + n))
    (hb : ∀ j, (∀ l : ℕ, l < n → p (j + l)) → p (j - 1)) (a : ℤ)
    (ha : ∀ l : ℕ, l < n → p (a + l)) : ∀ j, p j := by
  have up : ∀ j, (∀ l : ℕ, l < n → p (j + l)) → ∀ l : ℕ, l < n → p (j + 1 + l) := by
    intro j hj l hl
    by_cases h : l + 1 < n
    · have := hj (l + 1) h
      have e : j + 1 + (l : ℤ) = j + ((l + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [e]
    · have e : l + 1 = n := by omega
      have := hf j hj
      have e' : j + 1 + (l : ℤ) = j + (n : ℤ) := by rw [← e]; push_cast; ring
      rwa [e']
  have dn : ∀ j, (∀ l : ℕ, l < n → p (j + l)) → ∀ l : ℕ, l < n → p (j - 1 + l) := by
    intro j hj l hl
    cases l with
    | zero => simpa using hb j hj
    | succ l =>
      have := hj l (by omega)
      have e : j - 1 + ((l + 1 : ℕ) : ℤ) = j + l := by push_cast; ring
      rwa [e]
  have all : ∀ j, ∀ l : ℕ, l < n → p (j + l) := by
    intro j
    exact Int.inductionOn' j a ha (fun k _ h => up k h) (fun k _ h => dn k h)
  intro j
  simpa using all j 0 hn

theorem upd {n : ℕ} (β : W n) (r : Fin n) (j : ℤ) (l : ℕ) :
    Function.update β r (j + l) = Function.update β r j + l • er r := by
  ext i
  by_cases h : i = r
  · subst h; simp [er]
  · simp [er, Function.update_of_ne h, Pi.single_eq_of_ne h]

theorem update_sub_one_eq_update_sub_er {n : ℕ} (β : W n) (r : Fin n) (j : ℤ) :
    Function.update β r (j - 1) = Function.update β r j - er r := by
  ext i
  by_cases h : i = r
  · subst h; simp [er]
  · simp [er, Function.update_of_ne h, Pi.single_eq_of_ne h]

theorem box {n : ℕ} (S : W n → Prop)
    (hf : ∀ β r, (∀ l : ℕ, l < n → S (β + l • er r)) → S (β + n • er r))
    (hb : ∀ β r, (∀ l : ℕ, l < n → S (β + l • er r)) → S (β - er r)) (M : W n)
    (hM : ∀ β : W n, (∀ i, M i ≤ β i ∧ β i < M i + n) → S β) : ∀ β, S β := by
  have key : ∀ k, k ≤ n → ∀ β : W n, (∀ i : Fin n, k ≤ i.val → M i ≤ β i ∧ β i < M i + n) → S β := by
    intro k
    induction k with
    | zero => intro _ β hβ; exact hM β fun i => hβ i (Nat.zero_le _)
    | succ k ih =>
      intro hk β hβ
      have hn : 0 < n := by omega
      let r : Fin n := ⟨k, hk⟩
      have hl := line hn (fun j => S (Function.update β r j))
        (fun j hj => by
          have := hf (Function.update β r j) r (fun l hl => by rw [← upd]; exact hj l hl)
          show S (Function.update β r (j + n))
          rw [upd]; exact this)
        (fun j hj => by
          have := hb (Function.update β r j) r (fun l hl => by rw [← upd]; exact hj l hl)
          show S (Function.update β r (j - 1))
          rw [update_sub_one_eq_update_sub_er]; exact this)
        (M r)
        (fun l hl => by
          refine ih (by omega) _ fun i hi => ?_
          by_cases h : i = r
          · subst h; simp only [Function.update_self]; omega
          · rw [Function.update_of_ne h]
            refine hβ i ?_
            have : i.val ≠ k := fun e => h (Fin.ext e)
            omega)
        (β r)
      simpa using hl
  intro β
  exact key n le_rfl β fun i hi => absurd i.isLt (by omega)

def VariableRootPolynomial (n : ℕ) : (IntLaurentPolynomialRing n)[X] := ∏ i : Fin n, (X - C (laurentMonomial₃ (er i)))

theorem monic_Pz (n : ℕ) : (VariableRootPolynomial n).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_Pz (n : ℕ) : (VariableRootPolynomial n).natDegree = n := by
  rw [VariableRootPolynomial, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]; simp

theorem eval_Pz_variable_eq_zero {n : ℕ} (i : Fin n) : (VariableRootPolynomial n).eval (laurentMonomial₃ (er i)) = 0 := by
  rw [VariableRootPolynomial, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem coeff_Pz_top_eq_one (n : ℕ) : (VariableRootPolynomial n).coeff n = 1 := by
  have := (monic_Pz n).coeff_natDegree
  rwa [natDegree_Pz] at this

theorem isUnit_coeff_zero_Pz (n : ℕ) : IsUnit ((VariableRootPolynomial n).coeff 0) := by
  rw [coeff_zero_eq_eval_zero, VariableRootPolynomial, eval_prod]
  exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    fun i _ => by simpa using (isUnit_laurentMonomial (er i)).neg

theorem recur {n : ℕ} (G : Subgroup (Perm (Fin n))) (h : IntLaurentPolynomialRing n) (β : W n) (r : Fin n) :
    ∑ l ∈ Finset.range (n + 1), (VariableRootPolynomial n).coeff l * ∑ s : G, act s (h * laurentMonomial₃ (β + l • er r)) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  have e : ∀ l : ℕ, act s (h * laurentMonomial₃ (β + l • er r)) = act s (h * laurentMonomial₃ β) * laurentMonomial₃ (er ((s : Perm (Fin n)) r)) ^ l := by
    intro l
    rw [laurentMonomial_add, LaurentMonomialExponents.laurent_monomial_nsmul, ← mul_assoc, map_mul, map_pow, act_laurentMonomial, permWeight_unitVector]
  have ev := eval_Pz_variable_eq_zero (n := n) ((s : Perm (Fin n)) r)
  rw [eval_eq_sum_range, natDegree_Pz] at ev
  calc _ = act s (h * laurentMonomial₃ β) * ∑ l ∈ Finset.range (n + 1),
        (VariableRootPolynomial n).coeff l * laurentMonomial₃ (er ((s : Perm (Fin n)) r)) ^ l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [e]; ring
    _ = 0 := by rw [ev, mul_zero]

theorem fwd {A : Type} [CommRing A] {n : ℕ} (d : A) (a c : ℕ → A)
    (hr : ∑ l ∈ Finset.range (n + 1), c l * a l = 0) (hc : c n = 1)
    (h : ∀ l, l < n → d ∣ a l) : d ∣ a n := by
  rw [Finset.sum_range_succ, hc, one_mul] at hr
  rw [eq_neg_of_add_eq_zero_right hr]
  exact (dvd_neg).2 (Finset.dvd_sum fun l hl => (h l (Finset.mem_range.1 hl)).mul_left _)

theorem bwd {A : Type} [CommRing A] {n : ℕ} (d : A) (a c : ℕ → A)
    (hr : ∑ l ∈ Finset.range (n + 1), c l * a l = 0) (hc : IsUnit (c 0))
    (h : ∀ l, l < n → d ∣ a (l + 1)) : d ∣ a 0 := by
  rw [Finset.sum_range_succ'] at hr
  have : d ∣ c 0 * a 0 := by
    rw [eq_neg_of_add_eq_zero_right hr]
    exact (dvd_neg).2 (Finset.dvd_sum fun l hl => (h l (Finset.mem_range.1 hl)).mul_left _)
  exact hc.dvd_mul_left.1 this

end LineRecurrenceExtension

open LineRecurrenceExtension in
theorem gExt : DeepDivisibilityExtends := by
  intro n G h d hd
  obtain ⟨M, hM, -⟩ := deep_diff (deep_cube hd n) 0
  refine box (fun β => d ∣ ∑ s : G, act s (h * laurentMonomial₃ β)) ?_ ?_ M ?_
  · intro β r hl
    exact fwd d (fun l => ∑ s : G, act s (h * laurentMonomial₃ (β + l • er r))) _ (recur G h β r) (coeff_Pz_top_eq_one n) hl
  · intro β r hl
    have := bwd d (fun l => ∑ s : G, act s (h * laurentMonomial₃ (β - er r + l • er r))) _
      (recur G h (β - er r) r) (isUnit_coeff_zero_Pz n) (fun l hlt => by
        have e : β - er r + (l + 1) • er r = β + l • er r := by
          rw [add_smul, one_smul]; abel
        simp only [e]
        exact hl l hlt)
    simpa using this
  · intro β hβ
    have := hM (β - M) fun i => by
      have := hβ i
      simp only [Pi.sub_apply]
      rw [abs_le]
      constructor <;> omega
    simpa using this

end SchurFunctorLifts

end
end
section
open Filter Equiv Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AnnihilatorRootGrowth
variable {R B : Type} [CommRing R] {n : ℕ}

lemma kills_iff {A : Type} [CommRing A] (P : A[X]) (a : ℕ → A) (N : ℕ) (hN : P.natDegree < N) :
    Kills P a ↔ ∀ j, ∑ l ∈ Finset.range N, P.coeff l * a (j + l) = 0 := by
  unfold Kills
  refine forall_congr' fun j => ?_
  rw [Polynomial.sum_over_range' P (fun l => by simp) N hN]

lemma kills_map {A A' : Type} [CommRing A] [CommRing A'] (ψ : A →+* A') {P : A[X]} {a : ℕ → A}
    (h : Kills P a) : Kills (P.map ψ) (fun j => ψ (a j)) := by
  have hN : (P.map ψ).natDegree < P.natDegree + 1 := Nat.lt_succ_of_le natDegree_map_le
  rw [kills_iff _ _ _ hN]
  intro j
  have h1 := congrArg ψ ((kills_iff P a _ (Nat.lt_succ_self _)).1 h j)
  rw [map_sum, map_zero] at h1
  simpa only [coeff_map, map_mul] using h1

def L (u : W n → R) : IntLaurentPolynomialRing n →+ R :=
  AddMonoidHom.mk' (fun f => f.coeff.sum fun w c => c • u w) fun a b => by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _)

theorem L_apply (u : W n → R) (f : IntLaurentPolynomialRing n) : L u f = f.coeff.sum fun w c => c • u w := rfl

theorem linearExtension_apply_monomial (u : W n → R) (w : W n) : L u (laurentMonomial₃ w) = u w := by
  rw [L_apply]
  have : (laurentMonomial₃ w : IntLaurentPolynomialRing n).coeff = Finsupp.single w 1 := by
    ext a
    rw [coeff_laurentMonomial, Finsupp.single_apply]
  rw [this, Finsupp.sum_single_index (by simp), one_smul]

lemma sum_e1 (u : W n → R) : (e1 n).coeff.sum (fun w c => c • u w) = ∑ r, u (er r) := by
  rw [← L_apply, e1, map_sum]
  exact Finset.sum_congr rfl fun r _ => linearExtension_apply_monomial u _

lemma sum_bar_e1 (u : W n → R) :
    (bar (e1 n)).coeff.sum (fun w c => c • u w) = ∑ r, u (-er r) := by
  rw [← L_apply, e1, map_sum, map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [bar_laurentMonomial, linearExtension_apply_monomial]

lemma mass_sum {ι : Type} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) : mass (∑ i ∈ s, f i) = ∑ i ∈ s, mass (f i) := by
  simp only [mass_eq, map_sum]

lemma mass_e1 : mass (e1 n) = n := by
  simp [e1, mass_sum]

lemma mass_bar_e1 : mass (bar (e1 n)) = n := by
  simp [e1, mass_sum, map_sum]

variable {D : Dat R B}

lemma har (p : Pre D n) {ψ : R →+* IntLaurentPolynomialRing n} (hψ : D.Sh ψ) : ∀ᶠ M in deep n,
    0 < (mass (ψ (D.b (p.v M))) : ℝ) ∧
    ∑ r, (mass (ψ (D.b (p.v (M + er r)))) : ℝ) = n * (mass (ψ (D.b (p.v M))) : ℝ) ∧
    ∑ r, (mass (ψ (D.b (p.v (M - er r)))) : ℝ) = n * (mass (ψ (D.b (p.v M))) : ℝ) := by
  filter_upwards [p.mul D.π, p.mul (D.θ D.π)] with M h1 h2
  rw [p.sh.2.1, sum_e1 (fun w => D.b (p.v (M + w)))] at h1
  rw [p.sh.2.2, sum_bar_e1 (fun w => D.b (p.v (M + w)))] at h2
  have g1 := congrArg (fun x => mass (ψ x)) h1
  have g2 := congrArg (fun x => mass (ψ x)) h2
  simp only [map_mul, mass_mul, map_sum, mass_sum, hψ.2.1, hψ.2.2, mass_e1, mass_bar_e1,
    ← sub_eq_add_neg] at g1 g2
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast mass_pos (hψ.1 _).1 (hψ.1 _).2
  · exact_mod_cast g1.symm
  · exact_mod_cast g2.symm

lemma growth {m : ℕ} (hh : PositiveHarmonicRigidity) {D : Dat R B} (p : Pre D (m + 1)) {ψ : R →+* IntLaurentPolynomialRing (m + 1)}
    (hψ : D.Sh ψ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ M in deep (m + 1), ∀ j : ℕ,
      (mass (ψ (D.b (p.v (M + j • er (0 : Fin (m + 1)))))) : ℝ) ≤
        (mass (ψ (D.b (p.v M))) : ℝ) * (1 + ε) ^ j := by
  have h1 := hh (m + 1) (fun M => (mass (ψ (D.b (p.v M))) : ℝ)) (Nat.succ_pos m) (har p hψ) ε hε 0
  filter_upwards [deep_ray h1] with M hM j
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 := hM j
    have e : M + (j + 1) • er (0 : Fin (m + 1)) = M + j • er (0 : Fin (m + 1)) + er 0 := by
      rw [add_smul, one_smul, add_assoc]
    rw [e]
    calc _ ≤ (1 + ε) * (mass (ψ (D.b (p.v (M + j • er (0 : Fin (m + 1)))))) : ℝ) := h2
      _ ≤ (1 + ε) * ((mass (ψ (D.b (p.v M))) : ℝ) * (1 + ε) ^ j) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      _ = _ := by ring

lemma kills_deep {m : ℕ} (hr : RelationsHoldOnDeepSets) (hn : 2 ≤ m + 1) {D : Dat R B} (p : Pre D (m + 1))
    (P : R[X]) (hP : P.eval₂ p.k (laurentMonomial₃ (er (0 : Fin (m + 1)))) = 0) :
    ∀ᶠ M in deep (m + 1), Kills P fun j => D.b (p.v (M + j • er (0 : Fin (m + 1)))) := by
  set e : W (m + 1) := er 0 with he
  set N := P.natDegree + 1 with hNdef
  let y : W (m + 1) →₀ R := ∑ l ∈ Finset.range N, Finsupp.single (l • e) (P.coeff l)
  have hy : ∀ {A : Type} [AddCommMonoid A] (h : W (m + 1) → R → A), (∀ g, h g 0 = 0) →
      (∀ g a b, h g (a + b) = h g a + h g b) →
      y.sum h = ∑ l ∈ Finset.range N, h (l • e) (P.coeff l) := by
    intro A _ h h0 hadd
    rw [← Finsupp.sum_finsetSum_index h0 hadd]
    exact Finset.sum_congr rfl fun l _ => Finsupp.sum_single_index (h0 _)
  have h1 : (y.sum fun g c => p.k c * laurentMonomial₃ g) = 0 := by
    rw [hy _ (by simp) (by intro g a b; simp [add_mul])]
    rw [eval₂_eq_sum_range] at hP
    rw [← hP]
    exact Finset.sum_congr rfl fun l _ => by rw [LaurentMonomialExponents.laurent_monomial_nsmul]
  have h2 := hr (m + 1) R B D hn p y h1
  have h3 : ∀ᶠ M in deep (m + 1), ∑ l ∈ Finset.range N, P.coeff l * D.b (p.v (M + l • e)) = 0 := by
    filter_upwards [h2] with M hM
    rw [hy _ (by simp) (by intro g a b; simp [add_mul])] at hM
    exact hM
  filter_upwards [deep_ray h3] with M hM
  rw [kills_iff _ _ N (Nat.lt_succ_self _)]
  intro j
  have h4 := hM j
  rw [← h4]
  exact Finset.sum_congr rfl fun l _ => by rw [add_smul, add_assoc]

end AnnihilatorRootGrowth
open AnnihilatorRootGrowth

theorem gRoots (hm : UnitDiscRootsMonomialPower) (hh : PositiveHarmonicRigidity) (hb : IntegralityBranchBound) (hr : RelationsHoldOnDeepSets) (hmin : MinpolyIsMinimalRecurrence) (ha : LaurentAlgebraicOverImage) : GRoots := by
  intro n R B _ D hn p i₀ h0 hS
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain rfl : i₀ = 0 := Fin.ext h0
  obtain ⟨P, hP0, hroot, hminP⟩ := hmin R (IntLaurentPolynomialRing (m + 1)) p.k (laurentMonomial₃ (er 0))
    (ha (m + 1) R p.k (p.lead.mono fun M h => ⟨_, h⟩) _)
  have hK := kills_deep hr hn p P hroot
  refine ⟨P, hK, fun ψ hψ => ?_⟩
  have hne : P.map ψ ≠ 0 := fun h => hP0 <| Polynomial.ext fun l => by
    have := congrArg (fun Q => Q.coeff l) h
    simp only [coeff_map, coeff_zero] at this ⊢
    exact (hS ψ hψ _).1 this
  refine ⟨hne, fun Ω _ ι ξ hι hξ hz => ?_⟩
  obtain ⟨Q, hQm, hQ0, hQb⟩ := hb (m + 1) (P.map ψ) Ω ι ξ hι hne hz (fun ε hε => by
    obtain ⟨M, hKM, hg⟩ := (hK.and (growth hh p hψ ε hε)).exists
    refine ⟨fun j => ψ (D.b (p.v (M + j • er 0))), (mass (ψ (D.b (p.v M))) : ℝ),
      kills_map ψ hKM, fun j t => ?_, fun Q hQ hQk => ?_⟩
    · refine le_trans ?_ (hg j)
      exact norm_ev_le_mass (hψ.1 _).1 t
    · have h1 := hminP Ω (ι.comp ψ) (fun j => D.b (p.v (M + j • er 0)))
        (fun x => by rw [RingHom.comp_apply, map_eq_zero_iff ι hι]; exact hS ψ hψ x)
        (fun h => (hψ.1 _).2 ((map_eq_zero_iff ι hι).1 h)) hKM Q hQ hQk
      rwa [← Polynomial.map_map, natDegree_map_eq_of_injective hι] at h1)
  exact hm (m + 1) Q hQm hQb Ω ι hι ξ hξ hQ0

end SchurFunctorLifts
end
end
