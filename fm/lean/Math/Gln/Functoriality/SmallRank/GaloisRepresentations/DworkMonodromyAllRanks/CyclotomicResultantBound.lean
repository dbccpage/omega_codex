import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.DimensionInequality
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.PerfectSubgroups
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TriangularNilpotentMatrices
section

namespace DworkFamily.Q.TorusResultantBound

open Polynomial in
theorem exists_not_dvd {n : ℕ} (hn : 0 < n) (N : ℤ[X]) (hN0 : N ≠ 0) (hd : N.natDegree ≤ n - 1)
    (h1 : N.eval 1 = 0) : ∃ d, d ∣ n ∧ 1 < d ∧ ¬ cyclotomic d ℤ ∣ N := by
  by_contra hcon
  push Not at hcon
  set M : ℚ[X] := N.map (Int.castRingHom ℚ) with hM
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hM0 : M ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hN0
  have hMd : M.natDegree ≤ n - 1 := (natDegree_map_le).trans hd
  have hdvd : ∀ i ∈ n.divisors.erase 1, cyclotomic i ℚ ∣ M := fun i hi => by
    have hi1 := Finset.ne_of_mem_erase hi
    have hi2 := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hi)
    have hi0 : 0 < i := Nat.pos_of_dvd_of_pos hi2 hn
    have := Polynomial.map_dvd (Int.castRingHom ℚ) (hcon i hi2 (by omega))
    rwa [map_cyclotomic_int] at this
  have hG : (∑ i ∈ Finset.range n, (X : ℚ[X]) ^ i) ∣ M := by
    rw [← prod_cyclotomic_eq_geom_sum hn ℚ]
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) hdvd
    exact cyclotomic.isCoprime_rat hij
  obtain ⟨c, hc⟩ := hG
  set G : ℚ[X] := ∑ i ∈ Finset.range n, (X : ℚ[X]) ^ i with hGdef
  have hG0 : G ≠ 0 := by rintro h; rw [h, zero_mul] at hc; exact hM0 hc
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact hM0 hc
  have hGd : G.natDegree = n - 1 := by
    have e : (X - 1 : ℚ[X]) * G = X ^ n - 1 := by rw [hGdef, mul_comm]; exact geom_sum_mul _ _
    have e1 := congrArg natDegree e
    have hx : (X - 1 : ℚ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℚ)
    rw [natDegree_mul hx hG0] at e1
    have e2 : (X - 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℚ)
    have e3 : (X ^ n - 1 : ℚ[X]).natDegree = n := by simpa using natDegree_X_pow_sub_C (n := n) (r := (1 : ℚ))
    omega
  have hcd : c.natDegree = 0 := by
    have := hMd
    rw [hc, natDegree_mul hG0 hc0, hGd] at this
    omega
  obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hcd
  have hr : r ≠ 0 := by rintro rfl; simp at hc0
  have hMe : M.eval 1 = 0 := by
    rw [hM, eval_map, eval₂_at_one, h1]; simp
  rw [hc, eval_mul, eval_C] at hMe
  have hGe : G.eval 1 = n := by simp [hGdef, eval_finsetSum]
  rw [hGe] at hMe
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [this, hr] at hMe

theorem res_boundT {n : ℕ} (a : Fin n → ℤ) (hs : ∑ i, a i = 0) (ha : a ≠ 0) :
    ∃ d, d ∣ n ∧ 1 < d ∧ ∃ R : ℕ, R ≠ 0 ∧ ∀ t q : ℕ, t.Prime → orderOf (q : ZMod t) = d →
      ∑ i, (a i : ZMod t) * (q : ZMod t) ^ i.val = 0 → t ∣ R := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (funext fun i => i.elim0) ha
    · exact h
  set N : Polynomial ℤ := ∑ i : Fin n, Polynomial.monomial i.val (a i) with hN
  have hc : ∀ i : Fin n, N.coeff i.val = a i := fun i => by
    rw [hN, Polynomial.finsetSum_coeff, Finset.sum_eq_single i] <;>
      simp +contextual [Polynomial.coeff_monomial, Fin.ext_iff]
  have hN0 : N ≠ 0 := fun h => ha (funext fun i => by rw [← hc, h]; simp)
  have hdeg : N.natDegree ≤ n - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_monomial_le _).trans (by have := i.2; omega)
  have h1 : N.eval 1 = 0 := by simp [hN, Polynomial.eval_finsetSum, hs]
  obtain ⟨d, hdn, hd1, hnd⟩ := exists_not_dvd hn N hN0 hdeg h1
  refine ⟨d, hdn, hd1, ?_⟩
  set Φ := Polynomial.cyclotomic d ℤ with hΦ
  have hp : Prime Φ := (Polynomial.cyclotomic.irreducible (by omega)).prime
  have := AdjoinRoot.isDomain_of_prime hp
  have : Module.Finite ℤ (AdjoinRoot Φ) := (Polynomial.cyclotomic.monic d ℤ).finite_adjoinRoot
  have hx : AdjoinRoot.mk Φ N ≠ 0 := fun h => hnd (AdjoinRoot.mk_eq_zero.1 h)
  obtain ⟨r, hr, y, hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ)
    (AdjoinRoot.mk Φ N)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hx)
  refine ⟨r.natAbs, by simpa using hr, fun t q ht ho h => ?_⟩
  have : Fact t.Prime := ⟨ht⟩
  have hq : Φ.eval₂ (Int.castRingHom (ZMod t)) (q : ZMod t) = 0 := by
    have hprim : IsPrimitiveRoot (q : ZMod t) d := ho ▸ IsPrimitiveRoot.orderOf _
    have := hprim.isRoot_cyclotomic (by omega)
    rw [Polynomial.IsRoot.def] at this
    rwa [hΦ, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic_int]
  have e := congrArg (AdjoinRoot.lift _ _ hq) hy
  rw [map_mul, AdjoinRoot.lift_mk, hN, Polynomial.eval₂_finsetSum] at e
  simp only [Polynomial.eval₂_monomial, eq_intCast, h, zero_mul, map_intCast] at e
  exact Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

end DworkFamily.Q.TorusResultantBound
end
section

open scoped MatrixGroups Matrix
open LarsenPink LarsenPinkRootElements

namespace DworkFamily.Q
section
variable {n : ℕ} [NeZero n] {k : Type} [Field k]
def BlockP (H : AddSubgroup (Fin n)) (g : GL (Fin n) k) : Prop :=
  ∀ i j i' j' : Fin n, g.val i j ≠ 0 → g.val i' j' ≠ 0 → j - j' ∈ H → i - i' ∈ H
def IsImprimitiveByCosets (A : Subgroup (GL (Fin n) k)) : Prop :=
  ∃ H : AddSubgroup (Fin n), H ≠ ⊤ ∧ ∀ g ∈ A, BlockP H g
end

def HasPrimesOfPrescribedOrder (n N u J : ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ d, d ∣ n → 1 < d → (e d).Prime ∧ e d ∣ N ∧ J < e d ∧ orderOf (u : ZMod (e d)) = d

def TorusFullT : Prop :=
  ∀ n d : ℕ, ∃ J : ℕ, ∀ (k : Type) [Field k] (A : Subgroup (GL (Fin n) k)) S (N u : ℕ)
    (e : ℕ → ℕ) (ζ : k) (x : GL (Fin n) k), CutBy A S → (∀ P ∈ S, P.totalDegree ≤ d) →
    Subgroup.center _ ≤ A → Infinite k → IsPrimitiveRoot ζ N → HasPrimesOfPrescribedOrder n N u J e →
    x.val = Matrix.diagonal (fun j => ζ ^ u ^ j.val) → x ∈ A → ∀ g, Mono g 1 → g ∈ A

def RootFullT : Prop :=
  ∀ (n : ℕ) [NeZero n] (k : Type) [Field k] (A : Subgroup (GL (Fin n) k)) S (φ : GL (Fin n) k),
    Infinite k → CutBy A S → (∀ g, Mono g 1 → g ∈ A) → φ ∈ A →
    Mono φ (Equiv.addRight (1 : Fin n))⁻¹ → A = ⊤ ∨ IsImprimitiveByCosets A

def BigExT : Prop :=
  ∀ (n c : ℕ) [NeZero n], 3 ≤ n → ∃ J : ℕ, ∀ (N u : ℕ) (e : ℕ → ℕ) (k : Type) [Field k] [IsAlgClosed k]
    (Γ : Subgroup (GL (Fin n) k)) (x φ : GL (Fin n) k) (ζ : k), Finite Γ →
    IsPrimitiveRoot ζ N → orderOf (u : ZMod N) = n → HasPrimesOfPrescribedOrder n N u J e →
    x.val = Matrix.diagonal (fun j => ζ ^ u ^ j.val) → x ∈ Γ → φ ∈ Γ → φ * x * φ⁻¹ = x ^ u →
    ¬ IsImprimitiveByCosets Γ → ∃ Q E : ℝ, Big (tilde Γ) Q E ∧ E ^ c ≤ Q

def GroupMainT (n J : ℕ) [NeZero n] : Prop :=
  ∀ (l N u : ℕ) (e : ℕ → ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l]
    (Γ : Subgroup (GL (Fin n) k)) (x φ : GL (Fin n) k) (ζ : k), l.Prime →
    (∀ c : kˣ, IsOfFinOrder c) → Finite Γ → IsPrimitiveRoot ζ N → orderOf (u : ZMod N) = n →
    HasPrimesOfPrescribedOrder n N u J e → x.val = Matrix.diagonal (fun j => ζ ^ u ^ j.val) → x ∈ Γ → φ ∈ Γ →
    φ * x * φ⁻¹ = x ^ u → (∀ d, d ∣ n → 1 < d → Concl l (e d) Γ) ∨ IsImprimitiveByCosets Γ

end DworkFamily.Q
end
section

open scoped MatrixGroups Matrix
open MvPolynomial LarsenPink

namespace DworkFamily.Q

theorem torusFullT : TorusFullT := by
  intro m dg
  classical
  have hres := fun (a : Fin m → ℤ) (hs : ∑ i, a i = 0) (ha : a ≠ 0) => TorusResultantBound.res_boundT a hs ha
  choose! D hDn hD1 R hR0 hR using hres
  let B : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(dg : ℤ)) dg
  refine ⟨B.sup R, fun k _ A S N u e ζ x hA hS hZ hk hζ braidPermutation₂ hx hxA g hg => ?_⟩
  obtain ⟨a, rfl⟩ := hg.exists_eq_diagUnit
  refine (hA _).2 fun P hP => ?_
  let T := A.comap (dU (m := m) (k := k))
  let χ : (Fin m →₀ ℕ) → T →* k := fun w =>
    { toFun := fun b => ∏ i, (b.1 i : k) ^ w i
      map_one' := by simp
      map_mul' := fun b c => by simp [mul_pow, Finset.prod_mul_distrib] }
  have hinj : Set.InjOn χ (dgp P).support := by
    intro w hw v hv eq
    by_contra hne
    let n : Fin m → ℤ := fun i => (w i : ℤ) - v i
    have bd : ∀ y ∈ (dgp P).support, ∀ i, y i ≤ dg := fun y hy i =>
      ((monomial_le_degreeOf i hy).trans (degreeOf_le_totalDegree _ _)).trans ((totalDegree_dgp_le P).trans (hS P hP))
    have hB : n ∈ B := Fintype.mem_piFinset.2 fun i => by
      have := bd w hw i; have := bd v hv i; simp only [Finset.mem_Icc, n]; omega
    have hn : n ≠ 0 := fun h => hne (Finsupp.ext fun i => by
      have := congrFun h i; simp only [n, Pi.zero_apply] at this; omega)
    have hs : ∑ i, n i = 0 := by
      have h1 : ∀ c : kˣ, (c : k) ^ ∑ i, w i = (c : k) ^ ∑ i, v i := fun c => by
        have hc : (fun _ => c) ∈ T := hZ (by
          rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨c, Units.ext rfl⟩)
        simpa [χ, Finset.prod_pow_eq_pow_sum] using DFunLike.congr_fun eq ⟨_, hc⟩
      have h2 : (Polynomial.X ^ (∑ i, w i) - Polynomial.X ^ ∑ i, v i : Polynomial k) = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _
          ((Set.finite_singleton (0 : k)).infinite_compl.mono fun c hc => ?_)
        have : c ^ _ = c ^ _ := h1 (Units.mk0 c hc)
        simp [this]
      have h3 := congrArg Polynomial.natDegree (sub_eq_zero.1 h2)
      simp only [Polynomial.natDegree_X_pow] at h3
      simp only [n, Finset.sum_sub_distrib, sub_eq_zero]; exact_mod_cast h3
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd (funext fun i => i.elim0) hn
      · exact h
    have hz : ζ ≠ 0 := by
      have h0 := x.det_ne_zero
      rw [hx, Matrix.det_diagonal] at h0
      simpa using (Finset.prod_ne_zero_iff.1 h0) ⟨0, hm⟩ (Finset.mem_univ _)
    have hc : (fun j : Fin m => Units.mk0 ζ hz ^ u ^ j.val) ∈ T := by
      have : dU (fun j : Fin m => Units.mk0 ζ hz ^ u ^ j.val) = x := Units.ext (by simp [diagUnit_val₂, hx])
      change dU _ ∈ A; rwa [this]
    have h4 : ζ ^ ∑ i : Fin m, u ^ i.val * w i = ζ ^ ∑ i : Fin m, u ^ i.val * v i := by
      simpa [χ, ← pow_mul, Finset.prod_pow_eq_pow_sum] using DFunLike.congr_fun eq ⟨_, hc⟩
    have hord : orderOf (Units.mk0 ζ hz) = N := by
      rw [← orderOf_units, Units.val_mk0, ← hζ.eq_orderOf]
    have h4' : (∑ i : Fin m, u ^ i.val * w i) ≡ (∑ i : Fin m, u ^ i.val * v i) [MOD N] := by
      rw [← hord]
      exact pow_eq_pow_iff_modEq.1 (Units.ext (by simpa using h4))
    obtain ⟨hep, heN, heJ, heo⟩ := braidPermutation₂ (D n) (hDn n hs hn) (hD1 n hs hn)
    have h5 : ((∑ i : Fin m, u ^ i.val * w i : ℕ) : ZMod (e (D n))) = (∑ i : Fin m, u ^ i.val * v i : ℕ) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact h4'.of_dvd heN
    have h6 := hR n hs hn (e (D n)) u hep heo (by
      push_cast at h5
      simp only [n, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      simpa [mul_comm] using h5)
    have := (Nat.le_of_dvd (Nat.pos_of_ne_zero (hR0 n hs hn)) h6).trans (Finset.le_sup (f := R) hB)
    omega
  have li := ((linearIndependent_monoidHom T k).comp (fun w : (dgp P).support => χ w)
    fun w v eq => Subtype.ext (hinj w.2 v.2 eq))
  have h0 : dgp P = 0 := by
    have := Fintype.linearIndependent_iff.1 li (fun w => coeff w (dgp P)) (funext fun b => by
      have := (hA _).1 b.2 P hP
      rw [diagUnit_val₂, ev_diag, eval_eq', ← Finset.sum_coe_sort] at this
      simpa [χ] using this)
    ext w
    by_contra h
    exact h (this ⟨w, mem_support_iff.2 h⟩)
  rw [diagUnit_val₂, ev_diag, h0, map_zero]

end DworkFamily.Q

end
section

open scoped MatrixGroups Matrix
open LarsenPink

namespace DworkFamily.Q.TransvectionScalarAvoidance

theorem nsmul_one_val {n : ℕ} [NeZero n] (t : Fin n) : t.val • (1 : Fin n) = t := by
  have h : ∀ m : ℕ, (m • (1 : Fin n)).val = m % n := fun m => by
    induction m with
    | zero => simp [Nat.zero_mod]
    | succ m ih => rw [succ_nsmul, Fin.val_add, ih, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]
  exact Fin.ext (by rw [h, Nat.mod_eq_of_lt t.isLt])

theorem exists_avoid {k : Type} [Field k] [Infinite k] {a b u v : k} (ha : a ≠ 0) (hv : v ≠ 0) :
    ∃ c : k, a + b * c ≠ 0 ∧ u + v * c ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({-a / b, -u / v} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  refine ⟨c, fun e => ?_, fun e => hc.2 ?_⟩
  · by_cases hb : b = 0
    · subst hb; simp at e; exact ha e
    · exact hc.1 (by field_simp; linear_combination e)
  · field_simp; linear_combination e

theorem mul_transvection_apply_col {n : ℕ} {k : Type} [Field k] (g : GL (Fin n) k) {a b : Fin n} (h : a ≠ b)
    (c : k) (i : Fin n) : (g * tv0 a b h c).val i b = g.val i b + g.val i a * c := by
  simp [Units.val_mul, elemTransvection_val, mul_add, Matrix.add_apply]

end DworkFamily.Q.TransvectionScalarAvoidance

namespace DworkFamily.Q
open TransvectionScalarAvoidance

theorem rootFullT : RootFullT := by
  intro n _ k _ A S φ hk hA hD hφ hM
  classical
  let R : Fin n → Fin n → Prop := fun i j => ∀ (h : i ≠ j) (c : k), tv0 i j h c ∈ A
  have hr : ∀ x, R x x := fun x h => absurd rfl h
  have hσ : ∀ x : Fin n, ((Equiv.addRight (1 : Fin n))⁻¹ : Equiv.Perm (Fin n)) x = x - 1 := fun x => by
    rw [Equiv.Perm.inv_def, Equiv.addRight_symm]; simp [sub_eq_add_neg]
  have h1 : ∀ x y, R x y → R (x - 1) (y - 1) := fun x y h e c => by
    have e' : x ≠ y := fun w => e (w ▸ rfl)
    have := mul_mem (mul_mem hφ (h e' (c / (φ.val (((Equiv.addRight (1 : Fin n))⁻¹ : Equiv.Perm (Fin n)) x) x *
      φ⁻¹.val y (((Equiv.addRight (1 : Fin n))⁻¹ : Equiv.Perm (Fin n)) y))))) (inv_mem hφ)
    rw [hM.monomial_conj_elemTransvection] at this
    have n1 := hM.ne0 x
    have n2 := hM.inv_ne0 y
    simp only [hσ] at this n1 n2
    convert this using 2
    field_simp
  have h2 : ∀ (m : ℕ) x y, R x y → R (x - m • (1 : Fin n)) (y - m • (1 : Fin n)) := fun m => by
    induction m with
    | zero => intro x y h; simpa using h
    | succ m ih =>
      intro x y h
      have := h1 _ _ (ih x y h)
      simpa only [succ_nsmul, sub_sub] using this
  have h3 : ∀ x y z, R x y → R y z → R x z := fun x y z a b e c => by
    by_cases u : x = y
    · subst u; exact b e c
    by_cases v : y = z
    · subst v; exact a e c
    rw [elemTransvection_eq_commutator u v e]
    exact mul_mem (mul_mem (mul_mem (a _ _) (b _ _)) (inv_mem (a _ _))) (inv_mem (b _ _))
  have ht : ∀ (s x y : Fin n), R x y → R (x + s) (y + s) := fun s x y h => by
    have := h2 (-s).val x y h
    rwa [nsmul_one_val, sub_neg_eq_add, sub_neg_eq_add] at this
  have hn : ∀ (a : Fin n), R 0 a → ∀ m : ℕ, R 0 (m • a) := fun a ha m => by
    induction m with
    | zero => simpa using hr 0
    | succ m ih =>
      have := ht (m • a) 0 a ha
      rw [zero_add, add_comm] at this
      rw [succ_nsmul]; exact h3 _ _ _ ih this
  let H : AddSubgroup (Fin n) :=
    { carrier := {a | R 0 a}
      zero_mem' := hr 0
      add_mem' := fun {a b} ha hb => by
        have := ht a 0 b hb
        rw [zero_add, add_comm] at this
        exact h3 _ _ _ ha this
      neg_mem' := fun {a} ha => by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
        have e : (m + 1) • a = 0 := by
          have := card_nsmul_eq_zero' (G := Fin n) (x := a)
          rw [Nat.card_fin] at this
          have h' : m + 1 = n := hm.symm
          rw [h']; exact this
        rw [succ_nsmul] at e
        have e' : -a = m • a := (eq_neg_of_add_eq_zero_left e).symm
        show R 0 (-a)
        rw [e']; exact hn a ha m }
  have hmem : ∀ a, a ∈ H ↔ R 0 a := fun a => Iff.rfl
  have hR : ∀ x y, R x y ↔ y - x ∈ H := fun x y => ⟨fun h => by
      have := ht (-x) x y h
      rw [add_neg_cancel, ← sub_eq_add_neg] at this
      exact this, fun h => by
      have := ht x 0 (y - x) h
      rwa [zero_add, sub_add_cancel] at this⟩
  have hsym : ∀ x y, R x y → R y x := fun x y h => by
    rw [hR] at h ⊢
    simpa using H.neg_mem h
  have F1 : ∀ g ∈ A, ∀ i i' p : Fin n, g.val i p ≠ 0 → g.val i' p ≠ 0 → R i i' := by
    intro g hg i i' p hi hi'
    obtain ⟨q, hq⟩ : ∃ q, g⁻¹.val p q ≠ 0 := by
      by_contra h; push Not at h
      exact g⁻¹.det_ne_zero (Matrix.det_eq_zero_of_row_eq_zero p h)
    have a : R i q := fun h c => exists_root hA hD hg h hi hq c
    have b : R i' q := fun h c => exists_root hA hD hg h hi' hq c
    exact h3 _ _ _ a (hsym _ _ b)
  by_cases hH : H = ⊤
  · left
    have h6 : ∀ x y, R x y := fun x y => (hR x y).2 (hH ▸ AddSubgroup.mem_top _)
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨z, hz, e⟩ := Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun M => ∃ z ∈ A, z.val = M) y.val y.det_ne_zero
      (fun D hD' => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hD',
        hD _ fun _ _ h => Matrix.diagonal_apply_ne _ h, rfl⟩)
      (fun t => ⟨_, h6 _ _ t.hij t.c, rfl⟩)
      (fun _ _ _ _ ⟨a, ha, e⟩ ⟨b, hb, e'⟩ => ⟨a * b, mul_mem ha hb, by rw [← e, ← e']; rfl⟩)
    rwa [← Units.ext e]
  · right
    refine ⟨H, hH, fun g hg i j i' j' hij hij' hjj => ?_⟩
    refine (hR i' i).1 (hsym _ _ ?_)
    by_cases e : j = j'
    · subst e; exact F1 g hg i i' j hij hij'
    · have hjR : R j' j := (hR j' j).2 hjj
      have e' : j' ≠ j := fun w => e w.symm
      obtain ⟨c, c1, c2⟩ := exists_avoid (b := g.val i j') (u := g.val i' j) hij hij'
      refine F1 (g * tv0 j' j e' c) (mul_mem hg (hjR e' c)) i i' j ?_ ?_
      · rwa [mul_transvection_apply_col]
      · rw [mul_transvection_apply_col]; exact c2

end DworkFamily.Q

end
section

open scoped Matrix MatrixGroups

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TorusScalingUnits
open DworkFamily.M.PerfectSubgroupSoluble DworkFamily.F.DiagonalTraceField

variable {n : ℕ} {k : Type} [Field k]

theorem scale_eq {N u A : ℕ} (hN : N ≠ 0) (hn : n ≠ 0) (hu : orderOf (u : ZMod N) = n)
    (hu1 : IsUnit ((1 : ZMod N) - (u : ZMod N))) (hcop : Nat.Coprime n N) {ζ : k}
    (hζ : IsPrimitiveRoot ζ N) (w : k) (hA : IsUnit (A : ZMod N))
    (h : ∀ j : Fin n, ∃ i : Fin n, ζ ^ u ^ i.val * w = ζ ^ (A * u ^ j.val)) :
    ∃ m : ℕ, (A : ZMod N) = (u : ZMod N) ^ m := by
  have : NeZero n := ⟨hn⟩
  set U : ZMod N := (u : ZMod N) with hUdef
  have hUn : U ^ n = 1 := hu ▸ pow_orderOf_eq_one U
  have hfin : IsOfFinOrder U := orderOf_pos_iff.1 (hu ▸ Nat.pos_of_ne_zero hn)
  have hζfin : IsOfFinOrder ζ := orderOf_pos_iff.1 (by
    rw [← hζ.eq_orderOf]; exact Nat.pos_of_ne_zero hN)
  choose π hπ using h
  let o : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hc : ∀ j, U ^ (π j).val + A = A * U ^ j.val + U ^ (π o).val := by
    intro j
    have e : ζ ^ (u ^ (π j).val + A) = ζ ^ (A * u ^ j.val + u ^ (π o).val) := by
      have ho : ζ ^ u ^ (π o).val * w = ζ ^ A := by simpa [o] using hπ o
      rw [pow_add, pow_add, ← ho, ← hπ j]; ring
    rw [hζfin.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at e
    simpa [hUdef] using e
  have hv : ∀ a b : Fin n, U ^ a.val = U ^ b.val → a = b := by
    intro a b e
    rw [hfin.pow_inj_mod, hu, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at e
    exact Fin.ext e
  have hinj : Function.Injective π := by
    intro a b e
    apply hv
    have h1 := hc a
    rw [e, hc b] at h1
    exact (hA.mul_right_inj.1 (add_right_cancel h1)).symm
  have hbij := Finite.injective_iff_bijective.1 hinj
  have hS : ∑ j : Fin n, U ^ j.val = 0 := by
    have e1 := Fin.sum_univ_eq_sum_range (fun i => U ^ i) n
    have e2 := geom_sum_mul U n
    rw [hUn, sub_self] at e2
    have hu2 : IsUnit (U - 1) := by
      have := hu1.neg
      rwa [neg_sub] at this
    rw [e1]
    exact hu2.mul_left_inj.1 (by rw [zero_mul]; exact e2)
  have hS' : ∑ j : Fin n, U ^ (π j).val = 0 := by
    rw [← hS]; exact hbij.sum_comp (fun j : Fin n => U ^ j.val)
  have hsum : (n : ZMod N) * ((A : ZMod N) - U ^ (π o).val) = 0 := by
    have := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hc j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hS, hS'] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linear_combination this
  have hn0 : IsUnit (n : ZMod N) := (ZMod.isUnit_iff_coprime n N).2 hcop
  refine ⟨(π o).val, sub_eq_zero.1 (hn0.mul_right_inj.1 ?_)⟩
  rw [hsum, mul_zero]

theorem p_unit {p N : ℕ} [CharP k p] (hp : p.Prime) (hN : N ≠ 0) {ζ : k}
    (hζ : IsPrimitiveRoot ζ N) : IsUnit (p : ZMod N) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd hp]
  rintro ⟨m, rfl⟩
  have h1 : (ζ ^ m - 1) ^ p = 0 := by
    rw [sub_pow_char, one_pow, ← pow_mul, mul_comm m p, hζ.pow_eq_one, sub_self]
  have h2 : ζ ^ m = 1 := sub_eq_zero.1 ((pow_eq_zero_iff hp.ne_zero).1 h1)
  have h3 := hζ.dvd_of_pow_eq_one _ h2
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have h4 := Nat.le_of_dvd hm h3
  have := hp.two_le
  nlinarith

theorem kind_pos {N u p ff : ℕ} [CharP k p] (hN : N ≠ 0) (hn : n ≠ 0)
    (hu : orderOf (u : ZMod N) = n) (hu1 : IsUnit ((1 : ZMod N) - (u : ZMod N)))
    (hcop : Nat.Coprime n N) (hp : p.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ N)
    (hne : ∀ a b : ℕ, (p : ZMod N) ^ a * (u : ZMod N) ^ b ≠ -1)
    (hin : ∀ a b : ℕ, (p : ZMod N) ^ a = (u : ZMod N) ^ b → (p : ZMod N) ^ a = 1)
    (x X : GL (Fin n) k) (hx : x.val = Matrix.diagonal (fun j => ζ ^ u ^ j.val))
    (F' : GL (Fin n) k →* GL (Fin n) k) (hK : LarsenPink.Kind (p ^ ff) F')
    (h : X * x * X⁻¹ ∈ LarsenPink.fix F' ⊔ Subgroup.center _) :
    (∀ g, (F' g).val = g.val.map (· ^ p ^ ff)) ∧ (p : ZMod N) ^ ff = 1 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN
  have hq0 : p ^ ff ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hp0 := p_unit hp hN hζ
  set l : Fin n → k := fun j => ζ ^ u ^ j.val with hldef
  have hl : ∀ j, l j ≠ 0 := fun j => pow_ne_zero _ hζ0
  obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.1 h
  have hyF : F' y = y := hy
  obtain ⟨s, hs⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1
    (Subgroup.inv_mem _ hz)
  obtain ⟨s', hs'⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
  have hzi : (z⁻¹).val = Matrix.diagonal (fun _ => s) := by rw [← hs]; rfl
  have hzv : z.val = Matrix.diagonal (fun _ => s') := by rw [← hs']; rfl
  rcases hK with hK | hK
  · refine ⟨hK, ?_⟩
    have hFx : (F' x).val = Matrix.diagonal (fun j => l j ^ p ^ ff) := by
      rw [hK, hx, dmap hq0]
    have hFz : (F' z).val = Matrix.diagonal (fun _ => s' ^ p ^ ff) := by
      rw [hK, hzv, dmap hq0]
    have hcv : (z⁻¹ * F' z).val = Matrix.diagonal (fun _ => s * s' ^ p ^ ff) := by
      rw [Units.val_mul, hzi, hFz, Matrix.diagonal_mul_diagonal]
    have h1 := eig F' X x z y l _ _ hx hFx hyF e hcv
    obtain ⟨m, hm⟩ := scale_eq (A := p ^ ff) hN hn hu hu1 hcop hζ (s * s' ^ p ^ ff)
      (by push_cast; exact hp0.pow _) (fun j => by
        obtain ⟨i, hi⟩ := h1 j
        refine ⟨i, ?_⟩
        have e1 : ζ ^ u ^ i.val * (s * s' ^ p ^ ff) = l j ^ p ^ ff := hi
        rw [e1, hldef]
        show (ζ ^ u ^ j.val) ^ p ^ ff = _
        rw [← pow_mul, mul_comm])
    exact hin ff m (by push_cast at hm; exact hm)
  · exfalso
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    have hxi := inv_diag x l hl hx
    have hFx : (F' x).val = Matrix.diagonal (fun j => (l j)⁻¹ ^ p ^ ff) := by
      rw [hK, hxi, dmap hq0, Matrix.diagonal_transpose]
    have hFz : (F' z).val = Matrix.diagonal (fun _ => s ^ p ^ ff) := by
      rw [hK, hzi, dmap hq0, Matrix.diagonal_transpose]
    have hcv : (z⁻¹ * F' z).val = Matrix.diagonal (fun _ => s * s ^ p ^ ff) := by
      rw [Units.val_mul, hzi, hFz, Matrix.diagonal_mul_diagonal]
    have h1 := eig F' X x z y l _ _ hx hFx hyF e hcv
    have hA : (((N - 1) * p ^ ff : ℕ) : ZMod N) = -(p : ZMod N) ^ ff := by
      rw [Nat.cast_mul, Nat.cast_sub hN1]
      simp
    obtain ⟨m, hm⟩ := scale_eq (A := (N - 1) * p ^ ff) hN hn hu hu1 hcop hζ (s * s ^ p ^ ff)
      (by rw [hA]; exact (hp0.pow _).neg) (fun j => by
        obtain ⟨i, hi⟩ := h1 j
        refine ⟨i, ?_⟩
        have e1 : ζ ^ u ^ i.val * (s * s ^ p ^ ff) = (l j)⁻¹ ^ p ^ ff := hi
        have e2 : (l j)⁻¹ = l j ^ (N - 1) := by
          have e3 : l j ^ (N - 1) * l j = 1 := by
            rw [← pow_succ, Nat.sub_add_cancel hN1]
            show (ζ ^ u ^ j.val) ^ N = 1
            rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
          exact (eq_inv_of_mul_eq_one_left e3).symm
        rw [e1, e2]
        show ((ζ ^ u ^ j.val) ^ (N - 1)) ^ p ^ ff = _
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring)
    rw [hA] at hm
    have hUn : (u : ZMod N) ^ n = 1 := hu ▸ pow_orderOf_eq_one _
    refine hne ff ((n - 1) * m) ?_
    have e3 : (u : ZMod N) ^ m * (u : ZMod N) ^ ((n - 1) * m) = 1 := by
      rw [← pow_add, show m + (n - 1) * m = n * m by
        obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
        simp; ring, pow_mul, hUn, one_pow]
    linear_combination (-(u : ZMod N) ^ ((n - 1) * m)) * hm - e3

end DworkFamily.DworkMonodromyAllRanks.TorusScalingUnits
end
end
section

open scoped MatrixGroups Matrix
open MvPolynomial LarsenPink LarsenPink.D LarsenPinkRootElements LarsenPinkRootElements.Big Matrix Matrix.ProjGenLinGroup

namespace DworkFamily.Q.CompositeTorusExponents
variable {n : ℕ} {k : Type} [Field k]

theorem N_ne {N u : ℕ} (hn : 2 ≤ n) (ho : orderOf (u : ZMod N) = n) : N ≠ 0 := by
  rintro rfl
  have h1 : (u : ZMod 0) ^ n = 1 := by rw [← ho]; exact pow_orderOf_eq_one _
  have h2 : (u : ℤ) ^ n = 1 := h1
  have h3 : u ^ n = 1 := by exact_mod_cast h2
  have h4 : u = 1 := (Nat.pow_eq_one.1 h3).resolve_right (by omega)
  subst h4
  simp at ho; omega

theorem HasPrimesOfPrescribedOrder₂.mono {N u J J' : ℕ} {f : ℕ → ℕ} (h : HasPrimesOfPrescribedOrder n N u J f) (le : J' ≤ J) : HasPrimesOfPrescribedOrder n N u J' f :=
  fun d a b => let ⟨p, q, r, s⟩ := h d a b; ⟨p, q, by omega, s⟩

theorem cycle_on_eigenlines_of_conj_eq_pow {N u : ℕ} {ζ : k} {x φ : GL (Fin n) k} [NeZero n] (hN : N ≠ 0)
    (ho : orderOf (u : ZMod N) = n) (hζ : IsPrimitiveRoot ζ N)
    (hx : x.val = Matrix.diagonal fun j => ζ ^ u ^ j.val) (h : φ * x * φ⁻¹ = x ^ u) :
    (Function.Injective fun i : Fin n => ζ ^ u ^ i.val) ∧
      Mono φ (Equiv.addRight (1 : Fin n))⁻¹ := by
  have fo : IsOfFinOrder (u : ZMod N) := orderOf_pos_iff.1 (ho ▸ NeZero.pos n)
  have key : ∀ a b : ℕ, ζ ^ u ^ a = ζ ^ u ^ b ↔ a ≡ b [MOD n] := fun a b => by
    rw [(hζ.isOfFinOrder hN).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, fo.pow_eq_pow_iff_modEq, ho]
  refine ⟨fun i j e => Fin.ext (((key _ _).1 e).eq_of_lt_of_lt i.2 j.2), fun i j hij => ?_⟩
  have e0 : φ * x = x ^ u * φ := by rw [← h]; group
  have e : (φ.val * x.val) i j = ((x ^ u).val * φ.val) i j := by rw [← Units.val_mul, e0]; rfl
  rw [Units.val_pow_eq_pow_val, hx, Matrix.diagonal_pow,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.pow_apply, ← pow_mul, ← pow_succ, mul_comm] at e
  by_contra h0
  have := (key _ _).1 (mul_right_cancel₀ h0 e)
  refine hij ((Equiv.eq_symm_apply _).2 (Fin.ext ?_))
  rw [Equiv.coe_addRight, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← this, Nat.mod_eq_of_lt j.2]

theorem pow_diag {u a : ℕ} {ζ : k} {x : GL (Fin n) k}
    (hx : x.val = Matrix.diagonal fun j => ζ ^ u ^ j.val) :
    (x ^ a).val = Matrix.diagonal fun j => (ζ ^ a) ^ u ^ j.val := by
  rw [Units.val_pow_eq_pow_val, hx, Matrix.diagonal_pow]
  congr 1; funext j; rw [Pi.pow_apply, ← pow_mul, ← pow_mul, mul_comm]

theorem orderOf_mk {e u : ℕ} {ω : k} {y : GL (Fin n) k} (hn : 2 ≤ n) (he : e.Prime)
    (hω : IsPrimitiveRoot ω e) (hy : y.val = Matrix.diagonal fun j => ω ^ u ^ j.val)
    (hu : (u : ZMod e) ≠ 1) : orderOf (ProjGenLinGroup.mk y) = e := by
  have hyt : y ^ e = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hy, Matrix.diagonal_pow, Units.val_one, ← Matrix.diagonal_one]
    congr 1; funext j; rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
  have : Fact e.Prime := ⟨he⟩
  refine orderOf_eq_prime (by rw [← map_pow, hyt, map_one]) fun a3 => ?_
  obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 (a3.symm : ProjGenLinGroup.mk 1 = _)
  rw [one_mul, scalar_eq] at hc
  have d : ∀ i : Fin n, ω ^ u ^ i.val = c := fun i => by
    have := congrArg (fun g : GL (Fin n) k => g.val i i) hc
    simpa [hy, diagUnit_val₂] using this.symm
  have e01 : ω ^ u ^ 1 = ω ^ u ^ 0 := (d ⟨1, by omega⟩).trans (d ⟨0, by omega⟩).symm
  rw [pow_one, pow_zero] at e01
  have := (hω.isOfFinOrder he.ne_zero).pow_eq_pow_iff_modEq.1 e01
  rw [← hω.eq_orderOf] at this
  exact hu (by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 this)

def CompositeTorusData (n : ℕ) [NeZero n] (t : ℕ) (Γ : Subgroup (GL (Fin n) k)) : Prop :=
  ∃ (N u : ℕ) (f : ℕ → ℕ) (x φ : GL (Fin n) k) (ζ : k), Finite Γ ∧ IsPrimitiveRoot ζ N ∧
    orderOf (u : ZMod N) = n ∧ HasPrimesOfPrescribedOrder n N u t f ∧ x.val = Matrix.diagonal (fun j => ζ ^ u ^ j.val) ∧
    x ∈ Γ ∧ φ ∈ Γ ∧ φ * x * φ⁻¹ = x ^ u ∧ ¬ IsImprimitiveByCosets Γ

theorem vanishing_poly_eq_zero_of_compositeTorusData (hT : TorusFullT) (hR : RootFullT) [NeZero n] (h2 : 2 ≤ n) (d : ℕ) :
    ∃ J, ∀ (t : ℕ) (k : Type) [Field k] [Infinite k] (Γ : Subgroup (GL (Fin n) k)), J < t →
      CompositeTorusData n t Γ → ∀ P ∈ Van (Γ ⊔ Subgroup.center _) d, P = 0 := by
  obtain ⟨J, hJ⟩ := hT n d
  refine ⟨J, fun t k _ _ Γ h1 ⟨N, u, f, x, φ, ζ, _, hζ, ho, hp, hx, hxΓ, hφ, hc, hn⟩ P hP => ?_⟩
  obtain ⟨-, mo⟩ := cycle_on_eigenlines_of_conj_eq_pow (N_ne h2 ho) ho hζ hx hc
  have le : Γ ⊔ Subgroup.center _ ≤ Clo (Γ ⊔ Subgroup.center _) d := fun g hg P hP => hP.2 g hg
  have hS : CutBy (Clo (Γ ⊔ Subgroup.center _) d) (Van (Γ ⊔ Subgroup.center _) d) :=
    fun _ => Iff.rfl
  have l1 := le_sup_left.trans le
  rcases hR n k _ _ φ inferInstance hS
    (hJ k _ _ N u f ζ x hS (fun _ h => h.1) (le_sup_right.trans le) inferInstance hζ
      (HasPrimesOfPrescribedOrder₂.mono hp h1.le) hx (l1 hxΓ)) (l1 hφ) mo with h | ⟨H, hH, hb⟩
  · exact zero_of_GL fun g => (h ▸ Subgroup.mem_top g : g ∈ Clo _ d) P hP
  · exact absurd ⟨H, hH, fun g hg => hb g (l1 hg)⟩ hn

theorem le_card_tilde_of_compositeTorusData [IsAlgClosed k] [NeZero n] (hn : 2 ≤ n) {t : ℕ} {Γ : Subgroup (GL (Fin n) k)}
    (h : CompositeTorusData n t Γ) : t ≤ Nat.card (tilde Γ) := by
  obtain ⟨N, u, f, x, φ, ζ, hΓ, hζ, ho, hp, hx, hxΓ, -, -, -⟩ := h
  have := tilde_fin (by omega) hΓ
  obtain ⟨he, ⟨a, ha⟩, ht, hu⟩ := hp n dvd_rfl (by omega)
  have hN := N_ne hn ho
  have o := orderOf_mk hn he (hζ.pow (Nat.pos_of_ne_zero hN) (by rw [ha, mul_comm]))
    (pow_diag (a := a) hx) (by intro h1; rw [h1, orderOf_one] at hu; omega)
  obtain ⟨v, hv, c, e'⟩ := mem_sup_center (le_tilde (by omega) Γ (pow_mem hxΓ a))
  rw [e', map_mul, mk_scalar, mul_one] at o
  exact ht.le.trans (Nat.le_of_dvd Nat.card_pos
    (o ▸ (orderOf_map_dvd ProjGenLinGroup.mk v).trans (Subgroup.orderOf_dvd_natCard _ hv)))

end DworkFamily.Q.CompositeTorusExponents
end
section

open scoped MatrixGroups Matrix
open Filter LarsenPink LarsenPinkRootElements LarsenPinkRootElements.Big LarsenPinkRootElements.LarsenPinkInequality₂ Module MvPolynomial

namespace DworkFamily.Q.CompositeTorusExponents
section
variable {m : ℕ} {k : ℕ → Type} [∀ n, Field (k n)]
variable {K : Type} [Field K] {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K}

theorem denseT (hT : TorusFullT) (hR : RootFullT) (hG : GeometryOverInfiniteFields) (hD : Dims) [IsAlgClosed K]
    [∀ n, IsAlgClosed (k n)] [NeZero m] (h3 : 3 ≤ m) (h : IsUltraproduct U π)
    (Γ : ∀ n, Subgroup (GL (Fin m) (k n))) (t : ℕ → ℕ)
    (ht : Tendsto t U atTop) (hd : ∀ n, CompositeTorusData m (t n) (Γ n)) :
    DenseSL (star U π fun n => mats (tilde (Γ n))) := by
  have d1 := fun y => star_det h (fun n => tilde_det (Γ n)) (y := y)
  refine ⟨d1, fun P hP => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨y, hy, hy'⟩ := hn
  have G := hG K
  obtain ⟨d, e⟩ : ∃ d, m ^ 2 = d + 2 := ⟨m ^ 2 - 2, by have : 9 ≤ m ^ 2 := by nlinarith
                                                       omega⟩
  have a1 := (hD m K (by omega)).1 ⊤
  rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one, ← sq, e] at a1
  have a2 := G.cut P (irr_SL G (by omega)) (G.mono (Set.image_mono fun y hy => And.intro trivial hy)
    le_rfl a1) ⟨_, ⟨y, hy, rfl⟩, by rwa [eval_co]⟩
  have a3 : DimLt (co '' star U π fun n => mats (tilde (Γ n))) (d + 1) := G.mono (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨fun R hR => hR _ ⟨z, d1 z hz, rfl⟩, by rw [eval_co]; exact hP z hz⟩) le_rfl a2
  obtain ⟨Q, Q0, hQ⟩ := exists_poly (e ▸ dim_cone G a3)
  obtain ⟨R, rfl⟩ := map_surjective π h.1 Q
  obtain ⟨J, hJ⟩ := vanishing_poly_eq_zero_of_compositeTorusData hT hR (n := m) (by omega) R.totalDegree
  have b1 : ∀ᶠ n in (U : Filter ℕ), ∀ g : GL (Fin m) (k n), g ∈ Γ n ⊔ Subgroup.center _ →
      ev g.val (map (Pi.evalRingHom k n) R) = 0 := ev_all fun g => ev_imp fun hg => by
    obtain ⟨u, hu⟩ := ev_ex (P := fun n (u : GL (Fin m) (k n) × k n) =>
      u.1 ∈ tilde (Γ n) ∧ (g n).val = u.2 • u.1.val) (hg.mono fun n x => by
        obtain ⟨u, hu, c, e⟩ := mem_sup_center
          (sup_le (le_tilde (by omega) (Γ n)) le_sup_right x)
        refine ⟨(u, c), hu, ?_⟩
        rw [e]
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
          ← Matrix.smul_one_eq_diagonal])
    rw [← h.2, ← lim_ev]
    refine hQ _ ⟨π fun n => (u n).2, lim π fun n => (u n).1.val,
      ⟨_, hu.mono fun n x => ⟨_, x.1, rfl⟩, rfl⟩, ?_⟩
    rw [← lim_smul, lim_eq h]
    exact hu.mono fun n x => x.2
  refine Q0 (CompatibilityTheory.MvPolynomial.ext _ _ fun s => ?_)
  ((first | rewrite [coeff_map] | (unfold MvPolynomial.coeff; rewrite [coeff_map]) | (have hh_ := coeff_map; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_map; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_map] | simp only [coeff_map] | skip); (first | rewrite [coeff_zero] | (unfold MvPolynomial.coeff; rewrite [coeff_zero]) | (have hh_ := coeff_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_zero] | simp only [coeff_zero] | skip); (first | rewrite [h.2] | (unfold MvPolynomial.coeff; rewrite [h.2]) | (have hh_ := h.2; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @h.2; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [h.2] | simp only [h.2] | skip); (try with_reducible rfl))
  filter_upwards [b1, ht.eventually_gt_atTop J] with n h1 h2
  have := hJ _ _ _ h2 (hd n) _ ⟨Finset.sup_mono (support_map_subset _ _), h1⟩
  simpa [coeff_map] using congrArg (coeff s) this
end

theorem bigExT (hT : TorusFullT) (hR : RootFullT) (hG : GeometryOverInfiniteFields) (hL : LarsenPinkInequality) (hD : Dims) :
    BigExT := by
  intro m c _ h3
  by_contra hn
  have : ∀ J : ℕ, ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k)
      (Γ : Subgroup (GL (Fin m) k)), CompositeTorusData m J Γ ∧
        ¬ ∃ Q E : ℝ, Big (tilde Γ) Q E ∧ E ^ c ≤ Q := fun J => by
    by_contra e
    refine hn ⟨J, fun N u f k i j Γ x φ ζ a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_⟩
    by_contra e'
    exact e ⟨k, i, j, Γ, ⟨N, u, f, x, φ, ζ, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, e'⟩
  choose k i j Γ hd hb using this
  obtain ⟨K, _, π, h⟩ := exists_UP k (hyperfilter ℕ)
  have := alg_closed h
  have tt : Tendsto (fun n : ℕ => n) (hyperfilter ℕ) atTop :=
    tendsto_id.mono_left Nat.hyperfilter_le_atTop
  obtain ⟨n, x⟩ := (ultra hL hD c h3 h (fun n => tilde (Γ n))
    (fun n => by obtain ⟨_, _, _, _, _, _, f, _⟩ := hd n; exact tilde_fin (by omega) f)
    (fun n => tilde_det _) (denseT hT hR hG hD h3 h Γ (fun n => n) tt hd)
    (tendsto_atTop_mono (fun n => le_card_tilde_of_compositeTorusData (by omega) (hd n)) tt)).exists
  exact hb n x

end DworkFamily.Q.CompositeTorusExponents
end
section

open scoped MatrixGroups Matrix commutatorElement
open Matrix Matrix.ProjGenLinGroup LarsenPink LarsenPink.D LarsenPinkRootElements

namespace DworkFamily.Q.CompositeTorusExponents
variable {n : ℕ} {k : Type} [Field k]

theorem groupMainT_of (hB : BigExT) (hU : Uni) (hT : LongRootSubgroupExists) (hR : R1) (hF : Form) (hA : ContainsAllTransvections)
    (hG : GeneratedByTransvections) (hS : Simp) [NeZero n] (h3 : 3 ≤ n) : ∃ J, GroupMainT n J := by
  obtain ⟨cU, hU⟩ := hU n h3
  obtain ⟨cT, hT⟩ := hT n h3
  obtain ⟨cR, hR⟩ := hR n h3
  obtain ⟨cA, hA⟩ := hA n h3
  obtain ⟨J, hJ⟩ := hB n (cU + (cT + 1) * (cR + cA + 6)) h3
  refine ⟨max J n, fun l N u ee k _ _ _ Γ x φ ζ hl hfin hΓ hζ ho hp hx hxΓ hφ hc => ?_⟩
  by_cases hI : IsImprimitiveByCosets Γ
  · exact Or.inr hI
  refine Or.inl ?_
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨Q, E, B, hE⟩ :=
    hJ N u ee k Γ x φ ζ hΓ hζ ho (HasPrimesOfPrescribedOrder₂.mono hp (le_max_left _ _)) hx hxΓ hφ hc hI
  have E1 : 1 ≤ E := one_le_two.trans B.E2
  have pw : ∀ m, m ≤ cU + (cT + 1) * (cR + cA + 6) → E ^ m ≤ Q := fun m hm =>
    (pow_le_pow_right₀ E1 hm).trans hE
  obtain ⟨ω, F, tv, hq⟩ := hT l k _ Q E hl B (pw _ (by nlinarith)) (hU l k _ Q E hl B (pw _ (by omega)))
  have le : E ≤ E ^ (cT + 1) := le_self_pow₀ E1 (by omega)
  have B' := B.mono le
  have hq' : Q ≤ E ^ (cT + 1) * Nat.card F := hq.trans (by gcongr; omega)
  have pw' : ∀ m, m ≤ cR + cA + 6 → (E ^ (cT + 1)) ^ m ≤ Q := fun m hm => by
    rw [← pow_mul]; exact pw _ (by nlinarith)
  have E6 := pw' 6 (by omega)
  generalize E ^ (cT + 1) = E' at *
  have e2 := B'.E2
  have e5 : (2 : ℝ) ^ 5 ≤ E' ^ 5 := by gcongr
  have F23 : 23 ≤ Nat.card F := by
    have : E' * E' ^ 5 ≤ E' * Nat.card F := by rw [← pow_succ']; exact E6.trans hq'
    have : (23 : ℝ) ≤ Nat.card F := by nlinarith [le_of_mul_le_mul_left this (by linarith)]
    exact_mod_cast this
  have gn := B'.isGenericSubgroup_of_big (by omega) (show E' < Q by nlinarith)
  obtain ⟨f, F', X, hf, hK, le1, fx⟩ := hF n l k _ ω F h3 hl hfin gn tv F23
    (hR k _ Q E' ω F B' (pw' _ (by omega)) tv hq')
  have fx' : ∀ g ∈ (tilde Γ).map (MulAut.conj X).toMonoidHom, (∃ a : k, g.val = 1 + a • cj X ω) →
      g ∈ fix F' := by
    rintro _ ⟨g, hg, rfl⟩ ⟨a, ha⟩
    exact fx g hg ⟨a, (cj X).injective (by rw [map_add, map_one, map_smul, ← ha]; rfl)⟩
  have al := hA l f k _ Q E' _ F F' hl (B'.conj X) (pw' _ (by omega)) (tv.conj X) hq' hf hK le1 fx'
  have q23 : 23 ≤ l ^ f := hf ▸ F23
  obtain ⟨fi, pf, si, ce⟩ := hS n l f k F' h3 hl q23 hK
    (((B'.conj X).isGenericSubgroup_of_big (by omega) (show E' < Q by nlinarith)).of_le le1) (by
      obtain ⟨g, hg, e⟩ := ((tv.conj X).2.2 1).2 F.one_mem
      exact ⟨g, fx' g hg ⟨1, e⟩, by rw [IsTransvection, e]; simpa using (tv.conj X).1⟩)
  have le2 : Γ.map (MulAut.conj X).toMonoidHom ≤ fix F' ⊔ Subgroup.center _ :=
    (Subgroup.map_mono (le_tilde (by omega) Γ)).trans ((map_sup_center _ X).trans
      (sup_le le1 le_sup_right))
  intro d hd hd1
  refine ⟨f, F', SpecialFixedSubgroup F', X, q23, hK, rfl, ?_, le2, pf, der n l f k F' h3 hl q23 hK, si, ?_⟩
  · refine (hG n l f k F' h3 hl q23 hK).trans ((Subgroup.closure_le _).2 fun g hg => ?_)
    exact map_sup_center Γ X (Subgroup.map_mono inf_le_left (al g hg.1 hg.2))
  obtain ⟨he, ⟨a, ha⟩, ht, hu⟩ := hp d hd hd1
  set t := ee d with htd
  have hN := N_ne (by omega) ho
  have hmt : n < t := lt_of_le_of_lt (le_max_right _ _) ht
  obtain ⟨y, hyx⟩ : ∃ y, y = x ^ a := ⟨_, rfl⟩
  have hyΓ : y ∈ Γ := hyx ▸ pow_mem hxΓ a
  have o0 : orderOf (mk y) = t := orderOf_mk (by omega) he
    (hζ.pow (Nat.pos_of_ne_zero hN) (show N = a * t by rw [ha, mul_comm])) (hyx ▸ pow_diag hx)
    (by intro h1; rw [h1, orderOf_one] at hu; omega)
  have hyt : mk y ^ t = 1 := o0 ▸ pow_orderOf_eq_one _
  obtain ⟨w, hw, c, h⟩ := mem_sup_center (le2 ⟨y, hyΓ, rfl⟩)
  obtain ⟨ε, -, g1, -, g3, -⟩ := kind_int hK
  have hdet : GeneralLinearGroup.det w ^ ε = GeneralLinearGroup.det w := by rw [← g3, mem_fix.1 hw]
  have hy : w ^ n * dU (fun _ => (GeneralLinearGroup.det w)⁻¹) ∈ SpecialFixedSubgroup F' :=
    ⟨mul_mem (pow_mem hw _) ((g1 _).trans (congrArg dU (funext fun _ => by
      rw [_root_.inv_zpow, hdet]))), by change _ = 1; simp [det_diagUnit]⟩
  have my : mk (w ^ n * dU (fun _ => (GeneralLinearGroup.det w)⁻¹)) =
      mk X * mk y ^ n * (mk X)⁻¹ := by
    have : mk w = mk X * mk y * (mk X)⁻¹ := by
      have := congrArg mk h
      simpa using this.symm
    rw [map_mul, ← scalar_eq, mk_scalar, mul_one, map_pow, this, conj_pow]
  have : Fact t.Prime := ⟨he⟩
  have o : orderOf (QuotientGroup.mk ⟨_, hy⟩ : SpecialFixedSubgroup F' ⧸ Subgroup.center (SpecialFixedSubgroup F')) = t := by
    refine orderOf_eq_prime ?_ fun e => ?_
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      have : (w ^ n * dU (fun _ => (GeneralLinearGroup.det w)⁻¹)) ^ t ∈ Subgroup.center _ := by
        rw [← mk_eq_one, map_pow, my, conj_pow, ← pow_mul, mul_comm n, pow_mul, hyt]
        simp
      exact Subgroup.mem_center_iff.2 fun a => Subtype.ext (Subgroup.mem_center_iff.1 this a)
    · have := mk_eq_one.2 (ce _ ((QuotientGroup.eq_one_iff _).1 e))
      rw [my] at this
      have a1 : mk y ^ n = 1 := by simpa using this
      have a3 : mk y = 1 := by
        have := pow_gcd_eq_one.2 ⟨a1, hyt⟩
        rwa [(Nat.coprime_of_lt_prime (by omega) hmt he).symm.gcd_eq_one, pow_one] at this
      rw [a3, orderOf_one] at o0
      exact he.one_lt.ne o0
  exact o ▸ orderOf_dvd_natCard _

end DworkFamily.Q.CompositeTorusExponents
end
