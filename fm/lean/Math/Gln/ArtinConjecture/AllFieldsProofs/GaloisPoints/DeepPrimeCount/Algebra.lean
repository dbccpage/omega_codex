import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YDeep1
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module TrivSqZeroExt Matrix

variable {n : ℕ}

def proj {R : Type} [CommRing R] (s : Bool) (y : Mat n R) : Mat n R :=
  Matrix.of fun a c => if Out s a c then 0 else y a c

theorem proj_mem {R : Type} [CommRing R] (s : Bool) (y : Mat n R) : proj s y ∈ tri n R s :=
  fun a c h => by simp [proj, h]

theorem proj_add {R : Type} [CommRing R] (s : Bool) (x y : Mat n R) : proj s (x + y) = proj s x + proj s y := by
  ext a c; simp only [proj, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem proj_sub {R : Type} [CommRing R] (s : Bool) (x y : Mat n R) : proj s (x - y) = proj s x - proj s y := by
  ext a c; simp only [proj, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem proj_map {R S : Type} [CommRing R] [CommRing S] (s : Bool) (y : Mat n R) (f : R → S) (hf : f 0 = 0) :
    (proj s y).map f = proj s (y.map f) := by
  ext a c; simp only [proj, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp [hf]

theorem proj_twistedMul_zero {R : Type} [CommRing R] (s : Bool) (x y : Mat n R) :
    proj s (triangularAlgebraMul 0 x y) = proj s x * proj s y := by
  ext a c
  by_cases h : Out s a c
  · rw [Matrix.mul_apply]
    refine (if_pos h).trans (Finset.sum_eq_zero fun m _ => ?_).symm
    simp only [proj, Matrix.of_apply]
    by_cases h1 : Out s a m
    · simp [h1]
    · rw [if_pos (show Out s m c by cases s <;> simp [Out] at * <;> omega)]; simp
  · rw [Matrix.mul_apply]
    refine (if_neg h).trans ?_
    rw [orderMul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [proj, Matrix.of_apply]
    rw [cst_zero]
    cases s <;> simp only [Out, Bool.false_eq_true, if_false, if_true] at * <;>
      split_ifs <;> first | (exfalso; omega) | simp

theorem twistedMul_zero_apply_diag₂ {R : Type} [CommRing R] (x y : Mat n R) (i : Fin (n + 1)) :
    triangularAlgebraMul 0 x y i i = x i i * y i i := by
  rw [orderMul_apply, Finset.sum_eq_single i]
  · simp
  · intro m _ hm
    rw [cst_zero, if_neg (by omega)]
    simp
  · simp

theorem twistedBracket_zero_diag {R : Type} [CommRing R] (x y : Mat n R) (i : Fin (n + 1)) : algebraCommutator 0 x y i i = 0 := by
  rw [algebraCommutator, Matrix.sub_apply, twistedMul_zero_apply_diag₂, twistedMul_zero_apply_diag₂]; ring

theorem orderPolyShift_zero_diag {R : Type} [CommRing R] (η : Fin (n + 1) → R) (y : Mat n R) (i : Fin (n + 1)) :
    orderPolyShift 0 η y i i = ∑ c : Fin (n + 1), η c * (y i i - 1) ^ c.1 := by
  have h : ∀ k, opow 0 (y - 1) k i i = (y i i - 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [opow_succ, twistedMul_zero_apply_diag₂, ih, pow_succ]; simp
  simp [orderPolyShift, Matrix.sum_apply, h]

def dual {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {s : Set R} {d : R → k} (hd : d ∈ Der f s) :
    R →+* DualNumber k where
  toFun a := inl (f a) + inr (d a)
  map_one' := by
    have h := hd.2.1 1 1
    simp only [mul_one, map_one, one_mul] at h
    have : d 1 = 0 := by linear_combination -h
    ext <;> simp [this]
  map_mul' a b := by
    ext
    · simp
    · simp [hd.2.1 a b, mul_comm]
  map_zero' := by
    have h := hd.1 0 0
    simp only [add_zero] at h
    have : d 0 = 0 := by linear_combination -h
    ext <;> simp [this]
  map_add' a b := by ext <;> simp [hd.1 a b]

@[simp] theorem fst_dual {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {s : Set R} {d : R → k}
    (hd : d ∈ Der f s) (a : R) : (dual hd a).fst = f a := by simp [dual]

@[simp] theorem snd_dual {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {s : Set R} {d : R → k}
    (hd : d ∈ Der f s) (a : R) : (dual hd a).snd = d a := by simp [dual]

theorem der_zero {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {s : Set R} {d : R → k}
    (hd : d ∈ Der f s) : d 0 = 0 := by
  rw [← snd_dual hd 0, map_zero, snd_zero]

theorem der_one {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {s : Set R} {d : R → k}
    (hd : d ∈ Der f s) : d 1 = 0 := by
  rw [← snd_dual hd 1, map_one, snd_one]

theorem der_sub {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {s : Set R} {d : R → k}
    (hd : d ∈ Der f s) (a c : R) : d (a - c) = d a - d c := by
  rw [← snd_dual hd (a - c), map_sub, snd_sub, snd_dual, snd_dual]

theorem der_prod_pow {R k ι : Type} [CommRing R] [Field k] {f : R →+* k} {s : Set R} {d : R → k}
    (hd : d ∈ Der f s) (A : Finset ι) (c : ι → R) (hc : ∀ i, f (c i) ≠ 0) (e : ι → ℕ) :
    d (∏ i ∈ A, c i ^ e i) = f (∏ i ∈ A, c i ^ e i) * ∑ i ∈ A, (e i : k) * (d (c i) / f (c i)) := by
  classical
  have hpow : ∀ (i : ι) (m : ℕ), d (c i ^ m) = f (c i ^ m) * ((m : k) * (d (c i) / f (c i))) := by
    intro i m
    induction m with
    | zero => simp [der_one hd]
    | succ m ih =>
      have := hc i
      rw [pow_succ, hd.2.1, ih, map_mul]
      push_cast
      field_simp
      ring
  induction A using Finset.induction with
  | empty => simp [der_one hd]
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, hd.2.1, ih, hpow, map_mul]
    ring

theorem exists_relation_element {R k ι : Type} [CommRing R] [Field k] [Fintype ι] (f : R →+* k)
    (c : ι → R) (hc : ∀ i, f (c i) ≠ 0) (a : ι → ℤ) (ha : ∏ i, f (c i) ^ a i = 1) :
    ∃ e : R, f e = 0 ∧ ∃ P : k, P ≠ 0 ∧ ∀ (s : Set R) (d : R → k), d ∈ Der f s →
      d e = P * ∑ i, (a i : k) * (d (c i) / f (c i)) := by
  have hsplit : ∀ i, ((a i).toNat : ℤ) - ((-a i).toNat : ℤ) = a i := fun i => by omega
  have hprod : f (∏ i, c i ^ (a i).toNat) = f (∏ i, c i ^ (-a i).toNat) := by
    have h1 : ∀ i, f (c i) ^ (a i).toNat = f (c i) ^ a i * f (c i) ^ (-a i).toNat := by
      intro i
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hc i)]
      congr 1
      omega
    simp only [map_prod, map_pow]
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, ha, one_mul]
  refine ⟨∏ i, c i ^ (a i).toNat - ∏ i, c i ^ (-a i).toNat, by rw [map_sub, hprod, sub_self],
    f (∏ i, c i ^ (-a i).toNat), ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [map_pow]; exact pow_ne_zero _ (hc i)
  · intro s d hd
    rw [der_sub hd, der_prod_pow hd _ c hc, der_prod_pow hd _ c hc, hprod, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← sub_mul]
    congr 1
    exact_mod_cast congrArg (Int.cast : ℤ → k) (hsplit i)

theorem eq_of_ne_zero_codim {k R : Type} [Field k] {U W : Submodule k (R → k)} [FiniteDimensional k W] (le : U ≤ W)
    (hr : finrank k W ≤ finrank k U + 1) {e₁ e₂ : R} (h₁ : ∀ d ∈ U, d e₁ = 0) (h₂ : ∀ d ∈ U, d e₂ = 0)
    {d₁ d₂ : R → k} (m₁ : d₁ ∈ W) (m₂ : d₂ ∈ W) : d₁ e₁ * d₂ e₂ = d₁ e₂ * d₂ e₁ := by
  by_cases hU : d₁ ∈ U
  · rw [h₁ _ hU, h₂ _ hU]; ring
  · have hle : U ⊔ Submodule.span k {d₁} ≤ W := sup_le le ((Submodule.span_singleton_le_iff_mem ..).2 m₁)
    have : FiniteDimensional k ↥(U ⊔ Submodule.span k {d₁}) := Submodule.finiteDimensional_of_le hle
    have hlt : U < U ⊔ Submodule.span k {d₁} :=
      lt_of_le_of_ne le_sup_left fun e =>
        hU (e.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self d₁))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have he : U ⊔ Submodule.span k {d₁} = W := Submodule.eq_of_le_of_finrank_le hle (by omega)
    rw [← he, Submodule.mem_sup] at m₂
    obtain ⟨u, hu, v, hv, rfl⟩ := m₂
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁ _ hu, h₂ _ hu]
    ring

theorem det_cross {K : Type} [CommRing K] (s : Bool) (A : Mat n K) (hA : A ∈ tri n K s) {P Q : Fin (n + 1)}
    (ne : P ≠ Q) : ((A.updateRow Q (Pi.single P 1)).updateRow P (Pi.single Q 1)).det =
      -∏ j, if j = P ∨ j = Q then 1 else A j j := by
  set B : Mat n K := (A.updateRow P (Pi.single P 1)).updateRow Q (Pi.single Q 1) with hB
  have e : ((A.updateRow Q (Pi.single P 1)).updateRow P (Pi.single Q 1)) =
      B.submatrix (Equiv.swap P Q) id := by
    ext a c
    rw [hB, Matrix.submatrix_apply, id_eq]
    by_cases h1 : a = P
    · subst h1; simp [Matrix.updateRow_apply, ne]
    by_cases h2 : a = Q
    · subst h2; simp [Matrix.updateRow_apply, ne, ne.symm]
    · simp [Matrix.updateRow_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2]
  have hB' : B ∈ tri n K s := by
    intro a c h
    have hac : a ≠ c := by rintro rfl; cases s <;> simp [Out] at h
    simp only [hB, Matrix.updateRow_apply]
    split_ifs with h1 h2
    · subst h1; simp [hac.symm]
    · subst h2; simp [hac.symm]
    · exact hA a c h
  have hd : B.det = ∏ j, B j j := by
    cases s
    · exact Matrix.det_of_isLowerTriangular B fun a c h => hB' a c (by simpa [Out] using h)
    · exact Matrix.det_of_isUpperTriangular fun a c h => hB' a c (by simpa [Out] using h)
  rw [e, Matrix.det_permute, Equiv.Perm.sign_swap ne, hd]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases eq_or_ne j P with rfl | h1
  · simp [hB, Matrix.updateRow_apply, ne]
  rcases eq_or_ne j Q with rfl | h2
  · simp [hB, Matrix.updateRow_apply]
  · simp [hB, Matrix.updateRow_apply, h1, h2]

theorem adjugate_eq_zero_of_rank_lt {k : Type} [Field k] (A : Mat n k) (h : A.rank < n) : A.adjugate = 0 := by
  ext a c
  rw [Matrix.adjugate_apply, Matrix.zero_apply]
  by_contra hne
  have hli : LinearIndependent k (A.updateRow c (Pi.single a 1)).row :=
    Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
  have hli' : LinearIndependent k fun j : {j // j ≠ c} => A.row j.1 := by
    convert hli.comp _ Subtype.val_injective using 1
    funext j
    ext x
    simp [Matrix.updateRow_apply, j.2]
  have h1 := finrank_span_eq_card hli'
  have h2 : finrank k (Submodule.span k (Set.range fun j : {j // j ≠ c} => A.row j.1)) ≤
      finrank k (Submodule.span k (Set.range A.row)) :=
    Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range Subtype.val A.row))
  rw [← Matrix.rank_eq_finrank_span_row, h1] at h2
  simp [Fintype.card_subtype_compl] at h2
  omega

theorem mul_eq_right_of_fst {k : Type} [CommRing k] (A G : Mat n (DualNumber k)) (hA : A.map fst = 1)
    (hG : G.map fst = 0) : A * G = G := by
  have ha : ∀ a c, (A a c).fst = (1 : Mat n k) a c := fun a c => congrFun (congrFun hA a) c
  have hg : ∀ a c, (G a c).fst = 0 := fun a c => congrFun (congrFun hG a) c
  ext a c
  · simp [Matrix.mul_apply, fst_sum, hg]
  · simp [Matrix.mul_apply, snd_sum, snd_mul, hg, ha, Matrix.one_apply]

theorem mul_eq_left_of_fst {k : Type} [CommRing k] (A G : Mat n (DualNumber k)) (hA : A.map fst = 1)
    (hG : G.map fst = 0) : G * A = G := by
  have ha : ∀ a c, (A a c).fst = (1 : Mat n k) a c := fun a c => congrFun (congrFun hA a) c
  have hg : ∀ a c, (G a c).fst = 0 := fun a c => congrFun (congrFun hG a) c
  ext a c
  · simp [Matrix.mul_apply, fst_sum, hg]
  · simp [Matrix.mul_apply, snd_sum, snd_mul, hg, ha, Matrix.one_apply]

theorem snd_adjugate {k : Type} [Field k] (s : Bool) (M : Mat n k) (hM : M ∈ tri n k s) (hr : M.rank < n)
    {P Q : Fin (n + 1)} (ne : P ≠ Q) (m : Mat n k) (N : Mat n (DualNumber k))
    (hN₁ : N.map fst = M) (hN₂ : N.map snd = Matrix.single P Q 1 + (m * M - M * m)) :
    (N.adjugate P Q).snd = -∏ j, if j = P ∨ j = Q then 1 else M j j := by
  let I : k →+* DualNumber k := inlHom k k
  let ε : DualNumber k := inr 1
  let G : Mat n (DualNumber k) := M.map I + ε • Matrix.single P Q 1
  let U : Mat n (DualNumber k) := 1 + ε • m.map I
  let V : Mat n (DualNumber k) := 1 - ε • m.map I
  have hεε : ε * ε = 0 := inr_mul_inr _ _ _
  have hN : N = U * G * V := by
    have : U * G * V = M.map I + ε • (Matrix.single P Q 1 + (m.map I * M.map I - M.map I * m.map I)) := by
      simp only [U, G, V, add_mul, mul_add, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hεε, zero_smul, add_zero, smul_add, smul_sub]
      abel
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul]
    ext a c
    · have := congrFun (congrFun hN₁ a) c
      simp only [Matrix.map_apply] at this
      simp [this, I, ε, -Matrix.map_mul, -Matrix.smul_single]
    · have := congrFun (congrFun hN₂ a) c
      simp only [Matrix.map_apply] at this
      simp [this, I, ε, Matrix.single_apply, apply_ite (snd : DualNumber k → k), -Matrix.map_mul, -Matrix.smul_single]
  have hF : ∀ A : Mat n (DualNumber k), A.adjugate.map fst = (A.map fst).adjugate := fun A =>
    RingHom.map_adjugate (fstHom k k k).toRingHom A
  have hU : U.adjugate.map fst = 1 := by
    rw [hF, show U.map fst = 1 from ?_, Matrix.adjugate_one]
    ext a c; simp [U, ε, Matrix.one_apply, apply_ite (fst : DualNumber k → k)]
  have hV : V.adjugate.map fst = 1 := by
    rw [hF, show V.map fst = 1 from ?_, Matrix.adjugate_one]
    ext a c; simp [V, ε, Matrix.one_apply, apply_ite (fst : DualNumber k → k)]
  have hG : G.adjugate.map fst = 0 := by
    rw [hF, show G.map fst = M from ?_, adjugate_eq_zero_of_rank_lt M hr]
    ext a c; simp [G, ε, I, -Matrix.smul_single]
  rw [hN, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, mul_eq_left_of_fst _ _ hU hG,
    mul_eq_right_of_fst _ _ hV hG, Matrix.adjugate_apply]
  have hrow : G.updateRow Q (Pi.single P 1) = ((M.map I).updateRow Q (Pi.single P 1)).updateRow P
      ((M.map I) P + ε • Pi.single Q 1) := by
    apply Matrix.ext
    intro a c
    simp only [G, Matrix.updateRow_apply]
    by_cases h1 : a = P
    · subst h1; simp [ne, Matrix.single_apply, Pi.single_apply, eq_comm]
    · simp [h1, Ne.symm h1]
  rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    show (((M.map I).updateRow Q (Pi.single P 1)).updateRow P ((M.map I) P)) =
      (M.map I).updateRow Q (Pi.single P 1) from ?_]
  · have h0 : (M.map I).adjugate = 0 := by
      have := RingHom.map_adjugate I M
      rw [adjugate_eq_zero_of_rank_lt M hr] at this
      exact (Eq.trans this.symm (by simp))
    rw [← Matrix.adjugate_apply, h0, det_cross s (M.map I) (fun a c h => by simp [hM a c h]) ne]
    have : (∏ j, if j = P ∨ j = Q then 1 else (M.map I) j j) = I (∏ j, if j = P ∨ j = Q then 1 else M j j) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    rw [this]
    generalize (∏ j, if j = P ∨ j = Q then 1 else M j j) = π
    simp [I, ε]
  · apply Matrix.ext
    intro a c
    simp only [Matrix.updateRow_apply]
    split_ifs with h1 h2 <;> simp_all

end ArtinAllFieldsProofs.YDeep1
