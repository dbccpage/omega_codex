import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.Defs

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Polynomial
variable {p : ℕ} [Fact p.Prime] {κ : ArtinSchreierExponent₂ p}
theorem a1_add {E F : ArtinSchreierPoint₂ κ →₀ ℤ} (e : 0 ≤ E) (f : 0 ≤ F) : mE (E + F) = mE E * mE F := by
  classical
  have h (G : ArtinSchreierPoint₂ κ →₀ ℤ) (s : G.support ⊆ E.support ∪ F.support) : mE G = ∏ x ∈ E.support ∪ F.support, a0_m x ^ (G x).toNat := Finsupp.prod_of_support_subset _ s _ fun _ _ => pow_zero _
  rw [h _ Finsupp.support_add, h _ Finset.subset_union_left, h _ Finset.subset_union_right, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ => by rw [Finsupp.add_apply, Int.toNat_add (e x) (f x), pow_add (a0_m x)]
theorem a1_one (x : ArtinSchreierPoint₂ κ) : mE (Finsupp.single x 1) = a0_m x := by rw [mE, Finsupp.prod_single_index (by simp)]; exact pow_one _
theorem a1_c (x : ArtinSchreierPoint₂ κ) (r : Rb κ) : r - algebraMap (PrimeFieldAlgClosure p) _ (a0_ev x r) ∈ a0_m x := by
  have : (Ideal.Quotient.mk (a0_m x)).comp (AdjoinRoot.mk _) = ((Ideal.Quotient.mk (a0_m x)).comp ((algebraMap (PrimeFieldAlgClosure p) _).comp (a0_ev x))).comp (AdjoinRoot.mk _) :=
    ringHom_ext' (ringHom_ext (fun a => congrArg _ (by simp [a0_ev])) (Ideal.Quotient.eq.2 (Ideal.subset_span (Or.inl (by simp [a0_ev]; rfl))))) (Ideal.Quotient.eq.2 (Ideal.subset_span (Or.inr (by simp [a0_ev]; rfl))))
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective r
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun this r)
theorem a1_ker (x : ArtinSchreierPoint₂ κ) : a0_m x = RingHom.ker (a0_ev x) := le_antisymm (a0_ker x) fun r h => by simpa [show a0_ev x r = 0 from h] using a1_c x r
theorem a1_max {I : Ideal (Rb κ)} (h0 : I ≠ ⊥) (h : I ≠ ⊤) : ∃ x, I ≤ a0_m x := by
  obtain ⟨m, hm, l⟩ := I.exists_le_maximal h
  obtain ⟨g, gI, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have := a0_fin g0 (l gI)
  have b := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := PrimeFieldAlgClosure p) (K := Rb κ ⧸ m)
  obtain ⟨u, hu⟩ := b.2 (Ideal.Quotient.mk m (AdjoinRoot.mk _ (C X)))
  obtain ⟨v, hv⟩ := b.2 (Ideal.Quotient.mk m (AdjoinRoot.mk _ X))
  let x : ArtinSchreierPoint₂ κ := ⟨(u, v), b.1 (by
    rw [map_sub, map_pow (algebraMap _ _), map_pow (algebraMap _ _), hu, hv, ← sub_eq_zero]; simp only [← map_pow, ← map_sub, AdjoinRoot.mk_self, map_zero])⟩
  have : a0_m x ≤ m := Ideal.span_le.2 (by
    rintro _ (rfl | rfl)
    · rw [map_sub, map_sub]; exact Ideal.Quotient.eq.1 hu.symm
    · rw [map_sub]; exact Ideal.Quotient.eq.1 hv.symm)
  refine ⟨x, l.trans fun r hr => ?_⟩
  have e : a0_ev x r = 0 := by_contra fun n => hm.ne_top (m.eq_top_of_isUnit_mem (by simpa using sub_mem hr (this (a1_c x r))) ((Ne.isUnit n).map (algebraMap (PrimeFieldAlgClosure p) (Rb κ))))
  exact (a1_ker x).ge e
theorem a1_inv (x : ArtinSchreierPoint₂ κ) : ∃ (n : Ideal (Rb κ)) (g : Rb κ), g ≠ 0 ∧ a0_m x * n = Ideal.span {g} := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  obtain ⟨u, hu⟩ := sub_dvd_pow_sub_pow (X : (PrimeFieldAlgClosure p)[X]) (C x.1.1) κ.ν
  replace hu := congrArg (C : _ →+* (PrimeFieldAlgClosure p)[X][X]) hu
  set s : Rb κ := AdjoinRoot.mk _ (C (X - C x.1.1)) with hs
  set y : Rb κ := AdjoinRoot.mk _ (X - C (C x.1.2)) with hy
  have r : y * (y ^ (q + 1) - 1) = s * AdjoinRoot.mk _ (C u) := by
    have e : (C (C (x.1.2 ^ p - x.1.2)) : (PrimeFieldAlgClosure p)[X][X]) = C (C (x.1.1 ^ κ.ν)) := by rw [x.2]
    rw [mul_sub, ← pow_succ' y, ← hq, mul_one, hs, hy, ← map_pow, ← map_sub, ← map_mul, AdjoinRoot.mk_eq_mk, sub_pow_char]
    simp only [map_sub, map_mul, map_pow] at e hu ⊢
    exact ⟨1, by linear_combination hu - e⟩
  refine ⟨Ideal.span {s, y ^ (q + 1) - 1}, s, AdjoinRoot.mk_ne_zero_of_natDegree_lt artinSchreier_monic_natDegree.1 (C_ne_zero.2 (X_sub_C_ne_zero _)) (by rw [natDegree_C, artinSchreier_monic_natDegree.2]; omega), ?_⟩
  rw [a0_m, ← hs, ← hy, Ideal.span_pair_mul_span_pair, r]
  refine le_antisymm (Ideal.span_le.2 ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  · rintro _ (rfl | rfl | rfl | rfl) <;> simp [Ideal.mem_span_singleton]
  · rw [show s = y ^ q * (y * s) - s * (y ^ (q + 1) - 1) by ring]
    refine sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)) (Ideal.subset_span ?_) <;> rw [← show s = y ^ q * (y * s) - s * (y ^ (q + 1) - 1) by ring] <;> simp
theorem a1_ind {P : (ArtinSchreierPoint₂ κ →₀ ℤ) → Prop} (h0 : P 0) (st : ∀ x E, 0 ≤ E → P E → P (Finsupp.single x 1 + E)) (E : ArtinSchreierPoint₂ κ →₀ ℤ) (e : 0 ≤ E) : P E := by
  have m : E ∈ AddSubmonoid.closure (Set.range (Finsupp.single · (1 : ℤ))) := Finsupp.sum_single E ▸ sum_mem fun x _ => by
    convert nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self (f := (Finsupp.single · (1 : ℤ))) x)) (E x).toNat using 1
    simp [show 0 ≤ E x from e x]
  clear e
  have : 0 ≤ E ∧ P E := AddSubmonoid.closure_induction_left (motive := fun E _ => 0 ≤ E ∧ P E) ⟨le_rfl, h0⟩ (by rintro _ ⟨x, rfl⟩ F _ h; exact ⟨add_nonneg (Finsupp.single_nonneg.2 zero_le_one) h.1, st x F h.1 h.2⟩) m
  exact this.2
theorem a1_s (x : ArtinSchreierPoint₂ κ) {E : ArtinSchreierPoint₂ κ →₀ ℤ} (e : 0 ≤ E) : mE (Finsupp.single x 1 + E) = a0_m x * mE E := by rw [a1_add (Finsupp.single_nonneg.2 zero_le_one) e, a1_one]
theorem exists_divisorIdeal_mul_eq_span_singleton (E : ArtinSchreierPoint₂ κ →₀ ℤ) (e : 0 ≤ E) : ∃ (n : Ideal (Rb κ)) (g : Rb κ), g ≠ 0 ∧ mE E * n = Ideal.span {g} := a1_ind (P := fun E => ∃ (n : Ideal (Rb κ)) (g : Rb κ), g ≠ 0 ∧ mE E * n = Ideal.span {g}) ⟨1, 1, one_ne_zero, by simp [mE]⟩ (fun x E e ⟨n, g, g0, h⟩ => by
  obtain ⟨n', g', g1, h'⟩ := a1_inv x
  exact ⟨n' * n, g' * g, mul_ne_zero g1 g0, by rw [a1_s x e, mul_mul_mul_comm, h, h', Ideal.span_singleton_mul_span_singleton]⟩) E e
theorem a1_can {E : ArtinSchreierPoint₂ κ →₀ ℤ} (e : 0 ≤ E) {I J : Ideal (Rb κ)} (h : mE E * I = mE E * J) : I = J := by
  obtain ⟨n, g, g0, hn⟩ := exists_divisorIdeal_mul_eq_span_singleton E e
  exact (Ideal.span_singleton_mul_right_inj g0).1 (by rw [← hn, mul_right_comm, h, mul_right_comm])
theorem a1_div {E : ArtinSchreierPoint₂ κ →₀ ℤ} (e : 0 ≤ E) {I : Ideal (Rb κ)} (h : I ≤ mE E) : ∃ J, I = mE E * J := by
  obtain ⟨n, g, g0, hn⟩ := exists_divisorIdeal_mul_eq_span_singleton E e
  obtain ⟨J, hJ⟩ : ∃ J, I * n = Ideal.span {g} * J := ⟨Submodule.comap (LinearMap.mul (Rb κ) _ g) (I * n), le_antisymm (Ideal.le_span_singleton_mul_iff.2 fun z hz => by
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 (hn.le (Ideal.mul_mono_left h hz)); exact ⟨w, hz, rfl⟩) (Ideal.span_singleton_mul_le_iff.2 fun z hz => hz)⟩
  exact ⟨J, (Ideal.span_singleton_mul_right_inj g0).1 (by rw [mul_left_comm, ← hJ, ← hn]; ring)⟩
theorem a1_fac (I : Ideal (Rb κ)) (h : I ≠ ⊥) : ∃ E, 0 ≤ E ∧ mE E = I := by
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    by_cases t : I = ⊤
    · exact ⟨0, le_rfl, by simp [mE, t]⟩
    obtain ⟨x, l⟩ := a1_max h t
    obtain ⟨J, rfl⟩ := a1_div (Finsupp.single_nonneg.2 zero_le_one) (l.trans_eq (a1_one x).symm)
    have J0 : J ≠ ⊥ := fun e => h (by simp [e])
    obtain ⟨E, e, rfl⟩ := ih J (lt_of_le_not_ge Ideal.mul_le_right fun l => by
      obtain ⟨r, r1, r0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _ (IsNoetherian.noetherian _) l
      obtain ⟨g, gI, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot J0
      rw [(mul_eq_zero.1 (r0 g gI)).resolve_right g0, a1_one] at r1
      simpa using a0_ker x r1) J0
    exact ⟨_, add_nonneg (Finsupp.single_nonneg.2 zero_le_one) e, a1_add (Finsupp.single_nonneg.2 zero_le_one) e⟩
theorem a1_inj {E F : ArtinSchreierPoint₂ κ →₀ ℤ} (e : 0 ≤ E) (f : 0 ≤ F) (h : mE E = mE F) : E = F := by
  have k {E F : ArtinSchreierPoint₂ κ →₀ ℤ} (e : 0 ≤ E) (f : 0 ≤ F) (h : mE E = mE F) x : E x ≤ F x := not_lt.1 fun l => by
    have m : 0 ≤ E ⊓ F := le_inf e f
    have n : 0 ≤ E - E ⊓ F - Finsupp.single x 1 := fun y => by
      classical
      simp only [Finsupp.sub_apply, Finsupp.inf_apply, Finsupp.single_apply, Finsupp.zero_apply]
      split_ifs with q
      · subst q; omega
      · omega
    have c : mE (E - E ⊓ F) = mE (F - E ⊓ F) := a1_can m (((a1_add m (sub_nonneg.2 inf_le_left)).symm.trans (by simpa using h)).trans (a1_add m (sub_nonneg.2 inf_le_right)))
    have := RingHom.ker_isPrime (a0_ev x)
    obtain ⟨y, hy, u⟩ := (Ideal.IsPrime.prod_le this).1 ((c.symm.trans ((congrArg mE (add_sub_cancel _ _).symm).trans (a1_s x n))).trans_le (Ideal.mul_le_left.trans (a0_ker x)))
    have ne : y ≠ x := fun e => by simp [e, l.le] at hy
    exact this.ne_top (top_le_iff.1 ((Ideal.isCoprime_iff_sup_eq.1 (a0_co ne)).ge.trans (sup_le (Ideal.IsPrime.le_of_pow_le u) (a0_ker x))))
  exact le_antisymm (k e f h) (k f e h.symm)
theorem a1_deg (E : ArtinSchreierPoint₂ κ →₀ ℤ) (e : 0 ≤ E) : (Module.finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ mE E) : ℤ) = E.degree := by
  have ne (E : ArtinSchreierPoint₂ κ →₀ ℤ) (e : 0 ≤ E) : ∃ g ≠ 0, g ∈ mE E := (exists_divisorIdeal_mul_eq_span_singleton E e).elim fun n ⟨g, g0, h⟩ => ⟨g, g0, Ideal.mul_le_left (h.ge (Ideal.mem_span_singleton_self g))⟩
  have : Subsingleton (Rb κ ⧸ mE 0) := Ideal.Quotient.subsingleton_iff.2 (by simp [mE])
  refine a1_ind (P := fun E => (Module.finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ mE E) : ℤ) = E.degree) (by simp only [Module.finrank_zero_of_subsingleton]; simp) (fun x E e ih => ?_) E e
  obtain ⟨g, g0, hg⟩ := ne _ (add_nonneg (Finsupp.single_nonneg.2 zero_le_one : 0 ≤ Finsupp.single x (1 : ℤ)) e)
  rw [map_add, ← ih, Finsupp.degree_single]
  rw [a1_s x e] at hg ⊢
  have := a0_fin g0 hg
  have pr : a0_m x ≠ ⊤ := fun t => by simpa using a0_ker x (t.ge (Submodule.mem_top (x := 1)))
  have lt : a0_m x * mE E < mE E := lt_of_le_of_ne Ideal.mul_le_right fun h => pr (a1_can e (by rw [mul_comm, h, Ideal.mul_top]))
  obtain ⟨t, t1, t2⟩ := SetLike.exists_of_lt lt
  obtain ⟨J, hJ⟩ := a1_div e ((Ideal.span_singleton_le_iff_mem _).2 t1)
  obtain ⟨j, j1, j2⟩ : ∃ j ∈ J, a0_ev x j ≠ 0 := by
    by_contra! z
    exact t2 (mul_comm (mE E) _ ▸ Ideal.mul_mono_right (fun j h => (a1_ker x).ge (z j h)) (hJ.le (Ideal.mem_span_singleton_self t)))
  let f := (Ideal.Quotient.factorₐ (PrimeFieldAlgClosure p) lt.le).toLinearMap
  have r := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (Ideal.Quotient.factor_surjective lt.le), finrank_top] at r
  have : LinearMap.ker f = Submodule.span (PrimeFieldAlgClosure p) {Ideal.Quotient.mk _ t} := le_antisymm (fun z hz => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    have zE : z ∈ mE E := Ideal.Quotient.eq_zero_iff_mem.1 hz
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (hJ.ge (Ideal.mul_mem_mul zE j1))
    refine (Submodule.smul_mem_iff _ j2).1 (Submodule.mem_span_singleton.2 ⟨a0_ev x u, Ideal.Quotient.eq.2 ?_⟩)
    convert sub_mem (Ideal.mul_mem_mul (a1_c x j) zE) (Ideal.mul_mem_mul (a1_c x u) t1) using 1
    simp only [Algebra.smul_def]; linear_combination hu) ((Submodule.span_singleton_le_iff_mem _ _).2 (Ideal.Quotient.eq_zero_iff_mem.2 t1))
  rw [this, finrank_span_singleton (mt Ideal.Quotient.eq_zero_iff_mem.1 t2)] at r
  omega
def a1_d (g : Rb κ) : ℕ := (Algebra.norm (PrimeFieldAlgClosure p)[X] g).natDegree
theorem a1_df {g : Rb κ} (h : g ≠ 0) : Module.finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ Ideal.span {g}) = a1_d g := finrank_quotient_span_eq_natDegree_norm (AdjoinRoot.powerBasis' artinSchreier_monic_natDegree.1).basis h
theorem artinSchreier_degree_mul {g h : Rb κ} (a : g ≠ 0) (b : h ≠ 0) : a1_d (g * h) = a1_d g + a1_d h := by
  have n {g : Rb κ} := Algebra.norm_ne_zero_iff_of_basis (AdjoinRoot.powerBasis' (artinSchreier_monic_natDegree (κ := κ)).1).basis (x := g)
  rw [a1_d, map_mul, natDegree_mul (n.2 a) (n.2 b)]; rfl
def a1_Y : Rb κ := AdjoinRoot.mk _ X
def a1_S : Rb κ := AdjoinRoot.mk _ (C X)
theorem a1_r : (a1_S : Rb κ) ^ κ.ν = a1_Y ^ p - a1_Y := by
  rw [eq_comm, ← sub_eq_zero]; simp only [a1_S, a1_Y, ← map_pow, ← map_sub, AdjoinRoot.mk_self]
end ProPGrothendieck.CurvesOverTowers.N
