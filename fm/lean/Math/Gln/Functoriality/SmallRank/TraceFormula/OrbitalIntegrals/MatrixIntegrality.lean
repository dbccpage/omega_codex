import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.DeterminantBaseChange
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.NormedAlgebra
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
section
open Matrix Polynomial
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.UltrametricIntegralMatrices
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
variable (K) in
def oK : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
theorem mem_integralSubring_iff_norm_le_one {x : K} : x ∈ oK K ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem norm_of_integral {x : K} (h : IsIntegral (oK K) x) : ‖x‖ ≤ 1 := by
  obtain ⟨Q, hQ, e⟩ := h
  by_contra hx
  push Not at hx
  have hd : Q.natDegree ≠ 0 := fun h0 => by
    have := Polynomial.eq_one_of_monic_natDegree_zero hQ h0
    simp [this] at e
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at e
  simp only [hQ.coeff_natDegree, map_one, one_mul] at e
  have h1 : ‖∑ i ∈ Finset.range Q.natDegree, (algebraMap (oK K) K) (Q.coeff i) * x ^ i‖ < ‖x‖ ^ Q.natDegree := by
    have hp : 0 < ‖x‖ ^ Q.natDegree := by positivity
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (C := ‖x‖ ^ (Q.natDegree - 1)) (by positivity) fun i hi => ?_) ?_
    · rw [norm_mul, norm_pow]
      have h2 : ‖(algebraMap (oK K) K) (Q.coeff i)‖ ≤ 1 := (Q.coeff i).2
      have h3 : ‖x‖ ^ i ≤ ‖x‖ ^ (Q.natDegree - 1) :=
        pow_le_pow_right₀ hx.le (by have := Finset.mem_range.1 hi; omega)
      calc _ ≤ 1 * ‖x‖ ^ (Q.natDegree - 1) := mul_le_mul h2 h3 (by positivity) zero_le_one
        _ = _ := one_mul _
    · exact pow_lt_pow_right₀ hx (by omega)
  rw [eq_neg_of_add_eq_zero_left e, norm_neg, norm_pow] at h1
  exact lt_irrefl _ h1
theorem coeff_of_integral {t : Matrix (Fin n) (Fin n) K} (h : IsIntegral (oK K) t) (i : ℕ) :
    ‖t.charpoly.coeff i‖ ≤ 1 := by
  let L := AlgebraicClosure K
  let tL : Matrix (Fin n) (Fin n) L := t.map (algebraMap K L)
  have hc : tL.charpoly = t.charpoly.map (algebraMap K L) := Matrix.charpoly_map t (algebraMap K L)
  have hr : ∀ a ∈ tL.charpoly.roots, IsIntegral (oK K) a := by
    intro a ha
    obtain ⟨Q, hQ, e⟩ := h
    have hn : Nonempty (Fin n) := by
      by_contra hn
      have : IsEmpty (Fin n) := not_nonempty_iff.1 hn
      have h1 : tL.charpoly = 1 := by rw [Matrix.charpoly]; exact Matrix.det_isEmpty
      simp at ha
    refine ⟨Q, hQ, ?_⟩
    have hs : a ∈ spectrum L tL := Matrix.mem_spectrum_iff_isRoot_charpoly.2 ((mem_roots'.1 ha).2)
    have e1 : aeval tL (Q.map (algebraMap (oK K) L)) = 0 := by
      rw [aeval_map_algebraMap]
      have : aeval tL Q = (aeval t Q).map (algebraMap K L) := by
        have := Polynomial.aeval_algHom_apply (((Algebra.ofId K L).mapMatrix (m := Fin n)).restrictScalars (oK K)) t Q
        simp at this
        exact this
      rw [this, show aeval t Q = 0 from e]; simp
    have e2 := spectrum.subset_polynomial_aeval tL (Q.map (algebraMap (oK K) L)) ⟨a, hs, rfl⟩
    rw [e1, spectrum.zero_eq] at e2
    have e3 : (Q.map (algebraMap (oK K) L)).eval a = 0 := e2
    rwa [eval_map] at e3
  have hsp : tL.charpoly = (tL.charpoly.roots.map fun a => X - C a).prod := by
    have := (IsAlgClosed.splits tL.charpoly).eq_prod_roots
    rwa [(Matrix.charpoly_monic tL).leadingCoeff, C_1, one_mul] at this
  have hl : tL.charpoly ∈ Polynomial.lifts (integralClosure (oK K) L).val.toRingHom := by
    rw [hsp]
    refine Subsemiring.multiset_prod_mem _ _ fun p hp => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
    have ia : a ∈ integralClosure (oK K) L := hr a ha
    exact ⟨X - C ⟨a, ia⟩, by simp⟩
  obtain ⟨s, hs⟩ := (lifts_iff_coeff_lifts _).1 hl i
  have h1 : IsIntegral (oK K) (algebraMap K L (t.charpoly.coeff i)) := by
    rw [← coeff_map, ← hc, ← hs]; exact s.2
  exact norm_of_integral ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K L).injective).1 h1)
theorem integral_of_coeff {t : Matrix (Fin n) (Fin n) K} (h : ∀ i, ‖t.charpoly.coeff i‖ ≤ 1) :
    IsIntegral (oK K) t := by
  have hl : t.charpoly ∈ Polynomial.lifts (algebraMap (oK K) K) :=
    (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, h i⟩, rfl⟩
  obtain ⟨Q, e, d, hQ⟩ := lifts_and_natDegree_eq_and_monic hl t.charpoly_monic
  refine ⟨Q, hQ, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap K, e]; exact t.aeval_self_charpoly
theorem integral_mul {t s : Matrix (Fin n) (Fin n) K} (c : t * s = s * t) (ht : IsIntegral (oK K) t)
    (hs : IsIntegral (oK K) s) : IsIntegral (oK K) (t * s) := by
  have hc : ∀ a ∈ ({t, s} : Set (Matrix (Fin n) (Fin n) K)), ∀ b ∈ ({t, s} : Set (Matrix (Fin n) (Fin n) K)), a * b = b * a := by
    rintro a (rfl | rfl) b (rfl | rfl) <;> simp [c]
  letI := Algebra.adjoinCommRingOfComm (oK K) (fun a_ ha_ b_ hb_ _ => (hc) a_ ha_ b_ hb_)
  let A := Algebra.adjoin (oK K) ({t, s} : Set (Matrix (Fin n) (Fin n) K))
  have hinj : Function.Injective A.val := Subtype.val_injective
  let t' : A := ⟨t, Algebra.subset_adjoin (by simp)⟩
  let s' : A := ⟨s, Algebra.subset_adjoin (by simp)⟩
  have h1 : IsIntegral (oK K) t' := (isIntegral_algHom_iff A.val hinj).1 ht
  have h2 : IsIntegral (oK K) s' := (isIntegral_algHom_iff A.val hinj).1 hs
  exact (isIntegral_algHom_iff A.val hinj).2 (IsIntegral.mul h1 h2)
theorem coeff_inv {t : Matrix (Fin n) (Fin n) K} (h : ∀ i, ‖t.charpoly.coeff i‖ ≤ 1) (hd : ‖t.det‖ = 1) (i : ℕ) :
    ‖t⁻¹.charpoly.coeff i‖ ≤ 1 := by
  have hu : IsUnit t := (Matrix.isUnit_iff_isUnit_det t).2 (isUnit_iff_ne_zero.2 (by
    intro e; simp [e] at hd))
  rw [Matrix.charpoly_inv t hu, ← Matrix.reverse_charpoly]
  have e : ((-1 : K[X]) ^ Fintype.card (Fin n) * C (Ring.inverse t.det)) =
      C ((-1) ^ Fintype.card (Fin n) * Ring.inverse t.det) := by simp
  rw [e, coeff_C_mul, coeff_reverse, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Ring.inverse_eq_inv', norm_inv, hd, inv_one, one_mul]
  exact h _
section fld
variable {k : Type} [Field k] {A : Matrix (Fin n) (Fin n) k}
open SimpleTraceFormula.SupercuspidalOrbitalVanishing
theorem minpoly_eq (h : A.charpoly.Separable) : minpoly k A = A.charpoly :=
  (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral A)) A.charpoly_monic
    (minpoly_dvd_charpoly A) (by simp [minpoly_deg h])).symm
theorem poly_of_cyc (hn : 0 < n) {w : Fin n → k} (hw : (cm A w).det ≠ 0) {x : Matrix (Fin n) (Fin n) k}
    (hx : x * A = A * x) : ∃ p : k[X], x = aeval A p := by
  obtain ⟨p, hp⟩ := intertwiner_eq_aeval_mul_cyclicBasis hn hw hx w
  exact ⟨p, ((isUnit_iff_isUnit_det _).2 hw.isUnit).mul_right_cancel hp⟩
theorem exists_eq_aeval_of_commute_of_separable (hn : 0 < n) (h : A.charpoly.Separable) {x : Matrix (Fin n) (Fin n) k} (hx : x * A = A * x) :
    ∃ p : k[X], x = aeval A p := by
  obtain ⟨w, hw⟩ := ex_cyc hn h
  exact poly_of_cyc hn hw hx
theorem dvd_of_nil (h : A.charpoly.Separable) {p : k[X]} {m : ℕ} (hm : m ≠ 0) (e : aeval A p ^ m = 0) :
    A.charpoly ∣ p := by
  have h1 : minpoly k A ∣ p ^ m := minpoly.dvd _ _ (by simpa using e)
  rw [minpoly_eq h] at h1
  exact (h.squarefree.dvd_pow_iff_dvd hm).1 h1
end fld
variable (K) in
def mK : Ideal (oK K) where
  carrier := {x | ‖(x : K)‖ < 1}
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max (a : K) b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.2) hx
theorem mem_maximalIdeal_iff_norm_lt_one₄ {x : oK K} : x ∈ mK K ↔ ‖(x : K)‖ < 1 := Iff.rfl
instance : (mK K).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => by simpa using mem_maximalIdeal_iff_norm_lt_one₄.1 h, fun J x hJ hx hxJ => ?_⟩
  have h1 : ‖(x : K)‖ = 1 := le_antisymm x.2 (not_lt.1 hx)
  have h0 : (x : K) ≠ 0 := fun e => by simp [e] at h1
  have h2 : (x : K)⁻¹ ∈ oK K := by simp [mem_integralSubring_iff_norm_le_one, h1]
  have : (1 : oK K) = ⟨_, h2⟩ * x := Subtype.ext (by simp [h0])
  rw [this]; exact J.mul_mem_left _ hxJ
variable (K) in
abbrev kK : Type := oK K ⧸ mK K
instance : Field (kK K) := Ideal.Quotient.field _
variable (K) in
def pr : oK K →+* kK K := Ideal.Quotient.mk _
theorem residue_eq_zero_iff_norm_lt_one₆ {x : oK K} : pr K x = 0 ↔ ‖(x : K)‖ < 1 := Ideal.Quotient.eq_zero_iff_mem
theorem residueMap_surjective₃ : Function.Surjective (pr K) := Ideal.Quotient.mk_surjective
variable (K) in
abbrev vl : oK K →+* K := (oK K).subtype
theorem map_aeval' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    (aeval M p).map f = aeval (M.map f) (p.map f) := by
  have := Polynomial.map_aeval_eq_aeval_map (ψ := f.mapMatrix (m := Fin n)) (φ := f) (by
    ext a i j; simp [Matrix.algebraMap_matrix_apply]; split_ifs <;> simp) p M
  simpa using this
theorem sep_map {S : Type} [Field S] (f : oK K →+* S) {P : (oK K)[X]} (hn : 0 < n) (hd : P.natDegree = n)
    (h0 : f (P.resultant (derivative P) n (n - 1)) ≠ 0) : (P.map f).Separable := by
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P) (m := n) (n := n - 1) hd.le
    (by rw [← hd]; exact natDegree_derivative_le P) (Or.inl hn.ne')
  have e' := congrArg (Polynomial.map f) e
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C] at e'
  rw [← derivative_map] at e'
  refine ⟨C (f (P.resultant (derivative P) n (n - 1)))⁻¹ * p.map f,
    C (f (P.resultant (derivative P) n (n - 1)))⁻¹ * q.map f, ?_⟩
  calc _ = C (f (P.resultant (derivative P) n (n - 1)))⁻¹ * (P.map f * p.map f +
        derivative (P.map f) * q.map f) := by ring
    _ = 1 := by rw [e', ← C_mul, inv_mul_cancel₀ h0, C_1]
theorem map_pow' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    (M ^ m).map f = (M.map f) ^ m := map_pow (f.mapMatrix (m := Fin n)) M m
end UnitaryTraceFormula.UltrametricIntegralMatrices
end
end
section
open Matrix Polynomial SimpleTraceFormula.SupercuspidalOrbitalVanishing
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.UltrametricIntegralMatrices
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
theorem cyc_lift (X : Matrix (Fin n) (Fin n) (oK K)) (hn : 0 < n) (hs : (X.map (pr K)).charpoly.Separable) :
    ∃ w : Fin n → oK K, ‖(cm (X.map (vl K)) (fun i => vl K (w i))).det‖ = 1 ∧
      ∀ a i, ‖cm (X.map (vl K)) (fun i => vl K (w i)) a i‖ ≤ 1 := by
  obtain ⟨wb, hw⟩ := ex_cyc hn hs
  choose w hwp using fun i => residueMap_surjective₃ (K := K) (wb i)
  let D : Matrix (Fin n) (Fin n) (oK K) := of fun a i => (X ^ (i : ℕ) *ᵥ w) a
  have key : ∀ {S : Type} [Field S] (f : oK K →+* S), D.map f = cm (X.map f) (fun i => f (w i)) := by
    intro S _ f
    ext a i
    simp only [D, cm, map_apply, of_apply]
    rw [RingHom.map_mulVec, map_pow']
    rfl
  have e1 : pr K D.det = (cm (X.map (pr K)) wb).det := by
    have h1 := key (pr K)
    simp only [hwp] at h1
    rw [show cm (X.map (pr K)) wb = D.map (pr K) from h1.symm]; exact RingHom.map_det _ _
  have e2 : vl K D.det = (cm (X.map (vl K)) (fun i => vl K (w i))).det := by
    rw [← key]; exact RingHom.map_det _ _
  refine ⟨w, ?_, fun a i => ?_⟩
  · rw [← e2]
    refine le_antisymm D.det.2 (not_lt.1 fun h => hw ?_)
    rw [← e1]; exact residue_eq_zero_iff_norm_lt_one₆.2 h
  · rw [← key]; exact (D a i).2
theorem int_entries (X : Matrix (Fin n) (Fin n) (oK K)) (hn : 0 < n) (hs : (X.map (pr K)).charpoly.Separable)
    {t : Matrix (Fin n) (Fin n) K} (hc : t * X.map (vl K) = X.map (vl K) * t) (hi : ∀ i, ‖t.charpoly.coeff i‖ ≤ 1) :
    ∀ i j, ‖t i j‖ ≤ 1 := by
  obtain ⟨w, hw, -⟩ := cyc_lift X hn hs
  have hw0 : (cm (X.map (vl K)) (fun i => vl K (w i))).det ≠ 0 := fun e => by rw [e] at hw; simp at hw
  obtain ⟨p0, hp0⟩ := poly_of_cyc hn hw0 hc
  have hχ := (X.map (vl K)).charpoly_monic
  have hdχ : (X.map (vl K)).charpoly.natDegree = n := by simpa using (X.map (vl K)).charpoly_natDegree_eq_dim
  obtain ⟨p, hp, hdeg⟩ : ∃ p : K[X], t = aeval (X.map (vl K)) p ∧ p.natDegree < n := by
    refine ⟨p0 %ₘ (X.map (vl K)).charpoly, ?_, ?_⟩
    · rw [hp0]
      conv_lhs => rw [← modByMonic_add_div p0 (X.map (vl K)).charpoly]
      simp [Matrix.aeval_self_charpoly]
    · have := natDegree_modByMonic_lt p0 hχ (fun e => by rw [e] at hdχ; simp at hdχ; omega)
      omega
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range n) (fun i => ‖p.coeff i‖) ⟨0, by simpa using hn⟩
  have hmax' : ∀ i, ‖p.coeff i‖ ≤ ‖p.coeff i0‖ := fun i => by
    by_cases h : i < n
    · exact hmax i (Finset.mem_range.2 h)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  by_cases hc1 : ‖p.coeff i0‖ ≤ 1
  · have hl : p ∈ lifts (vl K) := (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, (hmax' i).trans hc1⟩, rfl⟩
    obtain ⟨Q, hQ⟩ := hl
    intro i j
    have : t = (aeval X Q).map (vl K) := by rw [hp, map_aeval']; congr 1; exact hQ.symm
    rw [this]; exact ((aeval X Q) i j).2
  exfalso
  push Not at hc1
  set c := p.coeff i0 with hcdef
  have hc0 : c ≠ 0 := fun e => by simp [e] at hc1; linarith
  set r := c⁻¹ with hr
  have hr1 : ‖r‖ < 1 := by rw [hr, norm_inv]; exact inv_lt_one_of_one_lt₀ hc1
  have hl : C r * p ∈ lifts (vl K) := (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, show ‖(C r * p).coeff i‖ ≤ 1 by
    rw [coeff_C_mul, norm_mul, hr, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax' i) (norm_nonneg _)⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := hl
  have hQd : Q.natDegree < n := by
    have h1 : (Q.map (vl K)).natDegree = Q.natDegree := natDegree_map_eq_of_injective Subtype.val_injective Q
    have h2 : (C r * p).natDegree ≤ p.natDegree := natDegree_C_mul_le _ _
    rw [show Q.map (vl K) = C r * p from hQ] at h1
    omega
  have hS : (aeval X Q).map (vl K) = r • t := by
    rw [map_aeval', show Q.map (vl K) = C r * p from hQ, hp]; simp [Algebra.smul_def]
  have hSp : ∀ m, (r • t) ^ m = ((aeval X Q) ^ m).map (vl K) := fun m => by rw [map_pow', hS]
  have ch : t ^ n + ∑ i ∈ Finset.range n, t.charpoly.coeff i • t ^ i = 0 := by
    have h1 := t.aeval_self_charpoly
    have hd : t.charpoly.natDegree = n := by simpa using t.charpoly_natDegree_eq_dim
    have c1 : t.charpoly.coeff n = 1 := by
      have := t.charpoly_monic.coeff_natDegree
      rwa [hd] at this
    rw [aeval_eq_sum_range, hd, Finset.sum_range_succ, c1, one_smul, add_comm] at h1
    exact h1
  have ch2 : (r • t) ^ n = - ∑ i ∈ Finset.range n, (t.charpoly.coeff i * r ^ (n - i)) • (r • t) ^ i := by
    have h1 := congrArg (fun M => r ^ n • M) ch
    simp only [smul_add, smul_zero, Finset.smul_sum] at h1
    rw [← _root_.smul_pow] at h1
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h1)
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := (Finset.mem_range.1 hi).le
    rw [_root_.smul_pow, smul_smul, smul_smul]
    congr 1
    have e : r ^ n = r ^ (n - i) * r ^ i := by rw [← pow_add]; congr 1; omega
    rw [e]; ring
  have hnil : (aeval (X.map (pr K)) (Q.map (pr K))) ^ n = 0 := by
    rw [← map_aeval', ← map_pow']
    ext a b
    refine residue_eq_zero_iff_norm_lt_one₆.2 ?_
    have e : (((aeval X Q) ^ n) a b : K) = ((r • t) ^ n) a b := by rw [hSp]; rfl
    rw [e, ch2, Matrix.neg_apply, norm_neg, Matrix.sum_apply]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (C := ‖r‖) (norm_nonneg _)
      fun i hi' => ?_) hr1
    have hin : i < n := Finset.mem_range.1 hi'
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, hSp]
    have h3 : ‖(((aeval X Q) ^ i).map (vl K)) a b‖ ≤ 1 := (((aeval X Q) ^ i) a b).2
    have h4 : ‖r‖ ^ (n - i) ≤ ‖r‖ := by
      calc _ ≤ ‖r‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hr1.le (by omega)
        _ = _ := pow_one _
    calc _ ≤ (1 * ‖r‖) * 1 := mul_le_mul (mul_le_mul (hi i) h4 (by positivity) zero_le_one) h3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hdv := dvd_of_nil hs hn.ne' hnil
  have hz : Q.map (pr K) = 0 := eq_zero_of_dvd_of_natDegree_lt hdv (by
    have h1 : (X.map (pr K)).charpoly.natDegree = n := by simpa using (X.map (pr K)).charpoly_natDegree_eq_dim
    have h2 := natDegree_map_le (f := pr K) (p := Q)
    omega)
  have h5 : pr K (Q.coeff i0) = 0 := by rw [← coeff_map, hz]; simp
  have h6 := residue_eq_zero_iff_norm_lt_one₆.1 h5
  have h7 : ((Q.coeff i0 : oK K) : K) = r * c := by
    have := congrArg (fun f => coeff f i0) hQ
    simpa [coeff_map, coeff_C_mul] using this
  rw [h7, hr, inv_mul_cancel₀ hc0] at h6
  simp at h6
end UnitaryTraceFormula.UltrametricIntegralMatrices
end
end
section
open Matrix Polynomial SimpleTraceFormula.SupercuspidalOrbitalVanishing
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.UltrametricIntegralMatrices
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
def sn (M : Matrix (Fin n) (Fin n) (Fv F v)) : ℝ := @norm (Fin n → Fin n → Fv F v) _ M
theorem supNorm_le_iff₃ {M : Matrix (Fin n) (Fin n) (Fv F v)} {R : ℝ} (hR : 0 ≤ R) : sn M ≤ R ↔ ∀ i j, ‖M i j‖ ≤ R := by
  have h := pi_norm_le_iff_of_nonneg (x := (show Fin n → Fin n → Fv F v from M)) hR
  exact h.trans (forall_congr' fun i => pi_norm_le_iff_of_nonneg hR)
theorem supNorm_nonneg₂ (M : Matrix (Fin n) (Fin n) (Fv F v)) : 0 ≤ sn M := norm_nonneg _
theorem norm_entry_le_supNorm₂ (M : Matrix (Fin n) (Fin n) (Fv F v)) (i j) : ‖M i j‖ ≤ sn M := (supNorm_le_iff₃ (supNorm_nonneg₂ M)).1 le_rfl i j
theorem supNorm_mul_le₂ (A B : Matrix (Fin n) (Fin n) (Fv F v)) : sn (A * B) ≤ sn A * sn B :=
  (supNorm_le_iff₃ (mul_nonneg (supNorm_nonneg₂ _) (supNorm_nonneg₂ _))).2
    (SymplecticTransfer.norm_mul_entry_le_nonarchimedean (supNorm_nonneg₂ _) (supNorm_nonneg₂ _) (norm_entry_le_supNorm₂ A) (norm_entry_le_supNorm₂ B))
theorem supNorm_smul₂ (c : Fv F v) (M : Matrix (Fin n) (Fin n) (Fv F v)) : sn (c • M) = ‖c‖ * sn M :=
  norm_smul (α := Fv F v) (β := Fin n → Fin n → Fv F v) c M
theorem supNorm_one_le₂ : sn (1 : Matrix (Fin n) (Fin n) (Fv F v)) ≤ 1 := (supNorm_le_iff₃ zero_le_one).2 fun i j => by
  by_cases h : i = j <;> simp [h, Matrix.one_apply]
theorem supNorm_pow_le (M : Matrix (Fin n) (Fin n) (Fv F v)) (i : ℕ) : sn (M ^ i) ≤ sn M ^ i := by
  induction i with
  | zero => simpa using supNorm_one_le₂
  | succ i ih =>
    rw [pow_succ, pow_succ]
    exact (supNorm_mul_le₂ _ _).trans (mul_le_mul_of_nonneg_right ih (supNorm_nonneg₂ _))
theorem continuous_supNorm_pow (i : ℕ) : Continuous fun M : Matrix (Fin n) (Fin n) (Fv F v) => sn (M ^ i) :=
  (continuous_norm (E := Fin n → Fin n → Fv F v)).comp (continuous_pow (M := Matrix (Fin n) (Fin n) (Fv F v)) i)
theorem isCompact_setOf_sn_le (R : ℝ) : IsCompact {M : Matrix (Fin n) (Fin n) (Fv F v) | sn M ≤ R} := by
  have h := isCompact_closedBall (0 : Fin n → Fin n → Fv F v) R
  simp only [Metric.closedBall, dist_zero_right] at h
  exact h
def TS (γ : GLv (Fin n) v) : Set (GLv (Fin n) v) :=
  {t | Commute t γ ∧ (∀ k, ‖t.val.charpoly.coeff k‖ ≤ 1) ∧ ‖t.val.det‖ = 1}
variable {γ : GLv (Fin n) v}
theorem comm_val {t : GLv (Fin n) v} (h : Commute t γ) : t.val * γ.val = γ.val * t.val := congrArg Units.val h
theorem mul_comm_of_commute_of_separable_charpoly (hs : γ.val.charpoly.Separable) {a b : GLv (Fin n) v} (ha : Commute a γ) (hb : Commute b γ) :
    a.val * b.val = b.val * a.val := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  obtain ⟨p, hp⟩ := exists_eq_aeval_of_commute_of_separable hn hs (comm_val ha)
  obtain ⟨q, hq⟩ := exists_eq_aeval_of_commute_of_separable hn hs (comm_val hb)
  rw [hp, hq, ← map_mul, ← map_mul, mul_comm]
theorem one_mem_compactTorusSet : (1 : GLv (Fin n) v) ∈ TS γ :=
  ⟨Commute.one_left _, fun k => by
    exact coeff_of_integral (isIntegral_one (R := oK (Fv F v))) k, by simp⟩
theorem mul_mem_compactTorusSet (hs : γ.val.charpoly.Separable) {a b : GLv (Fin n) v} (ha : a ∈ TS γ) (hb : b ∈ TS γ) : a * b ∈ TS γ :=
  ⟨ha.1.mul_left hb.1, fun k => coeff_of_integral (integral_mul (mul_comm_of_commute_of_separable_charpoly hs ha.1 hb.1)
    (integral_of_coeff ha.2.1) (integral_of_coeff hb.2.1)) k, by simp [ha.2.2, hb.2.2]⟩
theorem inv_mem_compactTorusSet {a : GLv (Fin n) v} (ha : a ∈ TS γ) : a⁻¹ ∈ TS γ := by
  have e : (a⁻¹).val = a.val⁻¹ := Matrix.coe_units_inv a
  refine ⟨ha.1.inv_left, fun k => ?_, ?_⟩
  · rw [e]; exact coeff_inv ha.2.1 ha.2.2 k
  · rw [e, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, ha.2.2, inv_one]
theorem mem_compactTorus_iff_mem_compactTorusSet (hs : γ.val.charpoly.Separable) {t : GLv (Fin n) v} : t ∈ UnitaryTraceFormula.T0s γ ↔ t ∈ TS γ := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact one_mem_compactTorusSet
  | mul x y _ _ hx hy => exact mul_mem_compactTorusSet hs hx hy
  | inv x _ hx => exact inv_mem_compactTorusSet hx
theorem ex_delta (hn : 0 < n) (hs : γ.val.charpoly.Separable) : ∃ δ : ℝ, 0 < δ ∧
    ∀ a : Matrix (Fin n) (Fin n) (Fv F v), a * γ.val = γ.val * a → sn a = 1 → δ ≤ sn (a ^ n) := by
  let S : Set (Matrix (Fin n) (Fin n) (Fv F v)) := {a | a * γ.val = γ.val * a ∧ sn a = 1}
  have hS : IsCompact S := (isCompact_setOf_sn_le 1).of_isClosed_subset
    ((isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)).inter
      (isClosed_eq (by simpa using continuous_supNorm_pow (v := v) (n := n) 1) continuous_const)) fun a ha => ha.2.le
  have hpos : ∀ a ∈ S, 0 < sn (a ^ n) := fun a ha => by
    refine lt_of_le_of_ne (supNorm_nonneg₂ _) fun e => ?_
    have h0 : a ^ n = 0 := by
      have h1 := (supNorm_le_iff₃ le_rfl).1 e.ge
      exact Matrix.ext fun i j => norm_le_zero_iff.1 (h1 i j)
    obtain ⟨p, rfl⟩ := exists_eq_aeval_of_commute_of_separable hn hs ha.1
    obtain ⟨q, rfl⟩ := dvd_of_nil hs hn.ne' h0
    have h2 := ha.2
    simp [Matrix.aeval_self_charpoly] at h2
    have h3 : sn (0 : Matrix (Fin n) (Fin n) (Fv F v)) = 0 :=
      le_antisymm ((supNorm_le_iff₃ le_rfl).2 fun i j => by simp) (supNorm_nonneg₂ _)
    rw [h3] at h2; exact zero_ne_one h2
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun a h1 h2 => absurd (show a ∈ S from ⟨h1, h2⟩) (by simp [h])⟩
  · obtain ⟨a₀, h0, hmin⟩ := hS.exists_isMinOn h (continuous_supNorm_pow (v := v) (n := n) n).continuousOn
    exact ⟨_, hpos a₀ h0, fun a h1 h2 => hmin (show a ∈ S from ⟨h1, h2⟩)⟩
theorem exists_supNorm_le_of_mem_compactTorusSet (hs : γ.val.charpoly.Separable) : ∃ R : ℝ, ∀ t ∈ TS γ, sn t.val ≤ R := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun t _ => (supNorm_le_iff₃ le_rfl).2 fun i => i.elim0⟩
  obtain ⟨δ, hδ, hm⟩ := ex_delta hn hs
  refine ⟨max 1 δ⁻¹, fun t ht => ?_⟩
  haveI : Nonempty (Fin n × Fin n) := ⟨⟨⟨0, hn⟩, ⟨0, hn⟩⟩⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun q : Fin n × Fin n => ‖t.val q.1 q.2‖
  set c := t.val p.1 p.2 with hc
  have hle : sn t.val ≤ ‖c‖ := (supNorm_le_iff₃ (norm_nonneg _)).2 fun i j => hp (i, j)
  refine hle.trans ?_
  by_cases h1 : ‖c‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  push Not at h1
  refine le_max_of_le_right ?_
  have hc0 : c ≠ 0 := fun e => by simp [e] at h1; linarith
  have hsn : sn (c⁻¹ • t.val) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [supNorm_smul₂, norm_inv]; exact inv_mul_le_one_of_le₀ hle (norm_nonneg _)
    · have := norm_entry_le_supNorm₂ (c⁻¹ • t.val) p.1 p.2
      rw [Matrix.smul_apply, smul_eq_mul, ← hc, inv_mul_cancel₀ hc0, norm_one] at this
      exact this
  have hcm : (c⁻¹ • t.val) * γ.val = γ.val * (c⁻¹ • t.val) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, comm_val ht.1]
  have h2 := hm _ hcm hsn
  rw [_root_.smul_pow, supNorm_smul₂, norm_pow, norm_inv] at h2
  have ch : t.val ^ n = - ∑ i ∈ Finset.range n, t.val.charpoly.coeff i • t.val ^ i := by
    have h1 := t.val.aeval_self_charpoly
    have hd : t.val.charpoly.natDegree = n := by simpa using t.val.charpoly_natDegree_eq_dim
    have c1 : t.val.charpoly.coeff n = 1 := by
      have := t.val.charpoly_monic.coeff_natDegree
      rwa [hd] at this
    rw [aeval_eq_sum_range, hd, Finset.sum_range_succ, c1, one_smul] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have h3 : sn (t.val ^ n) ≤ ‖c‖ ^ (n - 1) := by
    refine (supNorm_le_iff₃ (by positivity)).2 fun a b => ?_
    rw [ch, Matrix.neg_apply, norm_neg, Matrix.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    have hin : i < n := Finset.mem_range.1 hi
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have h4 : ‖(t.val ^ i) a b‖ ≤ ‖c‖ ^ i :=
      (norm_entry_le_supNorm₂ _ a b).trans ((supNorm_pow_le _ i).trans (pow_le_pow_left₀ (supNorm_nonneg₂ _) hle i))
    calc _ ≤ 1 * ‖c‖ ^ i := mul_le_mul (ht.2.1 i) h4 (norm_nonneg _) zero_le_one
      _ ≤ ‖c‖ ^ (n - 1) := by rw [one_mul]; exact pow_le_pow_right₀ h1.le (by omega)
  have h5 : δ * ‖c‖ ≤ 1 := by
    have hcp : 0 < ‖c‖ := by linarith
    have e1 : ‖c‖ ^ n = ‖c‖ ^ (n - 1) * ‖c‖ := by rw [← pow_succ]; congr 1; omega
    have h6 : δ ≤ (‖c‖⁻¹) ^ n * ‖c‖ ^ (n - 1) := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have h7 : δ * ‖c‖ ^ n ≤ ‖c‖ ^ (n - 1) := by
      calc _ ≤ (‖c‖⁻¹) ^ n * ‖c‖ ^ (n - 1) * ‖c‖ ^ n := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = ‖c‖ ^ (n - 1) := by rw [inv_pow]; field_simp
    rw [e1, ← mul_assoc] at h7
    have h8 : 0 < ‖c‖ ^ (n - 1) := by positivity
    nlinarith
  calc ‖c‖ = δ⁻¹ * (δ * ‖c‖) := by field_simp
    _ ≤ δ⁻¹ * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = δ⁻¹ := mul_one _
end UnitaryTraceFormula.UltrametricIntegralMatrices
end
end
section
open Matrix Polynomial SimpleTraceFormula.SupercuspidalOrbitalVanishing Topology
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.UltrametricIntegralMatrices
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {γ : GLv (Fin n) v}
theorem isClosed_compactTorusSet : IsClosed (TS γ) := by
  have c0 : Continuous fun t : GLv (Fin n) v => t.val := Units.continuous_val
  have e : TS γ = {t | t * γ = γ * t} ∩ ((⋂ k, {t : GLv (Fin n) v | ‖t.val.charpoly.coeff k‖ ≤ 1}) ∩
      {t : GLv (Fin n) v | ‖t.val.det‖ = 1}) := Set.ext fun t => by
    simp [TS, Commute, SemiconjBy]
  rw [e]
  exact (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)).inter
    ((isClosed_iInter fun k => isClosed_le (continuous_norm.comp ((SimpleTraceFormula.ConjugationCharts.continuous_charpoly_coeff k).comp c0)) continuous_const).inter
      (isClosed_eq (continuous_norm.comp c0.matrix_det) continuous_const))
theorem isCompact_compactTorusSet (hs : γ.val.charpoly.Separable) : IsCompact (TS γ) := by
  obtain ⟨R, hR⟩ := exists_supNorm_le_of_mem_compactTorusSet hs
  have hB : IsCompact {g : GLv (Fin n) v | sn g.val ≤ R ∧ sn (g⁻¹).val ≤ R} :=
    SymplecticTransfer.gl_closedEmb.isCompact_preimage ((isCompact_setOf_sn_le R).prod (isCompact_setOf_sn_le R))
  exact hB.of_isClosed_subset isClosed_compactTorusSet fun t ht => ⟨hR t ht, hR _ (inv_mem_compactTorusSet ht)⟩
theorem t0s_eq (hs : γ.val.charpoly.Separable) : (UnitaryTraceFormula.T0s γ : Set (GLv (Fin n) v)) = TS γ :=
  Set.ext fun _ => mem_compactTorus_iff_mem_compactTorusSet hs
theorem idx_ne (hs : γ.val.charpoly.Separable) : (UnitaryTraceFormula.Kw v n).relIndex (UnitaryTraceFormula.T0s γ) ≠ 0 := by
  have hT : IsCompact (UnitaryTraceFormula.T0s γ : Set (GLv (Fin n) v)) := by rw [t0s_eq hs]; exact isCompact_compactTorusSet hs
  haveI : CompactSpace (UnitaryTraceFormula.T0s γ) := isCompact_iff_compactSpace.1 hT
  have ho : IsOpen (((UnitaryTraceFormula.Kw v n).subgroupOf (UnitaryTraceFormula.T0s γ) : Subgroup _) : Set (UnitaryTraceFormula.T0s γ)) :=
    SymplecticTransfer.integralGLSubgroup_open.preimage continuous_subtype_val
  haveI := Subgroup.quotient_finite_of_isOpen _ ho
  exact Subgroup.index_ne_zero_of_finite
theorem charpoly_eq_of_maximalCompact_conj {x y : GLv (Fin n) v} (h : (UnitaryTraceFormula.cjK v n).r x y) : y.val.charpoly = x.val.charpoly := by
  obtain ⟨k, -, rfl⟩ := h
  have := charpoly_conj_localGL k⁻¹ x
  simpa using this
theorem fin_cls (P : (Fv F v)[X]) (Q : Set (GLv (Fin n) v)) (hP : P.Separable) (hQ : IsCompact Q) :
    {c : Quotient (UnitaryTraceFormula.cjK v n) | c.out.val.charpoly = P ∧ ∃ x ∈ Q, ⟦x⟧ = c}.Finite := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (GLv (Fin 0) v) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
    exact Set.toFinite _
  rcases Set.eq_empty_or_nonempty {c : Quotient (UnitaryTraceFormula.cjK v n) | c.out.val.charpoly = P ∧ ∃ x ∈ Q, ⟦x⟧ = c} with h | ⟨c₀, hc₀, -⟩
  · rw [h]; exact Set.finite_empty
  set g := c₀.out with hg
  have hgs : g.val.charpoly.Separable := hc₀ ▸ hP
  obtain ⟨C, hC, hCm⟩ := isTwistedConjProperMod_of_separable_local hn hgs Q hQ
  have hU : ∀ y : GLv (Fin n) v, IsOpen {x : GLv (Fin n) v | y⁻¹ * x ∈ UnitaryTraceFormula.Kw v n} := fun y =>
    SymplecticTransfer.integralGLSubgroup_open.preimage (continuous_const.mul continuous_id)
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover _ hU fun x _ => Set.mem_iUnion.2 ⟨x, by simp [one_mem]⟩
  refine (s.finite_toSet.image fun y => (⟦y⁻¹ * g * y⟧ : Quotient (UnitaryTraceFormula.cjK v n))).subset ?_
  rintro c ⟨hc, x, hx, rfl⟩
  have hxc : x.val.charpoly = g.val.charpoly := by
    have h1 : (UnitaryTraceFormula.cjK v n).r (Quotient.out (⟦x⟧ : Quotient (UnitaryTraceFormula.cjK v n))) x := Quotient.exact (Quotient.out_eq _)
    rw [charpoly_eq_of_maximalCompact_conj h1, hc]; exact hc₀.symm ▸ rfl
  obtain ⟨a, ha⟩ := isConj_iff.1 (isConj hn hgs hxc)
  obtain ⟨t, q, hq, hyq⟩ := hCm a⁻¹ (show (id a⁻¹)⁻¹ * g * a⁻¹ ∈ Q by simpa [ha] using hx)
  obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (hs hq)
  obtain ⟨hys, hy⟩ := Set.mem_iUnion.1 hy
  refine ⟨y, hys, Quotient.sound ⟨(y⁻¹ * q)⁻¹, inv_mem hy, ?_⟩⟩
  have ht : (t : GLv (Fin n) v) * g = g * t := Subgroup.mem_centralizer_singleton_iff.1 t.2
  have e1 : x = q⁻¹ * g * q := by
    rw [← ha]
    have e2 : a = q⁻¹ * (t : GLv (Fin n) v)⁻¹ := by
      have := congrArg (·⁻¹) hyq
      simpa using this
    rw [e2]
    simp only [_root_.mul_inv_rev, inv_inv]
    calc _ = q⁻¹ * ((t : GLv (Fin n) v)⁻¹ * (g * t)) * q := by group
      _ = _ := by rw [← ht]; group
  rw [e1]; group
theorem Km_eq_principalCongruenceSubgroupGL (m : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v n m = SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m := by
  have e : {g | g ∈ UnitaryTraceFormula.Kw v n ∧ ∀ i j, ‖(g.val - 1) i j‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m} = (SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m : Set (GLv (Fin n) v)) :=
    Set.ext fun g => SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.symm
  rw [UnitaryTraceFormula.PrincipalCongruenceSubgroup₆, e, Subgroup.closure_eq]
theorem conjInvariant_unitFunction : UnitaryTraceFormula.IsCompactConjugationInvariant (UnitaryTraceFormula.one v n) := by
  have hc : IsClosed (UnitaryTraceFormula.Kw v n : Set (GLv (Fin n) v)) := Subgroup.isClosed_of_isOpen _ SymplecticTransfer.integralGLSubgroup_open
  refine ⟨⟨?_, HasCompactSupport.intro' SymplecticTransfer.integralGLSubgroup_compact hc fun x hx => if_neg hx⟩, fun k hk x => ?_⟩
  · refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
    by_cases hx : x ∈ UnitaryTraceFormula.Kw v n
    · exact ⟨_, SymplecticTransfer.integralGLSubgroup_open, hx, fun y hy => by
        have hy' : y ∈ UnitaryTraceFormula.Kw v n := hy
        simp only [UnitaryTraceFormula.one]; rw [if_pos hy', if_pos hx]⟩
    · exact ⟨_, hc.isOpen_compl, hx, fun y hy => by
        have hy' : y ∉ UnitaryTraceFormula.Kw v n := hy
        simp only [UnitaryTraceFormula.one]; rw [if_neg hy', if_neg hx]⟩
  · simp only [UnitaryTraceFormula.one, Subgroup.mul_mem_cancel_right _ (inv_mem hk), Subgroup.mul_mem_cancel_left _ hk]
theorem ex_level {f : GLv (Fin n) v → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) : ∃ m, SimpleTraceFormula.BiInv (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v n m) f := by
  have o : ∀ a : GLv (Fin n) v × GLv (Fin n) v → GLv (Fin n) v, Continuous a →
      IsOpen {p : GLv (Fin n) v × GLv (Fin n) v | f (a p) = f p.2} := fun a ha =>
    ((hf.1.comp_continuous ha).prodMk (hf.1.comp_continuous continuous_snd)) {q | q.1 = q.2}
  have : ∀ᶠ u in 𝓝 (1 : GLv (Fin n) v), ∀ x ∈ tsupport f, f (u * x) = f x ∧ f (x * u) = f x :=
    hf.2.isCompact.eventually_forall_of_forall_eventually fun x _ =>
      ((o (fun p => p.1 * p.2) (by fun_prop)).inter (o (fun p => p.2 * p.1) (by fun_prop))).mem_nhds (by simp)
  obtain ⟨m, h3⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL this
  refine ⟨m, fun k hk x => ?_⟩
  rw [Km_eq_principalCongruenceSubgroupGL] at hk
  by_cases hx : x ∈ tsupport f
  · exact h3 k hk x hx
  have z := @image_eq_zero_of_notMem_tsupport _ _ _ _ f
  constructor
  · by_cases h : k * x ∈ tsupport f
    · simpa using (h3 _ (inv_mem hk) _ h).1.symm
    · rw [z h, z hx]
  · by_cases h : x * k ∈ tsupport f
    · simpa using (h3 _ (inv_mem hk) _ h).2.symm
    · rw [z h, z hx]
end UnitaryTraceFormula.UltrametricIntegralMatrices
end
end
section
open Matrix Polynomial SimpleTraceFormula.SupercuspidalOrbitalVanishing Topology
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.UltrametricIntegralMatrices
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
def CompanionMatrix₄ (P : (Fv F v)[X]) : Matrix (Fin n) (Fin n) (Fv F v) := of fun j i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ P).coeff j
theorem charpoly_companion₃ {P : (Fv F v)[X]} (hm : P.Monic) (hd : P.natDegree = n) : (CompanionMatrix₄ (n := n) P).charpoly = P := by
  subst hd
  let pb := AdjoinRoot.powerBasis' hm
  have h1 := charpoly_leftMulMatrix pb
  have h2 : minpoly (Fv F v) pb.gen = P := by
    have := AdjoinRoot.minpoly_root hm.ne_zero
    rw [hm.leadingCoeff] at this
    have h4 : minpoly (Fv F v) (AdjoinRoot.root P) = P := by simpa using this
    exact h4
  rw [h2] at h1
  have h3 : Algebra.leftMulMatrix pb.basis pb.gen = CompanionMatrix₄ (n := P.natDegree) P := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, ← pow_succ']
    have e : pb.gen ^ ((j : ℕ) + 1) = AdjoinRoot.mk P (X ^ ((j : ℕ) + 1)) := by
      simp [pb, AdjoinRoot.powerBasis'_gen]
    rw [e]
    rfl
  rw [← h3]; exact h1
def lf (x : Matrix (Fin n) (Fin n) (Fv F v)) (h : ∀ i j, ‖x i j‖ ≤ 1) : Matrix (Fin n) (Fin n) (oK (Fv F v)) :=
  of fun i j => ⟨x i j, h i j⟩
theorem map_integralLift {x : Matrix (Fin n) (Fin n) (Fv F v)} (h : ∀ i j, ‖x i j‖ ≤ 1) : (lf x h).map (vl (Fv F v)) = x := rfl
structure IsIntegralSeparableLift (P : (Fv F v)[X]) (n : ℕ) (PO : (oK (Fv F v))[X]) : Prop where
  map : PO.map (vl (Fv F v)) = P
  monic : PO.Monic
  deg : PO.natDegree = n
  res : ‖vl (Fv F v) (PO.resultant (derivative PO) n (n - 1))‖ = 1
theorem ex_good {P : (Fv F v)[X]} (hm : P.Monic) (hd : P.natDegree = n) (hc : ∀ k, ‖P.coeff k‖ ≤ 1)
    (hr : ‖P.resultant (derivative P) n (n - 1)‖ = 1) : ∃ PO, IsIntegralSeparableLift P n PO := by
  have hl : P ∈ Polynomial.lifts (vl (Fv F v)) := (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨Q, e, d, hQ⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨Q, e, hQ, d.trans hd, ?_⟩
  rw [← resultant_map_map, ← derivative_map, e]; exact hr
variable {P : (Fv F v)[X]} {PO : (oK (Fv F v))[X]}
theorem IsIntegralSeparableLift.sep (h : IsIntegralSeparableLift P n PO) (hn : 0 < n) : (PO.map (pr (Fv F v))).Separable :=
  sep_map _ hn h.deg fun e => by
    have := residue_eq_zero_iff_norm_lt_one₆.1 e
    rw [show ‖((PO.resultant (derivative PO) n (n - 1) : oK (Fv F v)) : Fv F v)‖ = 1 from h.res] at this
    exact lt_irrefl _ this
theorem IsIntegralSeparableLift.separable_of_isIntegralSeparableLift (h : IsIntegralSeparableLift P n PO) (hn : 0 < n) : P.Separable := by
  rw [← h.map]
  exact sep_map _ hn h.deg fun e => by
    have := h.res
    rw [e] at this; simp at this
theorem IsIntegralSeparableLift.cp (h : IsIntegralSeparableLift P n PO) {X₀ : Matrix (Fin n) (Fin n) (oK (Fv F v))} (e : (X₀.map (vl (Fv F v))).charpoly = P) :
    (X₀.map (pr (Fv F v))).charpoly = PO.map (pr (Fv F v)) := by
  have : X₀.charpoly = PO := by
    refine Polynomial.map_injective (vl (Fv F v)) Subtype.val_injective ?_
    rw [← Matrix.charpoly_map, e, h.map]
  rw [Matrix.charpoly_map, this]
theorem norm_companion_entry_le (h : IsIntegralSeparableLift P n PO) : ∀ i j, ‖(CompanionMatrix₄ (n := n) P) i j‖ ≤ 1 := fun i j => by
  have e : ((X ^ ((j : ℕ) + 1) %ₘ PO).map (vl (Fv F v))) = X ^ ((j : ℕ) + 1) %ₘ P := by
    rw [Polynomial.map_modByMonic _ h.monic, h.map]; simp
  simp only [CompanionMatrix₄, of_apply]
  rw [← e, coeff_map]
  exact ((X ^ ((j : ℕ) + 1) %ₘ PO).coeff i).2
theorem to_comp (h : IsIntegralSeparableLift P n PO) (hn : 0 < n) {x : GLv (Fin n) v} (hx : x ∈ UnitaryTraceFormula.Kw v n) (hP : x.val.charpoly = P) :
    ∃ u ∈ UnitaryTraceFormula.Kw v n, (u⁻¹ * x * u).val = CompanionMatrix₄ P := by
  have hi : ∀ i j, ‖x.val i j‖ ≤ 1 := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hx).1
  have hs : ((lf x.val hi).map (pr (Fv F v))).charpoly.Separable := by
    rw [h.cp (by rw [map_integralLift, hP])]; exact h.sep hn
  obtain ⟨w, hw, hwi⟩ := cyc_lift _ hn hs
  rw [map_integralLift] at hw hwi
  have hw0 : (cm x.val fun i => vl _ (w i)).det ≠ 0 := fun e => by rw [e] at hw; simp at hw
  refine ⟨un _ hw0, SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => by rw [unitOfDetNeZero_val_local]; exact hwi i j, by rw [unitOfDetNeZero_val_local]; exact hw⟩, ?_⟩
  have e := mul_cm_comp (A := x.val) (w := fun i => vl _ (w i)) hn
  rw [hP] at e
  have e2 : x.val * (un _ hw0).val = (un _ hw0).val * CompanionMatrix₄ P := by rw [unitOfDetNeZero_val_local]; exact e
  rw [Units.val_mul, Units.val_mul, mul_assoc, e2, ← mul_assoc, ← Units.val_mul]
  simp
theorem torus_le (h : IsIntegralSeparableLift P n PO) (hn : 0 < n) {γ : GLv (Fin n) v} (hx : γ ∈ UnitaryTraceFormula.Kw v n) (hP : γ.val.charpoly = P) :
    UnitaryTraceFormula.T0s γ ≤ UnitaryTraceFormula.Kw v n := fun t ht => by
  have hsP : γ.val.charpoly.Separable := hP ▸ h.separable_of_isIntegralSeparableLift hn
  have ht' := (mem_compactTorus_iff_mem_compactTorusSet hsP).1 ht
  have hi : ∀ i j, ‖γ.val i j‖ ≤ 1 := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hx).1
  have hs : ((lf γ.val hi).map (pr (Fv F v))).charpoly.Separable := by
    rw [h.cp (by rw [map_integralLift, hP])]; exact h.sep hn
  exact SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨int_entries _ hn hs (by rw [map_integralLift]; exact comm_val ht'.1) ht'.2.1, ht'.2.2⟩
theorem good_red (P : (Fv F v)[X]) (hm : P.Monic) (hd : P.natDegree = n) (hc : ∀ k, ‖P.coeff k‖ ≤ 1)
    (h0 : ‖P.coeff 0‖ = 1) (hr : ‖P.resultant (derivative P) n (n - 1)‖ = 1) :
    ∃ c : Quotient (UnitaryTraceFormula.cjK v n), c.out ∈ UnitaryTraceFormula.Kw v n ∧ c.out.val.charpoly = P ∧
      (UnitaryTraceFormula.Kw v n).relIndex (UnitaryTraceFormula.T0s c.out) = 1 ∧ ∀ x ∈ UnitaryTraceFormula.Kw v n, x.val.charpoly = P → ⟦x⟧ = c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (GLv (Fin 0) v) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
    have hP : P = 1 := eq_one_of_monic_natDegree_zero hm hd
    refine ⟨⟦1⟧, by rw [Subsingleton.elim (Quotient.out _) 1]; exact one_mem _, ?_, ?_, fun x _ _ => ?_⟩
    · rw [hP]; exact Matrix.det_isEmpty
    · exact Subgroup.relIndex_eq_one.2 fun t _ => by rw [Subsingleton.elim t 1]; exact one_mem _
    · rw [Subsingleton.elim x 1]
  obtain ⟨PO, h⟩ := ex_good hm hd hc hr
  have hCd : (CompanionMatrix₄ (n := n) P).det ≠ 0 := fun e => by
    have := Matrix.det_eq_sign_charpoly_coeff (CompanionMatrix₄ (n := n) P)
    rw [charpoly_companion₃ hm hd, e] at this
    have h1 : P.coeff 0 = 0 := by simpa using this.symm
    rw [h1] at h0; simp at h0
  have hCn : ‖(CompanionMatrix₄ (n := n) P).det‖ = 1 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, charpoly_companion₃ hm hd, norm_mul, h0]; simp
  let x₀ : GLv (Fin n) v := un _ hCd
  have hx₀ : x₀ ∈ UnitaryTraceFormula.Kw v n := SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => by simp only [x₀, unitOfDetNeZero_val_local]; exact norm_companion_entry_le h i j,
    by simp only [x₀, unitOfDetNeZero_val_local]; exact hCn⟩
  have hc₀ : x₀.val.charpoly = P := by simp only [x₀, unitOfDetNeZero_val_local]; exact charpoly_companion₃ hm hd
  have hr₀ : (UnitaryTraceFormula.cjK v n).r x₀ (Quotient.out (⟦x₀⟧ : Quotient (UnitaryTraceFormula.cjK v n))) :=
    Quotient.exact (Quotient.out_eq _).symm
  have hout : Quotient.out (⟦x₀⟧ : Quotient (UnitaryTraceFormula.cjK v n)) ∈ UnitaryTraceFormula.Kw v n := by
    obtain ⟨k, hk, e⟩ := hr₀
    rw [e]; exact mul_mem (mul_mem hk hx₀) (inv_mem hk)
  have hcp := (charpoly_eq_of_maximalCompact_conj hr₀).trans hc₀
  refine ⟨⟦x₀⟧, hout, hcp, Subgroup.relIndex_eq_one.2 (torus_le h hn hout hcp), fun x hx hxP => ?_⟩
  obtain ⟨u, hu, eu⟩ := to_comp h hn hx hxP
  obtain ⟨u₀, hu₀, eu₀⟩ := to_comp h hn hx₀ hc₀
  have e : u⁻¹ * x * u = u₀⁻¹ * x₀ * u₀ := Units.ext (eu.trans eu₀.symm)
  refine Quotient.sound ⟨u₀ * u⁻¹, mul_mem hu₀ (inv_mem hu), ?_⟩
  have : x₀ = u₀ * (u⁻¹ * x * u) * u₀⁻¹ := by rw [e]; group
  rw [this]; group
end UnitaryTraceFormula.UltrametricIntegralMatrices
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (IsIntegralMatrix₃)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.UltrametricIntegralMatrices
section gen
variable {k : Type} [Field k] {a b : ℕ}
def bm (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n : Matrix (Fin a) (Fin b) k) :
    Matrix (Fin (a + b)) (Fin (a + b)) k := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x n 0 y)
theorem blockTriangular_mul_blockTriangular (x x' : Matrix (Fin a) (Fin a) k) (y y' : Matrix (Fin b) (Fin b) k) (n n' : Matrix (Fin a) (Fin b) k) :
    bm x y n * bm x' y' n' = bm (x * x') (y * y') (x * n' + n * y') := by
  simp [bm, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
theorem blockTriangular_one_one_zero : bm (1 : Matrix (Fin a) (Fin a) k) (1 : Matrix (Fin b) (Fin b) k) 0 = 1 := by
  simp [bm, Matrix.reindex_apply, Matrix.fromBlocks_one]
theorem det_blockTriangular_eq_mul₃ (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n) : (bm x y n).det = x.det * y.det := by
  rw [bm, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
theorem charpoly_blockTriangular_eq_mul₂ (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n) :
    (bm x y n).charpoly = x.charpoly * y.charpoly := by
  rw [bm, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]
theorem blockTriangular_castAdd_castAdd₄ (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n) (i j) :
    bm x y n (Fin.castAdd b i) (Fin.castAdd b j) = x i j := by simp [bm, Matrix.reindex_apply]
theorem blockTriangular_castAdd_natAdd₂ (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n) (i j) :
    bm x y n (Fin.castAdd b i) (Fin.natAdd a j) = n i j := by simp [bm, Matrix.reindex_apply]
theorem blockTriangular_natAdd_castAdd₃ (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n) (i j) :
    bm x y n (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by simp [bm, Matrix.reindex_apply]
theorem blockTriangular_natAdd_natAdd₄ (x : Matrix (Fin a) (Fin a) k) (y : Matrix (Fin b) (Fin b) k) (n) (i j) :
    bm x y n (Fin.natAdd a i) (Fin.natAdd a j) = y i j := by simp [bm, Matrix.reindex_apply]
def gB (x : GL (Fin a) k) (y : GL (Fin b) k) (n : Matrix (Fin a) (Fin b) k) : GL (Fin (a + b)) k :=
  ⟨bm x.val y.val n, bm (x⁻¹).val (y⁻¹).val (-((x⁻¹).val * n * (y⁻¹).val)), by
    have h : x.val * ((x⁻¹).val * n * (y⁻¹).val) = n * (y⁻¹).val := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc x.val, Units.mul_inv, Matrix.one_mul]
    rw [blockTriangular_mul_blockTriangular, Units.mul_inv, Units.mul_inv, Matrix.mul_neg, h, neg_add_cancel, blockTriangular_one_one_zero], by
    have h : (x⁻¹).val * n * (y⁻¹).val * y.val = (x⁻¹).val * n := by
      rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [blockTriangular_mul_blockTriangular, Units.inv_mul, Units.inv_mul, Matrix.neg_mul, h, add_neg_cancel, blockTriangular_one_one_zero]⟩
theorem val_blockTriangularGL₂ (x : GL (Fin a) k) (y : GL (Fin b) k) (n) : (gB x y n).val = bm x.val y.val n := rfl
theorem blockTriangularGL_inv₂ (x : GL (Fin a) k) (y : GL (Fin b) k) (n) :
    (gB x y n)⁻¹ = gB x⁻¹ y⁻¹ (-((x⁻¹).val * n * (y⁻¹).val)) :=
  Units.ext rfl
theorem blockTriangularGL_mul₂ (x x' : GL (Fin a) k) (y y' : GL (Fin b) k) (n n') :
    gB x y n * gB x' y' n' = gB (x * x') (y * y') (x.val * n' + n * y'.val) :=
  Units.ext (by rw [Units.val_mul, val_blockTriangularGL₂, val_blockTriangularGL₂, val_blockTriangularGL₂, blockTriangular_mul_blockTriangular]; rfl)
theorem blockTriangularGL_one₂ : gB (1 : GL (Fin a) k) (1 : GL (Fin b) k) 0 = 1 := Units.ext blockTriangular_one_one_zero
end gen
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
theorem blk_eq (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n : Fin a → Fin b → Fv E w) :
    UnitaryTraceFormula.blk x y n = gB x y (Matrix.of n) := by
  have := Classical.epsilon_spec (p := fun g : GLv (Fin (a + b)) w => g.val = Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks x.val (Matrix.of n) 0 y.val)) ⟨gB x y (Matrix.of n), rfl⟩
  exact Units.ext this
theorem integralMatrix_blockTriangular_iff {x : Matrix (Fin a) (Fin a) (Fv E w)} {y : Matrix (Fin b) (Fin b) (Fv E w)} {n : Matrix (Fin a) (Fin b) (Fv E w)} :
    IsIntegralMatrix₃ w (bm x y n) ↔ IsIntegralMatrix₃ w x ∧ IsIntegralMatrix₃ w y ∧ IsIntegralMatrix₃ w n := by
  constructor
  · intro h
    exact ⟨fun i j => by simpa [blockTriangular_castAdd_castAdd₄] using h (Fin.castAdd b i) (Fin.castAdd b j),
      fun i j => by simpa [blockTriangular_natAdd_natAdd₄] using h (Fin.natAdd a i) (Fin.natAdd a j),
      fun i j => by simpa [blockTriangular_castAdd_natAdd₂] using h (Fin.castAdd b i) (Fin.natAdd a j)⟩
  · rintro ⟨h1, h2, h3⟩ i j
    induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => simpa [blockTriangular_castAdd_castAdd₄] using h1 i j
      | right j => simpa [blockTriangular_castAdd_natAdd₂] using h3 i j
    | right i => induction j using Fin.addCases with
      | left j => simp [blockTriangular_natAdd_castAdd₃]
      | right j => simpa [blockTriangular_natAdd_natAdd₄] using h2 i j
theorem integralMatrix_mul₆ {p q r : ℕ} {A : Matrix (Fin p) (Fin q) (Fv E w)} {B : Matrix (Fin q) (Fin r) (Fv E w)}
    (hA : IsIntegralMatrix₃ w A) (hB : IsIntegralMatrix₃ w B) : IsIntegralMatrix₃ w (A * B) := fun i j => by
  simpa using SymplecticTransfer.norm_mul_entry_le_nonarchimedean zero_le_one zero_le_one hA hB i j
theorem blockTriangularGL_mem_maximalCompact_iff₂ {x : GLv (Fin a) w} {y : GLv (Fin b) w} {n : Matrix (Fin a) (Fin b) (Fv E w)} :
    gB x y n ∈ UnitaryTraceFormula.Kw w (a + b) ↔ x ∈ UnitaryTraceFormula.Kw w a ∧ y ∈ UnitaryTraceFormula.Kw w b ∧ IsIntegralMatrix₃ w n := by
  simp only [UnitaryTraceFormula.Kw, SymplecticTransfer.mem_integralGLSubgroup, blockTriangularGL_inv₂, val_blockTriangularGL₂, integralMatrix_blockTriangular_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, -⟩
    exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩
  · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩
    refine ⟨⟨h1, h2, h3⟩, h4, h5, fun i j => ?_⟩
    rw [Matrix.neg_apply, norm_neg]
    exact integralMatrix_mul₆ (integralMatrix_mul₆ h4 h3) h5 i j
abbrev LocalMatrixSpace₂ (w : Pl E) (a b : ℕ) : Type := Fin a → Fin b → Fv E w
instance (priority := high) mVV : MeasurableSpace (LocalMatrixSpace₂ w a b) := borel _
instance bVV : BorelSpace (LocalMatrixSpace₂ w a b) := ⟨rfl⟩
def nu (w : Pl E) (a b : ℕ) : Measure (LocalMatrixSpace₂ w a b) := SymplecticTransfer.normalizedAddHaar _ {n | ‖n‖ ≤ 1}
theorem nu_spec : (nu w a b).IsAddHaarMeasure ∧ nu w a b {n | ‖n‖ ≤ 1} = 1 :=
  SymplecticTransfer.normalizedAddHaar_spec (K := Metric.closedBall 0 1) (isCompact_closedBall _ _) (fun n hn => by simpa using hn)
    ⟨0, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Metric.ball_mem_nhds _ one_pos) fun n hn => by
      simpa using (mem_ball_zero_iff.1 hn).le)⟩
instance : (nu w a b).IsAddHaarMeasure := nu_spec.1
theorem flat_eq (f : GLv (Fin (a + b)) w → ℂ) (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    UnitaryTraceFormula.flat f x y = ∫ n, f (gB x y (Matrix.of n)) ∂nu w a b := by
  simp only [UnitaryTraceFormula.flat, blk_eq]; rfl
theorem continuous_blockTriangular {X : Type} [TopologicalSpace X] {x : X → Matrix (Fin a) (Fin a) (Fv E w)}
    {y : X → Matrix (Fin b) (Fin b) (Fv E w)} {n : X → Matrix (Fin a) (Fin b) (Fv E w)} (hx : Continuous x)
    (hy : Continuous y) (hn : Continuous n) : Continuous fun t => bm (x t) (y t) (n t) := by
  simp only [bm, Matrix.reindex_apply]
  exact (hx.matrix_fromBlocks hn continuous_const hy).matrix_submatrix _ _
theorem continuous_gB {X : Type} [TopologicalSpace X] {x : X → GLv (Fin a) w} {y : X → GLv (Fin b) w}
    {n : X → Matrix (Fin a) (Fin b) (Fv E w)} (hx : Continuous x) (hy : Continuous y) (hn : Continuous n) :
    Continuous fun t => gB (x t) (y t) (n t) := by
  have cx := Units.continuous_val.comp hx
  have cy := Units.continuous_val.comp hy
  have cx' := Units.continuous_val.comp hx.inv
  have cy' := Units.continuous_val.comp hy.inv
  refine Units.continuous_iff.2 ⟨continuous_blockTriangular cx cy hn, ?_⟩
  exact continuous_blockTriangular cx' cy' ((cx'.matrix_mul hn).matrix_mul cy').neg
theorem t2G {n : ℕ} : T2Space (GLv (Fin n) w) := SymplecticTransfer.gl_closedEmb.isEmbedding.t2Space
theorem isCompact_supNorm_le_and_inv_le {n : ℕ} (R : ℝ) : IsCompact {g : GLv (Fin n) w | sn g.val ≤ R ∧ sn (g⁻¹).val ≤ R} :=
  SymplecticTransfer.gl_closedEmb.isCompact_preimage ((isCompact_setOf_sn_le R).prod (isCompact_setOf_sn_le R))
theorem pre_compact {C : Set (GLv (Fin (a + b)) w)} (hC : IsCompact C) :
    ∃ (Cx : Set (GLv (Fin a) w)) (Cy : Set (GLv (Fin b) w)) (Cn : Set (LocalMatrixSpace₂ w a b)), IsCompact Cx ∧ IsCompact Cy ∧
      IsCompact Cn ∧ ∀ x y n, gB x y (Matrix.of n) ∈ C → x ∈ Cx ∧ y ∈ Cy ∧ n ∈ Cn := by
  have c0 : Continuous fun M : Matrix (Fin (a + b)) (Fin (a + b)) (Fv E w) => sn M := by
    simpa using continuous_supNorm_pow (v := w) (n := a + b) 1
  have c1 : Continuous fun g : GLv (Fin (a + b)) w => sn g.val := c0.comp Units.continuous_val
  have c2 : Continuous fun g : GLv (Fin (a + b)) w => sn (g⁻¹).val :=
    c0.comp (Units.continuous_val.comp continuous_inv)
  obtain ⟨R₁, h1⟩ := hC.exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨R₂, h2⟩ := hC.exists_bound_of_continuousOn c2.continuousOn
  have hR : ∀ g ∈ C, sn g.val ≤ max R₁ R₂ ∧ sn (g⁻¹).val ≤ max R₁ R₂ := fun g hg =>
    ⟨((le_abs_self _).trans (h1 g hg)).trans (le_max_left _ _), ((le_abs_self _).trans (h2 g hg)).trans (le_max_right _ _)⟩
  refine ⟨_, _, Metric.closedBall 0 (max R₁ R₂), isCompact_supNorm_le_and_inv_le (w := w) (max R₁ R₂), isCompact_supNorm_le_and_inv_le (w := w) (max R₁ R₂),
    isCompact_closedBall _ _, fun x y n hg => ?_⟩
  obtain ⟨e1, e2⟩ := hR _ hg
  have hR0 : 0 ≤ max R₁ R₂ := (supNorm_nonneg₂ _).trans e1
  rw [blockTriangularGL_inv₂] at e2
  refine ⟨⟨(supNorm_le_iff₃ hR0).2 fun i j => ?_, (supNorm_le_iff₃ hR0).2 fun i j => ?_⟩, ⟨(supNorm_le_iff₃ hR0).2 fun i j => ?_, (supNorm_le_iff₃ hR0).2 fun i j => ?_⟩, ?_⟩
  · rw [← blockTriangular_castAdd_castAdd₄ x.val y.val (Matrix.of n) i j]; exact (norm_entry_le_supNorm₂ _ _ _).trans e1
  · rw [← blockTriangular_castAdd_castAdd₄ (x⁻¹).val (y⁻¹).val (-((x⁻¹).val * Matrix.of n * (y⁻¹).val)) i j]; exact (norm_entry_le_supNorm₂ _ _ _).trans e2
  · rw [← blockTriangular_natAdd_natAdd₄ x.val y.val (Matrix.of n) i j]; exact (norm_entry_le_supNorm₂ _ _ _).trans e1
  · rw [← blockTriangular_natAdd_natAdd₄ (x⁻¹).val (y⁻¹).val (-((x⁻¹).val * Matrix.of n * (y⁻¹).val)) i j]; exact (norm_entry_le_supNorm₂ _ _ _).trans e2
  · refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hR0).2 fun i => (pi_norm_le_iff_of_nonneg hR0).2 fun j => ?_)
    have := (norm_entry_le_supNorm₂ (gB x y (Matrix.of n)).val (Fin.castAdd b i) (Fin.natAdd a j)).trans e1
    rwa [val_blockTriangularGL₂, blockTriangular_castAdd_natAdd₂] at this
theorem integrable_comp_blockTriangularGL {f : GLv (Fin (a + b)) w → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    Integrable (fun n : LocalMatrixSpace₂ w a b => f (gB x y (Matrix.of n))) (nu w a b) := by
  obtain ⟨Cx, Cy, Cn, -, -, h3, h⟩ := pre_compact hf.2.isCompact
  refine Continuous.integrable_of_hasCompactSupport (hf.1.continuous.comp
    (continuous_gB continuous_const continuous_const continuous_id)) ?_
  refine HasCompactSupport.of_support_subset_isCompact h3 fun n hn => ?_
  exact (h x y n (subset_tsupport _ hn)).2.2
theorem flat_supp {f : GLv (Fin (a + b)) w → ℂ} {x : GLv (Fin a) w} {y : GLv (Fin b) w}
    (h : UnitaryTraceFormula.flat f x y ≠ 0) : ∃ n : LocalMatrixSpace₂ w a b, f (gB x y (Matrix.of n)) ≠ 0 := by
  by_contra hc
  push Not at hc
  rw [flat_eq] at h
  exact h (by simp [hc])
def TT (k : GLv (Fin a) w) (k' : GLv (Fin b) w) : LocalMatrixSpace₂ w a b ≃ₜ+ LocalMatrixSpace₂ w a b where
  toFun n := k.val * Matrix.of n * k'.val
  invFun n := (k⁻¹).val * Matrix.of n * (k'⁻¹).val
  left_inv n := by
    show (k⁻¹).val * (k.val * Matrix.of n * k'.val) * (k'⁻¹).val = n
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]; rfl
  right_inv n := by
    show k.val * ((k⁻¹).val * Matrix.of n * (k'⁻¹).val) * k'.val = n
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]; rfl
  map_add' n n' := by
    show k.val * (Matrix.of n + Matrix.of n') * k'.val = k.val * Matrix.of n * k'.val + k.val * Matrix.of n' * k'.val
    rw [Matrix.mul_add, Matrix.add_mul]
  continuous_toFun := (continuous_const.matrix_mul (show Continuous fun n : LocalMatrixSpace₂ w a b => (Matrix.of n : Matrix _ _ _) from continuous_id)).matrix_mul continuous_const
  continuous_invFun := (continuous_const.matrix_mul (show Continuous fun n : LocalMatrixSpace₂ w a b => (Matrix.of n : Matrix _ _ _) from continuous_id)).matrix_mul continuous_const
theorem TT_apply (k : GLv (Fin a) w) (k' : GLv (Fin b) w) (n : LocalMatrixSpace₂ w a b) : TT k k' n = k.val * Matrix.of n * k'.val := rfl
theorem TT_ball {k : GLv (Fin a) w} {k' : GLv (Fin b) w} (hk : k ∈ UnitaryTraceFormula.Kw w a) (hk' : k' ∈ UnitaryTraceFormula.Kw w b) (n : LocalMatrixSpace₂ w a b) (h : ‖n‖ ≤ 1) : ‖TT k k' n‖ ≤ 1 := by
  have hn : IsIntegralMatrix₃ w (Matrix.of n : Matrix (Fin a) (Fin b) (Fv E w)) := fun i j =>
    (norm_le_pi_norm _ j).trans ((norm_le_pi_norm n i).trans h)
  have h1 := integralMatrix_mul₆ (integralMatrix_mul₆ (SymplecticTransfer.mem_integralGLSubgroup.1 hk).1 hn) (SymplecticTransfer.mem_integralGLSubgroup.1 hk').1
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => h1 i j
theorem TT_mp {k : GLv (Fin a) w} {k' : GLv (Fin b) w} (hk : k ∈ UnitaryTraceFormula.Kw w a) (hk' : k' ∈ UnitaryTraceFormula.Kw w b) :
    MeasurePreserving (TT k k') (nu w a b) (nu w a b) := by
  have hm : Measurable (TT k k') := (TT k k').continuous.measurable
  refine ⟨hm, ?_⟩
  have hH : ((nu w a b).map (TT k k')).IsAddHaarMeasure := (TT k k').isAddHaarMeasure_map _
  have hB : MeasurableSet {n : LocalMatrixSpace₂ w a b | ‖n‖ ≤ 1} := (isClosed_le continuous_norm continuous_const).measurableSet
  refine SymplecticTransfer.addHaar_unique _ _ (B := {n : LocalMatrixSpace₂ w a b | ‖n‖ ≤ 1}) ?_ (by rw [nu_spec.2]; simp) (by rw [nu_spec.2]; simp)
  rw [Measure.map_apply hm hB, nu_spec.2]
  have e : (TT k k') ⁻¹' {n | ‖n‖ ≤ 1} = {n | ‖n‖ ≤ 1} := Set.ext fun n => ⟨fun h => by
    have := TT_ball (inv_mem hk) (inv_mem hk') _ h
    have e2 : TT k⁻¹ k'⁻¹ (TT k k' n) = n := (TT k k').left_inv n
    rwa [e2] at this, TT_ball hk hk' n⟩
  rw [e, nu_spec.2]
theorem int_TT {k : GLv (Fin a) w} {k' : GLv (Fin b) w} (hk : k ∈ UnitaryTraceFormula.Kw w a) (hk' : k' ∈ UnitaryTraceFormula.Kw w b) (φ : LocalMatrixSpace₂ w a b → ℂ) :
    ∫ n, φ (TT k k' n) ∂nu w a b = ∫ n, φ n ∂nu w a b :=
  (TT_mp hk hk').integral_comp (TT k k').toHomeomorph.measurableEmbedding φ
end UnitaryTraceFormula.UltrametricIntegralMatrices
end
end
