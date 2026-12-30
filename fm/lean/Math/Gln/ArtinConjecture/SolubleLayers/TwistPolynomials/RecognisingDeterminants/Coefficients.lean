import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RecognisingDeterminants.MatrixConstruction
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RecognisingDeterminants.Factorisation
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.Valuations
noncomputable section
namespace ArtinSoluble.G.PrincipalMinorRecognition
open MvPolynomial Charts
variable {ι R R' K K' : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing R'] [Field K] [Field K'] {i j k : ι}

def der (a : Finset ι → R) (J : Finset ι) : MvPolynomial ι R := shift (fun J => C (a J)) X J

theorem map_der (f : R →+* R') (a : Finset ι → R) (J) : map f (der a J) = der (fun J => f (a J)) J := by simp [der, shift]

theorem cc_der (a : Finset ι → R) (J) : constantCoeff (der a J) = a J := by simp [der, shift, zero_pow_eq]

theorem der_empty (a : Finset ι → R) : der a ∅ = ev (fun J => C (a J)) X := by simp [der, shift, ev]

theorem eval_der_empty (a : Finset ι → R) (t) : eval t (der a ∅) = ev a t := by simp [der_empty, ev]

omit [Fintype ι] in
theorem deg_prod (i : ι) (J : Finset ι) : degreeOf i (∏ j ∈ J, X j : MvPolynomial ι K) = if i ∈ J then 1 else 0 := by
  rw [degreeOf_prod_eq _ _ fun _ _ => X_ne_zero _]; simp [degreeOf_X]

omit [Fintype ι] in
theorem deg_sum (a : Finset ι → K) (Y : Finset ι) (i) :
    degreeOf i (∑ J ∈ Y.powerset, C (a J) * ∏ j ∈ J, X j) ≤ if i ∈ Y then 1 else 0 :=
  (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun J hJ => (degreeOf_C_mul_le _ _ _).trans (by rw [deg_prod]; grind))

theorem multiAffine_der (a : Finset ι → K) (J) : IsMultiAffine (der a J) := fun i =>
  (deg_sum (fun I => a (J ∪ I)) Jᶜ i).trans (by split_ifs <;> simp)

theorem pderiv_der (a : Finset ι → K) (i J) : pderiv i (der a J) = if i ∈ J then 0 else der a (insert i J) := by
  split_ifs with h
  · exact pderiv_eq_zero_of_degreeOf_eq_zero (Nat.le_zero.1 ((deg_sum (fun I => a (J ∪ I)) Jᶜ i).trans (by simp [h])))
  rw [der, shift, ← Finset.insert_compl_insert h, Finset.sum_powerset_insert (by simp), ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have n : i ∉ I := fun e => by simpa using Finset.mem_powerset.1 hI e
  simp [n, pderiv_eq_zero_of_degreeOf_eq_zero ((deg_prod (K := K) i I).trans (if_neg n))]

variable {a : Finset ι → K} {b : Finset ι → K'}

theorem phi_ne (ha : a ∅ = 1) (n : i ≠ j) (h : br a i j ≠ 0) : phi (der a ∅) i j ≠ 0 := fun e => h (by
  have := congrArg constantCoeff ((phi_comm _ j i).trans e)
  simp [phi, res, pderiv_der, n, cc_der, ha] at this
  rw [br]; linear_combination -this)

def hyp (a : Finset ι → R) (i j k : ι) : R :=
  (a {i} * a {j, k} + a {j} * a {i, k} - a {k} * a {i, j} - a ∅ * a {i, j, k}) ^ 2 -
    4 * (a {i} * a {j} - a ∅ * a {i, j}) * (a {i, k} * a {j, k} - a {k} * a {i, j, k})

theorem dis_der_empty_eq_hyp (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : dis (der a ∅) i j k = hyp (der a) i j k := by
  simp only [dis, phi, res, map_sub, pderiv_mul, pderiv_pderiv_comm₂ k i, pderiv_pderiv_comm₂ k j, pderiv_pderiv_comm₂ j i]
  simp only [pderiv_der, Finset.notMem_empty, if_false, insert_empty_eq, Finset.mem_singleton, Finset.mem_insert, ij, ik, jk,
    or_false, hyp]
  ring

theorem constantCoeff_discriminant (ha : a ∅ = 1) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    constantCoeff (dis (der a ∅) i j k) = disc a i j k := by
  simp [dis_der_empty_eq_hyp ij ik jk, hyp, cc_der, ha, disc, tripleBracket, br, map_ofNat]; ring

def rest (b : Finset ι → K) (Z : Finset ι) := der (fun J => if J ⊆ Zᶜ then b J else 0) ∅

theorem rest_eq (Z) : rest b Z = ∑ J ∈ Zᶜ.powerset, C (b J) * ∏ j ∈ J, X j := by
  simp only [rest, der_empty, ev, ← Finset.mem_powerset, apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_mem,
    Finset.univ_inter]

theorem deg_rest {Z} (h : i ∈ Z) : degreeOf i (rest b Z) = 0 := by
  rw [rest_eq]; simpa [h] using deg_sum b Zᶜ i

theorem der_split (Z : Finset ι) :
    der (fun J => b (J ∩ Z) * b (J \ Z)) ∅ = (∑ J ∈ Z.powerset, C (b J) * ∏ j ∈ J, X j) * rest b Z := by
  rw [rest_eq, der_empty, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun J => (J ∩ Z, J \ Z)) (fun x => x.1 ∪ x.2) (by simp [Finset.subset_iff]) (by simp)
    (by grind) (fun x hx => ?_) fun J _ => ?_
  · simp only [Finset.mem_product, Finset.mem_powerset, Finset.subset_iff, Finset.mem_compl] at hx
    ext <;> grind
  · simp only [map_mul]
    rw [← Finset.prod_inter_mul_prod_sdiff J Z]; ring

omit [Fintype ι] in
theorem sum_powerset_one (F : Finset ι → R) (i) : ∑ J ∈ Finset.powerset {i}, F J = F ∅ + F {i} := by
  simpa using Finset.sum_powerset_insert (Finset.notMem_empty i) F

theorem pderiv_rest_eq_zero {Z} (h : i ∈ Z) : pderiv i (rest b Z) = 0 := pderiv_eq_zero_of_degreeOf_eq_zero (deg_rest h)

theorem phi_split (hb : b ∅ = 1) (ij : i ≠ j) :
    phi (der (fun J => b (J ∩ {i, j}) * b (J \ {i, j})) ∅) i j = C (-br b i j) * rest b {i, j} ^ 2 := by
  rw [der_split]
  simp [Finset.sum_powerset_insert, sum_powerset_one, ij, ij.symm, phi, res, pderiv_rest_eq_zero, br, hb]; ring

theorem discriminant_split (hb : b ∅ = 1) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    dis (der (fun J => b (J ∩ {i, j, k}) * b (J \ {i, j, k})) ∅) i j k = C (disc b i j k) * rest b {i, j, k} ^ 4 := by
  rw [der_split]
  simp [Finset.sum_powerset_insert, sum_powerset_one, ij, ij.symm, ik, ik.symm, jk, jk.symm, dis, phi, res, pderiv_rest_eq_zero, disc,
    tripleBracket, br, hb, map_ofNat]
  ring

theorem even_of_spec (F : ∀ {R : Type} [CommRing R], MvPolynomial ι R → MvPolynomial ι R)
    (nat : ∀ {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') A, map f (F A) = F (map f A)) {Z : Finset ι}
    (h : Spec a fun J => b (J ∩ Z) * b (J \ Z)) (hb : b ∅ = 1) (h3 : ∀ i j, i ≠ j → br b i j ≠ 0) {u v} (uv : u ≠ v)
    (hu : u ∉ Z) (hv : v ∉ Z) {n : ℕ} (hn : ∀ y, degreeOf y (F (der a ∅)) ≤ n) {c} (hc : c ≠ 0)
    (e : F (der (fun J => b (J ∩ Z) * b (J \ Z)) ∅) = C c * rest b Z ^ n) : EvenOff Z (F (der a ∅)) := by
  obtain ⟨V, Ω, _, g, f, y, _, e1, e2⟩ := Gauge.exists_place h
  have h1 : map (algebraMap V K) (F (der y ∅)) = F (der a ∅) := by simp only [nat, map_der, e1]
  have ma : IsMultiAffine (map g (rest b Z)) := by rw [rest, map_der]; exact multiAffine_der _ _
  have p0 (i j) (n : i ≠ j) (hi : i ∉ Z) (hj : j ∉ Z) : phi (map g (rest b Z)) i j ≠ 0 := by
    rw [← map_phi, map_ne_zero_iff _ (map_injective _ g.injective)]
    exact phi_ne (by simpa) n (by simpa [br, Finset.insert_subset_iff, hi, hj] using h3 i j n)
  have d0 (i) (hi : i ∈ Z) : degreeOf i (map g (rest b Z)) = 0 := (deg_map_eq g g.injective _ i).trans (deg_rest hi)
  have d1 (i) (hi : i ∉ Z) : degreeOf i (map g (rest b Z)) ≠ 0 := mt pderiv_eq_zero_of_degreeOf_eq_zero (by
    obtain rfl | n := eq_or_ne i u
    exacts [ne_of_phi (p0 _ v uv hi hv), ne_of_phi (p0 _ u n hi hu)])
  rw [← h1] at hn ⊢
  refine evenOff_of_place V f (ma.prime (d1 u hu) fun i j n hi hj => p0 i j n (mt (d0 i) hi) (mt (d0 j) hj))
    (fun i hi => by have := ma i; have := d1 i hi; omega) hn ((map_ne_zero g).2 hc) ?_
  have := congrArg (map g) e
  simpa only [nat, map_der, e2, map_mul, map_pow, map_C] using this

theorem det_four (M : Matrix (Fin 4) (Fin 4) R) : M.det =
    (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
    (M 0 0 * M 1 2 - M 0 2 * M 1 0) * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
    (M 0 0 * M 1 3 - M 0 3 * M 1 0) * (M 2 1 * M 3 2 - M 2 2 * M 3 1) +
    (M 0 1 * M 1 2 - M 0 2 * M 1 1) * (M 2 0 * M 3 3 - M 2 3 * M 3 0) -
    (M 0 1 * M 1 3 - M 0 3 * M 1 1) * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
    (M 0 2 * M 1 3 - M 0 3 * M 1 2) * (M 2 0 * M 3 1 - M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]; ring

theorem indep (h2 : ∀ Z : Finset ι, Spec a fun J => b (J ∩ Z) * b (J \ Z)) (hb : b ∅ = 1)
    (h3 : ∀ i j, i ≠ j → br b i j ≠ 0) (ji : j ≠ i) : Indep (der a ∅) i j := by
  intro w y wi wj yi yj yw c cw cy e
  let M : Matrix (Fin 4) (Fin 4) (Finset ι) := !![∅, {i}, {j}, {j, i}; {w}, {w, i}, {w, j}, {w, j, i};
    {y}, {y, i}, {y, j}, {y, j, i}; {y, w}, {y, w, i}, {y, w, j}, {y, w, j, i}]
  refine Matrix.eq_zero_of_mulVec_eq_zero (M := M.map (der a)) (fun h => ?_) (funext fun n => ?_)
  · have h1 := congrArg constantCoeff h
    have s := h2 {w, i} (M.map X).det
    simp only [RingHom.map_det, AlgHom.map_det, RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_map,
      Function.comp_def, cc_der, aeval_X, map_zero] at h1 s
    refine pow_ne_zero 2 (mul_ne_zero (h3 w i wi) (h3 y j yj)) (Eq.trans ?_ (s h1))
    simp only [← Finset.filter_mem_eq_inter, Finset.sdiff_eq_filter, det_four]
    simp [M, Finset.filter_insert, Finset.filter_singleton, ji, wj.symm, yi, yw, br, hb]; ring
  · have e1 := congrArg (pderiv w) e
    have e2 := congrArg (pderiv y) e
    have e3 := congrArg (pderiv y) e1
    simp only [map_add, pderiv_mul, cw, cy, mul_zero, add_zero, map_zero] at e1 e2 e3
    simp [pderiv_der, ji, wi, wj, yi, yj, yw] at e e1 e2 e3
    fin_cases n <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    exacts [e, e1, e2, e3]

theorem principalMinor_list (G : Matrix ι ι R) (J : Finset ι) {n : ℕ} (e : Fin n → ι) (inj : Function.Injective e := by decide)
    (h : J = Finset.univ.image e := by decide) : pminor G J = (G.submatrix e e).det :=
  h ▸ (congrFun (part_pminor_eq_pminor_submatrix inj G) .univ).trans
    (Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) _)

omit [Fintype ι] in
theorem map_principalMinor (f : R →+* R') (G : Matrix ι ι R) (J) : f (pminor G J) = pminor (G.map f) J := f.map_det _

theorem isSquare_hyp (G : Matrix (Fin 4) (Fin 4) R) (e x : R) :
    IsSquare (hyp (fun J => e * (pminor G J + x * pminor G (insert 3 J))) 0 1 2) := by
  let p (i j) := e * (G i j + x * (G.submatrix ![i, 3] ![j, 3]).det)
  let q (i j) := e * ((G.submatrix ![i, 2] ![j, 2]).det + x * (G.submatrix ![i, 2, 3] ![j, 2, 3]).det)
  have key (a b c d : R) {u v w : R} (hu : u = a * d + b * c) (hv : v = a * b) (hw : w = c * d) :
    IsSquare (u ^ 2 - 4 * v * w) := ⟨a * d - b * c, by rw [hu, hv, hw]; ring⟩
  simp only [hyp, insert_empty_eq, principalMinor_list G ∅ ![], principalMinor_list G {3} ![3], principalMinor_list G {0} ![0], 
    principalMinor_list G {3, 0} ![3, 0], principalMinor_list G {1} ![1], principalMinor_list G {3, 1} ![3, 1], 
    principalMinor_list G {2} ![2], principalMinor_list G {3, 2} ![3, 2], principalMinor_list G {0, 1} ![0, 1], 
    principalMinor_list G {3, 0, 1} ![3, 0, 1], principalMinor_list G {0, 2} ![0, 2], principalMinor_list G {3, 0, 2} ![3, 0, 2], 
    principalMinor_list G {1, 2} ![1, 2], principalMinor_list G {3, 1, 2} ![3, 1, 2], principalMinor_list G {0, 1, 2} ![0, 1, 2], 
    principalMinor_list G {3, 0, 1, 2} ![3, 0, 1, 2]]
  refine key (p 0 1) (p 1 0) (q 0 1) (q 1 0) ?_ ?_ ?_ <;>
    simp only [p, q, Matrix.det_fin_zero, Matrix.det_fin_one, Matrix.det_fin_two, Matrix.det_fin_three, det_four,
      Matrix.submatrix_apply, Matrix.cons_val] <;> ring

theorem isSquare_line [CharZero K] {f : Fin 4 → ι} (hf : Function.Injective f) {t : ι → K} (t3 : t (f 3) = 0)
    (h0 : ev a t ≠ 0) {G} (hG : pminor G = part f (slope a t)) : IsSquare (line (f 3) t (dis (der a ∅) (f 0) (f 1) (f 2))) := by
  have e (J : Finset (Fin 4)) : eval t (der a (J.image f)) = ev a t * pminor G J := by
    simp [hG, part, slope, h0, der, shift]
  have l (J : Finset (Fin 4)) (h : 3 ∉ J) : Polynomial.C (ev a t) * (pminor (G.map Polynomial.C) J +
      Polynomial.X * pminor (G.map Polynomial.C) (insert 3 J)) = line (f 3) t (der a (J.image f)) := by
    rw [(multiAffine_der _ _).line_eq t3, pderiv_der, if_neg (by simpa [hf.eq_iff]), ← Finset.image_insert, e, e]
    simp only [map_mul, map_principalMinor]; ring
  have := isSquare_hyp (G.map Polynomial.C) (Polynomial.C (ev a t)) Polynomial.X
  simp (disch := decide) only [hyp, l] at this
  rw [dis_der_empty_eq_hyp (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))]
  simpa [hyp, map_ofNat] using this

theorem principalMinor_eq_of_dvd_det (ha : a ∅ = 1) (pd : ∀ i, pderiv i (der a ∅) ≠ 0) {G : Matrix ι ι K}
    (h : der a ∅ ∣ (1 + Matrix.diagonal X * G.map C).det) : pminor G = a := by
  obtain ⟨c, e⟩ : der a ∅ ∣ der (pminor G) ∅ := by
    rw [der_empty (pminor G)]; simpa only [map_principalMinor, ← ev_pminor] using h
  have c1 : constantCoeff c = 1 := by simpa [cc_der, ha, pminor] using congrArg constantCoeff e.symm
  rw [eq_C_of_deg (A := c) fun i => by
    have h1 := multiAffine_der (pminor G) ∅ i
    have h2 := mt pderiv_eq_zero_of_degreeOf_eq_zero (pd i)
    rw [e, degreeOf_mul_eq (ne_zero_of_map (pd i)) (ne_zero_of_map (c1.trans_ne one_ne_zero))] at h1
    omega, c1, map_one, mul_one] at e
  exact ev_injective fun t => by rw [← eval_der_empty, e, eval_der_empty]

end ArtinSoluble.G.PrincipalMinorRecognition
