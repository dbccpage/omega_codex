import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Minors.MultiAffinePolynomials
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Rado

noncomputable section

namespace ArtinSoluble.G.Minor

open MvPolynomial Matrix Charts Module

variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι] {G H : Matrix ι ι K} {i j k l : ι}

def pencil (A B : ι → ι → K) : Matrix ι ι (MvPolynomial ι K) := of fun i j => X i * C (B i j) + C (A i j)

theorem det_pencil (A B : ι → ι → K) : (pencil A B).det = poly fun J => (of (J.piecewise B A)).det := by
  refine ((detRowAlternating (R := MvPolynomial ι K)).map_add_univ (fun i j => X i * C (B i j)) fun i j => C (A i j)).trans
    (Finset.sum_congr rfl fun J _ => ?_)
  beta_reduce
  rw [RingHom.map_det, mul_comm, ← Fintype.prod_ite_mem, ← det_mul_column]
  exact congrArg det (Matrix.ext fun i j => by by_cases h : i ∈ J <;> simp [h])

theorem det_pencil_ne_zero {A B : ι → ι → K}
    (h : ∀ (I : Finset ι) (W : Submodule K (ι → K)), (∀ i ∈ I, A i ∈ W ∧ B i ∈ W) → I.card ≤ finrank K W) :
    (pencil A B).det ≠ 0 := by
  let W : Finset (ι ⊕ ι) → Submodule K (ι → K) := fun s => .span K (Sum.elim A B '' s)
  have m : Monotone W := fun _ _ h => Submodule.span_mono (Set.image_mono h)
  obtain ⟨J, hJ⟩ := Rado.pairs (fun s => finrank K (W s)) (fun _ _ h => Submodule.finrank_mono (m h))
    (fun s t => (add_le_add (Submodule.finrank_mono (by simp [W, Set.image_union, Submodule.span_union]))
      (Submodule.finrank_mono (m.map_inf_le s t))).trans (Submodule.finrank_sup_add_finrank_inf_eq (W s) (W t)).le)
    fun I => h I _ fun i hi => ⟨Submodule.subset_span ⟨.inl i, by simpa, rfl⟩, Submodule.subset_span ⟨.inr i, by simpa, rfl⟩⟩
  rw [det_pencil]
  refine poly_ne_zero (J := J) ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1
    (linearIndependent_iff_card_le_finrank_span.2 (hJ.trans (Submodule.finrank_mono (Submodule.span_mono ?_)))))).ne_zero
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨i, by by_cases h : i ∈ J <;> simp [sel, h]⟩

theorem card_add_two_le {s : Finset ι} (h : ¬Thin H s) {W : Submodule K (ι → K)} (hW : ∀ i ∈ s, H.row i ∈ W ∧ Pi.single i 1 ∈ W) :
    s.card + 2 ≤ finrank K W := by
  simp only [Thin, not_forall, Finset.mem_coe] at h
  obtain ⟨a, ha, a', ha', b, hb, b', hb', n⟩ := h
  let v : s ⊕ Fin 2 → W := Sum.elim (fun i => ⟨_, (hW i i.2).2⟩) ![⟨_, (hW a ha).1⟩, ⟨_, (hW a' ha').1⟩]
  suffices LinearIndependent K v by simpa using this.fintype_card_le_finrank
  refine Fintype.linearIndependent_iff.2 fun c e => ?_
  have e : ∀ x, (∑ i : s, if x = i.1 then c (.inl i) else 0) + (c (.inr 0) * H a x + c (.inr 1) * H a' x) = 0 := fun x => by
    simpa [v, Pi.single_apply] using congrFun (congrArg Subtype.val e) x
  have o : ∀ x ∉ s, c (.inr 0) * H a x + c (.inr 1) * H a' x = 0 := fun x hx => by
    simpa [show ∀ i : s, x ≠ i from fun i h => hx (h ▸ i.2)] using e x
  have c0 : c (.inr 0) = 0 := mul_right_cancel₀ (sub_ne_zero.2 n) (by linear_combination H a' b' * o b hb - H a' b * o b' hb')
  have c1 : c (.inr 1) = 0 := mul_right_cancel₀ (sub_ne_zero.2 n) (by linear_combination H a b * o b' hb' - H a b' * o b hb)
  exact Sum.forall.2 ⟨fun i => by simpa [c0, c1] using e i, Fin.forall_fin_two.2 ⟨c0, c1⟩⟩

def xm (H : Matrix ι ι K) : Matrix ι ι (MvPolynomial ι K) := pencil H.row (1 : Matrix ι ι K).row

theorem xm_apply_eq_ite_add_C (i j) : xm H i j = (if i = j then X i else 0) + C (H i j) := by
  by_cases h : i = j <;> simp [xm, pencil, h]

def adj (H : Matrix ι ι K) : Matrix ι ι (MvPolynomial ι K) := (xm H).adjugate

theorem xm_transpose_eq : xm Hᵀ = (xm H)ᵀ := Matrix.ext fun i j => by simp only [transpose_apply, xm_apply_eq_ite_add_C]; grind

theorem adj_transpose : adj Hᵀ i j = adj H j i := by rw [adj, xm_transpose_eq, ← adjugate_transpose]; rfl

theorem det_xm_eq_poly_principalMinor : (xm H).det = poly fun J => pminor H Jᶜ :=
  (det_pencil _ _).trans (congrArg _ (_root_.funext fun J => by
    rw [← Finset.piecewise_compl, det_piecewise_one_eq_submatrix_det]; rfl))

theorem det_auxMatrix_ne_zero : (xm H).det ≠ 0 := by
  rw [det_xm_eq_poly_principalMinor]; exact poly_ne_zero (J := ∅ᶜ) (by rw [compl_compl]; simp [pminor])

theorem updateRow_pencil (A B : ι → ι → K) : (pencil A B).updateRow j (Pi.single i 1) =
    pencil (Function.update A j (Pi.single i 1)) (Function.update B j 0) :=
  Matrix.ext fun a b => by by_cases h : a = j <;> simp [pencil, h, Pi.single_apply]

theorem degreeOf_adj_le : degreeOf k (adj H i j) ≤ 1 := by
  rw [adj, adjugate_apply, xm, updateRow_pencil, det_pencil]; exact degreeOf_poly _ _

theorem degreeOf_adj_right : degreeOf j (adj H i j) = 0 := by
  suffices adj H i j ∈ supported K {j}ᶜ by
    by_contra h; exact mem_supported.1 this (mem_vars_iff_degreeOf_ne_zero.2 h) rfl
  rw [adj, adjugate_apply, det_apply']
  refine sum_mem fun s _ => mul_mem (intCast_mem _ _) (prod_mem fun a _ => ?_)
  rw [updateRow_apply, xm_apply_eq_ite_add_C, Pi.single_apply]
  split_ifs with h
  exacts [one_mem _, zero_mem _, add_mem (X_mem_supported.2 h) (Subalgebra.algebraMap_mem _ _),
    add_mem (zero_mem _) (Subalgebra.algebraMap_mem _ _)]

theorem degreeOf_adj_left : degreeOf i (adj H i j) = 0 := by rw [← adj_transpose, degreeOf_adj_right]

theorem pderiv_of_degreeOf {f : MvPolynomial ι K} (h : degreeOf i f = 0) : pderiv i f = 0 :=
  pderiv_eq_zero_of_notMem_vars fun a => mem_vars_iff_degreeOf_ne_zero.1 a h

theorem pderiv_swap (f : MvPolynomial ι K) (h : k ≠ l) : pderiv l (pderiv k f) = pderiv k (pderiv l f) := by
  ext m
  simp [coeff_pderiv, h, h.symm, add_right_comm m, mul_right_comm]

theorem pderiv_row (H : Matrix ι ι K) (k i) :
    (fun j => pderiv k (adj H i j)) ᵥ* xm H + Pi.single k (adj H i k) = Pi.single i (pderiv k (xm H).det) := by
  refine _root_.funext fun j => ?_
  have d : ∀ a, pderiv k (xm H a j) = if a = k then if j = k then 1 else 0 else 0 := fun a => by
    simp only [xm_apply_eq_ite_add_C, _root_.map_add, pderiv_C, add_zero, apply_ite (pderiv k), pderiv_X, Pi.single_apply, _root_.map_zero]; grind
  have := congrArg (fun M : Matrix ι ι _ => pderiv k (M i j)) (adjugate_mul (xm H))
  simpa [Matrix.mul_apply, d, Finset.sum_add_distrib, Matrix.one_apply, apply_ite (pderiv k), vecMul, dotProduct, adj,
    Pi.single_apply, add_comm, mul_comm, @eq_comm _ i j] using this

theorem adj_diag (H : Matrix ι ι K) (k) : adj H k k = pderiv k (xm H).det := by
  simpa [pderiv_of_degreeOf degreeOf_adj_left, vecMul] using congrFun (pderiv_row H k k) k

theorem pderiv_adj (H : Matrix ι ι K) (k i j) :
    (xm H).det * pderiv k (adj H i j) = adj H k k * adj H i j - adj H i k * adj H k j := by
  have := congrArg (fun v => (v ᵥ* adj H) j) (pderiv_row H k i)
  simpa [add_vecMul, show xm H * adj H = _ from mul_adjugate _, adj_diag, eq_sub_iff_add_eq, vecMul_smul] using this

attribute [local irreducible] adj xm

theorem minor_ne (hH : Rigid H) (ik : i ≠ k) (jl : j ≠ l) (ij : i ≠ j) (il : i ≠ l) (kj : k ≠ j) (kl : k ≠ l) :
    adj H i j * adj H k l - adj H i l * adj H k j ≠ 0 := fun z => by
  classical
  have N : (((xm H).updateRow j (Pi.single i 1)).updateRow l (Pi.single k 1)).det ≠ 0 := by
    rw [xm, updateRow_pencil, updateRow_pencil]
    set A := Function.update (Function.update H.row j (Pi.single i 1)) l (Pi.single k 1)
    refine det_pencil_ne_zero fun I W hW => ?_
    let F : Finset ι := {i, k, j, l}
    let V := Submodule.span K ((F \ I).image A : Set (ι → K))
    have m : ∀ r ∈ F ∪ I, A r ∈ W ⊔ V := fun r hr => if h : r ∈ I then Submodule.mem_sup_left (hW r h).1 else
      Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_image_of_mem _ (by simpa [h] using hr)))
    have c1 := card_add_two_le (s := (F ∪ I) \ {j, l}) (W := W ⊔ V)
      (hH.no_cut _ ⟨i, by simp [F, ij, il], k, by simp [F, kj, kl], ik⟩ ⟨j, by simp, l, by simp, jl⟩) fun r hr => by
        obtain ⟨h1, h2, h3⟩ : r ∈ F ∪ I ∧ r ≠ j ∧ r ≠ l := by simpa using hr
        refine ⟨by simpa [A, h2, h3] using m r h1, ?_⟩
        obtain e | e | e : r = i ∨ r = k ∨ r ∈ I := by simpa [F, h2, h3] using h1
        · simpa [A, e, jl] using m j (by simp [F])
        · simpa [A, e] using m l (by simp [F])
        · refine Submodule.mem_sup_left ?_
          convert (hW r e).2 using 1
          ext x; simp [h2, h3, one_eq_pi_single]
    have c2 := Submodule.finrank_add_le_finrank_add_finrank W V
    have c3 : finrank K V ≤ _ := (finrank_span_finset_le_card _).trans Finset.card_image_le
    have c4 := Finset.card_sdiff_add_card F I
    have c5 := Finset.le_card_sdiff {j, l} (F ∪ I)
    rw [Finset.card_pair jl] at c5
    omega
  obtain ⟨c, c0, hc⟩ := exists_mulVec_eq_zero_iff.2 ((det_fin_two_of _ _ _ _).trans z)
  obtain ⟨v, e, vi, vk⟩ : ∃ v, xm H *ᵥ v = (xm H).det • (Pi.single j (c 0) + Pi.single l (c 1)) ∧ v i = 0 ∧ v k = 0 :=
    ⟨adj H *ᵥ (Pi.single j (c 0) + Pi.single l (c 1)), by rw [mulVec_mulVec, adj, mul_adjugate, smul_mulVec, one_mulVec],
      by simpa [mulVec_add, vecHead, vecTail, mul_comm] using And.intro (congrFun hc 0) (congrFun hc 1)⟩
  obtain rfl : v = 0 := eq_zero_of_mulVec_eq_zero N (_root_.funext fun r => by
    simp +contextual [updateRow_mulVec, Function.update_apply, vi, vk, e])
  exact c0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [jl, det_auxMatrix_ne_zero] using congrFun e j,
    by simpa [jl.symm, det_auxMatrix_ne_zero] using congrFun e l⟩))

theorem log_ne (hH : Rigid H) (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j) (kl : k ≠ l) :
    adj H i j * pderiv l (pderiv k (adj H i j)) ≠ pderiv k (adj H i j) * pderiv l (adj H i j) := fun z => by
  refine mul_ne_zero (minor_ne hH ki.symm lj.symm ij li.symm kj kl) (minor_ne hH li.symm kj.symm ij ki.symm lj kl.symm) ?_
  have q := pderiv_adj H
  have e := congrArg (pderiv l) (q k i j)
  simp only [pderiv_mul, _root_.map_sub, ← adj_diag] at e
  linear_combination (xm H).det * adj H i j * e + adj H i j * (-adj H l l * q k i j + adj H i j * q l k k + adj H k k * q l i j
    - adj H k j * q l i k - adj H i k * q l k j) - (xm H).det * pderiv l (adj H i j) * q k i j
    - (adj H k k * adj H i j - adj H i k * adj H k j) * q l i j - (xm H).det ^ 2 * z

theorem exists_fourth (hH : Rigid H) (i j k : ι) : ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  simpa using Finset.exists_mem_notMem_of_card_lt_card (s := {i, j, k}) (t := .univ)
    (Finset.card_le_three.trans_lt (hH.four.trans_eq Nat.card_eq_fintype_card))

theorem degreeOf_adj_ne (hH : Rigid H) (ij : i ≠ j) : degreeOf k (adj H i j) ≠ 0 ↔ k ≠ i ∧ k ≠ j := by
  refine ⟨fun h => ⟨fun e => h (by rw [e, degreeOf_adj_left]), fun e => h (by rw [e, degreeOf_adj_right])⟩, fun h z => ?_⟩
  obtain ⟨l, a, b, c⟩ := exists_fourth hH i j k
  exact log_ne hH ij h.1 h.2 a b c.symm (by simp [pderiv_of_degreeOf z])

theorem prime_adj (hH : Rigid H) (ij : i ≠ j) : Prime (adj H i j) := by
  obtain ⟨o, -, ho⟩ := exists_fourth hH i i j
  refine prime_of (fun _ => degreeOf_adj_le) ((degreeOf_adj_ne hH ij).2 ho) fun f g e d k l hk hl a b => ?_
  rw [degreeOf_adj_ne hH ij] at a b
  have kl : k ≠ l := by rintro rfl; exact (d k).elim hk hl
  refine log_ne hH ij a.1 a.2 b.1 b.2 kl ?_
  simp only [e, pderiv_mul, _root_.map_add, pderiv_swap _ kl, pderiv_of_degreeOf ((d k).resolve_left hk),
    pderiv_of_degreeOf ((d l).resolve_right hl), _root_.map_zero]
  ring

theorem adj_step (h : (xm G).det = (xm H).det) {c : K} (e : adj G i j = C c * adj H i j) (k) :
    adj G i k * adj G k j = C c * (adj H i k * adj H k j) := by
  have := pderiv_adj G k i j
  rw [e, pderiv_C_mul, adj_diag, h, ← adj_diag] at this
  linear_combination this - C c * pderiv_adj H k i j

theorem adj_mul_adj (h : (xm G).det = (xm H).det) (i k) : adj G i k * adj G k i = adj H i k * adj H k i := by
  simpa using adj_step (i := i) (j := i) h (c := 1) (by simp [adj_diag, h]) k

theorem gauge_of_dvd (hH : Rigid H) (h : (xm G).det = (xm H).det) (ij : i ≠ j) (d : adj H i j ∣ adj G i j) :
    ∃ d : ι → K, (∀ i, d i ≠ 0) ∧ G = gauge d H := by
  have a0 : ∀ i j, adj H i j ≠ 0 := fun i j z => by
    obtain rfl : i = j := by by_contra n; exact (prime_adj hH n).ne_zero z
    obtain ⟨k, n, -⟩ := exists_fourth hH i i i
    simpa [z, (prime_adj hH n).ne_zero, (prime_adj hH n.symm).ne_zero] using pderiv_adj H k i i
  have b0 : ∀ i j, adj G i j ≠ 0 := fun i j => left_ne_zero_of_mul ((adj_mul_adj h i j).trans_ne (mul_ne_zero (a0 _ _) (a0 _ _)))
  have dg : ∀ {i j u v k}, adj H i j ∣ adj G u v → degreeOf k (adj G u v) = 0 → degreeOf k (adj H i j) = 0 := by
    rintro i j u v k ⟨q, e⟩ z
    rw [e, degreeOf_mul_eq (a0 _ _) (right_ne_zero_of_mul (e ▸ b0 u v))] at z
    omega
  let P := fun i j => ∃ c ≠ 0, adj G i j = C c * adj H i j
  have ex : ∀ {i j}, i ≠ j → adj H i j ∣ adj G i j → P i j := fun {i j} ij d => eq_C_mul_of_dvd d (b0 _ _) fun k => by
    by_cases a : k = i; · simp [a, degreeOf_adj_left]
    by_cases b : k = j; · simp [b, degreeOf_adj_right]
    exact degreeOf_adj_le.trans (Nat.pos_of_ne_zero ((degreeOf_adj_ne hH ij).2 ⟨a, b⟩))
  have rf : ∀ i, P i i := fun i => ⟨1, one_ne_zero, by simp [adj_diag, h]⟩
  have st : ∀ {i j}, i ≠ j → P i j → ∀ k, P i k ∧ P k j := fun {i j} ij p k => by
    obtain rfl | a := eq_or_ne i k; · exact ⟨rf _, p⟩
    obtain rfl | b := eq_or_ne k j; · exact ⟨p, rf _⟩
    obtain ⟨c, -, e⟩ := p
    have d := Dvd.intro_left _ (adj_step h e k).symm
    exact ⟨ex a (((prime_adj hH a).dvd_or_dvd (dvd_of_mul_right_dvd d)).resolve_right fun d =>
        (degreeOf_adj_ne hH a).2 ⟨ij.symm, b.symm⟩ (dg d degreeOf_adj_right)),
      ex b (((prime_adj hH b).dvd_or_dvd (dvd_of_mul_left_dvd d)).resolve_left fun d =>
        (degreeOf_adj_ne hH b).2 ⟨a, ij⟩ (dg d degreeOf_adj_left))⟩
  have all : ∀ u v, P u v := fun u v => by
    obtain ⟨m, a, b, -⟩ := exists_fourth hH i u u
    exact (st b.symm (st a.symm (st ij (ex ij d) m).1 u).2 v).1
  choose c c0 hc using all
  have e : adj G * diagonal (fun u => C (c u i)) = diagonal (fun u => C (c u i)) * adj H := Matrix.ext fun u v => by
    rw [mul_diagonal, diagonal_mul]
    exact mul_right_cancel₀ (a0 v i) (by linear_combination adj_step h (hc u i) v - adj G u v * hc v i)
  have e := congrArg (xm G * · * xm H) e
  simp only [← Matrix.mul_assoc, adj, mul_adjugate] at e
  simp only [Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h] at e
  refine ⟨(c · i), (c0 · i), Matrix.ext fun u v => (eq_div_iff (c0 v i)).2 ?_⟩
  have e := Matrix.ext_iff.2 e u v
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at e
  simpa [xm_apply_eq_ite_add_C, apply_ite constantCoeff] using
    congrArg constantCoeff (mul_left_cancel₀ det_auxMatrix_ne_zero e).symm

theorem loewy_of_rigid (hH : Rigid H) (h : pminor G = pminor H) :
    ∃ d : ι → K, (∀ i, d i ≠ 0) ∧ (G = gauge d H ∨ G = gauge d Hᵀ) := by
  have h : (xm G).det = (xm H).det := by rw [det_xm_eq_poly_principalMinor, det_xm_eq_poly_principalMinor, h]
  obtain ⟨i, j, ij⟩ : Nontrivial ι := Finite.one_lt_card_iff_nontrivial.1 (by have := hH.four; omega)
  obtain d | d := (prime_adj hH ij).dvd_or_dvd ⟨_, adj_mul_adj h i j⟩
  · exact (gauge_of_dvd hH h ij d).imp fun _ a => ⟨a.1, .inl a.2⟩
  obtain ⟨d, d0, e⟩ := gauge_of_dvd (G := Gᵀ) hH (by rwa [xm_transpose_eq, det_transpose]) ij (by rwa [adj_transpose])
  refine ⟨d⁻¹, fun i => inv_ne_zero (d0 i), .inr (Matrix.ext fun u v => (congrFun₂ e v u).trans ?_)⟩
  simp only [gauge, of_apply, Pi.inv_apply, div_inv_eq_mul, transpose_apply]; ring

end ArtinSoluble.G.Minor
