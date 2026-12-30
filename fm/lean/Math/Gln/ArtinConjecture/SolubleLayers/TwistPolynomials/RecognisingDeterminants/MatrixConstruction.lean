import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RecognisingDeterminants.MultiAffinePolynomials
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinSoluble.G.PrincipalMinorRecognition
open MvPolynomial

theorem exists_outer {R ι : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (M : ι → ι → R) {S : Finset ι}
    {o : ι} (ho : o ∈ S) (h0 : M o o ≠ 0) (h : ∀ i ∈ S, ∀ j ∈ S, M i j * M o o = M i o * M o j) :
    ∃ u v : ι → R, ∀ i ∈ S, ∀ j ∈ S, M i j = u i * v j := by
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid R) := inferInstance
  obtain ⟨u, hu, h1⟩ := Finset.extract_gcd (fun i => M i o) ⟨o, ho⟩
  obtain ⟨d0, u0⟩ := mul_ne_zero_iff.1 (hu o ho ▸ h0)
  have e : ∀ i ∈ S, ∀ j ∈ S, M o j * u i = u o * M i j := fun i hi j hj => mul_left_cancel₀ d0 (by
    linear_combination -h i hi j hj - M o j * hu i hi + M i j * hu o ho)
  have : ∀ j ∈ S, u o ∣ M o j := fun j hj => by
    have := (Finset.dvd_gcd (f := fun i => M o j * u i) fun i hi => ⟨_, e i hi j hj⟩).trans
      (Finset.gcd_mul_left' S u (M o j)).dvd
    rwa [h1, mul_one] at this
  choose! v hv using this
  exact ⟨u, v, fun i hi j hj => mul_left_cancel₀ u0 (by linear_combination -e i hi j hj + u i * hv j hj)⟩

variable {ι K L : Type} [Field K] [CharZero K] [Field L] {A B u : MvPolynomial ι K} {φ : MvPolynomial ι K →+* L}
  {i j k w y : ι}

structure Hyper (A : MvPolynomial ι K) (φ : MvPolynomial ι K →+* L) : Prop where
  ma : IsMultiAffine A
  ne : ∀ i, pderiv i A ≠ 0
  ker : ∀ f, φ f = 0 ↔ A ∣ f

namespace Hyper
variable (H : Hyper A φ)
include H

theorem eq_zero (h : φ B = 0) (hB : pderiv k B = 0) : B = 0 :=
  by_contra fun h0 => H.ne k (pderiv_eq_zero_of_dvd ((H.ker _).1 h) h0 hB)

theorem map_pderiv_ne_zero (k) : φ (pderiv k A) ≠ 0 := fun h => H.ne k (H.eq_zero h (H.ma.dd k))

theorem map_res (k B) : φ (res A k B) = φ B * φ (pderiv k A) := by simp [res, (H.ker A).2 dvd_rfl]

theorem eq_res (h : φ B = φ u * φ (pderiv k A)) (hB : pderiv k B = 0) (hu : degreeOf k u ≤ 1) : B = res A k u :=
  sub_eq_zero.1 (H.eq_zero (k := k) (by rw [map_sub, H.map_res, h, sub_self])
    (by rw [map_sub, hB, pderiv_res_eq_zero (H.ma k) hu, sub_self]))

theorem deg_le (h : φ B = φ u * φ (pderiv k A)) (hB : pderiv k B = 0) (hw : degreeOf w B ≤ 1) (hu : pderiv w u = 0) :
    degreeOf k u ≤ 1 := by
  have A0 : A ≠ 0 := fun e => H.ne k (by simp [e])
  obtain ⟨c, hc⟩ := (H.ker (B - u * pderiv k A)).1 (by simp [h])
  have cw : pderiv w c = 0 := by
    by_cases c0 : c = 0
    · simp [c0]
    have h1 : degreeOf w (A * c) ≤ 1 := deg_le_one (by simp [← hc, pderiv_pderiv_eq_zero_of_degreeOf_le_one hw, hu, (H.ma.pd k).dd])
    have h2 := mt pderiv_eq_zero_of_degreeOf_eq_zero (H.ne w)
    rw [degreeOf_mul_eq A0 c0] at h1
    exact pderiv_eq_zero_of_degreeOf_eq_zero (by omega)
  have e := congrArg (pderiv k) hc
  rw [map_sub, pderiv_mul, pderiv_mul, hB, H.ma.dd] at e
  replace e : (pderiv k u + c) * pderiv k A = -(A * pderiv k c) := by linear_combination -e
  have h1 : pderiv k u + c = 0 := H.eq_zero (k := w)
    ((mul_eq_zero_iff_right (H.map_pderiv_ne_zero k)).1 (by rw [← map_mul, e]; simp [(H.ker A).2 dvd_rfl]))
    (by rw [map_add, pderiv_pderiv_comm₂, hu, cw]; simp)
  have h2 : pderiv k c = 0 := by simpa [h1, A0] using e
  exact deg_le_one (by simpa [h2] using congrArg (pderiv k) h1)

end Hyper

def Indep (A : MvPolynomial ι K) (i j : ι) : Prop :=
  ∀ w y, w ≠ i → w ≠ j → y ≠ i → y ≠ j → y ≠ w → ∀ c : Fin 4 → MvPolynomial ι K, (∀ n, pderiv w (c n) = 0) →
    (∀ n, pderiv y (c n) = 0) →
    A * c 0 + pderiv i A * c 1 + pderiv j A * c 2 + pderiv j (pderiv i A) * c 3 = 0 → c = 0

structure Entry (i j : ι) (B : MvPolynomial ι K) : Prop where
  ma : IsMultiAffine B
  left : pderiv i B = 0
  right : pderiv j B = 0

theorem Entry.symm (h : Entry i j B) : Entry j i B := ⟨h.1, h.3, h.2⟩

theorem IsMultiAffine.entry (h : IsMultiAffine A) (i) : Entry i i (pderiv i A) := ⟨h.pd i, h.dd i, h.dd i⟩

structure Adj (A : MvPolynomial ι K) (φ : MvPolynomial ι K →+* L) (S : Finset ι) where
  N : ι → ι → MvPolynomial ι K
  (l m : ι → L)
  entry : ∀ i ∈ S, ∀ j ∈ S, Entry i j (N i j)
  diag : ∀ i ∈ S, N i i = pderiv i A
  one : ∀ i ∈ S, ∀ j ∈ S, φ (N i j) = l i * m j

namespace Adj
variable {S : Finset ι} (T : Adj A φ S) (H : Hyper A φ)

def transpose : Adj A φ S :=
  ⟨fun i j => T.N j i, T.m, T.l, fun i hi j hj => (T.entry j hj i hi).symm, T.diag,
    fun i hi j hj => (T.one j hj i hi).trans (mul_comm _ _)⟩

theorem map_pderiv_eq_mul (hi : i ∈ S) : φ (pderiv i A) = T.l i * T.m i := by rw [← T.diag i hi, T.one i hi i hi]

include H

theorem l_ne (hi : i ∈ S) : T.l i ≠ 0 := left_ne_zero_of_mul (T.map_pderiv_eq_mul hi ▸ H.map_pderiv_ne_zero i)

theorem m_ne (hi : i ∈ S) : T.m i ≠ 0 := T.transpose.l_ne H hi

theorem riccati_entry_mul_eq_res (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) : T.N i k * T.N k j = res A k (T.N i j) :=
  H.eq_res (by rw [map_mul, T.one i hi k hk, T.one k hk j hj, T.one i hi j hj, T.map_pderiv_eq_mul hk]; ring)
    (by simp [(T.entry i hi k hk).right, (T.entry k hk j hj).left]) ((T.entry i hi j hj).ma k)

theorem column {u : ι → MvPolynomial ι K} {c : L} (hc : c ≠ 0) (hu : ∀ i ∈ S, φ (u i) = T.l i * c)
    (hd : ∀ i ∈ S, u i ∣ phi A i w) (hw : w ∉ S) (hi : i ∈ S) (hj : j ∈ S) (ind : Indep A i j) :
    (∀ i ∈ S, u i ≠ 0 ∧ pderiv i (u i) = 0 ∧ pderiv w (u i) = 0 ∧ ∀ k ∈ S, degreeOf k (u i) ≤ 1) ∧
      ∀ y ∉ S, y ≠ w → ∃ i ∈ S, degreeOf y (u i) ≠ 0 := by
  have p0 (i) : phi A i w ≠ 0 := ne_zero_of_map (f := φ) (by rw [phi, H.map_res]; exact mul_ne_zero (H.map_pderiv_ne_zero _) (H.map_pderiv_ne_zero _))
  have u0 (i) (hi : i ∈ S) : u i ≠ 0 := ne_zero_of_map (f := φ) (hu i hi ▸ mul_ne_zero (T.l_ne H hi) hc)
  have ui (i) (hi : i ∈ S) : pderiv i (u i) = 0 := pderiv_eq_zero_of_dvd (hd i hi) (p0 i) (H.ma.phi_left i w)
  have uw (i) (hi : i ∈ S) : pderiv w (u i) = 0 := pderiv_eq_zero_of_dvd (hd i hi) (p0 i) (H.ma.phi_right i w)
  have key (i) (hi : i ∈ S) (k) (hk : k ∈ S) : degreeOf k (u i) ≤ 1 ∧ T.N i k * u k = res A k (u i) := by
    have h1 : φ (T.N i k * u k) = φ (u i) * φ (pderiv k A) := by
      rw [map_mul, T.one i hi k hk, hu i hi, hu k hk, T.map_pderiv_eq_mul hk]; ring
    have h2 : pderiv k (T.N i k * u k) = 0 := by simp [ui k hk, (T.entry i hi k hk).right]
    have h3 := H.deg_le h1 h2 (deg_le_one (by simp [uw k hk, (T.entry i hi k hk).ma.dd])) (uw i hi)
    exact ⟨h3, H.eq_res h1 h2 h3⟩
  refine ⟨fun i hi => ⟨u0 i hi, ui i hi, uw i hi, fun k hk => (key i hi k hk).1⟩, fun y hy ne => ?_⟩
  by_contra! h
  let c := ![pderiv j (u i) * pderiv i (u j), -(pderiv j (u i) * u j), -(u i * pderiv i (u j)), u i * u j]
  have free (z) (hz : ∀ i ∈ S, pderiv z (u i) = 0) (n) : pderiv z (c n) = 0 := by
    fin_cases n <;> simp [c, pderiv_pderiv_comm₂ z, hz i hi, hz j hj]
  refine mul_ne_zero (u0 i hi) (u0 j hj) (congrFun (ind w y (by grind) (by grind) (by grind) (by grind) ne c (free w uw)
    (free y fun i hi => pderiv_eq_zero_of_degreeOf_eq_zero (h i hi)) ?_) 3)
  have e1 := congrArg₂ (· * ·) (key i hi j hj).2 (key j hj i hi).2
  have e2 := T.riccati_entry_mul_eq_res H hi hi hj
  simp only [res, T.diag i hi] at e1 e2
  refine mul_left_cancel₀ (a := A) (fun e => H.ne i (by simp [e])) ?_
  simp only [c, Matrix.cons_val]
  linear_combination u i * u j * e2 - e1

include T in
theorem extend [DecidableEq ι] (hw : w ∉ S) {o o' : ι} (ho : o ∈ S) (ho' : o' ∈ S) (ind : Indep A o o') :
    Nonempty (Adj A φ (insert w S)) := by
  have hφ (i) (hi : i ∈ S) (j) (hj : j ∈ S) : φ (res A w (T.N i j)) = T.l i * T.m j * φ (pderiv w A) := by
    rw [H.map_res, T.one i hi j hj]
  have hr (i) (hi : i ∈ S) (j) (hj : j ∈ S) := pderiv_res_eq_zero (H.ma w) ((T.entry i hi j hj).ma w)
  have l0 := T.l_ne H ho
  have m0 := T.m_ne H ho
  have h0 := mul_ne_zero (mul_ne_zero l0 m0) (H.map_pderiv_ne_zero w)
  obtain ⟨u, v, e⟩ := exists_outer (fun i j => res A w (T.N i j)) ho (ne_zero_of_map (f := φ) (by rwa [hφ o ho o ho]))
    fun i hi j hj => sub_eq_zero.1 (H.eq_zero (k := w) (by simp only [map_sub, map_mul, hφ, hi, hj, ho]; ring)
      (by simp [hr, hi, hj, ho]))
  replace hφ (i) (hi : i ∈ S) (j) (hj : j ∈ S) : φ (u i) * φ (v j) = T.l i * T.m j * φ (pderiv w A) := by
    rw [← map_mul, ← e i hi j hj, hφ i hi j hj]
  obtain ⟨u0, v0⟩ := mul_ne_zero_iff.1 ((hφ o ho o ho).trans_ne h0)
  have hu (i) (hi : i ∈ S) : φ (u i) = T.l i * (φ (u o) / T.l o) := by
    rw [← mul_div_assoc, eq_div_iff l0]
    exact mul_right_cancel₀ v0 (by linear_combination T.l o * hφ i hi o ho - T.l i * hφ o ho o ho)
  have hv (i) (hi : i ∈ S) : φ (v i) = T.m i * (φ (v o) / T.m o) := by
    rw [← mul_div_assoc, eq_div_iff m0]
    exact mul_right_cancel₀ u0 (by linear_combination T.m o * hφ o ho i hi - T.m i * hφ o ho o ho)
  have hd (i) (hi : i ∈ S) : u i * v i = phi A i w := by rw [← e i hi i hi, T.diag i hi, phi]
  obtain ⟨U, U'⟩ := T.column H (div_ne_zero u0 l0) hu (fun i hi => Dvd.intro _ (hd i hi)) hw ho ho' ind
  obtain ⟨V, V'⟩ := T.transpose.column H (div_ne_zero v0 m0) hv (fun i hi => Dvd.intro_left _ (hd i hi)) hw ho ho' ind
  have deg (y i) (hi : i ∈ S) (j) (hj : j ∈ S) : degreeOf y (u i) + degreeOf y (v j) ≤ 2 := by
    rw [← degreeOf_mul_eq (U i hi).1 (V j hj).1, ← e i hi j hj]; exact H.ma.deg_res (T.entry i hi j hj).ma w y
  have ma (i) (hi : i ∈ S) (y) : degreeOf y (u i) ≤ 1 ∧ degreeOf y (v i) ≤ 1 := by
    by_cases hy : y ∈ S
    · exact ⟨(U i hi).2.2.2 y hy, (V i hi).2.2.2 y hy⟩
    by_cases ne : y = w
    · simp [ne, deg_zero (U i hi).2.2.1, deg_zero (V i hi).2.2.1]
    obtain ⟨a, ha, _⟩ := U' y hy ne
    obtain ⟨b, hb, _⟩ := V' y hy ne
    have := deg y i hi b hb
    have := deg y a ha i hi
    omega
  have mem {i} (h : i ∈ insert w S) : i = w ∨ i ∈ S ∧ i ≠ w :=
    (Finset.mem_insert.1 h).imp_right fun h => ⟨h, ne_of_mem_of_not_mem h hw⟩
  refine ⟨fun i j => if i = w then if j = w then pderiv w A else v j else if j = w then u i else T.N i j,
    fun i => if i = w then φ (v o) / T.m o else T.l i, fun i => if i = w then φ (u o) / T.l o else T.m i,
    fun i hi j hj => ?_, fun i hi => ?_, fun i hi j hj => ?_⟩
  · rcases mem hi with a | ⟨hi, a⟩ <;> rcases mem hj with b | ⟨hj, b⟩ <;> simp only [a, b, if_true, if_false]
    exacts [H.ma.entry w, ⟨fun y => (ma j hj y).2, (V j hj).2.2.1, (V j hj).2.1⟩,
      ⟨fun y => (ma i hi y).1, (U i hi).2.1, (U i hi).2.2.1⟩, T.entry i hi j hj]
  · rcases mem hi with a | ⟨hi, a⟩ <;> simp only [a, if_true, if_false]
    exact T.diag i hi
  · rcases mem hi with a | ⟨hi, a⟩ <;> rcases mem hj with b | ⟨hj, b⟩ <;> simp only [a, b, if_true, if_false]
    exacts [by field_simp; linear_combination -hφ o ho o ho, (hv j hj).trans (mul_comm _ _), hu i hi, T.one i hi j hj]

end Adj

theorem exists_adj [Fintype ι] [DecidableEq ι] (H : Hyper A φ) (ne : j ≠ i) (ind : Indep A i j)
    {P Q : MvPolynomial ι K} (e : phi A i j = P * Q) (hP : Entry i j P) (hQ : Entry i j Q) :
    Nonempty (Adj A φ .univ) := by
  suffices ∀ S : Finset ι, Nonempty (Adj A φ (S ∪ {i, j})) by
    simpa only [Finset.union_eq_left.2 (Finset.subset_univ _)] using this .univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have h0 := H.map_pderiv_ne_zero i
    have h1 := congrArg φ e
    rw [phi, H.map_res, map_mul] at h1
    refine ⟨fun a b => if a = b then pderiv a A else if a = i then P else Q,
      fun a => if a = i then 1 else φ Q / φ (pderiv i A), fun a => if a = i then φ (pderiv i A) else φ P, ?_, ?_, ?_⟩ <;>
      simp [ne, ne.symm, H.ma.entry, hP, hQ.symm, h0]
    field_simp
    linear_combination h1
  | insert w S _ ih =>
    rw [Finset.insert_union]
    by_cases hw : w ∈ S ∪ {i, j}
    · rwa [Finset.insert_eq_of_mem hw]
    · exact ih.some.extend H hw (by simp) (by simp) ind

theorem eq_zero_of_linear_differential_system (hA : constantCoeff A = 1) {s : Set (MvPolynomial ι K)} (h0 : ∀ f ∈ s, constantCoeff f = 0)
    (h : ∀ f ∈ s, ∀ k, A * pderiv k f ∈ Ideal.span s) : ∀ f ∈ s, f = 0 := by
  have st (k f) (hf : f ∈ Ideal.span s) : A * pderiv k f ∈ Ideal.span s := by
    induction hf using Submodule.span_induction with
    | mem f hf => exact h f hf k
    | zero => simp
    | add _ _ _ _ a b => simpa only [map_add, mul_add] using add_mem a b
    | smul a f hf ih =>
      rw [smul_eq_mul, pderiv_mul, mul_add, ← mul_assoc, mul_left_comm A a]
      exact add_mem (Ideal.mul_mem_left _ _ hf) (Ideal.mul_mem_left _ _ ih)
  suffices ∀ m f n, A ^ (n + 1) * f ∈ Ideal.span s → coeff m f = 0 from
    fun f hf => CompatibilityTheory.MvPolynomial.ext _ _ fun m => this m f 0 (Ideal.mul_mem_left _ _ (Ideal.subset_span hf))
  intro m
  induction m using WellFoundedLT.induction with | _ m ih
  intro f n hf
  by_cases hm : m = 0
  · have := Ideal.span_le (I := RingHom.ker constantCoeff) |>.2 h0 hf
    rw [hm, ← CompatibilityTheory.MvPolynomial.constantCoeff_eq]; simpa [hA] using this
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hm
  obtain ⟨m, rfl⟩ := exists_add_single hk
  have := ih m (CompatibilityTheory.lt_add_of_pos_right _ (pos_iff_ne_zero.2 (by simp))) (pderiv k f) (n + 1) (by
    convert sub_mem (st k _ hf) (Ideal.mul_mem_left _ ((n + 1) * pderiv k A) hf) using 1
    rw [pderiv_mul, pderiv_pow]; push_cast; ring)
  simpa [CompatibilityTheory.MvPolynomial.coeff_pderiv, Nat.cast_add_one_ne_zero] using this

open Matrix in
theorem Adj.exists_dvd [Fintype ι] [DecidableEq ι] (T : Adj A φ .univ) (H : Hyper A φ) (hA : constantCoeff A = 1) (o : ι) :
    ∃ G : Matrix ι ι K, A ∣ (1 + diagonal X * G.map C).det := by
  have m (i : ι) := Finset.mem_univ i
  let G : Matrix ι ι K := .of fun i j => constantCoeff (T.N i j)
  refine ⟨G, ?_⟩
  have hM (i j) : (1 + diagonal X * G.map C : Matrix ι ι (MvPolynomial ι K)) i j =
    C (if i = j then 1 else 0) + X i * C (G i j) := by simp [one_apply]
  generalize (1 + diagonal X * G.map C : Matrix ι ι (MvPolynomial ι K)) = M at hM
  let W (x : ι × ι) := ∑ l, T.N x.1 l * M l x.2 - A * C (G x.1 x.2)
  have key := eq_zero_of_linear_differential_system hA (s := Set.range W) (by
    rintro _ ⟨x, rfl⟩; simp [W, hM, hA, G]) (by
    rintro _ ⟨⟨i, j⟩, rfl⟩ k
    have mem (a x) := Ideal.mul_mem_left (Ideal.span (Set.range W)) a (Ideal.subset_span ⟨x, rfl⟩)
    convert sub_mem (mem (pderiv k A) (i, j)) (mem (T.N i k) (k, j)) using 1
    have e (l) : A * pderiv k (T.N i l * M l j) = pderiv k A * (T.N i l * M l j) - T.N i k * (T.N k l * M l j) +
        A * T.N i l * if l = k then C (G l j) else 0 := by
      have h1 : pderiv k (M l j) = if l = k then C (G l j) else 0 := by
        rw [hM, map_add, pderiv_C]; simp [Pi.single_apply]
      rw [pderiv_mul, h1, ← mul_assoc (T.N i k), T.riccati_entry_mul_eq_res H (m i) (m l) (m k), res]; ring
    simp only [W]
    rw [map_sub, map_sum, mul_sub, Finset.mul_sum]
    simp only [e]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_ite, mul_zero,
      Finset.sum_ite_eq', m, if_true, pderiv_mul, pderiv_C]
    ring)
  rw [← H.ker, RingHom.map_det, ← exists_vecMul_eq_zero_iff]
  refine ⟨fun l => φ (T.N o l), fun h => H.map_pderiv_ne_zero o (T.diag o (m o) ▸ congrFun h o), funext fun j => ?_⟩
  simpa [W, (H.ker A).2 dvd_rfl, vecMul, dotProduct] using congrArg φ (key _ ⟨(o, j), rfl⟩)

end ArtinSoluble.G.PrincipalMinorRecognition
