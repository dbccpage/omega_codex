import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Points
import Gln.ForMathlib.Compatibility.Statements
noncomputable section
namespace ArtinSoluble.P.Honda
open Polynomial Filter Topology Phase Finset
variable {K Y Z : Type} [NormedField K] [IsUltrametricDist K]

inductive IsIntegralPolynomialLimit (S : Set (Y → K)) : (Y → K) → Prop
  | const {a : K} : ‖a‖ ≤ 1 → IsIntegralPolynomialLimit S fun _ => a
  | base {h} : h ∈ S → IsIntegralPolynomialLimit S h
  | add {h k} : IsIntegralPolynomialLimit S h → IsIntegralPolynomialLimit S k → IsIntegralPolynomialLimit S fun y => h y + k y
  | mul {h k} : IsIntegralPolynomialLimit S h → IsIntegralPolynomialLimit S k → IsIntegralPolynomialLimit S fun y => h y * k y
  | lim {u : ℕ → Y → K} {h : Y → K} : (∀ n, IsIntegralPolynomialLimit S (u n)) → (∀ y, Tendsto (u · y) atTop (𝓝 (h y))) → IsIntegralPolynomialLimit S h

namespace IsIntegralPolynomialLimit
variable {S : Set (Y → K)} {h k : Y → K}
theorem sub (a : IsIntegralPolynomialLimit S h) (b : IsIntegralPolynomialLimit S k) : IsIntegralPolynomialLimit S fun y => h y - k y := by
  simpa [sub_eq_add_neg] using a.add ((const (a := -1) (by simp)).mul b)

theorem comp (a : IsIntegralPolynomialLimit S h) {S' : Set (Z → K)} (φ : Z → Y) (hφ : ∀ s ∈ S, IsIntegralPolynomialLimit S' fun z => s (φ z)) : IsIntegralPolynomialLimit S' fun z => h (φ z) := by
  induction a with
  | const a => exact const a
  | base a => exact hφ _ a
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | lim _ t a => exact lim a fun _ => t _

theorem poly (a : IsIntegralPolynomialLimit S h) {P : K[X]} (hP : ∀ i, ‖P.coeff i‖ ≤ 1) : IsIntegralPolynomialLimit S fun y => P.eval (h y) := by
  have pw (n : ℕ) : IsIntegralPolynomialLimit S fun y => h y ^ n := by
    induction n with
    | zero => simpa using const (S := S) norm_one.le
    | succ n ih => simpa [pow_succ] using ih.mul a
  simp only [eval_eq_sum_range]
  induction P.natDegree + 1 with
  | zero => exact const (a := 0) (by simp)
  | succ n ih => simpa [sum_range_succ] using ih.add ((const (hP n)).mul (pw n))

theorem bound (a : IsIntegralPolynomialLimit S h) {ι : Type} (s : Finset ι) (y : ι → Y) (w : ι → K) {r : ℝ}
    (hw : ∀ m ∈ Submonoid.closure S, ‖∑ i ∈ s, m (y i) * w i‖ ≤ r) : ‖∑ i ∈ s, h (y i) * w i‖ ≤ r := by
  induction a generalizing w with
  | const a => rw [← mul_sum]; exact nmul a (by simpa using hw 1 (one_mem _))
  | base a => exact hw _ (Submonoid.subset_closure a)
  | add _ _ a b => simpa only [add_mul, sum_add_distrib] using norm_add_le_of_le_ultrametric₄ (a w hw) (b w hw)
  | mul _ _ a b =>
    simp only [mul_assoc]
    refine a _ fun m hm => ?_
    simp only [mul_left_comm (m _)]
    exact b _ fun m' hm' => by simpa [mul_assoc] using hw _ (mul_mem hm' hm)
  | lim _ t a => exact le_of_tendsto' (tendsto_finset_sum _ fun i _ => (t _).mul_const _).norm fun n => a n w hw
end IsIntegralPolynomialLimit

variable {p f : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] [IsDomain R] [CompleteSpace K] {E : IntegralType p f R K} {h : E.Pt → K}
instance : DecidableEq E.Pt := Classical.decEq _

abbrev ip (G : Finset E.Pt) (h : E.Pt → K) : K[X] := Lagrange.interpolate G IntegralType.Pt.c h

theorem eval_interpolationPolynomial {G : Finset E.Pt} {g} (hg : g ∈ G) : (ip G h).eval g.c = h g :=
  Lagrange.eval_interpolate_at_node h (fun _ _ _ _ => IntegralType.Pt.ext) hg

theorem coeff_interpolationPolynomial (G : Finset E.Pt) (h) (i) : (ip G h).coeff i = ∑ g ∈ G, h g * (Lagrange.basis G IntegralType.Pt.c g).coeff i := by simp

theorem interpolation_pow_coeff_le_and_error_le (G : Finset E.Pt) (k : ℕ) : (∀ i, ‖(ip G (IntegralType.Pt.c ^ k)).coeff i‖ ≤ 1) ∧
    ∀ x : E.Pt, ‖x.c ^ k - (ip G (IntegralType.Pt.c ^ k)).eval x.c‖ ≤ ∏ g ∈ G, ‖x.c - g.c‖ := by
  obtain ⟨O, hO⟩ : ∃ O : Subring K, ∀ x, x ∈ O ↔ ‖x‖ ≤ 1 := ⟨NormedField.valuation.integer, fun _ => .rfl⟩
  let c (x : E.Pt) : O := ⟨x.c, (hO _).2 x.lt.le⟩
  let N := Lagrange.nodal G c
  have key (x : E.Pt) : ‖x.c ^ k - ((X ^ k %ₘ N).map O.subtype).eval x.c‖ ≤ ∏ g ∈ G, ‖x.c - g.c‖ := by
    have h1 : ((X ^ k %ₘ N).map O.subtype).eval x.c = ((X ^ k %ₘ N).eval (c x)).1 := by rw [eval_map]; exact eval₂_hom O.subtype (c x)
    have h2 : ‖(N.eval (c x)).1‖ = ∏ g ∈ G, ‖x.c - g.c‖ := by simp [N, Lagrange.eval_nodal, c]
    rw [h1, modByMonic_eq_sub_mul_div]
    simpa [c] using nmul' h2.le ((hO _).1 ((X ^ k /ₘ N).eval (c x)).2)
  have : (X ^ k %ₘ N).map O.subtype = ip G (IntegralType.Pt.c ^ k) :=
    Lagrange.eq_interpolate_of_eval_eq _ (fun _ _ _ _ => IntegralType.Pt.ext)
      (degree_map_le.trans_lt ((degree_modByMonic_lt _ Lagrange.nodal_monic).trans_eq Lagrange.degree_nodal))
      fun g hg => (eq_of_norm_sub_le_zero ((key g).trans_eq (prod_eq_zero hg (by simp)))).symm
  rw [← this]
  exact ⟨fun i => by simp [← hO], key⟩

namespace IsIntegralPolynomialLimit
variable (a : IsIntegralPolynomialLimit {IntegralType.Pt.c} h)
include a

theorem coeff_le (G : Finset E.Pt) (i) : ‖(ip G h).coeff i‖ ≤ 1 := by
  rw [coeff_interpolationPolynomial]
  refine a.bound G (fun g => g) _ fun m hm => ?_
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hm
  rw [← coeff_interpolationPolynomial]; exact (interpolation_pow_coeff_le_and_error_le G k).1 i

theorem approx (G : Finset E.Pt) (x) : ‖h x - (ip G h).eval x.c‖ ≤ ∏ g ∈ G, ‖x.c - g.c‖ := by
  have e (h : E.Pt → K) : h x - (ip G h).eval x.c =
      ∑ i ∈ G.insertNone, h (i.getD x) * i.elim 1 fun g => -(Lagrange.basis G IntegralType.Pt.c g).eval x.c := by
    simp [eval_finset_sum, sub_eq_add_neg]
  rw [e]
  refine a.bound _ _ _ fun m hm => ?_
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hm
  rw [← e]; exact (interpolation_pow_coeff_le_and_error_le G k).2 x

theorem le_one (x) : ‖h x‖ ≤ 1 := by simpa using a.coeff_le {x} 0
theorem lip (x y) : ‖h x - h y‖ ≤ ‖x.c - y.c‖ := by simpa using a.approx {y} x

theorem schwarz {k} (b : IsIntegralPolynomialLimit {IntegralType.Pt.c} k) {G : Finset E.Pt} (e : ∀ g ∈ G, h g = k g) (x) : ‖h x - k x‖ ≤ ∏ g ∈ G, ‖x.c - g.c‖ :=
  norm_sub_le_trans_ultrametric₂ (a.approx G x) (by rw [norm_sub_rev, ip, Lagrange.interpolate_eq_of_values_eq_on _ _ e]; exact b.approx G x)

theorem two : IsIntegralPolynomialLimit {fun z : E.Pt × E.Pt => z.1.c, fun z => z.2.c} fun z => h (z.1 + z.2) := by
  refine a.comp (fun z : E.Pt × E.Pt => z.1 + z.2) ?_
  rintro _ rfl
  simp only [IntegralType.Pt.c_add]
  refine IsIntegralPolynomialLimit.lim (u := fun n (z : E.Pt × E.Pt) => E.ev ![z.1.c, z.2.c] (pol p f 1 n)) (fun n => ?_) fun z => E.tendsto_law 1 z.1.lt z.2.lt
  induction pol p f (1 : R) n using MvPolynomial.induction_on with
  | C r => simpa using const (E.le r)
  | add U V a b => simpa using a.add b
  | mul_X U i a => simp only [map_mul]; exact a.mul (base (by fin_cases i <;> simp))

theorem shift (y : E.Pt) : IsIntegralPolynomialLimit {IntegralType.Pt.c} fun x => h (x + y) :=
  a.two.comp (fun x => (x, y)) (by rintro _ (rfl | rfl); exacts [base rfl, const y.lt.le])
end IsIntegralPolynomialLimit

theorem norm_coeff_interpolationPolynomial_le_one {G : Finset E.Pt} (hG : ∀ x ∈ G, ∀ y ∈ G, x + y ∈ G ∧ h (x + y) = h x * h y) (j) : ‖(ip G h).coeff j‖ ≤ 1 := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.exists_max_image _ (‖·‖) (ip G h).finite_range_coeff (Set.range_nonempty _)
  rw [Set.forall_mem_range] at hi
  refine (hi j).trans ?_
  have a := (IsIntegralPolynomialLimit.base (S := {IntegralType.Pt.c (E := E)}) rfl).poly (P := C ((ip G h).coeff i)⁻¹ * ip G h) fun j => by
    rw [coeff_C_mul, norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ (hi j) (norm_nonneg _)
  let w g := (Lagrange.basis G IntegralType.Pt.c g).coeff i
  have e (h k : E.Pt → K) : ∑ z ∈ G ×ˢ G, h z.1 * k z.2 * (w z.1 * w z.2) = (ip G h).coeff i * (ip G k).coeff i := by
    rw [coeff_interpolationPolynomial, coeff_interpolationPolynomial, sum_mul_sum, sum_product]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  have := a.two.bound (G ×ˢ G) (fun z => z) (fun z => w z.1 * w z.2) (r := 1) fun m hm => by
    obtain ⟨k, l, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).1 hm
    exact (congrArg norm (e (IntegralType.Pt.c ^ k) (IntegralType.Pt.c ^ l))).trans_le (nmul ((interpolation_pow_coeff_le_and_error_le G k).1 i) ((interpolation_pow_coeff_le_and_error_le G l).1 i))
  refine (congrArg norm ((inv_mul_mul_self _).symm.trans ?_)).trans_le this
  rw [mul_assoc, ← e, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨h1, h2⟩ := hG _ (mem_product.1 hz).1 _ (mem_product.1 hz).2
  rw [eval_C_mul, eval_interpolationPolynomial h1, h2]; ring

theorem exists_char {G : ℕ → Finset E.Pt} (hm : Monotone G) {χ : ℕ → E.Pt → K} (hχ : ∀ m, ∀ x ∈ G m, χ (m + 1) x = χ m x)
    (hG : ∀ m, ∀ x ∈ G m, ∀ y ∈ G m, x + y ∈ G m ∧ χ m (x + y) = χ m x * χ m y)
    (h0 : ∀ x : E.Pt, Tendsto (fun m => ∏ g ∈ G m, ‖x.c - g.c‖) atTop (𝓝 0)) :
    ∃ e : E.Pt → K, IsIntegralPolynomialLimit {IntegralType.Pt.c} e ∧ (∀ x y, e (x + y) = e x * e y) ∧ ∀ m, ∀ g ∈ G m, e g = χ m g := by
  have a m := (IsIntegralPolynomialLimit.base (S := {IntegralType.Pt.c (E := E)}) rfl).poly (norm_coeff_interpolationPolynomial_le_one (hG m))
  choose e h1 h2 using fun x : E.Pt => exists_lim (u := fun m => (ip (G m) (χ m)).eval x.c) (b := fun m => ∏ g ∈ G m, ‖x.c - g.c‖)
    (fun _ _ h => prod_le_prod_of_subset_of_le_one₀ (hm h) (fun _ _ => norm_nonneg _) fun g _ _ => norm_sub_le_of_le_ultrametric₂ x.lt.le g.lt.le) (h0 x)
    fun m => (a (m + 1)).schwarz (a m) (fun g hg => by rw [eval_interpolationPolynomial hg, eval_interpolationPolynomial (hm m.le_succ hg), hχ m g hg]) x
  have he := IsIntegralPolynomialLimit.lim a h1
  have h3 m g (hg : g ∈ G m) : e g = χ m g := (eq_of_norm_sub_le_zero ((h2 g m).trans_eq (prod_eq_zero hg (by simp)))).trans (eval_interpolationPolynomial hg)
  have key y (h : ∀ m, ∀ g ∈ G m, e (y + g) = e y * e g) x : e (x + y) = e x * e y :=
    eq_of_norm_sub_le_zero (ge_of_tendsto' (h0 x) fun m =>
      (he.shift y).schwarz (he.mul (.const (he.le_one y))) (fun g hg => by rw [add_comm, h m g hg, mul_comm]) x)
  refine ⟨e, he, fun x y => key y (fun m g hg => key g (fun m' g' hg' => ?_) y) x, h3⟩
  replace hg := hm (le_max_left m m') hg
  replace hg' := hm (le_max_right m m') hg'
  rw [h3 _ _ hg, h3 _ _ hg', h3 _ _ (hG _ _ hg _ hg').1, (hG _ _ hg _ hg').2]
end ArtinSoluble.P.Honda
