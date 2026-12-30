import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SlicePurityHypotheses
open Polynomial Charts
open G (ev Spec)
variable {ι Q σ R A Ω k : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q] [CommRing R] [CommRing A] [Field Ω] [Field k]

def line (a : Finset ι → R) (c : ι → R) : R[X] := ev (fun J => C (a J)) fun i => X * C (c i)
lemma eval₂_line (φ : R →+* A) (u) (a : Finset ι → R) (c) : (line a c).eval₂ φ u = ev (fun J => φ (a J)) fun i => u * φ (c i) := by
  rw [← coe_eval₂RingHom, line, G.map_ev]; simp only [coe_eval₂RingHom, eval₂_mul, eval₂_X, eval₂_C]
lemma eval_line (u) (a : Finset ι → R) (c) : (line a c).eval u = ev a fun i => u * c i := eval₂_line (.id R) u a c

lemma ev_ite (a : Finset ι → R) (S : Finset ι) (u : R) : ev a (fun i => if i ∈ S then u else 0) = ∑ J ∈ S.powerset, a J * u ^ J.card := by
  rw [← Finset.univ_inter S.powerset, ← Finset.sum_ite_mem]; simp [ev, Finset.prod_ite_zero, Finset.subset_iff]

def quad (a : Finset Q → R) (i j : Q) (u : R) : R := 1 + (a {i} + a {j}) * u + a {i, j} * u ^ 2
lemma ev_pair {a : Finset Q → R} (o : a ∅ = 1) {i j} (n : i ≠ j) (u) : ev a (fun q => if q ∈ ({i, j} : Finset Q) then u else 0) = quad a i j u := by
  rw [ev_ite, Finset.sum_powerset_insert (by simpa), show ({j} : Finset Q).powerset = {∅, {j}} by ext; simp]; simp [n, o, quad]; ring

lemma exists_skew {i j : Q} (h : i ≠ j) (n : k) : ∃ N : Matrix Q Q k, IsSkew id N ∧ (∀ q, pminor N {q} = 0) ∧ pminor N {i, j} = n ^ 2 := by
  refine ⟨.of fun a b => (if a = i then n else 0) - if b = i then n else 0, by simp [IsSkew], fun q => by simp [pminor, Matrix.det_unique], ?_⟩
  let e : Fin 2 ≃ ({i, j} : Finset Q) := .ofBijective ![⟨i, by simp⟩, ⟨j, by simp⟩] (by simp [Function.Bijective, Function.Injective, Function.Surjective, h, h.symm])
  rw [pminor, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]; simp [show (e 0).1 = i from rfl, show (e 1).1 = j from rfl, h.symm, sq]

lemma coupled {a : Finset Q → Ω} (h : ∀ N : Matrix Q Q k, IsSkew id N → Spec a (pminor N)) (two : (2 : k) ≠ 0) {i j} (n : i ≠ j) :
    a {i, j} ≠ 0 ∧ a {i, j} ≠ a {i} * a {j} ∧ 2 ^ 2 * a {i, j} ≠ (a {i} + a {j}) ^ 2 := by
  obtain ⟨N, s, z, o⟩ := exists_skew n (1 : k)
  exact ⟨by simpa [o] using h N s (.X {i, j}), by simpa [o, z, sub_eq_zero] using h N s (.X {i, j} - .X {i} * .X {j}),
    by
      have k := h N s (2 ^ 2 * .X {i, j} - (.X {i} + .X {j}) ^ 2)
      simpa [o, z, sub_eq_zero, two] using k⟩

def scaled (a : Finset ι → R) (π : ι → Q) (c : ι → R) : MvPolynomial Q R := ev (fun J => .C (a J)) fun i => .X (π i) * .C (c i)
lemma eval_scaled (u : Q → R) (a : Finset ι → R) (π c) : (scaled a π c).eval u = ev a fun i => u (π i) * c i := by rw [scaled, G.map_ev]; simp

def two (i j : Q) (x y : R) (q : Q) : R := if q = i then x else if q = j then y else 0
lemma ev_two {a : Finset Q → R} (o : a ∅ = 1) {i j} (n : i ≠ j) (x y) : ev a (two i j x y) = 1 + a {i} * x + y * (a {j} + a {i, j} * x) := by
  trans ev (fun J => a J * ∏ q ∈ J, two i j x y q) fun q => if q ∈ ({i, j} : Finset Q) then 1 else 0
  · simp only [ev, mul_assoc, ← Finset.prod_mul_distrib]; congr! 3; simp +contextual [two]
  rw [ev_pair (by simpa) n]; simp [quad, two, n, n.symm]; ring

def Off (a : Finset Q → Ω) (i j : Q) (P : MvPolynomial Q Ω) : Prop := ∀ᶠ x in .cofinite, ∀ y, ev a (two i j x y) = 0 → P.eval (two i j x y) ≠ 0

section
variable {a : Finset Q → Ω} {i j : Q} (o : a ∅ = 1) (ne : i ≠ j) (cp : a {i, j} ≠ a {i} * a {j}) {P : MvPolynomial Q Ω}
include o ne cp
lemma off_of {x y} (z : ev a (two i j x y) = 0) (h : P.eval (two i j x y) ≠ 0) : Off a i j P := by
  obtain ⟨F, n, e⟩ : ∃ (F : Polynomial Ω) (n : ℕ), ∀ x y, ev a (two i j x y) = 0 → F.eval x = P.eval (two i j x y) * (a {j} + a {i, j} * x) ^ n := by
    clear h
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨C c, 0, by simp⟩
    | add _ _ f h =>
      obtain ⟨F, m, f⟩ := f; obtain ⟨H, n, h⟩ := h
      exact ⟨F * (C (a {j}) + C (a {i, j}) * X) ^ n + H * (C (a {j}) + C (a {i, j}) * X) ^ m, m + n, fun x y z => by simp [f x y z, h x y z]; ring⟩
    | mul_X _ q f => ?_
    obtain ⟨F, n, f⟩ := f
    simp only [map_mul, MvPolynomial.eval_X, two]; split_ifs
    · exact ⟨F * X, n, fun x y z => by simp [f x y z]; ring⟩
    · exact ⟨-F * (1 + C (a {i}) * X), n + 1, fun x y z => by simp [f x y z, eq_neg_of_add_eq_zero_left ((ev_two o ne x y).symm.trans z)]; ring⟩
    exact ⟨0, 0, by simp⟩
  have F0 := (e x y z).trans_ne (mul_ne_zero h (pow_ne_zero _ fun d => cp (by rw [ev_two o ne, d] at z; linear_combination a {i, j} * z - a {i} * d)))
  exact (finite_setOf_isRoot (p := F) (by rintro rfl; simp at F0)).eventually_cofinite_notMem.mono fun x n y z => left_ne_zero_of_mul ((e x y z).symm.trans_ne n)

lemma off_scaled [IsAlgClosed Ω] {V : ValuationSubring Ω} (n : a {i, j} ∉ V) {b : Finset ι → Ω} (b1 : b ∅ = 1) (hb : ∀ J, b J ∈ V) (π) {c : ι → Ω} (hc : ∀ i, c i ∈ V) :
    Off a i j (scaled b π c) := by
  obtain ⟨z, m, e⟩ : ∃ z ∉ V, z * (-a {i} - a {j} - z) = a {i, j} := by
    obtain ⟨z, r⟩ := IsAlgClosed.exists_root _ ((degree_quadratic (b := a {i} + a {j}) (c := a {i, j}) one_ne_zero).trans_ne (by decide))
    have e : z * (-a {i} - a {j} - z) = a {i, j} := by simp at r; linear_combination -r
    by_cases m : z ∈ V
    exacts [⟨-a {i} - a {j} - z, fun h => n (e ▸ mul_mem m h), by linear_combination e⟩, ⟨z, m, e⟩]
  have z0 : z ≠ 0 := fun h => m (h ▸ zero_mem _)
  obtain ⟨v, mx⟩ := V.mem_nonunits_iff_exists_mem_maximalIdeal.1 (V.inv_mem_nonunits_iff.2 (.inr m))
  refine off_of o ne cp (x := z⁻¹) (y := z⁻¹) (by rw [ev_two o ne, ← e]; field_simp; ring) fun h => ?_
  lift b to Finset ι → V using hb
  lift c to ι → V using hc
  have k : (ev b fun l => two i j ⟨_, v⟩ ⟨_, v⟩ (π l) * c l) = 0 := V.subtype_injective <| by
    rw [map_zero, ← h, G.map_ev, eval_scaled]; congr 1; funext l; simp only [two]; split_ifs <;> rfl
  have r (q) : IsLocalRing.residue V (two i j ⟨_, v⟩ ⟨_, v⟩ q) = 0 := by rw [IsLocalRing.residue_eq_zero_iff, two]; split_ifs; exacts [mx, mx, zero_mem _]
  have k := congrArg (IsLocalRing.residue V) k
  rw [G.map_ev] at k; simp [r, ← Pi.zero_def, G.ev_at_zero, show b ∅ = 1 from Subtype.ext b1] at k

lemma exists_simple [Infinite Ω] (h : Off a i j P) :
    ∃ (t y : Q → Ω) (F : Polynomial Ω), ev a t = 0 ∧ F.coeff 1 ≠ 0 ∧ ∀ u : Ω, ev a (t + u • y) * P.eval (t + u • y) = F.eval u := by
  obtain ⟨x, h, n⟩ := (Filter.Eventually.and h (Filter.eventually_cofinite_ne (-a {j} / a {i, j}))).exists
  have d : a {j} + a {i, j} * x ≠ 0 := fun e => n (eq_div_of_mul_eq (fun z => cp (by simp [z] at e; simp [z, e])) (by linear_combination e))
  obtain ⟨y, z⟩ : ∃ y, ev a (two i j x y) = 0 := ⟨-(1 + a {i} * x) / (a {j} + a {i, j} * x), by rw [ev_two o ne, div_mul_cancel₀ _ d, add_neg_cancel]⟩
  obtain ⟨F, e⟩ : ∃ F : Polynomial Ω, ∀ u, F.eval u = P.eval (two i j x (y + u)) := ⟨MvPolynomial.aeval (two i j (C x) (C y + X)) P, fun u =>
    (MvPolynomial.comp_aeval_apply _ (aeval u) P).trans (congrArg (MvPolynomial.eval · P) (funext fun q => by simp only [two]; split_ifs <;> simp))⟩
  refine ⟨_, two i j 0 1, C (a {j} + a {i, j} * x) * F * X, z, ?_, fun u => ?_⟩
  · rw [coeff_mul_X, coeff_C_mul, coeff_zero_eq_eval_zero, e, add_zero]; exact mul_ne_zero d (h y z)
  rw [show two i j x y + u • two i j 0 1 = two i j x (y + u) by ext; simp only [Pi.add_apply, Pi.smul_apply, two]; split_ifs <;> simp, ← e]
  rw [ev_two o ne] at z ⊢; simp; linear_combination F.eval u * z
end

lemma top_free [Infinite Ω] {O : ValuationSubring Ω} (red : O →+* k) (unit : ∀ a, IsUnit a ↔ red a ≠ 0) (A : Bool → Finset ι → Ω) (S : Finset ι) (d : Bool → k)
    (d0 : d true ≠ 0) (ne : d true ≠ d false) (h : ∀ t, ∃ F : O[X], (∀ u, ev (A t) (fun i => if i ∈ S then u else 0) = F.eval₂ (algebraMap O Ω) u) ∧
      F.map red = (C (d t) * X + C 1) ^ S.card) : A true S ≠ 0 ∧ ∀ u, ∃ t, ev (A t) (fun i => if i ∈ S then u else 0) ≠ 0 := by
  choose F e r using h
  have inj : Function.Injective (algebraMap O Ω) := Subtype.val_injective
  have m : (F true).map (algebraMap O Ω) = ∑ J ∈ S.powerset, C (A true J) * X ^ J.card := Polynomial.funext fun u => by
    rw [eval_map, ← e, ev_ite]; simp [eval_finset_sum]
  have u : IsUnit ((F true).coeff S.card) := by
    have c := coeff_pow_of_natDegree_le (m := S.card) (natDegree_linear_le (a := d true) (b := 1))
    rw [mul_one] at c; rw [unit, ← coeff_map, r, c]; simp [d0, coeff_one]
  refine ⟨fun z => (u.map (algebraMap O Ω)).ne_zero ?_, fun x => not_forall.1 fun z => ?_⟩
  · rw [← coeff_map, m, finset_sum_coeff]
    exact Finset.sum_eq_zero fun J h => (coeff_C_mul_X_pow ..).trans (ite_eq_right_iff.2 fun e => by rwa [Finset.eq_of_subset_of_card_le (Finset.mem_powerset.1 h) e.le])
  have le : (F true).natDegree ≤ S.card := by
    rw [← natDegree_map_eq_of_injective inj, m]
    exact natDegree_sum_le_of_forall_le _ _ fun J h => (natDegree_C_mul_X_pow_le ..).trans (Finset.card_le_card (Finset.mem_powerset.1 h))
  simp only [e] at z
  obtain ⟨c, hc⟩ := u.exists_left_inv
  obtain ⟨x, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (x := x)).1
    ⟨C c * F true, monic_of_natDegree_le_of_coeff_eq_one _ ((natDegree_C_mul_le ..).trans le) (by simpa), by simp [z]⟩
  have z (t) : d t * red x + 1 = 0 := by
    have o : ((F t).map red).eval (red x) = 0 := by rw [eval_map, eval₂_hom, inj (a₂ := 0) ((eval₂_hom ..).symm.trans (z t)), map_zero]
    simp [r] at o; exact o.1
  exact ne (by linear_combination d true * z false - d false * z true)
end ArtinSoluble.L.SliceTheory.SlicePurityHypotheses
