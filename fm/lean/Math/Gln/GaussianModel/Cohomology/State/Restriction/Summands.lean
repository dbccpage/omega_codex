import Gln.GaussianModel.Cohomology.State.Restriction.Syzygy
import Gln.GaussianModel.Cohomology.Formula.Basic

noncomputable section
namespace GaussianCohomology.State.Restrict
open GaussianFoundations.Laurent Formula Angles MvPolynomial Matrix Finset Pointwise
open Submodule (mem_span_singleton)
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {r L D n j t a : ℕ} {p : Poly k r} {f z : R}

@[elab_as_elim] theorem homogeneous_induction {P : ℕ → Poly k r → Prop} (h : p.IsHomogeneous j) (one : P 0 1) (zero : ∀ j, P j 0)
    (add : ∀ j p q, P j p → P j q → P j (p + q)) (smul : ∀ j (c : k) p, P j p → P j (c • p)) (mul : ∀ j p s, p.IsHomogeneous j → P j p → P (j + 1) (p * X s)) : P j p := by
  have e (j) : homogeneousSubmodule (Fin (r + 1)) k j = .span k (Set.range X ^ j) := by rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X, Submodule.span_pow]
  refine Submodule.span_induction (p := fun p _ => P j p) ?_ (zero j) (fun _ _ _ _ => add _ _ _) (fun _ _ _ => smul _ _ _) ((e j).le h)
  clear h; induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ]; rintro _ ⟨p, m, _, ⟨s, rfl⟩, rfl⟩; exact mul j p s ((e j).ge (Submodule.subset_span m)) (ih p m)

theorem mul_poly {R : Type} [Ring R] [Algebra k R] {v : ℕ → R} {φ ψ : Poly k r →ₐ[k] R} (next : ∀ t i, v t * ψ (X i) = φ (X i) * v (t + 1)) (h : p.IsHomogeneous j) (t : ℕ) : v t * ψ p = φ p * v (t + j) :=
  homogeneous_induction (P := fun j p => v t * ψ p = φ p * v (t + j)) h (by simp) (by simp) (by simp +contextual [mul_add, add_mul]) (by simp +contextual) fun _ _ _ _ e => by
    rw [map_mul, map_mul, ← mul_assoc, e, mul_assoc, next, mul_assoc, add_assoc]

theorem algHom_mem {H : Subring R} {φ : Poly k r →ₐ[k] R} (c : ∀ c, algebraMap k R c ∈ H) (x : ∀ i, φ (X i) ∈ H) (p) : φ p ∈ H := by
  induction p using MvPolynomial.induction_on with
  | C _ => rw [algHom_C]; exact c _
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | mul_X _ i a => rw [map_mul]; exact mul_mem a (x i)

abbrev shift (F : Resolution k r D) (h : t + D ≤ L) : Resolution k r L := { F with
  twist a := t + F.twist a
  twist_le a := (Nat.add_le_add_left (F.twist_le a) t).trans h
  homogeneous := by simpa using F.homogeneous }

variable (K : GenericBundleRepresentationTester k R r L) (C : Complexes k r)

abbrev arrows : Subring R := words K.z (.range (algebraMap k R))

abbrev ends : Subring R := .centralizer (arrows K)

theorem scalar_mem (c : k) : algebraMap k R c ∈ arrows K := Subring.subset_closure (.inr ⟨c, rfl⟩)

theorem v_mem (t) : K.v t ∈ arrows K := Subring.closure_mono Set.subset_union_left (K.v_mem t)

theorem poly_mem : ∀ p, K.poly p ∈ arrows K := algHom_mem (scalar_mem K) fun i => Subring.closure_mono Set.subset_union_left (K.poly_mem i)

theorem mem_ends (h : ∀ j, Commute (K.z j) f) : f ∈ ends K := fun _ m =>
  ((Subring.closure_le (t := .centralizer {f})).2 (by rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩) _ rfl; exacts [(h j).symm, (Algebra.commutes ..).symm]) m f rfl).symm

theorem e_mem (a) : K.e a ∈ ends K := mem_ends K (K.commute_e · a)

theorem v_poly {d : ℤ} (h : p ∈ forms k r d) {t t' : ℕ} (e : t + d = t') : K.v t * K.poly p = K.poly p * K.v t' := by
  obtain l | l := lt_or_ge d 0
  · simp [show p = 0 from (forms_neg l).le h]
  · lift d to ℕ using l
    rw [mul_poly K.arrows.next ((forms_nat d).le h), show t + d = t' by omega]

theorem v_entry (F : Resolution k r D) (t a b) : K.v (t + F.twist a) * K.poly (F.d n a b) = K.poly (F.d n a b) * K.v (t + F.twist b) :=
  v_poly K (F.homogeneous n a b) (by omega)

def rels : Submodule R R := .span R (.range fun a => K.poly (C.F.d 0 a C.b))

theorem mem_rels (y a) : y * K.poly (C.F.d 0 a C.b) ∈ rels K C := Submodule.smul_mem _ y (Submodule.subset_span ⟨a, rfl⟩)

theorem keeps_rels (h : ∀ a, K.poly (C.F.d 0 a C.b) * f ∈ rels K C) : f ∈ keeping (rels K C) :=
  (Submodule.span_le (p := pre (rels K C) f)).2 (Set.range_subset_iff.2 h)

theorem keeps_of_commute (h : ∀ p, K.poly p * f = f * K.poly p) : f ∈ keeping (rels K C) := keeps_rels K C fun _ => h _ ▸ mem_rels K C _ _

theorem v_keeps (t) : K.v (t + C.F.twist C.b) ∈ keeping (rels K C) := keeps_rels K C fun _ => v_entry K .. ▸ mem_rels K C _ _

theorem poly_mem_rels (h : p ∈ Ideal.span (.range (C.F.d 0 · C.b))) : K.poly p ∈ rels K C := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  simpa using sum_mem fun a _ => mem_rels K C _ a

theorem poly_down (p a) : K.poly p * K.down a = K.down a * K.poly p :=
  (algHom_mem (H := .centralizer {K.down a}) (fun _ _ _ => (Algebra.commutes ..).symm) (by rintro i _ rfl; exact (K.poly_down i a).symm) p _ rfl).symm

theorem down_mem (l : t + C.F.twist C.b + a ≤ L) (v : z * K.v (t + C.F.twist C.b) = z) (e : z * K.e a = z) : z * K.down a ∈ rels K C ↔ z ∈ rels K C := by
  refine ⟨fun h => ?_, keeps_of_commute K C (poly_down K · a) z⟩
  convert keeps_rels K C (f := K.v (t + a + C.F.twist C.b) * K.e 0 * K.up a) (fun g => ?_) _ h using 1
  · rw [← mul_assoc, ← mul_assoc, mul_assoc z, add_right_comm, ← K.v_down, mul_assoc z, mul_assoc (K.v _), K.down_e, mul_assoc, K.down_up l, ← mul_assoc, v, e]
  obtain c | c := lt_or_ge (C.F.twist C.b) (C.F.twist g)
  · simp [show C.F.d 0 g C.b = 0 from (forms_neg (by omega)).le (C.F.homogeneous 0 g C.b)]
  have comm (a) := e_mem K a _ (poly_mem K (C.F.d 0 g C.b))
  have : K.poly (C.F.d 0 g C.b) * (K.v (t + a + C.F.twist C.b) * K.e 0) = K.up a * K.poly (C.F.d 0 g C.b) * (K.v (t + C.F.twist C.b) * K.down a) := by
    rw [← mul_assoc, ← v_entry, mul_assoc, comm, ← mul_assoc, add_right_comm, ← K.up_down (by omega), mul_assoc, ← poly_down, ← mul_assoc, mul_assoc (K.up a), v_entry]
    simp only [mul_assoc]
  rw [← mul_assoc, this, mul_assoc, K.down_up l, ← mul_assoc]
  exact keeps_of_commute K C (fun p => e_mem K a _ (poly_mem K p)) _ (v_keeps K C t _ (mem_rels K C _ _))

variable {K} (c : f ∈ ends K)

def part : Grading (WindowAlgebraModule.self K.poly) where
  deg t := R ∙ if r ≤ t then K.v t.toNat * f else 0
  act_mem {p z s d t} h m e := by
    obtain ⟨y, rfl⟩ := mem_span_singleton.1 m
    obtain l | l := lt_or_ge d 0
    · simp [show p = 0 from (forms_neg l).le h]
    by_cases a : r ≤ s
    · refine mem_span_singleton.2 ⟨y * K.poly p, ?_⟩
      simp only [a, show r ≤ t by omega, ite_true, smul_eq_mul, WindowAlgebraModule.actSelf_apply, mul_assoc]
      rw [← c _ (poly_mem K p), ← mul_assoc (K.v _), v_poly K h (t' := t.toNat) (by omega), mul_assoc]
    · simp [a]

theorem deg_part {T : ℤ} (e : T = t) (l : r ≤ t) : (part c).deg T = R ∙ (K.v t * f) := by simp [part, e, l]

theorem mem_part {T : ℤ} (y : R) (e : T = t) (l : r ≤ t) : y * (K.v t * f) ∈ (part c).deg T := (deg_part c e l).ge (mem_span_singleton.2 ⟨y, rfl⟩)

variable (i : f * f = f)
include i

theorem absorb {T : ℤ} (h : z ∈ (part c).deg T) (e : T = t) : z * K.v t = z ∧ z * f = z := by
  obtain ⟨y, rfl⟩ := mem_span_singleton.1 h
  split_ifs <;> simp [e, mul_assoc, i, ← c _ (v_mem K t), ← mul_assoc (K.v t) (K.v t), (K.arrows.idem.idem t).eq]

theorem bounds_part {F : Resolution k r D} {u : F.ι n → R} (h : (part c).Chain F t u) (l : ∀ a : F.ι (n + 1), r ≤ t + F.twist a) (w : F.ι (n + 1) → R)
    (e : ∀ b, ∑ a, w a * (K.v (t + F.twist a) * K.poly (F.d n a b)) = u b) : (part c).Bounds F t u := by
  refine ⟨fun a => w a * (K.v (t + F.twist a) * f), fun a => mem_part c _ rfl (l a), funext fun b => ?_⟩
  rw [← (absorb c i (h b) (Nat.cast_add ..).symm).2, ← e]
  simp [WindowAlgebraModule.mat_apply, sum_mul, mul_assoc, c _ (poly_mem K _)]

theorem exact_part (F : Resolution k r D) (h : t + D ≤ L) (l : ∀ a : F.ι (n + 2), r ≤ t + F.twist a) : (part c).Exact F n t := fun u m z => by
  have v (a) := (absorb c i (m a) (Nat.cast_add ..).symm).1
  obtain ⟨w, e⟩ := K.exact (shift F h) n u v (z ▸ funext fun b => by simp [WindowAlgebraModule.mat_apply, vecMul, dotProduct, Resolution.value, ← mul_assoc, v])
  exact bounds_part c i m l w (congrFun e)

theorem nice_part {s : ℕ} (l : r ≤ s) : (part c).Nice C s L r (r + 2) where
  bot h := by simp [part, h.not_ge]
  koszul n t a := by
    rintro (b | b)
    · lift t to ℕ using by omega
      exact exact_part c i _ (by omega) fun a => by have := C.twist a; omega
    · exact Grading.exact_of_bot fun a => by have := C.twist a; omega
  flat n t a b := by
    lift t to ℕ using by omega
    exact exact_part c i _ (by omega) fun a => by omega

theorem bounds_iff (l : r ≤ t) (h : z ∈ (part c).deg (t + C.F.twist C.b)) : (part c).Bounds C.F t (fun _ : C.F.ι 0 => z) ↔ z ∈ rels K C := by
  refine ⟨fun ⟨w, _, e⟩ => ?_, fun m => ?_⟩
  · rw [← show _ = z from congrFun e C.b, WindowAlgebraModule.mat_apply]; exact sum_mem fun a _ => mem_rels K C _ a
  · obtain ⟨w, e⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 m
    refine bounds_part c i (fun b => by rwa [C.one b]) (fun _ => by omega) w fun b => ?_
    rw [C.one b, ← (absorb c i h (Nat.cast_add ..).symm).1, ← e]
    simp [sum_mul, mul_assoc, v_entry]

end GaussianCohomology.State.Restrict
