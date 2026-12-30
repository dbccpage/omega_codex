import Gln.GaussianModel.Cohomology.State.Restriction.Slopes
import Gln.GaussianModel.Cohomology.State.Window

noncomputable section
namespace GaussianCohomology.State.Restrict
open RamanujanBound Variety GaussianFoundations.Laurent Formula Angles Window Finset
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {r L n s : ℕ} {X : Variety k} {S : X.System (Fin (r + 1))}

structure Acts (q : R) (H : Subring R) (e : ℕ → R) (φ : Poly k r →ₐ[k] R) (ρ : Ray.Alg S n →ₐ[k] R) : Prop where
  map_e {i : ℕ} : i ∈ Ioc 0 n → (∑ a ∈ Ioc 0 n, e a) * q * ρ ((Ray.univ S n).e i) = e i * q
  map_X (s : Fin (r + 1)) : (∑ a ∈ Ioc 0 n, e a) * q * ρ ((Ray.univ S n).x (.X s)) = (∑ a ∈ Ioc 0 n, e a) * φ (.X s) * (∑ a ∈ Ioc 0 n, e a) * q
  map_x {i j : ℕ} {p : Poly k r} : 0 < i → i + j ≤ n → p.IsHomogeneous j → e i * q * ρ ((Ray.univ S n).x p) = e i * φ p * q
  word (b) : ∃ y ∈ H, y * q = (∑ a ∈ Ioc 0 n, e a) * q * ρ b
  commute {y : R} : (∀ a ∈ H, Commute y (a * q)) → ∀ b, Commute y (ρ b)

theorem exists_acts [X.Projective] {q : R} {H : Subring R} {e : ℕ → R} {φ : Poly k r →ₐ[k] R} {α} (pos : 0 < n) (idem : OrthogonalIdempotents e)
    (next : ∀ t i, e t * φ (.X i) = φ (.X i) * e (t + 1)) (t : Truncates (k := k) (n := n) e (φ <| .X ·) α) (hc : ∀ c, algebraMap k R c ∈ H) (he : ∀ i, e i ∈ H)
    (hx : ∀ s, (∑ a ∈ Ioc 0 n, e a) * φ (.X s) * (∑ a ∈ Ioc 0 n, e a) ∈ H) (keep : ∀ a ∈ H, q * (a * q) = a * q)
    (eqn : ∀ i j (p : Poly k r), i + (j + 1) ≤ n → p.IsHomogeneous (j + 1) → p.aeval S.val = 0 → e i * φ p * q = 0) : ∃ ρ : Ray.Alg S n →ₐ[k] R, Acts q H e φ ρ := by
  obtain ⟨ε⟩ := Ray.nonempty_scalar (S := S) pos
  have mem : ∀ b, α b ∈ H := Truncates.induction (x := fun s => α ((Ray.univ _ n).x (.X s))) { t with map_x := by simp [← t.mul] } { H with algebraMap_mem' := hc } he
    fun s => by rw [t.map_x, t.one]; exact hx s
  have mul (a b) : α a * q * (α b * q) = α (a * b) * q := by rw [mul_assoc, keep _ (mem b), t.mul, mul_assoc]
  have ew (i) : e i * α 1 = if i ∈ Ioc 0 n then e i else 0 := by simp only [t.one, mul_sum, idem.mul_eq, sum_ite_eq]
  have val {i j} {p : Poly k r} (m : i ∈ Ioc 0 n) (h : p.IsHomogeneous j) : e i * α ((Ray.univ _ n).x p) = if i + j ≤ n then e i * φ p else 0 := by
    refine homogeneous_induction (P := fun j p => e i * α ((Ray.univ _ n).x p) = if i + j ≤ n then e i * φ p else 0) h (by simp [ew, mem_Ioc.1 m]) (by simp)
      (fun _ _ _ a b => by simp [mul_add, a, b, ite_add_ite]) (fun _ _ _ a => by simp [a]) fun j p s h a => ?_
    rw [map_mul, t.mul, ← mul_assoc, a, t.map_x, map_mul, ← mul_assoc (e i), mul_poly next h]
    by_cases l : i + j ≤ n
    · rw [ite_eq_left l, mul_assoc, ← mul_assoc (e _), ← mul_assoc (e _), ew, ite_eq_left (by grind), next, mul_assoc, ew]
      simp [mul_assoc, next, add_assoc]
    · rw [ite_eq_right l, ite_eq_right (by omega), zero_mul]
  obtain ⟨σ, h⟩ : ∃ σ : _ →ₐ[k] R, ∀ b, σ b = α b * q + ε (toAlg S n b) • (1 - α 1 * q) :=
    ⟨.ofLinearMap (.mulRight k q ∘ₗ α + (ε.comp (toAlg S n)).toLinearMap.smulRight (1 - α 1 * q)) (by simp)
      fun a b => by
        change α _ * q + ε (toAlg S n _) • (1 - α 1 * q) = (α a * q + ε (toAlg S n a) • (1 - α 1 * q)) * (α b * q + ε (toAlg S n b) • (1 - α 1 * q))
        simp only [map_mul (toAlg S n), map_mul ε, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul, one_mul, mul_one]; module, fun _ => rfl⟩
  let ρ : Ray S n R :=
  { e i := σ ((Ray.univ _ n).e i)
    x := σ.comp (Ray.univ _ n).x
    ortho := (Ray.univ _ n).ortho.map σ.toRingHom
    sum_e := by rw [← map_sum, Ray.sum_e, map_one]
    e_x _ _ := by simp [← map_mul, Ray.e_x]
    eqn {p j} a z := by
      rw [AlgHom.comp_apply, h, toAlg_x, (Ray.univ S n).eqn a z, map_zero, zero_smul, add_zero, ← one_mul ((Ray.univ _ n).x p), t.mul, t.one, sum_mul, sum_mul]
      refine sum_eq_zero fun i m => ?_
      rw [val m a]; split_ifs with l; exacts [eqn i j p l a z, zero_mul _] }
  have lift (b) : ρ.lift (toAlg S n b) = σ b := Ray.induction b (by simp [ρ]) (by simp [ρ]) (by simp +contextual) (by simp +contextual)
  have key (b) : α 1 * q * ρ.lift (toAlg S n b) = α b * q := by simp [lift, h, mul_add, mul_sub, mul]
  refine ⟨ρ.lift, fun m => ?_, fun s => ?_, fun {i j p} l l' a => ?_, (toAlg_surjective S).forall.2 fun b => ⟨_, mem b, t.one ▸ (key b).symm⟩,
    fun c => (toAlg_surjective S).forall.2 fun b => ?_⟩
  · rw [← t.one, ← toAlg_e, key, t.map_e m]
  · rw [← t.one, ← toAlg_x, key, t.map_x]
  · have m : i ∈ Ioc 0 n := by grind
    simpa only [← mul_assoc, ew, val m a, m, l', ite_true, toAlg_x] using congrArg (e i * ·) (key ((Ray.univ _ n).x p))
  · rw [lift, h]; exact (c _ (mem b)).add_right (((Commute.one_right _).sub_right (c _ (mem 1))).smul_right _)

theorem exists_truncates_from {v : ℕ → R} {x : Fin (r + 1) → R} (h : IsWindow L v x) (pos : 0 < n) (c : ℕ) : ∃ α, Truncates (k := k) (n := n) (fun i => v (c + i)) x α := by
  obtain ⟨u, e⟩ : ∃ u, u = 1 - ∑ t ∈ range c, v t := ⟨_, rfl⟩
  have uv (t) : u * v t = if t < c then 0 else v t := by simp [e, sub_mul, sum_mul, h.idem.mul_eq]; split_ifs <;> simp
  have vu (t) : v (c + t) * u = v (c + t) := by simp [e, mul_sub, mul_sum, h.idem.mul_eq]
  have zero (i) : ∀ t ≤ c, u * x i * v t = 0
    | 0, _ => by rw [mul_assoc, h.first, mul_zero]
    | t + 1, l => by rw [mul_assoc, ← h.next, ← mul_assoc, uv, ite_eq_left (by omega), zero_mul]
  have mid (i) : u * x i * u = u * x i := by nth_rw 2 [e]; rw [mul_sub, mul_sum, sum_eq_zero fun t m => zero i t (mem_range.1 m).le]; simp
  obtain ⟨α, t⟩ := exists_truncates (k := k) (L := L) (e := fun i => v (c + i)) (x := (u * x ·)) ⟨h.idem.embedding ⟨_, add_right_injective c⟩, fun _ => h.zero (by omega),
    fun t i => by rw [← mul_assoc, vu, mul_assoc, ← add_assoc, ← h.next, ← mul_assoc, uv, ite_eq_right (by omega)], fun i => zero i _ le_rfl,
    fun i j => by rw [Commute, SemiconjBy, ← mul_assoc, ← mul_assoc, mid, mid, mul_assoc, h.commute i j, mul_assoc]⟩ pos
  exact ⟨α, { t with map_x := fun s => by rw [t.map_x, ← mul_assoc, show α 1 * u = α 1 by simp only [t.one, sum_mul, vu]] }⟩

variable {K : GenericBundleRepresentationTester k R r L} {C : Complexes k r} {φ : Poly k r →ₐ[k] R}

theorem hom_mem (h : ∀ i, φ (.X i) = K.x i) : ∀ p, φ p ∈ ends K := algHom_mem (fun _ _ _ => (Algebra.commutes ..).symm) fun i => h i ▸ mem_ends K (K.commute_x · i)

theorem e_hom (h : ∀ i, φ (.X i) = K.x i) {p : Poly k r} {j} : p.IsHomogeneous j → ∀ a, K.e a * φ p = φ p * K.e (a + j) := mul_poly (by simp [h, K.homs.next])

theorem down_hom (h : ∀ i, φ (.X i) = K.x i) {p : Poly k r} {j} : p.IsHomogeneous j → ∀ a, K.down a * K.poly p = φ p * K.down (a + j) := mul_poly (by simp [h, K.x_down])

variable (S K C n s) in
structure Corner where
  le : r ≤ s
  top : s + 2 * n + C.D < L
  q : R
  idem : q * q = q
  ker (z : R) : z * q = 0 ↔ z ∈ cut K C s n
  keep {a : R} : a ∈ keeping (cut K C s n) → q * (a * q) = a * q
  φ : Poly k r →ₐ[k] R
  hom (i) : φ (.X i) = K.x i
  (ρ₁ ρ₂ : Ray.Alg S n →ₐ[k] R)
  left : Acts q (arrows K ⊓ keeping (cut K C s n)) (fun i => K.v (s + i + C.F.twist C.b)) K.poly ρ₁
  right : Acts q (ends K ⊓ .centralizer {∑ a ∈ Ioc 0 n, K.e a}) K.e φ ρ₂

theorem ortho_v (K : GenericBundleRepresentationTester k R r L) (s t) : OrthogonalIdempotents fun i => K.v (s + i + t) := K.arrows.idem.embedding ⟨(s + · + t), fun _ _ => by simp⟩

theorem nonempty_corner [X.Projective] (pos : 0 < n) (le : r ≤ s) (top : s + 2 * n + C.D < L)
    (eqn : ∀ (p : Poly k r) j, p.IsHomogeneous (j + 1) → p.aeval S.val = 0 → K.poly p ∈ rels K C) : Nonempty (Corner n s S K C) := by
  obtain ⟨q, idem, ker⟩ : ∃ q : R, q * q = q ∧ ∀ z, z * q = 0 ↔ z ∈ cut K C s n := by
    obtain ⟨p, a, b⟩ := exists_retraction_of_fg (Module.Finite.iff_fg.1 (definable_cut K C s n).finite)
    have e (z) : z * p 1 = p z := by simpa using (p.map_smul z 1).symm
    exact ⟨1 - p 1, IsIdempotentElem.one_sub ((e _).trans (b _ (a 1))), fun z => by rw [mul_sub, mul_one, e, sub_eq_zero]; exact ⟨fun e => e ▸ a z, fun m => (b z m).symm⟩⟩
  have keep {a} (m : a ∈ keeping (cut K C s n)) : q * (a * q) = a * q := by
    simpa [sub_mul, sub_eq_zero, mul_assoc] using (ker _).2 (m (q - 1) ((ker _).1 (by simp [sub_mul, idem])))
  obtain ⟨φ, hom⟩ := exists_poly k K.homs.commute
  obtain ⟨α, a⟩ := exists_truncates_from (k := k) K.arrows pos (s + C.F.twist C.b)
  obtain ⟨β, b⟩ := exists_truncates (k := k) K.homs pos
  have o := ortho_v K s (C.F.twist C.b)
  have next (t i) : K.v (s + t + C.F.twist C.b) * K.poly (.X i) = K.poly (.X i) * K.v (s + (t + 1) + C.F.twist C.b) := by rw [K.arrows.next]; congr 2; omega
  suffices (∃ ρ, Acts q _ _ K.poly ρ) ∧ ∃ ρ, Acts q _ K.e φ ρ from let ⟨⟨_, a⟩, _, b⟩ := this; ⟨le, top, q, idem, ker, keep, φ, hom, _, _, a, b⟩
  constructor
  · refine exists_acts (α := α) pos o next (by simpa only [add_right_comm s] using a)
      (fun c => ⟨scalar_mem K c, (definable_cut ..).keeps fun _ _ => (Algebra.commutes ..).symm⟩) (fun i => ⟨v_mem K _, fun z m => ?_⟩) (fun x => ⟨?_, fun z m => mem_cut.2 fun j l => ?_⟩)
      (fun _ m => keep m.2) fun i j p _ h z => (ker _).2 (mem_cut.2 fun _ _ => v_keeps K C _ _ (Submodule.smul_mem _ _ (eqn p j h z)))
    · exact (mem_cut_part (i := i) (by rw [mul_assoc, o.idem i])).2 (mem_cut.1 m i)
    · exact mul_mem (mul_mem (sum_mem fun _ _ => v_mem K _) (poly_mem K _)) (sum_mem fun _ _ => v_mem K _)
    · rw [mul_assoc, mul_assoc, sum_mul _ _ (K.v _)]; simp only [o.mul_eq, sum_ite_eq', l, ite_true, ← mul_assoc, mul_sum]
      exact v_keeps K C _ _ (keeps_of_commute K C (fun _ => ((Commute.all ..).map K.poly).eq) _ (sum_mem (mem_cut.1 m)))
  · have E := (K.homs.idem.isIdempotentElem_sum (s := Ioc 0 n)).eq
    have M : ∑ a ∈ Ioc 0 n, K.e a ∈ ends K := sum_mem fun _ _ => e_mem K _
    refine exists_acts (α := β) pos K.homs.idem (by simp [hom, K.homs.next]) (by simpa only [hom] using b)
      (fun c => by constructor <;> exact fun _ _ => (Algebra.commutes ..).symm) (fun i => ⟨e_mem K _, ?_⟩) (fun x => ⟨mul_mem (mul_mem M (hom_mem hom _)) M, ?_⟩)
      (fun _ m => keep ((definable_cut ..).keeps m.1)) fun i j p l h z => (ker _).2 (mem_cut.2 fun t m => ?_)
    · rintro _ rfl; simp only [mul_sum, sum_mul, K.homs.idem.mul_eq, sum_ite_eq, sum_ite_eq']
    · rintro _ rfl; simp only [← mul_assoc, E]; simp only [mul_assoc, E]
    · have c := mul_mem (e_mem K i) (hom_mem hom p) _ (v_mem K (s + t + C.F.twist C.b))
      refine (down_mem K C (t := s + t) (a := i + (j + 1)) (by have := C.F.twist_le C.b; grind) (by rw [mul_assoc, o.idem t]) ?_).1 ?_
      · rw [← c, e_hom hom h, mul_assoc, mul_assoc, K.homs.idem.idem _]
      · rw [← c, mul_assoc, mul_assoc, ← down_hom hom h]; simp only [← mul_assoc]; exact Submodule.smul_mem _ _ (eqn p j h z)

end GaussianCohomology.State.Restrict
