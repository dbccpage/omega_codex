import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Node.Approximation
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.Main
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Node
open IsLocalRing Matrix Eis
variable {Λ A D U : Type} [CommRing Λ] [CommRing A] [CommRing D]

theorem isNode_of [IsLocalRing A] [IsDomain D] [Algebra A D] {p h : A} (X : M₂ A) (two : IsUnit (2 : A)) (prime : Prime (algebraMap A D p))
    (pow : ∃ e s, IsUnit s ∧ h = p ^ (e + 1) * s) (mem : ∀ i j, X i j ∈ maximalIdeal A)
    (gen : ∀ G : Ideal A, p ∈ G → (∀ i j, X i j ∈ G) → maximalIdeal A ≤ G)
    (det : algebraMap A D X.det = 0) (tr : algebraMap A D (X.trace + h) = 0)
    (ker : ∀ r, algebraMap A D p ∣ algebraMap A D r → r ∈ Ideal.span {X.det} ⊔ Ideal.span {p, X.trace})
    (reg : ∀ r, r * X.det ∈ Ideal.span {p, X.trace} → algebraMap A D p ∣ algebraMap A D r) :
    IsNode D p h (X - X.adjugate) := by
  have ht : (X - X.adjugate).trace = 0 := by simp [adjugate_fin_two, trace_fin_two, add_comm]
  have hd : -(X - X.adjugate).det = X.trace ^ 2 - 4 * X.det := by simp [adjugate_fin_two, trace_fin_two, det_fin_two]; ring
  have hT : algebraMap A D X.trace = -algebraMap A D h := by rw [map_add] at tr; linear_combination tr
  have hI : X.trace ∈ Ideal.span {p, X.trace} := Ideal.subset_span (by simp)
  refine ⟨two, prime, pow, ht, fun i j => sub_mem (mem i j) ?_, by simp [hd, det, hT], fun r hr => ?_, fun c hc => ?_⟩
  · rw [adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [-mem_maximalIdeal, mem]
  · have := gen (LinearMap.range (traceLinearMap (Fin 2) A A ∘ₗ LinearMap.mulLeft A (X - X.adjugate)) ⊔
      (Ideal.span {algebraMap A D p}).comap (algebraMap A D)) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) (fun i j => ?_) hr
    · obtain ⟨_, ⟨c, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 this
      exact ⟨c, by simpa [Ideal.mem_span_singleton] using hz⟩
    rw [← Ideal.unit_mul_mem_iff_mem _ two]
    refine Submodule.mem_sup.2 ⟨_, ⟨single j i 1, rfl⟩, (1 : M₂ A) i j * X.trace, Ideal.mul_mem_left _ _ ?_, ?_⟩
    · obtain ⟨e, s, -, rfl⟩ := pow
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, hT, dvd_neg]
      exact map_dvd _ ⟨p ^ e * s, by ring⟩
    · fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, trace_fin_two] <;> ring
  · generalize X - X.adjugate = ξ at ht hd hc
    obtain ⟨s, hs⟩ := (two.mul two).exists_left_inv
    choose w e he E using fun i j => Ideal.mem_span_singleton_sup.1 (ker _ (hc i j))
    refine ⟨of fun i j => -s * w i j, fun i j => reg _ ?_⟩
    have : (ξ * (ξ * c)) i j = (X.trace ^ 2 - 4 * X.det) * c i j := by rw [← mul_assoc, sq_eq ht, hd]; simp
    rw [mul_apply, Fin.sum_univ_two, ← E, ← E] at this
    convert sub_mem (Ideal.mul_mem_left _ (s * X.trace * c i j) hI)
      (add_mem (Ideal.mul_mem_left _ (s * ξ i 0) (he 0 j)) (Ideal.mul_mem_left _ (s * ξ i 1) (he 1 j))) using 1
    simp only [Matrix.sub_apply, mul_apply, Fin.sum_univ_two, of_apply]
    linear_combination s * this - c i j * X.det * hs

variable {S : Eis Λ U} {𝔶 𝔤 : Ideal Λ} {ψ : Λ →+* D} {γ γ' : U → D}

theorem mem_of_dvd (site : S.Site 𝔶 ψ) [h : 𝔤.IsPrime] (le : 𝔤 ≤ 𝔶) (hJ : S.J ≤ 𝔤) {r : Λ} (hr : (S.p : D) ∣ ψ r) : r ∈ 𝔤 :=
  let ⟨_, hs, e⟩ := site.generic r hr; (h.mem_or_mem (hJ e)).resolve_left fun h => hs (le h)

theorem p_mem : (S.p : Λ) ∈ S.J := Ideal.subset_span (by simp)

theorem dL_mem_of_mem_minimalPrimes_sing (node : 𝔶 ∈ S.sing.minimalPrimes) (a : U) : S.dL a ∈ 𝔶 := node.1.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩))

theorem not_principal (site : S.Site 𝔶 ψ) (nodal : S.Nodal 𝔶) {s s' T : Λ} (hT : (S.p : D) ∣ ψ T)
    (h : s * S.L ∈ Ideal.span {(S.p : Λ), T}) (h' : s' * S.L' ∈ Ideal.span {(S.p : Λ), T}) : (S.p : D) ∣ ψ (s * s') := by
  obtain ⟨𝔢, le, ⟨_, hJ, a, b, hab⟩, -⟩ := nodal.exists_good
  refine (site.prime.dvd_or_dvd ?_).resolve_right (mt (mem_of_dvd site le hJ) hab)
  rw [← Ideal.Quotient.eq_zero_iff_dvd] at hT ⊢
  have hp := Ideal.Quotient.mk_singleton_self (S.p : D)
  rw [map_natCast] at hp
  generalize Ideal.Quotient.mk (Ideal.span {(S.p : D)}) = π at hT ⊢
  have key {s L : Λ} (hL : ψ L = 0) (h : s * L ∈ Ideal.span {(S.p : Λ), T}) :
      ∃ β, ∀ a, β * π (ψ (S.der a T)) = π (ψ s) * π (ψ (S.der a L)) := by
    obtain ⟨α, β, e⟩ := Ideal.mem_span_pair.1 h
    exact ⟨π (ψ β), fun a => by simpa [hL, hT, hp] using congrArg (fun x => π (ψ (S.der a x))) e⟩
  obtain ⟨β, e⟩ := key site.mapL h
  obtain ⟨β', e'⟩ := key site.mapL' h'
  simp only [map_mul, map_sub, dL]
  linear_combination congrArg₂ (· * ·) (e b) (e' a) - congrArg₂ (· * ·) (e a) (e' b)

variable (S ψ) in
def Rel (𝔤 : Ideal Λ) (k : ℕ) (f g : D) : Prop := ∃ s ∉ 𝔤, ∃ s' ∉ 𝔤, (S.p : D) ^ (k + 1) ∣ ψ s * f - ψ s' * g

variable {k l : ℕ} {f g f' g' : D} {y z : Λ} {θ θ' : Dˣ}

theorem Rel.symm (h : Rel S ψ 𝔤 k f g) : Rel S ψ 𝔤 k g f := let ⟨s, hs, t, ht, e⟩ := h; ⟨t, ht, s, hs, dvd_sub_comm.1 e⟩

theorem Rel.refl [h : 𝔤.IsPrime] (f : D) : Rel S ψ 𝔤 k f f := ⟨1, h.one_notMem, 1, h.one_notMem, by simp⟩

theorem Rel.mono (h : Rel S ψ 𝔤 k f g) (hl : l ≤ k) : Rel S ψ 𝔤 l f g :=
  let ⟨s, hs, t, ht, e⟩ := h; ⟨s, hs, t, ht, (pow_dvd_pow _ (by omega)).trans e⟩

theorem Rel.trans [P : 𝔤.IsPrime] (h : Rel S ψ 𝔤 k f g) (h' : Rel S ψ 𝔤 k g g') : Rel S ψ 𝔤 k f g' := by
  obtain ⟨s, hs, t, ht, x, e⟩ := h
  obtain ⟨s', hs', t', ht', x', e'⟩ := h'
  exact ⟨_, P.mul_notMem hs hs', _, P.mul_notMem ht ht', ψ s' * x + ψ t * x', by
    simp only [map_mul]; linear_combination ψ s' * e + ψ t * e'⟩

theorem Rel.mul [P : 𝔤.IsPrime] (h : Rel S ψ 𝔤 k f g) (h' : Rel S ψ 𝔤 k f' g') : Rel S ψ 𝔤 k (f * f') (g * g') := by
  obtain ⟨s, hs, t, ht, x, e⟩ := h
  obtain ⟨s', hs', t', ht', x', e'⟩ := h'
  exact ⟨_, P.mul_notMem hs hs', _, P.mul_notMem ht ht', ψ s' * f' * x + ψ t * g * x', by
    simp only [map_mul]; linear_combination ψ s' * f' * e + ψ t * g * e'⟩

variable (S 𝔶 ψ) in
def Glued (y z : Λ) (k : ℕ) (γ : U → D) (θ : Dˣ) : Prop := ∃ c : Dˣ, ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 →
  (y ∉ 𝔤 → Rel S ψ 𝔤 k (γ a) c) ∧ (z ∉ 𝔤 → Rel S ψ 𝔤 k (γ a) (θ * c))

theorem Glued.mono (h : Glued S 𝔶 ψ y z k γ θ) (hl : l ≤ k) : Glued S 𝔶 ψ y z l γ θ :=
  h.imp fun _ h 𝔤 le g a ha => (h 𝔤 le g a ha).imp (fun h x => (h x).mono hl) fun h x => (h x).mono hl

theorem Glued.one : Glued S 𝔶 ψ y z k 1 1 := ⟨1, fun _ _ g _ _ => by have := g.prime; simp [Rel.refl]⟩

theorem Glued.mul (h : Glued S 𝔶 ψ y z k γ θ) (h' : Glued S 𝔶 ψ y z k γ' θ') : Glued S 𝔶 ψ y z k (γ * γ') (θ * θ') := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c * c', fun 𝔤 le g a ha => ?_⟩
  have := g.prime
  rw [Units.val_mul, Units.val_mul, mul_mul_mul_comm]
  exact ⟨fun x => ((h 𝔤 le g a ha).1 x).mul ((h' 𝔤 le g a ha).1 x), fun x => ((h 𝔤 le g a ha).2 x).mul ((h' 𝔤 le g a ha).2 x)⟩

theorem iso_of_glued (site : S.Site 𝔶 ψ) (cover : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → y ∉ 𝔤 ∨ z ∉ 𝔤) (h : ∀ k, Glued S 𝔶 ψ y z k γ θ)
    (h' : ∀ k, Glued S 𝔶 ψ y z k γ' θ) : S.Iso 𝔶 ψ γ γ' := fun k => by
  obtain ⟨c, h⟩ := h k
  obtain ⟨c', h'⟩ := h' k
  have hu (c : Dˣ) : ¬ (S.p : D) ∣ c := fun h => site.prime.not_unit (isUnit_of_dvd_unit h c.isUnit)
  refine ⟨c', c, hu _, hu _, fun 𝔤 le g a ha => ?_⟩
  have := g.prime
  obtain ⟨s, hs, t, ht, e⟩ : Rel S ψ 𝔤 k (c' * γ a) (c * γ' a) := by
    rcases cover 𝔤 le g with x | x
    · refine ((Rel.refl _).mul ((h 𝔤 le g a ha).1 x)).trans ?_
      convert (Rel.refl (c : D)).mul ((h' 𝔤 le g a ha).1 x).symm using 1; ring
    · refine ((Rel.refl _).mul ((h 𝔤 le g a ha).2 x)).trans ?_
      convert (Rel.refl (c : D)).mul ((h' 𝔤 le g a ha).2 x).symm using 1; ring
  exact ⟨s, hs, t, ht, by simpa only [mul_assoc] using (pow_dvd_pow _ k.le_succ).trans e⟩

theorem exists_factor (site : S.Site 𝔶 ψ) (nodal : S.Nodal 𝔶) (loc : ∀ x, ¬ (S.p : D) ∣ x → IsUnit x) (h : S.ModP ψ γ) :
    ∃ μ : Dˣ, ∀ a, (S.p : D) ∣ γ a - μ * ψ (S.dL a) := by
  obtain ⟨b, hb⟩ : ∃ b, ¬ (S.p : D) ∣ ψ (S.dL b) := by
    obtain ⟨𝔢, le, ⟨_, hJ, a, b, hab⟩, -⟩ := nodal.exists_good
    contrapose! hab
    exact sub_mem (𝔢.mul_mem_right _ (mem_of_dvd site le hJ (hab a))) (𝔢.mul_mem_right _ (mem_of_dvd site le hJ (hab b)))
  obtain ⟨w, hw⟩ := (loc _ hb).exists_left_inv
  have key (a) : (S.p : D) ∣ γ a - w * γ b * ψ (S.dL a) := by
    convert (h.prop a b).mul_left w using 1; linear_combination -γ a * hw
  obtain ⟨a, ha⟩ := h.ne
  exact ⟨(loc (w * γ b) fun h => ha (by simpa using (key a).add (h.mul_right (ψ (S.dL a))))).unit, key⟩

section factor
variable (site : S.Site 𝔶 ψ) {μ : Dˣ} (hμ : ∀ a, (S.p : D) ∣ γ a - μ * ψ (S.dL a))
include site hμ

theorem rel_of_sec (h : S.Sec 𝔶 ψ (k + 1) γ (μ * f)) {s r : Λ} (e : (S.p : D) ∣ ψ s * f - ψ r) (le : 𝔤 ≤ 𝔶) (g : S.Good 𝔤) {a : U}
    (ha : S.dL a ∉ 𝔤) (hr : r ∉ 𝔤) : Rel S ψ 𝔤 k (γ a) (μ * f) := by
  have P := g.prime
  obtain ⟨t, ht, v, h⟩ := h 𝔤 le g a ha
  refine Rel.symm ⟨t, ht, v, fun hv => P.mul_notMem ht hr ?_, h⟩
  refine (Submodule.sub_mem_iff_left _ (𝔤.mul_mem_left (s * S.dL a) hv)).1 (mem_of_dvd site le g.le ((Units.dvd_mul_left (u := μ)).1 ?_))
  convert ((((dvd_pow_self _ k.succ_ne_zero).trans h).mul_left (ψ s)).sub (e.mul_left (ψ t * μ))).add ((hμ a).mul_left (ψ s * ψ v)) using 1
  simp only [map_mul, map_sub]; ring

theorem glued_of_sec (h : S.Sec 𝔶 ψ (k + 1) γ (μ * f)) (h' : S.Sec 𝔶 ψ (k + 1) γ (μ * g)) (ef : (S.p : D) ∣ f - ψ y) (eg : (S.p : D) ∣ g - ψ z)
    (loc : ∀ x, ¬ (S.p : D) ∣ x → IsUnit x) (hy : ¬ (S.p : D) ∣ ψ y) {s : Λ} (hs : s ∉ 𝔶) (u v : Λ)
    (e : (S.p : D) ^ (k + 1) ∣ ψ (s * y + S.p * u) * g - θ * ψ (s * z + S.p * v) * f) : Glued S 𝔶 ψ y z k γ θ := by
  have := site.isPrime
  obtain ⟨f, rfl⟩ := loc f (by rwa [dvd_iff_dvd_of_dvd_sub ef])
  obtain ⟨w, hw⟩ := loc (ψ (s * y + S.p * u)) (by
    rw [map_add, map_mul, map_mul, map_natCast, dvd_add_left (dvd_mul_right _ _)]
    exact site.prime.not_dvd_mul (mt (mem_of_dvd site le_rfl site.le) hs) hy)
  refine ⟨w⁻¹ * (μ * f), fun 𝔤 le G a ha => ?_⟩
  have P := G.prime
  have nm {y : Λ} (u) (hy : y ∉ 𝔤) : s * y + S.p * u ∉ 𝔤 := by
    rw [Ideal.add_mem_iff_left _ (𝔤.mul_mem_right _ (G.le p_mem))]; exact P.mul_notMem (fun h => hs (le h)) hy
  refine ⟨fun x => (rel_of_sec site hμ h (s := 1) (by simpa using ef) le G ha x).trans ⟨1, P.one_notMem, _, nm u x, ?_⟩,
    fun x => (rel_of_sec site hμ h' (s := 1) (by simpa using eg) le G ha x).trans ⟨1, P.one_notMem, _, nm v x, ?_⟩⟩
  · rw [← hw]; simp
  · convert e.mul_left (μ * (w⁻¹ : Dˣ).1) using 1
    rw [← hw, map_one, Units.val_mul, Units.val_mul]
    linear_combination -(μ * g) * w.inv_mul

theorem not_iso_one (nodal : S.Nodal 𝔶) (sing : ∀ a, S.dL a ∈ 𝔶) (h : S.Ample 𝔶 ψ γ) : ¬ S.Iso 𝔶 ψ γ 1 := fun iso => by
  have P := site.isPrime
  obtain ⟨k, h⟩ := h 1 1
  obtain ⟨c, c', hc, hc', iso⟩ := iso (k + 1)
  obtain ⟨s, hs, Q, hQ, e⟩ := h c c' hc fun 𝔤 le g a ha => by
    obtain ⟨s, -, t, ht, e⟩ := iso 𝔤 le g a ha
    exact ⟨t, ht, s, by simpa [mul_assoc] using (pow_dvd_pow _ k.le_succ).trans (dvd_sub_comm.1 e)⟩
  obtain ⟨t, ht, r, e'⟩ := nodal.hartogs site (k := 1) (f := c * μ) hc' fun 𝔤 le g a ha => by
    obtain ⟨s, hs, t, -, e⟩ := iso 𝔤 le g a ha
    refine ⟨_, g.prime.mul_notMem hs ha, t, ?_⟩
    rw [pow_one]
    convert ((dvd_pow_self _ k.succ_ne_zero).trans e).sub ((hμ a).mul_left (ψ s * c)) using 1
    simp only [map_mul, Pi.one_apply]; ring
  have key (Q : MvPolynomial U Λ) (hQ : Q ∈ MvPolynomial.homogeneousSubmodule U Λ 1) : ∃ n ∈ 𝔶, (S.p : D) ∣ Q.eval₂ ψ γ - μ * ψ n := by
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hQ
    induction hQ using Submodule.span_induction with
    | mem _ h => obtain ⟨a, rfl⟩ := h; exact ⟨_, sing a, by simpa using hμ a⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h h' =>
      obtain ⟨n, hn, e⟩ := h
      obtain ⟨n', hn', e'⟩ := h'
      exact ⟨_, add_mem hn hn', by convert e.add e' using 1; simp; ring⟩
    | smul r _ _ h =>
      obtain ⟨n, hn, e⟩ := h
      exact ⟨_, 𝔶.mul_mem_left r hn, by convert e.mul_left (ψ r) using 1; simp [MvPolynomial.smul_eq_C_mul]; ring⟩
  obtain ⟨n, hn, en⟩ := key Q hQ
  rw [pow_one] at e e'
  refine P.mul_notMem hs ht ((Submodule.sub_mem_iff_left _ (𝔶.mul_mem_left r hn)).1
    (mem_of_dvd site le_rfl site.le ((site.prime.dvd_or_dvd ?_).resolve_left hc')))
  convert ((e.mul_left (ψ t)).add (en.mul_left (ψ t * c))).add (e'.mul_left (ψ n)) using 1
  simp only [map_mul, map_sub]; ring
end factor

end ArtinAllFields.EisensteinContinuation₃.Node
