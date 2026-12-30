import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
namespace Slices
open Set TensorProduct

variable {k A B ι : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

theorem mapsTo_span (D : Derivation k A A) {s : Set A} (h : MapsTo D s (Ideal.span s)) :
    MapsTo D (Ideal.span s) (Ideal.span s) := fun a ha => by
  induction ha using Submodule.span_induction with
  | mem a ha => exact h ha
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b hb h =>
    rw [smul_eq_mul, D.leibniz]
    exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ hb)

theorem exists_derivation_tensor (V : Derivation k A A) (D : Derivation k B B) :
    ∃ E : Derivation k (A ⊗[k] B) (A ⊗[k] B), ∀ a b, E (a ⊗ₜ b) = V a ⊗ₜ b + a ⊗ₜ D b := by
  refine ⟨.mk' (V.toLinearMap.rTensor B + D.toLinearMap.lTensor A) fun f h => ?_, fun _ _ => rfl⟩
  induction f with
  | add f f' e e' => simp only [add_mul, map_add, e, e', smul_eq_mul]; ring
  | tmul a b =>
    induction h with
    | add f f' e e' => simp only [mul_add, map_add, e, e', smul_eq_mul]; ring
    | tmul a' b' =>
      simp [mul_add, add_tmul, tmul_add, mul_comm a' a, mul_comm b' b]
      abel

variable [CharZero k]

variable (k) in
theorem exists_isPrime_mapsTo {I p : Ideal A} (hp : p.IsPrime) (h : I ≤ p) :
    ∃ q : Ideal A, q.IsPrime ∧ I ≤ q ∧ q ≤ p ∧ ∀ D : Derivation k A A, MapsTo D I I → MapsTo D q q := by
  obtain ⟨q, ⟨⟨hq, hI⟩, hmin⟩, hqp⟩ := Ideal.exists_minimalPrimes_le h
  refine ⟨q, hq, hI, hqp, fun D hD f hf => by_contra fun hDf => ?_⟩
  have key (n : ℕ) : ∀ u ∉ q, u * f ^ n ∉ I := by
    induction n with
    | zero => exact fun u hu h => hu (hI (by simpa using h))
    | succ n ih =>
      refine fun u hu h => ih (u * u * D f) (hq.mul_notMem (hq.mul_notMem hu hu) hDf) ?_
      refine ((I.restrictScalars k).smul_mem_iff (Nat.cast_add_one_ne_zero (R := k) n)).1 ?_
      convert sub_mem (I.mul_mem_left u (hD h)) (I.mul_mem_left (D u) h) using 1
      simp [Algebra.smul_def]; ring_nf
  obtain ⟨r, hr, hIr, hd⟩ := I.exists_le_prime_disjoint (q.primeCompl ⊔ .powers f) <| disjoint_right.2 fun a ha => by
    obtain ⟨u, hu, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 ha
    exact key n u hu
  exact disjoint_left.1 hd (hmin ⟨hr, hIr⟩ (fun a ha => by_contra fun h =>
    disjoint_left.1 hd ha (Submonoid.mem_sup_left h)) hf) (Submonoid.mem_sup_right (Submonoid.mem_powers f))

structure IsLeaf (E : ι → Derivation k A A) (p q : Ideal A) : Prop where
  isPrime : q.IsPrime
  le : q ≤ p
  mapsTo : ∀ i, MapsTo (E i) q q
  subset : ∀ s : Set A, s ⊆ p → (∀ i, MapsTo (E i) s s) → s ⊆ q

theorem exists_isLeaf (E : ι → Derivation k A A) {p : Ideal A} (hp : p.IsPrime) : ∃ q, IsLeaf E p q := by
  obtain ⟨q, hq, hI, hqp, h⟩ := exists_isPrime_mapsTo k hp
    (I := .span (⋃₀ {s : Set A | s ⊆ p ∧ ∀ i, MapsTo (E i) s s})) (Ideal.span_le.2 (sUnion_subset fun _ h => h.1))
  exact ⟨q, hq, hqp, fun i => h _ (mapsTo_span _ fun a ⟨s, hs, ha⟩ => Ideal.subset_span ⟨s, hs, hs.2 i ha⟩),
    fun s h₁ h₂ a ha => hI (Ideal.subset_span ⟨s, ⟨h₁, h₂⟩, ha⟩)⟩

omit [CharZero k] in
theorem IsLeaf.exists_eq {K F : Type} [Field K] [Field F] [Algebra K F] {E : ι → Derivation k A A} {ψ : A →+* K}
    {η : A →+* F} (h : IsLeaf E (RingHom.ker ψ) (RingHom.ker η)) (j : K → A) (hψ : ∀ c, ψ (j c) = c)
    (hη : ∀ c, η (j c) = algebraMap K F c) {D : ι → Derivation K F F} (hD : ∀ i a, D i (η a) = η (E i a)) {z : F}
    (hz : ∀ i, D i z = 0) (hf : ∃ a b, η b ≠ 0 ∧ η a = η b * z) : ∃ c, z = algebraMap K F c := by
  have key {z : F} {a b i} (hz : D i z = 0) (e : η a = η b * z) : η (E i a) = η (E i b) * z := by
    simp [← hD, e, hz, mul_comm]
  obtain ⟨b, ⟨a, e⟩, hb⟩ : ∃ b ∈ {b | ∃ a, η a = η b * z}, ψ b ≠ 0 := by
    by_contra! h₀
    obtain ⟨a, b, hb, e⟩ := hf
    exact hb (h.subset _ h₀ (fun i b ⟨a, e⟩ => ⟨_, key (hz i) e⟩) ⟨a, e⟩)
  set c := ψ a / ψ b
  have e' : η (a - b * j c) = η b * (z - algebraMap K F c) := by rw [map_sub, map_mul, e, hη, mul_sub]
  refine ⟨c, sub_eq_zero.1 ((mul_eq_zero.1 (e'.symm.trans ?_)).resolve_left fun h₀ => hb (h.le h₀))⟩
  refine h.subset {a | ∃ b, η a = η b * (z - algebraMap K F c)} (fun a' ⟨b', h'⟩ => ?_)
    (fun i a ⟨b, e⟩ => ⟨_, key (by simp [hz]) e⟩) ⟨b, e'⟩
  have : ψ (a' * b - b' * (a - b * j c)) = 0 :=
    h.le (show η _ = 0 by rw [map_sub, map_mul, map_mul, e', h']; ring)
  simpa [hψ, c, mul_div_cancel₀ _ hb, hb] using this

section transversal
variable [IsNoetherianRing A] (u : A →ₐ[k] k)

theorem exists_smul_mem {V : Derivation k A A} {E : Derivation k (A ⊗[k] B) (A ⊗[k] B)}
    (hE : ∀ a b, E (a ⊗ₜ b) = V a ⊗ₜ b) {J : Submodule A (A ⊗[k] B)} (hJ : MapsTo E J J) {y : A} (hy : u (V y) ≠ 0)
    {f : A ⊗[k] B} (hf : y • f ∈ J) : ∃ a, u a ≠ 0 ∧ a • f ∈ J := by
  have leibniz (a : A) (f : A ⊗[k] B) : E (a • f) = a • E f + V a • f := by
    simp [Algebra.smul_def a, Algebra.smul_def (V a), hE]; ring
  have h₁ (n : ℕ) : y ^ (n + 1) • E^[n] f ∈ J := by
    induction n with
    | zero => simpa
    | succ n ih =>
      convert sub_mem (J.smul_mem y (hJ ih)) (J.smul_mem ((n + 1) * V y) ih) using 1
      rw [Function.iterate_succ_apply', leibniz, V.leibniz_pow, Nat.add_sub_cancel]
      simp only [smul_eq_mul, nsmul_eq_mul]
      module
  obtain ⟨s, hs⟩ := f.exists_finset
  have h₂ : (Submodule.span A (range fun n => E^[n] f)).FG := by
    refine (Submodule.fg_span (s.finite_toSet.image fun p => (1 : A) ⊗ₜ[k] p.2)).of_le
      (Submodule.span_le.2 (range_subset_iff.2 fun n => ?_))
    have : E^[n] f = ∑ p ∈ s, V^[n] p.1 ⊗ₜ p.2 := by
      induction n with
      | zero => exact hs
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum, hE]
    rw [this]
    exact sum_mem fun p hp => tmul_eq_smul_one_tmul (R := k) (V^[n] p.1) p.2 ▸
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
  obtain ⟨t, ht, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 h₂
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ h ∈ t, y ^ N • h ∈ J := by
    refine Filter.Eventually.exists (f := .atTop) ((Filter.eventually_all_finset t).2 fun h hh => ?_)
    obtain ⟨n, rfl⟩ := ht hh
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
    rw [← Nat.sub_add_cancel hN, pow_add, mul_smul]
    exact J.smul_mem _ (h₁ n)
  by_contra! h₀
  obtain ⟨q, hq⟩ := exists_isLeaf (fun _ : Unit => V) (RingHom.ker_isPrime u)
  refine hy (hq.le (hq.mapsTo () (hq.isPrime.mem_of_pow_mem N (hq.subset {a | ∀ n, a • E^[n] f ∈ J}
    (fun a ha => by_contra fun h => h₀ a h (ha 0)) (fun _ a ha n => ?_) fun n => ?_))))
  · simpa only [leibniz, Function.iterate_succ_apply', add_sub_cancel_left] using sub_mem (hJ (ha n)) (ha (n + 1))
  · exact (Submodule.span_le (p := J.comap (LinearMap.lsmul A _ (y ^ N)))).2 hN (e ▸ Submodule.subset_span ⟨n, rfl⟩)

variable {O : Type} [CommRing O] [Algebra k O] (j : O →ₐ[k] B) (s : O →ₐ[k] k)

def Specializes (q : Ideal (A ⊗[k] B)) : Prop :=
  ∀ f, Algebra.TensorProduct.map (.id A A) j f ∈ q → Algebra.TensorProduct.productMap u s f = 0

variable {u j s}

theorem Specializes.exists_mem {q : Ideal (A ⊗[k] B)} (hq : Specializes u j s q) {V : Derivation k A A}
    {E : Derivation k (A ⊗[k] B) (A ⊗[k] B)} (hE : ∀ a b, E (a ⊗ₜ b) = V a ⊗ₜ b) (h : MapsTo E q q) {y : A}
    (h₀ : u y = 0) (hy : u (V y) ≠ 0) : Specializes u j s (.span (insert (y ⊗ₜ 1) q)) := by
  intro f hf
  set φ := Algebra.TensorProduct.map (.id A A) j
  rw [Ideal.mem_span_insert, Ideal.span_eq] at hf
  obtain ⟨g, z, hz, e⟩ := hf
  replace e : φ f = y • g + z := by rw [e, Algebra.smul_def, mul_comm]; rfl
  have hφ (f) : E (φ f) ∈ φ.toLinearMap.range := by
    induction f with
    | add f f' e e' => simpa only [map_add] using add_mem e e'
    | tmul a b => exact ⟨V a ⊗ₜ b, (hE _ _).symm⟩
  obtain ⟨a, ha, hg⟩ := exists_smul_mem u hE (J := φ.toLinearMap.range ⊔ q.restrictScalars A) (fun r hr => by
    obtain ⟨_, ⟨f, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hr
    rw [map_add]
    exact Submodule.add_mem_sup (hφ f) (h hz)) hy (f := g)
    (eq_sub_of_add_eq e.symm ▸ Submodule.sub_mem_sup ⟨f, rfl⟩ hz)
  obtain ⟨_, ⟨f', rfl⟩, z', hz', e'⟩ := Submodule.mem_sup.1 hg
  have := hq (a • f - y • f') (by
    convert add_mem (q.smul_of_tower_mem a hz) (q.smul_of_tower_mem y hz') using 1
    rw [map_sub, map_smul, map_smul]
    change φ f' + z' = _ at e'
    linear_combination (norm := module) a • e - y • e')
  simpa [Algebra.smul_def, h₀, ha] using this

theorem Specializes.exists_isPrime [Fintype ι] {q : Ideal (A ⊗[k] B)} (hq : Specializes u j s q)
    {V : ι → Derivation k A A} {E : ι → Derivation k (A ⊗[k] B) (A ⊗[k] B)} (hE : ∀ i a b, E i (a ⊗ₜ b) = V i a ⊗ₜ b)
    (h : ∀ i, MapsTo (E i) q q) {y : ι → A} (h₀ : ∀ i, u (y i) = 0) (hy : ∀ i, u (V i (y i)) ≠ 0)
    (hV : ∀ i l, i ≠ l → V i (y l) = 0) :
    ∃ p : Ideal (A ⊗[k] B), p.IsPrime ∧ q ≤ p ∧ Specializes u j s p ∧ ∀ i, y i ⊗ₜ 1 ∈ p := by
  classical
  have key (t : Finset ι) : ∃ I, q ≤ I ∧ Specializes u j s I ∧ (∀ i ∈ t, y i ⊗ₜ 1 ∈ I) ∧
      ∀ i ∉ t, MapsTo (E i) I I := by
    induction t using Finset.induction with
    | empty => exact ⟨q, le_rfl, hq, by simp, fun i _ => h i⟩
    | insert l t hl ih =>
      obtain ⟨I, h₁, h₂, h₃, h₄⟩ := ih
      have le : I ≤ .span (insert (y l ⊗ₜ 1) I) := fun _ h => Ideal.subset_span (.inr h)
      refine ⟨_, h₁.trans le, h₂.exists_mem (hE l) (h₄ l hl) (h₀ l) (hy l),
        (Finset.forall_mem_insert ..).2 ⟨Ideal.subset_span (.inl rfl), fun i hi => le (h₃ i hi)⟩,
        fun i hi => mapsTo_span _ ?_⟩
      rw [Finset.mem_insert, not_or] at hi
      rintro a (rfl | ha)
      · simp [hE, hV i l hi.1]
      · exact le (h₄ i hi.2 ha)
  obtain ⟨I, h₁, h₂, h₃, -⟩ := key .univ
  have := RingHom.ker_isPrime (Algebra.TensorProduct.productMap u s)
  obtain ⟨p, hp, hI, hd⟩ := I.exists_le_prime_disjoint
    ((RingHom.ker (Algebra.TensorProduct.productMap u s)).primeCompl.map (Algebra.TensorProduct.map (.id A A) j))
    (disjoint_left.2 fun _ ha ⟨f, hf, e⟩ => hf (h₂ f (e ▸ ha)))
  exact ⟨p, hp, h₁.trans hI, fun f hf => by_contra fun h => disjoint_left.1 hd hf ⟨f, h, rfl⟩,
    fun i => hI (h₃ i (Finset.mem_univ i))⟩

end transversal
end Slices
end MainClauses.AnabelianReciprocity.Forms.Moduli
