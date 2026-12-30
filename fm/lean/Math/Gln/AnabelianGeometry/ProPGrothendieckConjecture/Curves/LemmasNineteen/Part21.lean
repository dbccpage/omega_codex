import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open TensorProduct
theorem s1_nil (p : ℕ) [Fact p.Prime] (R T k : Type) [CommRing R] [CommRing T] [Algebra (ZMod p) R] [Algebra.FiniteType (ZMod p) R] [Algebra R T] [Algebra.FiniteType R T]
    [Field k] [CharP k p] [IsAlgClosed k] (x y : T) (h : ∀ f : T →+* k, f x = f y) : ∃ a, x ^ p ^ a = y ^ p ^ a := by
  let _ : Algebra (ZMod p) T := ((algebraMap R T).comp (algebraMap (ZMod p) R)).toAlgebra
  have : IsScalarTower (ZMod p) R T := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType (ZMod p) T := .trans (S := R) inferInstance inferInstance
  have : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := ZMod p)
  let _ := ZMod.algebra k p
  obtain ⟨n, hn⟩ : x - y ∈ (⊥ : Ideal T).radical := by
    rw [Ideal.radical_eq_jacobson]
    refine Ideal.mem_sInf.2 fun {m} hm => ?_
    have := hm.2
    let _ := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing (ZMod p) (T ⧸ m)
    let g : (T ⧸ m) →ₐ[ZMod p] k := IsAlgClosed.lift
    exact Ideal.Quotient.eq.1 (g.toRingHom.injective (h (g.toRingHom.comp (Ideal.Quotient.mk m))))
  rcases subsingleton_or_nontrivial T with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  have := charP_of_injective_ringHom (algebraMap (ZMod p) T).injective p
  exact ⟨n, sub_eq_zero.1 ((sub_pow_char_pow ..).symm.trans (pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hn))⟩
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
theorem s1_gen {c : Ideal B} (hc : c.IsRadical) (h1 : c ≠ ⊤) {t : B} (ht : t ⊗ₜ[R] (1 : B) = 1 ⊗ₜ t) : ∃ d r, algebraMap R B d ∉ c ∧ algebraMap R B d * t - algebraMap R B r ∈ c := by
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes (Ideal.comap_ne_top (algebraMap R B) h1)
  have := hP.1.1
  have L : ∀ y, (∀ e ∉ P, algebraMap R B e * y ∉ c) → ∃ Q : Ideal B, Q.IsPrime ∧ P = Q.comap (algebraMap R B) ∧ y ∉ Q := fun y hy => by
    obtain ⟨Q, q1, q2, q3⟩ := c.exists_le_prime_disjoint (P.primeCompl.map (algebraMap R B) ⊔ .powers y) (Set.disjoint_left.2 fun z m w => by
      obtain ⟨_, ⟨e, he, rfl⟩, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 w
      exact hy e he (hc ⟨n + 1, by convert c.mul_mem_right (algebraMap R B e ^ n * y) m using 1; ring⟩))
    have : Q.comap (algebraMap R B) ≤ P := fun e m => by_contra fun he => Set.disjoint_left.1 q3 m (Submonoid.mem_sup_left ⟨e, he, rfl⟩)
    exact ⟨Q, q1, le_antisymm (hP.2 ⟨inferInstance, Ideal.comap_mono q2⟩ this) this, fun m => Set.disjoint_left.1 q3 m (Submonoid.mem_sup_right (Submonoid.mem_powers y))⟩
  obtain ⟨Q, _, q, -⟩ := L 1 fun e he m => he (hP.1.2 (by simpa using m))
  obtain ⟨μ, m1, m2⟩ : ∃ μ : B →+ P.ResidueField, μ 1 = 1 ∧ ∀ (r : R) b, μ (r • b) = algebraMap _ _ r * μ b := by
    let _ := (Ideal.ResidueField.map P Q _ q).toAlgebra
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one P.ResidueField (one_ne_zero (α := Q.ResidueField))
    refine ⟨l.toAddMonoidHom.comp (algebraMap B Q.ResidueField), by simpa using hl, fun r b => ?_⟩
    change l (algebraMap B _ _) = _ * l (algebraMap B _ _)
    rw [Algebra.smul_def, map_mul, ← Ideal.ResidueField.map_algebraMap P Q _ q, ← smul_eq_mul (algebraMap R _ r), ← map_smul]; rfl
  obtain ⟨⟨r, d, hd⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ P)) (μ t)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  rw [mem_nonZeroDivisors_iff_ne_zero, ne_eq, Ideal.Quotient.eq_zero_iff_mem] at hd
  change μ t * algebraMap R _ d = algebraMap R _ r at e
  by_contra! H
  obtain ⟨Q', _, q', n⟩ := L (algebraMap R B d * t - algebraMap R B r) fun e he m => H (e * d) (e * r) (fun w => (this.mem_or_mem (hP.1.2 w)).elim he hd) (by
    simpa only [map_mul, mul_sub, mul_assoc] using m)
  let φ := Ideal.ResidueField.map P Q' _ q'
  have k := congrArg (liftAddHom ((AddMonoidHom.mul.comp (φ.toAddMonoidHom.comp μ)).compl₂ (algebraMap B Q'.ResidueField).toAddMonoidHom) fun (r : R) a b => by
    change φ (μ _) * algebraMap B _ b = φ (μ a) * algebraMap B _ _
    rw [m2, Algebra.smul_def, map_mul, map_mul, Ideal.ResidueField.map_algebraMap]; ring) ht
  change φ (μ t) * algebraMap B _ 1 = φ (μ 1) * algebraMap B _ t at k
  rw [m1, map_one, map_one, mul_one, one_mul] at k
  refine n (Ideal.algebraMap_residueField_eq_zero.1 ?_)
  rw [map_sub, map_mul, ← k, ← Ideal.ResidueField.map_algebraMap P Q' _ q', ← Ideal.ResidueField.map_algebraMap P Q' _ q', ← e, map_mul, mul_comm, sub_self]
theorem s1_holds : S1 := by
  intro p hp R B k _ _ _ _ _ _ _ _ s hs ht H
  classical
  rcases subsingleton_or_nontrivial B with _ | _
  · exact ⟨0, 0, Subsingleton.elim _ _⟩
  have := charP_of_injective_ringHom ((algebraMap R B).comp (algebraMap (ZMod p) R)).injective p
  have : Algebra.FiniteType R B := ⟨⟨{s}, by simpa using ht⟩⟩
  have : Algebra.FiniteType R (B ⊗[R] B) := .trans (S := B) inferInstance inferInstance
  obtain ⟨a, ha⟩ := s1_nil p R (B ⊗[R] B) k (s ⊗ₜ 1) (1 ⊗ₜ s) fun f => H (f.comp Algebra.TensorProduct.includeLeftRingHom) (f.comp Algebra.TensorProduct.includeRight.toRingHom) (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap])
  simp only [Algebra.TensorProduct.tmul_pow, one_pow] at ha
  let S : Subalgebra R B :=
    { carrier := {b | ∃ a r, b ^ p ^ a = algebraMap R B r}
      mul_mem' := fun {x y} ⟨a, r, e⟩ ⟨b, r', e'⟩ => ⟨a + b, r ^ p ^ b * r' ^ p ^ a, by rw [map_mul, map_pow, map_pow, ← e, ← e']; ring⟩
      add_mem' := fun {x y} ⟨a, r, e⟩ ⟨b, r', e'⟩ => ⟨a + b, r ^ p ^ b + r' ^ p ^ a, by rw [map_add, map_pow, map_pow, ← e, ← e', add_pow_char_pow]; ring⟩
      algebraMap_mem' := fun r => ⟨0, r, by simp⟩ }
  have rt : ∀ b n, b ^ p ^ n ∈ S → b ∈ S := fun b n ⟨a, r, e⟩ => ⟨n + a, r, by rw [← e, pow_add, pow_mul]⟩
  let c : Ideal B :=
    { carrier := {x | ∀ b, x * b ∈ S}
      add_mem' := fun hx hy b => by rw [add_mul]; exact add_mem (hx b) (hy b)
      zero_mem' := fun b => by rw [zero_mul]; exact zero_mem _
      smul_mem' := fun z x hx b => by rw [smul_eq_mul, mul_comm z, mul_assoc]; exact hx _ }
  have le : ∀ n, n ≤ p ^ n := fun n => (Nat.lt_pow_self hp.out.one_lt).le
  have hc : c.IsRadical := fun x ⟨n, m⟩ b => rt _ n (by
    rw [mul_pow, ← Nat.add_sub_of_le (le n), pow_add x, mul_assoc]; exact m _)
  by_contra N
  obtain ⟨d, r, n, m⟩ := s1_gen hc (fun e => N (show s ∈ S by simpa using (e.ge Submodule.mem_top : (1 : B) ∈ c) s)) ha
  have h1 : algebraMap R B d * s ∈ S := rt _ a (by
    have := mul_mem (pow_mem (S.algebraMap_mem d) (p ^ a - 1)) (add_mem (m 1) (S.algebraMap_mem r))
    rwa [mul_one, sub_add_cancel, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos), ← mul_pow] at this)
  obtain ⟨f, f1, f2⟩ := hs
  refine n (hc ⟨f.natDegree, fun b => ?_⟩)
  have hb : b ∈ Subalgebra.toSubmodule (Algebra.adjoin R {s}) := ht.ge Algebra.mem_top
  rw [← Submodule.span_range_natDegree_eq_adjoin f1 f2] at hb
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    rw [← Nat.sub_add_cancel (Finset.mem_range.1 hi).le, pow_add, mul_assoc, ← mul_pow]
    exact mul_mem (pow_mem (S.algebraMap_mem d) _) (pow_mem h1 _)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact S.smul_mem hx r
end ProPGrothendieck.CurveTowers.S
