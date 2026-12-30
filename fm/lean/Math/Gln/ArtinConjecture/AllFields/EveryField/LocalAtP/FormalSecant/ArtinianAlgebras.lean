import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.Defs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Form
open MvPolynomial Function
variable {κ ι : Type} [Field κ]

abbrev artinianLocalOf (A : Type) [CommRing A] [Algebra κ A] [Module.Finite κ A] (r : A →ₐ[κ] κ)
    (h : ∀ a, IsNilpotent (a - algebraMap κ A (r a))) : ArtinLocalAlgebra κ :=
  haveI : Nontrivial A := r.toRingHom.domain_nontrivial
  haveI : IsLocalRing A := .of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases e : r a = 0
    · exact .inr (by simpa [e] using (h a).isUnit_one_sub)
    · exact .inl (by simpa using (h a).isUnit_add_right_of_commute ((Ne.isUnit e).map (algebraMap κ A)) (.all _ _))
  ⟨A, r⟩
variable (κ) in
abbrev base : ArtinLocalAlgebra κ := ⟨κ, .id κ κ⟩

theorem nil_of_r {S : ArtinLocalAlgebra κ} {a : S} (h : S.r a = 0) : IsNilpotent a := by
  have := IsArtinianRing.of_finite κ S
  refine nilpotent_iff_mem_prime.2 fun J hJ => ?_
  rw [IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime J)]
  exact fun u => (u.map S.r).ne_zero h

theorem exists_quot (U : ArtinLocalAlgebra κ) (I : Ideal U) (hI : I ≠ ⊤) : ∃ (Q : ArtinLocalAlgebra κ) (π : U →ₐ[κ] Q), Surjective π ∧ ∀ a, π a = 0 ↔ a ∈ I := by
  have : Nontrivial (U ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (U ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have e : I ≤ RingHom.ker U.r := by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective U.r fun c => ⟨_, U.r.commutes c⟩)]
    exact IsLocalRing.le_maximalIdeal hI
  exact ⟨⟨U ⧸ I, Ideal.Quotient.liftₐ I U.r e⟩, Ideal.Quotient.mkₐ κ I, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

theorem exists_comb {U : ArtinLocalAlgebra κ} (a b c : U) (h : ∀ (S : ArtinLocalAlgebra κ) (f : U →ₐ[κ] S), f a = 0 → f b = 0 → f c = 0) :
    ∃ p q, p * a + q * b = c := by
  rw [← Ideal.mem_span_pair]
  by_cases hI : Ideal.span {a, b} = ⊤
  · simp [hI]
  obtain ⟨Q, π, -, e⟩ := exists_quot U _ hI
  exact (e _).1 (h Q π ((e _).2 (Ideal.subset_span (by simp))) ((e _).2 (Ideal.subset_span (by simp))))

theorem exists_var (S : ArtinLocalAlgebra κ) (k : ℕ) : ∃ (R : ArtinLocalAlgebra κ) (j : S →ₐ[κ] R) (y : R), y ^ (k + 1) = 0 ∧ ∀ a, y ^ k * j a = 0 → a = 0 := by
  let p : Polynomial S := .X ^ (k + 1)
  have : Module.Finite S (AdjoinRoot p) := (Polynomial.monic_X_pow _).finite_adjoinRoot
  have : Module.Finite κ (AdjoinRoot p) := .trans S _
  have hy : AdjoinRoot.root p ^ (k + 1) = 0 := by rw [← AdjoinRoot.mk_X, ← map_pow]; exact AdjoinRoot.mk_self
  let r : AdjoinRoot p →ₐ[κ] κ := AdjoinRoot.liftAlgHom p S.r 0 (by simp [p])
  have h (a) : IsNilpotent (a - algebraMap κ _ (r a)) := by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [← q.divX_mul_X_add]
    have h1 := (nil_of_r (a := q.coeff 0 - algebraMap κ S (S.r (q.coeff 0))) (by simp)).map (AdjoinRoot.ofAlgHom κ p)
    rw [map_sub, AlgHom.commutes] at h1
    simpa [r, add_sub_assoc] using (Commute.all _ _).isNilpotent_add ((Commute.all (AdjoinRoot.mk p q.divX) _).isNilpotent_mul_left ⟨_, hy⟩) h1
  refine ⟨artinianLocalOf _ r h, AdjoinRoot.ofAlgHom κ p, _, hy, fun a ha => ?_⟩
  have : AdjoinRoot.mk p (.X ^ k * .C a) = 0 := by rw [map_mul, map_pow]; exact ha
  simpa using Polynomial.X_pow_dvd_iff.1 (AdjoinRoot.mk_eq_zero.1 this) k (by omega)

theorem cancel {S : ArtinLocalAlgebra κ} (k : ℕ) {a b : S} (h : ∀ (R : ArtinLocalAlgebra κ) (j : S →ₐ[κ] R) (y : R), y ^ (k + 1) = 0 → y ^ k * j a = y ^ k * j b) : a = b := by
  obtain ⟨R, j, y, hy, H⟩ := exists_var S k
  exact sub_eq_zero.1 (H _ (by rw [map_sub, mul_sub, h R j y hy, sub_self]))
theorem cancel₂ {S : ArtinLocalAlgebra κ} (k : ℕ) {a b : S}
    (h : ∀ (R : ArtinLocalAlgebra κ) (j : S →ₐ[κ] R) (y z : R), y ^ (k + 1) = 0 → z ^ (k + 1) = 0 → (y * z) ^ k * j a = (y * z) ^ k * j b) : a = b :=
  cancel k fun R j z hz => cancel k fun R' j' y hy => by
    simpa [mul_pow, mul_assoc] using h R' (j'.comp j) y (j' z) hy (by simp [← map_pow, hz])

theorem mul_aeval {S : ArtinLocalAlgebra κ} (p : MvPolynomial ι κ) (z : S) (v w : ι → S) (h : ∀ i, z * v i = z * w i) : z * aeval v p = z * aeval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp only [map_add, mul_add, a, b]
  | mul_X p i a => simp only [map_mul, aeval_X]; linear_combination v i * a + aeval w p * h i
theorem hom_aeval {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) (v : ι → S) (p : MvPolynomial ι κ) : f (aeval v p) = aeval (f ∘ v) p :=
  comp_aeval_apply ..
theorem comp_vec {α β : Type} {n} (f : α → β) (a) (v : Fin n → α) : f ∘ Matrix.vecCons a v = Matrix.vecCons (f a) (f ∘ v) := Fin.comp_cons ..
theorem comp_nil {α β : Type} (f : α → β) : f ∘ ![] = ![] := Subsingleton.elim _ _

def Gen {U : ArtinLocalAlgebra κ} (u : ι → U) : Prop := Algebra.adjoin κ (Set.range u) = ⊤
theorem gen_iff {U : ArtinLocalAlgebra κ} {u : ι → U} : Gen u ↔ Surjective (aeval (R := κ) u) := by
  rw [Gen, Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
theorem Gen.ext {U S : ArtinLocalAlgebra κ} {u : ι → U} (h : Gen u) {f g : U →ₐ[κ] S} (e : f ∘ u = g ∘ u) : f = g :=
  AlgHom.ext_of_adjoin_eq_top h (Set.eqOn_range.2 e)
theorem Gen.onto {U S : ArtinLocalAlgebra κ} {u : ι → U} {f : U →ₐ[κ] S} (h : Gen (f ∘ u)) : Surjective f := fun a => by
  obtain ⟨p, rfl⟩ := gen_iff.1 h a
  exact ⟨_, hom_aeval ..⟩
theorem Gen.map {U S : ArtinLocalAlgebra κ} {u : ι → U} {f : U →ₐ[κ] S} (h : Gen u) (hf : Surjective f) : Gen (f ∘ u) := gen_iff.2 fun a => by
  obtain ⟨p, rfl⟩ := hf.comp (gen_iff.1 h) a
  exact ⟨_, (hom_aeval ..).symm⟩
theorem Gen.sec {U : ArtinLocalAlgebra κ} {u : ι → U} (h : Gen u) {F : Fn κ} (y : F.X U) :
    ∃ σ : ∀ S : ArtinLocalAlgebra κ, (ι → S) → F.X S, ∀ (S : ArtinLocalAlgebra κ) (f : U →ₐ[κ] S), σ S (f ∘ u) = F.map f y :=
  ⟨fun S => extend (fun f : U →ₐ[κ] S => f ∘ u) (F.map · y) fun _ => F.map ((Algebra.ofId κ S).comp U.r) y,
    fun S f => Injective.extend_apply (f := fun f : U →ₐ[κ] S => f ∘ u) (fun _ _ => h.ext) _ _ f⟩

structure Generic (C : ∀ S : ArtinLocalAlgebra κ, (ι → S) → Prop) (U : ArtinLocalAlgebra κ) (u : ι → U) : Prop where
  gen : Gen u
  hom : ∀ S v, C S v → ∃ f : U →ₐ[κ] S, f ∘ u = v
  sep : ∀ a, (∀ (S : ArtinLocalAlgebra κ) (f : U →ₐ[κ] S), C S (f ∘ u) → f a = 0) → a = 0

theorem exists_generic [Finite ι] (C : ∀ S : ArtinLocalAlgebra κ, (ι → S) → Prop) (N : ℕ) (nil : ∀ S v, C S v → ∀ i, v i ^ N = 0) (S₀ v₀) (h₀ : C S₀ v₀) :
    ∃ U u, Generic C U u := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial ι κ), ∀ p, p ∈ I ↔ ∀ S v, C S v → aeval v p = 0 :=
    ⟨⨅ (S) (v) (_ : C S v), RingHom.ker (aeval v), by simp⟩
  obtain ⟨A, _, _, π, hπ, ker, hom⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra κ A) (π : MvPolynomial ι κ →ₐ[κ] A), Surjective π ∧
      (∀ p ∈ I, π p = 0) ∧ ∀ S v, C S v → ∃ f : A →ₐ[κ] S, ∀ p, f (π p) = aeval v p :=
    ⟨_, _, _, Ideal.Quotient.mkₐ κ I, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem.2,
      fun S v h => ⟨Ideal.Quotient.liftₐ I (aeval v) fun p hp => (hI p).1 hp S v h, fun _ => rfl⟩⟩
  obtain ⟨u, rfl⟩ : ∃ u : ι → A, π = aeval u := ⟨_, aeval_unique π⟩
  have hu (i) : u i ^ N = 0 := by simpa using ker (X i ^ N) ((hI _).2 fun S v h => by simpa using nil S v h i)
  have gen : Algebra.adjoin κ (Set.range u) = ⊤ := by rwa [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  have : Module.Finite κ A := ⟨by
    simpa [gen] using fg_adjoin_of_finite (R := κ) (Set.finite_range u)
      (Set.forall_mem_range.2 fun i => ⟨.X ^ N, Polynomial.monic_X_pow _, by simp [hu]⟩)⟩
  have r : A →ₐ[κ] κ := S₀.r.comp (hom _ _ h₀).choose
  have h (a) : IsNilpotent (a - algebraMap κ A (r a)) := by
    obtain ⟨p, rfl⟩ := hπ a
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q a b => simpa only [map_add, add_sub_add_comm] using (Commute.all _ _).isNilpotent_add a b
    | mul_X p i a =>
      simp only [map_mul, aeval_X, (IsNilpotent.map ⟨_, hu i⟩ r).eq_zero, map_zero, mul_zero, sub_zero]
      exact (Commute.all _ _).isNilpotent_mul_left ⟨_, hu i⟩
  have hom' (S v) (h : C S v) : ∃ f : A →ₐ[κ] S, f ∘ u = v := (hom S v h).imp fun f e => funext fun i => by simpa using e (X i)
  refine ⟨artinianLocalOf A r h, u, gen, hom', fun a H => ?_⟩
  obtain ⟨p, rfl⟩ := hπ a
  refine ker _ ((hI _).2 fun S v hv => ?_)
  obtain ⟨f, rfl⟩ := hom' S v hv
  exact (comp_aeval_apply ..).symm.trans (H S f hv)

theorem exists_poly {C : ∀ S : ArtinLocalAlgebra κ, (ι → S) → Prop} (rep : ∃ U u, Generic C U u ∧ C U u) (Φ : ∀ S : ArtinLocalAlgebra κ, (ι → S) → S)
    (nat : ∀ (S R : ArtinLocalAlgebra κ) (f : S →ₐ[κ] R) v, C S v → Φ R (f ∘ v) = f (Φ S v)) (a b : MvPolynomial ι κ)
    (van : ∀ (S R : ArtinLocalAlgebra κ) (f : S →ₐ[κ] R) v, C S v → aeval (f ∘ v) a = 0 → aeval (f ∘ v) b = 0 → Φ R (f ∘ v) = 0) :
    ∃ p q : MvPolynomial ι κ, ∀ S v, C S v → Φ S v = aeval v a * aeval v p + aeval v b * aeval v q := by
  obtain ⟨U, u, g, hu⟩ := rep
  obtain ⟨p, q, e⟩ := exists_comb (aeval u a) (aeval u b) (Φ U u) fun S f => by
    simpa only [hom_aeval, nat _ _ f u hu] using van _ _ f u hu
  obtain ⟨p, rfl⟩ := gen_iff.1 g.gen p
  obtain ⟨q, rfl⟩ := gen_iff.1 g.gen q
  refine ⟨p, q, fun S v hv => ?_⟩
  obtain ⟨f, rfl⟩ := g.hom S v hv
  simp only [nat _ _ f u hu, ← e, map_add, map_mul, hom_aeval]; ring

end ArtinAllFields.EF.LocalAtP.Form
