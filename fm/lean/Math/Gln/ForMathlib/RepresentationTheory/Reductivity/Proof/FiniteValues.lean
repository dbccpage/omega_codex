import Gln.ForMathlib.Algebra.DerivationExistence
import Gln.ForMathlib.Complements

namespace Science.ChevalleyTensorSemisimple

theorem exists_derivation_ne_zero {k B : Type*} [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] {x : B} (hx : Transcendental k x) : ∃ d : Derivation k B B, d x ≠ 0 := by
  classical
  let F := FractionRing B
  have inj : Function.Injective (algebraMap B F) := IsFractionRing.injective B F
  obtain ⟨d, hd⟩ := AdditiveActions.DeRham.exists_derivation_ne_zero (F := F) (x := algebraMap B F x)
    ((transcendental_algebraMap_iff inj).2 hx)
  obtain ⟨S, hS⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors B)
    (S.image fun b => d (algebraMap B F b))
  have key (b : B) : ∃ c : B, algebraMap B F c = (s : B) • d (algebraMap B F b) := by
    have hb : b ∈ Algebra.adjoin k (S : Set B) := hS ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem b hb => exact hs _ (Finset.mem_image_of_mem _ hb)
    | algebraMap r => exact ⟨0, by rw [← IsScalarTower.algebraMap_apply]; simp⟩
    | add a b _ _ p q =>
      obtain ⟨c, hc⟩ := p; obtain ⟨e, he⟩ := q
      exact ⟨c + e, by simp [hc, he]⟩
    | mul a b _ _ p q =>
      obtain ⟨c, hc⟩ := p; obtain ⟨e, he⟩ := q
      exact ⟨a * e + b * c, by simp [hc, he, Algebra.smul_def]; ring⟩
  choose c hc using key
  refine ⟨Derivation.mk' ⟨⟨c, fun a b => inj (by simp [hc])⟩, fun r a => inj ?_⟩ fun a b => inj ?_, fun h => ?_⟩
  · simp only [hc, RingHom.id_apply, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply]
    simp; ring
  · simp [hc, Algebra.smul_def]; ring
  · have := hc x
    rw [show c x = 0 from h, hd] at this
    simp [Algebra.smul_def] at this
    exact nonZeroDivisors.coe_ne_zero s (inj (by simpa using this.symm))

theorem finite_range_of_derivations {k X A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (ev : X → A →ₐ[k] k)
    (f : A) (h : ∀ (x : X) (δ : A →ₗ[k] k), (∀ a b, δ (a * b) = ev x a * δ b + ev x b * δ a) → δ f = 0) :
    (Set.range fun x => ev x f).Finite := by
  by_contra hf
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let I : Set X → Ideal A := fun Y =>
    { carrier := {a | ∀ y ∈ Y, ev y a = 0}
      add_mem' := fun p q y hy => by rw [map_add, p y hy, q y hy, add_zero]
      zero_mem' := fun y _ => map_zero _
      smul_mem' := fun c a p y hy => by rw [smul_eq_mul, map_mul, p y hy, mul_zero] }
  obtain ⟨_, ⟨Y, hY, rfl⟩, hm⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian A A)
    (I '' {Y | ((fun x => ev x f) '' Y).Infinite}) ⟨_, Set.univ, by simpa using hf, rfl⟩
  have half (a : A) (hZ : ((fun x => ev x f) '' {y ∈ Y | ev y a = 0}).Infinite) : a ∈ I Y := by
    have := (eq_of_le_of_not_lt (show I Y ≤ I {y ∈ Y | ev y a = 0} from fun b hb y hy => hb y hy.1)
      (hm _ ⟨_, hZ, rfl⟩))
    rw [this]; exact fun y hy => hy.2
  have : (I Y).IsPrime := by
    refine ⟨fun e => ?_, fun {a b} hab => ?_⟩
    · obtain ⟨_, y, hy, -⟩ := hY.nonempty
      exact one_ne_zero ((map_one (ev y)).symm.trans (((Ideal.eq_top_iff_one _).1 e) y hy))
    · by_contra hc
      push Not at hc
      refine hY (((Set.not_infinite.1 (mt (half a) hc.1)).union (Set.not_infinite.1 (mt (half b) hc.2))).subset ?_)
      rintro _ ⟨y, hy, rfl⟩
      rcases mul_eq_zero.1 ((map_mul (ev y) a b).symm.trans (hab y hy)) with e | e
      · exact Or.inl ⟨y, ⟨hy, e⟩, rfl⟩
      · exact Or.inr ⟨y, ⟨hy, e⟩, rfl⟩
  have ht : Transcendental k (Ideal.Quotient.mkₐ k (I Y) f) := by
    rintro ⟨p, hp, e⟩
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at e
    refine hY ((Polynomial.finite_setOfPred_isRoot hp).subset ?_)
    rintro _ ⟨y, hy, rfl⟩
    have := Polynomial.aeval_algHom_apply (ev y) f p
    rw [Polynomial.coe_aeval_eq_eval] at this
    exact this.trans (e y hy)
  obtain ⟨d, hd⟩ := exists_derivation_ne_zero ht
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (d (Ideal.Quotient.mkₐ k (I Y) f))
  obtain ⟨y, hy, hsy⟩ : ∃ y ∈ Y, ev y s ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hd (hs ▸ Ideal.Quotient.eq_zero_iff_mem.2 hc)
  let e : (A ⧸ I Y) →ₐ[k] k := Ideal.Quotient.liftₐ _ (ev y) fun a ha => ha y hy
  have hev (a : A) : e (Ideal.Quotient.mk _ a) = ev y a := rfl
  have := h y (e.toLinearMap ∘ₗ d.toLinearMap ∘ₗ (Ideal.Quotient.mkₐ k (I Y)).toLinearMap)
    (fun a b => by simp [hev])
  exact hsy (by rw [← hev, hs]; exact this)

end Science.ChevalleyTensorSemisimple
