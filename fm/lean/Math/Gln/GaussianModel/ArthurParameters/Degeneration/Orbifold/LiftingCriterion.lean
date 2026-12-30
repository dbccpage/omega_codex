import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Variety Function IsLocalRing
variable {k A B σ : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] {p q J J' : Ideal A} {w : A}

variable (k p J) in
def IsQuotientSmoothAt : Prop := ∀ (C : Type) [CommRing C] [Algebra k C] (I : Ideal C), I ^ 2 = ⊥ → ∀ f : A →ₐ[k] C ⧸ I,
  (∀ a ∉ p, IsUnit (f a)) → J ≤ RingHom.ker f → ∃ g : A →ₐ[k] C, J ≤ RingHom.ker g ∧ ∀ a, Ideal.Quotient.mk I (g a) = f a

theorem IsQuotientSmoothAt.of_le (h : IsQuotientSmoothAt k q J) (l : p ≤ q) : IsQuotientSmoothAt k p J := fun C _ _ I z f u => h C I z f fun a n => u a (mt (l ·) n)

theorem IsQuotientSmoothAt.congr (h : IsQuotientSmoothAt k p J) (le : J ≤ J') (ge : ∀ a ∈ J', ∃ b ∉ p, b * a ∈ J) : IsQuotientSmoothAt k p J' := fun C _ _ I z f u l => by
  obtain ⟨g, l, e⟩ := h C I z f u (le.trans l)
  refine ⟨g, fun a m => ?_, e⟩
  obtain ⟨b, n, m⟩ := ge a m
  exact (Smoothness.isUnit_of_mk z (e b ▸ u b n)).mul_right_eq_zero.1 ((map_mul ..).symm.trans (l m))

theorem IsQuotientSmoothAt.of_not_le (h : ¬ J ≤ p) : IsQuotientSmoothAt k p J := fun C _ _ I z f u l => by
  obtain ⟨a, m, n⟩ := SetLike.not_le_iff_exists.1 h
  have : Subsingleton C := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (Smoothness.isUnit_of_mk z (by simpa only [RingHom.mem_ker.1 (l m), map_zero] using u a n)))
  exact ⟨default, fun _ _ => Subsingleton.elim (α := C) .., fun _ => Subsingleton.elim ..⟩

theorem IsQuotientSmoothAt.poly {q : Ideal (MvPolynomial σ A)} (h : IsQuotientSmoothAt k (q.comap MvPolynomial.C) J) : IsQuotientSmoothAt k q (J.map MvPolynomial.C) := fun C _ _ I z f u l => by
  obtain ⟨g, l, e⟩ := h C I z (f.comp (IsScalarTower.toAlgHom k A _)) (fun _ => u _) fun _ m => l (Ideal.mem_map_of_mem _ m)
  choose x hx using fun i => Ideal.Quotient.mk_surjective (f (.X i))
  exact ⟨MvPolynomial.aevalTower g x, Ideal.map_le_iff_le_comap.2 fun a m => by simpa using l m, fun F => by
    induction F using MvPolynomial.induction_on <;> simp [*]⟩

theorem sm_comap_iff_of_surjective (φ : B →ₐ[k] A) (s : Surjective φ) : IsQuotientSmoothAt k (p.comap φ) (J.comap φ) ↔ IsQuotientSmoothAt k p J := by
  have down {C : Type} [CommRing C] [Algebra k C] {g : B →ₐ[k] C} (l : J.comap φ ≤ RingHom.ker g) : ∃ f : A →ₐ[k] C, J ≤ RingHom.ker f ∧ f.comp φ = g :=
    let ⟨f, e⟩ : ∃ f : A →ₐ[k] C, f.comp φ = g := ⟨_, φ.liftOfSurjective_comp s g fun _ m => l (Ideal.comap_mono bot_le m)⟩
    ⟨f, s.forall.2 fun b m => congr($e b).trans (l m), e⟩
  refine ⟨fun h C _ _ I z f u l => ?_, fun h C _ _ I z f u l => ?_⟩
  · obtain ⟨g, l, e⟩ := h C I z (f.comp φ) (fun _ => u _) fun _ m => l m
    obtain ⟨g, le, rfl⟩ := down l
    exact ⟨g, le, s.forall.2 e⟩
  obtain ⟨f, le, rfl⟩ := down l
  obtain ⟨g, l, e⟩ := h C I z f (s.forall.2 u) le
  exact ⟨g.comp φ, fun _ m => l m, fun _ => e _⟩

variable [p.IsPrime]

theorem mem_local : algebraMap A (Localization.AtPrime p) w ∈ J.map (algebraMap A _) ↔ ∃ b ∉ p, b * w ∈ J :=
  IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl ..

theorem isQuotientSmoothAt_bot : IsQuotientSmoothAt k p ⊥ ↔ Algebra.IsSmoothAt k p := by simp [Smoothness.iff_lifts, IsQuotientSmoothAt, Smoothness.Lifts]

omit [p.IsPrime] in
theorem isQuotientSmoothAt_iff_isSmoothAt {q : Ideal (A ⧸ J)} [q.IsPrime] (e : p = q.comap (Ideal.Quotient.mk J)) : IsQuotientSmoothAt k p J ↔ Algebra.IsSmoothAt k q := by
  rw [← isQuotientSmoothAt_bot, ← sm_comap_iff_of_surjective _ (Ideal.Quotient.mkₐ_surjective k J)]
  exact (congrArg₂ (IsQuotientSmoothAt k) e Ideal.mk_ker.symm).to_iff

theorem smoothAlong_cut {X : Variety k} {J : Ideal X.A} [X.Homog J] : (X.cut J).SmoothAlong ⊥ ↔ ∀ x ∈ X.zeros J, IsQuotientSmoothAt k x.ideal J := by
  rw [← range_pt_cut, Set.forall_mem_range]
  exact forall_congr' fun y => (imp_iff_right (by simp)).trans (@isQuotientSmoothAt_iff_isSmoothAt _ _ _ _ _ _ _ y.ideal y.isPrime (ideal_pt_cut ..)).symm

variable [PerfectField k] [Algebra.FiniteType k A]

theorem isQuotientSmoothAt_iff_isRegularLocalRing (l : J ≤ p) : IsQuotientSmoothAt k p J ↔ IsRegularLocalRing (Localization.AtPrime p ⧸ J.map (algebraMap A (Localization.AtPrime p))) := by
  have := Ideal.isPrime_map_quotientMk_of_isPrime l
  have e := (Ideal.comap_map_mk l).symm
  rw [isQuotientSmoothAt_iff_isSmoothAt e, ← RegularLocal.atPrime_quotient_iff e]
  exact ⟨fun _ => RegularLocal.of_formallySmooth k, fun _ => RegularLocal.formallySmooth k⟩

theorem IsQuotientSmoothAt.exists_prime (h : IsQuotientSmoothAt k p J) (l : J ≤ p) : ∃ Q : Ideal A, Q.IsPrime ∧ ∀ a, a ∈ Q ↔ ∃ b ∉ p, b * a ∈ J :=
  have := (isQuotientSmoothAt_iff_isRegularLocalRing l).1 h
  have := (Ideal.Quotient.isDomain_iff_prime (J.map (algebraMap A (Localization.AtPrime p)))).1 inferInstance
  ⟨_, this.comap (algebraMap A _), fun _ => mem_local⟩

theorem IsQuotientSmoothAt.cut (h : IsQuotientSmoothAt k p J) (n : J ≤ p → ∀ b ∉ p, b * w ∉ J ⊔ p ^ 2) : IsQuotientSmoothAt k p (J ⊔ .span {w}) := by
  by_cases l : J ⊔ .span {w} ≤ p
  swap; · exact .of_not_le l
  obtain ⟨le, m⟩ : J ≤ p ∧ w ∈ p := by simpa using l
  have := (isQuotientSmoothAt_iff_isRegularLocalRing le).1 h
  let K := J.map (algebraMap A (Localization.AtPrime p))
  have max := map_maximalIdeal_of_surjective _ (Ideal.Quotient.mk_surjective (I := K))
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at max
  have := RegularLocal.quotient_singleton (x := Ideal.Quotient.mk K (algebraMap A _ w)) (max.le (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ m))) <| by
    rw [← max, ← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup, ← Ideal.map_pow, ← Ideal.map_sup, mem_local, sup_comm]
    simpa using n le
  rw [← Set.image_singleton, ← Ideal.map_span, ← Set.image_singleton, ← Ideal.map_span] at this
  rw [isQuotientSmoothAt_iff_isRegularLocalRing l, Ideal.map_sup]
  exact .of_ringEquiv (R := _ ⧸ ((Ideal.span {w}).map (algebraMap A _)).map (Ideal.Quotient.mk K))
    (DoubleQuot.quotQuotEquivQuotSup K ((Ideal.span {w}).map (algebraMap A _)))

theorem IsQuotientSmoothAt.mem_mul (h : IsQuotientSmoothAt k p J) (s : IsQuotientSmoothAt k p ⊥) (l : J ≤ p) (hw : w ∈ J) (m : ∃ b ∉ p, b * w ∈ p ^ 2) : ∃ b ∉ p, b * w ∈ p * J := by
  have := isQuotientSmoothAt_bot.1 s
  have : IsRegularLocalRing (Localization.AtPrime p) := RegularLocal.of_formallySmooth k
  replace h := (isQuotientSmoothAt_iff_isRegularLocalRing l).1 h
  have := (RegularLocal.quotient_iff (Ideal.Quotient.nontrivial_iff.1 h.toNontrivial)).1 h
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, ← Ideal.map_mul] at this
  exact mem_local.1 (this ⟨Ideal.mem_map_of_mem _ hw, mem_local.2 m⟩)

theorem IsQuotientSmoothAt.notMem_sq [IsDomain A] (h : IsQuotientSmoothAt k p (.span {w})) (s : IsQuotientSmoothAt k p ⊥) (hw : w ∈ p) (n : w ≠ 0) : ∀ b ∉ p, b * w ∉ p ^ 2 := fun b hb m => by
  obtain ⟨b, hb, m⟩ := h.mem_mul s (by simpa) (Ideal.mem_span_singleton_self w) ⟨b, hb, m⟩
  obtain ⟨c, m, e⟩ := Ideal.mem_mul_span_singleton.1 m
  exact hb (mul_right_cancel₀ n e ▸ m)

end ArthurParameters.Cut.Orbifold₂
