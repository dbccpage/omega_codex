import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.Defs
import Mathlib.FieldTheory.Finite.GaloisField

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Norms
open Matrix Chevalley Module
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {k K : Type} [Field k] [Field K]

theorem exists_fixedField {θ : K →+* K} (prime : (orderOf θ).Prime) :
    ∃ (k : Subfield K) (σ : Gal(K/k)), finrank k K = orderOf θ ∧ σ ≠ 1 ∧ (σ : K →+* K) = θ := by
  obtain ⟨σ, rfl⟩ : ∃ σ : K ≃+* K, σ = θ := ⟨.ofBijective θ ⟨θ.injective, fun x =>
    ⟨_, congr($((mul_pow_sub_one prime.ne_zero θ).trans (pow_orderOf_eq_one θ)) x)⟩⟩, rfl⟩
  have o : orderOf (σ : K →+* K) = Nat.card (Subgroup.zpowers σ) := .trans
    (orderOf_injective (⟨⟨fun θ : K ≃+* K => (θ : K →+* K), rfl⟩, fun _ _ => rfl⟩ : _ →* _) (fun _ _ e => RingEquiv.ext fun x => congr($e x)) σ) (Nat.card_zpowers σ).symm
  have := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (o ▸ prime.ne_zero))
  refine ⟨FixedPoints.subfield (Subgroup.zpowers σ) K, .ofRingEquiv (f := σ) fun x => x.2 ⟨σ, Subgroup.mem_zpowers σ⟩,
    by rw [FixedPoints.finrank_eq_card, o, Nat.card_eq_fintype_card], fun e => prime.ne_one (orderOf_eq_one_iff.2 (RingHom.ext fun x => congr($e x))), rfl⟩

theorem exists_of_fixed [Algebra k K] [FiniteDimensional k K] {θ : Gal(K/k)} (prime : (finrank k K).Prime) (ne : θ ≠ 1) {x} (e : θ x = x) : ∃ y, algebraMap k K y = x := by
  obtain ⟨-, _, h⟩ := generates prime ne
  exact (IsGalois.mem_range_algebraMap_iff_fixed x).2 (Function.Surjective.forall h |>.2 fun j => by rw [AlgEquiv.coe_pow, Function.iterate_fixed e])

theorem prod_aut [Algebra k K] [FiniteDimensional k K] {θ : Gal(K/k)} (prime : (finrank k K).Prime) (ne : θ ≠ 1) {M : Type} [CommMonoid M] (f : Gal(K/k) → M) :
    ∏ σ, f σ = ∏ j ∈ .range (finrank k K), f (θ ^ j) := by
  obtain ⟨o, -, h⟩ := generates prime ne
  rw [← o]
  exact .symm <| Finset.prod_nbij (θ ^ ·) (by simp) (by simpa using pow_injOn_Iio_orderOf)
    (fun σ _ => let ⟨j, e⟩ := h σ; ⟨j % orderOf θ, by simpa using Nat.mod_lt _ (orderOf_pos θ), by simpa⟩) fun _ _ => rfl

theorem finite_of_pow {A B J : Type} [CommRing A] [CommRing B] [Algebra B A] [Fintype J] {x : J → A} {q : ℕ} (big : 1 < q)
    (h : ∀ j, x j ^ q ∈ Submodule.span B (.range x)) (f : k →+* B) (onto : Function.Surjective (MvPolynomial.eval₂ ((algebraMap B A).comp f) x)) : Module.Finite B A := by
  classical
  let m (e : J → ℕ) := ∏ j, x j ^ e j
  let M := Submodule.span B (.range fun e : J → Fin q => m (e ·))
  have add (e j d) : m (e + Pi.single j d) = m e * x j ^ d := by simp [m, pow_add, Finset.prod_mul_distrib, Pi.single_apply, -mul_ite]
  have (e : J → ℕ) : m e ∈ M := by
    induction s : ∑ j, e j using Nat.strong_induction_on generalizing e with | _ d ih
    by_cases! lt : ∀ j, e j < q
    · exact Submodule.subset_span ⟨fun j => ⟨_, lt j⟩, rfl⟩
    obtain ⟨j, le⟩ := lt
    obtain ⟨e, rfl⟩ : ∃ c : J → ℕ, e = c + Pi.single j q := ⟨e - Pi.single j q, funext fun i => by by_cases h : i = j <;> simp [h, le]⟩
    rw [add]
    refine (Submodule.span_le (p := M.comap (.mulLeft B (m e)))).2 (Set.range_subset_iff.2 fun i => ?_) (h j)
    rw [← pow_one (x i)]
    refine Set.mem_of_eq_of_mem (s := (M : Set A)) (add e i 1).symm ?_
    exact ih _ (by simpa [← s, Finset.sum_add_distrib]) _ rfl
  refine ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, show M = ⊤ from Submodule.eq_top_iff'.2 (onto.forall.2 fun P => ?_)⟩⟩
  rw [MvPolynomial.eval₂_eq']
  exact sum_mem fun e _ => by rw [RingHom.comp_apply, ← Algebra.smul_def]; exact M.smul_mem _ (this e)

variable (K) in
theorem exists_coordinateRing : ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsNoetherianRing A) (_ : Algebra K A), ∃ X ∈ G.scheme A,
    Function.Surjective (MvPolynomial.eval₂ (algebraMap K A) fun p : n × n => X p.1 p.2) ∧
    ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra K R], ∀ g ∈ G.scheme R, ∃ f : A →ₐ[K] R, ∀ a b, f (X a b) = g a b := by
  obtain ⟨d, α, word : ∀ (R : Type) [CommRing R] [IsLocalRing R], ∀ g ∈ G.scheme R, ∃ c, G.rootWord α c = g⟩ := G.exists_covering_word
  let W : GL n (MvPolynomial (Fin d) K) := G.rootWord α .X
  let φ := (MvPolynomial.aeval (R := K) fun p : n × n => W p.1 p.2).toRingHom
  have := RingHom.ker_isPrime φ
  obtain ⟨X, m, e⟩ := G.exists_of_entries φ.kerLift φ.kerLift_injective (g := W) (G.points_le_scheme (list_prod_mem (by simp [G.x_mem])))
    fun a b => ⟨Ideal.Quotient.mk _ (.X (a, b)), MvPolynomial.aeval_X ..⟩
  replace e (a b) : X a b = Ideal.Quotient.mk _ (.X (a, b)) := φ.kerLift_injective (congr($e a b).trans (.symm (MvPolynomial.aeval_X ..)))
  refine ⟨_ ⧸ RingHom.ker φ, inferInstance, inferInstance, inferInstance, inferInstance, X, m, Ideal.Quotient.mk_surjective.forall.2 fun P => ⟨P, ?_⟩, fun R _ _ _ g m => ?_⟩
  · simp only [e]; exact congr($(MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ K (RingHom.ker φ))) P).symm
  refine ⟨Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun p : n × n => g p.1 p.2) fun P (z : MvPolynomial.aeval _ P = 0) => ?_, by simp [e]⟩
  obtain ⟨c, h⟩ := word _ _ (G.map_mem_scheme (algebraMap R (FractionRing R)) m)
  have : GeneralLinearGroup.map (MvPolynomial.aeval (R := K) c).toRingHom W = .map (algebraMap R _) g := by simp [W, map_rootWord, ← h]
  refine (map_eq_zero_iff (IsScalarTower.toAlgHom K R (FractionRing R)) (IsFractionRing.injective ..)).1 ?_
  rw [← map_zero (MvPolynomial.aeval (R := K) c), ← z, MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  exact congr(MvPolynomial.aeval (fun p : n × n => $this p.1 p.2) P).symm

theorem injective_of_isIntegral {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] {φ : A →+* A} (int : φ.IsIntegral) : RingHom.ker φ = ⊥ := by
  by_contra ne
  obtain ⟨P, ⟨_, lt⟩, max⟩ := wellFounded_gt.has_min {P : Ideal A | P.IsPrime ∧ P < P.comap φ} ⟨⊥, Ideal.isPrime_bot, bot_lt_iff_ne_bot.2 ne⟩
  have {B : Type} [CommRing B] (f : B →+* A) (int : f.IsIntegral) : P.comap f < (P.comap φ).comap f := by
    algebraize [f]; exact Ideal.IsIntegral.under_lt_under lt
  exact max _ ⟨inferInstance, this φ int⟩ lt

open FiniteField in
theorem lang_frobenius [Fintype k] [Finite K] [Algebra k K] {c : G.points K} (e : twistedNorm (G.mapPoints (frobeniusAlgHom k K).toRingHom) c (finrank k K) = 1) :
    ∃ x, c * G.mapPoints (frobeniusAlgHom k K).toRingHom x = x := by
  obtain ⟨A, _, _, _, _, X, m, onto, univ⟩ := exists_coordinateRing G K
  let := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  let Fr (R : Type) [CommRing R] [Algebra k R] := GeneralLinearGroup.map (n := n) (frobeniusAlgHom k R).toRingHom
  obtain ⟨φ, hφ⟩ := univ A (Fr A X * X⁻¹) (mul_mem (G.map_mem_scheme _ m) (inv_mem m))
  obtain ⟨ψ, hψ⟩ := univ K _ (inv_mem (G.points_le_scheme c.2))
  have int {B : Type} [CommRing B] (f : B →+* A) (i : K →+* B) (Y : Matrix n n B) (p : f.comp i = algebraMap K A)
      (q : ∀ a b, f (Y a b) = (Fr A X * X⁻¹) a b) : f.IsIntegral := .of_finite <| by
    let := f.toAlgebra
    refine finite_of_pow (Fintype.one_lt_card (α := k)) (fun j => ?_) i (p ▸ onto)
    rw [← show ∑ a, (Fr A X * X⁻¹) j.1 a * X a j.2 = X j.1 j.2 ^ Fintype.card k from congr($(inv_mul_cancel_right (Fr A X) X) j.1 j.2)]
    exact sum_mem fun a _ => q .. ▸ Submodule.smul_mem _ (Y j.1 a) (Submodule.subset_span ⟨(a, j.2), rfl⟩)
  replace int := int φ.toRingHom _ X φ.comp_algebraMap hφ
  obtain ⟨⟨Q, _⟩, above⟩ := int.comap_surjective ((RingHom.injective_iff_ker_eq_bot _).2 (injective_of_isIntegral int)) ⟨_, RingHom.ker_isPrime ψ⟩
  let x := GeneralLinearGroup.map (Ideal.Quotient.mk Q) X
  let i := GeneralLinearGroup.map (n := n) (algebraMap K (A ⧸ Q))
  have comm (g) : i (Fr K g) = Fr _ (i g) := Units.ext (Matrix.ext fun _ _ => map_pow (algebraMap K (A ⧸ Q)) _ _)
  have sol : i c * Fr _ x = x := by
    have : GeneralLinearGroup.map (Ideal.Quotient.mk Q) (Fr A X * X⁻¹) = i c.1⁻¹ := Units.ext (Matrix.ext fun a b => Ideal.Quotient.eq.2 <| by
      have : φ (X a b - algebraMap K A (c.1⁻¹ a b)) ∈ Q := congr($(above).1).ge (by simp [hψ])
      rwa [map_sub, hφ, φ.commutes] at this)
    rw [map_mul, map_inv, map_inv, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq] at this
    exact this
  have per := Function.iterate_fixed (f := (i c * Fr _ ·)) sol (finrank k K)
  rw [iterate_twisted, show twistedNorm (Fr _) (i c) (finrank k K) = 1 from (map_twistedNorm (i.comp (G.points K).subtype) (θ := G.mapPoints (frobeniusAlgHom k K).toRingHom)
    (fun g => comm g) c _).symm.trans (by rw [e, map_one]), one_mul] at per
  obtain ⟨y, my, ey : i y = x⟩ := G.exists_of_entries _ (algebraMap K (A ⧸ Q)).injective (g := x) (G.map_mem_scheme _ m) fun a b => by
    have := Fintype.ofFinite K
    have h := Function.Semiconj.iterate_right (f := fun g : GL n (A ⧸ Q) => g a b) (ga := Fr _) (gb := (· ^ Fintype.card k)) (fun _ => rfl) (finrank k K) x
    simp only [per, pow_iterate, ← card_eq_pow_finrank] at h
    exact Polynomial.Splits.mem_range_of_isRoot (by simpa using (isSplittingField_sub K K).splits') (X_pow_card_sub_X_ne_zero K (Fintype.one_lt_card (α := K))) (by simp [← h])
  exact ⟨⟨y, G.scheme_eq_points.le my⟩, Subtype.ext (map_injective' (algebraMap K (A ⧸ Q)).injective (show i (c * Fr K y) = i y by rw [map_mul, comm, ey, sol]))⟩

theorem iterate_mapPoints_eq {R : Type} [CommRing R] {θ : R →+* R} {l} (h : ∀ x, θ^[l] x = x) (g) : (G.mapPoints θ)^[l] g = g :=
  ext_entries fun _ _ => (iterate_mapPoints ..).trans (h _)

open FiniteField in
theorem lang [Finite K] {θ : K →+* K} (prime : (orderOf θ).Prime) {c : G.points K} (e : twistedNorm (G.mapPoints θ) c (orderOf θ) = 1) : ∃ x, c * G.mapPoints θ x = x := by
  obtain ⟨k, σ, d, ne, h⟩ := exists_fixedField prime
  have := Fintype.ofFinite k
  obtain ⟨o, -, gen⟩ := generates (d ▸ prime) ne
  obtain ⟨j, hj⟩ := gen (frobeniusAlgEquivOfAlgebraic k K)
  have per (x) : Function.IsPeriodicPt (c * G.mapPoints θ ·) (orderOf θ) x := (iterate_twisted ..).trans <| by
    rw [e, one_mul, iterate_mapPoints_eq G fun x => congr($(pow_orderOf_eq_one θ) x)]
  have it : (c * G.mapPoints θ ·)^[j] = (twistedNorm (G.mapPoints θ) c j * G.mapPoints (frobeniusAlgHom k K).toRingHom ·) := funext fun x =>
    (iterate_twisted ..).trans (congrArg _ (ext_entries fun a b => (iterate_mapPoints ..).trans (.trans (by simp [← h]) congr($hj (x.1 a b)))))
  obtain ⟨x, fix⟩ := lang_frobenius G (k := k) (c := twistedNorm (G.mapPoints θ) c j) <| by
    simpa only [it, iterate_twisted, iterate_map_one, mul_one, d] using ((per 1).iterate j).eq
  have co : (orderOf θ).gcd j = 1 := prime.coprime_iff_not_dvd.2 fun dvd => prime.ne_one <| by
    rwa [← d, ← orderOf_frobeniusAlgEquivOfAlgebraic, orderOf_eq_one_iff, ← hj, ← orderOf_dvd_iff_pow_eq_one, o, d]
  have := (per x).gcd ((congrFun it x).trans fix)
  exact ⟨x, by rwa [co] at this⟩

end ArthurParameters.Change.Norms
