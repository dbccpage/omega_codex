import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.ValuationCentres
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong

set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier.Extend
open MvPolynomial
variable {k σ τ A B R : Type} [Field k] [IsAlgClosed k] [Fintype σ] [Fintype τ] [CommRing A] [CommRing B] [CommRing R] [Algebra k R] (q : ℕ)

theorem exists_etale (zero : (q : B) = 0) (y : σ → MvPolynomial σ B) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra B A) (x : σ → A),
    Algebra.Etale B A ∧ Function.Surjective (aeval (R := B) x) ∧ (∀ i, x i = (y i).aeval x ^ q) ∧
      ∀ (S : Type) [CommRing S] [Algebra B S] (c : σ → S), (∀ i, c i = (y i).aeval c ^ q) → ∃ f : A →ₐ[B] S, ∀ i, f (x i) = c i := by
  let J : Ideal (MvPolynomial σ B) := .span (.range fun i => X i - y i ^ q)
  let x : σ → _ := Ideal.Quotient.mkₐ B J ∘ X
  have mk : Ideal.Quotient.mkₐ B J = aeval x := aeval_unique _
  have sol (i) : x i = (y i).aeval x ^ q := by rw [← mk, ← map_pow]; exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
  have lift (S : Type) [CommRing S] [Algebra B S] (c : σ → S) (h : ∀ i, c i = (y i).aeval c ^ q) : ∃ f : _ ⧸ J →ₐ[B] S, ∀ i, f (x i) = c i :=
    ⟨Ideal.Quotient.liftₐ J (aeval c) ((Ideal.span_le (I := RingHom.ker (aeval (R := B) c))).2 (Set.range_subset_iff.2 fun i => by simp [← h i])), aeval_X c⟩
  refine ⟨_, _, _, x, ⟨Algebra.FormallyEtale.iff_comp_bijective.2 fun S _ _ I sq => ?_, .quotient (Submodule.fg_span (Set.finite_range _))⟩,
    mk ▸ Ideal.Quotient.mk_surjective, sol, lift⟩
  have key (c d : σ → S) (e : ∀ i, Ideal.Quotient.mkₐ B I (c i) = Ideal.Quotient.mkₐ B I (d i)) (i) : (y i).aeval c ^ q = (y i).aeval d ^ q := by
    have z : ((y i).aeval c - (y i).aeval d) ^ 2 = 0 := sq.le (Ideal.pow_mem_pow (Ideal.Quotient.eq.1
      (show Ideal.Quotient.mkₐ B I _ = Ideal.Quotient.mkₐ B I _ by simp only [comp_aeval_apply, e])) 2)
    simpa [z, show (q : S) = 0 by simpa using congr(algebraMap B S $zero), sub_eq_zero] using sq_dvd_add_pow_sub_sub ((y i).aeval c - (y i).aeval d) ((y i).aeval d) q
  have image {S : Type} [CommRing S] [Algebra B S] (f : _ ⧸ J →ₐ[B] S) (i) : f (x i) = (y i).aeval (fun i => f (x i)) ^ q := by
    rw [← comp_aeval_apply, ← map_pow, ← sol]
  refine ⟨fun f g e => Ideal.Quotient.algHom_ext _ (algHom_ext fun i => (image f i).trans ((key _ _ (fun i => congr($e (x i))) i).trans (image g i).symm)), fun f => ?_⟩
  choose c e using fun i => Ideal.Quotient.mkₐ_surjective B I (f (x i))
  have this (i) : Ideal.Quotient.mkₐ B I ((y i).aeval c ^ q) = f (x i) := by rw [image f i]; simp only [map_pow, comp_aeval_apply, e]
  exact (lift S _ (key _ _ fun i => (e i).trans (this i).symm)).imp fun g h => Ideal.Quotient.algHom_ext _ (algHom_ext fun i => (congrArg (Ideal.Quotient.mkₐ B I) (h i)).trans (this i))

theorem exists_indicator [Algebra.Smooth k R] {P} (h : P ∈ minimalPrimes R) : ∃ u, u - 1 ∈ P ∧ ∀ a ∈ P, u * a = 0 := by
  have := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨u, p, v, m, e⟩ := Submodule.mem_sup.1 <| (Module.annihilator R P ⊔ P).eq_top_iff_one.1 <| by_contra fun ne => by
    obtain ⟨M, _, le⟩ := Ideal.exists_le_maximal _ ne
    have : IsRegularLocalRing (Localization.AtPrime M) := RamanujanBound.RegularLocal.of_formallySmooth k
    have zero := IsLocalization.map_eq_zero_iff M.primeCompl (Localization.AtPrime M)
    obtain ⟨a, live⟩ := Module.mem_support_iff'.1 ((Module.mem_support_iff_of_finite (M := P) (p := ⟨M, inferInstance⟩)).2 (le_sup_left.trans le))
    obtain ⟨s, z⟩ := (zero a).1 <| h.2 ⟨RingHom.ker_isPrime (algebraMap R (Localization.AtPrime M)), bot_le⟩ (fun b z => ((zero b).1 z).elim fun s z =>
      (h.1.1.mem_or_mem_of_mul_eq_zero z).resolve_left fun m => s.2 (le (Ideal.mem_sup_right m))) a.2
    exact live s s.2 (Subtype.ext z)
  exact ⟨u, by simpa [← e], fun a m => congrArg Subtype.val (Module.mem_annihilator.1 p ⟨a, m⟩)⟩

theorem relPrime {i j : τ} (ne : i ≠ j) {f g : Polynomial k} (p : f ≠ 0) (q : g ≠ 0) : IsRelPrime (f.toMvPolynomial i) (g.toMvPolynomial j) := fun d a b => by
  classical
  have key {i l} {f : Polynomial k} (p : f ≠ 0) (h : d ∣ f.toMvPolynomial i) (ne : l ≠ i) : d.degreeOf l = 0 := by
    obtain ⟨c, e⟩ := h
    have nz := mul_ne_zero_iff.1 (e ▸ (map_ne_zero_iff _ (Polynomial.toMvPolynomial_injective i)).2 p)
    have : f.toMvPolynomial i ∈ supported k {i} := by rw [supported, Set.image_singleton]; exact Polynomial.aeval_mem_adjoin_singleton k _
    have := mt (fun h => mem_supported.1 this (mem_vars_iff_degreeOf_ne_zero.2 h)) ne
    rw [e, degreeOf_mul_eq nz.1 nz.2] at this; omega
  have this (l) : d.degreeOf l = 0 := (eq_or_ne l i).elim (fun e => key q b (e ▸ ne)) (key p a)
  have e := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ d).2 fun m h l => Nat.le_zero.1 (degreeOf_le_iff.1 (this l).le m h))
  rw [e] at a ⊢
  exact .map _ (.mk0 _ fun z => p (by simpa [z, map_eq_zero_iff _ (Polynomial.toMvPolynomial_injective i)] using a))

theorem dvd_of_flat [Algebra B R] [Module.Flat B R] {f g : B} (h : ∀ c, f ∣ g * c → f ∣ c) {u v : R} (e : algebraMap B R g * u = algebraMap B R f * v) :
    algebraMap B R f ∣ u := by
  obtain ⟨_, c, y, sum, rel⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := ![g, -f]) (x := ![u, v]) (by simp [Algebra.smul_def, e])
  refine (Finset.dvd_sum fun l _ => ?_).trans (sum 0).symm.dvd
  rw [Algebra.smul_def]
  exact (map_dvd _ (h _ ⟨c 1 l, by simpa [add_neg_eq_zero] using rel l⟩)).mul_right _

section
variable [IsDomain R] [Algebra (MvPolynomial τ k) R] [IsScalarTower k (MvPolynomial τ k) R] [Module.Flat (MvPolynomial τ k) R]

variable (τ) in
theorem trdeg_unramified [Algebra.FormallyUnramified (MvPolynomial τ k) R] [Algebra.EssFiniteType (MvPolynomial τ k) R] :
    Algebra.trdeg k R = Fintype.card τ := by
  have {B : Type} [CommRing B] [IsDomain B] [Algebra B R] [FaithfulSMul B R] [Algebra.FormallyUnramified B R] [Algebra.EssFiniteType B R] :
      Algebra.IsAlgebraic B R := by
    let := FractionRing.liftAlgebra B (FractionRing R)
    have := Algebra.FormallyUnramified.of_restrictScalars B (FractionRing B) (FractionRing R)
    have := Algebra.EssFiniteType.of_comp B (FractionRing B) (FractionRing R)
    have := Algebra.FormallyUnramified.finite_of_free (FractionRing B) (FractionRing R)
    exact (IsFractionRing.isAlgebraic_iff' B R (FractionRing R)).2 ((IsFractionRing.comap_isAlgebraic_iff (K := FractionRing B)).2 inferInstance)
  replace this := @this (MvPolynomial τ k) _ _ _ _ _ _
  rw [← trdeg_add_eq k (MvPolynomial τ k) (A := R), trdeg_eq_zero (A := R)]; simp

theorem hartogs_flat (dim : Algebra.trdeg k R = Fintype.card τ) (two : 2 ≤ Fintype.card τ) : Hartogs k R := by
  refine ⟨by simpa [dim], fun {a b} _ H => ?_⟩
  have (i : τ) : ∃ f : Polynomial k, f ≠ 0 ∧ a ∣ algebraMap (MvPolynomial τ k) R (f.toMvPolynomial i) * b := by
    by_contra! h
    let φ := (IsScalarTower.toAlgHom k (MvPolynomial τ k) R).comp (Polynomial.toMvPolynomial i)
    obtain ⟨P, _, le, apart⟩ := Ideal.exists_le_prime_disjoint (Submodule.comap (LinearMap.mulRight R b) (Ideal.span {a})) ((nonZeroDivisors _).map φ)
      (Set.disjoint_right.2 (by rintro _ ⟨f, p, rfl⟩ m; exact h f (nonZeroDivisors.ne_zero p) (Ideal.mem_span_singleton.1 m)))
    obtain ⟨f, ne, z⟩ := (H P (fun c d => le (Ideal.mem_span_singleton.2 d)) (φ .X)).isAlgebraic
    rw [Polynomial.aeval_algebraMap_apply, Ideal.algebraMap_residueField_eq_zero, Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply] at z
    exact Set.disjoint_left.1 apart z ⟨f, mem_nonZeroDivisors_of_ne_zero ne, rfl⟩
  obtain ⟨i, j, ne⟩ := Fintype.exists_pair_of_one_lt_card two
  obtain ⟨⟨f, p, u, e⟩, g, q, v, e'⟩ := And.intro (this i) (this j)
  obtain ⟨r, rfl⟩ := dvd_of_flat (u := u) (v := v) (fun _ => (relPrime ne p q).dvd_of_dvd_mul_left)
    (mul_left_cancel₀ ‹a ≠ 0› (by rw [mul_left_comm a, mul_left_comm a, ← e, ← e', mul_left_comm]))
  exact ⟨r, mul_left_cancel₀ (by simpa [map_eq_zero_iff _ (Polynomial.toMvPolynomial_injective i)]) (e.trans (mul_left_comm ..))⟩

end

variable (y : σ → MvPolynomial (σ ⊕ τ) k)

def Solves (c : σ ⊕ τ → R) : Prop := ∀ i, c (.inl i) = (y i).aeval c ^ q

structure Sheet where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [algebra : Algebra k R]
  [finite : Algebra.FiniteType k R]
  c : σ ⊕ τ → R
  solves : Solves q y c
  generates : Algebra.adjoin k (.range c) = ⊤
  trdeg : Algebra.trdeg k R = Fintype.card τ
  hartogs : 2 ≤ Fintype.card τ → Hartogs k R

attribute [instance] Sheet.ring Sheet.domain Sheet.algebra Sheet.finite

set_option maxHeartbeats 800000 in
theorem exists_sheets (zero : (q : k) = 0) : ∃ (J : Type) (_ : Finite J) (S : J → Sheet q y), ∀ c : _ → k, Solves q y c → ∃! j, ∃ a : (S j).R →ₐ[k] k, a ∘ (S j).c = c := by
  let split : MvPolynomial (σ ⊕ τ) k →ₐ[k] MvPolynomial σ (MvPolynomial τ k) := aeval (Sum.elim X (C ∘ X))
  have eval {S : Type} [CommRing S] [Algebra k S] [Algebra (MvPolynomial τ k) S] [IsScalarTower k (MvPolynomial τ k) S] (c : _ → S)
      (h : ∀ j, algebraMap (MvPolynomial τ k) S (X j) = c (.inr j)) (p) : (split p).aeval (c ∘ .inl) = p.aeval c :=
    congr($(algHom_ext (f := ((aeval (c ∘ .inl)).restrictScalars k).comp split) (g := aeval c) (by simp [split, h])) p)
  obtain ⟨A, _, _, x, _, onto, sol, lift⟩ := exists_etale q (by simpa using congr((C $zero : MvPolynomial τ k))) (split ∘ y)
  obtain ⟨_, _⟩ : ∃ _ : Algebra k A, IsScalarTower k (MvPolynomial τ k) A :=
    letI := ((algebraMap (MvPolynomial τ k) A).comp (algebraMap k _)).toAlgebra; ⟨this, .of_algebraMap_eq' rfl⟩
  have : Algebra.Smooth k (MvPolynomial τ k) := {}
  have := Algebra.Smooth.comp k (MvPolynomial τ k) A
  have := Algebra.FiniteType.isNoetherianRing k A
  let z : σ ⊕ τ → A := Sum.elim x fun j => algebraMap (MvPolynomial τ k) A (X j)
  have gen : Function.Surjective (aeval (R := k) z) := onto.forall.2 fun p => ⟨(sumAlgEquiv k σ τ).symm p, by
    rw [← eval z fun _ => rfl, show split = (sumAlgEquiv k σ τ).toAlgHom from algHom_ext (by simp [split])]; simp [z]⟩
  refine ⟨minimalPrimes A, minimalPrimes.finite_of_isNoetherianRing A, fun P => ?_, ?_⟩
  · have := P.2.1.1
    have : Module.Flat A (A ⧸ P.1) := by
      obtain ⟨u, one, kill⟩ := exists_indicator (k := k) P.2
      exact .of_retract (Submodule.liftQ P.1 (.mulLeft A u) kill) (Submodule.mkQ P.1) (by ext; exact Ideal.Quotient.eq.2 (show u * 1 - 1 ∈ _ by rwa [mul_one]))
    have := Module.Flat.trans (MvPolynomial τ k) A (A ⧸ P.1)
    refine ⟨A ⧸ P.1, fun i => Ideal.Quotient.mkₐ k _ (z i), fun i => ?_, ?_, trdeg_unramified τ, hartogs_flat (trdeg_unramified τ)⟩
    · rw [← comp_aeval_apply, ← eval z fun _ => rfl, ← map_pow]; exact congrArg _ (sol i)
    · rw [Algebra.adjoin_range_eq_range_aeval, ← comp_aeval, AlgHom.range_eq_top]; exact Ideal.Quotient.mk_surjective.comp gen
  intro c h
  obtain ⟨f, rfl⟩ : ∃ f : A →ₐ[k] k, f ∘ z = c := by
    algebraize [(aeval (R := k) (c ∘ .inr)).toRingHom]
    obtain ⟨f, e⟩ := lift k (c ∘ .inl) fun i => (h i).trans (by rw [← eval c (aeval_X _)]; rfl)
    exact ⟨f.restrictScalars k, funext (Sum.rec e fun j => (f.commutes _).trans (aeval_X ..))⟩
  have := RingHom.ker_isPrime f
  obtain ⟨P, min, le⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker f) bot_le
  refine ⟨⟨P, min⟩, ⟨Ideal.Quotient.liftₐ P f le, rfl⟩, fun Q ⟨(a : A ⧸ Q.1 →ₐ[k] k), e⟩ => ?_⟩
  suffices Q.1 ≤ P from Subtype.ext (this.antisymm (min.2 Q.2.1 this))
  intro r m
  obtain rfl : a.comp (Ideal.Quotient.mkₐ k _) = f := AlgHom.ext (gen.forall.2 fun p => by simp only [comp_aeval_apply]; exact congr(aeval $e p))
  obtain ⟨u, one, kill⟩ := exists_indicator (k := k) Q.2
  exact (min.1.1.mem_or_mem_of_mul_eq_zero (kill r m)).resolve_left fun h => by simpa [Ideal.Quotient.eq.2 one] using le h

end ArthurParameters.Carrier.Extend
