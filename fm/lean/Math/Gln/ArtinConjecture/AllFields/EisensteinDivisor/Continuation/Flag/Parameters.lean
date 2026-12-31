import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
namespace ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
open IsLocalRing Matrix
variable {A B ι κ : Type} [CommRing A] [CommRing B]

theorem ideal_le {τ : ι → A} {K : Ideal A} : ideal τ ≤ K ↔ ∀ i, τ i ∈ K := Ideal.span_le.trans Set.range_subset_iff
theorem mem_ideal (τ : ι → A) (i : ι) : τ i ∈ ideal τ := Ideal.subset_span ⟨i, rfl⟩
theorem map_ideal (f : A →+* B) (τ : ι → A) : (ideal τ).map f = ideal (f ∘ τ) := by rw [Ideal.map_span, ← Set.range_comp]
theorem map_zero_of_mem (f : A →+* B) {τ : ι → A} (h : ∀ i, f (τ i) = 0) {x : A} (hx : x ∈ ideal τ) : f x = 0 :=
  (ideal_le (K := RingHom.ker f)).2 h hx

theorem map_mem_max [IsLocalRing A] [IsLocalRing B] {g : A →+* B} (hg : Function.Surjective g) {x : A} :
    g x ∈ maximalIdeal B ↔ x ∈ maximalIdeal A := by
  have := IsLocalHom.of_surjective g hg
  simp

theorem comap_sq [IsLocalRing A] [IsLocalRing B] {g : A →+* B} (hg : Function.Surjective g) :
    (maximalIdeal B ^ 2).comap g = maximalIdeal A ^ 2 ⊔ RingHom.ker g := by
  rw [← map_maximalIdeal_of_surjective g hg, ← Ideal.map_pow, Ideal.comap_map_of_surjective' g hg]

variable [Fintype ι] [Fintype κ]

theorem coord_congr {τ : ι → A} {σ : κ → A} (h : IsCoord τ) (card : Fintype.card κ = Fintype.card ι)
    (e : ∀ (R : Type) [CommRing R] (g : A →+* R), (∀ i, g (τ i) = 0) ↔ ∀ j, g (σ j) = 0) : IsCoord σ := by
  classical
  let f := Fintype.equivOfCardEq card
  have e (K : Ideal A) : (∀ i, (τ ∘ f) i ∈ K) ↔ ∀ j, σ j ∈ K := by
    simpa only [Ideal.Quotient.eq_zero_iff_mem, f.surjective.forall, Function.comp] using e _ (Ideal.Quotient.mk K)
  obtain ⟨_, mem, ind⟩ := h.comp f.injective
  generalize τ ∘ f = μ at *
  choose a ha using fun i => Ideal.mem_span_range_iff_exists_fun.1 ((e _).2 (mem_ideal σ) i)
  choose b hb using fun i => Ideal.mem_span_range_iff_exists_fun.1 ((e _).1 (mem_ideal μ) i)
  have key (c : κ → A) : ∑ j, (∑ i, c i * b i j) * μ j = ∑ i, c i * σ i := by
    simp only [← hb, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  have inv : (of a).map (residue A) * (of b).map (residue A) = 1 := by
    ext i j
    have := (residue_eq_zero_iff _).2 <| ind (fun j => ∑ k, a i k * b k j - if i = j then 1 else 0) (by simp [sub_mul, key, ha]) j
    rw [map_sub, sub_eq_zero] at this
    simpa [mul_apply, one_apply] using this
  refine ⟨‹_›, (e _).1 mem, fun c hc i => (residue_eq_zero_iff _).1 ?_⟩
  have : (residue A ∘ c) ᵥ* (of b).map (residue A) = 0 := by
    ext j
    have := (residue_eq_zero_iff _).2 (ind _ ((key c).symm ▸ hc) j)
    simpa [vecMul, dotProduct] using this
  have := congr($this ᵥ* (of a).map (residue A))
  rw [vecMul_vecMul, mul_eq_one_comm.1 inv, vecMul_one, zero_vecMul] at this
  exact congrFun this i

theorem coord_quot {τ : ι → A} {σ : κ → A} (h : IsCoord (Sum.elim τ σ)) (g : A →+* B) (hg : Function.Surjective g)
    (ker : RingHom.ker g = ideal τ) : IsCoord (g ∘ σ) := by
  obtain ⟨_, m, i⟩ : IsCoord τ := h.comp Sum.inl_injective
  have := RegularLocalRings.Indep.quotient ⟨m, i⟩
  have : IsRegularLocalRing B := .of_ringEquiv ((Ideal.quotEquivOfEq ker.symm).trans (g.quotientKerEquivOfSurjective hg))
  obtain ⟨_, mem, ind⟩ := h
  refine ⟨‹_›, fun j => (map_mem_max hg).2 (mem (.inr j)), fun c hc j => ?_⟩
  obtain ⟨c, rfl⟩ := hg.comp_left c
  obtain ⟨x, hx, z, hz, e⟩ := Submodule.mem_sup.1 ((comap_sq hg).le (x := ∑ j, c j * σ j) (by simpa using hc))
  obtain ⟨d, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (ker.le hz)
  exact (map_mem_max hg).2 (ind (Sum.elim (-d) c) (by simpa [← e] using hx) (.inr j))

theorem coord_of_rel [IsRegularLocalRing A] {τ : ι → A} [IsRegularLocalRing (A ⧸ ideal τ)]
    (h : ∀ c : ι → A, ∑ i, c i * τ i = 0 → ∀ i, c i ∈ maximalIdeal A) : IsCoord τ := by
  obtain ⟨n, x, hx, e⟩ := RegularLocalRings.exists_indep (ideal τ)
  refine ⟨‹_›, ideal_le.1 (e.trans_le (ideal_le.2 hx.mem)), fun c hc i => ?_⟩
  obtain ⟨d, hd⟩ := Ideal.mem_span_range_iff_exists_fun.1 (e.le (Ideal.mem_span_range_iff_exists_fun.2 ⟨c, rfl⟩))
  have : ∑ i, c i * τ i ∈ maximalIdeal A * ideal τ := by
    rw [← hd, e]
    exact sum_mem fun j _ => Ideal.mul_mem_mul (hx.indep d (hd ▸ hc) j) (mem_ideal x j)
  obtain ⟨a, ha, e⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ τ _).1 this
  simpa only [sub_add_cancel] using add_mem (h (fun i => c i - a i) (by simp [sub_mul, ← e, Finsupp.sum_fintype]) i) (ha i)

theorem coord_cons [IsNoetherianRing A] [IsLocalRing A] {n : ℕ} {t : A} {y : Fin n → A} (ht : ∀ x, t * x = 0 → x = 0)
    (h : IsCoord (Ideal.Quotient.mk (Ideal.span {t}) ∘ y)) : IsCoord (vecCons t y) := by
  obtain ⟨_, mem, ind⟩ := h
  have hg := Ideal.Quotient.mk_surjective (I := Ideal.span {t})
  have : IsRegularLocalRing (A ⧸ Ideal.ofList [t]) := .of_ringEquiv (Ideal.quotEquivOfEq (I := Ideal.span {t}) (by simp))
  have : IsRegularLocalRing (A ⧸ ideal ![t]) := .of_ringEquiv (Ideal.quotEquivOfEq (I := Ideal.span {t}) (by simp [ideal]))
  have : IsRegularLocalRing A := RegularLocalRings.of_quotient (l := [t])
    ((RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).2 (IsSMulRegular.of_right_eq_zero_of_smul ht))
  obtain ⟨_, m, i⟩ : IsCoord ![t] := coord_of_rel fun c hc => by simp [ht (c 0) (by simpa [mul_comm] using hc)]
  refine ⟨‹_›, Fin.cases (m 0) fun j => (map_mem_max hg).1 (mem j), fun c hc => ?_⟩
  simp only [Fin.sum_univ_succ, cons_val_zero, cons_val_succ] at hc
  have h1 (j : Fin n) : c j.succ ∈ maximalIdeal A := (map_mem_max hg).1 <|
    ind (fun j => Ideal.Quotient.mk _ (c j.succ)) (by simpa using (comap_sq hg).ge (Ideal.mem_sup_left hc)) j
  have h2 : ∑ j : Fin n, c j.succ * y j ∈ maximalIdeal A ^ 2 :=
    sum_mem fun j _ => by rw [sq]; exact Ideal.mul_mem_mul (h1 j) ((map_mem_max hg).1 (mem j))
  exact Fin.cases (i (fun _ => c 0) (by simpa using sub_mem hc h2) 0) h1

theorem regular_of_localization [IsRegularRing A] (M : Submonoid A) [Algebra A B] [IsLocalization M B] [IsLocalRing B] :
    IsRegularLocalRing B := by
  let 𝔭 := (maximalIdeal B).comap (algebraMap A B)
  have : IsLocalization 𝔭.primeCompl B := IsLocalization.of_le M _
    (fun x hx h => h (IsLocalization.map_units B (⟨x, hx⟩ : M))) fun x hx => not_not.1 hx
  exact .of_ringEquiv (IsLocalization.algEquiv 𝔭.primeCompl (Localization.AtPrime 𝔭) B).toRingEquiv

theorem frame_rel {τ : ι → A} (fr : IsFrame τ) (a : ι → A) (h : ∑ i, τ i * a i = 0) (j : ι) : a j ∈ ideal τ := by
  classical
  have := fr.coeff 1 (∑ i, MvPolynomial.C (a i) * MvPolynomial.X i)
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _) (by simp [mul_comm (a _), h]) (.single j 1)
  simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_X, Finsupp.single_left_inj] using this

theorem flat_rel {τ : ι → A} (fr : IsFrame τ) [Algebra A B] [Module.Flat A B] {K : Ideal B} (mem : ∀ i, algebraMap A B (τ i) ∈ K)
    (c : ι → B) (hc : ∑ i, c i * algebraMap A B (τ i) = 0) (j : ι) : c j ∈ K := by
  obtain ⟨k, a, z, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := τ) (x := c)
    (by simpa only [Algebra.smul_def, mul_comm] using hc)
  simp only [h1, Algebra.smul_def]
  exact sum_mem fun l _ => K.mul_mem_right _ ((ideal_le (K := K.comap (algebraMap A B))).2 mem (frame_rel fr _ (h2 l) j))

theorem regular_quot (K : Ideal A) [IsRegularRing (A ⧸ K)] (M : Submonoid A) [Algebra A B] [IsLocalization M B] [IsLocalRing B]
    {K' : Ideal B} (e : K.map (algebraMap A B) = K') (le : K' ≤ maximalIdeal B) : IsRegularLocalRing (B ⧸ K') := by
  subst e
  have : Nontrivial (B ⧸ K.map (algebraMap A B)) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top le)
  have : IsLocalRing (B ⧸ K.map (algebraMap A B)) := .of_surjective' _ Ideal.Quotient.mk_surjective
  exact regular_of_localization (Algebra.algebraMapSubmonoid (A ⧸ K) M)

open Polynomial in
theorem coord_poly {τ : ι → A} (h : IsCoord τ) (M : Submonoid A[X]) [Algebra A[X] B] [IsLocalization M B] [IsLocalRing B]
    (mem : ∀ i, algebraMap A[X] B (C (τ i)) ∈ maximalIdeal B) : IsCoord (algebraMap A[X] B ∘ C ∘ τ) := by
  have fr := h.isFrame
  obtain ⟨_, m, i⟩ := h
  have := RegularLocalRings.Indep.quotient ⟨m, i⟩
  have := RegularLocalRings.isRegularRing A
  have := RegularLocalRings.isRegularRing (A ⧸ ideal τ)
  have : IsRegularLocalRing B := regular_of_localization M
  let K : Ideal A[X] := (ideal τ).map C
  have : IsRegularRing (A[X] ⧸ K) := .of_ringEquiv (R := (A ⧸ ideal τ)[X]) (ideal τ).polynomialQuotientEquivQuotientPolynomial
  have e : K.map (algebraMap A[X] B) = ideal (algebraMap A[X] B ∘ C ∘ τ) := by simp only [K, map_ideal]
  have := regular_quot K M e (ideal_le.2 mem)
  refine coord_of_rel fun c hc j => ?_
  letI : Algebra A B := ((algebraMap A[X] B).comp C).toAlgebra
  have : IsScalarTower A A[X] B := .of_algebraMap_eq' rfl
  have := IsLocalization.flat B M
  have : Module.Flat A B := .trans A A[X] B
  exact flat_rel fr mem c hc j

theorem frame_cancel [IsNoetherianRing A] [IsLocalRing A] {τ : ι → A} (h : IsFrame τ) (i : ι) {x : A} (e : τ i * x = 0) : x = 0 := by
  refine (Ideal.iInf_pow_eq_bot_of_isLocalRing _ h.prime.ne_top).le (Ideal.mem_iInf.2 fun n => ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨P, hP, rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous _ _).1 ih
    rw [P.as_sum, map_sum, pow_succ']
    refine sum_mem fun d hd => ?_
    have := h.coeff _ _ ((MvPolynomial.isHomogeneous_X A i).mul hP) (by simp [e]) (.single i 1 + d)
    rw [MvPolynomial.coeff_X_mul] at this
    rw [MvPolynomial.eval_monomial]
    exact Ideal.mul_mem_mul this ((Ideal.mem_span_pow_iff_exists_isHomogeneous _ _).2
      ⟨_, MvPolynomial.isWeightedHomogeneous_monomial _ d 1 (hP (MvPolynomial.mem_support_iff.1 hd)), by simp [MvPolynomial.eval_monomial]⟩)

structure Three (p r ω : A) : Prop where
  dom : IsDomain A
  prime_p : Prime p
  prime_r : Prime r
  pr : ¬ p ∣ r
  rp : ¬ r ∣ p
  rω : ¬ r ∣ ω
  prime : (Ideal.span {r, ω}).IsPrime
  notMem : p ∉ Ideal.span {r, ω}

theorem three {p r ω : A} (h : IsCoord ![p, r, ω]) : Three p r ω := by
  have one (i : Fin 3) : (Ideal.span {![p, r, ω] i}).IsPrime := by
    simpa [ideal, Function.comp_def] using (h.comp (f := fun _ : Unit => i) (Function.injective_of_subsingleton _)).isFrame.prime
  have two : (ideal ![r, ω]).IsPrime := (h.comp (Fin.succ_injective 2)).isFrame.prime
  obtain ⟨_, -, ind⟩ := h
  have key (a b c : A) (e : a * p + b * r + c * ω = 0) := ind ![a, b, c] (by simp [Fin.sum_univ_three, e])
  have pr : ¬ p ∣ r := fun ⟨c, e⟩ => key (-c) 1 0 (by rw [e]; ring) 1 isUnit_one
  have rp : ¬ r ∣ p := fun ⟨c, e⟩ => key 1 (-c) 0 (by rw [e]; ring) 0 isUnit_one
  refine ⟨RegularLocalRings.isDomain A, (Ideal.span_singleton_prime fun e => rp (by simp [e])).1 (one 0),
    (Ideal.span_singleton_prime fun e => pr (by simp [e])).1 (one 1), pr, rp,
    fun ⟨c, e⟩ => key 0 (-c) 1 (by rw [e]; ring) 2 isUnit_one, by rwa [ideal, range_cons_cons_empty] at two, fun e => ?_⟩
  obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 e
  exact key 1 (-a) (-b) (by rw [← e]; ring) 0 isUnit_one
end ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
