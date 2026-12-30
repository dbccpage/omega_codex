import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Derivatives

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.Purity
open Polynomial

variable {k B C : Type} [Field k] [CommRing B] [CommRing C] [Algebra k C] {Q M : Ideal C}

def IsReducibleAt (Q : Ideal C) (f : C) : Prop := ∃ c ∉ Q, ∃ x ∈ Q, ∃ y ∈ Q, c * f = x * y

theorem IsReducibleAt.map {j : B →+* C} {f : B} (h : IsReducibleAt (Q.comap j) f) : IsReducibleAt Q (j f) :=
  let ⟨c, hc, x, hx, y, hy, e⟩ := h
  ⟨j c, hc, j x, hx, j y, hy, by simpa using congrArg j e⟩

theorem exists_finite_forall_mem_pow (hQ : Q.IsPrime) (n : ℕ) {f : C} (hf : f ∈ Q) :
    ∃ S : Set C, S.Finite ∧ ∀ (B : Type) [CommRing B] (j : B →+* C), Function.Injective j → S ⊆ Set.range j →
      (∀ b, j b ∈ Q → IsReducibleAt Q (j b)) → ∀ b, j b = f → ∃ c ∉ Q.comap j, c * b ∈ Q.comap j ^ n := by
  induction n generalizing f with
  | zero => exact ⟨∅, by simp, fun B _ j _ _ _ b _ => ⟨1, (hQ.comap j).one_notMem, by simp⟩⟩
  | succ n ih =>
    by_cases h : IsReducibleAt Q f
    swap
    · exact ⟨∅, by simp, fun B _ j _ _ hr b e => (h (e ▸ hr b (e ▸ hf))).elim⟩
    obtain ⟨c, hc, x, hx, y, hy, e⟩ := h
    obtain ⟨S, hS, h⟩ := ih hx
    refine ⟨insert c (insert x (insert y S)), by simpa, ?_⟩
    simp only [Set.insert_subset_iff]
    rintro B _ j hj ⟨⟨c, rfl⟩, ⟨x, rfl⟩, ⟨y, rfl⟩, hS⟩ hr b rfl
    obtain ⟨d, hd, hdx⟩ := h B j hj hS hr x rfl
    refine ⟨d * c, (hQ.comap j).mul_notMem hd hc, ?_⟩
    rw [mul_assoc, show c * b = x * y from hj (by simpa using e), ← mul_assoc, pow_succ]
    exact Ideal.mul_mem_mul hdx hy

variable [Algebra B C]

theorem derivation_aeval_sub_mem (δ : Derivation k C C) (h : ∀ b, δ (algebraMap B C b) ∈ Q) (a : C)
    (P : B[X]) : δ (aeval a P) - aeval a (derivative P) * δ a ∈ Q := by
  induction P using Polynomial.induction_on' with
  | add P P' hP hP' => simpa only [map_add, add_mul, add_sub_add_comm] using add_mem hP hP'
  | monomial n b =>
    convert Q.mul_mem_left (a ^ n) (h b) using 1
    simp only [derivative_monomial, aeval_monomial, δ.leibniz, δ.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
      map_mul, map_natCast]
    ring

theorem derivation_mem [CharZero k] [Algebra.IsIntegral B C] (hQ : Q.IsPrime) (δ : Derivation k C C)
    (h : ∀ b, δ (algebraMap B C b) ∈ Q) (hδ : ∀ a ∈ Q, δ a ∈ Q) (a : C) : δ a ∈ Q := by
  by_contra ha
  obtain ⟨P, hP, (e : aeval a P = 0)⟩ := Algebra.IsIntegral.isIntegral (R := B) a
  have hn : ∀ n, aeval a (derivative^[n] P) ∈ Q := by
    intro n
    induction n with
    | zero => simp [e]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hQ.mem_or_mem ((Q.sub_mem_iff_right (hδ _ ih)).1
        (derivation_aeval_sub_mem δ h a _))).resolve_right ha
  have := hn P.natDegree
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, hasseDeriv_natDegree_eq_C, hP.leadingCoeff] at this
  refine hQ.ne_top (Q.eq_top_of_isUnit_mem this ?_)
  simpa using (Nat.cast_ne_zero (R := k).2 P.natDegree.factorial_ne_zero).isUnit.map (algebraMap k C)

theorem exists_inertia [Infinite k] {G : Type} [Group G] [Finite G] [MulSemiringAction G C]
    [SMulCommClass G k C] [Algebra.IsInvariant B C G] (hQ : Q.IsPrime) (δ : Derivation k C C)
    (h : ∀ b, δ (algebraMap B C b) ∈ Q) {a : C} (ha : δ a ∉ Q) : ∃ σ : G, σ ≠ 1 ∧ ∀ a : C, σ • a - a ∈ Q := by
  classical
  have := Fintype.ofFinite G
  by_contra! hG
  let l : G → C →ₗ[k] C := fun σ => if σ = 1 then δ.toLinearMap else DistribSMul.toLinearMap k C σ - .id
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun σ => (Q.restrictScalars k).comap (l σ)) fun σ => by
      rw [Ne, Submodule.eq_top_iff', not_forall]
      by_cases e : σ = 1
      · exact ⟨a, by simpa [l, e] using ha⟩
      · simpa [l, e] using hG σ e
  obtain ⟨P, hP⟩ := (mem_lifts _).1 (Algebra.IsInvariant.charpoly_mem_lifts B C G x)
  have hm := derivation_aeval_sub_mem δ h x P
  rw [← eval_map_algebraMap, ← eval_map_algebraMap, ← derivative_map, hP, MulSemiringAction.eval_charpoly,
    MulSemiringAction.charpoly_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)] at hm
  replace hm : (∏ σ ∈ Finset.univ.erase (1 : G), (x - σ • x)) * δ x ∈ Q := by simpa [eval_prod] using hm
  obtain ⟨σ, hσ, e⟩ := Ideal.IsPrime.prod_mem_iff.1
    ((hQ.mem_or_mem hm).resolve_right (by simpa [l] using hx 1))
  exact hx σ (by simpa [l, Finset.ne_of_mem_erase hσ] using Q.neg_mem e)

theorem exists_derivation_comp {N : Type} [AddCommGroup N] [Module k N] [Module C N] [IsScalarTower k C N]
    (E : Derivation k C N) (l : C →ₗ[C] N) (hl : Function.Injective l) (h : ∀ a, ∃ b, l b = E a) :
    ∃ δ : Derivation k C C, ∀ a, l (δ a) = E a := by
  choose δ hδ using h
  refine ⟨.mk' ⟨⟨δ, fun a b => hl (by simp [hδ])⟩, fun c a => hl (by simp [hδ])⟩ fun a b => hl ?_, hδ⟩
  change l (δ _) = l (a • δ b + b • δ a)
  simp only [map_add, map_smul, hδ, E.leibniz]

variable [IsDomain C]

theorem exists_derivation_div (E : Derivation k C C) {c : C} (hc : c ≠ 0) (h : ∀ a, c ∣ E a) :
    ∃ δ : Derivation k C C, ∀ a, c * δ a = E a :=
  exists_derivation_comp E (LinearMap.mulLeft C c) (mul_right_injective₀ hc) fun a =>
    (h a).elim fun b e => ⟨b, e.symm⟩

theorem dvd_of_forall_mem [IsNoetherianRing C] [IsIntegrallyClosed C] {c u : C} (hc : c ≠ 0) (hcQ : c ∈ Q)
    (h : ∀ x ∈ Q, ∃ y ∈ Q, c * y = x * u) : c ∣ u := by
  have hinj := IsFractionRing.injective C (FractionRing C)
  have hc' := (map_ne_zero_iff _ hinj).2 hc
  obtain ⟨v, hv⟩ := IsIntegrallyClosed.isIntegral_iff.1 <| isIntegral_of_smul_mem_submodule
    (Submodule.map (Algebra.linearMap C (FractionRing C)) Q)
    ((Submodule.ne_bot_iff _).2 ⟨_, ⟨c, hcQ, rfl⟩, hc'⟩) ((IsNoetherian.noetherian Q).map _)
    (algebraMap C (FractionRing C) u / algebraMap C _ c) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, e⟩ := h x hx
      refine ⟨y, hy, ?_⟩
      simp only [Algebra.linearMap_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hc', ← map_mul, ← map_mul, mul_comm, e, mul_comm])
  exact ⟨v, hinj (by rw [map_mul, hv, mul_div_cancel₀ _ hc'])⟩

variable (k B) in
structure IsRamifiedDivisor (Q : Ideal C) : Prop where
  isPrime : Q.IsPrime
  height_le : Q.height ≤ 1
  exists_derivation : ∃ (δ : Derivation k C C) (a : C), (∀ b, δ (algebraMap B C b) ∈ Q) ∧ δ a ∉ Q
  isReducibleAt : ∀ b, algebraMap B C b ∈ Q → IsReducibleAt Q (algebraMap B C b)

variable [CharZero k] [Algebra.IsIntegral B C]

theorem exists_isRamifiedDivisor_of_pole [IsNoetherianRing C] [IsIntegrallyClosed C] [M.IsPrime]
    (E : Derivation k C C) {c : C} (hc : c ≠ 0) (hE : ∀ b, c ∣ E (algebraMap B C b))
    (hM : ∀ x, (∀ a, c ∣ x * E a) → x ∈ M) : ∃ Q ≤ M, IsRamifiedDivisor k B Q := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal C, ∀ x, x ∈ I ↔ ∀ a, c ∣ x * E a :=
    ⟨(Ideal.span {c}).colon (Set.range E), by simp [Submodule.mem_colon, Ideal.mem_span_singleton]⟩
  obtain ⟨Q, hmin, hQM⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := M) fun x hx => hM x ((hI x).1 hx)
  rw [← Ideal.annihilator_quotient (I := I)] at hmin
  obtain ⟨hQ, u, hu⟩ := isAssociatedPrime_iff.1
    (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes C (C ⧸ I) hmin)
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective I u
  replace hu : ∀ x, x ∈ Q ↔ ∀ a, c ∣ x * u * E a := fun x => by
    rw [hu, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, hI, smul_eq_mul]
  have hδ : ∀ x ∈ Q, ∃ δ : Derivation k C C, ∀ a, c * δ a = x * u * E a := fun x hx =>
    exists_derivation_div ((x * u) • E) hc ((hu x).1 hx)
  choose! δ hδ using hδ
  have hcomm : ∀ x ∈ Q, ∀ y ∈ Q, ∀ a, δ x a * y = x * δ y a := fun x hx y hy a =>
    mul_left_cancel₀ hc (by linear_combination y * hδ x hx a - x * hδ y hy a)
  have hB : ∀ x ∈ Q, ∀ b, δ x (algebraMap B C b) ∈ Q := fun x hx b => by
    obtain ⟨d, e⟩ := hE b
    exact Q.mem_of_dvd ⟨u * d, mul_left_cancel₀ hc (by rw [hδ x hx, e]; ring)⟩ hx
  obtain ⟨π, hπ, a, ha⟩ : ∃ π ∈ Q, ∃ a, δ π a ∉ Q := by
    by_contra! h
    exact hQ.one_notMem <| (hu 1).2 fun a => dvd_of_forall_mem hc
      ((hu c).2 fun a => ⟨u * E a, by ring⟩) fun x hx => ⟨_, h x hx a, by rw [hδ x hx]; ring⟩
  refine ⟨Q, hQM, hQ, ?_, ⟨_, a, hB π hπ, ha⟩, fun b hb => ⟨_, ha, π, hπ, _, ?_, hcomm π hπ _ hb a⟩⟩
  · refine Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {π}) Q
      ⟨⟨hQ, by simpa using hπ⟩, fun P hP hPQ x hx => ?_⟩
    exact (hP.1.mem_or_mem (hP.2 (Ideal.mem_span_singleton.2 ⟨_, hcomm π hπ x hx a⟩))).resolve_left
      fun e => ha (hPQ e)
  · by_contra hne
    refine hne (derivation_mem hQ _ (hB _ hb) (fun x hx => (hQ.mem_or_mem ?_).resolve_left hne) a)
    have e := congrArg (δ (algebraMap B C b)) (hcomm _ hb x hx a)
    simp only [Derivation.leibniz, smul_eq_mul] at e
    rw [eq_sub_of_add_eq e]
    exact sub_mem (add_mem (Q.mul_mem_right _ hb) (Q.mul_mem_left _ (hB _ hb b))) (Q.mul_mem_right _ hx)

variable [Algebra k B] [IsScalarTower k B C]

theorem mul_map_derivation (σ : C ≃ₐ[B] C) {D : B → B} {E : Derivation k C C} {c : C}
    (hE : ∀ b, E (algebraMap B C b) = c * algebraMap B C (D b)) (a : C) : c * σ (E a) = σ c * E (σ a) := by
  obtain ⟨E', hE'⟩ : ∃ E' : Derivation k C C, ∀ a, E' a = σ (E (σ.symm a)) :=
    ⟨.mk' ((σ.restrictScalars k).toLinearMap ∘ₗ E.toLinearMap ∘ₗ (σ.symm.restrictScalars k).toLinearMap)
      (by simp), fun _ => rfl⟩
  simpa [hE', sub_eq_zero] using derivation_mem (B := B) Ideal.isPrime_bot (c • E' - σ c • E)
    (fun b => by simp [hE', hE, mul_left_comm]) (by simp) (σ a)

variable [FaithfulSMul B C] [Algebra.FiniteType k C]

variable (C) in
theorem exists_derivation_lift (D : Derivation k B B) :
    ∃ c ≠ 0, ∃ E : Derivation k C C, ∀ b, E (algebraMap B C b) = c * algebraMap B C (D b) := by
  have := (FaithfulSMul.algebraMap_injective B C).isDomain
  have : Algebra.FormallyEtale B (FractionRing C) := by
    let := FractionRing.liftAlgebra B (FractionRing C)
    have := charZero_of_injective_algebraMap (algebraMap k (FractionRing B)).injective
    have : Algebra.IsAlgebraic (FractionRing B) (FractionRing C) := isAlgebraic_of_isFractionRing B C ..
    have := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing B) (nonZeroDivisors B)
    have := Algebra.FormallyEtale.of_isSeparable (FractionRing B) (FractionRing C)
    exact .comp B (FractionRing B) _
  obtain ⟨E, hE⟩ : ∃ E : Derivation k C (FractionRing C), ∀ b, E (algebraMap B C b) = algebraMap B _ (D b) := by
    have h := KaehlerDifferential.isBaseChange_of_formallyEtale k B (FractionRing C)
    let l := Algebra.linearMap B (FractionRing C) ∘ₗ D.liftKaehlerDifferential
    refine ⟨((h.lift l).compDer (KaehlerDifferential.D k _)).compAlgebraMap C, fun b => ?_⟩
    simpa [l, ← IsScalarTower.algebraMap_apply] using h.lift_eq l (KaehlerDifferential.D k B b)
  obtain ⟨c, hc, h⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors C)
    (Submodule.fg_range E.liftKaehlerDifferential)
  have hinj := IsFractionRing.injective C (FractionRing C)
  obtain ⟨δ, hδ⟩ := exists_derivation_comp (c • E) (Algebra.linearMap C _) hinj fun a =>
    h _ ⟨_, E.liftKaehlerDifferential_comp_D a⟩
  refine ⟨c, nonZeroDivisors.ne_zero hc, δ, fun b => hinj ((hδ _).trans ?_)⟩
  rw [Derivation.smul_apply, hE, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]

theorem exists_isRamifiedDivisor [Algebra.Smooth k B] [IsIntegrallyClosed C] (χ : C →ₐ[k] k) (σ : C ≃ₐ[B] C)
    (hσ : ∀ a, χ (σ a) = χ a) {a : C} (ha : σ a ≠ a) : ∃ Q ≤ RingHom.ker χ, IsRamifiedDivisor k B Q := by
  have := (FaithfulSMul.algebraMap_injective B C).isDomain
  have := Algebra.FiniteType.isNoetherianRing k C
  have := RingHom.ker_isPrime χ
  by_contra hQ
  have hlift : ∀ D : Derivation k B B, ∃ c, χ c ≠ 0 ∧ ∃ E : Derivation k C C,
      ∀ b, E (algebraMap B C b) = c * algebraMap B C (D b) := fun D => by
    obtain ⟨c, hc, E, hE⟩ := exists_derivation_lift C D
    have := mt (exists_isRamifiedDivisor_of_pole E hc fun b => ⟨_, hE b⟩) hQ
    push Not at this
    obtain ⟨x, hx, hχ⟩ := this
    obtain ⟨δ, hδ⟩ := exists_derivation_div (x • E) hc hx
    exact ⟨x, hχ, δ, fun b => mul_left_cancel₀ hc (by simp [hδ, hE, mul_left_comm])⟩
  let I : Ideal C := .span (.range fun a => σ a - a)
  have hI : ∀ a, σ a - a ∈ I := fun a => Ideal.subset_span ⟨a, rfl⟩
  have hIχ : I ≤ RingHom.ker χ := Ideal.span_le.2 (Set.range_subset_iff.2 fun a => by simp [hσ])
  obtain ⟨J, hJ⟩ : ∃ J : Ideal C, ∀ x, x ∈ J ↔ ∃ d, χ d ≠ 0 ∧ d * x ∈ I :=
    ⟨(I.map (algebraMap C (Localization.AtPrime (RingHom.ker χ)))).under C,
      IsLocalization.algebraMap_mem_map_algebraMap_iff (RingHom.ker χ).primeCompl _ I⟩
  refine Ideal.under_ne_bot_of_integral_mem (R := B) (I := J) (sub_ne_zero.2 ha)
    ((hJ _).2 ⟨1, by simp, by simpa using hI a⟩) (Algebra.IsIntegral.isIntegral _) <|
    eq_bot_of_derivation_mem (χ.comp (IsScalarTower.toAlgHom k B C)) (fun b hb => ?_) fun D b hb => ?_
  · obtain ⟨d, hd, e⟩ := (hJ _).1 hb
    simpa [hd] using hIχ e
  obtain ⟨d, hd, e⟩ := (hJ _).1 hb
  obtain ⟨c, hc, E, hE⟩ := hlift D
  have hEI : ∀ x ∈ I, σ c * E x ∈ I := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      convert sub_mem (I.mul_mem_left c (hI (E x))) (I.mul_mem_left (E x) (hI c)) using 1
      rw [map_sub]
      linear_combination -mul_map_derivation σ hE x
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using add_mem hx hy
    | smul y x h hx =>
      convert add_mem (I.mul_mem_left y hx) (I.mul_mem_left (σ c * E y) h) using 1
      simp only [smul_eq_mul, E.leibniz]; ring
  refine (hJ _).2 ⟨σ c * c * d * d, by simp [hσ, hc, hd], ?_⟩
  convert sub_mem (I.mul_mem_left d (hEI _ e)) (I.mul_mem_left (σ c * E d) e) using 1
  simp only [smul_eq_mul, E.leibniz, hE]; ring

end MainClauses.AnabelianReciprocity.Forms.Hecke.Purity
