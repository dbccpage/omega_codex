import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ApproximationUltrapower

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
open Filter Topology Polynomial

theorem eventually_forall_of_sequences {T : Type} {l : Filter ℕ} {P : ℕ → T → Prop}
    (h : ∀ t : ℕ → T, ∀ᶠ n in l, P n (t n)) : ∀ᶠ n in l, ∀ t, P n t := by
  cases isEmpty_or_nonempty T
  · exact .of_forall fun _ t => isEmptyElim t
  choose t ht using fun n => (forall_imp_iff_exists_imp (p := P n)).1 id
  exact (h t).mono ht

section normal
variable (R : Type) {Ω M : Type} [Field R] [Field Ω] [Field M] [Algebra R Ω]

theorem exists_algEquiv_of_agree [Normal R Ω] (f g : Ω →+* M)
    (h : ∀ r, g (algebraMap R Ω r) = f (algebraMap R Ω r)) : ∃ s : Ω ≃ₐ[R] Ω, ∀ y, g y = f (s y) := by
  algebraize [f, f.comp (algebraMap R Ω)]
  exact ⟨AlgHom.restrictNormal' (⟨g, h⟩ : Ω →ₐ[R] M) Ω, fun y =>
    (AlgHom.restrictNormal_commutes (⟨g, h⟩ : Ω →ₐ[R] M) Ω y).symm⟩

variable {R} in
theorem eventually_nhds_apply_eq [Algebra.IsIntegral R Ω] (s : Ω ≃ₐ[R] Ω) (y : Ω) :
    ∀ᶠ u : Ω ≃ₐ[R] Ω in 𝓝 s, u y = s y := by
  filter_upwards [((stabilizer_isOpen_of_isIntegral (K := R) y).preimage
    (f := fun u : Ω ≃ₐ[R] Ω => s⁻¹ * u) (by fun_prop)).mem_nhds (x := s) (by simp)] with u hu
  exact s.symm_apply_eq.1 hu

theorem exists_stable_finset [Algebra.IsIntegral R Ω] (Y : Finset Ω) :
    ∃ Z, Y ⊆ Z ∧ ∀ s : Ω ≃ₐ[R] Ω, ∀ y ∈ Z, s y ∈ Z := by
  obtain ⟨Z, hZ⟩ := (Y.finite_toSet.biUnion fun y _ => (minpoly R y).rootSet_finite Ω).exists_finset
  simp only [Set.mem_iUnion] at hZ
  refine ⟨Z, fun y hy => (hZ y).2 ⟨y, hy, mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral y), minpoly.aeval R y⟩⟩, fun s y hy => ?_⟩
  obtain ⟨z, hz, h⟩ := (hZ y).1 hy
  exact (hZ _).2 ⟨z, hz, rootSet_mapsTo s.toAlgHom h⟩

end normal

section polynomials
variable {A B : Type} [CommRing A] [CommRing B]

theorem ultraMap_injective {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (ultraMap fun _ => f) :=
  germ_surjective.forall₂.2 fun _ _ h => germ_eq_iff.2 ((germ_eq_iff.1 h).mono fun _ hn => hf hn)

theorem ultraMap_ultraMap {D : Type} [CommRing D] (f : ℕ → A →+* B) (g : ℕ → B →+* D) :
    ∀ a, ultraMap g (ultraMap f a) = ultraMap (fun n => (g n).comp (f n)) a :=
  germ_surjective.forall.2 fun _ => rfl

theorem eventually_isIntegralElem {f : A →+* B} {b : ℕ → B}
    (h : (ultraMap fun _ => f).IsIntegralElem (germ b)) :
    ∀ᶠ n in hyperfilter ℕ, f.IsIntegralElem (b n) := by
  obtain ⟨P, hP, h⟩ := h
  obtain ⟨Q, rfl, -, hQ⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective germ_surjective P) hP
  have e := eval_map_germ (Q.map (f.compLeft ℕ)) b
  simp only [eval_map, eval₂_map] at e h
  exact (germ_eq_zero.1 (e.symm.trans h)).mono fun n hn =>
    ⟨Q.map (Pi.evalRingHom _ n), hQ.map _, (eval₂_map ..).trans hn⟩

def ultraPolynomial : (Ultrapower A)[X] →+* Ultrapower A[X] :=
  eval₂RingHom (ultraMap fun _ => C) (germ fun _ => X)

theorem ultraPolynomial_map (P : (ℕ → A)[X]) :
    ultraPolynomial (P.map germ) = germ fun n => P.map (Pi.evalRingHom _ n) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [Polynomial.map_add, map_add, hP, hQ]; rfl
  | monomial i a =>
    simp only [map_monomial, ultraPolynomial, coe_eval₂RingHom, eval₂_monomial]
    simp only [← C_mul_X_pow_eq_monomial]
    rfl

theorem ultraPolynomial_injective : Function.Injective (ultraPolynomial (A := A)) := by
  refine (injective_iff_map_eq_zero _).2 <| (map_surjective _ germ_surjective).forall.2 fun P h => ?_
  rw [ultraPolynomial_map, germ_eq_zero] at h
  ext i
  rw [coeff_map, coeff_zero, germ_eq_zero]
  exact h.mono fun n hn => by simpa using congrArg (coeff · i) hn

theorem exists_ultraPolynomial_eq [IsDomain A] {Q : Ultrapower A[X]}
    (h : ultraPolynomial.IsIntegralElem Q) : ∃ P, ultraPolynomial P = Q := by
  obtain rfl | hQ := eq_or_ne Q 0
  · exact ⟨0, map_zero _⟩
  have := (ultraMap_injective (IsFractionRing.injective A[X] (FractionRing A[X]))).isDomain
  let := (ultraPolynomial (A := A)).toAlgebra
  obtain ⟨P, hP, R, e⟩ := (IsIntegral.isAlgebraic (R := (Ultrapower A)[X]) h).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hQ)
  obtain ⟨P, rfl⟩ := map_surjective _ germ_surjective P
  obtain ⟨Q, rfl⟩ := germ_surjective Q
  obtain ⟨R, rfl⟩ := germ_surjective R
  rw [← map_ne_zero_iff _ ultraPolynomial_injective, ultraPolynomial_map, Ne, germ_eq_zero,
    ← Ultrafilter.eventually_not] at hP
  rw [RingHom.algebraMap_toAlgebra, ultraPolynomial_map, ← map_mul, germ_eq_iff] at e
  refine ⟨(∑ i ∈ .range (P.natDegree + 1), monomial i fun n => (Q n).coeff i).map germ, ?_⟩
  rw [ultraPolynomial_map, germ_eq_iff]
  filter_upwards [hP, e] with n hP e
  simp only [Polynomial.map_sum, map_monomial]
  exact ((Q n).as_sum_range' _
    (Nat.lt_succ_of_le ((natDegree_le_of_dvd ⟨R n, e⟩ hP).trans natDegree_map_le))).symm

end polynomials

section line
variable (κ Ω : Type) [Field κ] [Field Ω] [Algebra (RatFunc κ) Ω]

def ofPolynomial : κ[X] →+* Ω := (algebraMap (RatFunc κ) Ω).comp (algebraMap _ _)

theorem ofPolynomial_injective : Function.Injective (ofPolynomial κ Ω) :=
  (algebraMap (RatFunc κ) Ω).injective.comp (IsFractionRing.injective _ _)

@[simp] theorem ofPolynomial_X : ofPolynomial κ Ω X = coordinate κ Ω := rfl

variable [Algebra κ Ω] [IsScalarTower κ (RatFunc κ) Ω]

@[simp] theorem ofPolynomial_C (c : κ) : ofPolynomial κ Ω (C c) = algebraMap κ Ω c :=
  (IsScalarTower.algebraMap_apply κ (RatFunc κ) Ω c).symm

variable {κ Ω}

theorem agree_on_ratFunc {M : Type} [Field M] (f g : Ω →+* M)
    (hc : ∀ c, f (algebraMap κ Ω c) = g (algebraMap κ Ω c))
    (hx : f (coordinate κ Ω) = g (coordinate κ Ω)) (r : RatFunc κ) :
    f (algebraMap _ Ω r) = g (algebraMap _ Ω r) := by
  have : f.comp (ofPolynomial κ Ω) = g.comp (ofPolynomial κ Ω) :=
    Polynomial.ringHom_ext (by simpa using hc) hx
  exact RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors κ[X])
    (j := f.comp (algebraMap (RatFunc κ) Ω)) (k := g.comp (algebraMap _ _)) this) r

variable (Ω) in
theorem exists_ringEquiv_over [IsAlgClosure (RatFunc κ) Ω] (σ : κ ≃+* κ) : ∃ t : Ω ≃+* Ω,
    (∀ c, t (algebraMap κ Ω c) = algebraMap κ Ω (σ c)) ∧ t (coordinate κ Ω) = coordinate κ Ω := by
  obtain ⟨t, ht⟩ : ∃ t : Ω ≃+* Ω, ∀ P, t (ofPolynomial κ Ω P) = ofPolynomial κ Ω (mapEquiv σ P) :=
    ⟨IsAlgClosure.equivOfEquiv Ω Ω
      (IsFractionRing.ringEquivOfRingEquiv (K := RatFunc κ) (L := RatFunc κ) (mapEquiv σ)), fun P =>
      (IsAlgClosure.equivOfEquiv_algebraMap ..).trans
        (congrArg (algebraMap _ Ω) (IsFractionRing.ringEquivOfRingEquiv_algebraMap ..))⟩
  exact ⟨t, fun c => by simpa using ht (C c), by simpa using ht X⟩

end line

variable {κ κ' Ω Ω' : Type} [Field κ] [Field κ'] [Field Ω] [Field Ω'] [Algebra κ Ω] [Algebra κ' Ω']
  [Algebra (RatFunc κ) Ω] [Algebra (RatFunc κ') Ω'] [IsScalarTower κ (RatFunc κ) Ω]
  [IsScalarTower κ' (RatFunc κ') Ω'] {ι : Ω →+* Ultrapower Ω'} {ψ : κ →+* Ultrapower κ'}

theorem eventually_injOn (ι : Ω →+* Ultrapower Ω') (Y : Finset Ω) :
    ∀ᶠ n in hyperfilter ℕ, Set.InjOn (fun y => term (ι y) n) Y :=
  Y.eventually_all.2 fun _ _ => Y.eventually_all.2 fun z _ => Ultrafilter.eventually_imp.2 fun h =>
    .of_forall fun _ => ι.injective ((eq_germ_iff.2 h).trans (germ_term (ι z)))

theorem comp_ultraPolynomial : (ultraMap fun _ => ofPolynomial κ' Ω').comp ultraPolynomial =
    eval₂RingHom (ultraMap fun _ => algebraMap κ' Ω') (germ fun _ => coordinate κ' Ω') :=
  Polynomial.ringHom_ext (germ_surjective.forall.2 fun c => by simp [ultraPolynomial])
    (by simp [ultraPolynomial])

theorem injective_eval_coordinate : Function.Injective
    (eval₂RingHom (ultraMap fun _ => algebraMap κ' Ω') (germ fun _ => coordinate κ' Ω')) := by
  rw [← comp_ultraPolynomial]
  exact (ultraMap_injective (ofPolynomial_injective κ' Ω')).comp ultraPolynomial_injective

theorem extends_iff : Extends ι ψ ↔ ι.comp (ofPolynomial κ Ω) =
    (ultraMap fun _ => ofPolynomial κ' Ω').comp (ultraPolynomial.comp (mapRingHom ψ)) := by
  rw [← RingHom.comp_assoc, comp_ultraPolynomial]
  exact ⟨fun h => Polynomial.ringHom_ext (by simpa using h.1) (by simpa using h.2), fun h =>
    ⟨fun c => by simpa using RingHom.congr_fun h (C c), by simpa using RingHom.congr_fun h X⟩⟩

theorem Extends.exists_ratFunc (h : Extends ι ψ) (f : RatFunc κ) :
    ∃ f' : ℕ → RatFunc κ', ι (algebraMap _ Ω f) = germ fun n => algebraMap _ Ω' (f' n) := by
  have hP (P) : ι (ofPolynomial κ Ω P) ∈ (ultraMap fun _ => algebraMap (RatFunc κ') Ω').fieldRange :=
    ⟨ultraMap (fun _ => algebraMap κ'[X] _) _,
      (ultraMap_ultraMap ..).trans (RingHom.congr_fun (extends_iff.1 h) P).symm⟩
  obtain ⟨f', hf⟩ := germ_surjective.exists.1 (div_mem (hP f.num) (hP f.denom))
  refine ⟨f', .trans ?_ hf.symm⟩
  simp only [ofPolynomial, RingHom.comp_apply, ← map_div₀, f.num_div_denom]

theorem Extends.exists_ofPolynomial_eq [IsAlgClosed κ] (h : Extends ι ψ) {y : Ω}
    (hy : (ofPolynomial κ Ω).IsIntegralElem y) {f : ℕ → RatFunc κ'}
    (hf : ι y = germ fun n => algebraMap _ Ω' (f n)) : ∃ P, ofPolynomial κ Ω P = y := by
  replace hy := hy.map ι
  rw [extends_iff.1 h] at hy
  obtain ⟨Q, hQ⟩ : ∃ Q, ι y = ultraMap (fun _ => ofPolynomial κ' Ω') Q := by
    obtain ⟨Q, hQ⟩ := ((eventually_isIntegralElem (hf ▸ hy.of_comp)).mono fun n hn =>
      IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral κ'[X] (f n) from
        RingHom.IsIntegralElem.of_map (algebraMap (RatFunc κ') Ω').injective hn)).choice
    exact ⟨germ Q, hf.trans (germ_eq_iff.2 (hQ.mono fun n hn => congrArg (algebraMap _ Ω') hn.symm))⟩
  rw [hQ] at hy
  replace hy := hy.of_map (ultraMap_injective (ofPolynomial_injective κ' Ω'))
  obtain ⟨Q, rfl⟩ := exists_ultraPolynomial_eq hy.of_comp
  let := ψ.toAlgebra
  obtain ⟨P, rfl⟩ : Q ∈ lifts ψ := (lifts_iff_coeff_lifts Q).2 fun i =>
    minpoly.mem_range_of_degree_eq_one κ _ (IsAlgClosed.degree_eq_one_of_irreducible κ
      (minpoly.irreducible (IsIntegral.coeff (hy.of_map ultraPolynomial_injective) i)))
  exact ⟨P, ι.injective ((RingHom.congr_fun (extends_iff.1 h) P).trans hQ.symm)⟩

variable [IsAlgClosure (RatFunc κ) Ω]

theorem Extends.exists_algebraMap_eq [IsAlgClosed κ] (h : Extends ι ψ) {y : Ω} {f : ℕ → RatFunc κ'}
    (hf : ι y = germ fun n => algebraMap _ Ω' (f n)) : ∃ r, algebraMap (RatFunc κ) Ω r = y := by
  let := (ofPolynomial κ Ω).toAlgebra
  have : IsScalarTower κ[X] (RatFunc κ) Ω := .of_algebraMap_eq' rfl
  obtain ⟨Q, hQ, hy⟩ := ((IsFractionRing.isAlgebraic_iff κ[X] (RatFunc κ) Ω).2
    (Algebra.IsAlgebraic.isAlgebraic y)).exists_integral_multiple
  obtain ⟨q, hq⟩ := h.exists_ratFunc (algebraMap _ _ Q)
  obtain ⟨P, hP⟩ := h.exists_ofPolynomial_eq (y := ofPolynomial κ Ω Q * y) hy (f := q * f) (by
    simp only [map_mul, ofPolynomial, RingHom.comp_apply, hq, hf, Pi.mul_apply]
    rfl)
  exact ⟨algebraMap _ _ P / algebraMap _ _ Q, (map_div₀ ..).trans (div_eq_of_eq_mul
    ((map_ne_zero_iff _ (ofPolynomial_injective κ Ω)).2 hQ) (hP.trans (mul_comm ..)))⟩

theorem Extends.exists_limit (h : Extends ι ψ) (t : ℕ → Ω' ≃ₐ[RatFunc κ'] Ω') :
    ∃ s : Ω ≃ₐ[RatFunc κ] Ω, ∀ y, ultraMap (fun n => (t n : Ω' →+* Ω')) (ι y) = ι (s y) :=
  exists_algEquiv_of_agree _ ι ((ultraMap _).comp ι) fun r => by
    obtain ⟨f, hf⟩ := h.exists_ratFunc r
    simp [hf]

theorem Extends.eventually_monodromy (h : Extends ι ψ) (Y : Finset Ω) :
    ∀ᶠ n in hyperfilter ℕ, ∀ t : Ω' ≃ₐ[RatFunc κ'] Ω', ∃ s : Ω ≃ₐ[RatFunc κ] Ω,
      ∀ y ∈ Y, t (term (ι y) n) = term (ι (s y)) n :=
  eventually_forall_of_sequences fun t => let ⟨s, hs⟩ := h.exists_limit t
    (Y.eventually_all.2 fun y _ => ultraMap_eq_iff.1 (hs y)).mono fun _ hn => ⟨s, hn⟩

def IsInertial (s : Ω ≃ₐ[RatFunc κ] Ω) : Prop :=
  ∃ V : ValuationSubring Ω, (∀ c, algebraMap κ Ω c ∈ V) ∧ ∀ y ∈ V, s y - y ∈ V.nonunits

theorem Extends.eventually_inertia (h : Extends ι ψ) (Y : Finset Ω) :
    ∀ᶠ n in hyperfilter ℕ, ∀ t : {t : Ω' ≃ₐ[RatFunc κ'] Ω' // IsInertial t},
      ∃ s : Ω ≃ₐ[RatFunc κ] Ω, IsInertial s ∧ ∀ y ∈ Y, t.1 (term (ι y) n) = term (ι (s y)) n := by
  refine eventually_forall_of_sequences fun t => ?_
  obtain ⟨s, hs⟩ := h.exists_limit fun n => (t n).1
  choose V hV ht using fun n => (t n).2
  obtain ⟨W, hW⟩ := exists_valuationSubring V
  refine (Y.eventually_all.2 fun y _ => ultraMap_eq_iff.1 (hs y)).mono fun _ hn =>
    ⟨s, ⟨W.comap ι, fun c => ?_, fun y hy => ?_⟩, hn⟩
  · rw [W.mem_comap, h.map_const, ← germ_term (ψ c), ultraMap_germ, hW]
    exact .of_forall fun n => hV n _
  · obtain ⟨a, ha⟩ := germ_surjective (ι y)
    rw [W.mem_comap, ← ha, hW] at hy
    rw [ValuationSubring.mem_nonunits_iff_or, W.mem_comap, ← map_eq_zero ι, map_inv₀, map_sub, ← hs,
      ← ha, ultraMap_germ, ← map_sub]
    exact (Ultrafilter.eventually_or.1 (hy.mono fun n hn => (V n).mem_nonunits_iff_or.1
      (ht n _ hn))).imp germ_eq_zero.2 fun h => (hW _).not.2 (Ultrafilter.eventually_not.1 h)

variable [IsAlgClosure (RatFunc κ') Ω']

variable (Ω Ω') in
theorem exists_extends (ψ : κ →+* Ultrapower κ') : ∃ ι : Ω →+* Ultrapower Ω', Extends ι ψ := by
  have := IsAlgClosure.isAlgClosed (RatFunc κ') (K := Ω')
  have := isAlgClosed_ultrapower Ω'
  have hinj : Function.Injective
      ((ultraMap fun _ => ofPolynomial κ' Ω').comp (ultraPolynomial.comp (mapRingHom ψ))) :=
    (ultraMap_injective (ofPolynomial_injective κ' Ω')).comp
      (ultraPolynomial_injective.comp (map_injective ψ ψ.injective))
  let := (IsFractionRing.lift (K := RatFunc κ) hinj).toAlgebra
  have ι : Ω →ₐ[RatFunc κ] Ultrapower Ω' := IsAlgClosed.lift
  exact ⟨ι, extends_iff.2 <| RingHom.ext fun P =>
    (ι.commutes _).trans (IsFractionRing.lift_algebraMap hinj P)⟩

variable [IsAlgClosed κ] [CharZero κ] [CharZero κ']

theorem Extends.exists_automorphisms (h : Extends ι ψ) (s : Ω ≃ₐ[RatFunc κ] Ω) (Y : Finset Ω) :
    ∃ t : ℕ → Ω' ≃ₐ[RatFunc κ'] Ω', ∀ y ∈ Y, ultraMap (fun n => (t n : Ω' →+* Ω')) (ι y) = ι (s y) := by
  choose lim hlim using h.exists_limit
  let H := (MonoidHom.mk' lim fun t u => AlgEquiv.ext fun y => ι.injective <| by
    rw [AlgEquiv.mul_apply, ← hlim, ← hlim, ← hlim, ultraMap_ultraMap]
    rfl).range
  have hs : s ∈ H.topologicalClosure := by
    refine (InfiniteGalois.fixingSubgroup_fixedField ⟨_, H.isClosed_topologicalClosure⟩).le ?_
    rintro ⟨y, hy⟩
    obtain ⟨f, hf⟩ := ((eventually_forall_of_sequences
      (P := fun n (t : Ω' ≃ₐ[RatFunc κ'] Ω') => t (term (ι y) n) = term (ι y) n) fun t =>
        ultraMap_eq_iff.1 ((hlim t y).trans (congrArg ι (hy ⟨_, H.le_topologicalClosure ⟨t, rfl⟩⟩)))).mono
      fun n hn => Set.mem_range.1 ((InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hn)).choice
    obtain ⟨r, rfl⟩ := h.exists_algebraMap_eq (eq_germ_iff.2 (hf.mono fun _ => Eq.symm))
    exact s.commutes r
  obtain ⟨_, hu, t, rfl⟩ := mem_closure_iff_nhds.1 hs _
    (Y.eventually_all.2 fun y _ => eventually_nhds_apply_eq s y)
  exact ⟨t, fun y hy => (hlim t y).trans (congrArg ι (hu y hy))⟩

theorem Extends.eventually_semilinear (h : Extends ι ψ) {F I : Type} [Field F] [Algebra F Ω]
    [IsGalois F Ω] (s : I → Ω ≃ₐ[F] Ω) (g : I → κ → κ) (σ : I → κ' ≃+* κ')
    (hx : ∀ i, s i (coordinate κ Ω) = coordinate κ Ω)
    (hs : ∀ i c, algebraMap κ Ω (g i c) = s i (algebraMap κ Ω c))
    (hσ : ∀ c, ∀ᶠ n in hyperfilter ℕ, ∀ i, σ i (term (ψ c) n) = term (ψ (g i c)) n) (Y : Finset Ω) :
    ∀ᶠ n in hyperfilter ℕ, ∀ i, ∃ t : Ω' ≃+* Ω', (∀ c, t (algebraMap κ' Ω' c) = algebraMap κ' Ω' (σ i c)) ∧
      ∀ y ∈ Y, t (term (ι y) n) = term (ι (s i y)) n := by
  refine eventually_forall_of_sequences fun i => ?_
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Ω ≃ₐ[F] Ω, ∀ y, ∀ᶠ n in hyperfilter ℕ, s (i n) y = s₀ y :=
    ⟨_, fun y => ((hyperfilter ℕ).map (s ∘ i)).le_nhds_lim (eventually_nhds_apply_eq _ y)⟩
  choose t htc htx using fun n => exists_ringEquiv_over Ω' (σ (i n))
  obtain ⟨u, hu⟩ := exists_algEquiv_of_agree (RatFunc κ)
      ((ultraMap fun n => (t n : Ω' →+* Ω')).comp ι) (ι.comp (s₀ : Ω →+* Ω)) <| by
    refine agree_on_ratFunc _ _ (fun c => ?_) ?_
    · obtain ⟨m, hm⟩ := (hs₀ (algebraMap κ Ω c)).exists
      simp only [RingHom.comp_apply, RingHom.coe_coe, ← hm, ← hs, h.map_const]
      rw [← germ_term (ψ c), ← germ_term (ψ (g _ c))]
      simp only [ultraMap_germ, germ_eq_iff, RingHom.coe_coe, htc]
      filter_upwards [hσ c, hs₀ (algebraMap κ Ω c)] with n hσ hn
      rw [hσ, (algebraMap κ Ω).injective (a₁ := g (i n) c) (a₂ := g (i m) c) (by rw [hs, hs, hm, hn])]
    · obtain ⟨m, hm⟩ := (hs₀ (coordinate κ Ω)).exists
      simp [← hm, hx, h.map_coordinate, htx]
  obtain ⟨v, hv⟩ := h.exists_automorphisms u Y
  have key (y) (hy : y ∈ Y) := hu y
  simp +contextual only [RingHom.comp_apply, ← hv, ultraMap_ultraMap] at key
  filter_upwards [Y.eventually_all.2 fun y hy => (hs₀ y).and (ultraMap_eq_iff.1 (key y hy).symm)]
    with n hn
  refine ⟨(v n).toRingEquiv.trans (t n), fun c => ?_, fun y hy => (hn y hy).1 ▸ (hn y hy).2⟩
  exact (congrArg (t n) (((v n).restrictScalars κ').commutes c)).trans (htc n c)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
