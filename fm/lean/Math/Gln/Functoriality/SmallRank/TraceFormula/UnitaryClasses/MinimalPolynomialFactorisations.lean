import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.EllipticCMAlgebra
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.CentraliserProperness
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.HermitianSigns
section
open scoped Classical
open NumberField Polynomial Finset UnitaryBaseChange UnitaryBaseChange.UnitaryTorusNorm
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {γ : 𝔅ˣ} (T : CMFieldProductDecomposition (E := E) (N := N) γ)
def ComponentMinpoly (j : T.J) : E[X] := minpoly E (T.g j)
theorem g_int (j : T.J) : IsIntegral E (T.g j) := Algebra.IsIntegral.isIntegral _
theorem componentMinpoly_monic (j : T.J) : (ComponentMinpoly T j).Monic := minpoly.monic (g_int T j)
theorem Pj_irreducible (j : T.J) : Irreducible (ComponentMinpoly T j) := minpoly.irreducible (g_int T j)
theorem aeval_pi (f : E[X]) (j : T.J) : (aeval T.g f) j = aeval (T.g j) f :=
  (Polynomial.aeval_algHom_apply (Pi.evalAlgHom E T.K j) T.g f).symm
theorem aeval_ι (f : E[X]) : T.ι (aeval T.g f) = aeval γ.val f := by rw [← aeval_algHom_apply, T.hg]
theorem root_iff (f : E[X]) (j : T.J) : aeval (T.g j) f = 0 ↔ ComponentMinpoly T j ∣ f := minpoly.dvd_iff.symm
theorem Pj_injective : Function.Injective (ComponentMinpoly T) := by
  intro j k e
  by_contra ne
  have : (Pi.single j 1 : ∀ j, T.K j) ∈ Algebra.adjoin E {T.g} := T.gen ▸ trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  obtain ⟨f, hf⟩ := this
  have h1 : aeval (T.g j) f = 1 := by rw [← aeval_pi]; exact (congrFun hf j).trans (by simp)
  have h2 : aeval (T.g k) f = 0 := by rw [← aeval_pi]; exact (congrFun hf k).trans (by simp [Pi.single_apply, Ne.symm ne])
  rw [root_iff, ← e, ← root_iff, h1] at h2
  exact one_ne_zero h2
theorem eq_of_Pj_dvd {j k : T.J} (h : ComponentMinpoly T j ∣ ComponentMinpoly T k) : j = k :=
  Pj_injective T (eq_of_monic_of_associated (componentMinpoly_monic T j) (componentMinpoly_monic T k) ((Pj_irreducible T j).associated_of_dvd (Pj_irreducible T k) h))
def ComponentMinpolyProduct (S : Finset T.J) : E[X] := ∏ j ∈ S, ComponentMinpoly T j
theorem monic_AS (S : Finset T.J) : (ComponentMinpolyProduct T S).Monic := monic_prod_of_monic _ _ fun j _ => componentMinpoly_monic T j
theorem aeval_AS_eq_zero_iff (S : Finset T.J) (k : T.J) : aeval (T.g k) (ComponentMinpolyProduct T S) = 0 ↔ k ∈ S := by
  rw [root_iff]
  refine ⟨fun h => ?_, fun h => dvd_prod_of_mem _ h⟩
  obtain ⟨j, hj, d⟩ := ((Pj_irreducible T k).prime.dvd_finsetProd_iff _).1 h
  rwa [eq_of_Pj_dvd T d]
theorem cop (S : Finset T.J) : (S : Set T.J).Pairwise (Function.onFun IsCoprime (ComponentMinpoly T)) := fun j _ k _ ne =>
  ((Pj_irreducible T j).coprime_iff_not_dvd).2 fun d => ne (eq_of_Pj_dvd T d)
theorem AS_dvd_of_aeval_eq_zero (S : Finset T.J) (f : E[X]) (h : ∀ j ∈ S, aeval (T.g j) f = 0) : ComponentMinpolyProduct T S ∣ f :=
  Finset.prod_dvd_of_coprime (cop T S) fun j hj => (root_iff T f j).1 (h j hj)
theorem mp_eq : minpoly E γ.val = ComponentMinpolyProduct T univ := by
  have d1 : minpoly E γ.val ∣ ComponentMinpolyProduct T univ := minpoly.dvd E _ (by
    rw [← aeval_ι]
    have : aeval T.g (ComponentMinpolyProduct T univ) = 0 := funext fun j => by rw [aeval_pi]; exact (aeval_AS_eq_zero_iff T univ j).2 (mem_univ j)
    rw [this, map_zero])
  have d2 : ComponentMinpolyProduct T univ ∣ minpoly E γ.val := AS_dvd_of_aeval_eq_zero T univ _ fun j _ => by
    rw [← aeval_pi]
    have : aeval T.g (minpoly E γ.val) = 0 := T.inj (by rw [aeval_ι, minpoly.aeval, map_zero])
    rw [this]; rfl
  exact eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral _)) (monic_AS T univ)
    (associated_of_dvd_dvd d1 d2)
theorem AS_injective : Function.Injective (ComponentMinpolyProduct T) := fun S S' e => by
  ext k; rw [← aeval_AS_eq_zero_iff, e, aeval_AS_eq_zero_iff]
theorem fac_eq : {p : E[X] × E[X] | p.1.Monic ∧ p.2.Monic ∧ p.1 * p.2 = minpoly E γ.val} =
    ((univ : Finset (Finset T.J)).image fun S => (ComponentMinpolyProduct T S, ComponentMinpolyProduct T Sᶜ) : Finset _) := by
  ext ⟨a, b⟩
  simp only [Set.mem_setOf_eq, coe_image, coe_univ, Set.image_univ, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, e⟩
    rw [mp_eq T] at e
    let S := univ.filter fun j => aeval (T.g j) a = 0
    obtain ⟨c, hc⟩ := AS_dvd_of_aeval_eq_zero T S a fun j hj => (mem_filter.1 hj).2
    obtain ⟨c', hc'⟩ := AS_dvd_of_aeval_eq_zero T Sᶜ b fun j hj => by
      have hj' : j ∉ S := mem_compl.1 hj
      have h := (root_iff T _ j).1 ((aeval_AS_eq_zero_iff T univ j).2 (mem_univ j))
      rw [← e] at h
      rcases (Pj_irreducible T j).prime.dvd_or_dvd h with h | h
      · exact absurd (mem_filter.2 ⟨mem_univ j, (root_iff T _ j).2 h⟩ : j ∈ S) hj'
      · exact (root_iff T _ j).2 h
    rw [hc] at ha; rw [hc'] at hb; rw [hc, hc'] at e
    have cm := (monic_AS T S).of_mul_monic_left ha
    have cm' := (monic_AS T Sᶜ).of_mul_monic_left hb
    have e' : ComponentMinpolyProduct T S * ComponentMinpolyProduct T Sᶜ * (c * c') = ComponentMinpolyProduct T S * ComponentMinpolyProduct T Sᶜ * 1 := by
      rw [mul_one]
      calc ComponentMinpolyProduct T S * ComponentMinpolyProduct T Sᶜ * (c * c') = ComponentMinpolyProduct T S * c * (ComponentMinpolyProduct T Sᶜ * c') := by ring
        _ = ComponentMinpolyProduct T univ := e
        _ = ComponentMinpolyProduct T S * ComponentMinpolyProduct T Sᶜ := (Finset.prod_mul_prod_compl S (ComponentMinpoly T)).symm
    have u := mul_left_cancel₀ ((monic_AS T S).mul (monic_AS T Sᶜ)).ne_zero e'
    have c1 : c = 1 := cm.isUnit_iff.1 (IsUnit.of_mul_eq_one _ u)
    have c2 : c' = 1 := cm'.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ u)
    exact ⟨S, by rw [hc, c1, mul_one], by rw [hc', c2, mul_one]⟩
  · rintro ⟨S, rfl, rfl⟩
    exact ⟨monic_AS T S, monic_AS T Sᶜ, by rw [mp_eq T]; exact Finset.prod_mul_prod_compl S (ComponentMinpoly T)⟩
theorem card_le_roots {N : ℕ} (Q : ℂ[X]) (Q0 : Q ≠ 0) (s : Finset (Fin N)) (f : Fin N → ℂ) (hf : Set.InjOn f s)
    (hr : ∀ b ∈ s, Q.IsRoot (f b)) : s.card ≤ Q.natDegree := by
  rw [← Finset.card_image_of_injOn hf]
  refine (Finset.card_le_card (t := Q.roots.toFinset) fun z hz => ?_).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hz
  rw [Multiset.mem_toFinset, mem_roots Q0]; exact hr b hb
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
open scoped NumberField TensorProduct Classical
open NumberField UnitaryBaseChange UnitaryBaseChange.Ct UnitaryBaseChange.UnitaryTorusNorm
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N) {γ : 𝔅ˣ} (T : CMFieldProductDecomposition (E := E) (N := N) γ)
def tu : (∀ j, T.K j)ˣ →* 𝔅ˣ := Units.map T.ι.toRingHom.toMonoidHom
def cmp (j : T.J) : (∀ j, T.K j)ˣ →* (T.K j)ˣ := Units.map (Pi.evalMonoidHom T.K j)
theorem commute_tu (y : (∀ j, T.K j)ˣ) : Commute (tu T y) γ := Commute.units_of_val (by
  rw [← T.hg]; exact (Commute.all _ _).map T.ι)
theorem star_tu_mul_eq_mul_tu_star {z : 𝔅ˣ} (h : IsStarConjFixed γ z) (y : (∀ j, T.K j)ˣ) : star (tu T y) * z = z * tu T (star y) :=
  Units.ext (T.bar (AlgHom.id E 𝔅) (fun _ => rfl) (congrArg Units.val h) y.val)
theorem tu_injective : Function.Injective (tu T) := Units.map_injective T.inj
include A in
theorem torusUnit_centraliser (hN : 0 < N) (hr : IsRegularSemisimpleUnit (E := E) N γ) {b : 𝔅ˣ} (hb : Commute b γ) : ∃ y, tu T y = b :=
  unit_rng T.ι.toRingHom T.inj (fun x hx => by
    obtain ⟨y, hy⟩ := centralizer_of_regular A T.ι T.inj T.hg hN hr T.dim (b := x) hx
    exact ⟨y, hy⟩) hb
theorem cmp_star (y : (∀ j, T.K j)ˣ) (j : T.J) : cmp T j (star y) = star (cmp T j y) := rfl
theorem pi_ext {y y' : (∀ j, T.K j)ˣ} (h : ∀ j, cmp T j y = cmp T j y') : y = y' :=
  Units.ext (funext fun j => congrArg Units.val (h j))
def piUnitsOfComponents (a : ∀ j, (T.K j)ˣ) : (∀ j, T.K j)ˣ :=
  ⟨fun j => (a j).val, fun j => (a j)⁻¹.val, funext fun j => (a j).mul_inv, funext fun j => (a j).inv_mul⟩
theorem cmp_piUnit (a : ∀ j, (T.K j)ˣ) (j : T.J) : cmp T j (piUnitsOfComponents T a) = a j := Units.ext rfl
def cU : (ProductFiniteAdeles T.K)ˣ →* (ProductFiniteAdeles T.K)ˣ := Units.map (UnitaryTorusNorm.componentwiseAdelicConjugation T.K).toRingHom.toMonoidHom
theorem NF_eq (k : (ProductFiniteAdeles T.K)ˣ) : ConjugateNormHom T.K k = cU T k * k := rfl
theorem adelicUnit_star_of_fixed {z : FiniteAdelicUnits₃ E 𝔅} (hz : IsStarConjFixed (rat (E := E) γ) z) (s : (ProductFiniteAdeles T.K)ˣ) :
    star (T.AdelicTorusUnitsHom s) * z = z * T.AdelicTorusUnitsHom (cU T s) := Units.ext (T.j_star (congrArg Units.val hz) s.val)
include A in
theorem coreF (hN : 0 < N) (hU : UnitaryLift.Unr E) (hr : IsRegularSemisimpleUnit (E := E) N γ) {h₀ : 𝔅ˣ} (s0 : star h₀ = h₀) (f0 : IsStarConjFixed γ h₀)
    {h : FiniteAdelicUnits₃ E 𝔅} (s1 : star h = h) (f1 : IsStarConjFixed (rat γ) h) (ε : ∀ j, InfinitePlace (T.K j) → ℝ) (e0 : ∀ j W, ε j W ≠ 0) :
    ∃ m : T.J → ℕ, (∀ Q : ∀ j, Finset (InfinitePlace (T.K j)), (∀ j, Even ((Q j).card + m j)) →
        ∃ a, h₀ * tu T a ∈ Sh γ h ∧ ∀ j, PositiveSignPlaces (ε j) (cmp T j a) = Q j) ∧
      (∀ u ∈ Sh γ h, ∃ a, u = h₀ * tu T a) ∧
      (∀ a, h₀ * tu T a ∈ Sh γ h → star a = a ∧ ∀ j, Even ((PositiveSignPlaces (ε j) (cmp T j a)).card + m j)) ∧
      ∀ a a', h₀ * tu T a ∈ Sh γ h → h₀ * tu T a' ∈ Sh γ h →
        ((∀ j, PositiveSignPlaces (ε j) (cmp T j a) = PositiveSignPlaces (ε j) (cmp T j a')) ↔ ∃ y, a' = star y * a * y) := by
  let C := fun j => UnitaryLift.cA (T.K j)
  obtain ⟨s, hs⟩ := T.Ju_surjective_of_regular A hN hr (f0.rat.quo f1)
  obtain rfl : h = rat h₀ * T.AdelicTorusUnitsHom s := by rw [hs]; simp
  have hsc : cU T s = s := by
    have e := s1
    rw [star_mul, ← rat_star, s0, adelicUnit_star_of_fixed T f0.rat] at e
    exact T.injective_Ju (mul_left_cancel e)
  have hsj : ∀ j, (C j).c (UnitaryTorusNorm.hP s j).val = (UnitaryTorusNorm.hP s j).val := fun j => congrFun (congrArg Units.val hsc) j
  choose m k1 k2 k3 using fun j => key (C := C j) (UnitaryTraceComparison.CMClassFieldTheory.unr_up (E := E) hU) (e0 j) (hsj j)
  have e1 : ∀ k, star (T.AdelicTorusUnitsHom k) * (rat h₀ * T.AdelicTorusUnitsHom s) * T.AdelicTorusUnitsHom k = rat h₀ * T.AdelicTorusUnitsHom (s * ConjugateNormHom T.K k) := fun k => by
    rw [← mul_assoc, adelicUnit_star_of_fixed T f0.rat, NF_eq, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
    congr 2; exact mul_left_comm _ _ _
  have e2 : ∀ a, rat (E := E) (h₀ * tu T a) = rat h₀ * T.AdelicTorusUnitsHom (rationalUnitsPi a) := fun a => by
    rw [map_mul]; exact congrArg _ (T.rat_eq_Ju a)
  have iff : ∀ a, h₀ * tu T a ∈ Sh γ (rat h₀ * T.AdelicTorusUnitsHom s) ↔ star a = a ∧ ∀ j, IsHermitianInAdelicClass (C j) (UnitaryTorusNorm.hP s j) (cmp T j a) := fun a => by
    constructor
    · rintro ⟨h1, -, k, c, h3⟩
      have sa : star a = a := by
        rw [star_mul, s0, star_tu_mul_eq_mul_tu_star T f0] at h1
        exact tu_injective T (mul_left_cancel h1)
      obtain ⟨k, rfl⟩ := T.Ju_surjective_of_regular A hN hr c
      rw [e1, e2] at h3
      have hk := T.injective_Ju (mul_left_cancel h3)
      exact ⟨sa, fun j => ⟨congrFun (congrArg Units.val sa) j, UnitaryTorusNorm.hP k j, congrFun (congrArg Units.val hk) j⟩⟩
    · rintro ⟨sa, hn⟩
      refine ⟨by rw [star_mul, s0, star_tu_mul_eq_mul_tu_star T f0, sa], f0.mul (commute_tu T a), ?_⟩
      choose k hk using fun j => (hn j).2
      refine ⟨T.AdelicTorusUnitsHom (UnitaryTorusNorm.hP.symm k), T.commute_Ju_rat _, ?_⟩
      rw [e1, e2]
      refine congrArg _ (congrArg _ (Units.ext (funext fun j => ?_)))
      have t := congrArg Units.val (UnitaryTorusNorm.hP_symm k j)
      change algebraMap (T.K j) (AutomorphyLiftingStatement.Ad (T.K j)) (a.val j) = s.val j * ((C j).c ((UnitaryTorusNorm.hP.symm k).val j) * (UnitaryTorusNorm.hP.symm k).val j)
      change (UnitaryTorusNorm.hP.symm k).val j = (k j).val at t
      rw [t]; exact hk j
  refine ⟨m, fun Q hQ => ?_, fun u hu => ?_, fun a ha => ?_, fun a a' ha ha' => ?_⟩
  · choose a ha1 ha2 using fun j => k2 j (Q j) (hQ j)
    refine ⟨piUnitsOfComponents T a, (iff _).2 ⟨Units.ext (funext fun j => (ha1 j).1), fun j => by rw [cmp_piUnit]; exact ha1 j⟩,
      fun j => by rw [cmp_piUnit]; exact ha2 j⟩
  · obtain ⟨a, ha⟩ := torusUnit_centraliser A T hN hr (f0.quo hu.2.1)
    exact ⟨a, by rw [ha]; simp⟩
  · obtain ⟨sa, hn⟩ := (iff a).1 ha
    exact ⟨sa, fun j => k1 j _ (hn j)⟩
  · obtain ⟨-, hn⟩ := (iff a).1 ha
    obtain ⟨-, hn'⟩ := (iff a').1 ha'
    constructor
    · intro e
      choose y hy using fun j => (k3 j _ _ (hn j) (hn' j)).1 (e j)
      exact ⟨piUnitsOfComponents T y, pi_ext T fun j => by rw [hy j, map_mul, map_mul, cmp_star, cmp_piUnit]⟩
    · rintro ⟨y, rfl⟩ j
      exact (k3 j _ _ (hn j) (hn' j)).2 ⟨cmp T j y, by rw [map_mul, map_mul, cmp_star]⟩
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
open scoped NumberField TensorProduct Classical ComplexConjugate
open NumberField UnitaryBaseChange UnitaryBaseChange.Ct UnitaryBaseChange.UnitaryTorusNorm Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
theorem pi_hom {J : Type} [Fintype J] [DecidableEq J] {K : J → Type} [∀ j, Field (K j)] (σ : (∀ j, K j) →+* ℂ) :
    ∃ (j : J) (τ : K j →+* ℂ), ∀ y, σ y = τ (y j) := by
  have h1 : ∑ j, σ (Pi.single j 1) = 1 := by
    rw [← map_sum, ← map_one σ]; congr 1
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨j, hj⟩ : ∃ j, σ (Pi.single j 1) ≠ 0 := by
    by_contra! h; simp [h] at h1
  have e1 : σ (Pi.single j 1) = 1 := by
    have : σ (Pi.single j 1) * σ (Pi.single j 1) = σ (Pi.single j 1) := by rw [← map_mul, ← Pi.single_mul, one_mul]
    exact (mul_eq_left₀ hj).1 this
  let τ : K j →+* ℂ := {
    toFun := fun x => σ (Pi.single j x)
    map_one' := e1
    map_mul' := fun x y => by simp only [Pi.single_mul, map_mul]
    map_zero' := by simp
    map_add' := fun x y => by simp only [Pi.single_add, map_add] }
  refine ⟨j, τ, fun y => ?_⟩
  have : y * Pi.single j 1 = Pi.single j (y j) := by
    ext k; by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]
  change σ y = σ (Pi.single j (y j))
  rw [← this, map_mul, e1, mul_one]
section sg
variable {J : Type} [Fintype J] [DecidableEq J] {K : J → Type} [∀ j, Field (K j)]
theorem sig_or {j j' : J} {τ : K j →+* ℂ} {τ' : K j' →+* ℂ}
    (h : (⟨j, InfinitePlace.mk τ⟩ : Σ j, InfinitePlace (K j)) = ⟨j', InfinitePlace.mk τ'⟩) :
    (∀ y : ∀ j, K j, τ (y j) = τ' (y j')) ∨ ∀ y : ∀ j, K j, τ (y j) = conj (τ' (y j')) := by
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 h
  rcases InfinitePlace.mk_eq_iff.1 (eq_of_heq e) with e | e
  · exact Or.inl fun y => by rw [e]
  · refine Or.inr fun y => ?_
    rw [← e, ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj]
theorem sig_mk {j j₀ : J} (τ : K j →+* ℂ) (τ₁ : K j₀ →+* ℂ) (h : ∀ y : ∀ j, K j, τ (y j) = τ₁ (y j₀)) :
    (⟨j, InfinitePlace.mk τ⟩ : Σ j, InfinitePlace (K j)) = ⟨j₀, InfinitePlace.mk τ₁⟩ := by
  obtain rfl : j = j₀ := by
    by_contra ne
    have := h (Pi.single j₀ 1)
    simp [Pi.single_eq_of_ne ne] at this
  congr 2; ext x; simpa using h (Pi.single j x)
end sg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N) {γ : 𝔅ˣ} (T : CMFieldProductDecomposition (E := E) (N := N) γ)
theorem eigF (hN : 0 < N) (hr : IsRegularSemisimpleUnit (E := E) N γ) : ∃ (β : A.I × Fin N ≃ Σ j, InfinitePlace (T.K j))
    (V : A.I → GL (Fin N) ℂ) (τ : ∀ p, T.K (β p).1 →+* ℂ), (∀ p, InfinitePlace.mk (τ p) = (β p).2) ∧
    (∀ i y, A.ψ i (T.ι y) * (V i).val = (V i).val * diagonal fun b => τ (i, b) (y (β (i, b)).1)) ∧
    (∀ i, Function.Injective fun b => τ (i, b) (T.g (β (i, b)).1)) ∧
    ∀ p c, τ p (algebraMap E _ c) = A.φ p.1 c := by
  choose d V dinj hV using fun i => exDiag A hN hr i
  let M : A.I → (∀ j, T.K j) → Matrix (Fin N) (Fin N) ℂ := fun i y => (V i)⁻¹.val * A.ψ i (T.ι y) * (V i).val
  have Mm : ∀ i x y, M i (x * y) = M i x * M i y := fun i x y => by
    simp only [M, map_mul, mul_assoc, Units.mul_inv_cancel_left]
  have Mg : ∀ i, M i T.g = diagonal (d i) := fun i => by
    simp only [M, T.hg, mul_assoc, hV]; simp
  have Md : ∀ i y, M i y = diagonal (M i y).diag := fun i y => diag_of (dinj i) (by
    rw [← Mg, ← Mm, ← Mm, mul_comm])
  let σ : A.I → Fin N → (∀ j, T.K j) →+* ℂ := fun i b => {
    toFun := fun y => M i y b b
    map_one' := by simp [M]
    map_mul' := fun x y => by
      show M i (x * y) b b = M i x b b * M i y b b
      rw [Mm, Md i x, Md i y]; simp [diagonal_mul_diagonal]
    map_zero' := by simp [M]
    map_add' := fun x y => by simp [M, mul_add, add_mul] }
  have hσ : ∀ i y, A.ψ i (T.ι y) * (V i).val = (V i).val * diagonal fun b => σ i b y := fun i y => by
    have e : (V i).val * M i y = A.ψ i (T.ι y) * (V i).val := by simp [M, ← mul_assoc]
    rw [← e, Md i y]; rfl
  have hσg : ∀ i b, σ i b T.g = d i b := fun i b => by
    show M i T.g b b = _; rw [Mg]; simp
  have hσa : ∀ i b c, σ i b (algebraMap E _ c) = A.φ i c := fun i b c => by
    have : A.ψ i (T.ι (algebraMap E _ c)) = A.φ i c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      rw [T.ι.commutes, A.scal, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    show M i _ b b = _
    simp only [M]; rw [this]; simp
  choose jj τ' hτ' using fun i b => pi_hom (σ i b)
  let β₀ : A.I × Fin N → Σ j, InfinitePlace (T.K j) := fun p => ⟨jj p.1 p.2, InfinitePlace.mk (τ' p.1 p.2)⟩
  have inj : Function.Injective β₀ := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ e
    have h' : (∀ y, σ i b y = σ i' b' y) ∨ ∀ y, σ i b y = conj (σ i' b' y) := by
      simp only [hτ']; exact sig_or e
    have hii : i = i' := A.bij.1 (by
      rcases h' with h | h
      · show InfinitePlace.mk (A.φ i) = InfinitePlace.mk (A.φ i')
        congr 1; ext c; rw [← hσa i b, ← hσa i' b', h]
      · refine InfinitePlace.mk_eq_iff.2 (Or.inr (RingHom.ext fun c => ?_))
        rw [ComplexEmbedding.conjugate_coe_eq, ← hσa i b, ← hσa i' b', h, Complex.conj_conj])
    subst hii
    rcases h' with h | h
    · have := dinj i (show d i b = d i b' by rw [← hσg, ← hσg, h])
      rw [this]
    · exfalso
      refine (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk (A.φ i))))
        (InfinitePlace.isReal_mk_iff.2 (RingHom.ext fun c => ?_))
      have := h (algebraMap E _ c)
      rw [hσa, hσa] at this
      rw [ComplexEmbedding.conjugate_coe_eq]; exact this.symm
  have Pg : aeval T.g (minpoly E γ.val) = 0 := T.inj (by rw [map_zero, ← aeval_algHom_apply, T.hg, minpoly.aeval])
  have root : ∀ i (σ' : (∀ j, T.K j) →+* ℂ), (∀ c, σ' (algebraMap E _ c) = A.φ i c) →
      ((minpoly E γ.val).map (A.φ i)).IsRoot (σ' T.g) := fun i σ' h => by
    rw [IsRoot, eval_map, ← show σ'.comp (algebraMap E _) = A.φ i from RingHom.ext h, ← hom_eval₂, ← aeval_def, Pg,
      map_zero]
  have surj : Function.Surjective β₀ := by
    rintro ⟨j₀, W⟩
    obtain ⟨i, hi⟩ := A.bij.2 (InfinitePlace.mk (W.embedding.comp (algebraMap E (T.K j₀))))
    obtain ⟨τ₁, hτ1, hτ1W⟩ : ∃ τ₁ : T.K j₀ →+* ℂ, τ₁.comp (algebraMap E _) = A.φ i ∧ InfinitePlace.mk τ₁ = W := by
      rcases InfinitePlace.mk_eq_iff.1 hi with h | h
      · exact ⟨W.embedding, h.symm, W.mk_embedding⟩
      · refine ⟨ComplexEmbedding.conjugate W.embedding, RingHom.ext fun c => ?_,
          (InfinitePlace.mk_conjugate_eq _).trans W.mk_embedding⟩
        have := RingHom.congr_fun h c
        simp only [RingHom.comp_apply, ComplexEmbedding.conjugate_coe_eq] at this ⊢
        rw [← this, Complex.conj_conj]
    let ρ : (∀ j, T.K j) →+* ℂ := τ₁.comp (Pi.evalRingHom T.K j₀)
    have hρa : ∀ c, ρ (algebraMap E _ c) = A.φ i c := fun c => RingHom.congr_fun hτ1 c
    have P0 : (minpoly E γ.val).map (A.φ i) ≠ 0 := Polynomial.map_ne_zero (mp_ne γ.val)
    have sub : Finset.univ.image (d i) ⊆ ((minpoly E γ.val).map (A.φ i)).roots.toFinset := fun z hz => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hz
      rw [Multiset.mem_toFinset, mem_roots P0, ← hσg]
      exact root i _ (hσa i b)
    have eqs := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_image_of_injective _ (dinj i), Finset.card_univ, Fintype.card_fin]
      refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
      rw [natDegree_map, hr.2])
    have mem : ρ T.g ∈ Finset.univ.image (d i) := by
      rw [eqs, Multiset.mem_toFinset, mem_roots P0]; exact root i ρ hρa
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 mem
    have eq : ∀ y, σ i b y = ρ y := fun y => by
      have hy : y ∈ Algebra.adjoin E {T.g} := T.gen ▸ trivial
      induction hy using Algebra.adjoin_induction with
      | mem x hx => rw [Set.mem_singleton_iff.1 hx, hσg, hb]
      | algebraMap c => rw [hσa, hρa]
      | add x y _ _ a b => rw [map_add, map_add, a, b]
      | mul x y _ _ a b => rw [map_mul, map_mul, a, b]
    refine ⟨(i, b), (sig_mk (τ' i b) τ₁ fun y => ?_).trans (by rw [hτ1W])⟩
    rw [← hτ' i b]; exact eq y
  let β := Equiv.ofBijective β₀ ⟨inj, surj⟩
  refine ⟨β, V, fun p => τ' p.1 p.2, fun p => rfl, fun i y => ?_, fun i b b' e => dinj i ?_, fun p c => ?_⟩
  · rw [hσ]; simp only [hτ']; rfl
  · rw [← hσg, ← hσg, hτ', hτ']; exact e
  · rw [← hσa p.1 p.2 c, hτ']; rfl

end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
open scoped NumberField TensorProduct Classical ComplexConjugate Matrix
open NumberField UnitaryBaseChange UnitaryBaseChange.Ct UnitaryBaseChange.UnitaryTorusNorm Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N) {γ : 𝔅ˣ} (T : CMFieldProductDecomposition (E := E) (N := N) γ)
theorem sigF (hN : 0 < N) (hr : IsRegularSemisimpleUnit (E := E) N γ) {h₀ : 𝔅ˣ} (s0 : star h₀ = h₀) (f0 : IsStarConjFixed γ h₀) :
    ∃ (β : A.I × Fin N ≃ Σ j, InfinitePlace (T.K j)) (ε : ∀ j, InfinitePlace (T.K j) → ℝ) (V : A.I → GL (Fin N) ℂ)
      (τ : ∀ p, T.K (β p).1 →+* ℂ), (∀ j W, ε j W ≠ 0) ∧ (∀ p c, τ p (algebraMap E _ c) = A.φ p.1 c) ∧
      (∀ i y, A.ψ i (T.ι y) * (V i).val = (V i).val * diagonal fun b => τ (i, b) (y (β (i, b)).1)) ∧
      (∀ i, Function.Injective fun b => τ (i, b) (T.g (β (i, b)).1)) ∧
      ∀ a : (∀ j, T.K j)ˣ, star a = a → ∀ i, ∃ l : Fin N → ℝ, (∀ b, l b ≠ 0) ∧
        (V i).valᴴ * (A.S i * A.ψ i (h₀ * tu T a).val) * (V i).val = diagonal (fun b => (l b : ℂ)) ∧
        ∀ b, (0 < l b ↔ (β (i, b)).2 ∈ PositiveSignPlaces (ε (β (i, b)).1) (cmp T (β (i, b)).1 a)) := by
  obtain ⟨β, V, τ, hmk, hd, hinj, hφ⟩ := eigF A T hN hr
  let G := fun i => (V i).valᴴ * (A.S i * A.ψ i h₀) * (V i).val
  have g1 : ∀ i y, (V i).valᴴ * (A.S i * A.ψ i (h₀.val * T.ι y)) * (V i).val =
      G i * diagonal fun b => τ (i, b) (y (β (i, b)).1) := fun i y => by
    simp only [G, map_mul, mul_assoc, hd]
  have hst : ∀ p (x : T.K (β p).1), τ p (star x) = conj (τ p x) := fun p x => UnitaryTraceComparison.CMClassFieldTheory.emb_star _ x
  have g2 : ∀ i, G i = diagonal (G i).diag := fun i => diag_of (hinj i) (by
    have := T.bar (AlgHom.id E 𝔅) (fun _ => rfl) (congrArg Units.val f0) (star T.g)
    simp only [AlgHom.id_apply, star_star] at this
    rw [← g1, ← this, map_mul, ← mul_assoc (A.S i), ← conjTranspose_mul_form_eq_form_mul_star, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul,
      hd, conjTranspose_mul, diagonal_conjTranspose]
    simp only [mul_assoc]
    congr 2; ext b; simp [hst])
  have SH : ∀ i, (A.S i)ᴴ = A.S i := fun i => by rw [Arc.S, diagonal_conjTranspose]; congr 1; ext; simp
  have g3 : ∀ i b, G i b b = (G i b b).re := fun i b => by
    have : (G i)ᴴ = G i := by
      simp only [G, conjTranspose_mul, conjTranspose_conjTranspose, SH, conjTranspose_mul_form_eq_form_mul_star, mul_assoc]
      rw [show star h₀.val = h₀ from congrArg Units.val s0]
    exact (Complex.conj_eq_iff_re.1 (congrFun (congrFun this b) b)).symm
  have g4 : ∀ i b, (G i b b).re ≠ 0 := fun i b e => by
    have u : IsUnit (G i) := (((V i).isUnit.star).mul
      ((IsUnit.of_mul_eq_one _ (signMatrix_mul_self₃ A i)).mul (h₀.isUnit.map (A.ψ i)))).mul (V i).isUnit
    rw [g2, isUnit_diagonal, Pi.isUnit_iff] at u
    exact (u b).ne_zero ((g3 i b).trans (by simp [e]))
  let ε : ∀ j, InfinitePlace (T.K j) → ℝ := fun j W => (G (β.symm ⟨j, W⟩).1 (β.symm ⟨j, W⟩).2 (β.symm ⟨j, W⟩).2).re
  have hε : ∀ p : A.I × Fin N, ε (β p).1 (β p).2 = (G p.1 p.2 p.2).re := fun p => by
    simp only [ε, Sigma.eta, Equiv.symm_apply_apply]
  refine ⟨β, ε, V, τ, fun j W => g4 _ _, hφ, hd, hinj, fun a sa i => ?_⟩
  have sj : ∀ j, star (a.val j) = a.val j := fun j => congrFun (congrArg Units.val sa) j
  have nj : ∀ j, a.val j ≠ 0 := fun j => (cmp T j a).ne_zero
  let l := fun b => (τ (i, b) (a.val (β (i, b)).1)).re * (G i b b).re
  refine ⟨l, fun b => mul_ne_zero (re0 _ (sj _) (nj _)) (g4 i b), ?_, fun b => ?_⟩
  · change (V i).valᴴ * (A.S i * A.ψ i (h₀.val * T.ι a.val)) * (V i).val = _
    rw [g1, g2, diagonal_mul_diagonal]
    congr 1; ext b
    rw [diag_apply, g3, mul_comm, Complex.ofReal_mul]
    exact congrArg (· * _) (Complex.ext rfl (im0 _ (sj _)))
  · simp only [PositiveSignPlaces, Finset.mem_filter, Finset.mem_univ, true_and, hε]
    rw [← hmk (i, b), re_mk]
    rfl
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
open scoped NumberField TensorProduct Classical ComplexConjugate Matrix
open NumberField UnitaryBaseChange UnitaryBaseChange.Ct UnitaryBaseChange.UnitaryTorusNorm Matrix Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
theorem card_beta {Y J : Type} [Fintype Y] [DecidableEq J] {Z : J → Type} (β : Y ≃ Σ j, Z j) (R : ∀ j, Finset (Z j)) (j : J) :
    ((univ.filter fun p => (β p).2 ∈ R (β p).1).filter fun p => (β p).1 = j).card = (R j).card := by
  rw [← Finset.card_map ⟨fun W => β.symm ⟨j, W⟩, fun W W' e => by simpa using e⟩]
  congr 1; ext p
  obtain ⟨x, rfl⟩ := β.symm.surjective p
  simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk, EmbeddingLike.apply_eq_iff_eq]
  rw [Equiv.apply_symm_apply]
  rcases x with ⟨j', W⟩
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨W, h, rfl⟩
  · rintro ⟨W', h, e⟩
    have e2 : (⟨j, W'⟩ : Σ j, Z j) = ⟨j', W⟩ := β.symm.injective e
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 e2
    cases eq_of_heq e'
    exact ⟨h, rfl⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N) {γ : 𝔅ˣ} (T : CMFieldProductDecomposition (E := E) (N := N) γ)
theorem coreP (hN : 0 < N) (hU : UnitaryLift.Unr E) (hr : IsRegularSemisimpleUnit (E := E) N γ) {h₀ : 𝔅ˣ} (s0 : star h₀ = h₀) (f0 : IsStarConjFixed γ h₀)
    {h : FiniteAdelicUnits₃ E 𝔅} (s1 : star h = h) (f1 : IsStarConjFixed (rat γ) h) :
    ∃ (β : A.I × Fin N ≃ Σ j, InfinitePlace (T.K j)) (V : A.I → GL (Fin N) ℂ) (τ : ∀ p, T.K (β p).1 →+* ℂ) (m : T.J → ℕ)
      (Pat : 𝔅ˣ → Finset (A.I × Fin N)), (∀ p c, τ p (algebraMap E _ c) = A.φ p.1 c) ∧
      (∀ i y, A.ψ i (T.ι y) * (V i).val = (V i).val * diagonal fun b => τ (i, b) (y (β (i, b)).1)) ∧
      (∀ i, Function.Injective fun b => τ (i, b) (T.g (β (i, b)).1)) ∧
      (∀ Q : Finset (A.I × Fin N), (∀ j, Even ((Q.filter fun p => (β p).1 = j).card + m j)) → ∃ u ∈ Sh γ h, Pat u = Q) ∧
      ∀ u ∈ Sh γ h, (∀ j, Even (((Pat u).filter fun p => (β p).1 = j).card + m j)) ∧
        (∀ u' ∈ Sh γ h, Pat u = Pat u' ↔ ∃ b, Commute b γ ∧ u' = star b * u * b) ∧
        ∀ i, ∃ l : Fin N → ℝ, (∀ b, l b ≠ 0) ∧
          (V i).valᴴ * (A.S i * A.ψ i u.val) * (V i).val = diagonal (fun b => (l b : ℂ)) ∧ ∀ b, (0 < l b ↔ (i, b) ∈ Pat u) := by
  obtain ⟨β, ε, V, τ, e0, hφ, hd, hinj, hsig⟩ := sigF A T hN hr s0 f0
  obtain ⟨m, k1, k2, k3, k4⟩ := coreF A T hN hU hr s0 f0 s1 f1 ε e0
  let aOf : 𝔅ˣ → (∀ j, T.K j)ˣ := fun u => Function.invFun (fun a => h₀ * tu T a) u
  have haOf : ∀ u ∈ Sh γ h, h₀ * tu T (aOf u) = u := fun u hu =>
    Function.invFun_eq (f := fun a => h₀ * tu T a) (let ⟨a, e⟩ := k2 u hu; ⟨a, e.symm⟩)
  have aOf_eq : ∀ a, aOf (h₀ * tu T a) = a := fun a =>
    tu_injective T (mul_left_cancel (Function.invFun_eq (f := fun a => h₀ * tu T a) ⟨a, rfl⟩))
  let PatA : (∀ j, T.K j)ˣ → Finset (A.I × Fin N) := fun a => univ.filter fun p => (β p).2 ∈ PositiveSignPlaces (ε (β p).1) (cmp T (β p).1 a)
  have cardA : ∀ a j, ((PatA a).filter fun p => (β p).1 = j).card = (PositiveSignPlaces (ε j) (cmp T j a)).card := fun a j =>
    card_beta β (fun j => PositiveSignPlaces (ε j) (cmp T j a)) j
  have PatA_eq : ∀ a a', PatA a = PatA a' ↔ ∀ j, PositiveSignPlaces (ε j) (cmp T j a) = PositiveSignPlaces (ε j) (cmp T j a') := fun a a' => by
    refine ⟨fun e j => ?_, fun e => ?_⟩
    · ext W
      have := congrArg (β.symm ⟨j, W⟩ ∈ ·) e
      simp only [PatA, mem_filter, mem_univ, true_and, eq_iff_iff] at this
      rw [Equiv.apply_symm_apply] at this
      exact this
    · ext p; simp only [PatA, mem_filter, mem_univ, true_and, e]
  refine ⟨β, V, τ, m, fun u => PatA (aOf u), hφ, hd, hinj, fun Q hQ => ?_, fun u hu => ?_⟩
  · let R : ∀ j, Finset (InfinitePlace (T.K j)) := fun j => univ.filter fun W => β.symm ⟨j, W⟩ ∈ Q
    have hR : ∀ j, (R j).card = (Q.filter fun p => (β p).1 = j).card := fun j => by
      rw [← card_beta β R j]; congr 2; ext p; simp [R]
    obtain ⟨a, ha, hP⟩ := k1 R fun j => by rw [hR]; exact hQ j
    refine ⟨_, ha, ?_⟩
    simp only [aOf_eq]
    ext p; simp [PatA, hP, R]
  obtain ⟨a, rfl⟩ := k2 u hu
  obtain ⟨sa, par⟩ := k3 a hu
  refine ⟨fun j => by simp only [aOf_eq]; rw [cardA]; exact par j, fun u' hu' => ?_, fun i => ?_⟩
  · obtain ⟨a', rfl⟩ := k2 u' hu'
    simp only [aOf_eq]
    rw [PatA_eq, k4 _ _ hu hu']
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨tu T y, commute_tu T y, ?_⟩
      rw [map_mul, map_mul, ← mul_assoc (star _) h₀, star_tu_mul_eq_mul_tu_star T f0]; simp only [mul_assoc]
    · rintro ⟨c, hc, e⟩
      obtain ⟨y, rfl⟩ := torusUnit_centraliser A T hN hr hc
      refine ⟨y, tu_injective T (mul_left_cancel (a := h₀) ?_)⟩
      rw [e, map_mul, map_mul, ← mul_assoc (star _) h₀, star_tu_mul_eq_mul_tu_star T f0]; simp only [mul_assoc]
  · obtain ⟨l, l0, el, pl⟩ := hsig _ sa i
    refine ⟨l, l0, el, fun b => ?_⟩
    simp only [aOf_eq]; rw [pl]; simp [PatA]
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
