import Gln.AnabelianGeometry.TeichmullerForms.Prym.Nash.Derivations
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Henselization

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym.Nash
open Polynomial IntermediateField

variable {A S L : Type} [CommRing A] [CommRing S] [Algebra A S] [Field L] [Algebra A L] {j : S →ₐ[A] L}

theorem exists_dvd_mul [IsLocalRing S] [Module.Flat A S] {a b : A} (h : algebraMap A S b ∣ algebraMap A S a) :
    ∃ u, IsUnit (algebraMap A S u) ∧ b ∣ a * u := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨n, c, y, h₁, h₂⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := ![a, -b]) (x := ![1, s])
    (by simp [Algebra.smul_def, hs])
  obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum ((congrArg IsUnit (h₁ 0)).mp isUnit_one)
  rw [Algebra.smul_def] at hi
  exact ⟨c 0 i, isUnit_of_mul_isUnit_left hi, c 1 i, by simpa [add_neg_eq_zero] using h₂ i⟩

variable (hj : Function.Injective j)
include hj

theorem exists_factorisation {K : Type} [CommRing K] [Algebra A K] (ψ : K →ₐ[A] L) {R : Subalgebra A K}
    (h : R ≤ j.range.comap ψ) : ∃ ρ : R →ₐ[A] S, ∀ r, j (ρ r) = ψ r :=
  ⟨(AlgEquiv.ofInjective j hj).symm.toAlgHom.comp ((ψ.comp R.val).codRestrict _ fun r => h r.2),
    fun _ => congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply _)⟩

theorem mem_range_of_isIntegral [IsDomain S] [IsIntegrallyClosed S] {w : L}
    (hw : w ∈ Subfield.closure (Set.range j)) (h : IsIntegral A w) : w ∈ j.range := by
  let φ : FractionRing S →ₐ[A] L := IsFractionRing.liftAlgHom hj
  have hφ (s) : φ (algebraMap S _ s) = j s := IsFractionRing.lift_algebraMap (g := j.toRingHom) hj s
  obtain ⟨v, rfl⟩ : w ∈ φ.toRingHom.fieldRange :=
    Subfield.closure_le.2 (Set.range_subset_iff.2 fun s => by exact ⟨_, hφ s⟩) hw
  obtain ⟨s, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := S)).1
    ((isIntegral_algHom_iff φ φ.injective).1 h).tower_top
  exact ⟨s, (hφ s).symm⟩

variable [IsLocalRing S]

section fractions
variable {F E : Type} [Field F] [Algebra A F] [IsFractionRing A F] [Algebra F L] [IsScalarTower A F L]
  [Field E] [Algebra F E] [FiniteDimensional F E] [CharZero F]

omit [CharZero F] in
theorem exists_map_eq [Module.Flat A S] {Q : S[X]} {m : F[X]} (h : m.map (algebraMap F L) = Q.map j) :
    ∃ (u : S) (P : A[X]), IsUnit u ∧ P.map (algebraMap A S) = C u * Q := by
  have H (n) : ∃ u a, IsUnit (algebraMap A S u) ∧ algebraMap A S a = algebraMap A S u * Q.coeff n := by
    obtain ⟨⟨a, b, hb⟩, e⟩ := IsLocalization.surj (nonZeroDivisors A) (m.coeff n)
    have hn : algebraMap F L (m.coeff n) = j (Q.coeff n) := by simpa using congr(coeff $h n)
    have e : Q.coeff n * algebraMap A S b = algebraMap A S a :=
      hj (by simpa [hn, ← IsScalarTower.algebraMap_apply] using congr(algebraMap F L $e))
    obtain ⟨u, hu, c, hc⟩ := exists_dvd_mul (Dvd.intro_left _ e)
    refine ⟨u, c, hu, Module.Flat.isSMulRegular_of_nonZeroDivisors hb ?_⟩
    simp only [Algebra.smul_def]
    rw [← map_mul, ← hc, map_mul, ← e]
    ring
  choose u a hu ha using H
  obtain ⟨P, hP⟩ : C (algebraMap A S (∏ n ∈ Q.support, u n)) * Q ∈ lifts (algebraMap A S) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ?_
    rw [coeff_C_mul]
    by_cases hn : Q.coeff n = 0
    · exact ⟨0, by simp [hn]⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem u (mem_support_iff.2 hn)
    exact ⟨a n * c, by rw [hc, map_mul, map_mul, ha]; ring⟩
  exact ⟨_, P, by simp [hu], hP⟩

theorem simple_root_of_separating [Module.Flat A S] [IsAlgClosed L] {φ : E →ₐ[F] L} {b : E}
    {s : (E →ₐ[F] L) → S} (hs : ∀ ψ, j (s ψ) = ψ b) (h : ∀ ψ ≠ φ, IsUnit (s φ - s ψ)) :
    F⟮b⟯ = ⊤ ∧ ∃ P : A[X], aeval (s φ) P = 0 ∧ IsUnit (aeval (s φ) (derivative P)) := by
  classical
  have hb := (Field.primitive_element_iff_algHom_eq_of_eval F L (fun _ => IsAlgClosed.splits _) b φ).2
    fun ψ e => by_contra fun hne => (h ψ (Ne.symm hne)).ne_zero (sub_eq_zero.2 (hj (by rw [hs, hs, e])))
  have hi := (Field.primitive_element_iff_algHom_eq_of_eval' F L (fun _ => IsAlgClosed.splits _) b).1 hb
  have e : (minpoly F b).map (algebraMap F L) = Lagrange.nodal .univ fun ψ : E →ₐ[F] L => ψ b :=
    eq_of_monic_of_dvd_of_natDegree_le Lagrange.nodal_monic ((minpoly.monic (.of_finite F b)).map _)
      (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hi) fun ψ => by simp [dvd_iff_isRoot])
      (by simpa using minpoly.natDegree_le (A := F) b)
  obtain ⟨u, P, hu, hP⟩ := exists_map_eq hj (Q := Lagrange.nodal .univ s)
    (e.trans (by simp [Lagrange.nodal, Polynomial.map_prod, hs]))
  refine ⟨hb, P, ?_, ?_⟩
  · rw [← eval_map_algebraMap, hP, eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ φ), mul_zero]
  · rw [← eval_map_algebraMap, ← derivative_map, hP, derivative_C_mul, eval_C_mul,
      Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ φ), Lagrange.eval_nodal]
    exact hu.mul (IsUnit.prod_iff.2 fun ψ hψ => h ψ (Finset.ne_of_mem_erase hψ))

theorem exists_separating {ι k l : Type} [Field k] [CharZero k] [Algebra k A] [CommRing l] [Algebra l S]
    [IsDomain A] [Algebra A E] [IsScalarTower A F E] [IsDomain S] [IsIntegrallyClosed S] (D : ι → Derivation l S S)
    (hD : ∀ i, ∃ δ : Derivation k A A, ∀ a, D i (algebraMap A S a) = algebraMap A S (δ a))
    (hS : ∀ I : Set S, (∀ i, ∀ s ∈ I, D i s ∈ I) → ∀ s ∈ I, s ≠ 0 → ∃ u ∈ I, IsUnit u)
    (hE : ∀ (ψ : E →ₐ[F] L) f, ψ f ∈ Subfield.closure (Set.range j)) (φ : E →ₐ[F] L) :
    ∃ (b : E) (s : (E →ₐ[F] L) → S), (∀ ψ, j (s ψ) = ψ b) ∧ ∀ ψ ≠ φ, IsUnit (s φ - s ψ) := by
  algebraize [(algebraMap A E).comp (algebraMap k A)]
  have := Algebra.charZero_of_charZero k A
  have := FaithfulSMul.trans A F E
  have := FaithfulSMul.trans A F L
  have : Algebra.IsAlgebraic A E := (IsFractionRing.comap_isAlgebraic_iff (K := F)).2 inferInstance
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors A)
  have := Algebra.FormallyEtale.of_isSeparable F E
  have := Algebra.FormallyEtale.comp A F E
  obtain ⟨B, hB⟩ : ∃ B : Subalgebra A E, ∀ b, b ∈ B ↔ ∀ ψ : E →ₐ[F] L, ψ b ∈ j.range :=
    ⟨⨅ ψ : E →ₐ[F] L, j.range.comap (ψ.restrictScalars A), fun _ => Algebra.mem_iInf⟩
  choose ρ hρ using fun ψ : E →ₐ[F] L =>
    exists_factorisation hj (ψ.restrictScalars A) (R := B) fun b hb => (hB b).1 hb ψ
  have stable (i) (b : B) : ∃ c, ∀ ψ, ρ ψ c = D i (ρ ψ b) := by
    obtain ⟨δ, hδ⟩ := hD i
    obtain ⟨δ', hδ'⟩ := exists_derivation_extension E δ
    have e (ψ) := map_derivation _ hj δ' (D i) (fun a => by rw [hδ, hδ', j.commutes, AlgHom.commutes]) (hρ ψ b)
    exact ⟨⟨δ' b, (hB _).2 fun ψ => ⟨_, e ψ⟩⟩, fun ψ => hj ((hρ ψ _).trans (e ψ).symm)⟩
  have separate (ψ) (h : ψ ≠ φ) : ∃ b, IsUnit (ρ φ b - ρ ψ b) := by
    obtain ⟨f, hf⟩ := DFunLike.ne_iff.1 h.symm
    obtain ⟨a, ha, hi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) f).exists_integral_multiple
    let b : B := ⟨a • f, (hB _).2 fun ψ => mem_range_of_isIntegral hj (hE ψ _) (hi.map (ψ.restrictScalars A))⟩
    refine Set.exists_range_iff.1 (hS _ (fun i => Set.forall_mem_range.2 fun b => ?_) _ ⟨b, rfl⟩ fun e => ?_)
    · exact (stable i b).imp fun c hc => by simp [hc]
    · simpa [hρ, b, ha, hf] using congrArg j (sub_eq_zero.1 e)
  obtain ⟨b, hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun ψ : {ψ // ψ ≠ φ} =>
    (((IsLocalRing.maximalIdeal S).restrictScalars A).comap
      ((ρ φ).toLinearMap - (ρ ψ).toLinearMap)).restrictScalars k)
    fun ψ h => (separate ψ ψ.2).elim fun b => Submodule.eq_top_iff'.1 h b
  exact ⟨b, (ρ · b), (hρ · b), fun ψ h => not_not.1 (hb ⟨ψ, h⟩)⟩

end fractions

variable {K : Type} [Field K] [Algebra A K] [FaithfulSMul A K] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [IsDomain A] [Module.Flat A S] {Φ : K →ₐ[A] L} {O : ValuationSubring K} {f : K}

theorem mem_henselization_of_simple_root (hO : ∀ f, Φ f ∈ j.range → f ∈ O) {b : K} {s : S} (hs : j s = Φ b)
    {P : A[X]} (h₀ : aeval s P = 0) (h₁ : IsUnit (aeval s (derivative P)))
    (hb : f ∈ Subfield.closure (Algebra.adjoin A {b})) (hf : Φ f ∈ j.range) : f ∈ henselization A O := by
  have unit {g : K} {u : S} (h : j u = Φ g) (hu : IsUnit u) : g ≠ 0 ∧ Φ g⁻¹ ∈ j.range :=
    ⟨by simpa [h] using hu.map j, ↑hu.unit⁻¹, by simp [h]⟩
  have e (Q : A[X]) : j (aeval s Q) = Φ (aeval b Q) := by rw [← aeval_algHom_apply, hs, aeval_algHom_apply]
  obtain ⟨hne, hw⟩ := unit (e _) h₁
  let R := Algebra.adjoin A {b, (aeval b (derivative P))⁻¹}
  have hR : R ≤ j.range.comap Φ := Algebra.adjoin_le (Set.pair_subset ⟨s, hs⟩ hw)
  have : Algebra.FiniteType A R := .adjoin_of_finite (Set.toFinite _)
  have : Algebra.FormallyUnramified A R := by
    let b' : R := ⟨b, Algebra.subset_adjoin (.inl rfl)⟩
    let w : R := ⟨_, Algebra.subset_adjoin (.inr rfl)⟩
    have e₀ : aeval b' P = 0 := Subtype.ext (by simpa [h₀, b'] using (e P).symm)
    have e₁ : w * aeval b' (derivative P) = 1 := Subtype.ext (by simp [w, b', hne])
    have hD : KaehlerDifferential.D A R b' = 0 := by
      simpa [e₀, smul_smul, e₁] using congr(w • $((KaehlerDifferential.D A R).map_aeval P b')).symm
    have : KaehlerDifferential.D A R = 0 := by
      refine Derivation.ext_of_adjoin_eq_top _ (Algebra.adjoin_adjoin_coe_preimage) ?_
      rintro r (h | h)
      · rwa [show r = b' from Subtype.ext h]
      · simp [show r = w from Subtype.ext h, Derivation.leibniz_of_mul_eq_one _ e₁, hD]
    refine ⟨(Submodule.subsingleton_iff R).1 (subsingleton_of_bot_eq_top ?_)⟩
    simp [← KaehlerDifferential.span_range_derivation, this]
  have : FaithfulSMul A R := .tower_bot A R K
  have := etale_of_formallyUnramified A R
  obtain ⟨ρ, hρ⟩ := exists_factorisation hj Φ hR
  algebraize [ρ.toRingHom]
  have := Algebra.FormallyUnramified.flat_of_restrictScalars A R S
  obtain ⟨p, hp, q, hq, rfl⟩ := Subfield.mem_closure_iff.1 hb
  have hle : Subring.closure (Algebra.adjoin A {b}) ≤ R.toSubring :=
    Subring.closure_le.2 (Algebra.adjoin_mono (by simp))
  have hRO (r) (hr : r ∈ R) := hO r (hR hr)
  rcases eq_or_ne q 0 with rfl | hq₀
  · exact ⟨R, ‹_›, by simp, hRO⟩
  obtain ⟨v, (hv : j v = _)⟩ := hf
  obtain ⟨u, hu, c, hc⟩ := exists_dvd_mul (A := R) (S := S) (show ρ ⟨q, hle hq⟩ ∣ ρ ⟨p, hle hp⟩ from
    ⟨v, hj (by rw [map_mul, hρ, hρ, hv, ← map_mul, mul_div_cancel₀ _ hq₀])⟩)
  obtain ⟨hu₀, hu⟩ := unit (hρ u) hu
  rw [(div_eq_div_iff hq₀ hu₀).2 ((congrArg Subtype.val hc).trans (mul_comm q c))]
  exact div_mem_henselization hRO c.2 u.2 (hO _ hu)

theorem mem_henselization_of_conjugates {ι k l : Type} [Field k] [CharZero k] [Algebra k A] [CommRing l]
    [Algebra l S] [IsDomain S] [IsIntegrallyClosed S] [IsAlgClosed L] [Algebra.IsAlgebraic A K]
    (D : ι → Derivation l S S)
    (hD : ∀ i, ∃ δ : Derivation k A A, ∀ a, D i (algebraMap A S a) = algebraMap A S (δ a))
    (hS : ∀ I : Set S, (∀ i, ∀ s ∈ I, D i s ∈ I) → ∀ s ∈ I, s ≠ 0 → ∃ u ∈ I, IsUnit u)
    (hO : ∀ f, Φ f ∈ j.range → f ∈ O) (hf : Φ f ∈ j.range)
    (h : ∀ ψ : K →ₐ[A] L, ψ f ∈ Subfield.closure (Set.range j)) : f ∈ henselization A O := by
  obtain ⟨F, _, _, _, _, _⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra A F) (_ : IsFractionRing A F)
      (_ : Algebra F K), IsScalarTower A F K :=
    ⟨FractionRing A, inferInstance, inferInstance, inferInstance, FractionRing.liftAlgebra A K, inferInstance⟩
  algebraize [(Φ.comp (IsScalarTower.toAlgHom A F K)).toRingHom]
  have := Algebra.charZero_of_charZero k A
  have := Algebra.charZero_of_charZero A F
  have : Algebra.IsAlgebraic F K := (IsFractionRing.comap_isAlgebraic_iff (A := A)).1 ‹_›
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) f)
  have le {T : Subfield K} {g : K} (hT : ∀ a, algebraMap A K a ∈ T) (hg : g ∈ T) : F⟮g⟯.toSubfield ≤ T := by
    refine adjoin_le_subfield F _ (Set.range_subset_iff.2 fun c => ?_) (by simpa)
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) c
    simpa [← IsScalarTower.algebraMap_apply] using div_mem (hT a) (hT b)
  obtain ⟨b, s, hs, hu⟩ := exists_separating hj (F := F) (E := F⟮f⟯) D hD hS (fun ψ g => by
    obtain ⟨ψ, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := K) ψ
    exact le (T := (Subfield.closure (Set.range j)).comap ψ.toRingHom)
      (fun a => Subfield.subset_closure ⟨_, (j.commutes a).trans ((ψ.restrictScalars A).commutes a).symm⟩)
      (h (ψ.restrictScalars A)) g.2) (.comp ⟨Φ.toRingHom, fun _ => rfl⟩ F⟮f⟯.val)
  obtain ⟨hb, P, h₀, h₁⟩ := simple_root_of_separating hj hs hu
  have hb : F⟮b.1⟯ = F⟮f⟯ := by rw [← lift_adjoin_simple, hb, lift_top]
  exact mem_henselization_of_simple_root hj hO (b := b) (hs _) h₀ h₁
    (le (fun a => Subfield.subset_closure (Subalgebra.algebraMap_mem _ a))
      (Subfield.subset_closure (Algebra.self_mem_adjoin_singleton A b.1)) (hb.ge (mem_adjoin_simple_self F f))) hf

end MainClauses.AnabelianReciprocity.Forms.Prym.Nash
