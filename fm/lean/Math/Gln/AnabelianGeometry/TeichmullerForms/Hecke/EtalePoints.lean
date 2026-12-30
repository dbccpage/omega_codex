import Gln.AnabelianGeometry.TeichmullerForms.Hecke.SmoothPoints

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.EtalePoints
open Filter Topology Function SmoothPoints TensorProduct

variable {B R K : Type} [CommRing B] [CommRing R] [Field K]

variable (B R) in
theorem isAlgebraic_of_unramified [Algebra B R] [IsDomain R] [FaithfulSMul B R] [Algebra.FormallyUnramified B R]
    [Algebra.EssFiniteType B R] : Algebra.IsAlgebraic B R := by
  have := (FaithfulSMul.algebraMap_injective B R).isDomain
  let := FractionRing.liftAlgebra B (FractionRing R)
  have := Algebra.FormallyUnramified.of_restrictScalars B (FractionRing B) (FractionRing R)
  have := Algebra.EssFiniteType.of_comp B (FractionRing B) (FractionRing R)
  have := Algebra.FormallyUnramified.isSeparable (FractionRing B) (FractionRing R)
  exact (IsFractionRing.isAlgebraic_iff' B R (FractionRing R)).2
    ((IsFractionRing.comap_isAlgebraic_iff (K := FractionRing B)).2 inferInstance)

theorem injective_of_isAlgebraic [Algebra B R] [IsDomain R] [Algebra.IsAlgebraic B R] {u : R →+* K}
    (h : Injective (u ∘ algebraMap B R)) : Injective u := by
  refine (injective_iff_map_eq_zero u).2 fun r hr => by_contra fun h0 => ?_
  obtain ⟨b, hb, c, e⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := B) r).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h0)
  exact hb (h (by simp [e, hr]))

variable (R) in
theorem exists_embedding [IsAlgClosed K] [Algebra B R] [IsDomain R] [FaithfulSMul B R] [Algebra.IsAlgebraic B R]
    {x : B →+* K} (hx : Injective x) : ∃ u : R →+* K, Injective u ∧ ∀ b, u (algebraMap B R b) = x b := by
  have := hx.isDomain
  let := x.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective B K).2 hx
  let u : R →ₐ[B] K := IsAlgClosed.lift
  exact ⟨u, injective_of_isAlgebraic (B := B) fun a b e => by simpa using e, u.commutes⟩

theorem injective_of_etale [IsDomain R] {φ : B →+* R} (hφ : φ.Etale) {u : R →+* K} (h : Injective (u ∘ φ)) :
    Injective u := by
  algebraize [φ]
  have := (faithfulSMul_iff_algebraMap_injective B R).2 h.of_comp
  have := isAlgebraic_of_unramified B R
  exact injective_of_isAlgebraic (B := B) h

theorem exists_lift [IsAlgClosed K] {φ : B →+* R} (hφ : φ.Etale) (x : B →+* K) {L : Type} [Field L] (v : R →+* L)
    (h : ∀ b, x b = 0 → v (φ b) = 0) : ∃ u : R →+* K, (∀ b, u (φ b) = x b) ∧ ∀ r, u r = 0 → v r = 0 := by
  algebraize [φ]
  have := RingHom.ker_isPrime x
  have := RingHom.ker_isPrime v
  obtain ⟨Q, hQ, _, _⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := RingHom.ker x)
    (q := (RingHom.ker v).under B) (RingHom.ker v) h
  have := Algebra.FormallyUnramified.of_restrictScalars B (B ⧸ RingHom.ker x) (R ⧸ Q)
  have := Algebra.EssFiniteType.of_comp B (B ⧸ RingHom.ker x) (R ⧸ Q)
  have := isAlgebraic_of_unramified (B ⧸ RingHom.ker x) (R ⧸ Q)
  obtain ⟨u, hu, e⟩ := exists_embedding (R ⧸ Q) x.kerLift_injective
  exact ⟨u.comp (Ideal.Quotient.mk Q), fun b => e (Ideal.Quotient.mk _ b),
    fun r hr => hQ (Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff u hu).1 hr))⟩

theorem exists_component [IsAlgClosed K] {O L : Type} [CommRing O] [Field L] {φ : B →+* R} (hφ : φ.Etale)
    (j : B →+* O) {e : O →+* K} (he : Injective e) {x : O →+* L} {u : R →+* L} (h : ∀ b, u (φ b) = x (j b)) :
    ∃ (T : Type) (_ : CommRing T) (l : O →+* T) (r : R →+* T) (η : T →+* K) (v : T →+* L),
      (∀ a, η a = 0 → v a = 0) ∧ (∀ b, r (φ b) = l (j b)) ∧ η.comp l = e ∧ v.comp l = x ∧ v.comp r = u := by
  algebraize [φ, j, x.comp j]
  let v : O ⊗[B] R →ₐ[B] L := Algebra.TensorProduct.productMap ⟨x, fun _ => rfl⟩ ⟨u, h⟩
  obtain ⟨η, hη, hv⟩ := exists_lift (φ := algebraMap O (O ⊗[B] R)) (RingHom.etale_algebraMap.2 inferInstance) e
    v.toRingHom fun a ha => by simp [(map_eq_zero_iff e he).1 ha]
  exact ⟨_, _, _, Algebra.TensorProduct.includeRight.toRingHom, η, _, hv,
    (Algebra.TensorProduct.includeRight (R := B) (A := O) (B := R)).commutes, RingHom.ext hη,
    by ext; simp [v], by ext; simp [v]⟩

variable {k : Type} [Field k] [Algebra k ℂ] [Algebra k B] [Algebra k R] {φ : B →ₐ[k] R} {u : R →ₐ[k] ℂ}

theorem areCoordinates_comp (hφ : φ.toRingHom.Etale) {n : Type} {a : n → B} (h : AreCoordinates (u.comp φ) a) :
    AreCoordinates u fun i => φ (a i) := by
  algebraize [φ.toRingHom, u.toRingHom, (u.comp φ).toRingHom]
  have : IsScalarTower B R ℂ := .of_algebraMap_eq fun _ => rfl
  have hΩ := KaehlerDifferential.isBaseChange_of_formallyEtale k B R
  refine ⟨fun δ hδ e => ?_, fun w => ?_⟩
  · have h0 := h.eq_zero (δ ∘ₗ φ.toLinearMap) (fun a b => by simpa using hδ (φ a) (φ b)) e
    let D : Derivation k R ℂ := .mk' δ hδ
    have : D.liftKaehlerDifferential = 0 := hΩ.algHom_ext' _ _ <| Derivation.liftKaehlerDifferential_unique _ _ <|
      Derivation.ext fun b => by simpa using show D (algebraMap B R b) = 0 from LinearMap.congr_fun h0 b
    exact LinearMap.ext fun r => (D.liftKaehlerDifferential_comp_D r).symm.trans (LinearMap.congr_fun this _)
  · obtain ⟨δ, hδ, e⟩ := h.exists_eq w
    let D : Derivation k B ℂ := .mk' δ hδ
    let E : Derivation k R ℂ := (hΩ.lift D.liftKaehlerDifferential).compDer (KaehlerDifferential.D k R)
    refine ⟨E.toLinearMap, E.leibniz, fun i => ?_⟩
    have := hΩ.lift_eq D.liftKaehlerDifferential (KaehlerDifferential.D k B (a i))
    rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D] at this
    exact this.trans (e i)

variable (u) in
theorem areCoordinates_of_etale {n : Type} {a : n → R} (h : (MvPolynomial.aeval (R := k) a).toRingHom.Etale) :
    AreCoordinates u a := by
  simpa using areCoordinates_comp (u := u) h (areCoordinates_of_basis _
    (KaehlerDifferential.mvPolynomialBasis k n) (KaehlerDifferential.mvPolynomialBasis_apply k n))

variable (u) in
theorem exists_section [Algebra.Smooth k B] [Algebra.Smooth k R] (hφ : φ.toRingHom.Etale) :
    ∃ (n : Type) (_ : Fintype n) (a : n → B) (T : (n → ℂ) → R →ₐ[k] ℂ), (T fun i => u (φ (a i))) = u ∧
      (∀ r, AnalyticAt ℂ (T · r) fun i => u (φ (a i))) ∧
      ∀ᶠ v in nhdsPoint (u.comp φ), (T fun i => v (a i)).comp φ = v := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := B)
  obtain ⟨S, hS⟩ := exists_areCoordinates (x := u.comp φ) (u := fun b : s => b.1) fun δ hδ e => by
    algebraize [(u.comp φ).toRingHom]
    exact congrArg Derivation.toLinearMap
      (Derivation.ext_of_adjoin_eq_top (D1 := .mk' δ hδ) (D2 := 0) _ hs fun b hb => e ⟨b, hb⟩)
  have := Fintype.ofFinite S
  obtain ⟨Φ, hΦ, -⟩ := hS.exists_chart
  obtain ⟨T, hl, hr⟩ := (areCoordinates_comp hφ hS).exists_chart
  have h0 := self_of_nhdsPoint hl
  have ha : Tendsto (fun (v : B →ₐ[k] ℂ) (i : S) => v i.1.1) (nhdsPoint (u.comp φ)) (𝓝 fun i => u (φ i.1.1)) :=
    tendsto_pi_nhds.2 fun _ => tendsto_nhdsPoint.1 tendsto_id _
  have hT : Tendsto (fun z => (T z).comp φ) (𝓝 fun i => u (φ i.1.1)) (nhdsPoint (u.comp φ)) :=
    tendsto_nhdsPoint.2 fun b => by simpa [h0] using (hr.self_of_nhds.1 (φ b)).continuousAt.tendsto
  refine ⟨S, this, fun i => i.1.1, T, h0, hr.self_of_nhds.1, ?_⟩
  filter_upwards [hΦ, ha.eventually hr, ha.eventually (hT.eventually hΦ)] with v h1 h2 h3
  exact h3.symm.trans ((congrArg Φ (funext h2.2)).trans h1)

end MainClauses.AnabelianReciprocity.Forms.Hecke.EtalePoints
