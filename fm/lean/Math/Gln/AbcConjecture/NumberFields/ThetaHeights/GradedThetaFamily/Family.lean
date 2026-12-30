module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.GradedThetaFamily.Smooth
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Sections
public import Gln.AbcConjecture.NumberFields.ThetaHeights.GradedThetaFamily.PoleOrder

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial AbcNumberFields.Preliminaries₃ AbcNumberFields.Projective TensorProduct

variable {g M : ℕ}

theorem exists_eq_sum_weightedHomogeneousComponent {σ R : Type} [CommSemiring R] (w : σ → ℕ)
    (φ : MvPolynomial σ R) :
    ∃ D : ℕ, φ = ∑ d ∈ Finset.range D, weightedHomogeneousComponent w d φ := by
  refine ⟨weightedTotalDegree w φ + 1, ?_⟩
  conv_lhs => rw [← sum_weightedHomogeneousComponent w φ]
  refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
  rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  by_contra h
  exact hd (weightedHomogeneousComponent_eq_zero _ φ (not_le.1 h))

def Derivation.ofMapEqZero {A R K : Type} [CommRing A] [CommRing R] [CommRing K] [Algebra A K] [Algebra R K]
    (D : Derivation A K K) (h : ∀ r, D (algebraMap R K r) = 0) : Derivation R K K where
  toFun := D
  map_add' := D.map_add
  map_smul' r f := by
    show D (r • f) = r • D f
    rw [Algebra.smul_def, D.leibniz, h, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem isFormOfDegree_baseScale_mul_nullMoment (M : ℕ) (e : Characteristic g M) (j : Fin g) :
    IsFormOfDegree 1 (baseScale g * nullMoment {j} M e) :=
  ⟨fun τ => levelMoment {j} M τ 0 e, fun _ => by
    simp only [pow_one]
    rfl⟩

theorem isFormOfDegree_baseScale_sq : IsFormOfDegree 2 (baseScale g ^ 2) :=
  ⟨fun _ => 1, fun _ => by
    simp only [mul_one]
    rfl⟩

theorem ThetaBase.exists_null_not_mem {c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)]
    (T : ThetaBase g M c B) (a₀ : Characteristic g M) {𝔪 : Ideal B} (h𝔪 : 𝔪 ≠ ⊤) : ∃ t, T.null t ∉ 𝔪 := by
  by_contra hall
  push Not at hall
  refine h𝔪 (eq_top_iff.2 (T.span_null a₀ ▸ Ideal.span_le.2 ?_))
  rintro _ ⟨a, -, rfl⟩
  exact hall a

theorem ThetaBase.exists_section_not_mem {c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)] (hM : 0 < M)
    (T : ThetaBase g M c B) (a₀ : Characteristic g M) {𝔪 : Ideal B} (h𝔪 : 𝔪 ≠ ⊤) :
    ∃ s : Algebra.adjoin B (Set.range (familyCoordinate (g := g) M)) →ₐ[B] B,
      s ⟨familyCoordinate M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ ∉ 𝔪 := by
  obtain ⟨t, ht⟩ := T.exists_null_not_mem a₀ h𝔪
  obtain ⟨s, u, hs⟩ := T.exists_section hM a₀ t
  refine ⟨s, fun hmem => ht ?_⟩
  rw [hs] at hmem
  simpa using 𝔪.mul_mem_left (↑u⁻¹) hmem

theorem ThetaBase.exists_ringHom_chart {c : ℕ} {B : Type} [CommRing B] [Algebra B (TotalField g)] (hM : 0 < M)
    (T : ThetaBase g M c B) (a₀ : Characteristic g M) {A : Type} [Field A] (x : B →+* A) :
    ∃ e : chart B (familyCoordinate (g := g) M) a₀ →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  obtain ⟨s, hs⟩ := T.exists_section_not_mem hM a₀ (RingHom.ker_ne_top x)
  exact AbcNumberFields.ThetaHeights.exists_ringHom_chart (familyCoordinate_ne_zero M) x s a₀ hs
theorem Parallelism.faithful_of_rationalHull {B K ι ν : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (hinj : Function.Injective (algebraMap B K)) {y : ι → K} (P : Parallelism B ν g y)
    (P' : Parallelism (rationalHull B K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f) (c : ι)
    (hs : Algebra.Smooth B (chart B y c)) (h : P'.Faithful c) : P.Faithful c :=
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 hinj
  P.faithful_of_isLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) P' hd c hs h

namespace ThetaCone

variable (T : ThetaCone g M)

structure IsFamily (N : ℕ) (F : GradedFamily T.cone.coordRing (TotalField g) g) where
  openEquiv : F.Open ≃ Fin T.r
  den_eq : ∀ i, F.den i = T.denominator N (openEquiv i)
  covectorEquiv : F.Covector ≃ Characteristic g M
  minor_eq : ∀ E, F.minor E = T.cone.classOf (T.D (covectorEquiv ∘ E))
  frameEquiv : F.Frame ≃ {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
  jacobian_eq : ∀ f, F.jacobian f = T.cone.classOf (T.cone.W (frameEquiv f))
  member : F.Frame → F.Member → T.cone.θ
  frame_eq : ∀ f i, F.frame f i = T.cone.classOf (X (.inl (member f i)))
  scale_form : ∀ (d : ℕ) (G : BaseRing g), IsFormOfDegree d G → F.scale (baseElement g G) = 2 ^ d * baseElement g G
  bad_pos : 0 < F.bad
  covectorDegree_eq : F.covectorDegree = 1
  volumeDegree_eq : F.volumeDegree = 2
  jacobianDegree_eq : F.jacobianDegree = frameDegree g

theorem familyDerivation_algebraMap_coordRing (j : Fin g) (r : T.cone.coordRing) :
    familyDerivation j (algebraMap T.cone.coordRing (TotalField g) r) = 0 := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact familyDerivation_baseFieldMap j _

theorem exists_isFamily (hS : Cech.SerreVanishing) (hM : 0 < M) (h2 : 2 ∣ M) (ht : ModularTranscendence g M) :
    ∃ (N : ℕ) (F : GradedFamily T.cone.coordRing (TotalField g) g),
      0 < N ∧ T.N₀ ∣ N ∧ Nonempty (T.IsFamily N F) := by
  classical
  obtain ⟨N, hN, hN2, hsm⟩ := T.exists_smoothCharts hM h2 ht
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  obtain ⟨σ, hσy, hσd, hσf⟩ := exists_scale g
  choose B hBminor hBnull using fun k => T.exists_thetaBase hN hN2 k
  have B' := fun k => (T.exists_thetaBase_rational hN hN2 k).some
  choose P hPd hPc hPv hPm using fun k => (B k).exists_parallelism hM h2
  choose P' hP'd hP'c hP'v hP'm using fun k => (B' k).exists_parallelism hM h2
  have hsm' := fun k => T.smoothCharts_rational hM h2 ht hN hN2 k (P' k) (hP'd k)
  let c₀ : Characteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  let _ : LinearOrder (Characteristic g M) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hsum : ∀ r : T.cone.coordRing, ∃ (D : ℕ) (c : ℕ → T.cone.coordRing),
      (∀ d, σ (algebraMap _ (TotalField g) (c d)) = 2 ^ d * algebraMap _ (TotalField g) (c d)) ∧
        r = ∑ d ∈ Finset.range D, c d := by
    intro r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨D, hD⟩ := exists_eq_sum_weightedHomogeneousComponent T.cone.weight G
    refine ⟨D, fun d => T.cone.classOf (weightedHomogeneousComponent T.cone.weight d G),
      fun d => T.scale_classOf hσf (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_⟩
    conv_lhs => rw [hD]
    exact map_sum _ _ _
  have hspan : ∀ k, Ideal.span (Set.range fun a : T.cone.θ =>
      algebraMap T.cone.coordRing (T.openRing N k) (T.cone.classOf (X (.inl a)))) = ⊤ := by
    intro k
    refine eq_top_iff.2 ((B k).span_null c₀ ▸ Ideal.span_mono ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨T.eθ.symm a, (hBnull k a).symm⟩
  obtain ⟨n, rk, L, d, N', v, l, hN', hvan, hproj, hrank, hv, hlm, hsplit, hind⟩ :=
    exists_order_and_forms (R := T.cone.coordRing) (K := TotalField g) (ι := Characteristic g M)
      (κ := Fin T.r) (θ := T.cone.θ) hS T.algebraMap_injective σ hsum (familyCoordinate M)
      (familyCoordinate_ne_zero M) (hσy M) c₀ (T.denominator N) (T.denominator_ne_zero hN)
      (fun a => T.cone.classOf (X (.inl a)))
      (fun a => by
        have h := T.scale_classOf hσf (isWeightedHomogeneous_X ℤ T.cone.weight (Sum.inl a))
        rwa [show T.cone.weight (Sum.inl a) = 1 from rfl, pow_one] at h)
      hspan P P' (fun k j f => by rw [hP'd, hPd]) (fun k => by rw [hP'c, hPc]) (fun k => by rw [hP'v, hPv])
      (fun k => (hsm' k).2 c₀) hsm (fun k => (hsm' k).1) (fun k => (B k).isGradedFamily)
      (fun k => (B' k).isGradedFamily)
      (fun k _ h𝔪 => (B' k).exists_section_not_mem hM c₀ h𝔪.ne_top)
  let F : GradedFamily T.cone.coordRing (TotalField g) g :=
    { Coordinate := Characteristic g M
      Covector := Characteristic g M
      Open := Fin T.r
      Form := Fin L
      Frame := {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
      Member := BaseIndex g
      injective := T.algebraMap_injective
      scale := σ
      exists_sum := hsum
      coord := familyCoordinate M
      coord_ne_zero := familyCoordinate_ne_zero M
      scale_coord := hσy M
      origin := c₀
      den := T.denominator N
      den_ne_zero := T.denominator_ne_zero hN
      scale_den := fun k => ⟨4 ^ g, T.scale_classOf hσf (by
        simpa using (isWeightedHomogeneous_C T.cone.weight (N : ℤ)).mul (T.familyHomogeneous k))⟩
      deriv := fun j => Derivation.ofMapEqZero (familyDerivation j) (T.familyDerivation_algebraMap_coordRing j)
      covector := familyCovector M
      volume := familyVolume g T.c
      minor := fun E => T.cone.classOf (T.D E)
      covectorDegree := 1
      volumeDegree := 2
      scale_deriv := hσd
      scale_covector := fun e j => hσf 1 _ (isFormOfDegree_baseScale_mul_nullMoment M e j)
      scale_volume := by
        rw [familyVolume, map_mul, map_natCast, hσf 2 _ isFormOfDegree_baseScale_sq]
        ring
      parallelism := P
      parallelism_deriv := hPd
      parallelism_covector := hPc
      parallelism_volume := hPv
      parallelism_minor := fun k E => by rw [hPm]; exact hBminor k E
      smooth := hsm
      faithful := fun k a => Parallelism.faithful_of_rationalHull Subtype.val_injective (P k) (P' k)
        (fun j f => by rw [hP'd, hPd]) a (hsm k a) ((hsm' k).2 a)
      graded := fun k => (B k).isGradedFamily
      order := n
      vanish := hvan
      rank := rk
      projective := hproj
      finrank_eq := hrank
      formValue := v
      formDegree := d
      scale_formValue := hv
      form := l
      form_monomial := hlm
      form_split := hsplit
      bad := N'
      independent := hind
      exists_point := fun k _ _ x => (B k).exists_ringHom_chart hM c₀ x
      frame := fun f i => T.cone.classOf (X (.inl (T.eθ.symm (T.eΦ f.1 i))))
      jacobian := fun f => T.cone.classOf (T.cone.W f.1)
      jacobianDegree := frameDegree g
      scale_frame := fun f i => by
        have h := T.scale_classOf hσf (isWeightedHomogeneous_X ℤ T.cone.weight (Sum.inl (T.eθ.symm (T.eΦ f.1 i))))
        rwa [show T.cone.weight (Sum.inl (T.eθ.symm (T.eΦ f.1 i))) = 1 from rfl, pow_one] at h
      scale_jacobian := fun f => by
        have h := T.scale_classOf hσf (T.cone.W_homogeneous f.1)
        rwa [T.k₁_eq] at h
      smooth_base := fun k => T.formallySmooth_openRing hN hN₀ k
      weakFrame := fun k f => Classical.choice (T.nonempty_weakFrame hN hN₀ k f.2) }
  exact ⟨N, F, hN, hN₀, ⟨{
    openEquiv := Equiv.refl _
    den_eq := fun _ => rfl
    covectorEquiv := Equiv.refl _
    minor_eq := fun _ => rfl
    frameEquiv := Equiv.refl _
    jacobian_eq := fun _ => rfl
    member := fun f i => T.eθ.symm (T.eΦ f.1 i)
    frame_eq := fun _ _ => rfl
    scale_form := hσf
    bad_pos := hN'
    covectorDegree_eq := rfl
    volumeDegree_eq := rfl
    jacobianDegree_eq := rfl }⟩⟩

end ThetaCone

end AbcNumberFields.ThetaHeights
