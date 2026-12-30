import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.EmbeddingProblems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.OpenSubgroupCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.InertiaImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
section
variable {k M L A B : Type} [Field k] [Field M] [Field L] [Algebra k M] [Algebra k L] [Field A] [Field B] [Algebra M A] [Algebra L B]
  (μ : M ≃ₐ[k] L) (Θ : A ≃+* B) (h : ∀ z, Θ (algebraMap M A z) = algebraMap L B (μ z))
def placeImage (V : Place k M) : Place k L := ⟨V.1.comap (μ.symm : L →+* M), fun c => by
    change μ.symm (algebraMap k L c) ∈ V.1
    rw [AlgEquiv.commutes]; exact V.2.1 c,
  fun e => V.2.2 (eq_top_iff.2 fun z _ => by
    have : μ z ∈ V.1.comap (μ.symm : L →+* M) := e ▸ ValuationSubring.mem_top _
    change μ.symm (μ z) ∈ V.1 at this
    rwa [μ.symm_apply_apply] at this)⟩
theorem mem_placeImage_iff₂ (V : Place k M) (z : L) : z ∈ (placeImage μ V).1 ↔ μ.symm z ∈ V.1 := Iff.rfl
theorem placeImage_symm_placeImage (V : Place k M) : placeImage μ.symm (placeImage μ V) = V := Subtype.ext (by
  ext z; rw [mem_placeImage_iff₂, mem_placeImage_iff₂, AlgEquiv.symm_symm, μ.symm_apply_apply])
theorem placeImage_valuation_le_iff (V : Place k M) (x y : L) : (placeImage μ V).1.valuation x ≤ (placeImage μ V).1.valuation y ↔ V.1.valuation (μ.symm x) ≤ V.1.valuation (μ.symm y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨μ.symm a, a.2⟩, (map_mul μ.symm _ _).symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨⟨μ a, by rw [mem_placeImage_iff₂, μ.symm_apply_apply]; exact a.2⟩, μ.symm.injective ?_⟩
    rw [map_mul, ← ha]
    exact congrArg (· * _) (μ.symm_apply_apply _)
theorem placeImage_valuation_lt_one_iff (V : Place k M) (x : L) : (placeImage μ V).1.valuation x < 1 ↔ V.1.valuation (μ.symm x) < 1 := by
  have := placeImage_valuation_le_iff μ V 1 x
  rw [map_one, map_one, map_one] at this
  rw [← not_le, ← not_le, this]
theorem isUnif_symm_of_isUnif_placeImage {V : Place k M} {t : L} (u : IsUnif (placeImage μ V) t) : IsUnif V (μ.symm t) :=
  ⟨fun e => u.1 (μ.symm.injective (e.trans (map_zero _).symm)), (placeImage_valuation_lt_one_iff μ V t).1 u.2.1, fun a ha => by
    obtain ⟨a, rfl⟩ := μ.symm.surjective a
    exact (placeImage_valuation_le_iff μ V _ _).1 (u.2.2 a ((placeImage_valuation_lt_one_iff μ V a).2 ha))⟩
include h in
theorem symm_algebraMap_eq_algebraMap_symm (z : L) : Θ.symm (algebraMap L B z) = algebraMap M A (μ.symm z) := by
  rw [RingEquiv.symm_apply_eq, h, μ.apply_symm_apply]
def galoisConjHom : (A ≃ₐ[M] A) →* (B ≃ₐ[L] B) where
  toFun g := AlgEquiv.ofRingEquiv (f := Θ.symm.trans (g.toRingEquiv.trans Θ)) fun z => by
    change Θ (g (Θ.symm _)) = _
    rw [symm_algebraMap_eq_algebraMap_symm μ Θ h, AlgEquiv.commutes, h, μ.apply_symm_apply]
  map_one' := AlgEquiv.ext fun z => Θ.apply_symm_apply z
  map_mul' a b := AlgEquiv.ext fun z => by
    change Θ (a (b (Θ.symm z))) = Θ (a (Θ.symm (Θ (b (Θ.symm z)))))
    rw [Θ.symm_apply_apply]
theorem galoisConjHom_apply (g : A ≃ₐ[M] A) (z : B) : galoisConjHom μ Θ h g z = Θ (g (Θ.symm z)) := rfl
theorem galoisConjHom_galoisConjHom_symm (g : B ≃ₐ[L] B) : galoisConjHom μ Θ h (galoisConjHom μ.symm Θ.symm (symm_algebraMap_eq_algebraMap_symm μ Θ h) g) = g := AlgEquiv.ext fun z => by
  rw [galoisConjHom_apply, galoisConjHom_apply, RingEquiv.symm_symm, Θ.apply_symm_apply, Θ.apply_symm_apply]
theorem continuous_galoisConjHom [Algebra.IsIntegral M A] : Continuous (galoisConjHom μ Θ h) :=
  CurveSurfaceGroup.fr_cont _ fun x => Filter.mem_of_superset (CurveSurfaceGroup.stabilizer_mem_nhds_one (K := M) (Θ.symm x)) fun g hg => by
    change Θ (g (Θ.symm x)) = x
    rw [hg, Θ.apply_symm_apply]
include h in
theorem comap_symm_comap_eq_placeImage {V : Place k M} {O : ValuationSubring A} (e : O.comap (algebraMap M A) = V.1) :
    (O.comap (Θ.symm : B →+* A)).comap (algebraMap L B) = (placeImage μ V).1 := by
  ext z
  change Θ.symm (algebraMap L B z) ∈ O ↔ _
  rw [symm_algebraMap_eq_algebraMap_symm μ Θ h, mem_placeImage_iff₂, ← e]; rfl
theorem ine_placeImage_galoisConjHom {V : Place k M} {O : ValuationSubring A} {g : A ≃ₐ[M] A} (e : CurveSurfaceGroup.Ine V O g) :
    CurveSurfaceGroup.Ine (placeImage μ V) (O.comap (Θ.symm : B →+* A)) (galoisConjHom μ Θ h g) := ⟨comap_symm_comap_eq_placeImage μ Θ h e.1, fun z => by
  change Θ.symm z ∈ O ↔ Θ.symm (Θ (g (Θ.symm z))) ∈ O
  rw [Θ.symm_apply_apply]; exact e.2 _⟩
variable {p : ℕ}
theorem nuO_placeImage_galoisConjHom {ε : ℕ → k} {V : Place k M} {O : ValuationSubring A} {g : A ≃ₐ[M] A} (e : CurveSurfaceGroup.NuO p ε V O g) :
    CurveSurfaceGroup.NuO p ε (placeImage μ V) (O.comap (Θ.symm : B →+* A)) (galoisConjHom μ Θ h g) := ⟨ine_placeImage_galoisConjHom μ Θ h e.1, fun t n r u hr => by
  rw [galoisConjHom_apply, e.2 _ n _ (isUnif_symm_of_isUnif_placeImage μ u) (by rw [← map_pow, hr, symm_algebraMap_eq_algebraMap_symm μ Θ h]), map_mul, h, AlgEquiv.commutes, Θ.apply_symm_apply]⟩
theorem inertiaValue_of_placeImage {ε : ℕ → k} {V : Place k M} {O : ValuationSubring A} {g : B ≃ₐ[L] B}
    (e : CurveSurfaceGroup.NuO p ε (placeImage μ V) (O.comap (Θ.symm : B →+* A)) g) : CurveSurfaceGroup.NuO p ε V O (galoisConjHom μ.symm Θ.symm (symm_algebraMap_eq_algebraMap_symm μ Θ h) g) := by
  have n := nuO_placeImage_galoisConjHom μ.symm _ (symm_algebraMap_eq_algebraMap_symm μ Θ h) e
  rwa [placeImage_symm_placeImage, show (O.comap (Θ.symm : B →+* A)).comap (Θ.symm.symm : A →+* B) = O from by
    ext z
    change Θ.symm (Θ z) ∈ O ↔ _
    rw [RingEquiv.symm_apply_apply]] at n
theorem inG_galoisConjHom [Algebra.IsIntegral M A] {S : Finset (Place k M)} {S' : Finset (Place k L)} (hS : ∀ V, placeImage μ V ∈ S' → V ∈ S) {g : A ≃ₐ[M] A}
    (e : CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S g) : CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S' (galoisConjHom μ Θ h g) := fun N n o i d =>
  e (N.comap (galoisConjHom μ Θ h)) (n.comap _) (o.preimage (continuous_galoisConjHom μ Θ h))
    (by rwa [Subgroup.index_comap_of_surjective _ fun g => ⟨_, galoisConjHom_galoisConjHom_symm μ Θ h g⟩])
    fun V _ _ v x => d _ _ _ (fun c => v (hS V c)) (ine_placeImage_galoisConjHom μ Θ h x)
end
section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
theorem inG_inv_mul_of_nuO {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] {ε : ℕ → k} (hε : CurveSurfaceGroup.Eps p ε) {V : Place k M} {O : ValuationSubring Ω}
    {γ δ : Ω ≃ₐ[M] Ω} (a : CurveSurfaceGroup.NuO p ε V O γ) (b : CurveSurfaceGroup.NuO p ε V O δ) (S : Finset (Place k M)) : CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S (δ⁻¹ * γ) := by
  rintro N n o ⟨e, he⟩ -
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := M)
  have hpe : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have : N.FiniteIndex := ⟨he ▸ hpe.ne'⟩
  have := QuotientGroup.discreteTopology o
  obtain ⟨w, hw⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif V
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω w) hpe
  have := (CurveSurfaceGroup.inertia_image_finite_pGroup p k M Ω ε V hε).2.2 O γ δ w e 1 r _ (QuotientGroup.mk' N) a b.1 hw (dvd_of_eq he)
    ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) hr (by rw [pow_one]; exact b.2 w e r hw hr)
  rw [pow_one] at this
  exact QuotientGroup.eq.1 this
omit [CharZero k] [IsAlgClosed k] in
theorem trdeg_algebraicClosure_eq_one₂ : Algebra.trdeg k (AlgebraicClosure M) = 1 := by
  have : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) := IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial k))
  rw [← trdeg_add_eq k M, ← trdeg_add_eq k (RatFunc k), ← trdeg_add_eq k (Polynomial k), Polynomial.trdeg_of_isDomain,
    trdeg_eq_zero, trdeg_eq_zero, trdeg_eq_zero, add_zero, add_zero, add_zero]
end
theorem exists_algEquiv_apply_eq_of_trdeg_eq_one {k A B : Type} [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B] [IsAlgClosed A] [IsAlgClosed B]
    (a : Algebra.trdeg k A = 1) (b : Algebra.trdeg k B = 1) {s : A} {t : B} (hs : Transcendental k s) (ht : Transcendental k t) :
    ∃ Θ : A ≃ₐ[k] B, Θ s = t := by
  have i : AlgebraicIndependent k ![s] := algebraicIndependent_unique_type_iff.2 hs
  have j : AlgebraicIndependent k ![t] := algebraicIndependent_unique_type_iff.2 ht
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ (i.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [a]))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ (j.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [b]))
  let e := i.aevalEquiv.symm.trans j.aevalEquiv
  have h : ∀ f, IsAlgClosure.equivOfEquiv A B e.toRingEquiv (MvPolynomial.aeval ![s] f) = MvPolynomial.aeval ![t] f := fun f => by
    rw [← i.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← j.algebraMap_aevalEquiv]
    congr 1
    exact congrArg j.aevalEquiv (i.aevalEquiv.symm_apply_apply f)
  refine ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv A B e.toRingEquiv) fun c => ?_, ?_⟩
  · simpa using h (MvPolynomial.C c)
  · simpa using h (MvPolynomial.X 0)
theorem exists_ringEquiv_algebraicClosure_extending {k M B : Type} [Field k] [Field M] [Field B] [Algebra k M] [Algebra k B] [IsAlgClosed B]
    (a : Algebra.trdeg k (AlgebraicClosure M) = 1) (b : Algebra.trdeg k B = 1) {s : M} {t : B} (hs : Transcendental k s) (ht : Transcendental k t) :
    ∃ (L : IntermediateField k B) (μ : M ≃ₐ[k] L) (Θ : AlgebraicClosure M ≃+* B), (∀ z, Θ (algebraMap M _ z) = algebraMap L B (μ z)) ∧
      (μ s : B) = t ∧ Algebra.IsAlgebraic L B := by
  obtain ⟨Θ, hΘ⟩ := exists_algEquiv_apply_eq_of_trdeg_eq_one a b ((transcendental_algebraMap_iff (algebraMap M (AlgebraicClosure M)).injective).2 hs) ht
  let f : M →ₐ[k] B := (Θ : _ →ₐ[k] B).comp (IsScalarTower.toAlgHom k M (AlgebraicClosure M))
  let μ : M ≃ₐ[k] f.fieldRange := AlgEquiv.ofInjectiveField f
  have h : ∀ z, Θ.toRingEquiv (algebraMap M _ z) = algebraMap f.fieldRange B (μ z) := fun _ => rfl
  exact ⟨_, μ, Θ.toRingEquiv, h, hΘ, Algebra.IsAlgebraic.ringHom_of_comp_eq (μ : M →+* f.fieldRange) (Θ.toRingEquiv : AlgebraicClosure M →+* B)
    μ.injective Θ.surjective (RingHom.ext fun z => (h z).symm)⟩
theorem lb_M1 : ProPGrothendieck.SurfaceActionWeightCriterion.M1 := by
  intro p _ X D E J _ _ _ _ _ _ _ _ _ _ _ C ι pr y u g hy _ hC t₀ t h₀ ht
  classical
  obtain ⟨-, inj, hS, gr, -, -, -, -, -, -, nu⟩ := hC
  obtain ⟨L, μ, Θ, h, hΘ, al⟩ := exists_ringEquiv_algebraicClosure_extending (trdeg_algebraicClosure_eq_one₂ (k := Qb p) (M := C.M)) X.dim h₀ ht
  have h' := symm_algebraMap_eq_algebraMap_symm μ Θ h
  have bk : ∀ g, galoisConjHom μ.symm Θ.symm h' (galoisConjHom μ Θ h g) = g := galoisConjHom_galoisConjHom_symm μ.symm Θ.symm h'
  have ex : ∀ c, ∃ O γ, CurveSurfaceGroup.NuO p X.ζ (C.b c) O γ ∧ C.π γ = y c (.ofAdd u) := fun c => by
    obtain ⟨γ, w, ⟨O, hO⟩, pw, cj⟩ := nu c
    obtain ⟨d, hd⟩ := isConj_iff.1 cj
    obtain ⟨s, rfl⟩ := gr.2.1 d
    refine ⟨_, _, CurveSurfaceGroup.canonicalGenerator_conj_valuationSubringImage p hO s, ?_⟩
    rw [map_mul, map_mul, map_inv, hd]
    exact MarkedGraphOfGroups.padicPower_unique pw ⟨y c, hy c, rfl, rfl⟩
  choose O γ hO hγ using ex
  refine ⟨L, μ, Θ, C.π.comp (galoisConjHom μ.symm Θ.symm h'), fun c => placeImage μ (C.b c),
    fun c => (O c).comap (Θ.symm : X.Ω →+* AlgebraicClosure C.M), ⟨h, fun a b e => congrArg C.π (AlgEquiv.ext fun z => ?_)⟩, hΘ,
    fun c z => by rw [mem_placeImage_iff₂, μ.symm_apply_apply], fun a b e => inj ?_, ⟨C.S.image (placeImage μ), fun V => ?_, gr.1.comp (continuous_galoisConjHom _ _ h'),
      gr.2.1.comp fun g => ⟨_, bk g⟩, fun g => (gr.2.2 _).trans ⟨fun e => ?_, inG_galoisConjHom _ _ h' fun V v => ?_⟩⟩,
    fun c => ⟨comap_symm_comap_eq_placeImage μ _ h (hO c).1.1, fun δ e => ?_⟩⟩
  · rw [galoisConjHom_apply, RingEquiv.symm_symm, e, RingEquiv.symm_apply_apply]
  · rw [← placeImage_symm_placeImage μ (C.b a), ← placeImage_symm_placeImage μ (C.b b)]
    exact congrArg _ e
  · rw [Finset.mem_image]
    exact ⟨fun ⟨W, w, e⟩ => ((hS W).1 w).imp fun c e' => by rw [← e, ← e'], fun ⟨c, e⟩ => ⟨_, (hS _).2 ⟨c, rfl⟩, e⟩⟩
  · refine (congrArg (CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p _) (galoisConjHom_galoisConjHom_symm μ Θ h g)).mp (inG_galoisConjHom μ Θ h (fun V v => ?_) e)
    obtain ⟨W, w, e⟩ := Finset.mem_image.1 v
    rwa [← placeImage_symm_placeImage μ V, ← e, placeImage_symm_placeImage]
  · exact Finset.mem_image.2 ⟨_, v, placeImage_symm_placeImage μ.symm V⟩
  · have n := inertiaValue_of_placeImage μ Θ h e
    have := (gr.2.2 _).2 (inG_inv_mul_of_nuO X.ep (hO c) n C.S)
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.trans (hγ c)
end ProPGrothendieck.SurfaceActionWeightCriterion
