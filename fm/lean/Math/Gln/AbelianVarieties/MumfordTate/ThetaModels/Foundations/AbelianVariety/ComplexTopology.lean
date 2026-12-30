import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.Filter.FilterProduct
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.Arithmetic
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.Point

namespace Abc.AbelianVariety.Complex

variable {F R : Type} [Field F] [CommRing R] [Algebra F R] [Algebra F ℂ]

noncomputable scoped instance instTopologicalSpaceAlgHomComplex : TopologicalSpace (R →ₐ[F] ℂ) :=
  .induced (fun (w : R →ₐ[F] ℂ) (a : R) => w a) inferInstance

theorem isEmbedding_coe_algHom : Topology.IsEmbedding fun (w : R →ₐ[F] ℂ) (a : R) => w a :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

theorem continuous_algHom_apply (a : R) : Continuous fun w : R →ₐ[F] ℂ => w a :=
  (continuous_apply a).comp isEmbedding_coe_algHom.continuous

theorem tendsto_algHom_iff {α : Type} {l : Filter α} {w : α → R →ₐ[F] ℂ} {o : R →ₐ[F] ℂ} :
    Filter.Tendsto w l (nhds o) ↔ ∀ a, Filter.Tendsto (fun t => w t a) l (nhds (o a)) :=
  isEmbedding_coe_algHom.tendsto_nhds_iff.trans tendsto_pi_nhds

end Abc.AbelianVariety.Complex

namespace Abc.AbelianVariety.Complex

open CategoryTheory AlgebraicGeometry MonObj Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev specOver : Over (Spec (.of F)) := Over.mk (Affine.specOfHom (algebraMap F R))

noncomputable def specOverMap (φ : R →ₐ[F] S) : specOver F S ⟶ specOver F R :=
  Over.homMk (Affine.specOfHom φ.toRingHom) ((Affine.specOfHom_comp _ _).symm.trans
    (congrArg Affine.specOfHom φ.comp_algebraMap))

theorem specOverMap_comp (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) :
    specOverMap (ψ.comp φ) = specOverMap ψ ≫ specOverMap φ :=
  Over.OverMorphism.ext (Affine.specOfHom_comp φ.toRingHom ψ.toRingHom)

noncomputable abbrev underlying (h : specOver F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem exists_algHom_of_underlying_eq (θ : specOver F R ⟶ X) {P : specOver F S ⟶ X} {z : R →+* S}
    (h : underlying P = Affine.specOfHom z ≫ underlying θ) :
    ∃ w : R →ₐ[F] S, P = specOverMap w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : underlying θ ≫ X.hom = Affine.specOfHom (algebraMap F R) := Over.w θ
  have h1 : Affine.specOfHom (z.comp (algebraMap F R)) = Affine.specOfHom (algebraMap F S) := by
    rw [Affine.specOfHom_comp, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (Affine.specOfHom_injective h1)⟩, Over.OverMorphism.ext h, fun _ =>
    rfl⟩

theorem exists_affine_chart_at_point {Ω : Type} [Field Ω] [Algebra F Ω] (P : specOver F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : specOver F R ⟶ X) (_ : IsOpenImmersion
      (underlying θ))
      (w : R →ₐ[F] Ω), P = specOverMap w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := underlying P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := Affine.exists_eq_specOfHom (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := Affine.exists_specOfHom_of_closedPoint_mem (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := exists_algHom_of_underlying_eq (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem exists_fraction_near_point (θ : specOver F R ⟶ X) [IsOpenImmersion (underlying θ)]
    (h : specOver F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : Affine.specOfHom z₀ ≫ underlying h = Affine.specOfHom w₀ ≫
      underlying θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, specOverMap z ≫ h = specOverMap w ≫ θ ∧ ∀ a,
        w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ :=
    Affine.exists_basicOpen_subset ((underlying θ).isOpenEmbedding.isOpen_range.preimage
    (underlying h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := Affine.exists_fraction_of_basicOpen (underlying θ) (underlying h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [Affine.eq_of_specOfHom_comp_openImmersion _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, h6, h7⟩ := exists_algHom_of_underlying_eq θ (P := specOverMap z ≫ h) h4
    exact ⟨u, h6, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (specOver F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : specOver F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => specOverMap w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem continuous_specOverMap_comp (h : specOver F R ⟶ X) :
    Continuous fun w : R →ₐ[F] ℂ => specOverMap w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem continuous_of_affine {Z : Type} [TopologicalSpace Z] {c : (specOver F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : specOver F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (specOverMap w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem continuous_complexPoints_map (φ : X ⟶ Y) : Continuous fun P : specOver F ℂ ⟶ X => P ≫ φ :=
  continuous_of_affine fun _ _ _ h => by
    simpa only [Category.assoc] using continuous_specOverMap_comp (h ≫ φ)

theorem isOpenEmbedding_complexPoints (θ : specOver F R ⟶ X) [IsOpenImmersion (underlying θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => specOverMap w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => specOverMap w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (Affine.eq_of_specOfHom_comp_openImmersion (underlying θ)
      (congrArg underlying e))
  refine .of_continuous_injective_isOpenMap (continuous_specOverMap_comp θ) inj fun V hV S _ _ h =>
    ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := exists_fraction_near_point θ h (congrArg underlying e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (continuous_algHom_apply f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := tendsto_algHom_iff.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((continuous_algHom_apply (g a)).tendsto z₀).div
      (((continuous_algHom_apply f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z h6 h7
  exact ⟨W z, h7, (h2 z h6).symm⟩

theorem mul_specOverMap_comp [MonObj X] (θ : specOver F R ⟶ X) (κ : specOver F S ⟶ X)
    (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (specOverMap u ≫ θ) * (specOverMap w ≫ κ) =
      specOverMap (productMap u w) ≫ ((specOverMap includeLeft ≫ θ) *
        (specOverMap includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← specOverMap_comp, ← specOverMap_comp,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem continuous_productMap :
    Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  isEmbedding_coe_algHom.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b =>
      exact ((continuous_algHom_apply a).comp continuous_fst).mul
        ((continuous_algHom_apply b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (specOver F ℂ ⟶ X) where
  continuous_inv := continuous_complexPoints_map _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := exists_affine_chart_at_point P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := exists_affine_chart_at_point Q
    refine (((isOpenEmbedding_complexPoints θ).prodMap
      (isOpenEmbedding_complexPoints κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((continuous_specOverMap_comp _).comp continuous_productMap).congr fun x =>
      (mul_specOverMap_comp θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

noncomputable def toGerm : (α → ℂ) →+* (Germ (𝒰 : Filter α) ℂ) := Germ.coeRingHom _

noncomputable def boundedGerms : ValuationSubring (Germ (𝒰 : Filter α) ℂ) where
  carrier := {x | ∃ a C, x = toGerm 𝒰 a ∧ ∀ᶠ j in 𝒰, ‖a j‖ ≤ C}
  mul_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a * b, C * D, by simp, (h.and k).mono fun j h => norm_mul_le_of_le h.1 h.2⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a + b, C + D, by simp, (h.and k).mono fun j h => norm_add_le_of_le h.1 h.2⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, C, rfl, h⟩
    exact ⟨-a, C, by simp, by simpa using h⟩
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ : ∃ a, toGerm 𝒰 a = x := Quotient.mk''_surjective x
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun j => le_total ‖a j‖ 1)).imp
      (fun h => ⟨a, 1, rfl, h⟩) fun h => ⟨a⁻¹, 1, rfl, h.mono fun j h => by
        simpa using inv_le_one_of_one_le₀ h⟩

theorem exists_tendsto_of_ultrafilter_bounded (W : α → R →ₐ[F] ℂ) (h : ∀ a, ∃ C, ∀ᶠ t in 𝒰,
    ‖W t a‖ ≤ C) :
    ∃ o, Tendsto W 𝒰 (𝓝 o) := by
  have : ∀ a, ∃ c, Tendsto (fun t => W t a) 𝒰 (𝓝 c) := fun a => by
    obtain ⟨C, hC⟩ := h a
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
      (𝒰.map fun t => W t a) (le_principal_iff.2 (hC.mono fun _ => mem_closedBall_zero_iff.2))
    exact ⟨c, hc⟩
  choose o ho using this
  exact ⟨{ toFun := o
           map_one' := tendsto_nhds_unique (ho 1) (by simp)
           map_mul' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).mul (ho b))
           map_zero' := tendsto_nhds_unique (ho 0) (by simp)
           map_add' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).add (ho b))
           commutes' := fun c => tendsto_nhds_unique (ho _) (by simp) }, tendsto_algHom_iff.2 ho⟩

end

theorem compactSpace_complexPoints [IsProper X.hom] : CompactSpace (specOver F ℂ ⟶ X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨J, _, C, hC⟩ := Affine.exists_finite_chart_cover X.hom
  let θ : ∀ j, specOver F (C j).R ⟶ X := fun j => Over.homMk (C j).«ι» (C j).comp
  have im : ∀ j, IsOpenImmersion (underlying (θ j)) := fun j => (C j).imm
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰)
    (P := fun j P => ∃ w, P = specOverMap w ≫ θ j)).1 (.of_forall fun P => by
      obtain ⟨j, hj⟩ := hC (underlying P (IsLocalRing.closedPoint ℂ))
      obtain ⟨z, hz⟩ := Affine.exists_specOfHom_of_closedPoint_mem _ _ hj
      exact ⟨j, (exists_algHom_of_underlying_eq (θ j) hz).imp fun _ h => h.1⟩)
  obtain ⟨-, w₀, -⟩ := hj.exists
  have := Nonempty.intro w₀
  choose! W hW using fun (P : specOver F ℂ ⟶ X) (h : ∃ w, P = specOverMap w ≫ θ j) => h
  let z := (toGerm 𝒰).comp (RingHom.pi fun P => (W P).toRingHom)
  have hz : ∀ a, z a = toGerm 𝒰 fun P => W P a := fun _ => rfl
  obtain ⟨Q, hQ⟩ :=
    Affine.exists_lift_valuationSubring X.hom (boundedGerms 𝒰)
    ((z.comp (algebraMap F _)).codRestrict _ fun c =>
    ⟨_, ‖algebraMap F ℂ c‖, hz _, by simp⟩) (Affine.specOfHom z ≫ (C j).«ι») (by
      rw [Category.assoc, (C j).comp, ← Affine.specOfHom_comp]; rfl)
  obtain ⟨k, hk⟩ := hC (Q (IsLocalRing.closedPoint (boundedGerms 𝒰)))
  obtain ⟨u, rfl⟩ := Affine.exists_specOfHom_of_closedPoint_mem _ _ hk
  rw [← Category.assoc, ← Affine.specOfHom_comp] at hQ
  obtain ⟨f, g, n, h0, h1, h2⟩ := exists_fraction_near_point (θ k) (θ j) hQ
  have h3 : ∀ᶠ P in 𝒰, W P f ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 (Germ.coe_eq.2 h)
  obtain ⟨P₀, p0⟩ := h3.exists
  have := (h2 _ p0).nonempty
  choose! V v1 v2 using h2
  obtain ⟨o, ho⟩ := exists_tendsto_of_ultrafilter_bounded 𝒰 (fun P => V (W P)) fun a => by
    obtain ⟨b, D, e, hb⟩ := (u a).2
    have h4 : toGerm 𝒰 b * z f ^ n a = z (g a) := e ▸ h1 a
    rw [hz, hz, ← map_pow, ← map_mul] at h4
    refine ⟨D, ?_⟩
    filter_upwards [h3, hb, Germ.coe_eq.1 h4] with P p1 p2 p3
    rwa [v2 _ p1, ← p3, Pi.mul_apply, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ p1)]
  refine ⟨_, trivial, (((continuous_specOverMap_comp (θ k)).tendsto o).comp ho).congr'
    (f₂ := id) ?_⟩
  filter_upwards [hj, h3] with P p1 p2
  exact ((hW P p1).trans (v1 _ p2)).symm

end Abc.AbelianVariety.Complex

namespace Abc.AbelianVariety.Complex

open Polynomial Filter Topology
variable {F S : Type} [Field F] [CommRing S] [Algebra F S] [Algebra F ℂ] {n : ℕ}

noncomputable def evalPair (q : (MvPolynomial (Fin n) F)[X]) (z : (Fin n → ℂ) × ℂ) : ℂ :=
  q.eval₂ (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ) z.2

theorem analyticAt_evalPair (q : (MvPolynomial (Fin n) F)[X]) (z : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℂ (evalPair q) z := by
  unfold evalPair
  simp only [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (AnalyticAt.aeval_mvPolynomial (fun l =>
    ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)).analyticAt z)
    _).mul (analyticAt_snd.pow i)

theorem continuous_evalPair (q : (MvPolynomial (Fin n) F)[X]) : Continuous (evalPair q) :=
  continuous_iff_continuousAt.2 fun z => (analyticAt_evalPair q z).continuousAt

theorem exists_implicit_homeomorph (q : (MvPolynomial (Fin n) F)[X]) {z : (Fin n → ℂ) × ℂ}
    (h : evalPair (derivative q) z ≠ 0) :
      ∃ φ : OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ),
      z ∈ φ.source ∧ (∀ y, φ y = (y.1, evalPair q y)) ∧ AnalyticAt ℂ φ.symm (φ z) := by
  have h1 := (analyticAt_evalPair q z).differentiableAt.hasFDerivAt
  have h2 : fderiv ℂ (evalPair q) z (0, 1) = evalPair (derivative q) z := by
    refine (h1.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).unique
      ?_
    simpa only [evalPair, eval_map, derivative_map, Function.comp_def, id] using
      (q.map (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ)).hasDerivAt z.2
  let L := (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).prod (fderiv ℂ (evalPair q) z)
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun ⟨a, b⟩ e => by
    obtain ⟨rfl, e2⟩ : a = 0 ∧ fderiv ℂ (evalPair q) z (a, b) = 0 := Prod.mk.inj e
    rw [show ((0 : Fin n → ℂ), b) = b • (0, 1) by simp, map_smul, h2] at e2
    simpa [h] using e2
  have h3 : ContDiffAt ℂ ⊤ (fun y => (y.1, evalPair q y)) z :=
    (analyticAt_fst.prod (analyticAt_evalPair q z)).contDiffAt
  have h4 : HasFDerivAt (fun y => (y.1, evalPair q y))
      ((LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv : _ →L[ℂ] _) z :=
    hasFDerivAt_fst.prodMk h1
  exact ⟨h3.toOpenPartialHomeomorph _ h4 (by simp), h3.mem_toOpenPartialHomeomorph_source h4 _,
    fun _ => rfl, (h3.to_localInverse h4 (by simp)).analyticAt⟩

variable [Algebra (MvPolynomial (Fin n) F) S] [IsScalarTower F (MvPolynomial (Fin n) F) S]

theorem exists_chart_of_standardEtale [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]
    (o : S →ₐ[F] ℂ) :
    ∃ (t : Fin n → S) (e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ)), o ∈ e.source ∧
      (∀ w l, e w l = w (t l) - o (t l)) ∧ (∀ a, AnalyticAt ℂ (fun x => e.symm x a) 0) ∧
      (IsDomain S → ∀ a, (∀ᶠ w in 𝓝 o, w a = 0) → a = 0) := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
  let t : Fin n → S := fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)
  let c : (S →ₐ[F] ℂ) → (Fin n → ℂ) × ℂ := fun w => (fun l => w (t l), w P.x)
  have cc : Continuous c :=
    (continuous_pi fun l => continuous_algHom_apply _).prodMk (continuous_algHom_apply _)
  have h0 : ∀ w : S →ₐ[F] ℂ, w.comp (IsScalarTower.toAlgHom F _ S) = MvPolynomial.aeval (c w).1 :=
    fun w => MvPolynomial.algHom_ext fun l => by simp [c, t]
  have h1 : ∀ (w : S →ₐ[F] ℂ) (q : (MvPolynomial (Fin n) F)[X]),
      w (aeval P.x q) = evalPair q (c w) := fun w q => by
    rw [evalPair, ← h0]
    exact hom_eval₂ q _ (w : S →+* ℂ) P.x
  have hf : ∀ w, evalPair P.f (c w) = 0 := fun w => by rw [← h1, P.hasMap.1, map_zero]
  have hg : ∀ w, evalPair P.g (c w) ≠ 0 := fun w => h1 w _ ▸ (P.hasMap.2.map w).ne_zero
  choose p k hp using P.exists_mul_aeval_x_g_pow_eq_aeval_x
  have h2 : ∀ (w : S →ₐ[F] ℂ) a, w a = evalPair (p a) (c w) / evalPair P.g (c w) ^ k a :=
    fun w a => by
    rw [eq_div_iff (pow_ne_zero _ (hg w)), ← h1, ← h1, ← hp, map_mul, map_pow]
  have h3 : ∀ z, evalPair P.f z = 0 → evalPair P.g z ≠ 0 → ∃ w, c w = z := fun z a b => by
    let _ := (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ).toAlgebra
    have : IsScalarTower F (MvPolynomial (Fin n) F) ℂ :=
      .of_algebraMap_eq fun a => ((MvPolynomial.aeval z.1).commutes a).symm
    let u := (P.lift z.2 ⟨a, b.isUnit⟩).comp P.equivRing.toAlgHom
    exact ⟨u.restrictScalars F, Prod.ext (funext fun l => (u.commutes _).trans
      (MvPolynomial.aeval_X _ _)) 
        ((congrArg (P.lift z.2 ⟨a, b.isUnit⟩) P.equivRing_x).trans (P.lift_X _ _))⟩
  have := Nonempty.intro o
  choose! m hm using h3
  obtain ⟨φ₀, f1, f2, f3⟩ := exists_implicit_homeomorph P.f (z := c o)
    (h1 o _ ▸ (P.hasMap.isUnit_derivative_f.map o).ne_zero)
  obtain ⟨φ, f1, f2, f3, f4⟩ : ∃ φ : OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ),
      c o ∈ φ.source ∧ (∀ y, φ y = (y.1, evalPair P.f y)) ∧ AnalyticAt ℂ φ.symm (φ (c o)) ∧
      ∀ y ∈ φ.source, evalPair P.g y ≠ 0 :=
    ⟨φ₀.restrOpen _ (isOpen_ne_fun (continuous_evalPair P.g) continuous_const), ⟨f1, hg o⟩, f2, f3,
      fun _ h => h.2⟩
  let j : (Fin n → ℂ) → (Fin n → ℂ) × ℂ := fun x => (x + (c o).1, 0)
  have aj : ∀ x, AnalyticAt ℂ j x :=
    fun x => (analyticAt_id.add analyticAt_const).prod analyticAt_const
  have cj : Continuous j := by fun_prop
  have h4 : ∀ w, j ((c w).1 - (c o).1) = φ (c w) := fun w => by simp [j, f2, hf]
  have h5 : ∀ x, j x ∈ φ.target → c (m (φ.symm (j x))) = φ.symm (j x) := fun x hx =>
    hm _ (congrArg Prod.snd ((f2 _).symm.trans (φ.right_inv hx))) (f4 _ (φ.map_target hx))
  let e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ) :=
    { toFun w := (c w).1 - (c o).1
      invFun x := m (φ.symm (j x))
      source := c ⁻¹' φ.source
      target := j ⁻¹' φ.target
      map_source' w hw := by rw [Set.mem_preimage, h4]; exact φ.map_source hw
      map_target' x hx := by rw [Set.mem_preimage, h5 x hx]; exact φ.map_target hx
      left_inv' w hw := AlgHom.ext fun a => by rw [h4, φ.left_inv hw, h2, hm _ (hf w) (hg w), ← h2]
      right_inv' x hx := by
        rw [h5 x hx, sub_eq_iff_eq_add]
        exact congrArg Prod.fst ((f2 _).symm.trans (φ.right_inv hx))
      open_source := φ.open_source.preimage cc
      open_target := φ.open_target.preimage cj
      continuousOn_toFun := (cc.fst.sub continuous_const).continuousOn
      continuousOn_invFun :=
        isEmbedding_coe_algHom.continuousOn_iff.2 (continuousOn_pi.2 fun a => by
        have h6 := φ.continuousOn_symm.comp cj.continuousOn (Set.mapsTo_preimage _ _)
        exact (((continuous_evalPair (p a)).comp_continuousOn h6).div
          (((continuous_evalPair P.g).comp_continuousOn h6).pow (k a))
          fun x hx => pow_ne_zero _ (f4 _ (φ.map_target hx))).congr fun x hx =>
            (h2 _ a).trans (by rw [h5 x hx]; rfl)) }
  have e0 : e o = 0 := sub_self _
  have e1 : ∀ᶠ x in 𝓝 0, x ∈ e.target := e.open_target.mem_nhds (e0 ▸ e.map_source f1)
  refine ⟨t, e, f1, fun _ _ => rfl, fun a => ?_, fun _ a ha => ?_⟩
  · have h6 := f3.comp_of_eq (aj 0) (by rw [← h4, sub_self])
    exact (((analyticAt_evalPair (p a) _).comp h6).div (((analyticAt_evalPair P.g _).comp h6).pow
      (k a))
      (pow_ne_zero _ (f4 _ (φ.map_target e1.self_of_nhds)))).congr (e1.mono fun x hx =>
        ((h2 _ a).trans (by rw [show c (e.symm x) = _ from h5 x hx]; rfl)).symm)
  · by_contra a0
    have hi : IsIntegral (MvPolynomial (Fin n) F) (aeval P.x (p a)) :=
      adjoin_le_integralClosure ⟨P.f, P.monic_f, P.hasMap.1⟩ (aeval_mem_adjoin_singleton _ _)
    obtain ⟨r, r0, b, hb⟩ := hi.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero
      (hp a ▸ mul_ne_zero a0 (P.hasMap.2.pow _).ne_zero))
    have h6 : evalPair (C r) ∘ j = 0 := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0)
      (fun x _ => (analyticAt_evalPair _ _).comp (aj x)) analyticOnNhd_const (by
        filter_upwards [e1, (e0 ▸ e.tendsto_symm f1).eventually ha] with x x1 x2
        have := h1 (e.symm x) (C r)
        rw [aeval_C, hb, ← hp, map_mul, map_mul, x2, zero_mul, zero_mul, evalPair, eval₂_C,
          sub_eq_iff_eq_add.1 (e.right_inv x1)] at this
        simpa [evalPair] using this.symm)
    refine r0 (MvPolynomial.map_injective _ (algebraMap F ℂ).injective
      (MvPolynomial.funext fun x => ?_))
    simpa [evalPair, j, MvPolynomial.aeval_def] using congrFun h6 (x - (c o).1)

end Abc.AbelianVariety.Complex

namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry MonObj

structure IsAnalyticChart {G : Type} [CommGroup G] [TopologicalSpace G] {g : ℕ}
    (e : OpenPartialHomeomorph G (Fin g → ℂ)) : Prop where
  mem : 1 ∈ e.source
  zero : e 1 = 0
  law : AnalyticAt ℂ (fun x : (Fin g → ℂ) × (Fin g → ℂ) => e (e.symm x.1 * e.symm x.2)) 0

end Abc.AbelianVariety

namespace Abc.AbelianVariety.Complex

open CategoryTheory AlgebraicGeometry Filter Topology Limits

theorem range_pow_mem_nhds_one {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    {g : ℕ}
    {e : OpenPartialHomeomorph G (Fin g → ℂ)} (h : IsAnalyticChart e) {N : ℕ} (hN : N ≠ 0) :
    Set.range (fun x : G => x ^ N) ∈ 𝓝 1 := by
  have s0 : e.symm 0 = 1 := by rw [← h.zero, e.left_inv h.mem]
  have e1 : ∀ᶠ x in 𝓝 0, e (e.symm x) = x := h.zero ▸ e.eventually_right_inverse' h.mem
  have e2 : ∀ n : ℕ, ∀ᶠ x in 𝓝 0, e.symm (e (e.symm x ^ n)) = e.symm x ^ n := fun n => by
    have := ((h.zero ▸ e.tendsto_symm h.mem).pow n)
    rw [one_pow] at this
    exact this.eventually (e.eventually_left_inverse h.mem)
  obtain ⟨L, h1⟩ : ∃ L : _ →L[ℂ] _, HasStrictFDerivAt _ L _ := ⟨_, h.law.hasStrictFDerivAt⟩
  have l1 := (HasFDerivAt.comp (f := fun x => (x, 0)) (0 : Fin g → ℂ) h1.hasFDerivAt
    (hasFDerivAt_prodMk_left 0 0)).unique
    ((hasFDerivAt_id 0).congr_of_eventuallyEq (e1.mono fun x hx => by simpa [s0] using hx))
  have l2 := (h1.hasFDerivAt.comp (0 : Fin g → ℂ) (hasFDerivAt_prodMk_right 0 0)).unique
    ((hasFDerivAt_id 0).congr_of_eventuallyEq (e1.mono fun x hx => by simpa [s0] using hx))
  have l3 : ∀ a b, L (a, b) = a + b := fun a b => by
    rw [show (a, b) = (a, 0) + (0, b) by simp, map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun l1 a) (DFunLike.congr_fun l2 b)
  have h2 : ∀ n : ℕ, HasStrictFDerivAt (fun x => e (e.symm x ^ n))
      ((n : ℂ) • ContinuousLinearMap.id ℂ (Fin g → ℂ)) 0 := fun n => by
    induction n with
    | zero => 
      simp only [pow_zero, Nat.cast_zero, zero_smul]
      exact hasStrictFDerivAt_const _ _
    | succ n ih =>
      have h3 : (0 : (Fin g → ℂ) × (Fin g → ℂ)) = (e (e.symm 0 ^ n), id 0) := by
        rw [s0, one_pow, h.zero]; rfl
      rw [h3] at h1
      refine ((HasStrictFDerivAt.comp (f := fun x => (e (e.symm x ^ n), id x)) 0 h1
        (ih.prodMk (hasStrictFDerivAt_id 0))).congr_of_eventuallyEq
        ((e2 n).mono fun x hx => by simp only [hx, id, pow_succ])).congr_fderiv ?_
      ext1 a
      simp [l3, add_smul]
  have h4 := (h2 N).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun a =>
    ⟨(N : ℂ)⁻¹ • a, by simp [smul_smul, hN]⟩)
  simp only [s0, one_pow] at h4
  rw [← e.symm_map_nhds_eq h.mem, ← h4, map_map]
  exact (e2 N).mono fun x hx => ⟨_, hx.symm⟩

theorem exists_complexPoint_lift {X Y : Scheme.{0}} (φ : X ⟶ Y) [LocallyOfFiniteType φ]
    [Surjective φ]
    (P : Spec (.of ℂ) ⟶ Y) : ∃ Q : Spec (.of ℂ) ⟶ X, Q ≫ φ = P := by
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd φ P)
  obtain ⟨y, -⟩ := (pullback.snd φ P).surjective (IsLocalRing.closedPoint ℂ)
  obtain ⟨x, -, hx : IsClosed {x}⟩ :=
    nonempty_inter_closedPoints ⟨y, Set.mem_univ y⟩ isOpen_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint (pullback.snd φ P) x hx ≫ pullback.fst φ P, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]⟩

end Abc.AbelianVariety.Complex
