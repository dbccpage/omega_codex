import Gln.AnabelianGeometry.TeichmullerForms.Prym.Henselization
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.TopForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Immersion
open Transfer MvPolynomial TensorProduct

section Algebra
variable {k B C R K ι : Type} [Field k] [CommRing B] [CommRing C] [CommRing R] [Field K] [Algebra k C] [Algebra k R]
  [Algebra k K] {d : ℕ}

theorem derivation_mem {M : Type} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] {y : ι → R}
    (hy : (aeval (R := k) y).toRingHom.FormallyUnramified) (δ : Derivation k R M) (V : Submodule R M)
    (h : ∀ i, δ (y i) ∈ V) (r : R) : δ r ∈ V := by
  have hP (p : MvPolynomial ι k) : δ (aeval y p) ∈ V := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p i hp => simpa using add_mem (V.smul_mem (aeval y p) (h i)) (V.smul_mem (y i) hp)
  algebraize [(aeval (R := k) y).toRingHom]
  obtain ⟨ω, hω⟩ := (KaehlerDifferential.exact_mapBaseChange_map k (MvPolynomial ι k) R
    (KaehlerDifferential.D k R r)).1 (Subsingleton.elim _ _)
  rw [← δ.liftKaehlerDifferential_comp_D, ← hω]
  clear hω
  induction ω with
  | add a b ha hb => simpa using add_mem ha hb
  | tmul a ω =>
    rw [KaehlerDifferential.mapBaseChange_tmul, map_smul]
    refine V.smul_mem a ?_
    exact (Submodule.span_le (p := ((V.comap δ.liftKaehlerDifferential).restrictScalars (MvPolynomial ι k)).comap
      (KaehlerDifferential.map k k (MvPolynomial ι k) R))).2
      (Set.range_subset_iff.2 fun p => by simpa [RingHom.algebraMap_toAlgebra] using hP p)
      ((KaehlerDifferential.span_range_derivation k (MvPolynomial ι k)).ge (Submodule.mem_top (x := ω)))

theorem algebraicIndependent_of_etale [Nontrivial R] {y : ι → R} (hy : (aeval (R := k) y).toRingHom.Etale) :
    AlgebraicIndependent k y := by
  algebraize [(aeval (R := k) y).toRingHom]
  exact Henselization.injective_of_flat (MvPolynomial ι k) R

theorem exists_det_ne_zero {f : Fin d → ι → k} (h : LinearIndependent k f) :
    ∃ a : Fin d → ι, (Matrix.of fun i j => f i (a j)).det ≠ 0 := by
  obtain ⟨κ, a, -, hs, hl⟩ := exists_linearIndependent' k (flip f)
  rw [span_flip_eq_top_iff_linearIndependent.2 h] at hs
  let e := (Pi.basisFun k (Fin d)).indexEquiv (.mk hl hs.ge)
  exact ⟨a ∘ e, ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_cols_iff_isUnit.1 (hl.comp e e.injective))).ne_zero⟩

theorem isIntegrallyClosed_subalgebra_iff (R : Subalgebra k K) :
    IsIntegrallyClosed R ↔ ∀ f ∈ IntermediateField.adjoin k (R : Set K), IsIntegral R f → f ∈ R := by
  let j : FractionRing R →ₐ[R] K := IsFractionRing.liftAlgHom (g := Algebra.ofId R K) Subtype.val_injective
  have hj (a : R) : j (algebraMap R _ a) = a := j.commutes a
  simp only [isIntegrallyClosed_iff (FractionRing R), IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq]
  constructor
  · rintro h _ ⟨a, ha, b, hb, rfl⟩ hi
    have e : j (algebraMap R _ ⟨a, ha⟩ / algebraMap R _ ⟨b, hb⟩) = a / b := by rw [map_div₀, hj, hj]
    obtain ⟨c, hc⟩ := h ((isIntegral_algHom_iff j j.injective).1 (e ▸ hi))
    rw [← e, ← hc, hj]
    exact c.2
  · intro h x hx
    obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective R x
    exact ⟨⟨j x, h _ ⟨a, a.2, b, b.2, by rw [← e, map_div₀, hj, hj]⟩ (hx.map j)⟩, j.injective (hj _)⟩

theorem etale_of_coordinates [IsDomain C] [IsNoetherianRing C] [IsIntegrallyClosed C] [IsDomain R]
    [Algebra.FiniteType k R] (φ : C →ₐ[k] R) (hφ : Function.Injective φ) {y : ι → C}
    (hy : (aeval (R := k) fun i => φ (y i)).toRingHom.Etale) : φ.toRingHom.Etale := by
  rw [← comp_aeval] at hy
  have : φ.toRingHom.FormallyUnramified := .of_comp (f := (aeval (R := k) y).toRingHom) hy.formallyUnramified
  algebraize [φ.toRingHom]
  have := Algebra.FiniteType.of_restrictScalars_finiteType k C R
  have := (faithfulSMul_iff_algebraMap_injective C R).2 hφ
  exact etale_of_formallyUnramified C R

theorem isUnramifiedAt_of_comp [Algebra B C] [Algebra.FiniteType B C] {φ : C →+* R} (hφ : φ.Etale)
    (h : (φ.comp (algebraMap B C)).FormallyUnramified) {Q : Ideal R} [Q.IsPrime] {p : PrimeSpectrum C}
    (hp : p.1 = Q.comap φ) : Algebra.IsUnramifiedAt B p.1 := by
  algebraize [φ, φ.comp (algebraMap B C)]
  change p ∈ Algebra.unramifiedLocus B C
  rw [Algebra.unramifiedLocus_eq_compl_support, Set.mem_compl_iff,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  let j : p.1.ResidueField →ₐ[C] Q.ResidueField := Ideal.ResidueField.mapₐ p.1 Q (Algebra.ofId C R) hp
  algebraize [j.toRingHom]
  have := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale B C R).subsingleton
  have := (AlgebraTensorModule.cancelBaseChange C R R Q.ResidueField Ω[C⁄B]).symm.subsingleton
  have := (AlgebraTensorModule.cancelBaseChange C p.1.ResidueField p.1.ResidueField Q.ResidueField Ω[C⁄B]).subsingleton
  exact Module.FaithfullyFlat.lTensor_reflects_triviality p.1.ResidueField Q.ResidueField _

theorem smooth_and_span_eq_top [IsDomain C] [Algebra.FiniteType k C] {E : Set C}
    (h : ∀ p : Ideal C, p ≠ ⊤ → ∃ (R : Subalgebra k K) (φ : C →ₐ[k] R) (Q : Ideal R) (y : Fin d → E),
      Q.IsPrime ∧ p ≤ Q.comap φ ∧ φ.toRingHom.Etale ∧ (aeval (R := k) fun i => φ (y i)).toRingHom.Etale) :
    Algebra.Smooth k C ∧ Submodule.span C (KaehlerDifferential.D k C '' E) = ⊤ := by
  replace h (p : PrimeSpectrum C) : ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (φ : C →ₐ[k] R) (Q : Ideal R)
      (y : Fin d → E), Nontrivial R ∧ Q.IsPrime ∧ p.1 = Q.comap φ.toRingHom ∧ φ.toRingHom.Etale ∧
      (aeval (R := k) fun i => φ (y i)).toRingHom.Etale := by
    obtain ⟨R, φ, Q, y, hQ, hp, hφ, hy⟩ := h p.1 p.2.ne_top
    obtain ⟨Q', -, rfl⟩ := (RingHom.Etale.iff_flat_and_formallyUnramified.1 hφ).1.generalizingMap_comap
      ((PrimeSpectrum.le_iff_specializes p (.comap φ.toRingHom ⟨Q, hQ⟩)).1 hp)
    exact ⟨R, _, _, φ, Q'.1, y, inferInstance, Q'.2, rfl, hφ, hy⟩
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k C›
  refine ⟨⟨Algebra.smoothLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun p => ?_), this⟩, ?_⟩
  · obtain ⟨R, _, _, φ, Q, y, _, _, hp, hφ, hy⟩ := h p
    algebraize [(aeval (R := k) fun i => (y i).1).toRingHom]
    have := Algebra.FiniteType.of_restrictScalars_finiteType k (MvPolynomial (Fin d) k) C
    have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin d) k) C).2
      (AlgebraicIndependent.of_comp (x := fun i => (y i).1) φ (algebraicIndependent_of_etale hy))
    rw [← comp_aeval] at hy
    have := isUnramifiedAt_of_comp (B := MvPolynomial (Fin d) k) hφ hy.formallyUnramified hp
    have := Henselization.isEtaleAt_of_isUnramifiedAt (MvPolynomial (Fin d) k) p.1
    exact Algebra.FormallySmooth.comp k (MvPolynomial (Fin d) k) (Localization.AtPrime p.1)
  · have hE : (aeval (R := k) fun f : E => f.1).toRingHom.FormallyUnramified := by
      algebraize [(aeval (R := k) fun f : E => f.1).toRingHom]
      have := Algebra.FiniteType.of_restrictScalars_finiteType k (MvPolynomial E k) C
      refine Algebra.formallyUnramified_iff_forall.2 fun p => ?_
      obtain ⟨R, _, _, φ, Q, y, _, _, hp, hφ, hy⟩ := h p
      rw [show aeval (fun i => φ (y i)) = (φ.comp (aeval fun f : E => f.1)).comp (rename y) by ext; simp] at hy
      exact isUnramifiedAt_of_comp hφ (.of_comp (f := (rename (R := k) y).toRingHom) hy.formallyUnramified) hp
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le, Set.range_subset_iff]
    exact derivation_mem hE _ _ fun f => Submodule.subset_span ⟨f, f.2, rfl⟩

end Algebra

variable {A K : Type} [CommRing A] [Algebra Qbar A] [Field K] [Algebra Qbar K] [Algebra A K] [IsScalarTower Qbar A K]
  {d : ℕ} {w : Point K} {D : Derivation Qbar K K} {a b : K}

theorem isIntegrallyClosed_chart (X : IntermediateField Qbar K) (t : Set K) (s : K) : IsIntegrallyClosed (chart X t s) :=
  (isIntegrallyClosed_subalgebra_iff _).2 fun _ hf =>
    mem_chart_of_isIntegral (IntermediateField.adjoin_le_iff.2 (fun _ h => (mem_chart.1 h).1) hf)

variable (w D) in
def IsStationary (f : K) : Prop := f ∈ w.ring ∧ D f ∈ w.ring.nonunits

theorem mul_mem_nonunits (ha : a ∈ w.ring) (hb : b ∈ w.ring.nonunits) : a * b ∈ w.ring.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, map_mul]
  exact (mul_le_of_le_one_left' ((w.ring.valuation_le_one_iff a).2 ha)).trans_lt hb

theorem IsStationary.div (ha : IsStationary w D a) (hb : IsStationary w D b) (h : b⁻¹ ∈ w.ring) :
    IsStationary w D (a / b) := by
  refine ⟨div_eq_mul_inv a b ▸ mul_mem ha.1 h, ?_⟩
  rw [D.leibniz_div]
  exact mul_mem_nonunits (pow_mem h 2) (sub_mem (mul_mem_nonunits hb.1 ha.2) (mul_mem_nonunits ha.1 hb.2))

theorem isStationary_of_etale {R : Subalgebra A K} (hR : ∀ r ∈ R, r ∈ w.ring) {y : Fin d → R}
    (hy : (aeval (R := Qbar) y).toRingHom.Etale) (h : ∀ i, IsStationary w D (y i)) (ha : a ∈ R) : IsStationary w D a :=
  ⟨hR a ha, derivation_mem hy.formallyUnramified (D.compAlgebraMap R)
    ⟨w.ring.nonunits.toAddSubmonoid, fun r _ => mul_mem_nonunits (hR r r.2)⟩ (fun i => (h i).2) ⟨a, ha⟩⟩

variable {x : Fin d → A} (hx : (aeval (R := Qbar) x).toRingHom.Etale)
include hx

theorem etale_aeval (R : Subalgebra A K) [Algebra.Etale A R] :
    (aeval (R := Qbar) fun i => IsScalarTower.toAlgHom Qbar A R (x i)).toRingHom.Etale := by
  rw [← comp_aeval]
  exact RingHom.Etale.stableUnderComposition _ (algebraMap A R) hx (RingHom.etale_algebraMap.2 ‹_›)

theorem isStationary_of_mem_henselization (h : ∀ i, IsStationary w D (algebraMap A K (x i)))
    (ha : a ∈ henselization A w.ring) : IsStationary w D a :=
  let ⟨R, _, ha, hR⟩ := ha
  isStationary_of_etale hR (etale_aeval hx R) h ha

theorem derivation_mem_of_etale {R : Subalgebra A K} [Algebra.Etale A R] (h : ∀ i, D (algebraMap A K (x i)) ∈ R)
    (ha : a ∈ R) : D a ∈ R :=
  derivation_mem (etale_aeval hx R).formallyUnramified (D.compAlgebraMap R)
    ⟨R.toAddSubmonoid, fun r _ => R.mul_mem r.2⟩ h ⟨a, ha⟩

variable {C : Coordinates K d} (hC : ∀ i, algebraMap A K (x i) = C.x i)
include hC

theorem partial_mem {R : Subalgebra A K} [Algebra.Etale A R] (i : Fin d) (ha : a ∈ R) : C.D i a ∈ R :=
  derivation_mem_of_etale hx (fun j => by rw [hC, C.D_x]; split_ifs <;> simp) ha

theorem etale_of_jacobian [Algebra.FiniteType Qbar A] {R : Subalgebra A K} [Algebra.Etale A R] {y : Fin d → K}
    (hy : ∀ i, y i ∈ R) (h₀ : C.jacobian y ≠ 0) (h : (C.jacobian y)⁻¹ ∈ R) :
    (aeval (R := Qbar) fun i => (⟨y i, hy i⟩ : R)).toRingHom.Etale := by
  let J : Matrix (Fin d) (Fin d) R := .of fun i j => ⟨_, partial_mem hx hC i (hy j)⟩
  have hJ : J.det.1 = C.jacobian y := R.val.map_det J
  have hu : IsUnit J.det := .of_mul_eq_one ⟨_, h⟩ (Subtype.ext (by simp [hJ, h₀]))
  obtain ⟨C', rfl⟩ := C.exists_of_jacobian_ne_zero h₀
  have : Algebra.FiniteType Qbar R := .trans (S := A) inferInstance inferInstance
  refine C'.etale (A := R.restrictScalars Qbar) ((Subalgebra.fg_iff_finiteType _).2 this) hy fun i f hf =>
    derivation_mem_of_etale (R := R) hx (fun j => ?_) hf
  have e : (Matrix.of fun i j => C'.D i (C.x j)) = R.val.mapMatrix J⁻¹ :=
    left_inv_eq_right_inv (a := R.val.mapMatrix J)
      (Matrix.ext fun i j => (C.derivation_apply (C'.D i) (C'.x j)).symm.trans (C'.D_x i j))
      (by rw [← map_mul, J.mul_nonsing_inv hu, map_one])
  rw [hC, show C'.D i (C.x j) = J⁻¹ i j from congr($e i j)]
  exact (J⁻¹ i j).2

theorem exists_etale_coordinates [IsDomain A] [Algebra.Smooth Qbar A] [FaithfulSMul A K]
    (hA : ∀ a, algebraMap A K a ∈ w.ring) {E E₁ : Set K} (hE : E ⊆ henselization A w.ring) (hfin : E₁.Finite)
    (hE₁ : E₁ ⊆ E) (h : ∀ (D : Derivation Qbar K K) (c : Fin d → Qbar),
      (∀ i, D (algebraMap A K (x i)) = algebraMap Qbar K (c i)) → (∀ f ∈ E, IsStationary w D f) → c = 0) :
    ∃ R : Subalgebra A K, Algebra.Etale A R ∧ E₁ ⊆ R ∧ (∀ r ∈ R, r ∈ w.ring) ∧
      ∃ y : Fin d → R, (∀ i, (y i).1 ∈ E) ∧ (aeval (R := Qbar) y).toRingHom.Etale := by
  have := isIntegrallyClosed_of_smooth Qbar A
  have := Algebra.FiniteType.isNoetherianRing Qbar A
  obtain ⟨y, hy⟩ := exists_det_ne_zero (f := fun i (f : E) => w (C.D i f)) <| by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have e (f : K) : (∑ i, c i • C.D i) f = ∑ i, c i • C.D i f :=
      map_sum ((Pi.evalAddMonoidHom _ f).comp Derivation.coeFnAddMonoidHom) _ _
    refine congrFun (h (∑ i, c i • C.D i) c (fun i => ?_) fun f hf => ?_)
    · rw [e, hC]
      simp [C.D_x, Algebra.smul_def]
    · obtain ⟨R, _, hfR, hR⟩ := hE hf
      have hm (i) (_ : i ∈ Finset.univ) := w.smul_mem (c i) (hR _ (partial_mem hx hC i hfR))
      refine ⟨hR f hfR, ?_⟩
      rw [e, ← w.value_eq_zero_iff (sum_mem hm), w.value_sum _ hm]
      simpa using congrFun hc ⟨f, hf⟩
  have hyE : Set.range (fun i => (y i).1) ⊆ henselization A w.ring := Set.range_subset_iff.2 fun i => hE (y i).2
  obtain ⟨R₀, _, hy₀, hR₀⟩ := Henselization.exists_etale hA (Set.finite_range _) hyE
  let J : Matrix (Fin d) (Fin d) R₀ := .of fun i j => ⟨C.D i (y j), partial_mem hx hC i (hy₀ ⟨j, rfl⟩)⟩
  have hJ : J.det.1 = C.jacobian fun i => y i := R₀.val.map_det J
  let χ : R₀ →+* Qbar := (w.eval (R₀.restrictScalars Qbar) hR₀).toRingHom
  have hw : w J.det.1 ≠ 0 := (χ.map_det J).trans_ne hy
  obtain ⟨R, _, hsub, hR⟩ := Henselization.exists_etale hA ((hfin.union (Set.finite_range _)).insert _)
    (Set.insert_subset (div_mem_henselization hR₀ R₀.one_mem J.det.2 (w.inv_mem hw))
      (Set.union_subset (hE₁.trans hE) hyE))
  rw [one_div, hJ, Set.insert_subset_iff, Set.union_subset_iff, Set.range_subset_iff] at hsub
  exact ⟨R, ‹_›, hsub.2.1, hR, fun i => ⟨y i, hsub.2.2 i⟩, fun i => (y i).2,
    etale_of_jacobian hx hC hsub.2.2 (hJ ▸ w.ne_zero_of_value_ne_zero hw) hsub.1⟩

end MainClauses.AnabelianReciprocity.Forms.Prym.Immersion
