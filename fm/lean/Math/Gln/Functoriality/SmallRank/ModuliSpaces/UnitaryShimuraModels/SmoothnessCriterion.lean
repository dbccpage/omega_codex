import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Etale.NormalLocalization
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.ResidueFieldTranscendenceDegree
section
open IsLocalRing
open scoped TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.SmoothnessCriterion

theorem etaleAt (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (S : Type) [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (q : Ideal S) [q.IsPrime] [Algebra.IsUnramifiedAt R q]
    (p : Ideal (Localization.AtPrime q)) [p.IsPrime] (hp : p.under R = ⊥) : Algebra.IsEtaleAt R q := by
  classical
  obtain ⟨f, hfq, P, φ, hφ⟩ := Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := R) q
  set Sf := Localization.Away f
  set E := P.Ring
  have hdisj : Disjoint ((Submonoid.powers f : Submonoid S) : Set S) (q : Set S) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hfq
  set qf : Ideal Sf := q.map (algebraMap S Sf) with hqf
  haveI hqfp : qf.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) Sf q ‹_› hdisj
  have hunder : qf.under S = q := IsLocalization.under_map_of_isPrime_disjoint (.powers f) Sf ‹_› hdisj
  set 𝔔 : Ideal E := qf.comap φ.toRingHom with h𝔔
  haveI h𝔔p : 𝔔.IsPrime := Ideal.IsPrime.comap _
  set ψ : Localization.AtPrime 𝔔 →+* Localization.AtPrime qf :=
    Localization.localRingHom 𝔔 qf φ.toRingHom rfl with hψ
  have hψsurj : Function.Surjective ψ := by
    intro z
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective qf.primeCompl z
    obtain ⟨a, rfl⟩ := hφ x
    obtain ⟨b, hb⟩ := hφ s
    have hb' : b ∈ 𝔔.primeCompl := by
      change b ∉ 𝔔
      rw [h𝔔, Ideal.mem_comap]
      change φ b ∉ qf
      rw [hb]; exact s.2
    refine ⟨IsLocalization.mk' _ a ⟨b, hb'⟩, ?_⟩
    rw [hψ, Localization.localRingHom_mk']
    congr 1
    exact Subtype.ext hb
  haveI : IsDomain (Localization.AtPrime 𝔔) :=
    (Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime R E 𝔔
      (Localization.AtPrime 𝔔)).1
  have hψalg : ∀ r : R, ψ (algebraMap R _ r) = algebraMap R _ r := by
    intro r
    rw [IsScalarTower.algebraMap_apply R E (Localization.AtPrime 𝔔), hψ,
      Localization.localRingHom_to_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hloc : IsLocalization.AtPrime (Localization.AtPrime qf) (qf.comap (algebraMap S Sf)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (.powers f) _ qf
  have hcomap : qf.comap (algebraMap S Sf) = q := hunder
  have hM : q.primeCompl = (qf.comap (algebraMap S Sf)).primeCompl := by
    ext x
    change x ∉ q ↔ x ∉ qf.comap (algebraMap S Sf)
    rw [hcomap]
  haveI : IsLocalization q.primeCompl (Localization.AtPrime qf) := by rw [hM]; exact hloc
  let eT : Localization.AtPrime qf ≃ₐ[S] Localization.AtPrime q :=
    IsLocalization.algEquiv q.primeCompl (Localization.AtPrime qf) (Localization.AtPrime q)
  let ψ' : Localization.AtPrime 𝔔 →ₐ[R] Localization.AtPrime q :=
    (eT.restrictScalars R).toAlgHom.comp { ψ with commutes' := hψalg }
  have hs : Function.Surjective ψ' := eT.surjective.comp hψsurj
  haveI : Algebra.FormallyEtale R (Localization.AtPrime 𝔔) := inferInstance
  have h1 : (p.comap ψ').under R = ⊥ := by
    rw [← hp]; ext r
    simp [Ideal.under_def, Ideal.mem_comap]
  have h2 : (⊥ : Ideal (Localization.AtPrime 𝔔)) = p.comap ψ' :=
    Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) _ _ bot_le (by
      rw [h1, eq_bot_iff, ← h1]; exact Ideal.comap_mono bot_le)
  have hi : Function.Injective ψ' := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ p.comap ψ' := by rw [Ideal.mem_comap, ha]; exact p.zero_mem
    rwa [← h2] at this
  exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofBijective ψ' ⟨hi, hs⟩)

theorem inj_of_trdeg (O K L : Type) [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    [Field L] [Algebra K L] [Algebra O L] [IsScalarTower O K L] (n : ℕ)
    [Algebra (MvPolynomial (Fin n) O) L] [IsScalarTower O (MvPolynomial (Fin n) O) L]
    [Algebra.QuasiFinite (MvPolynomial (Fin n) O) L] (h : (n : Cardinal) ≤ Algebra.trdeg K L) :
    Function.Injective (algebraMap (MvPolynomial (Fin n) O) L) := by
  let x : Fin n → L := fun i => algebraMap (MvPolynomial (Fin n) O) L (MvPolynomial.X i)
  have hx : IsScalarTower.toAlgHom O (MvPolynomial (Fin n) O) L = MvPolynomial.aeval x := by
    ext i; simp [x]
  haveI : FaithfulSMul O L := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq O K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective O K)
  let R' := Algebra.adjoin O (Set.range x)
  have hmem : ∀ a, algebraMap (MvPolynomial (Fin n) O) L a ∈ R' := by
    intro a
    have : algebraMap (MvPolynomial (Fin n) O) L a = MvPolynomial.aeval x a := by rw [← hx]; rfl
    rw [this]; simp only [R']
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩
  letI : Algebra (MvPolynomial (Fin n) O) R' :=
    ((algebraMap (MvPolynomial (Fin n) O) L).codRestrict R' hmem).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin n) O) R' L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.QuasiFinite R' L := .of_restrictScalars (MvPolynomial (Fin n) O) _ _
  letI : Algebra (FractionRing R') L := FractionRing.liftAlgebra R' L
  haveI : Algebra.QuasiFinite (FractionRing R') L := .of_restrictScalars R' _ _
  haveI : Module.Finite (FractionRing R') L := .of_quasiFinite
  haveI : Algebra.IsAlgebraic R' L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := R') (K := FractionRing R') (C := L)).2 inferInstance
  have hle : Cardinal.mk (Fin n) ≤ Algebra.trdeg O L := by
    rw [Cardinal.mk_fin]
    exact h.trans (le_add_self.trans (trdeg_add_le (R := O) (S := K) (A := L)))
  have hb := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite O x hle).1
  have := algebraicIndependent_iff_injective_aeval.1 hb
  rw [← hx] at this
  exact this

theorem std_mv (O : Type) [CommRing O] [Nontrivial O] (n : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension n O (MvPolynomial (Fin n) O) := by
  haveI : Algebra.IsStandardSmooth O (MvPolynomial (Fin n) O) :=
    .of_basis_kaehlerDifferential (KaehlerDifferential.mvPolynomialBasis O (Fin n)) (by
      rintro _ ⟨i, rfl⟩; exact ⟨_, (KaehlerDifferential.mvPolynomialBasis_apply O _ i).symm⟩)
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth,
    ← (KaehlerDifferential.mvPolynomialBasis O (Fin n)).mk_eq_rank'', Cardinal.mk_fin]

theorem exists_point (O A k : Type) [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A]
    [Algebra.FiniteType O A] [Field k] [IsAlgClosed k] (ρ : O →+* k) [IsLocalHom ρ]
    (p : Ideal A) [p.IsPrime] (hp : maximalIdeal O ≤ p.under O) :
    ∃ z : A →+* k, z.comp (algebraMap O A) = ρ ∧ p ≤ RingHom.ker z := by
  obtain ⟨q, hq, hpq⟩ := p.exists_le_maximal (Ideal.IsPrime.ne_top ‹_›)
  letI : Field (A ⧸ q) := Ideal.Quotient.field q
  haveI : IsLocalHom (algebraMap O (A ⧸ q)) := ⟨fun a ha => by
    by_contra h
    have h1 : algebraMap O A a ∈ q := hpq (hp h)
    rw [IsScalarTower.algebraMap_apply O A (A ⧸ q)] at ha
    exact ha.ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 h1)⟩
  letI : Algebra (ResidueField O) (A ⧸ q) := (ResidueField.lift (algebraMap O (A ⧸ q))).toAlgebra
  haveI : IsScalarTower O (ResidueField O) (A ⧸ q) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType (ResidueField O) (A ⧸ q) := .of_restrictScalars_finiteType O _ _
  haveI : Module.Finite (ResidueField O) (A ⧸ q) := finite_of_finite_type_of_isJacobsonRing _ _
  letI : Algebra (ResidueField O) k := (ResidueField.lift ρ).toAlgebra
  let e : (A ⧸ q) →ₐ[ResidueField O] k := IsAlgClosed.lift
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk q), ?_, ?_⟩
  · ext a
    exact e.commutes (residue O a)
  · intro a ha
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.2 (hpq ha)]
end UnitaryShimuraModels.SmoothnessCriterion
end
end
section
open IsLocalRing KaehlerDifferential
open scoped TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.SmoothnessCriterion

theorem exists_unram (O A k : Type) [CommRing O] [CommRing A] [Algebra O A] [Algebra.FiniteType O A]
    [Field k] [Algebra A k] (n : ℕ) (q : Ideal A) [q.IsPrime] (hq : q = RingHom.ker (algebraMap A k))
    (h : Module.finrank k (k ⊗[A] Ω[A⁄O]) ≤ n) :
    ∃ (_ : Algebra (MvPolynomial (Fin n) O) A) (_ : IsScalarTower O (MvPolynomial (Fin n) O) A),
      Algebra.IsUnramifiedAt (MvPolynomial (Fin n) O) q := by
  classical
  let s : Set (k ⊗[A] Ω[A⁄O]) := Set.range fun a : A => (1 : k) ⊗ₜ[A] D O A a
  have hs : Submodule.span k s = ⊤ := by
    have := Submodule.baseChange_span (R := A) (A := k) (M := Ω[A⁄O]) (Set.range (D O A))
    rw [span_range_derivation, Submodule.baseChange_top, ← Set.range_comp] at this
    exact this.symm.trans rfl
  obtain ⟨f, hf, hfs, -⟩ := Submodule.exists_fun_fin_finrank_span_eq k s
  choose t ht using hf
  have hle : Module.finrank k (Submodule.span k s) ≤ n := (Submodule.finrank_le _).trans h
  let t' : Fin n → A := Function.extend (Fin.castLE hle) t 0
  letI : Algebra (MvPolynomial (Fin n) O) A := (MvPolynomial.aeval t').toRingHom.toAlgebra
  haveI tw : IsScalarTower O (MvPolynomial (Fin n) O) A :=
    IsScalarTower.of_algebraMap_eq fun a => ((MvPolynomial.aeval t').commutes a).symm
  refine ⟨inferInstance, tw, ?_⟩
  haveI : Algebra.FiniteType (MvPolynomial (Fin n) O) A := .of_restrictScalars_finiteType O _ _
  let m := (KaehlerDifferential.map O (MvPolynomial (Fin n) O) A A).baseChange k
  have hm : Function.Surjective m :=
    LinearMap.lTensor_surjective k (KaehlerDifferential.map_surjective O (MvPolynomial (Fin n) O) A)
  have hm0 : m = 0 := by
    apply LinearMap.ext_on_range (hfs.trans hs)
    intro i
    have h1 : t i = algebraMap (MvPolynomial (Fin n) O) A (MvPolynomial.X (Fin.castLE hle i)) := by
      change t i = MvPolynomial.aeval t' _
      rw [MvPolynomial.aeval_X]
      exact ((Fin.castLE_injective hle).extend_apply t 0 i).symm
    rw [← ht i]
    simp only [m, LinearMap.baseChange_tmul, KaehlerDifferential.map_D, LinearMap.zero_apply]
    rw [Algebra.algebraMap_self_apply, h1, Derivation.map_algebraMap, TensorProduct.tmul_zero]
  have hsub : Subsingleton (k ⊗[A] Ω[A⁄MvPolynomial (Fin n) O]) := by
    refine subsingleton_of_forall_eq 0 fun y => ?_
    obtain ⟨x, rfl⟩ := hm y
    rw [hm0]; rfl
  have : (⟨q, ‹_›⟩ : PrimeSpectrum A) ∈ Algebra.unramifiedLocus (MvPolynomial (Fin n) O) A := by
    rw [Algebra.unramifiedLocus_eq_compl_support, Set.mem_compl_iff,
      Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
    letI : Algebra q.ResidueField k := (Ideal.ResidueField.lift q (algebraMap A k) hq.le (by
      intro a ha
      have : algebraMap A k a ≠ 0 := fun h0 => ha (hq ▸ h0)
      exact this.isUnit)).toAlgebra
    haveI : IsScalarTower A q.ResidueField k := IsScalarTower.of_algebraMap_eq fun a =>
      (Ideal.ResidueField.lift_algebraMap _ _ _ _ _).symm
    have e := TensorProduct.AlgebraTensorModule.cancelBaseChange A q.ResidueField k k
      Ω[A⁄MvPolynomial (Fin n) O]
    haveI := e.subsingleton
    exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right q.ResidueField k).1 this
  exact this

theorem core (O K A k L : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing A] [Algebra O A] [Algebra.FiniteType O A] [Field k] [Algebra A k]
    [Field L] [Algebra K L] (χ : A →+* L) (n : ℕ)
    (hχ : χ.comp (algebraMap O A) = (algebraMap K L).comp (algebraMap O K))
    (hfr : ∀ l : L, ∃ a b : A, χ b ≠ 0 ∧ χ b * l = χ a)
    (hk : RingHom.ker χ ≤ RingHom.ker (algebraMap A k))
    (htr : (n : Cardinal) ≤ Algebra.trdeg K L)
    (h : Module.finrank k (k ⊗[A] Ω[A⁄O]) ≤ n) :
    ∃ g : A, algebraMap A k g ≠ 0 ∧ Algebra.IsStandardSmoothOfRelativeDimension n O (Localization.Away g) := by
  set q := RingHom.ker (algebraMap A k) with hq
  haveI : q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨_, _, hun⟩ := exists_unram O A k n q hq h
  set P := MvPolynomial (Fin n) O
  haveI : Algebra.FiniteType P A := .of_restrictScalars_finiteType O _ _
  let χ' : Localization.AtPrime q →+* L := IsLocalization.lift (M := q.primeCompl) (g := χ) fun a => by
    have : χ a ≠ 0 := fun h0 => a.2 (hk h0)
    exact this.isUnit
  have hχ' : ∀ a, χ' (algebraMap A _ a) = χ a := fun a => IsLocalization.lift_eq _ a
  letI : Algebra P L := (χ.comp (algebraMap P A)).toAlgebra
  letI : Algebra O L := ((algebraMap K L).comp (algebraMap O K)).toAlgebra
  haveI : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower O P L := IsScalarTower.of_algebraMap_eq fun a => by
    change _ = χ (algebraMap P A (algebraMap O P a))
    rw [← IsScalarTower.algebraMap_apply]
    exact (RingHom.congr_fun hχ a).symm
  let χa : Localization.AtPrime q →ₐ[P] L := { χ' with
    commutes' := fun a => by
      change χ' _ = _
      rw [IsScalarTower.algebraMap_apply P A, hχ']; rfl }
  let p : Ideal (Localization.AtPrime q) := RingHom.ker χa
  haveI : p.IsPrime := RingHom.ker_isPrime _
  haveI : Algebra.QuasiFinite P (Localization.AtPrime q) := inferInstance
  have hu : p.primeCompl ≤ (IsUnit.submonoid L).comap χa := fun a ha => by
    have : χa a ≠ 0 := ha
    exact this.isUnit
  haveI : Algebra.QuasiFinite P L :=
    .of_surjective_algHom (Ideal.ResidueField.liftₐ p χa le_rfl hu) fun l => by
      obtain ⟨a, b, hb, e⟩ := hfr l
      refine ⟨algebraMap _ _ (algebraMap A (Localization.AtPrime q) a) /
        algebraMap _ _ (algebraMap A (Localization.AtPrime q) b), ?_⟩
      rw [map_div₀, Ideal.ResidueField.liftₐ_algebraMap, Ideal.ResidueField.liftₐ_algebraMap]
      change χ' _ / χ' _ = l
      rw [hχ', hχ', ← e, mul_div_cancel_left₀ _ hb]
  have hinj := inj_of_trdeg O K L n htr
  have hp : p.under P = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    have : χa (algebraMap P _ a) = 0 := ha
    rw [χa.commutes] at this
    exact hinj (this.trans (map_zero _).symm)
  haveI := etaleAt P A q p hp
  haveI : Algebra.FinitePresentation P A := (Algebra.FinitePresentation.of_finiteType).1 inferInstance
  obtain ⟨g, hg, het⟩ := Algebra.exists_etale_of_isEtaleAt (R := P) q
  refine ⟨g, hg, ?_⟩
  haveI := std_mv O n
  haveI := Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 het
  simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans (n := n) (m := 0) (R := O) (S := P) (T := Localization.Away g)

theorem finrank_le (O A k : Type) [CommRing O] [CommRing A] [Algebra O A] [Algebra.FiniteType O A]
    [Field k] [Algebra A k] (n : ℕ)
    (H : ∀ (W : Type) [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W] [Module.Finite k W]
      (x : A →+* TrivSqZeroExt k W),
      x.comp (algebraMap O A) = (algebraMap k _).comp ((algebraMap A k).comp (algebraMap O A)) →
      n < Module.finrank k W → ∃ l : W →ₗ[k] k, l ≠ 0 ∧ (TrivSqZeroExt.map l).toRingHom.comp x =
        (TrivSqZeroExt.map (0 : W →ₗ[k] k)).toRingHom.comp x) :
    Module.finrank k (k ⊗[A] Ω[A⁄O]) ≤ n := by
  by_contra hlt
  let x : A →+* TrivSqZeroExt k (k ⊗[A] Ω[A⁄O]) :=
    { toFun := fun a => TrivSqZeroExt.inl (algebraMap A k a) + TrivSqZeroExt.inr (1 ⊗ₜ D O A a)
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp [TensorProduct.tmul_add]
      map_mul' := fun a b => by
        ext
        · simp
        · simp [TensorProduct.tmul_add, op_smul_eq_smul] }
  obtain ⟨l, hl, e⟩ := H _ x (by ext <;> simp [x, TrivSqZeroExt.algebraMap_eq_inl]) (not_le.1 hlt)
  apply hl
  have hs : Submodule.span k (Set.range fun a : A => (1 : k) ⊗ₜ[A] D O A a) = ⊤ := by
    have := Submodule.baseChange_span (R := A) (A := k) (M := Ω[A⁄O]) (Set.range (D O A))
    rw [span_range_derivation, Submodule.baseChange_top, ← Set.range_comp] at this
    exact this.symm.trans rfl
  apply LinearMap.ext_on_range hs
  intro a
  simpa [x] using congrArg TrivSqZeroExt.snd (RingHom.congr_fun e a)
end UnitaryShimuraModels.SmoothnessCriterion
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.SmoothnessCriterion

def TanHyp (O k : Type) [CommRing O] [Field k] (ρ : O →+* k) (n : ℕ) (X : SmallScheme₄) (f : X ⟶ Sp O) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W] [Module.Finite k W]
    (x : Sp (TrivSqZeroExt k W) ⟶ X), x ≫ f = spm ((algebraMap k _).comp ρ) → n < Module.finrank k W →
    ∃ l : W →ₗ[k] k, l ≠ 0 ∧ spm (TrivSqZeroExt.map l).toRingHom ≫ x =
      spm (TrivSqZeroExt.map (0 : W →ₗ[k] k)).toRingHom ≫ x

theorem fromSpecResidueField_comp {R : CommRingCat.{0}} {S : SmallScheme₄} (g : S ⟶ Spec R) (η : S) :
    S.fromSpecResidueField η ≫ g =
      Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop ≫ S.presheaf.germ ⊤ η trivial ≫ S.residue η) := by
  have h1 : g = S.toSpecΓ ≫ Spec.map g.appTop ≫ Spec.map (Scheme.ΓSpecIso R).inv := by
    rw [← Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
      Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  conv_lhs => rw [h1]
  rw [Scheme.fromSpecResidueField, Category.assoc, Scheme.fromSpecStalk_toSpecΓ_assoc]
  simp only [Spec.map_comp, Category.assoc]

theorem tan_chart (O A k : Type) [CommRing O] [CommRing A] [Field k] (ρ : O →+* k) (n : ℕ) (X : SmallScheme₄)
    (f : X ⟶ Sp O) (hT : TanHyp O k ρ n X f) (i : Sp A ⟶ X) [IsOpenImmersion i] (φ : O →+* A)
    (hφ : i ≫ f = spm φ) [Algebra O A] (hOA : algebraMap O A = φ) [Algebra A k]
    (hz : (algebraMap A k).comp φ = ρ) [Algebra.FiniteType O A] (W : Type) [AddCommGroup W] [Module k W]
    [Module kᵐᵒᵖ W] [IsCentralScalar k W] [Module.Finite k W] (x : A →+* TrivSqZeroExt k W)
    (hx : x.comp (algebraMap O A) = (algebraMap k _).comp ((algebraMap A k).comp (algebraMap O A)))
    (hlt : n < Module.finrank k W) : ∃ l : W →ₗ[k] k, l ≠ 0 ∧ (TrivSqZeroExt.map l).toRingHom.comp x =
        (TrivSqZeroExt.map (0 : W →ₗ[k] k)).toRingHom.comp x := by
  have hx' : x.comp φ = (algebraMap k _).comp ρ := by rw [← hz, ← hOA]; exact hx
  obtain ⟨l, hl, e⟩ := hT W (Spec.map (CommRingCat.ofHom x) ≫ i) (by
    rw [Category.assoc, hφ, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hx']) hlt
  refine ⟨l, hl, ?_⟩
  rw [spm, spm, ← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp,
    Spec.map_injective.eq_iff] at e
  exact congrArg CommRingCat.Hom.hom e
end UnitaryShimuraModels.SmoothnessCriterion
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.SmoothnessCriterion

theorem gen_pt (O K : Type) [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    (n : ℕ) (X S : SmallScheme₄) (f : X ⟶ Sp O) [Flat f] [LocallyOfFiniteType f] (fS : S ⟶ Sp K) (j : S ⟶ X)
    (hpb : IsPullback j fS f (spm (algebraMap O K)))
    (hdim : ∀ Z ∈ irreducibleComponents S, (n : WithBot ℕ∞) ≤ topologicalKrullDim Z) (x : X) :
    ∃ η : S, j η ⤳ x ∧
      letI : Algebra K (S.residueField η) :=
        ((Scheme.ΓSpecIso (.of K)).inv ≫ fS.appTop ≫ S.presheaf.germ ⊤ η trivial ≫ S.residue η).hom.toAlgebra
      (n : Cardinal) ≤ Algebra.trdeg K (S.residueField η) := by
  let η0 : Sp O := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨y0, hy0, hfy0⟩ := Flat.generalizingMap f
    (show η0 ⤳ f x from (PrimeSpectrum.le_iff_specializes _ _).1 bot_le)
  have hmem : y0 ∈ Set.range (pullback.fst f (spm (algebraMap O K))) := by
    rw [Scheme.Pullback.range_fst]
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    rw [hfy0]
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)
  obtain ⟨w, hw⟩ := hmem
  set s := hpb.isoPullback.inv w
  have hs : j s = y0 := by
    rw [← hw]; simp only [s]
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
  have hZ := irreducibleComponent_mem_irreducibleComponents s
  have hgen := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hZ)
  set η := hZ.1.genericPoint
  refine ⟨η, ?_, ?_⟩
  · exact ((hgen.specializes (mem_irreducibleComponent)).map j.continuous).trans (hs ▸ hy0)
  · haveI : LocallyOfFiniteType fS :=
      MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hpb inferInstance
    have e := AlgebraicGeometry.toENat_trdeg_residueField_eq_topologicalKrullDim_closure fS η
    rw [hgen.def] at e
    have h := (hdim _ hZ).trans_eq e.symm
    by_contra hlt
    rw [not_le, ← Cardinal.toENat_lt_natCast] at hlt
    exact absurd h (not_le.2 (WithBot.coe_lt_coe.2 hlt))
end UnitaryShimuraModels.SmoothnessCriterion
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.SmoothnessCriterion

theorem chart (O K k : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] [Field k] [IsAlgClosed k]
    (ρ : O →+* k) [IsLocalHom ρ] (n : ℕ) (X S : SmallScheme₄) (f : X ⟶ Sp O) [Flat f] [LocallyOfFiniteType f]
    (fS : S ⟶ Sp K) (j : S ⟶ X) (hpb : IsPullback j fS f (spm (algebraMap O K)))
    (hdim : ∀ Z ∈ irreducibleComponents S, (n : WithBot ℕ∞) ≤ topologicalKrullDim Z)
    (hT : TanHyp O k ρ n X f) (A : Type) [CommRing A] (i : Sp A ⟶ X) [IsOpenImmersion i] (φ : O →+* A)
    (hφ : i ≫ f = spm φ) (p0 : Sp A) (hp0 : maximalIdeal O ≤ (f (i p0)).asIdeal) :
    ∃ U : X.Opens, i p0 ∈ U ∧ SmoothOfRelativeDimension n (U.ι ≫ f) := by
  classical
  letI : Algebra O A := φ.toAlgebra
  haveI : Algebra.FiniteType O A := by
    have : LocallyOfFiniteType (spm φ) := hφ ▸ inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  have hfp : f (i p0) = Spec.map (CommRingCat.ofHom φ) p0 := by
    rw [← Scheme.Hom.comp_apply, hφ]
  have hp0' : maximalIdeal O ≤ p0.asIdeal.under O := by
    rw [hfp] at hp0; exact hp0
  haveI : p0.asIdeal.IsPrime := p0.isPrime
  obtain ⟨z, hz, hpz⟩ := exists_point O A k ρ p0.asIdeal hp0'
  letI : Algebra A k := z.toAlgebra
  have hfin := finrank_le O A k n (fun W _ _ _ _ _ x hx hlt =>
    tan_chart O A k ρ n X f hT i φ hφ rfl hz W x hx hlt)
  obtain ⟨η, hη, htr⟩ := gen_pt O K n X S f fS j hpb hdim (i p0)
  letI : Algebra K (S.residueField η) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ fS.appTop ≫ S.presheaf.germ ⊤ η trivial ≫ S.residue η).hom.toAlgebra
  have hjη : j η ∈ Set.range i := hη.mem_open i.isOpenEmbedding.isOpen_range ⟨p0, rfl⟩
  have hrange : Set.range (S.fromSpecResidueField η ≫ j) ⊆ Set.range i := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]; exact hjη
  let ψ := IsOpenImmersion.lift i (S.fromSpecResidueField η ≫ j) hrange
  have hψ : ψ ≫ i = S.fromSpecResidueField η ≫ j := IsOpenImmersion.lift_fac _ _ _
  let χ : A →+* S.residueField η := (Spec.preimage ψ).hom
  have hSψ : Spec.map (CommRingCat.ofHom χ) = ψ := Spec.map_preimage ψ
  have hχ : χ.comp (algebraMap O A) = (algebraMap K _).comp (algebraMap O K) := by
    have : Spec.map (CommRingCat.ofHom (χ.comp (algebraMap O A))) =
        Spec.map (CommRingCat.ofHom ((algebraMap K (S.residueField η)).comp (algebraMap O K))) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, hSψ]
      change ψ ≫ spm φ = _
      rw [← hφ, ← Category.assoc, hψ, Category.assoc, hpb.w, ← Category.assoc, fromSpecResidueField_comp]
      rfl
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  haveI : IsPreimmersion j :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) hpb.flip
      (IsPreimmersion.of_isLocalization (nonZeroDivisors O))
  haveI : IsPreimmersion (ψ ≫ i) := by rw [hψ]; infer_instance
  haveI : IsPreimmersion ψ := IsPreimmersion.of_comp ψ i
  have hsos : χ.SurjectiveOnStalks := by
    have h := ((IsPreimmersion.SpecMap_iff (CommRingCat.ofHom χ)).1 (hSψ ▸ inferInstance)).2
    exact h
  have hfr : ∀ l : S.residueField η, ∃ a b : A, χ b ≠ 0 ∧ χ b * l = χ a := by
    intro l
    obtain ⟨a, b, c, hc, hb, e⟩ := (RingHom.surjective_localRingHom_iff (f := χ) ⊥).1 (hsos ⊥ Ideal.isPrime_bot) l
    refine ⟨a, b, hb, mul_left_cancel₀ hc ?_⟩
    rw [← mul_assoc]; exact e
  have hk : RingHom.ker χ ≤ RingHom.ker (algebraMap A k) := by
    let pt : Spec (S.residueField η) := ⟨⊥, Ideal.isPrime_bot⟩
    have h1 : i (ψ pt) = j η := by
      rw [← Scheme.Hom.comp_apply, hψ, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    have h2 : ψ pt ⤳ p0 := by
      rw [← i.isOpenEmbedding.isInducing.specializes_iff, h1]; exact hη
    have h3 : (ψ pt).asIdeal = RingHom.ker χ := by
      rw [← hSψ]; exact (RingHom.ker_eq_comap_bot χ).symm
    rw [← h3]
    exact fun a ha => hpz ((PrimeSpectrum.le_iff_specializes _ _).2 h2 ha)
  obtain ⟨g, hg, hstd⟩ := core O K A k (S.residueField η) χ n hχ hfr hk htr hfin
  let e : Sp (Localization.Away g) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap A _)) ≫ i
  have hp0g : (p0 : PrimeSpectrum A) ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away g))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
    exact fun hgp => hg (hpz hgp)
  obtain ⟨p1, hp1⟩ := hp0g
  refine ⟨e.opensRange, ⟨(p1 : Sp (Localization.Away g)), ?_⟩, ?_⟩
  · exact congrArg i hp1
  · rw [← IsOpenImmersion.isoOfRangeEq_inv_fac e (Scheme.Opens.ι _)
      (congr_arg TopologicalSpace.Opens.carrier e.opensRange.opensRange_ι.symm), Category.assoc]
    suffices h : SmoothOfRelativeDimension n (e ≫ f) by
      have := smoothOfRelativeDimension_comp (n := 0) (m := n)
        (IsOpenImmersion.isoOfRangeEq e (Scheme.Opens.ι _)
          (congr_arg TopologicalSpace.Opens.carrier e.opensRange.opensRange_ι.symm)).inv (e ≫ f)
      rwa [Nat.zero_add] at this
    have he : e ≫ f = Spec.map (CommRingCat.ofHom (algebraMap O (Localization.Away g))) := by
      simp only [e, Category.assoc, hφ, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [he, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).2 hstd)
end UnitaryShimuraModels.SmoothnessCriterion
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels

theorem smoothCrit_holds : SmoothCrit := by
  intro O K k _ _ _ _ _ _ _ _ _ ρ _ n X S f _ _ fS j hpb hdim hT
  let G : Set X := {x | ∃ U : X.Opens, x ∈ U ∧ SmoothOfRelativeDimension n (U.ι ≫ f)}
  have hspecial : ∀ x : X, maximalIdeal O ≤ (f x).asIdeal → x ∈ G := by
    intro x hx
    obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top x)
    have hU' : IsAffineOpen U := hU
    obtain ⟨p0, hp0⟩ : x ∈ Set.range hU'.fromSpec := by rw [hU'.range_fromSpec]; exact hxU
    let φ := (Spec.preimage (hU'.fromSpec ≫ f)).hom
    have hφ : hU'.fromSpec ≫ f = spm φ := (Spec.map_preimage _).symm
    obtain ⟨V, hV, h⟩ := SmoothnessCriterion.chart O K k ρ n X S f fS j hpb hdim hT Γ(X, U) hU'.fromSpec φ hφ p0
      (hp0 ▸ hx)
    exact ⟨V, hp0 ▸ hV, h⟩
  have hopen : IsOpen G := isOpen_iff_forall_mem_open.2 fun x ⟨U, hx, h⟩ =>
    ⟨U, fun y hy => ⟨U, hy, h⟩, U.isOpen, hx⟩
  have hall : ∀ x, x ∈ G := by
    by_contra hne
    push Not at hne
    obtain ⟨c, hc⟩ := hne
    have hcl : IsClosed (f '' Gᶜ) := f.isClosedMap _ hopen.isClosed_compl
    have hsp : f c ⤳ closedPoint O :=
      (PrimeSpectrum.le_iff_specializes _ _).1 (le_maximalIdeal (f c).isPrime.ne_top)
    obtain ⟨c', hc', hfc'⟩ := hsp.mem_closed hcl ⟨c, hc, rfl⟩
    exact hc' (hspecial c' (by rw [hfc']; exact le_rfl))
  choose U hxU hU using hall
  haveI : IsZariskiLocalAtSource (@SmoothOfRelativeDimension n) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top U
    (top_le_iff.1 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩)).2 hU
end UnitaryShimuraModels
end
end
