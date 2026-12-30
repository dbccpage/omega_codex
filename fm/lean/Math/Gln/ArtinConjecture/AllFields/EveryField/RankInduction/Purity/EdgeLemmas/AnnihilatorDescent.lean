import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PartResolution
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Algebra
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.AnnihilatorDescent
open CategoryTheory HomologicalComplex TensorProduct
open ArtinAllFields.OperatorCalculus (tens)
variable {A K L ι Ω : Type} [CommRing A] [Field K] [Field L] [Fintype ι] {Y : ArtinAllFields.OperatorCalculus.Cx A} {j : ℤ}

theorem kill_iff (f : A →+* K) (c : ι → K) (T : ι → End Y) : ∑ i, c i • Sh.OperatorProjectors.hr f j Y (T i) = 0 ↔ letI := f.toAlgebra
    ∀ x, (Y.d j (j + 1)).hom.lTensor K x = 0 → ∃ y, (Y.d (j - 1) j).hom.lTensor K y = ∑ i, c i • ((T i).f j).hom.lTensor K x := by
  have key (Z : ArtinAllFields.OperatorCalculus.Cx K) (T : ι → End Z) : ∑ i, c i • Sh.OperatorProjectors.hAlg j Z (T i) = 0 ↔ ∀ x, (Z.d j (j + 1)).hom x = 0 → ∃ y, (Z.d (j - 1) j).hom y = ∑ i, c i • ((T i).f j).hom x := by
    have e (x) : ((∑ i, c i • T i).f j).hom x = ∑ i, c i • ((T i).f j).hom x := map_sum (AddMonoidHom.mk' (fun u : End Z => (u.f j).hom x) fun _ _ => rfl) _ _
    simp only [← e, ← map_smul (Sh.OperatorProjectors.hAlg j Z), ← map_sum]
    exact ModuleCat.hom_ext_iff.symm.trans (Ex.ExchangeJoin.homologyMap_eq_zero_iff (f := (∑ i, c i • T i : End Z)))
  exact key _ fun i => (tens f).cx.map (T i)

theorem kill_down (f : A →+* K) [Algebra K L] (c : ι → L) (T : ι → End Y) (l : L →ₗ[K] K) (h : ∑ i, c i • Sh.OperatorProjectors.hr ((algebraMap K L).comp f) j Y (T i) = 0) :
    ∑ i, l (c i) • Sh.OperatorProjectors.hr f j Y (T i) = 0 := by
  rw [kill_iff] at h ⊢
  let := f.toAlgebra
  let := ((algebraMap K L).comp f).toAlgebra
  have : IsScalarTower A K L := .of_algebraMap_eq' rfl
  have sw {K L : Type} [CommRing K] [CommRing L] [Algebra A K] [Algebra A L] (u : K →ₗ[A] L) {a b} (d : Y.X a →ₗ[A] Y.X b) (x) : d.lTensor L (u.rTensor _ x) = u.rTensor _ (d.lTensor K x) := by
    simp only [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  intro x z
  obtain ⟨y, e⟩ := h (((Algebra.linearMap K L).restrictScalars A).rTensor _ x) (by rw [sw, z, map_zero])
  use (l.restrictScalars A).rTensor _ y
  rw [sw, e, map_sum]
  refine Finset.sum_congr rfl fun i _ => x.inductionOn (fun a v => ?_) fun _ _ a b => by simp only [map_add, smul_add, a, b]
  simp [smul_tmul', mul_comm (c i), ← Algebra.smul_def, mul_comm a]

theorem exists_form [Algebra K L] (c t : ι → L) (h : ∑ i, c i * t i ≠ 0) : ∃ l : L →ₗ[K] K, ∑ i, l (c i) • t i ≠ 0 := by
  contrapose! h
  let b := Module.Basis.ofVectorSpace K L
  have : ∑ i, c i ⊗ₜ[K] t i = 0 := (equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun k => by simpa using h (b.coord k))
  simpa using congrArg (LinearMap.mul' K L) this

seal ArtinAllFields.OperatorCalculus.tens

theorem descend [Ring Ω] [Algebra A Ω] (T : Ω →ₐ[A] End Y) (f : A →+* K) (θ : Ω →+* K) (al : ∀ a, θ (algebraMap A Ω a) = f a) (c : ι → K) (w : ι → Ω) (ne : ∑ i, c i * θ (w i) ≠ 0) :
    ∃ u, θ u ≠ 0 ∧ ∀ (L : Type) [Field L] (ψ : A →+* L), RingHom.ker ψ = RingHom.ker f → ∀ j, ∑ i, c i • Sh.OperatorProjectors.hr f j Y (T (w i)) = 0 → Sh.OperatorProjectors.hr ψ j Y (T u) = 0 := by
  obtain ⟨κ, _, g, fac, den⟩ : ∃ (κ : Type) (_ : Field κ) (g : A →+* κ), (∀ (L : Type) [Field L] (ψ : A →+* L), RingHom.ker ψ = RingHom.ker f → ∃ _ : Algebra κ L, (algebraMap κ L).comp g = ψ) ∧
      ∀ x : ι → κ, ∃ d ≠ 0, ∀ i, ∃ a, g a = d * x i := by
    have := RingHom.ker_isPrime f
    refine ⟨FractionRing (A ⧸ RingHom.ker f), inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk (RingHom.ker f)), fun L _ ψ e => ⟨(IsFractionRing.lift (RingHom.lift_injective_of_ker_le_ideal _ e.ge e.le)).toAlgebra,
      RingHom.ext fun a => IsFractionRing.lift_algebraMap (RingHom.lift_injective_of_ker_le_ideal _ e.ge e.le) (Ideal.Quotient.mk _ a)⟩, fun x => ?_⟩
    obtain ⟨d, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (A ⧸ RingHom.ker f)) x
    refine ⟨_, (IsLocalization.map_units _ d).ne_zero, fun i => ?_⟩
    obtain ⟨⟨a⟩, e⟩ := h i
    exact ⟨a, e.trans (Algebra.smul_def ..)⟩
  obtain ⟨_, rfl⟩ := fac K f rfl
  obtain ⟨l, ne⟩ := exists_form (K := κ) _ _ ne
  obtain ⟨d, n, h⟩ := den fun i => l (c i)
  choose a h using h
  refine ⟨∑ i, algebraMap A Ω (a i) * w i, Eq.trans_ne (by simp [al, h, Algebra.smul_def, Finset.mul_sum, mul_assoc]) (smul_ne_zero n ne), fun L _ ψ e j z => ?_⟩
  obtain ⟨_, rfl⟩ := fac L ψ e
  have key (u : End Y) (h : Sh.OperatorProjectors.hr g j Y u = 0) : Sh.OperatorProjectors.hr ((algebraMap κ L).comp g) j Y u = 0 :=
    congrArg ModuleCat.Hom.hom (Ex.ExchangeJoin.homologyMap_op_eq_zero_of_eqv (Ex.OrdinaryComplexParts.baseChange_baseChange₂ ⟨Y, id⟩ g (algebraMap κ L)) (T := u) (Ex.ExchangeJoin.homology_tens (f := (tens g).cx.map u) (j := j) (ModuleCat.hom_ext h) _))
  refine key _ ?_
  simp only [map_sum, map_mul, AlgHom.commutes, Sh.OperatorProjectors.hr_algebraMap₂]
  simp only [← Algebra.smul_def, h, mul_smul, ← Finset.smul_sum, kill_down g c _ l z, smul_zero]

theorem descend_free {H : Type} (T : H → End Y) (f : A →+* K) (θ : FreeAlgebra A H →+* K) (al : ∀ a, θ (algebraMap A _ a) = f a) {t : H → K} (ht : ∀ h, θ (.ι A h) = t h) {a}
    (one : FreeAlgebra.lift K t a = 1) (z : ∀ i > j, FreeAlgebra.lift (A := Module.End K _) K (fun h => (homologyMap ((tens f).cx.map (T h)) i).hom) a = 0) :
    ∃ u, θ u ≠ 0 ∧ ∀ (L : Type) [Field L] (ψ : A →+* L), RingHom.ker ψ = RingHom.ker f → ∀ i > j, Sh.OperatorProjectors.act ψ (fun h => Sh.OperatorProjectors.hm ψ i (T h)) u = 0 := by
  have m := (Algebra.adjoin_eq_span K _).le ((FreeAlgebra.adjoin_range_ι K H).ge (x := a) trivial)
  rw [← FreeMonoid.mrange_lift, MonoidHom.coe_mrange] at m
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m
  rw [Finsupp.sum, ← Finset.sum_coe_sort] at one z
  have key {B : Type} [Ring B] [Algebra K B] (θ : FreeAlgebra A H →+* B) (t : H → B) (e : ∀ h, θ (.ι A h) = t h) :
      ∑ i : c.support, c i • θ (FreeMonoid.lift (FreeAlgebra.ι A) i.1) = FreeAlgebra.lift K t (∑ i : c.support, c i • FreeMonoid.lift (FreeAlgebra.ι K) i.1) := by
    simp [FreeMonoid.lift_apply, map_list_prod, Function.comp_def, e]
  obtain ⟨u, n, h⟩ := descend (FreeAlgebra.lift A T) f θ al (fun i : c.support => c i) (fun i => FreeMonoid.lift (FreeAlgebra.ι A) i.1) (((key θ t ht).trans one).trans_ne one_ne_zero)
  simp only [← Sh.OperatorProjectors.act_homologyMapAt] at h
  exact ⟨u, n, fun L _ ψ e i lt => h L ψ e i ((key (B := Module.End K (Sh.OperatorProjectors.HAt f i Y)) _ (fun h => Sh.OperatorProjectors.hm f i (T h)) (Sh.OperatorProjectors.act_ι f)).trans (z i lt))⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.AnnihilatorDescent
