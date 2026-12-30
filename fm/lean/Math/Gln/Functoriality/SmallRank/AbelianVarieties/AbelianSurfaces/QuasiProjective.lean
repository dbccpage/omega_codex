import Gln.Functoriality.SmallRank.Statements.AbelianSurfaces.GoodPrimes
import Gln.Functoriality.SmallRank.Statements.AbelianSurfaces.CommutingTorsionModularity
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Proj.BasicOpenCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.CocyclePullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Immersions.QuasiProjectiveFromCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.GaloisDescentQuotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.FiniteGaloisDescentMorphisms
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Projective.AffineOpenContainingFiniteSet
import Gln.Functoriality.SmallRank.Statements.AbelianSurfaces.Modularity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.GroupObject
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianExistenceOfFiniteBySections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianBaseChangeToField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.DescendToFiniteSubextension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.AffineHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
import Gln.Functoriality.SmallRank.Statements.AbelianSurfaces.Defs
section
open NumberField IsDedekindDomain Polynomial
noncomputable section
namespace AbelianSurfaceModularity.AbelianSchemeGoodModel
open Rat.HeightOneSpectrum

abbrev pe : RamanujanSelberg.Pl ℚ ≃ Nat.Primes := primesEquiv

theorem nrm' (v : RamanujanSelberg.Pl ℚ) : Ideal.absNorm v.asIdeal = (pe v : ℕ) := ArtinSatoTate.RootsOfUnityResidue.absNorm_eq v

theorem memI (v : RamanujanSelberg.Pl ℚ) (n : ℕ) : (n : 𝓞 ℚ) ∈ v.asIdeal ↔ (pe v : ℕ) ∣ n :=
  Iff.symm ((natGenerator_dvd_iff v).trans (by
    rw [← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) n]; exact Ideal.apply_mem_of_equiv_iff))

theorem under_eq {p : Nat.Primes} {P : Ideal (𝓞 Qbar)} (hP : P.IsPrime) (hp : ((p : ℕ) : 𝓞 Qbar) ∈ P) :
    P.under (𝓞 ℚ) = (pe.symm p).asIdeal := by
  have h1 : ((p : ℕ) : 𝓞 ℚ) ∈ P.under (𝓞 ℚ) := by simpa [Ideal.under_def, Ideal.mem_comap] using hp
  have h0 : P.under (𝓞 ℚ) ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at h1
    exact p.2.ne_zero (by exact_mod_cast h1)
  let w : RamanujanSelberg.Pl ℚ := ⟨P.under (𝓞 ℚ), inferInstance, h0⟩
  have h2 := (memI w _).1 h1
  have h3 : pe w = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq (pe w).2 p.2).1 h2)
  have h4 : w = pe.symm p := by rw [← h3]; simp
  exact congrArg (·.asIdeal) h4

def s0 : ℚ ≃+* (⊥ : CharactersWithLocalConditions.Fld) := (IntermediateField.botEquiv ℚ CharactersWithLocalConditions.Qb).symm.toRingEquiv
abbrev m0 : 𝓞 ℚ →+* 𝓞 (⊥ : CharactersWithLocalConditions.Fld) := RingOfIntegers.mapRingHom (s0 : ℚ →+* (⊥ : CharactersWithLocalConditions.Fld))
theorem m0_surj : Function.Surjective m0 := (RingOfIntegers.mapRingEquiv s0).surjective
theorem m0_alg (x : 𝓞 ℚ) : algebraMap (𝓞 (⊥ : CharactersWithLocalConditions.Fld)) CharactersWithLocalConditions.Zb (m0 x) = algebraMap (𝓞 ℚ) CharactersWithLocalConditions.Zb x := by
  apply RingOfIntegers.ext
  exact DFunLike.congr_fun (RingHom.ext_rat (((⊥ : CharactersWithLocalConditions.Fld).val : (⊥ : CharactersWithLocalConditions.Fld) →+* CharactersWithLocalConditions.Qb).comp (s0 : ℚ →+* (⊥ : CharactersWithLocalConditions.Fld))) (algebraMap ℚ CharactersWithLocalConditions.Qb)) (x : ℚ)
theorem under_m0 (P : Ideal CharactersWithLocalConditions.Zb) : P.under (𝓞 ℚ) = (P.under (𝓞 (⊥ : CharactersWithLocalConditions.Fld))).comap m0 := by
  ext x
  simp only [Ideal.under_def, Ideal.mem_comap, m0_alg]
theorem card_quotient_under_bot_eq_absNorm (P : Ideal CharactersWithLocalConditions.Zb) : Nat.card (𝓞 (⊥ : CharactersWithLocalConditions.Fld) ⧸ P.under (𝓞 (⊥ : CharactersWithLocalConditions.Fld))) = Ideal.absNorm (P.under (𝓞 ℚ)) := by
  rw [under_m0, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv s0)
    (Ideal.map_comap_of_surjective m0 m0_surj _).symm).toEquiv.symm

theorem frob (p : Nat.Primes) : ∃ (P : Ideal (𝓞 Qbar)) (σ : Γ), P.IsPrime ∧ ((p : ℕ) : 𝓞 Qbar) ∈ P ∧
    ∀ x : 𝓞 Qbar, σ • x - x ^ (p : ℕ) ∈ P := by
  have : (Ideal.span {((p : ℕ) : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 p.2).irreducible
  obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Qbar) (Ideal.span {((p : ℕ) : ℤ)})
  have hp : ((p : ℕ) : 𝓞 Qbar) ∈ P := by
    have : ((p : ℕ) : ℤ) ∈ P.under ℤ := by
      rw [← hl.over]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under_def, Ideal.mem_comap] using this
  have := CharactersWithLocalConditions.nf ⊥
  obtain ⟨φ, -, hφ⟩ := CharactersWithLocalConditions.exists_frob ⊥ P
  refine ⟨P, φ, hP.isPrime, hp, fun x => ?_⟩
  have := hφ x
  rwa [show Nat.card (𝓞 (⊥ : CharactersWithLocalConditions.Fld) ⧸ P.under (𝓞 (⊥ : CharactersWithLocalConditions.Fld))) = (p : ℕ) by rw [card_quotient_under_bot_eq_absNorm, under_eq hP.isPrime hp, nrm', Equiv.apply_symm_apply]] at this

theorem roots_eq {f : ℤ[X]} {a : Multiset ℂ} {c : ℂ} (h : f.map (Int.castRingHom ℂ) = (a.map fun z : ℂ => X - C (c * z)).prod) :
    a.map (· * c) = (f.map (Int.castRingHom ℂ)).roots := by
  have : (a.map fun z : ℂ => X - C (c * z)) = (a.map (· * c)).map fun w => X - C w := by
    simp [Multiset.map_map, mul_comm]
  rw [h, this, roots_multiset_prod_X_sub_C]

theorem eval_reverse_X_sub_C (w t : ℂ) : eval t (X - C w).reverse = 1 - w * t := by
  simp [reverse, reflect_sub, reflect_C]

theorem rev (b : Multiset ℂ) (t : ℂ) :
    eval t ((b.map fun w => X - C w).prod).reverse = (b.map fun w => 1 - w * t).prod := by
  induction b using Multiset.induction_on with
  | empty =>
    have : (1 : ℂ[X]).reverse = 1 := by rw [← C_1, reverse_C]
    simp [this]
  | cons w b ih => simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, eval_mul, ih, eval_reverse_X_sub_C]

theorem euler {f : ℤ[X]} {a : Multiset ℂ} {c : ℂ} (h : f.map (Int.castRingHom ℂ) = (a.map fun z : ℂ => X - C (c * z)).prod) (t : ℂ) :
    aeval t f.reverse = ((f.map (Int.castRingHom ℂ)).roots.map fun α => 1 - α * t).prod := by
  have h1 : (f.map (Int.castRingHom ℂ)).reverse = f.reverse.map (Int.castRingHom ℂ) := by
    rw [reverse, reverse, natDegree_map_eq_of_injective (RingHom.injective_int _), ← reflect_map]
  have h2 : f.map (Int.castRingHom ℂ) = (((f.map (Int.castRingHom ℂ)).roots).map fun w => X - C w).prod := by
    rw [← roots_eq h]; rw [h]; simp [Multiset.map_map, mul_comm]
  rw [← rev, ← h2, h1, aeval_def, eval₂_eq_eval_map]
  rfl

theorem cp {n : ℕ} {G : Type*} [Mul G] (ψ e : (Fin 4 → ZMod n) → G) (hψ : Function.Injective ψ) (he : Function.Injective e)
    (ma : ∀ u w, ψ (u + w) = ψ u * ψ w) (mb : ∀ u w, e (u + w) = e u * e w) (hr : Set.range ψ = Set.range e) (g : G → G)
    (M M' : Matrix (Fin 4) (Fin 4) (ZMod n)) (h1 : ∀ u, g (ψ u) = ψ (M.mulVec u)) (h2 : ∀ u, g (e u) = e (M'.mulVec u)) :
    M.charpoly = M'.charpoly := by
  have ex : ∀ u, ∃ w, ψ w = e u := fun u => by
    have : e u ∈ Set.range ψ := hr ▸ Set.mem_range_self u
    exact this
  choose t ht using ex
  have ta : ∀ u w, t (u + w) = t u + t w := fun u w => hψ (by rw [ht, mb, ma, ht, ht])
  let L : (Fin 4 → ZMod n) →ₗ[ZMod n] (Fin 4 → ZMod n) := (AddMonoidHom.mk' t ta).toZModLinearMap n
  have hL : ∀ u, L u = t u := fun _ => rfl
  have hb : Function.Bijective L := ⟨fun u w h => he (by rw [← ht, ← ht, ← hL, ← hL, h]), fun w => by
    have : ψ w ∈ Set.range e := hr ▸ Set.mem_range_self w
    obtain ⟨u, hu⟩ := this
    exact ⟨u, hψ (by rw [hL, ht, hu])⟩⟩
  let Le := LinearEquiv.ofBijective L hb
  have key : ∀ u, M.mulVec (t u) = t (M'.mulVec u) := fun u => hψ (by rw [← h1, ht, h2, ht])
  have h3 : Matrix.toLin' M = Le.conj (Matrix.toLin' M') := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := Le.surjective v
    rw [Matrix.toLin'_apply, LinearEquiv.conj_apply_apply, Le.symm_apply_apply, Matrix.toLin'_apply]
    exact key u
  rw [← Matrix.charpoly_toLin', ← Matrix.charpoly_toLin' M', h3, LinearEquiv.charpoly_conj]

end AbelianSurfaceModularity.AbelianSchemeGoodModel
end
end
section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open scoped MonObj Obj
noncomputable section
namespace AbelianSurfaceModularity.AbelianSchemeGoodModel

section
variable {C D E : Type*} [Category C] [Category D] [Category E] [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
  [CartesianMonoidalCategory E] (F : C ⥤ D) (G : D ⥤ E) [F.Monoidal] [G.Monoidal] (X : C) [MonObj X]

theorem idMon : @IsMonHom E _ _ (G.obj (F.obj X)) ((F ⋙ G).obj X) (Functor.monObjObj (F.obj X)) (Functor.monObjObj X) (𝟙 _) := by
  let _ : MonObj (G.obj (F.obj X)) := Functor.monObjObj (F.obj X)
  let _ : MonObj ((F ⋙ G).obj X) := Functor.monObjObj X
  constructor
  · refine (Category.comp_id _).trans ?_
    refine (Functor.obj.η_def (F := G) (F.obj X)).trans ?_
    refine Eq.trans ?_ (Functor.obj.η_def (F := F ⋙ G) X).symm
    simp [Functor.obj.η_def]
  · refine (Category.comp_id _).trans ?_
    rw [tensorHom_id, id_whiskerRight, Category.id_comp]
    refine (Functor.obj.μ_def (F := G) (F.obj X)).trans ?_
    refine Eq.trans ?_ (Functor.obj.μ_def (F := F ⋙ G) X).symm
    simp [Functor.obj.μ_def]

theorem appMon {K : C ⥤ E} [K.Monoidal] (β : F ⋙ G ⟶ K) :
    @IsMonHom E _ _ ((F ⋙ G).obj X) (K.obj X) (Functor.monObjObj X) (Functor.monObjObj X) (β.app X) :=
  ((F ⋙ G).mapMonNatTrans β |>.app (.mk X)) |> fun _ => by
    exact inferInstanceAs (IsMonHom (((Functor.mapMonNatTrans β).app (.mk X)).hom))
end

theorem cmp {C : Type*} [Category C] [MonoidalCategory C] {M N O : C} (a : MonObj M) (b : MonObj N) (c : MonObj O)
    (f : M ⟶ N) (g : N ⟶ O) (k : M ⟶ O) (hf : @IsMonHom C _ _ M N a b f) (hg : @IsMonHom C _ _ N O b c g) (h : f ≫ g = k) :
    @IsMonHom C _ _ M O a c k := by
  subst h
  exact @instIsMonHomComp C _ _ M N O a b c f g hf hg

theorem tr {S S' T : Scheme.{0}} (φ : S' ⟶ S) (g' : T ⟶ S') (g : T ⟶ S) (hg : g' ≫ φ = g) (X : Over S) [GrpObj X]
    {A : Over T} [GrpObj A] (i : (Over.pullback g).obj X ≅ A) (hi : IsMonHom i.hom) :
    ∃ j : (Over.pullback g').obj ((Over.pullback φ).obj X) ≅ A, IsMonHom j.hom := by
  subst hg
  refine ⟨((Over.pullbackComp g' φ).app X).symm ≪≫ i, ?_⟩
  have h0 := idMon (Over.pullback φ) (Over.pullback g') X
  have h1 := appMon (Over.pullback φ) (Over.pullback g') X (Over.pullbackComp g' φ).inv
  exact cmp _ _ _ _ _ _ h0 (cmp _ _ _ _ _ _ h1 hi rfl) (Category.id_comp _)

def Gd {R : Type} [CommRing R] (a : R →+* ℚ) (A : Over (Spec (.of ℚ))) [GrpObj A] : Prop :=
  ∃ (X : Over (Spec (.of R))) (_ : GrpObj X), SmoothOfRelativeDimension 2 X.hom ∧ IsProper X.hom ∧
    GeometricallyConnected X.hom ∧
    ∃ e : (Over.pullback (Spec.map (CommRingCat.ofHom a))).obj X ≅ A, IsMonHom e.hom

theorem gd {R R' : Type} [CommRing R] [CommRing R'] (e : R ≃+* R') (a : R →+* ℚ) (a' : R' →+* ℚ)
    (h : a'.comp e.toRingHom = a) {A : Over (Spec (.of ℚ))} [GrpObj A] (H : Gd a A) : Gd a' A := by
  obtain ⟨X, _, h1, h2, h3, i, hi⟩ := H
  let φ := Spec.map (CommRingCat.ofHom e.toRingHom)
  have hc : Spec.map (CommRingCat.ofHom a') ≫ φ = Spec.map (CommRingCat.ofHom a) := by
    simp only [φ, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  obtain ⟨j, hj⟩ := tr φ _ _ hc X i hi
  refine ⟨(Over.pullback φ).obj X, inferInstance, ?_, ?_, ?_, j, hj⟩
  · have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 2)
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 2) (IsPullback.of_hasPullback X.hom φ) h1
  · show IsProper (pullback.snd X.hom φ)
    infer_instance
  · show GeometricallyConnected (pullback.snd X.hom φ)
    infer_instance

end AbelianSurfaceModularity.AbelianSchemeGoodModel
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace AbelianSurfaceModularity.AbelianVarietyProjective
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev PP (R : Type) [CommRing R] (n : ℕ) : Scheme.{0} := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
abbrev sp (R K : Type) [CommRing R] [CommRing K] [Algebra R K] : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

theorem qp {R B : Type} [CommRing R] [CommRing B] {X : Scheme.{0}} {n : ℕ} (φ : X ⟶ PP R n) [IsAffineHom φ]
    (f : X ⟶ Spec (.of B)) [LocallyOfFiniteType f] :
    ∃ (m : ℕ) (i : X ⟶ PP B m), IsImmersion i ∧ i ≫ ProjSpace.π B m = f := by
  obtain ⟨v, h0, h1, h2, h3⟩ := Proj.exists_cocycle_basicOpen_eq_inf_of_mem_of_pos _ one_pos _ (ProjSpace.X_mem_one R n)
  obtain ⟨k1, k2, k3⟩ := Scheme.Hom.app_cocycle_and_basicOpen_app_eq_inf_of_basicOpen_eq_inf φ _ v h1 h2 h3
  exact Scheme.exists_isImmersion_proj_of_affineCover_cocycle_basicOpen_eq_of_locallyOfFiniteType B X f _ _
    (fun i => (h0 i).preimage φ) (by
      rw [← Scheme.Hom.preimage_iSup, Proj.iSup_basicOpen_eq_top _ _ (ProjSpace.irrelevant_le_span_X R n),
        Scheme.Hom.preimage_top]) _ k1 k2 k3

theorem fpqc (k K : Type) [Field k] [Field K] [Algebra k K] :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) (sp k K) :=
  have hb := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k K))).2
    ((RingHom.faithfullyFlat_algebraMap_iff).2 inferInstance)
  ⟨⟨hb.2, hb.1⟩, inferInstance⟩

theorem fpqc' {k K : Type} [Field k] [Field K] [Algebra k K] {X Y : Scheme.{0}} {q : X ⟶ Y} {a : X ⟶ _} {b : Y ⟶ _}
    (h : IsPullback q a b (sp k K)) : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) q :=
  ⟨⟨MorphismProperty.of_isPullback h.flip (fpqc k K).1.1, MorphismProperty.of_isPullback h.flip (fpqc k K).1.2⟩,
    MorphismProperty.of_isPullback h.flip (fpqc k K).2⟩

variable (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]

theorem gal : Function.Bijective fun x : K ⊗[k] K => fun σ : K ≃ₐ[k] K =>
    Algebra.TensorProduct.lmul' (S := K) k (Algebra.TensorProduct.map (AlgHom.id k K)
      ((MonoidHom.id _ σ : K ≃ₐ[k] K) : K →ₐ[k] K) x) := by
  let Φ : K ⊗[k] K →ₗ[K] (K ≃ₐ[k] K) → K := LinearMap.pi fun σ =>
    (Algebra.TensorProduct.lift (AlgHom.id K K) (σ : K →ₐ[k] K) fun _ _ => .all _ _).toLinearMap
  have hs : Function.Surjective Φ := by
    have li : LinearIndependent K fun σ : K ≃ₐ[k] K => (σ : K → K) :=
      (linearIndependent_monoidHom K K).comp (fun σ : K ≃ₐ[k] K => (σ : K →* K))
        fun a b h => AlgEquiv.ext fun x => DFunLike.congr_fun h x
    rw [← LinearMap.range_eq_top, eq_top_iff, ← span_flip_eq_top_iff_linearIndependent.2 li, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact ⟨1 ⊗ₜ b, by ext σ; simp [Φ, flip]⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ) (by
    simp [IsGalois.card_aut_eq_finrank, ← Nat.card_eq_fintype_card])).2 hs
  refine (congrArg Function.Bijective (?_ : ⇑Φ = _)).mp ⟨hi, hs⟩
  ext x σ
  induction x with
  | zero => simp
  | tmul a b => simp [Φ]
  | add x y hx hy => simp only [map_add, ← hx, ← hy, Pi.add_apply]

variable {k K}
abbrev sg (σ : K ≃ₐ[k] K) := Spec.map (CommRingCat.ofHom (σ : K →+* K))
omit [FiniteDimensional k K] [IsGalois k K] in
theorem specAut_comp_structureMap (σ : K ≃ₐ[k] K) : sg σ ≫ sp k K = sp k K := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext x; simp
omit [FiniteDimensional k K] [IsGalois k K] in
theorem galoisConj_hom_mul (σ τ : K ≃ₐ[k] K) : sg (σ * τ) = sg σ ≫ sg τ := by
  rw [← Spec.map_comp]; rfl
omit [FiniteDimensional k K] [IsGalois k K] in
theorem specAut_one₂ : sg (1 : K ≃ₐ[k] K) = 𝟙 _ := Spec.map_id _

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
def tw (σ : K ≃ₐ[k] K) : pullback f (sp k K) ⟶ pullback f (sp k K) :=
  pullback.map _ _ _ _ (𝟙 X) (sg σ) (𝟙 _) (by simp) (by rw [Category.comp_id, specAut_comp_structureMap])
omit [FiniteDimensional k K] [IsGalois k K] in
theorem tw_mul (σ τ : K ≃ₐ[k] K) : tw f (σ * τ) = tw f σ ≫ tw f τ := by
  apply pullback.hom_ext <;> simp [tw, pullback.map, galoisConj_hom_mul, pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc]
omit [FiniteDimensional k K] [IsGalois k K] in
theorem tw_one : tw f (1 : K ≃ₐ[k] K) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [tw, pullback.map, specAut_one₂]

theorem desc [IsProper f] [LocallyOfFinitePresentation f] {R : Type} [CommRing R] {n : ℕ}
    (φ : pullback f (sp k K) ⟶ PP R n) [IsAffineHom φ] : ∃ (m : ℕ) (i : X ⟶ PP k m), IsClosedImmersion i := by
  obtain ⟨M, p, q, h1, h2, h3, -, h4, -, m, i, hi, rfl⟩ :=
    Scheme.exists_quotient_isPullback_of_galois_of_finite_action k K (K ≃ₐ[k] K) (MonoidHom.id _) (gal k K) _
      (pullback.snd f (sp k K)) inferInstance inferInstance inferInstance
      (exists_isAffineOpen_forall_mem_of_isAffineHom_proj _ φ) (qp φ _)
      (fun σ => ⟨tw f σ, tw f σ⁻¹, by rw [← tw_mul, mul_inv_cancel, tw_one], by rw [← tw_mul, inv_mul_cancel, tw_one]⟩)
      (tw_one f) (tw_mul f) (fun σ => pullback.lift_snd _ _ _)
  obtain ⟨g, hg, e, -⟩ := exists_unique_eq_pullback_map_of_forall_galois_twist_comp_eq_of_finiteDimensional k K X M f _
    h2.isoPullback.hom h2.isoPullback_hom_snd (fun σ _ => by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, IsPullback.isoPullback_hom_fst]
        exact h1 σ
      · simp [pullback.map, pullback.lift_snd])
  have e' : q = pullback.fst f (sp k K) ≫ g := by
    rw [← h2.isoPullback_hom_fst, e]; exact pullback.lift_fst _ _ _
  have sq : IsPullback (pullback.fst f (sp k K)) (𝟙 _) g q := by
    refine IsPullback.of_bot ?_ (by simp [e']) h2
    rw [Category.id_comp, hg]; exact IsPullback.of_hasPullback _ _
  have : IsIso g := MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms _) sq.flip
    (fpqc' h2) (.infer_property _)
  have : IsProper (g ≫ i) := have : IsProper ((g ≫ i) ≫ ProjSpace.π k m) := by rwa [Category.assoc, hg]
    .of_comp _ (ProjSpace.π k m)
  exact ⟨m, g ≫ i, .of_isPreimmersion _ (g ≫ i).isClosedMap.isClosed_range⟩

end AbelianSurfaceModularity.AbelianVarietyProjective
end
end
section
open CategoryTheory Limits AlgebraicGeometry GoodReductionJacobian
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianVarietyProjective
attribute [local instance] MvPolynomial.gradedAlgebra

theorem sq {X S T U : Scheme.{0}} (f : X ⟶ S) {a : U ⟶ T} {b : T ⟶ S} {c : U ⟶ S} (h : a ≫ b = c) :
    IsPullback (pullback.map f c f b (𝟙 X) a (𝟙 _) (by simp) (by simp [h])) (pullback.snd f c) (pullback.snd f b) a :=
  IsPullback.of_right (by rw [pullback.lift_fst, Category.comp_id, h]; exact .of_hasPullback _ _)
    (pullback.lift_snd _ _ _) (.of_hasPullback f b)

theorem main {k : Type} [Field k] [PerfectField k] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
    (hA : AbelianSchemePropertyBundle k f) : ∃ (m : ℕ) (i : X ⟶ PP k m), IsClosedImmersion i := by
  have := hA.smooth
  have := hA.proper
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let Q := AlgebraicClosure k
  obtain ⟨_, -, n, P, hP⟩ := (hA.baseChange_of_field (sp k Q)).exists_isInvertible_finiteBySections
  let e := (ProjSpace.isPullback_map k Q n).isoPullback
  obtain ⟨L, _, g, h, hg, hf⟩ := exists_intermediateField_finiteDimensional_comp_pullback_map_eq_of_isAlgebraic k Q
    X _ f (ProjSpace.π k n) (P.toProj ≫ e.hom) (by rw [Category.assoc, IsPullback.isoPullback_hom_snd, P.toProj_π])
  have s := IsPullback.of_bot (by
    rw [hg, Category.assoc, IsPullback.isoPullback_hom_snd, P.toProj_π]; exact sq f h) hf.symm (sq (ProjSpace.π k n) h)
  have := IsAffineHom.descendsAlong_surjective_inf_flat_inf_quasiCompact.{0}
  have : IsAffineHom g := MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom) s.flip
    (fpqc' (sq (ProjSpace.π k n) h)) inferInstance
  let K := IntermediateField.normalClosure k L Q
  have : IsGalois k K := {}
  have h' : sp L K ≫ sp k L = sp k K := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  obtain ⟨m, hm⟩ : ∃ m : pullback f (sp k K) ⟶ pullback f (sp k L), IsAffineHom m :=
    ⟨_, MorphismProperty.of_isPullback (sq f h').flip inferInstance⟩
  have : IsAffineHom (pullback.fst (ProjSpace.π k n) (sp k L)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  exact desc (K := K) f (m ≫ g ≫ pullback.fst _ _)

end AbelianVarietyProjective

theorem proj (A : Over (Spec (.of ℚ))) [GrpObj A] (hs : SmoothOfRelativeDimension 2 A.hom)
    (hc : GeometricallyConnected A.hom) (hp : IsProper A.hom) : IsAbelianSurface A := by
  refine ⟨hs, hc, AbelianVarietyProjective.main (f := A.hom) ⟨SmoothOfRelativeDimension.smooth 2 A.hom, hp, fun s => ?_, ?_⟩⟩
  · have := hc.geometrically_connectedSpace (𝟙 _) (𝟙 _) A.hom (IsPullback.id_horiz A.hom)
    rw [show A.hom.base ⁻¹' {s} = Set.univ from Set.eq_univ_of_forall fun x => Subsingleton.elim _ _]
    exact isConnected_univ
  · let : GrpObj (Over.mk A.hom) := ‹GrpObj A›
    exact ⟨relativeGroupLawOfGrpObj ℚ A.hom⟩

end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Filter Polynomial
open scoped MonObj Obj
noncomputable section
namespace AbelianSurfaceModularity

namespace SurfaceTorsionActionComparison

theorem act_eq {A : Over (Spec (.of ℚ))} [GrpObj A] (σ : Γ) (x : Pts A) : AbelianSurfaceDefinitions.gal σ x = act σ x := rfl

theorem isAb {A : Over (Spec (.of ℚ))} [GrpObj A] (h : AbelianSurfaceDefinitions.IsAbelianSurface A) : IsAbelianSurface A :=
  proj A h.smooth h.connected h.proper

theorem not_mem {v : RamanujanSelberg.Pl ℚ} {P : Ideal (𝓞 Qbar)} (hP : P.under (𝓞 ℚ) = v.asIdeal) {n : ℕ}
    (hn : n.Coprime (Ideal.absNorm v.asIdeal)) : (n : 𝓞 Qbar) ∉ P := fun h => by
  have h1 : (n : 𝓞 ℚ) ∈ v.asIdeal := by
    rw [← hP, Ideal.mem_comap]; simpa using h
  have h2 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := Ideal.absNorm_mem _
  have h3 : ((1 : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    rw [← Nat.Coprime.gcd_eq_one hn]
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, ((n.gcd (Ideal.absNorm v.asIdeal) : ℕ) : ℤ) = n * a + Ideal.absNorm v.asIdeal * b :=
      ⟨_, _, Nat.gcd_eq_gcd_ab _ _⟩
    have : ((n.gcd (Ideal.absNorm v.asIdeal) : ℕ) : 𝓞 ℚ) = n * (a : 𝓞 ℚ) + Ideal.absNorm v.asIdeal * (b : 𝓞 ℚ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 ℚ) hab
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_right _ _ h2)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h3))

theorem modular {A : Over (Spec (.of ℚ))} [GrpObj A] (h : Modular A) : AbelianSurfaceDefinitions.Modular A := by
  obtain ⟨S, h1, h2, h3⟩ := h
  refine ⟨S, h1, h2, h3.mono ?_⟩
  rintro v ⟨a, f, ha, hf, H⟩
  refine ⟨a, ha, f, hf, fun n _ hn σ ⟨P, hP, hu, hF⟩ => ?_⟩
  obtain ⟨e, M, i, r, m, c, d⟩ := H P σ n hP hu hF (not_mem hu hn)
  exact ⟨e, M, i, m, fun x => by rw [r]; rfl, c, d⟩

end SurfaceTorsionActionComparison

theorem abelianSurface_definitions_statement_of_internal : S3 → AbelianSurfaceDefinitions.S3 := fun h A _ hA ⟨L, hL, hc⟩ =>
  SurfaceTorsionActionComparison.modular (h A (SurfaceTorsionActionComparison.isAb hA) ⟨L, hL, fun σ hσ τ hτ x hx =>
    hc σ hσ τ hτ x (by obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hx; exact ⟨n, hn, e⟩)⟩)


namespace SurfaceTorsionActionComparison
open MonoidalCategory
variable {S T : Scheme.{0}} (g : T ⟶ S) (A : Over S)

abbrev cu : (Over.map g).obj ((Over.pullback g).obj A) ⟶ A := (Over.mapPullbackAdj g).counit.app A
abbrev pr : (Over.map g).obj ((Over.pullback g).obj A) ⟶ Over.mk g :=
  Over.homMk ((Over.pullback g).obj A).hom (by simp)

abbrev li {W : Over S} (a : W ⟶ A) (b : W ⟶ Over.mk g) : W.left ⟶ pullback A.hom g :=
  pullback.lift (f := A.hom) (g := g) a.left b.left ((Over.w a).trans (Over.w b).symm)

def isL : IsLimit (BinaryFan.mk (cu g A) (pr g A)) :=
  BinaryFan.IsLimit.mk _ (fun {W} a b => Over.homMk (li g A a b) (by
      simpa [li, pullback.lift_snd_assoc] using Over.w b))
    (fun a b => by ext; exact pullback.lift_fst _ _ _) (fun a b => by ext; exact pullback.lift_snd _ _ _)
    (fun a b m h1 h2 => by
      ext1
      apply pullback.hom_ext
      · exact (by simpa using congrArg (·.left) h1 : m.left ≫ pullback.fst A.hom g = a.left).trans
          (pullback.lift_fst _ _ _).symm
      · exact (by simpa using congrArg (·.left) h2 : m.left ≫ pullback.snd A.hom g = b.left).trans
          (pullback.lift_snd _ _ _).symm)

def eI : A ⨯ Over.mk g ≅ (Over.map g).obj ((Over.pullback g).obj A) :=
  (limit.isLimit _).conePointUniqueUpToIso (isL g A)

theorem eI_hom_comp_cu_eq_fst : (eI g A).hom ≫ cu g A = prod.fst :=
  (limit.isLimit _).conePointUniqueUpToIso_hom_comp (isL g A) ⟨.left⟩

theorem eI_hom_comp_pr_eq_snd : (eI g A).hom ≫ pr g A = prod.snd :=
  (limit.isLimit _).conePointUniqueUpToIso_hom_comp (isL g A) ⟨.right⟩

variable [GrpObj A]

abbrev tt : Over.mk g ⟶ (Over.map g).obj (𝟙_ (Over T)) := Over.homMk (𝟙 T) (by simp)

theorem unit_comp_counit_eq : tt g ≫ (Over.map g).map (MonObj.one (X := (Over.pullback g).obj A)) ≫ cu g A = 1 := by
  rw [Functor.obj.η_def, Functor.map_comp, Category.assoc,
    (Over.mapPullbackAdj g).counit_naturality, Hom.one_def]
  simp only [← Category.assoc]
  congr 1
  exact SemiCartesianMonoidalCategory.toUnit_unique _ _

theorem unit_comp_proj_eq : tt g ≫ (Over.map g).map (MonObj.one (X := (Over.pullback g).obj A)) ≫ pr g A = 𝟙 _ := by
  have := Over.w (MonObj.one (X := (Over.pullback g).obj A))
  ext
  simpa using this

theorem psi (f : (Over.pullback g).obj A ⟶ (Over.pullback g).obj A) :
    (Over.mapPullbackAdj g).unit.app _ ≫ (Over.pullback g).map ((Over.map g).map f ≫ cu g A) = f := by
  rw [Functor.map_comp, ← Category.assoc]
  refine (congrArg (· ≫ _) ((Over.mapPullbackAdj g).unit_naturality f)).trans ?_
  simp only [Category.assoc]
  rw [(Over.mapPullbackAdj g).right_triangle_components A, Category.comp_id]

theorem psi_zpow (n : ℤ) : (Over.mapPullbackAdj g).unit.app _ ≫ (Over.pullback g).map (cu g A ^ n) =
    (𝟙 ((Over.pullback g).obj A)) ^ n := by
  have h : (Over.pullback g).map (cu g A ^ n) = (Over.pullback g).map (cu g A) ^ n :=
    map_zpow (Over.pullback g).homMonoidHom (cu g A) n
  rw [h, GrpObj.comp_zpow, (Over.mapPullbackAdj g).right_triangle_components A]

def uOf (f : (Over.pullback g).obj A ⟶ (Over.pullback g).obj A) : A ⨯ Over.mk g ⟶ A :=
  (eI g A).hom ≫ (Over.map g).map f ≫ cu g A

theorem uOf_origin (f : (Over.pullback g).obj A ⟶ (Over.pullback g).obj A) [IsMonHom f] :
    prod.lift 1 (𝟙 _) ≫ uOf g A f = 1 := by
  have hs : prod.lift 1 (𝟙 _) ≫ (eI g A).hom =
      tt g ≫ (Over.map g).map (MonObj.one (X := (Over.pullback g).obj A)) :=
    BinaryFan.IsLimit.hom_ext (isL g A)
      (by
        show (_ ≫ _) ≫ cu g A = (_ ≫ _) ≫ cu g A
        rw [Category.assoc, eI_hom_comp_cu_eq_fst, prod.lift_fst, Category.assoc, unit_comp_counit_eq])
      (by
        show (_ ≫ _) ≫ pr g A = (_ ≫ _) ≫ pr g A
        rw [Category.assoc, eI_hom_comp_pr_eq_snd, prod.lift_snd, Category.assoc, unit_comp_proj_eq])
  rw [uOf, ← Category.assoc, hs]
  simp only [Category.assoc, ← Functor.map_comp_assoc, IsMonHom.one_hom]
  exact unit_comp_counit_eq g A

theorem uOf_ne (f : (Over.pullback g).obj A ⟶ (Over.pullback g).obj A) (n : ℤ)
    (h : f ≠ (𝟙 ((Over.pullback g).obj A)) ^ n) : uOf g A f ≠ prod.fst ^ n := fun e => h <| by
  have h2 : (Over.map g).map f ≫ cu g A = cu g A ^ n := by
    rw [← cancel_epi (eI g A).hom, GrpObj.comp_zpow, eI_hom_comp_cu_eq_fst]
    exact e
  rw [← psi g A f, h2, psi_zpow]

end SurfaceTorsionActionComparison

theorem realEndomorphismSurfaceModularity_imp : RealEndomorphismSurfaceModularity → AbelianSurfaceDefinitions.S4 := fun h A _ hA ⟨L, _, hN, r, f, ⟨_, hf⟩⟩ =>
  SurfaceTorsionActionComparison.modular (h A (SurfaceTorsionActionComparison.isAb hA) ⟨L, _, hN, r, SurfaceTorsionActionComparison.uOf _ A f, SurfaceTorsionActionComparison.uOf_origin _ A f,
    fun n => SurfaceTorsionActionComparison.uOf_ne _ A f n (hf n)⟩)

end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Polynomial IsDedekindDomain
open scoped MonObj Obj
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianSchemeGoodModel

theorem mem_iff (v : RamanujanSelberg.Pl ℚ) (x : ℚ) : x ∈ Localization.subalgebra.ofField ℚ v.asIdeal.primeCompl
    v.asIdeal.primeCompl_le_nonZeroDivisors ↔ x ∈ AbelianSurfaceEndomorphismCase.IntLocalizedAt (pe v) := by
  have h1 : x ∈ AbelianSurfaceEndomorphismCase.IntLocalizedAt (pe v) ↔ v.valuation ℚ x ≤ 1 :=
    Valuation.mem_integer_iff _ _ |>.trans (Rat.HeightOneSpectrum.valuation_equiv_padicValuation v).le_one_iff_le_one.symm
  rw [h1]
  constructor
  · rintro ⟨a, s, hs, rfl⟩
    have hs1 : v.valuation ℚ (algebraMap _ ℚ s) = 1 := le_antisymm (v.valuation_le_one s)
      (not_lt.1 fun h => hs ((v.valuation_lt_one_iff_mem s).1 h))
    rw [map_mul, map_inv₀, hs1, inv_one, mul_one]
    exact v.valuation_le_one a
  · intro h
    refine ⟨(x.num : 𝓞 ℚ), (x.den : 𝓞 ℚ), Rat.valuation_le_one_iff_den.1 h, ?_⟩
    simp only [map_intCast, map_natCast]
    rw [← div_eq_mul_inv, Rat.num_div_den]

def eqv (v : RamanujanSelberg.Pl ℚ) : IntegersLocalizedAtPrime v ≃+* AbelianSurfaceEndomorphismCase.IntLocalizedAt (pe v) where
  toFun x := ⟨x.1, (mem_iff v _).1 x.2⟩
  invFun x := ⟨x.1, (mem_iff v _).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem good_iff (A : Over (Spec (.of ℚ))) [GrpObj A] (v : RamanujanSelberg.Pl ℚ) : Good A v ↔ AbelianSurfaceEndomorphismCase.Good A (pe v) := by
  constructor
  · intro h
    obtain ⟨X, g, h1, h2, h3, i, hi⟩ := gd (eqv v) (algebraMap _ ℚ) (AbelianSurfaceEndomorphismCase.IntLocalizedAt (pe v)).subtype (RingHom.ext fun _ => rfl) h
    exact ⟨X, g, i, ⟨h1, h2, h3⟩, hi⟩
  · rintro ⟨X, g, i, ⟨h1, h2, h3⟩, hi⟩
    exact gd (eqv v).symm (AbelianSurfaceEndomorphismCase.IntLocalizedAt (pe v)).subtype (algebraMap _ ℚ) (RingHom.ext fun _ => rfl) ⟨X, g, h1, h2, h3, i, hi⟩

theorem good_iff' (A : Over (Spec (.of ℚ))) [GrpObj A] (p : Nat.Primes) : Good A (pe.symm p) ↔ AbelianSurfaceEndomorphismCase.Good A p := by
  simpa using good_iff A (pe.symm p)

theorem hN (p : Nat.Primes) : Ideal.absNorm (pe.symm p).asIdeal = (p : ℕ) := by
  rw [nrm', Equiv.apply_symm_apply]

theorem frobPoly {A : Over (Spec (.of ℚ))} [GrpObj A] {p : Nat.Primes} {f : ℤ[X]}
    (H : ∀ (P : Ideal (𝓞 Qbar)) (σ : Γ) (n : ℕ), P.IsPrime → P.under (𝓞 ℚ) = (pe.symm p).asIdeal →
      (∀ x, σ • x - x ^ Ideal.absNorm (pe.symm p).asIdeal ∈ P) → (n : 𝓞 Qbar) ∉ P → HasCharpoly A n σ f) :
    AbelianSurfaceEndomorphismCase.IsFrobPoly A p f := by
  intro n hn
  have mk : ∀ (P : Ideal (𝓞 Qbar)) (σ : Γ), P.IsPrime → ((p : ℕ) : 𝓞 Qbar) ∈ P →
      (∀ x : 𝓞 Qbar, σ • x - x ^ (p : ℕ) ∈ P) → HasCharpoly A n σ f := fun P σ h1 h2 h3 =>
    H P σ n h1 (under_eq h1 h2) (by rwa [hN]) (SurfaceTorsionActionComparison.not_mem (under_eq h1 h2) (by rwa [hN]))
  obtain ⟨P, σ, h1, h2, h3⟩ := frob p
  obtain ⟨ψ, M, i, r, m, -, -⟩ := mk P σ h1 h2 h3
  refine ⟨ψ, i, m, fun x => by rw [r]; rfl, fun τ ⟨Q, q1, q2, q3⟩ N hM => ?_⟩
  obtain ⟨e, M', i', r', m', a, c⟩ := mk Q τ q1 q2 q3
  rw [← c]
  exact cp ψ e i i' m m' (r.trans r'.symm) (act τ) N M' hM a

theorem hyp {A : Over (Spec (.of ℚ))} [GrpObj A] (hc : AbelianSurfaceEndomorphismCase.CommutingTorsion A ∨ AbelianSurfaceEndomorphismCase.BigRealEnd A) :
    PotentiallyAbelian A ∨ EndRealNeInt A := by
  rcases hc with ⟨L, hL, h⟩ | ⟨g, hg, hn⟩
  · refine .inl ⟨L, hL, fun σ hσ τ hτ x hx => ?_⟩
    obtain ⟨n, h0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
    exact h σ τ ((IntermediateField.mem_fixingSubgroup_iff L σ).1 hσ)
      ((IntermediateField.mem_fixingSubgroup_iff L τ).1 hτ) x n h0 e
  · exact .inr ⟨SurfaceTorsionActionComparison.uOf _ A g, SurfaceTorsionActionComparison.uOf_origin _ A g, fun n => SurfaceTorsionActionComparison.uOf_ne _ A g n (hn n)⟩

theorem q_eq (v : RamanujanSelberg.Pl ℚ) : RamanujanSelberg.q v = ((pe v : ℕ) : ℝ) := by
  rw [RamanujanSelberg.q, nrm']

end AbelianSchemeGoodModel
open AbelianSchemeGoodModel

theorem endomorphismCase_statement_of_final : Final → AbelianSurfaceEndomorphismCase.Statement := fun F A _ hA hc => by
  obtain ⟨hT, S, f, h1, h2, h3, h4, L, hL, hP⟩ := F A ⟨hA.smooth, hA.proper, hA.conn⟩ (hyp hc)
  refine ⟨?_, S, fun p => f (pe.symm p), h1, h2, h3, ?_, L, hL, fun s hs => ?_⟩
  · refine (hT.preimage pe.symm.injective.injOn).subset fun p hp => ?_
    exact fun h => hp ((good_iff' A p).1 h)
  · intro p hp
    have hv : pe.symm p ∉ {v | ¬ Good A v} := not_not.2 ((good_iff' A p).2 hp)
    obtain ⟨a, ha, hf, H⟩ := h4 _ hv
    refine ⟨frobPoly H, fun w hw => ?_⟩
    obtain rfl : w = pe.symm p := by
      rw [Equiv.eq_symm_apply]; exact Subtype.ext ((nrm' w).symm.trans hw)
    rw [q_eq, Equiv.apply_symm_apply] at hf
    exact ⟨a, ha, roots_eq hf⟩
  · let E : {v // v ∉ {v | ¬ Good A v}} ≃ {p // AbelianSurfaceEndomorphismCase.Good A p} :=
      pe.subtypeEquiv fun v => by simpa using good_iff A v
    refine (E.hasProd_iff).1 ?_
    convert hP s hs using 2 with v
    obtain ⟨v, hv⟩ := v
    obtain ⟨a, -, hf, -⟩ := h4 v hv
    rw [euler hf]
    simp [E, AbelianSurfaceEndomorphismCase.eulerFactor, q_eq]

end AbelianSurfaceModularity
end
end
