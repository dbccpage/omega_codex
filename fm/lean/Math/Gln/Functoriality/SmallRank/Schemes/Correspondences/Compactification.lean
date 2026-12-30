import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.FiniteQuotientQuasiProjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Proj.BasicOpenCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.CocyclePullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Immersions.QuasiProjectiveFromCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Projective.SegreEmbedding
import Gln.Functoriality.SmallRank.Statements.VanishingBelowMiddleDegree.Statement
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
namespace MiddleDegreeVanishing
namespace FiniteOverQuasiProjective
attribute [local instance] MvPolynomial.gradedAlgebra

theorem compact_of_immersion {O : Type} [CommRing O] [IsNoetherianRing O] {M : Scheme.{0}} {n : ℕ}
    (ι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O)) [IsImmersion ι] : CompactSpace M := by
  let P := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O)
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π O n)
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (ProjSpace.π O n)
  haveI : IsNoetherian P := {}
  have hc : IsCompact (Set.range ι) := TopologicalSpace.NoetherianSpace.isCompact _
  rw [← Set.image_univ, ← ι.isEmbedding.isCompact_iff] at hc
  exact ⟨hc⟩

theorem exists_fin_cover {X : Scheme.{0}} [CompactSpace X] (U : X → X.Opens) (hU : ∀ x, x ∈ U x) :
    ∃ (r : ℕ) (c : Fin r → X), (⨆ i, U (c i)) = ⊤ := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hU x⟩)
  refine ⟨t.card, fun i => (t.equivFin.symm i).1, ?_⟩
  apply top_le_iff.mp
  intro y _
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ y))
  obtain ⟨hxt, hyx⟩ := Set.mem_iUnion.mp hx
  exact Opens.mem_iSup.mpr ⟨t.equivFin ⟨x, hxt⟩, by simpa using hyx⟩

theorem exists_cover_cocycle {O : Type} [CommRing O] [IsNoetherianRing O] {M : Scheme.{0}} {n : ℕ}
    (ι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O)) [IsImmersion ι] :
    ∃ (r : ℕ) (U : Fin r → M.Opens) (w : ∀ i j : Fin r, Γ(M, U i)),
      (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ ∧
      (∀ i, w i i = 1) ∧
      (∀ i j k : Fin r,
        M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i k) =
          M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i j) *
            M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (w j k)) ∧
      (∀ i j : Fin r, M.basicOpen (w i j) = U i ⊓ U j) := by
  classical
  haveI : CompactSpace M := compact_of_immersion ι
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O
  have hA1 : ∀ x : M, ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) O), F ∈ A d ∧ 0 < d ∧
      x ∈ ι ⁻¹ᵁ Proj.basicOpen A F ∧ IsAffineOpen (ι ⁻¹ᵁ Proj.basicOpen A F) := by
    intro x
    obtain ⟨d, F, hFd, hd, hS, isAffineOpen_coverInter, -⟩ :=
      AlgebraicGeometry.exists_mem_isAffineOpen_isClosedImmersion_morphismRestrict_basicOpen_of_isImmersion_proj A ι {x}
    exact ⟨d, F, hFd, hd, hS x (Finset.mem_singleton_self x), isAffineOpen_coverInter⟩
  choose d F hFd hd hmem isAffineOpen_coverInter using hA1
  obtain ⟨r, c, hcov⟩ := exists_fin_cover (fun x => ι ⁻¹ᵁ Proj.basicOpen A (F x)) hmem
  let D : ℕ := ∏ i : Fin r, d (c i)
  have hDpos : 0 < D := Finset.prod_pos fun i _ => hd (c i)
  have hdvd : ∀ i : Fin r, d (c i) ∣ D := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let e : Fin r → ℕ := fun i => D / d (c i)
  have he : ∀ i, e i * d (c i) = D := fun i => Nat.div_mul_cancel (hdvd i)
  have hepos : ∀ i, 0 < e i := fun i => Nat.div_pos (Nat.le_of_dvd hDpos (hdvd i)) (hd (c i))
  let G : Fin r → MvPolynomial (Fin (n + 1)) O := fun i => F (c i) ^ e i
  have hG : ∀ i, G i ∈ A D := by
    intro i
    have := SetLike.pow_mem_graded (e i) (hFd (c i))
    rwa [smul_eq_mul, he i] at this
  have hGF : ∀ i, Proj.basicOpen A (G i) = Proj.basicOpen A (F (c i)) := fun i =>
    Proj.basicOpen_pow A _ _ (hepos i)
  obtain ⟨v, -, hv1, hv2, hv3⟩ :=
    AlgebraicGeometry.Proj.exists_cocycle_basicOpen_eq_inf_of_mem_of_pos A hDpos G hG
  obtain ⟨hu1, hu2, hu3⟩ :=
    AlgebraicGeometry.Scheme.Hom.app_cocycle_and_basicOpen_app_eq_inf_of_basicOpen_eq_inf ι
      (fun i => Proj.basicOpen A (G i)) v hv1 hv2 hv3
  refine ⟨r, fun i => ι ⁻¹ᵁ Proj.basicOpen A (G i), fun i j => ι.app _ (v i j), ?_, ?_, hu1, hu2, hu3⟩
  · intro i
    show IsAffineOpen (ι ⁻¹ᵁ Proj.basicOpen A (G i))
    rw [hGF i]
    exact isAffineOpen_coverInter (c i)
  · show (⨆ i, ι ⁻¹ᵁ Proj.basicOpen A (G i)) = ⊤
    rw [show (⨆ i, ι ⁻¹ᵁ Proj.basicOpen A (G i)) = ⨆ i, ι ⁻¹ᵁ Proj.basicOpen A (F (c i)) from
      iSup_congr fun i => by rw [hGF i]]
    exact hcov

theorem immersion_of_finite {O : Type} [CommRing O] [IsNoetherianRing O] {Z M : Scheme.{0}}
    (πM : M ⟶ Spec (CommRingCat.of O)) (ζ : Z ⟶ M) [IsFinite ζ]
    (hM : ∃ (n : ℕ) (ι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O)),
      IsImmersion ι ∧ ι ≫ ProjSpace.π O n = πM) :
    ∃ (n : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O)),
      IsImmersion ι ∧ ι ≫ ProjSpace.π O n = ζ ≫ πM := by
  classical
  obtain ⟨n, ι, hι, hιπ⟩ := hM
  haveI : IsImmersion ι := hι
  obtain ⟨r, U, w, hUaff, hUcov, hw1, hw2, hw3⟩ := exists_cover_cocycle ι
  obtain ⟨hw1', hw2', hw3'⟩ :=
    AlgebraicGeometry.Scheme.Hom.app_cocycle_and_basicOpen_app_eq_inf_of_basicOpen_eq_inf ζ U w hw1 hw2 hw3
  haveI : LocallyOfFiniteType ι := by
    rw [← ι.liftCoborder_ι]; infer_instance
  haveI : LocallyOfFiniteType πM := by
    rw [← hιπ]; infer_instance
  haveI : LocallyOfFiniteType (ζ ≫ πM) := inferInstance
  have hVaff : ∀ i : Fin r, IsAffineOpen (ζ ⁻¹ᵁ U i) := fun i => (hUaff i).preimage ζ
  have hVcov : (⨆ i, ζ ⁻¹ᵁ U i) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hUcov, Scheme.Hom.preimage_top]
  exact AlgebraicGeometry.Scheme.exists_isImmersion_proj_of_affineCover_cocycle_basicOpen_eq_of_locallyOfFiniteType
    O Z (ζ ≫ πM) r (fun i => ζ ⁻¹ᵁ U i) hVaff hVcov (fun i j => ζ.app (U i) (w i j)) hw1' hw2' hw3'

theorem finite_product {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (a : ℕ) (GX : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) R)) [IsFinite GX]
    (hGX : GX ≫ ProjSpace.π R a = f)
    (b : ℕ) (GY : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (b + 1)) R)) [IsFinite GY]
    (hGY : GY ≫ ProjSpace.π R b = g) :
    ∃ (K : ℕ) (GP : pullback f g ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (K + 1)) R)),
      IsFinite GP ∧ GP ≫ ProjSpace.π R K = pullback.fst f g ≫ f := by
  obtain ⟨K, ι, -, hι, hιπ⟩ :=
    AlgebraicGeometry.exists_isClosedImmersion_projSpace_pullback_of_isClosedImmersion
      (ProjSpace.π R a) (ProjSpace.π R b) a (𝟙 _) inferInstance (Category.id_comp _) b (𝟙 _) inferInstance
      (Category.id_comp _)
  haveI := hι
  let m : pullback f g ⟶ pullback (ProjSpace.π R a) (ProjSpace.π R b) :=
    pullback.map f g (ProjSpace.π R a) (ProjSpace.π R b) GX GY (𝟙 _)
      ((Category.comp_id _).trans hGX.symm) ((Category.comp_id _).trans hGY.symm)
  have hm : IsFinite m :=
    MorphismProperty.pullbackMap (P := @IsFinite) inferInstance inferInstance hGX.symm hGY.symm
  refine ⟨K, m ≫ ι, inferInstance, ?_⟩
  change (pullback.map f g (ProjSpace.π R a) (ProjSpace.π R b) GX GY (𝟙 _)
      ((Category.comp_id _).trans hGX.symm) ((Category.comp_id _).trans hGY.symm) ≫ ι) ≫ ProjSpace.π R K =
    pullback.fst f g ≫ f
  rw [Category.assoc, hιπ, ← Category.assoc, pullback.lift_fst, Category.assoc, hGX]

end FiniteOverQuasiProjective
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
structure CorrespondenceBaseChange₂ {C X X' : SmallScheme₂} (d₁ d₂ : C ⟶ X) (b : X' ⟶ X) where
  C' : SmallScheme₂
  bC : C' ⟶ C
  c₁ : C' ⟶ X'
  c₂ : C' ⟶ X'
  sq₂ : IsPullback bC c₂ d₂ b
  w₁ : c₁ ≫ b = bC ≫ d₁
def CohomVanishingAlgClosedBase (Λ : Type) [Field Λ] (l : ℕ) : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n : ℕ)
  (A : SmoothAmbientOverTrait O K n) (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] (w : ι → AutomorphyLiftingStatement.Pl E) (G : ∀ v, Geo A (w v))
  (K' : Type) [Field K'] [IsAlgClosed K'] (σ : K →+* K') (X' : SmallScheme₂) (f' : X' ⟶ Sp K') (b' : X' ⟶ A.Xe)
  (c : ∀ v j, CorrespondenceBaseChange₂ ((G v).T j).d₁ ((G v).T j).d₂ b'), IsPullback b' f' A.fe (specMapOfRingHom₂ σ) →
  (∀ v j, (c v j).c₁ ≫ f' = (c v j).c₂ ≫ f') →
  IsUnit (l : O) → Stab G → (∀ b : ℤ, Function.Injective (puL Λ A.i b)) →
  (∀ ⦃Y₀ : SmallScheme₂⦄ (i : Y₀ ⟶ A.Xs) [IsClosedImmersion i], Set.range i = ⋃ v, (G v).Y →
    ∀ b : ℤ, b < n → Function.Injective (puL Λ i b)) →
  ∃ N : ℕ, ∀ b : ℤ, b < n → ∀ (R : Type) [CommRing R] (ρ : R →+* Module.End Λ (EtaleHypercohomology (done Λ X') b)) (t : ι → ℕ → R),
    (∀ v, t v 0 = 1) → (∀ v j, 1 ≤ j → j ≤ 4 → IsHecke Λ (c v j).c₁ (c v j).c₂ b (ρ (t v j))) →
    ρ ((∏ v, genericHeckeElement₃ (UnitarySimilitudeShimura.qw (w v)) (t v)) ^ N) = 0
def ProdAt {H 𝒢 : Type} [Group H] [Group 𝒢] (j : H →* 𝒢) (KH : Subgroup H) (K : Subgroup 𝒢) : Prop :=
  (∀ h, j h ∈ K ↔ h ∈ KH) ∧ ∀ x ∈ K, ∃ k ∈ KH, ∀ h, Commute (x * (j k)⁻¹) (j h)
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
structure UnitarySimilitudeLevelData : Type 1 where
  Γ : Type
  𝒢 : Type
  [gΓ : Group Γ]
  [g𝒢 : Group 𝒢]
  ι : Γ →* 𝒢
  e : UUq F →* Γ
  ε : UUa F →* 𝒢
  e_inj : Function.Injective e
  ε_inj : Function.Injective ε
  nrm : ε.range.Normal
  sq : ∀ γ, ι (e γ) = ε (unitaryRationalToAdelic F γ)
  K : ℕ → Subgroup 𝒢
  rat : ∀ n γ, ∀ k ∈ K n, ι γ * k ∈ ε.range → γ ∈ e.range
  cof : ∀ (J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv F w))) (m : ℕ), IsLev J → 0 < m →
    ∃ (J' : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv F w))) (n : ℕ), IsLev J' ∧ 0 < n ∧ m ∣ n ∧
      unitaryProductLevel₃ J' ≤ unitaryProductLevel₃ J ∧ (∀ k ∈ unitaryProductLevel₃ J, ∀ x ∈ unitaryProductLevel₃ J', k * x * k⁻¹ ∈ unitaryProductLevel₃ J') ∧
      ((unitaryProductLevel₃ J').subgroupOf (unitaryProductLevel₃ J)).FiniteIndex ∧ (K n).comap ε ≤ unitaryProductLevel₃ J' ∧
      (∀ k ∈ unitaryProductLevel₃ J', ∀ x ∈ (K n).comap ε, k * x * k⁻¹ ∈ (K n).comap ε) ∧
      (((K n).comap ε).subgroupOf (unitaryProductLevel₃ J')).FiniteIndex
  prd : ∀ n, 0 < n → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → ∀ (w : Pl F) (j : GL (Fin 4) (Fv F w) →* UUa F),
    (ℓ : 𝓞 F) ∈ w.asIdeal → UnitaryLift.cP w ≠ w → IsUnitaryLocalEmbedding w j → ProdAt (ε.comp j) (UnitarySimilitudeShimura.KOs w 4) (K n)
attribute [instance] UnitarySimilitudeLevelData.gΓ UnitarySimilitudeLevelData.g𝒢
variable {F}
instance (g : UnitarySimilitudeLevelData F) (n : ℕ) : MulAction g.Γ (g.𝒢 ⧸ g.K n) := MulAction.compHom _ g.ι
structure UniformisedComplexVariety₂ (g : UnitarySimilitudeLevelData F) (n : ℕ) : Type 1 where
  X : SmallScheme₂
  Xb : SmallScheme₂
  j : X ⟶ Xb
  [op : IsOpenImmersion j]
  f : Xb ⟶ Sp ℂ
  [sm : SmoothOfRelativeDimension (2 * Module.finrank ℚ F) (j ≫ f)]
  proj : IsProj f
  D : Type
  [top : TopologicalSpace D]
  [act : MulAction g.Γ D]
  cell : Nonempty (D ≃ₜ (Fin (2 * (2 * Module.finrank ℚ F)) → ℝ))
  ori : UniformisedCohomology.Orient g.Γ D
  u : D → g.𝒢 ⧸ g.K n → UniformisedCohomology.Pts (j ≫ f)
  unif : UniformisedCohomology.Unif (j ≫ f) g.Γ D (g.𝒢 ⧸ g.K n) u
attribute [instance] UniformisedComplexVariety₂.op UniformisedComplexVariety₂.sm UniformisedComplexVariety₂.top UniformisedComplexVariety₂.act
def UniformisedComplexVariety₂.IsHeckeCorrespondence {g : UnitarySimilitudeLevelData F} {n : ℕ} (V : UniformisedComplexVariety₂ g n) (δ : g.𝒢) {C : SmallScheme₂} (c₁ c₂ : C ⟶ V.X) : Prop :=
  IsFinite c₁ ∧ Etale c₁ ∧ IsFinite c₂ ∧ Etale c₂ ∧ ∃ (h : c₂ ≫ V.j ≫ V.f = c₁ ≫ V.j ≫ V.f) (S' : Type)
    (_ : MulAction g.Γ S') (m : g.𝒢 → S') (π₁ π₂ : S' →[g.Γ] (g.𝒢 ⧸ g.K n)) (u' : V.D → S' → UniformisedCohomology.Pts (c₁ ≫ V.j ≫ V.f)),
    Function.Surjective m ∧ (∀ x x', m x = m x' ↔ x⁻¹ * x' ∈ g.K n ∧ δ⁻¹ * (x⁻¹ * x') * δ ∈ g.K n) ∧
    (∀ x, π₁ (m x) = (x * δ : g.𝒢)) ∧ (∀ x, π₂ (m x) = (x : g.𝒢)) ∧ UniformisedCohomology.Unif (c₁ ≫ V.j ≫ V.f) g.Γ V.D S' u' ∧
    (∀ x s, (u' x s).map c₁ rfl = V.u x (π₁ s)) ∧ ∀ x s, (u' x s).map c₂ h = V.u x (π₂ s)
def Pack : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], HasImagQuadraticSplitAtTwo F → UnitaryLift.Unr F → ∃ g : UnitarySimilitudeLevelData F,
  ∀ (p : ℕ) [Fact p.Prime], ∃ m : ℕ, 0 < m ∧ ∀ n, 0 < n → m ∣ n → ∃ (V : UniformisedComplexVariety₂ g n) (bad : Finset ℕ),
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → SplitsCompletelyIn F ℓ →
  ∀ (ι : Type) [Fintype ι] (w : ι → Pl F) (j : ∀ v, GL (Fin 4) (Fv F (w v)) →* UUa F), Reps ℓ w →
  (∀ v, IsUnitaryLocalEmbedding (w v) (j v)) →
  ∃ (O K : Type) (_ : CommRing O) (_ : Field K) (_ : Algebra O K) (_ : Trait O K)
    (A : SmoothAmbientOverTrait O K (2 * Module.finrank ℚ F)) (G : ∀ v, Geo A (w v)) (σ : K →+* ℂ) (b' : V.X ⟶ A.Xe)
    (c : ∀ v i, CorrespondenceBaseChange₂ ((G v).T i).d₁ ((G v).T i).d₂ b'), IsPullback b' (V.j ≫ V.f) A.fe (specMapOfRingHom₂ σ) ∧
    IsUnit (p : O) ∧ Stab G ∧ (∀ b : ℤ, Function.Injective (puL (ZMod p) A.i b)) ∧
    (∀ ⦃Y₀ : SmallScheme₂⦄ (i : Y₀ ⟶ A.Xs) [IsClosedImmersion i], Set.range i = ⋃ v, (G v).Y →
      ∀ b : ℤ, b < (2 * Module.finrank ℚ F : ℕ) → Function.Injective (puL (ZMod p) i b)) ∧
    (∀ v i, (c v i).c₁ ≫ V.j ≫ V.f = (c v i).c₂ ≫ V.j ≫ V.f) ∧
    ∀ v i, 1 ≤ i → i ≤ 4 → ∃ δ, IsMinusculeDiagonal₂ (w v) i δ ∧ V.IsHeckeCorrespondence (g.ε (j v δ)) (c v i).c₁ (c v i).c₂
end MiddleDegreeVanishing
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
def UnitaryLevelProductDecomposition : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F],
  (∀ w : Pl F, UnitarySimilitudeShimura.KOs w 4 = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ∧
  (∀ (J : ∀ w : Pl F, Subgroup (GL (Fin 4) (Fv F w))) (w : Pl F) (j : GL (Fin 4) (Fv F w) →* UUa F),
    J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4) → J (UnitaryLift.cP w) = SymplecticTransfer.IntegralGLSubgroup _ (Fin 4) → UnitaryLift.cP w ≠ w → IsUnitaryLocalEmbedding w j →
    ProdAt j (UnitarySimilitudeShimura.KOs w 4) (unitaryProductLevel₃ J)) ∧
  ∀ (w w' : Pl F) (j : GL (Fin 4) (Fv F w) →* UUa F) (j' : GL (Fin 4) (Fv F w') →* UUa F), IsUnitaryLocalEmbedding w j → IsUnitaryLocalEmbedding w' j' →
    w' ≠ w → w' ≠ UnitaryLift.cP w → ∀ a b, Commute (j a) (j' b)
def OrbFin : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (i : ℕ) (δ : GL (Fin 4) (Fv E w)), IsMinusculeDiagonal₂ w i δ →
  (MulAction.orbit (UnitarySimilitudeShimura.KOs w 4) (δ : GL (Fin 4) (Fv E w) ⧸ UnitarySimilitudeShimura.KOs w 4)).Finite
def VanOf : Prop := Pack → (∀ (p : ℕ) [Fact p.Prime], CohomVanishingAlgClosedBase (ZMod p) p) → UniformisedCohomology.Main → ActPush → ActLoc → HsLevel → SimKer →
  HeckeActionOnGroupCohomology → SumFib → HeckeCoefficientChange → UnitaryLevelProductDecomposition → OrbFin → Van
end MiddleDegreeVanishing
end
end
section
open NumberField
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
namespace IdealConjugateAction

theorem ideal_map {S A B : Type} [CommRing S] [Group A] [Group B] (f : A →* B) {KA : Subgroup A}
    {KB : Subgroup B} (h : ∀ k ∈ KA, f k ∈ KB) {x : MonoidAlgebra S A} (hx : x ∈ (Level.triv S KA).ideal) :
    MonoidAlgebra.mapDomainRingHom S f x ∈ (Level.triv S KB).ideal := by
  have : (Level.triv S KA).ideal ≤ (Level.triv S KB).ideal.comap (MonoidAlgebra.mapDomainRingHom S f) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    refine Ideal.subset_span ⟨⟨f k, h k k.2⟩, ?_⟩
    show _ = MonoidAlgebra.mapDomainRingHom S f _
    rw [map_sub]
    simp [Level.triv]
    rfl
  exact this hx

theorem ideal_coef {S S' A : Type} [CommRing S] [CommRing S'] [Group A] (φ : S →+* S') {K : Subgroup A}
    {x : MonoidAlgebra S A} (hx : x ∈ (Level.triv S K).ideal) :
    MonoidAlgebra.mapRingHom A φ x ∈ (Level.triv S' K).ideal := by
  have : (Level.triv S K).ideal ≤ (Level.triv S' K).ideal.comap (MonoidAlgebra.mapRingHom A φ) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    refine Ideal.subset_span ⟨k, ?_⟩
    show _ = MonoidAlgebra.mapRingHom A φ _
    rw [map_sub]
    simp [Level.triv]
    exact (map_one φ).symm
  exact this hx

theorem dbl_map {S A B H : Type} [CommRing S] [Group A] [Group B] [Group H] (f : A →* B) (j : H →* A)
    (KH : Subgroup H) (δ : H) (hO : (MulAction.orbit KH (δ : H ⧸ KH)).Finite) :
    MonoidAlgebra.mapDomainRingHom S f (dbl S j KH δ) = dbl S (f.comp j) KH δ := by
  unfold dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hO, finsum_mem_eq_finite_toFinset_sum _ hO, map_sum]
  simp

theorem dbl_coef {S S' A H : Type} [CommRing S] [CommRing S'] [Group A] [Group H] (φ : S →+* S') (j : H →* A)
    (KH : Subgroup H) (δ : H) (hO : (MulAction.orbit KH (δ : H ⧸ KH)).Finite) :
    MonoidAlgebra.mapRingHom A φ (dbl S j KH δ) = dbl S' j KH δ := by
  unfold dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hO, finsum_mem_eq_finite_toFinset_sum _ hO, map_sum]
  simp

theorem mapDomain_comp {S A B C : Type} [CommRing S] [Group A] [Group B] [Group C] (f : A →* B) (g : B →* C)
    (x : MonoidAlgebra S A) :
    MonoidAlgebra.mapDomain (g.comp f) x = MonoidAlgebra.mapDomain g (MonoidAlgebra.mapDomain f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, ha, hb]
  | single h c => simp [MonoidAlgebra.mapDomain_single]

theorem prodAt_comap {H A B : Type} [Group H] [Group A] [Group B] {j : H →* A} {ε : A →* B}
    (hε : Function.Injective ε) {KH : Subgroup H} {K : Subgroup B} (h : ProdAt (ε.comp j) KH K) :
    ProdAt j KH (K.comap ε) := by
  refine ⟨fun x => h.1 x, fun x hx => ?_⟩
  obtain ⟨k, hk, hc⟩ := h.2 (ε x) hx
  refine ⟨k, hk, fun y => ?_⟩
  have e := (hc y).eq
  show x * (j k)⁻¹ * j y = j y * (x * (j k)⁻¹)
  apply hε
  simpa [map_mul, map_inv] using e

theorem prod_pi {ι B : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ v, Group (H v)] [Group B]
    (J : (∀ v, H v) →* B) (j : ∀ v, H v →* B) (hJ : ∀ v h, J (Pi.mulSingle v h) = j v h)
    (KH : ∀ v, Subgroup (H v)) (K : Subgroup B) (hP : ∀ v, ProdAt (j v) (KH v) K) :
    (∀ k ∈ Subgroup.pi Set.univ KH, J k ∈ K) ∧
      ∀ x ∈ K, ∃ k ∈ Subgroup.pi Set.univ KH, ∀ h, Commute (x * (J k)⁻¹) (J h) := by
  have h1 : ∀ k ∈ Subgroup.pi Set.univ KH, J k ∈ K := fun k hk =>
    Subgroup.pi_mem_of_mulSingle_mem (H := K.comap J) k fun v => by
      rw [Subgroup.mem_comap, hJ]; exact ((hP v).1 _).2 (hk v trivial)
  refine ⟨h1, fun x hx => ?_⟩
  choose k hk hc using fun v => (hP v).2 x hx
  refine ⟨k, fun v _ => hk v, fun h => ?_⟩
  have hv : ∀ v y, Commute (x * (J k)⁻¹) (j v y) := by
    intro v y
    obtain ⟨k', hk'⟩ : ∃ k' : ∀ u, H u, k' = Function.update k v 1 := ⟨_, rfl⟩
    have e : k = k' * Pi.mulSingle v (k v) := by
      funext u; by_cases hu : u = v
      · subst hu; simp [hk']
      · simp [hk', hu]
    have hc' : Commute k' (Pi.mulSingle v y) := by
      show k' * _ = _ * k'
      funext u; by_cases hu : u = v
      · subst hu; simp [hk']
      · simp [hk', hu]
    have hc'' := hc'.map J
    rw [hJ] at hc''
    rw [e, map_mul, mul_inv_rev, hJ, ← mul_assoc]
    exact (hc v y).mul_left hc''.inv_left
  have : h ∈ (Subgroup.centralizer {x * (J k)⁻¹}).comap J :=
    Subgroup.pi_mem_of_mulSingle_mem h fun v => by
      rw [Subgroup.mem_comap, hJ, Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact (hv v (h v)).eq
  exact Subgroup.mem_centralizer_iff.1 this _ rfl

theorem comm_mod {S H B : Type} [CommRing S] [Group H] [Group B] (J : H →* B) (KH : Subgroup H)
    (K' K : Subgroup B) (h1 : ∀ k ∈ KH, J k ∈ K') (h2 : ∀ x ∈ K, ∃ k ∈ KH, ∀ h, Commute (x * (J k)⁻¹) (J h))
    {y : MonoidAlgebra S H} (hy : y ∈ (Level.triv S KH).hecke) {k : B} (hk : k ∈ K) :
    MonoidAlgebra.single k (1 : S) * MonoidAlgebra.mapDomain J y -
      MonoidAlgebra.mapDomain J y * MonoidAlgebra.single k 1 ∈ (Level.triv S K').ideal := by
  obtain ⟨k₀, hk₀, hc⟩ := h2 k hk
  have hcomm : ∀ z : MonoidAlgebra S H, MonoidAlgebra.single (k * (J k₀)⁻¹) (1 : S) * MonoidAlgebra.mapDomain J z =
      MonoidAlgebra.mapDomain J z * MonoidAlgebra.single (k * (J k₀)⁻¹) 1 := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, mul_add, add_mul, ha, hb]
    | single h c => rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, (hc h).eq, one_mul, mul_one]
  have hg : MonoidAlgebra.single k₀ (1 : S) - 1 ∈ (Level.triv S KH).ideal :=
    Ideal.subset_span ⟨⟨k₀, hk₀⟩, by simp [Level.triv, MonoidAlgebra.one_def]; rfl⟩
  have hA := ideal_map (S := S) J h1 ((show ∀ x ∈ (Level.triv S KH).ideal, x * y ∈ (Level.triv S KH).ideal from hy) _ hg)
  rw [map_mul, map_sub, map_one] at hA
  have hgen : MonoidAlgebra.single (J k₀) (1 : S) - 1 ∈ (Level.triv S K').ideal :=
    Ideal.subset_span ⟨⟨J k₀, h1 k₀ hk₀⟩, by simp [Level.triv, MonoidAlgebra.one_def]; rfl⟩
  have hB := Ideal.mul_mem_left _ (MonoidAlgebra.mapDomain J y) hgen
  have e : MonoidAlgebra.single k (1 : S) = MonoidAlgebra.single (k * (J k₀)⁻¹) 1 * MonoidAlgebra.single (J k₀) 1 := by
    rw [MonoidAlgebra.single_mul_single, mul_one, inv_mul_cancel_right]
  have key : MonoidAlgebra.single k (1 : S) * MonoidAlgebra.mapDomain J y -
      MonoidAlgebra.mapDomain J y * MonoidAlgebra.single k 1 = MonoidAlgebra.single (k * (J k₀)⁻¹) 1 *
      ((MonoidAlgebra.single (J k₀) (1 : S) - 1) * MonoidAlgebra.mapDomain J y -
        MonoidAlgebra.mapDomain J y * (MonoidAlgebra.single (J k₀) 1 - 1)) := by
    rw [e, ← mul_assoc (MonoidAlgebra.mapDomain J y), ← hcomm y]
    noncomm_ring
  rw [key]
  exact Ideal.mul_mem_left _ _ (sub_mem (by simpa using hA) hB)

theorem fib_fin {H B S' : Type} [Group H] [Group B] (j : H →* B) (KH : Subgroup H) (K : Subgroup B) (δ : H)
    (hO : (MulAction.orbit KH (δ : H ⧸ KH)).Finite) (hP : ProdAt j KH K) (m : B → S')
    (hm : Function.Surjective m)
    (hmm : ∀ g g', m g = m g' ↔ g⁻¹ * g' ∈ K ∧ (j δ)⁻¹ * (g⁻¹ * g') * j δ ∈ K)
    (π₁ π₂ : S' → B ⧸ K) (hπ₁ : ∀ g, π₁ (m g) = (g * j δ : B)) (hπ₂ : ∀ g, π₂ (m g) = (g : B))
    (s : B ⧸ K) : (π₂ ⁻¹' {s}).Finite := by
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective s
  refine Set.Finite.of_finite_image (f := π₁) ?_ ?_
  · refine (hO.image fun q => ((x₀ * j q.out : B) : B ⧸ K)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, rfl⟩ := hm y
    have hg : x₀⁻¹ * g ∈ K := QuotientGroup.eq.1 ((hπ₂ g).symm.trans hy).symm
    obtain ⟨k₀, hk₀, hc⟩ := hP.2 _ hg
    refine ⟨((k₀ * δ : H) : H ⧸ KH), ⟨⟨k₀, hk₀⟩, rfl⟩, ?_⟩
    obtain ⟨k₁, e⟩ := QuotientGroup.mk_out_eq_mul KH (k₀ * δ)
    rw [hπ₁, QuotientGroup.eq]
    show (x₀ * j (Quotient.out ((k₀ * δ : H) : H ⧸ KH)))⁻¹ * (g * j δ) ∈ K
    rw [e]
    have hz : (x₀⁻¹ * g * (j k₀)⁻¹) * j (k₀ * δ) = j (k₀ * δ) * (x₀⁻¹ * g * (j k₀)⁻¹) := (hc _).eq
    have hzK : x₀⁻¹ * g * (j k₀)⁻¹ ∈ K := mul_mem hg (inv_mem ((hP.1 _).2 hk₀))
    have key : (x₀ * j (k₀ * δ * k₁))⁻¹ * (g * j δ) = (j k₁)⁻¹ * (x₀⁻¹ * g * (j k₀)⁻¹) := by
      simp only [map_mul] at hz ⊢
      calc (x₀ * (j k₀ * j δ * j k₁))⁻¹ * (g * j δ)
          = (j k₁)⁻¹ * (j k₀ * j δ)⁻¹ * ((x₀⁻¹ * g * (j k₀)⁻¹) * (j k₀ * j δ)) := by group
        _ = _ := by rw [hz]; group
    rw [key]
    exact mul_mem (inv_mem ((hP.1 _).2 k₁.2)) hzK
  · rintro y hy y' hy' e
    obtain ⟨g, rfl⟩ := hm y
    obtain ⟨g', rfl⟩ := hm y'
    have h1 : ((g : B) : B ⧸ K) = g' := ((hπ₂ g).symm.trans hy).trans ((hπ₂ g').symm.trans hy').symm
    have h2 := QuotientGroup.eq.1 (((hπ₁ g).symm.trans e).trans (hπ₁ g'))
    refine (hmm g g').2 ⟨QuotientGroup.eq.1 h1, ?_⟩
    simpa [mul_assoc] using h2

theorem fib_fin_one {H B S' : Type} [Group H] [Group B] (j : H →* B) (KH : Subgroup H) (K : Subgroup B) (δ : H)
    (hO : (MulAction.orbit KH ((δ⁻¹ : H) : H ⧸ KH)).Finite) (hP : ProdAt j KH K) (m : B → S')
    (hm : Function.Surjective m)
    (hmm : ∀ g g', m g = m g' ↔ g⁻¹ * g' ∈ K ∧ (j δ)⁻¹ * (g⁻¹ * g') * j δ ∈ K)
    (π₁ π₂ : S' → B ⧸ K) (hπ₁ : ∀ g, π₁ (m g) = (g * j δ : B)) (hπ₂ : ∀ g, π₂ (m g) = (g : B))
    (s : B ⧸ K) : (π₁ ⁻¹' {s}).Finite := by
  refine fib_fin j KH K δ⁻¹ hO hP (fun g => m (g * (j δ)⁻¹)) (fun y => ?_) (fun x x' => ?_) π₂ π₁
    (fun g => by rw [hπ₂, map_inv]) (fun g => by rw [hπ₁, inv_mul_cancel_right]) s
  · obtain ⟨g, rfl⟩ := hm y
    exact ⟨g * j δ, by simp⟩
  · rw [hmm, map_inv, inv_inv]
    have e1 : (x * (j δ)⁻¹)⁻¹ * (x' * (j δ)⁻¹) = j δ * (x⁻¹ * x') * (j δ)⁻¹ := by group
    have e2 : (j δ)⁻¹ * (j δ * (x⁻¹ * x') * (j δ)⁻¹) * j δ = x⁻¹ * x' := by group
    rw [e1, e2, and_comm]

theorem genericHeckeElement₃_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (q : ℕ) (t : ℕ → R) :
    f (genericHeckeElement₃ q t) = genericHeckeElement₃ q (f ∘ t) := by
  have h : f (MvPolynomial.aeval t (UnitarySimilitudeShimura.CC.Pres 4 q)) = MvPolynomial.aeval (f ∘ t) (UnitarySimilitudeShimura.CC.Pres 4 q) :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℤ) t f.toIntAlgHom) _
  simp only [genericHeckeElement₃, eres, hev, hod, satakeElementarySymmetric, map_mul, map_sub, map_add, map_pow, map_neg, map_natCast, h,
    Function.comp_apply, map_ofNat]

theorem genEl_congr {R : Type} [CommRing R] (q : ℕ) {t t' : ℕ → R} (h : ∀ i ≤ 4, t i = t' i) :
    genericHeckeElement₃ q t = genericHeckeElement₃ q t' := by
  have hp : UnitarySimilitudeShimura.hpoly 4 q t = UnitarySimilitudeShimura.hpoly 4 q t' :=
    Finset.sum_congr rfl fun i hi => by rw [h i (by have := Finset.mem_range.1 hi; omega)]
  unfold genericHeckeElement₃
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, UnitarySimilitudeShimura.CC.Pres_aeval, hp]
  simp only [eres, hev, hod, satakeElementarySymmetric, h 1 (by norm_num), h 2 (by norm_num),
    h 3 (by norm_num), h 4 (by norm_num)]

theorem coefZMod (p : ℕ) [Fact p.Prime] : EtaleCohomologyTheory.Coef (ZMod p) p 1 :=
  ⟨Fact.out, one_pos, ⟨ZMod.ringEquivCongr (pow_one p).symm⟩⟩

def conj {T M B H : Type*} [CommRing T] [AddCommGroup M] [Module T M] [AddCommGroup B] [AddCommGroup H] (n : ℕ)
    [Module (ZMod n) H] (e : M ≃+ B) (β : H ≃+ B) : T →+* Module.End (ZMod n) H where
  toFun t := AddMonoidHom.toZModLinearMap n (β.symm.toAddMonoidHom.comp (e.toAddMonoidHom.comp
    ((DistribSMul.toAddMonoidHom M t).comp (e.symm.toAddMonoidHom.comp β.toAddMonoidHom))))
  map_one' := by ext x; simp
  map_mul' s t := by ext x; simp [mul_smul]
  map_zero' := by ext x; simp
  map_add' s t := by ext x; simp [add_smul]

theorem conj_apply {T M B H : Type*} [CommRing T] [AddCommGroup M] [Module T M] [AddCommGroup B] [AddCommGroup H]
    (n : ℕ) [Module (ZMod n) H] (e : M ≃+ B) (β : H ≃+ B) (t : T) (x : H) :
    conj n e β t x = β.symm (e (t • e.symm (β x))) := rfl

theorem smul_eq_zero_of_conj {T M B H : Type*} [CommRing T] [AddCommGroup M] [Module T M] [AddCommGroup B]
    [AddCommGroup H] (n : ℕ) [Module (ZMod n) H] (e : M ≃+ B) (β : H ≃+ B) {t : T} (h : conj n e β t = 0)
    (y : M) : t • y = 0 := by
  have := LinearMap.congr_fun h (β.symm (e y))
  rw [conj_apply] at this
  simpa using this

end IdealConjugateAction
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory NumberField
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace MiddleDegreeVanishing
def CorrespondenceCompactification : Prop := ∀ (κ : Type) [Field κ] (X Xb C : SmallScheme₂) (j : X ⟶ Xb) [IsOpenImmersion j] (f : Xb ⟶ Sp κ)
  (c₁ c₂ : C ⟶ X) [IsFinite c₁] [IsFinite c₂], IsProj f → c₂ ≫ j ≫ f = c₁ ≫ j ≫ f →
  ∃ (Cb : SmallScheme₂) (jC : C ⟶ Cb) (_ : IsOpenImmersion jC) (cb₁ cb₂ : Cb ⟶ Xb), IsProj (cb₁ ≫ f) ∧ cb₂ ≫ f = cb₁ ≫ f ∧
    IsPullback jC c₁ cb₁ j ∧ IsPullback jC c₂ cb₂ j
def OrbFinAll : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (δ : GL (Fin 4) (Fv E w)),
  (MulAction.orbit (UnitarySimilitudeShimura.KOs w 4) (δ : GL (Fin 4) (Fv E w) ⧸ UnitarySimilitudeShimura.KOs w 4)).Finite
def VanOf2 : Prop := CorrespondenceCompactification → OrbFinAll → VanOf
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace MiddleDegreeVanishing
namespace QuasiProjectiveImmersion
attribute [local instance] MvPolynomial.gradedAlgebra

theorem pullback_of_dense {C Z X W : SmallScheme₂} (t : C ⟶ Z) [IsOpenImmersion t] (c : C ⟶ X) [IsFinite c] (b : Z ⟶ W)
    [IsSeparated b] (j : X ⟶ W) [IsOpenImmersion j] (hd : DenseRange t) (e : t ≫ b = c ≫ j) :
    IsPullback t c b j := by
  let u : C ⟶ pullback b j := pullback.lift t c e
  have h1 : u ≫ pullback.fst b j = t := pullback.lift_fst _ _ _
  have h2 : u ≫ pullback.snd b j = c := pullback.lift_snd _ _ _
  have : IsOpenImmersion (u ≫ pullback.fst b j) := h1 ▸ inferInstance
  have : IsOpenImmersion u := .of_comp u (pullback.fst b j)
  have : UniversallyClosed (u ≫ pullback.snd b j) := h2 ▸ inferInstance
  have : UniversallyClosed u := .of_comp_of_isSeparated u (pullback.snd b j)
  have hcl : IsClosed (Set.range u) := u.isClosedMap.isClosed_range
  have hdn : Dense (Set.range u) := by
    refine (hd.preimage (pullback.fst b j).isOpenEmbedding.isOpenMap).mono ?_
    rintro y ⟨x, hx⟩
    refine ⟨x, (pullback.fst b j).isOpenEmbedding.injective ?_⟩
    rw [← hx, ← h1]; rfl
  have hs : Function.Surjective u := Set.range_eq_univ.mp (hcl.closure_eq ▸ hdn.closure_eq)
  have : Epi u.base := (TopCat.epi_iff_surjective _).2 hs
  have : IsIso u := IsOpenImmersion.isIso u
  exact IsPullback.of_iso_pullback ⟨e⟩ (asIso u) h1 h2

theorem proj_comp_closed {R : Type} [CommRing R] {X Z : SmallScheme₂} {f : X ⟶ Sp R} (hf : IsProj f) (z : Z ⟶ X)
    [IsClosedImmersion z] : IsProj (z ≫ f) := by
  obtain ⟨M, i, hi, e⟩ := hf
  exact ⟨M, z ≫ i, inferInstance, by rw [Category.assoc, e]⟩

theorem proj_product {R : Type} [CommRing R] {X Y : SmallScheme₂} {f : X ⟶ Sp R} {g : Y ⟶ Sp R} (hf : IsProj f)
    (hg : IsProj g) : IsProj (pullback.fst f g ≫ f) := by
  obtain ⟨a, i, hi, e⟩ := hf
  obtain ⟨b, i', hi', e'⟩ := hg
  obtain ⟨K, G, hG, eG⟩ := FiniteOverQuasiProjective.finite_product f g a i e b i' e'
  exact ⟨K, G, hG, eG⟩

theorem proj_space (R : Type) [CommRing R] (K : ℕ) : IsProj (ProjSpace.π R K) :=
  ⟨K, 𝟙 _, inferInstance, Category.id_comp _⟩

theorem immersion_of_proj {R : Type} [CommRing R] [IsNoetherianRing R] {X : SmallScheme₂} {f : X ⟶ Sp R} (hf : IsProj f) :
    ∃ (n : ℕ) (ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)),
      IsImmersion ι ∧ ι ≫ ProjSpace.π R n = f := by
  obtain ⟨M, i, hi, e⟩ := hf
  obtain ⟨n, ι, h, e'⟩ := FiniteOverQuasiProjective.immersion_of_finite (ProjSpace.π R M) i ⟨M, 𝟙 _, inferInstance, Category.id_comp _⟩
  exact ⟨n, ι, h, e'.trans e⟩

end QuasiProjectiveImmersion
open QuasiProjectiveImmersion in
theorem corrCpt : CorrespondenceCompactification := by
  intro κ _ X Xb C j _ f c₁ c₂ _ _ hf he
  obtain ⟨n, ιX, hι, eX⟩ := immersion_of_proj hf
  obtain ⟨K, ι, hιC, eC⟩ := FiniteOverQuasiProjective.immersion_of_finite (j ≫ f) c₁ ⟨n, j ≫ ιX, inferInstance, by
    rw [Category.assoc, eX]⟩
  have hw₁ := proj_product hf hf
  have hw := proj_product hw₁ (proj_space κ K)
  have := hw₁.isProper
  have := hw.isProper
  let w₁ := pullback.fst f f ≫ f
  have hc : (c₁ ≫ j) ≫ f = (c₂ ≫ j) ≫ f := by simpa using he.symm
  let p : C ⟶ pullback f f := pullback.lift (c₁ ≫ j) (c₂ ≫ j) hc
  have hp₁ : p ≫ pullback.fst f f = c₁ ≫ j := pullback.lift_fst _ _ _
  have hp₂ : p ≫ pullback.snd f f = c₂ ≫ j := pullback.lift_snd _ _ _
  let φ : C ⟶ pullback w₁ (ProjSpace.π κ K) := pullback.lift p ι (by
    rw [eC]; change p ≫ pullback.fst f f ≫ f = _; rw [reassoc_of% hp₁])
  have hφ : φ ≫ pullback.snd w₁ (ProjSpace.π κ K) = ι := pullback.lift_snd _ _ _
  have hφ₁ : φ ≫ pullback.fst w₁ (ProjSpace.π κ K) = p := pullback.lift_fst _ _ _
  have : IsImmersion (φ ≫ pullback.snd w₁ (ProjSpace.π κ K)) := hφ ▸ hιC
  have : IsImmersion φ := .of_comp φ (pullback.snd w₁ (ProjSpace.π κ K))
  have : CompactSpace C := FiniteOverQuasiProjective.compact_of_immersion ι
  have : QuasiCompact φ := by
    have : QuasiCompact (φ ≫ pullback.fst w₁ (ProjSpace.π κ K) ≫ w₁) :=
      (quasiCompact_iff_compactSpace _).2 inferInstance
    exact .of_comp φ (pullback.fst w₁ (ProjSpace.π κ K) ≫ w₁)
  let a := φ.imageι ≫ pullback.fst w₁ (ProjSpace.π κ K)
  have hb : IsProj (a ≫ w₁) := by
    rw [Category.assoc]; exact proj_comp_closed hw _
  have := hb.isProper
  have h1 : φ.toImage ≫ a = p := by
    rw [← Category.assoc, φ.toImage_imageι, hφ₁]
  have hq : a ≫ pullback.fst f f ≫ f = a ≫ pullback.snd f f ≫ f := by rw [pullback.condition]
  have hs₁ : IsSeparated (a ≫ pullback.fst f f) := by
    have : IsSeparated ((a ≫ pullback.fst f f) ≫ f) := by
      rw [Category.assoc]; exact inferInstanceAs (IsSeparated (a ≫ w₁))
    exact .of_comp _ f
  have hs₂ : IsSeparated (a ≫ pullback.snd f f) := by
    have : IsSeparated ((a ≫ pullback.snd f f) ≫ f) := by
      rw [Category.assoc, ← hq]; exact inferInstanceAs (IsSeparated (a ≫ w₁))
    exact .of_comp _ f
  refine ⟨φ.image, φ.toImage, inferInstance, a ≫ pullback.fst f f, a ≫ pullback.snd f f, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc]; exact hb
  · exact (Category.assoc _ _ _).trans (hq.symm.trans (Category.assoc _ _ _).symm)
  · exact pullback_of_dense _ _ _ _ IsDominant.denseRange (by rw [reassoc_of% h1, hp₁])
  · exact pullback_of_dense _ _ _ _ IsDominant.denseRange (by rw [reassoc_of% h1, hp₂])
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.LocalComponentsOrbitFinite
open ArithmeticGroupCohomology
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem mat_inv {A : Type} [CommRing A] [StarRing A] (a : UnitaryLift.EvenUnitaryGroup 2 A) (i j : UnitaryLift.EvenUnitaryIndex 2) :
    UnitaryLift.mat a⁻¹ i j = star (UnitaryLift.mat a j.swap i.swap) := by
  have h : UnitaryLift.mat a * UnitaryLift.EvenFormMatrix 2 A * (UnitaryLift.mat a)ᴴ = UnitaryLift.EvenFormMatrix 2 A := a.2
  have e : UnitaryLift.mat a⁻¹ = UnitaryLift.EvenFormMatrix 2 A * (UnitaryLift.mat a)ᴴ * UnitaryLift.EvenFormMatrix 2 A := by
    refine (Units.inv_eq_of_mul_eq_one_right ?_)
    show UnitaryLift.mat a * _ = 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  rw [e]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [UnitaryLift.EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply]

theorem cmp_apply (u : Pl E) (g : UUa E) (a b : Fin 4) :
    (unitaryComponent u g).val a b = AutomorphicRepresentationsGL.ev u (UnitaryLift.mat g (ix4.symm a) (ix4.symm b)) := rfl

def tau (a : Fin 4) : Fin 4 := ix4 (ix4.symm a).swap

theorem tau_inj : Function.Injective tau := fun a b h => by
  have := congrArg Sum.swap (ix4.injective h)
  simpa using this

theorem cmp_conj {w u : Pl E} (h : UnitaryLift.cP w = u) (g : UUa E) (a b : Fin 4) :
    (unitaryComponent u g).val a b = UnitaryLift.cL h ((unitaryComponent w g⁻¹).val (tau b) (tau a)) := by
  have e := mat_inv g⁻¹ (ix4.symm a) (ix4.symm b)
  rw [inv_inv] at e
  rw [cmp_apply, cmp_apply, e]
  simp only [tau, Equiv.symm_apply_apply]
  exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) h _

theorem comp_one {w : Pl E} {g : UUa E} (h : unitaryComponent w g = 1) : unitaryComponent (UnitaryLift.cP w) g = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [cmp_conj rfl, map_inv, h, inv_one]
  by_cases e : a = b
  · subst e; simp
  · have : tau b ≠ tau a := fun x => e (tau_inj x).symm
    simp [one_apply, this, e]

theorem comp_int {w : Pl E} {g : UUa E} (h : unitaryComponent w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) :
    unitaryComponent (UnitaryLift.cP w) g ∈ SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin 4) := by
  rw [SymplecticTransfer.mem_integralGLSubgroup] at *
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [cmp_conj rfl, UnitaryLift.norm_cL, map_inv]; exact h.2 _ _
  · rw [← map_inv, cmp_conj rfl, UnitaryLift.norm_cL, inv_inv]; exact h.1 _ _

theorem cmp_ext {x y : UUa E} (h : ∀ u, unitaryComponent u x = unitaryComponent u y) : x = y :=
  Subtype.ext (Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun u => by
    have := congrArg (fun g : GL (Fin 4) (Fv E u) => g.val (ix4 i) (ix4 j)) (h u)
    simpa [cmp_apply] using this))

theorem comm_of {x y : UUa E} (h : ∀ u, Commute (unitaryComponent u x) (unitaryComponent u y)) : Commute x y :=
  cmp_ext fun u => by rw [map_mul, map_mul]; exact h u

theorem prod_at (J : ∀ w : Pl E, Subgroup (GL (Fin 4) (Fv E w))) (w : Pl E) (j : GL (Fin 4) (Fv E w) →* UUa E)
    (h1 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (h2 : J (UnitaryLift.cP w) = SymplecticTransfer.IntegralGLSubgroup _ (Fin 4)) (hj : IsUnitaryLocalEmbedding w j) :
    MiddleDegreeVanishing.ProdAt j (UnitarySimilitudeShimura.KOs w 4) (unitaryProductLevel₃ J) := by
  rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]
  have mem : ∀ g, g ∈ unitaryProductLevel₃ J ↔ ∀ u, unitaryComponent u g ∈ J u := fun g => by simp [unitaryProductLevel₃, Subgroup.mem_iInf]
  refine ⟨fun h => ⟨fun hm => ?_, fun hm => ?_⟩, fun x hx => ?_⟩
  · have := (mem _).1 hm w
    rwa [hj.self, h1] at this
  · refine (mem _).2 fun u => ?_
    by_cases e : u = w
    · rw [e, hj.self, h1]; exact hm
    by_cases e' : u = UnitaryLift.cP w
    · rw [e', h2]; exact comp_int (by rwa [hj.self])
    · rw [hj.other h u e e']; exact one_mem _
  · have hw : unitaryComponent w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := by
      have := (mem x).1 hx w
      rwa [h1] at this
    refine ⟨_, hw, fun h => comm_of fun u => ?_⟩
    have y1 : unitaryComponent w (x * (j (unitaryComponent w x))⁻¹) = 1 := by simp [hj.self]
    by_cases e : u = w
    · rw [e, y1]; exact Commute.one_left _
    by_cases e' : u = UnitaryLift.cP w
    · rw [e', comp_one y1]; exact Commute.one_left _
    · rw [hj.other h u e e']; exact Commute.one_right _

theorem comm_loc (w w' : Pl E) (j : GL (Fin 4) (Fv E w) →* UUa E) (j' : GL (Fin 4) (Fv E w') →* UUa E)
    (hj : IsUnitaryLocalEmbedding w j) (hj' : IsUnitaryLocalEmbedding w' j') (h1 : w' ≠ w) (h2 : w' ≠ UnitaryLift.cP w) (a b) :
    Commute (j a) (j' b) := comm_of fun u => by
  by_cases e : u ≠ w ∧ u ≠ UnitaryLift.cP w
  · rw [hj.other a u e.1 e.2]; exact Commute.one_left _
  by_cases e' : u ≠ w' ∧ u ≠ UnitaryLift.cP w'
  · rw [hj'.other b u e'.1 e'.2]; exact Commute.one_right _
  exfalso
  have e1 : u = w ∨ u = UnitaryLift.cP w := by tauto
  have e2 : u = w' ∨ u = UnitaryLift.cP w' := by tauto
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  · exact h1 (e2.symm.trans e1)
  · exact h2 (by rw [← e1, e2, UnitaryLift.conjPlace_conjPlace₆])
  · exact h2 (e2.symm.trans e1)
  · have := congrArg UnitaryLift.cP (e2.symm.trans e1)
    rw [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this
    exact h1 this

theorem orb_fin {E : Type} [Field E] [NumberField E] (w : Pl E) (δ : GL (Fin 4) (Fv E w)) :
    (MulAction.orbit (UnitarySimilitudeShimura.KOs w 4) (δ : GL (Fin 4) (Fv E w) ⧸ UnitarySimilitudeShimura.KOs w 4)).Finite := by
  have ho : IsOpen (UnitarySimilitudeShimura.KOs w 4 : Set (GL (Fin 4) (Fv E w))) := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open
  have hc : IsCompact (UnitarySimilitudeShimura.KOs w 4 : Set (GL (Fin 4) (Fv E w))) := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact
  have : DiscreteTopology (GL (Fin 4) (Fv E w) ⧸ UnitarySimilitudeShimura.KOs w 4) := QuotientGroup.discreteTopology ho
  have : CompactSpace (UnitarySimilitudeShimura.KOs w 4) := isCompact_iff_compactSpace.1 hc
  have hk : IsCompact (MulAction.orbit (UnitarySimilitudeShimura.KOs w 4) (δ : GL (Fin 4) (Fv E w) ⧸ UnitarySimilitudeShimura.KOs w 4)) := by
    refine isCompact_range ?_
    show Continuous fun k : UnitarySimilitudeShimura.KOs w 4 => ((k.1 * δ : GL (Fin 4) (Fv E w)) : GL (Fin 4) (Fv E w) ⧸ UnitarySimilitudeShimura.KOs w 4)
    exact continuous_quotient_mk'.comp (continuous_subtype_val.mul continuous_const)
  exact hk.finite_of_discrete

end ModularityOverCMFields.LocalComponentsOrbitFinite

theorem MiddleDegreeVanishing.unitaryLevelProductDecomposition_holds : MiddleDegreeVanishing.UnitaryLevelProductDecomposition := fun _ _ _ _ => ⟨fun _ => UnitarySimilitudeShimura.LocalHeckeLift.kos_eq,
  fun J w j h1 h2 _ hj => ModularityOverCMFields.LocalComponentsOrbitFinite.prod_at J w j h1 h2 hj,
  fun w w' j j' hj hj' h1 h2 a b => ModularityOverCMFields.LocalComponentsOrbitFinite.comm_loc w w' j j' hj hj' h1 h2 a b⟩

theorem MiddleDegreeVanishing.orbFin : MiddleDegreeVanishing.OrbFin := fun _ _ _ w _ δ _ => ModularityOverCMFields.LocalComponentsOrbitFinite.orb_fin w δ

end
end
