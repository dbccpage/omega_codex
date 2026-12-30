import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory MonoidalCategory
open ArtinSoluble ArtinSoluble.L

theorem S1WholePAbsentIso {A I K : Type} [CommRing A] [Zero K] {C C' : ArtinAllFields.OperatorCalculus.Cx A} (e : C ≅ C')
    (f : I → End C) (f' : I → End C') (h : ∀ i, e.hom ≫ f' i = f i ≫ e.hom) (θ : FreeAlgebra A I → K) :
    Absent C (FreeAlgebra.lift A f) θ → Absent C' (FreeAlgebra.lift A f') θ := by
  intro H n
  obtain ⟨T, hT, z⟩ := H n
  refine ⟨T, hT, ?_⟩
  have key : ∀ T, e.hom ≫ FreeAlgebra.lift A f' T = FreeAlgebra.lift A f T ≫ e.hom := by
    intro T
    induction T using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, End.one_def,
        End.one_def, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
    | grade1 i => simpa using h i
    | mul a b ha hb =>
      rw [map_mul, map_mul, End.mul_def, End.mul_def, ← Category.assoc, hb, Category.assoc, ha, Category.assoc]
    | add a b ha hb =>
      rw [map_add, map_add, Preadditive.comp_add, Preadditive.add_comp, ha, hb]
  have k : FreeAlgebra.lift A f' T = e.inv ≫ FreeAlgebra.lift A f T ≫ e.hom := by
    rw [← key, Iso.inv_hom_id_assoc]
  rw [k, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, z]
  simp

theorem S1WholePIsAt {N : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] (T : Set (ArtinSoluble.Z.K.Pl K))
    (J : Subgroup (ArtinAllFields.Cx.GA K N)) (W : Rep.{0} R J) : Sh.IsAt T ((Sh.compactInductionFunctor R T J).obj W) := by
  have off : ∀ (f : (Sh.compactInductionFunctor R T J).obj W) a, f.1 (ArtinAllFields.Cx.part T a) = f.1 a := fun f a =>
    Sh.Par.apply_part (by simp [ArtinAllFields.Cx.part_part, ArtinAllFields.Cx.Lc.part_empty]) f.2 a
  refine ⟨Sh.Par.isSmoothRep_ind_obj, fun g => LinearMap.ext fun f => Subtype.ext (funext fun a => ?_)⟩
  show f.1 (_ * a) = f.1 (_ * a)
  rw [← off, ← off f (g⁻¹ * a)]
  simp [ArtinAllFields.Cx.part_part]

section
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K) (S : D.K.Lev)

theorem S1WholePAbsWIso {R : ℕ → Type} [∀ j, CommRing (R j)] (x : Sh.StageRingProduct R →+* PadicAlgCl p)
    {Tw Tw' : Sh.Tower D.N 𝔫.K R} (e : Tw ≅ Tw') (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) :
    AlgebraicModule.IsAbsentAtWildLevel 𝔫 S x Tw ρ → AlgebraicModule.IsAbsentAtWildLevel 𝔫 S x Tw' ρ :=
  S1WholePAbsentIso ((AlgebraicModule.wildPatchedComplex 𝔫 x).mapIso e) _ _ (fun _ => by
    simp only [Functor.mapIso_hom, AlgebraicModule.heckeW]
    exact NatTrans.naturality _ e.hom) _

variable (V : Block D 𝔫) {S} {δ : Chars D (PadicAlgCl p)} {ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)}
  {η : RankInduction₂.TamePrime D.K → Fin D.N → PadicAlgCl p}

theorem S1WholePNil (L : V.Lift S δ ρ η) (j : ℕ) : IsNilpotent (p : Sh.TruncatedStageRing L.B j) :=
  (Sh.isSt_st L.B.p_nonunit j).nil

theorem S1WholePSmall (L : V.Lift S δ ρ η) (i : Sh.StageIndex₂) (k : Fin D.N) (h : S.H) :
    IsNilpotent (((L.y.st.at_ i).δ k h : Sh.TruncatedStageRing L.B i.1) - 1) := by
  have m : (L.y.δ k h : L.B) - 1 ∈ IsLocalRing.maximalIdeal L.B := (IsLocalRing.mem_maximalIdeal _).2 (L.small.δ k h)
  refine ⟨i.1 + 1, ?_⟩
  show (Ideal.Quotient.mk (IsLocalRing.maximalIdeal L.B ^ (i.1 + 1)) ((L.y.δ k h : L.B) - 1)) ^ (i.1 + 1) = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow m _

theorem isLocallyConstant_wild_characters (L : V.Lift S δ ρ η) (i : Sh.StageIndex₂) (k : Fin D.N) :
    IsLocallyConstant (⇑(𝔫.stageCharacter₂ L.y.st i k) ∘ ⇑(ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔫.K))) := by
  obtain ⟨n, o⟩ : ∃ n : ℕ, ∀ a, 𝔫.stageCharacter₂ L.y.st i k a ^ p ^ n = 1 := by
    unfold Sh.Num.stageCharacter₂ Sh.Num.chr
    split_ifs with e
    · exact e.choose_spec.order.imp fun _ o a => DFunLike.congr_fun o a
    · obtain ⟨n, o⟩ := Sh.FixedFieldPlaces.exists_exponent (Sh.isSt_st L.B.p_nonunit i.1)
      exact ⟨n, fun a => Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        exact o _ (S1WholePSmall 𝔫 V L i k _))⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact Sh.FixedFieldPlaces.smooth_part ((𝔫.isLev S 0).finite.subset (𝔫.isLev S 0).wild) o
end

theorem fa.S1Whole_holds : AlgebraicModule.S1Whole := by
  intro p _ D 𝔫 V S δ ρ η L 𝒱' h
  refine S1WholePAbsWIso 𝔫 S _ (CategoryTheory.Pi.isoMk fun i => ?_) ρ h
  exact Sh.one.mapIso (Sh.par_whole (T := ArtinAllFields.Cx.wild p 𝔫.K) (δ := 𝔫.stageCharacter₂ L.y.st i) 𝔫.X
      ((𝔫.isLev S 0).finite.subset (𝔫.isLev S 0).wild) (S1WholePNil 𝔫 V L i.1) (isLocallyConstant_wild_characters 𝔫 V L i)
      (B := V.blk) V.set_le (S1WholePIsAt _ _ _)).choose ≪≫
    ((HomologicalComplex.singleMapHomologicalComplex (Sh.par 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) (𝔫.stageCharacter₂ L.y.st i) V.blk)
      (.up ℤ) 0).app _).symm

end ArtinAllFieldsProofs.EfAuto
