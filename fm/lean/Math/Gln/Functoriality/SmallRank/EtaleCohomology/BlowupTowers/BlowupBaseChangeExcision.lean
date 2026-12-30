import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.MixedExtensions
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace NaiveBlowupBaseChange
open FunctionPullbackUnits BlowupRelationFamilies

theorem chartEquations_comp {S S' T : SmallScheme₂} {r q n : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} (x : T ⟶ S') (g : S' ⟶ S)
    (i : Fin r) (c : Fin r → Γ(T, ⊤)) (v : Fin q → Γ(T, ⊤)) :
    ChartEquations n (x ≫ g) f h i c v ↔ ChartEquations n x (pullbackSectionTuple g f) (pullbackSectionTuple g h) i c v := by
  simp only [ChartEquations, pullbackSectionTuple, fn_comp]

variable {S S' W W' : SmallScheme₂} {r q n : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} {p : W ⟶ S} {p' : W' ⟶ S'}
  {g' : W' ⟶ W} {g : S' ⟶ S}

def baseChangeCharts (C : Ch W r q n) (g' : W' ⟶ W) : Ch W' r q n where
  A := fun i ↦ pullback (C.j i) g'
  j := fun i ↦ pullback.snd (C.j i) g'
  op := fun _ ↦ inferInstance
  cov := fun x ↦ by
    obtain ⟨i, y, hy⟩ := C.cov (g' x)
    exact ⟨i, by rw [Scheme.Pullback.range_snd]; exact ⟨y, hy⟩⟩
  c := fun i k ↦ fn (pullback.fst (C.j i) g') (C.c i k)
  v := fun i a ↦ fn (pullback.fst (C.j i) g') (C.v i a)
  one := fun i ↦ by simp only [C.one, fn_one]
  ov := fun i k x ↦ by
    rw [Scheme.Pullback.range_snd, Set.mem_preimage, ← Scheme.Hom.comp_apply, ← pullback.condition,
      Scheme.Hom.comp_apply, C.ov, basicOpen_fn]
    rfl
  rel := fun i k B a b e ↦ by
    have e' : (a ≫ pullback.fst (C.j i) g') ≫ C.j i = (b ≫ pullback.fst (C.j k) g') ≫ C.j k := by
      simp only [Category.assoc, pullback.condition]
      rw [← Category.assoc, e, Category.assoc]
    obtain ⟨R1, R2⟩ := C.rel i k B _ _ e'
    simp only [fn_comp] at R1 R2
    exact ⟨R1, R2⟩

theorem bc (C : Ch W r q n) (sq : IsPullback g' p' p g) (hW : C.IsUniversalBlowup p f h) :
    (baseChangeCharts C g').IsUniversalBlowup p' (pullbackSectionTuple g f) (pullbackSectionTuple g h) := by
  have key : ∀ i, pullback.fst (C.j i) g' ≫ C.j i ≫ p = (pullback.snd (C.j i) g' ≫ p') ≫ g := fun i ↦ by
    rw [← Category.assoc, pullback.condition, Category.assoc, sq.w, Category.assoc]
  refine ⟨fun i ↦ ?_, fun i B g0 c v E ↦ ?_⟩
  · have := chartEquations_pullback (hW.1 i) (pullback.fst (C.j i) g')
    rw [key, chartEquations_comp] at this
    exact this
  · rw [← chartEquations_comp] at E
    obtain ⟨a0, ⟨a1, a2, a3⟩, hu⟩ := hW.2 i B (g0 ≫ g) c v E
    let b0 := sq.lift (a0 ≫ C.j i) g0 (by rw [Category.assoc, a1])
    have hb1 : b0 ≫ g' = a0 ≫ C.j i := sq.lift_fst _ _ _
    have hb2 : b0 ≫ p' = g0 := sq.lift_snd _ _ _
    refine ⟨pullback.lift a0 b0 hb1.symm, ⟨?_, fun k ↦ ?_, fun e ↦ ?_⟩, ?_⟩
    · change pullback.lift a0 b0 hb1.symm ≫ pullback.snd (C.j i) g' ≫ p' = g0
      rw [← Category.assoc, pullback.lift_snd, hb2]
    · change fn _ (fn (pullback.fst (C.j i) g') (C.c i k)) = c k
      rw [← fn_comp, pullback.lift_fst, a2]
    · change fn _ (fn (pullback.fst (C.j i) g') (C.v i e)) = v e
      rw [← fn_comp, pullback.lift_fst, a3]
    · rintro (y : B ⟶ pullback (C.j i) g') ⟨y1, y2, y3⟩
      change y ≫ pullback.snd (C.j i) g' ≫ p' = g0 at y1
      have hy : y ≫ pullback.fst (C.j i) g' = a0 := by
        refine hu _ ⟨?_, fun k ↦ ?_, fun e ↦ ?_⟩
        · rw [Category.assoc, key, ← Category.assoc, ← Category.assoc, Category.assoc y, y1]
        · rw [fn_comp]; exact y2 k
        · rw [fn_comp]; exact y3 e
      apply pullback.hom_ext
      · rw [hy, pullback.lift_fst]
      · rw [pullback.lift_snd]
        apply sq.hom_ext
        · rw [hb1, Category.assoc, ← pullback.condition, ← Category.assoc, hy]
        · rw [hb2, Category.assoc, y1]
end NaiveBlowupBaseChange
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace BlowupIsoOverUnit
open FunctionPullbackUnits BlowupRelationFamilies BlowupUniversalProperty₂
variable {S W : SmallScheme₂} {r q n : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} {p : W ⟶ S}

theorem chart_ext (C : Ch W r q n) (hW : C.IsUniversalBlowup p f h) {i : Fin r} {w : Γ(S, ⊤)} (hw : w * f i = 1) {B : SmallScheme₂}
    {a a' : B ⟶ C.A i} (e : a ≫ C.j i ≫ p = a' ≫ C.j i ≫ p) : a = a' := by
  have H : RepresentsChartSolutions n (C.j i ≫ p) f h i (C.c i) (C.v i) := ⟨hW.1 i, hW.2 i⟩
  have hw' : ∀ b : B ⟶ C.A i, fn (b ≫ C.j i ≫ p) w * fn (b ≫ C.j i ≫ p) (f i) = 1 := fun b ↦ by
    rw [← fn_mul, hw, fn_one]
  have cm : ∀ (b : B ⟶ C.A i) m, fn b (C.c i m) = fn (b ≫ C.j i ≫ p) w * fn (b ≫ C.j i ≫ p) (f m) := by
    intro b m
    have E := (chartEquations_pullback (hW.1 i) b).2.1 m
    rw [← E]; linear_combination (-(fn b (C.c i m))) * hw' b
  have vm : ∀ (b : B ⟶ C.A i) e, fn b (C.v i e) = fn (b ≫ C.j i ≫ p) w ^ n * fn (b ≫ C.j i ≫ p) (h e) := by
    intro b e
    have E := (chartEquations_pullback (hW.1 i) b).2.2 e
    have hwn : fn (b ≫ C.j i ≫ p) w ^ n * fn (b ≫ C.j i ≫ p) (f i) ^ n = 1 := by rw [← mul_pow, hw' b, one_pow]
    rw [← E]; linear_combination (-(fn b (C.v i e))) * hwn
  refine H.ext e (fun m ↦ ?_) (fun l ↦ ?_)
  · rw [cm a, cm a', e]
  · rw [vm a, vm a', e]

theorem isIso_of_unit (C : Ch W r q n) (hW : C.IsUniversalBlowup p f h) (i : Fin r) (hu : IsUnit (f i)) : IsIso p := by
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  have E : ChartEquations n (𝟙 S) f h i (fun k ↦ w * f k) (fun e ↦ w ^ n * h e) := by
    refine ⟨hw, fun k ↦ ?_, fun e ↦ ?_⟩
    · simp only [fn_id]; linear_combination (f k) * hw
    · simp only [fn_id]
      have hwn : w ^ n * f i ^ n = 1 := by rw [← mul_pow, hw, one_pow]
      linear_combination (h e) * hwn
  obtain ⟨s, ⟨s1, -, -⟩, -⟩ := hW.2 i S (𝟙 S) _ _ E
  refine ⟨⟨s ≫ C.j i, ?_, by rw [Category.assoc, s1]⟩⟩
  let 𝒰 : W.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin r) C.A C.j
    (fun x ↦ by obtain ⟨i, y, hy⟩ := C.cov x; exact ⟨i, y, hy⟩) inferInstance
  refine Scheme.Cover.hom_ext 𝒰 _ _ fun (k : Fin r) ↦ ?_
  change C.j k ≫ p ≫ s ≫ C.j i = C.j k ≫ 𝟙 W
  have hk : IsUnit (C.c k i) := by
    have E2 := (hW.1 k).2.1 i
    have : IsUnit (fn (C.j k ≫ p) (f i)) := hu.map _
    rw [← E2] at this
    exact isUnit_of_mul_isUnit_left this
  have hr : Set.range (C.j k) ⊆ Set.range (C.j i) := by
    rintro _ ⟨x, rfl⟩
    rw [C.ov]
    exact (isUnit_iff_top _).1 hk x
  have hl := IsOpenImmersion.lift_fac (C.j i) (C.j k) hr
  have e2 : C.j k ≫ p ≫ s = IsOpenImmersion.lift (C.j i) (C.j k) hr := by
    refine chart_ext C hW hw ?_
    rw [Category.assoc, Category.assoc, s1, Category.comp_id, ← Category.assoc, hl]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (C.j k), e2, hl, Category.comp_id]

theorem isoOver (C : Ch W r q n) (hW : C.IsUniversalBlowup p f h) : IsoOver p (Zer f)ᶜ := by
  have key : ∀ {S W : SmallScheme₂} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} {p : W ⟶ S} (C : Ch W r q n),
      C.IsUniversalBlowup p f h → (∀ s : S, ∃ i, s ∈ S.basicOpen (f i)) → IsIso p := by
    intro S W f h p C hW hs
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (fun i ↦ S.basicOpen (f i)) (top_unique fun s _ ↦ ?_) fun i ↦ ?_
    · obtain ⟨i, hi⟩ := hs s; exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
    · have H := NaiveBlowupBaseChange.bc C (isPullback_morphismRestrict p (S.basicOpen (f i))).flip hW
      have hu : IsUnit (pullbackSectionTuple (S.basicOpen (f i)).ι f i) := (isUnit_fn _ _).2 fun x ↦ by
        have := Set.mem_range_self (f := (S.basicOpen (f i)).ι) x
        rwa [Scheme.Opens.range_ι] at this
      exact isIso_of_unit _ H i hu
  intro V hV
  have H := NaiveBlowupBaseChange.bc C (isPullback_morphismRestrict p V).flip hW
  refine key _ H fun s ↦ ?_
  have hs : V.ι s ∈ (Zer f)ᶜ := by
    rw [← hV]
    have := Set.mem_range_self (f := V.ι) s
    rwa [Scheme.Opens.range_ι] at this
  simp only [Zer, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hs
  obtain ⟨i, hi⟩ := hs
  refine ⟨i, ?_⟩
  change s ∈ V.toScheme.basicOpen (fn V.ι (f i))
  rw [basicOpen_fn]
  exact hi
end BlowupIsoOverUnit
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory HomogeneousLocalization
noncomputable section
namespace EtaleDuality
namespace ProjectiveBlowupCharts
open FunctionPullbackUnits ProjStandardCharts
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type) [CommRing R] (M : ℕ)

def chP : Ch (Proj (HomogeneousCoordinateGrading R M)) (M + 1) 0 0 where
  A := fun i ↦ Sp (Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i))
  j := chj R M
  op := fun _ ↦ inferInstance
  cov := fun x ↦ ⟨_, (ProjSpace.affineOpenCover R M).openCover.covers x⟩
  c := cr R M
  v := fun _ e ↦ e.elim0
  one := fun i ↦ by simp [cr, ProjSpace.ratio_self]
  ov := ov R M
  rel := fun i k B a b e ↦ ⟨rel R M i k B a b e, fun e ↦ e.elim0⟩

variable {R M}
theorem ext_chart {B : SmallScheme₂} {i : Fin (M + 1)} {y a : B ⟶ Sp (Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i))}
    (h1 : y ≫ chj R M i ≫ ProjSpace.π R M = a ≫ chj R M i ≫ ProjSpace.π R M)
    (h2 : ∀ k, fn y (cr R M i k) = fn a (cr R M i k)) : y = a := by
  rw [ProjSpace.awayι_comp_π] at h1
  have hc : ∀ r : R, fn y ((Scheme.ΓSpecIso _).inv (algebraMap R (Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i)) r)) =
      fn a ((Scheme.ΓSpecIso _).inv (algebraMap R (Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i)) r)) := by
    intro r
    have := congrArg (fun u ↦ fn u ((Scheme.ΓSpecIso (.of R)).inv r)) h1
    simp only [fn_comp] at this
    erw [fn_specMap] at this
    exact this
  let φ1 : Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i) →+* Γ(B, ⊤) := y.appTop.hom.comp (Scheme.ΓSpecIso (.of (Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i)))).inv.hom
  let φ2 : Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i) →+* Γ(B, ⊤) := a.appTop.hom.comp (Scheme.ΓSpecIso (.of (Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i)))).inv.hom
  let _ : Algebra R Γ(B, ⊤) := (φ1.comp (algebraMap R _)).toAlgebra
  let A1 : Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i) →ₐ[R] Γ(B, ⊤) := { φ1 with commutes' := fun _ ↦ rfl }
  let A2 : Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i) →ₐ[R] Γ(B, ⊤) := { φ2 with commutes' := fun r ↦ (hc r).symm }
  have e : A1 = A2 := by
    apply AlgHom.ext_of_adjoin_eq_top (ProjSpace.adjoin_range_ratio R M i)
    rintro _ ⟨l, rfl⟩
    exact h2 l
  refine ext_of_isAffine ?_
  ext x
  obtain ⟨z, rfl⟩ : ∃ z, (Scheme.ΓSpecIso _).inv z = x := ⟨(Scheme.ΓSpecIso _).hom x, by simp⟩
  exact congrArg (fun F : Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i) →ₐ[R] Γ(B, ⊤) ↦ F z) e

theorem isW_projectiveSpace_charts (h0 : Fin 0 → Γ(Sp R, ⊤)) : (chP R M).IsUniversalBlowup (ProjSpace.π R M) (fun _ ↦ 0) h0 := by
  refine ⟨fun i ↦ ⟨(chP R M).one i, fun k ↦ by simp [fn_zero], fun e ↦ e.elim0⟩, fun i B g c v E ↦ ?_⟩
  let γ : R →+* Γ(B, ⊤) := g.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let _ : Algebra R Γ(B, ⊤) := γ.toAlgebra
  obtain ⟨ψ, hψ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq R M i c E.1
  let a : B ⟶ Sp (Away (HomogeneousCoordinateGrading R M) (MvPolynomial.X i)) := B.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have a2 : ∀ k, fn a (cr R M i k) = c k := fun k ↦ by
    rw [fn_toSpecΓ]; exact hψ k
  have a1 : a ≫ chj R M i ≫ ProjSpace.π R M = g := by
    rw [ProjSpace.awayι_comp_π]
    refine hom_spec_ext_of_sections fun r ↦ ?_
    rw [fn_comp, fn_specMap]
    erw [fn_toSpecΓ]
    exact ψ.commutes r
  refine ⟨a, ⟨a1, a2, fun e ↦ e.elim0⟩, fun y ⟨y1, y2, _⟩ ↦ ?_⟩
  exact ext_chart (y1.trans a1.symm) fun k ↦ (y2 k).trans (a2 k).symm

theorem exP (S : SmallScheme₂) (M : ℕ) : ∃ (P : SmallScheme₂) (π : P ⟶ S) (C : Ch P (M + 1) 0 0),
    C.IsUniversalBlowup π (fun _ ↦ 0) (fun e ↦ e.elim0) ∧ IsProper π := by
  let g := specZIsTerminal.from S
  have sq := IsPullback.of_hasPullback (ProjSpace.π ℤ M) g
  have H := NaiveBlowupBaseChange.bc (chP ℤ M) sq (isW_projectiveSpace_charts (fun e ↦ e.elim0))
  have e1 : pullbackSectionTuple g (fun _ : Fin (M + 1) ↦ (0 : Γ(Sp ℤ, ⊤))) = fun _ ↦ 0 := funext fun _ ↦ fn_zero _
  have e2 : pullbackSectionTuple g (fun e : Fin 0 ↦ e.elim0) = fun e ↦ e.elim0 := funext fun e ↦ e.elim0
  rw [e1, e2] at H
  exact ⟨_, _, _, H, MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance⟩
end ProjectiveBlowupCharts
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace BlowupSeparatedQuasiCompact
open FunctionPullbackUnits BlowupRelationFamilies BlowupUniversalProperty₂
variable {S W : SmallScheme₂} {r q n : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} {p : W ⟶ S}

theorem exists_iso_of_represents_chart {A A' : SmallScheme₂} {p : A ⟶ S} {p' : A' ⟶ S} {i : Fin r} {c : Fin r → Γ(A, ⊤)} {v : Fin q → Γ(A, ⊤)}
    {c' : Fin r → Γ(A', ⊤)} {v' : Fin q → Γ(A', ⊤)} (H : RepresentsChartSolutions n p f h i c v) (H' : RepresentsChartSolutions n p' f h i c' v') :
    ∃ e : A ≅ A', e.hom ≫ p' = p := by
  obtain ⟨φ, ⟨φ1, φ2, φ3⟩, -⟩ := H'.2 A p c v H.1
  obtain ⟨ψ, ⟨ψ1, ψ2, ψ3⟩, -⟩ := H.2 A' p' c' v' H'.1
  refine ⟨⟨φ, ψ, H.ext ?_ (fun k ↦ ?_) (fun e ↦ ?_), H'.ext ?_ (fun k ↦ ?_) (fun e ↦ ?_)⟩, φ1⟩
  · rw [Category.assoc, ψ1, φ1, Category.id_comp]
  · rw [fn_comp, ψ2, φ2, fn_id]
  · rw [fn_comp, ψ3, φ3, fn_id]
  · rw [Category.assoc, φ1, ψ1, Category.id_comp]
  · rw [fn_comp, φ2, ψ2, fn_id]
  · rw [fn_comp, φ3, ψ3, fn_id]

theorem chart_props (C : Ch W r q n) (hW : C.IsUniversalBlowup p f h) (i : Fin r) :
    IsAffineHom (C.j i ≫ p) ∧ LocallyOfFiniteType (C.j i ≫ p) := by
  obtain ⟨e, he⟩ := exists_iso_of_represents_chart (n := n) ⟨hW.1 i, hW.2 i⟩ (BlowupChartZeroScheme.chart_represents_chartFunctor (S := S) (n := n) (f := f) (h := h) (i := i))
  obtain ⟨h1, h2⟩ := BlowupChartZeroScheme.isAffineHom_and_locallyOfFiniteType_chart (S := S) (n := n) (f := f) (h := h) (i := i)
  rw [← he]
  exact ⟨inferInstance, inferInstance⟩

theorem locallyOfFiniteType_of_universal (C : Ch W r q n) (hW : C.IsUniversalBlowup p f h) : LocallyOfFiniteType p := by
  let 𝒰 : W.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin r) C.A C.j
    (fun x ↦ by obtain ⟨i, y, hy⟩ := C.cov x; exact ⟨i, y, hy⟩) inferInstance
  have : IsZariskiLocalAtSource (@LocallyOfFiniteType : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  exact IsZariskiLocalAtSource.of_openCover 𝒰 fun (i : Fin r) ↦ (chart_props C hW i).2

theorem local_target {P : MorphismProperty Scheme} [IsZariskiLocalAtTarget P] {X Y : SmallScheme₂} (t : X ⟶ Y) {I : Type}
    (V : I → SmallScheme₂) (jv : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (jv i)] (cov : ∀ y, ∃ i, y ∈ Set.range (jv i))
    (U : I → SmallScheme₂) (ju : ∀ i, U i ⟶ X) (a : ∀ i, U i ⟶ V i) (sq : ∀ i, IsPullback (a i) (ju i) (jv i) t)
    (hP : ∀ i, P (a i)) : P t := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun i ↦ (jv i).opensRange) ?_ fun i ↦ ?_
  · exact top_unique fun y _ ↦ by
      obtain ⟨i, hi⟩ := cov y; exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  · refine (P.arrow_mk_iso_iff (morphismRestrictOpensRange t (jv i))).mpr ?_
    have h := hP i
    rw [← (sq i).flip.isoPullback_hom_snd] at h
    exact (MorphismProperty.cancel_left_of_respectsIso P _ _).1 h

theorem toP (C : Ch W r q n) (hW : C.IsUniversalBlowup p f h) {P : SmallScheme₂} {πP : P ⟶ S} (CP : Ch P r 0 0)
    (hP : CP.IsUniversalBlowup πP (fun _ ↦ 0) (fun e ↦ e.elim0)) :
    ∃ (t : W ⟶ P) (a : ∀ i, C.A i ⟶ CP.A i), t ≫ πP = p ∧ ∀ i, IsPullback (a i) (C.j i) (CP.j i) t ∧
      ∀ k, fn (a i) (CP.c i k) = C.c i k := by
  obtain ⟨t, a, ht, ha⟩ := glue_into CP hP C.A C.j C.cov id C.c (fun _ e ↦ e.elim0) p
    (fun i ↦ ⟨(hW.1 i).1, fun k ↦ by simp [fn_zero], fun e ↦ e.elim0⟩)
    (fun i k B a b e ↦ ⟨(C.rel i k B a b e).1, fun e ↦ e.elim0⟩)
  exact ⟨t, a, ht, fun i ↦ ⟨isPullback_into CP C.cov (fun i k x ↦ C.ov k i x) t a (fun i ↦ (ha i).1)
    (fun i k ↦ (ha i).2.1 k) i, (ha i).2.1⟩⟩

theorem qc (C : Ch W r q n) (hW : C.IsUniversalBlowup p f h) : QuasiCompact p := by
  refine ⟨fun U hU hc ↦ ?_⟩
  have e : (p : W → S) ⁻¹' U = ⋃ i, C.j i '' ((C.j i ≫ p : C.A i → S) ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hx
      obtain ⟨i, y, rfl⟩ := C.cov x
      exact ⟨i, y, by rwa [Scheme.Hom.comp_apply], rfl⟩
    · rintro ⟨i, y, hy, rfl⟩
      rwa [Scheme.Hom.comp_apply] at hy
  rw [e]
  refine isCompact_iUnion fun i ↦ ?_
  have := (chart_props C hW i).1
  exact (QuasiCompact.isCompact_preimage _ hU hc).image (C.j i).continuous

theorem sep (C : Ch W r q n) (hW : C.IsUniversalBlowup p f h) : IsSeparated p := by
  rcases r with _ | M
  · have : IsEmpty W := ⟨fun x ↦ by obtain ⟨i, -⟩ := C.cov x; exact i.elim0⟩
    infer_instance
  obtain ⟨P, πP, CP, hP, hpr⟩ := ProjectiveBlowupCharts.exP S M
  obtain ⟨t, a, ht, ha⟩ := toP C hW CP hP
  have isAffineOpen_coverInter : ∀ i, IsSeparated (a i) := fun i ↦ by
    have e : a i ≫ CP.j i ≫ πP = C.j i ≫ p := by
      rw [← Category.assoc, (ha i).1.w, Category.assoc, ht]
    have := (chart_props C hW i).1
    rw [← e] at this
    have := IsAffineHom.of_comp (a i) (CP.j i ≫ πP)
    infer_instance
  have : IsSeparated t := local_target t CP.A CP.j CP.cov C.A C.j a (fun i ↦ (ha i).1) isAffineOpen_coverInter
  rw [← ht]
  infer_instance
end BlowupSeparatedQuasiCompact
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace BlowupProjective
open FunctionPullbackUnits BlowupRelationFamilies BlowupUniversalProperty₂ BlowupSeparatedQuasiCompact
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S W : SmallScheme₂} {r q n : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} {p : W ⟶ S}

theorem closed_chart [IsAffine S] (C : Ch W r q n) (hW : C.IsUniversalBlowup p f h) (i : Fin r) {B : SmallScheme₂} [IsAffine B]
    (a : C.A i ⟶ B) (hs : ∀ y, ∃ z, fn a z = fn (C.j i ≫ p) y) (hc : ∀ k, ∃ z, fn a z = C.c i k)
    (hv : ∀ e, ∃ z, fn a z = C.v i e) : IsClosedImmersion a := by
  have := (chart_props C hW i).1
  have : IsAffine (C.A i) := isAffine_of_isAffineHom (C.j i ≫ p)
  refine IsClosedImmersion.of_surjective_of_isAffine a fun x ↦ ?_
  have hx := AffineBlowupGenerators.gen (n := n) ⟨hW.1 i, hW.2 i⟩ x
  have hle : Subring.closure (Set.range (fn (C.j i ≫ p)) ∪ Set.range (C.c i) ∪ Set.range (C.v i)) ≤
      (a.appTop.hom).range := by
    refine Subring.closure_le.2 ?_
    rintro _ ((⟨y, rfl⟩ | ⟨k, rfl⟩) | ⟨e, rfl⟩)
    · obtain ⟨z, hz⟩ := hs y; exact ⟨z, hz⟩
    · obtain ⟨z, hz⟩ := hc k; exact ⟨z, hz⟩
    · obtain ⟨z, hz⟩ := hv e; exact ⟨z, hz⟩
  obtain ⟨z, hz⟩ := hle hx
  exact ⟨z, hz⟩

theorem isProj_empty {R : Type} [CommRing R] {X : SmallScheme₂} [IsEmpty X] (b : X ⟶ Sp R) : IsProj b :=
  ⟨0, isInitialOfIsEmpty.to _, inferInstance, isInitialOfIsEmpty.hom_ext _ _⟩

theorem proj {R : Type} [CommRing R] {W : SmallScheme₂} {r : ℕ} {f : Fin r → Γ(Sp R, ⊤)} {h : Fin 0 → Γ(Sp R, ⊤)}
    {p : W ⟶ Sp R} (C : Ch W r 0 0) (hW : C.IsUniversalBlowup p f h) : IsProj p ∧ IsProper p := by
  suffices H : IsProj p from ⟨H, H.isProper⟩
  rcases r with _ | M
  · have : IsEmpty W := ⟨fun x ↦ by obtain ⟨i, -⟩ := C.cov x; exact i.elim0⟩
    exact isProj_empty p
  obtain rfl : h = fun e ↦ e.elim0 := funext fun e ↦ e.elim0
  obtain ⟨t, a, ht, ha⟩ := toP C hW (ProjectiveBlowupCharts.chP R M) (ProjectiveBlowupCharts.isW_projectiveSpace_charts _)
  have hcl : ∀ i, IsClosedImmersion (a i) := fun i ↦ by
    have : IsAffine ((ProjectiveBlowupCharts.chP R M).A i) := by dsimp [ProjectiveBlowupCharts.chP]; infer_instance
    have e : a i ≫ (ProjectiveBlowupCharts.chP R M).j i ≫ ProjSpace.π R M = C.j i ≫ p := by
      rw [← Category.assoc, (ha i).1.w, Category.assoc, ht]
    refine closed_chart C hW i (a i) (fun y ↦ ⟨fn ((ProjectiveBlowupCharts.chP R M).j i ≫ ProjSpace.π R M) y, ?_⟩)
      (fun k ↦ ⟨_, (ha i).2 k⟩) (fun e ↦ e.elim0)
    rw [← fn_comp, e]
  have : IsClosedImmersion t :=
    local_target t (ProjectiveBlowupCharts.chP R M).A (ProjectiveBlowupCharts.chP R M).j (ProjectiveBlowupCharts.chP R M).cov C.A C.j a (fun i ↦ (ha i).1) hcl
  exact ⟨M, t, inferInstance, ht⟩
end BlowupProjective
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ImmersionLocalOnTarget
open FunctionPullbackUnits BlowupRelationFamilies BlowupUniversalProperty₂ BlowupSeparatedQuasiCompact BlowupProjective
attribute [local instance] MvPolynomial.gradedAlgebra

theorem local_target' {P : MorphismProperty Scheme} [IsZariskiLocalAtTarget P] [P.RespectsRight @IsOpenImmersion]
    {X Y : SmallScheme₂} (t : X ⟶ Y) {I : Type} (V : I → SmallScheme₂) (jv : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (jv i)]
    (U : I → SmallScheme₂) (ju : ∀ i, U i ⟶ X) (cov : ∀ x, ∃ i, x ∈ Set.range (ju i)) (a : ∀ i, U i ⟶ V i)
    (sq : ∀ i, IsPullback (a i) (ju i) (jv i) t) (hP : ∀ i, P (a i)) : P t := by
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (fun i ↦ (jv i).opensRange) ?_ fun i ↦ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨i, y, rfl⟩ := cov x
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨i, ?_⟩
    change t (ju i y) ∈ Set.range (jv i)
    rw [← Scheme.Hom.comp_apply, ← (sq i).w, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  · refine (P.arrow_mk_iso_iff (morphismRestrictOpensRange t (jv i))).mpr ?_
    have h := hP i
    rw [← (sq i).flip.isoPullback_hom_snd] at h
    exact (MorphismProperty.cancel_left_of_respectsIso P _ _).1 h

theorem immersion_of {X Y : SmallScheme₂} (t : X ⟶ Y) {I : Type} (V : I → SmallScheme₂) (jv : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (jv i)]
    (U : I → SmallScheme₂) (ju : ∀ i, U i ⟶ X) (cov : ∀ x, ∃ i, x ∈ Set.range (ju i)) (a : ∀ i, U i ⟶ V i)
    (sq : ∀ i, IsPullback (a i) (ju i) (jv i) t) (hP : ∀ i, IsClosedImmersion (a i)) : IsImmersion t := by
  have : IsZariskiLocalAtTarget (@IsImmersion : MorphismProperty Scheme.{0}) := inferInstance
  have : MorphismProperty.RespectsRight (@IsImmersion : MorphismProperty Scheme.{0}) @IsOpenImmersion :=
    ⟨fun i hi f hf ↦ by have := hi; have := hf; infer_instance⟩
  exact local_target' (P := (@IsImmersion : MorphismProperty Scheme.{0})) t V jv U ju cov a sq
    fun i ↦ (inferInstance : IsImmersion (a i))
end ImmersionLocalOnTarget
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace FiniteTypeCompactification
open FunctionPullbackUnits BlowupRelationFamilies BlowupUniversalProperty₂ BlowupSeparatedQuasiCompact BlowupProjective ImmersionLocalOnTarget
attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_generators_of_locallyOfFiniteType {κ : Type} [Field κ] {S : SmallScheme₂} [IsAffine S] (a : S ⟶ Sp κ) [LocallyOfFiniteType a] :
    ∃ (N : ℕ) (g : Fin N → Γ(S, ⊤)), ∀ y : Γ(S, ⊤),
      y ∈ Subring.closure (Set.range (fun c : κ ↦ fn a ((Scheme.ΓSpecIso (.of κ)).inv c)) ∪ Set.range g) := by
  have h1 : RingHom.FiniteType a.appTop.hom :=
    (HasRingHomProperty.iff_of_isAffine (P := (@LocallyOfFiniteType : MorphismProperty Scheme.{0}))).1 inferInstance
  let φ : κ →+* Γ(S, ⊤) := a.appTop.hom.comp (Scheme.ΓSpecIso (.of κ)).inv.hom
  have h2 : φ.FiniteType := h1.comp (RingHom.FiniteType.of_surjective _ fun y ↦
    ⟨(Scheme.ΓSpecIso (.of κ)).hom y, (Scheme.ΓSpecIso (.of κ)).hom_inv_id_apply y⟩)
  let _ := φ.toAlgebra
  obtain ⟨s, hs⟩ := h2.out
  refine ⟨s.card, fun k ↦ (s.equivFin.symm k : Γ(S, ⊤)), fun y ↦ ?_⟩
  have hy : y ∈ (Algebra.adjoin κ (s : Set Γ(S, ⊤))).toSubring := by rw [hs]; trivial
  rw [Algebra.adjoin_eq_ring_closure] at hy
  refine Subring.closure_mono ?_ hy
  rintro _ (⟨c, rfl⟩ | hx)
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr ⟨s.equivFin ⟨_, hx⟩, by simp⟩

theorem cpt {κ : Type} [Field κ] {S W : SmallScheme₂} [IsAffine S] (a : S ⟶ Sp κ) [LocallyOfFiniteType a] {r : ℕ}
    {f : Fin r → Γ(S, ⊤)} {h : Fin 0 → Γ(S, ⊤)} {p : W ⟶ S} (C : Ch W r 0 0) (hW : C.IsUniversalBlowup p f h) :
    ∃ (X : SmallScheme₂) (b : X ⟶ Sp κ) (j : W ⟶ X), IsProj b ∧ IsOpenImmersion j ∧ j ≫ b = p ≫ a := by
  rcases r with _ | M
  · have : IsEmpty W := ⟨fun x ↦ by obtain ⟨i, -⟩ := C.cov x; exact i.elim0⟩
    exact ⟨W, p ≫ a, 𝟙 W, isProj_empty _, inferInstance, Category.id_comp _⟩
  obtain rfl : h = fun e ↦ e.elim0 := funext fun e ↦ e.elim0
  obtain ⟨N, g, hg⟩ := exists_generators_of_locallyOfFiniteType a
  obtain ⟨K, hK⟩ : ∃ K, (N + 1) * (M + 1) = K + 1 :=
    ⟨((N + 1) * (M + 1)).pred, (Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos M))).symm⟩
  let ix : Fin (N + 1) × Fin (M + 1) ≃ Fin (K + 1) := finProdFinEquiv.trans (finCongr hK)
  let α : Fin (N + 1) → Γ(S, ⊤) := Fin.cons 1 g
  let σ : Fin (M + 1) → Fin (K + 1) := fun i ↦ ix (0, i)
  let c' : ∀ i, Fin (K + 1) → Γ(C.A i, ⊤) := fun i l ↦ fn (C.j i ≫ p) (α (ix.symm l).1) * C.c i (ix.symm l).2
  have hc0 : ∀ i m, c' i (ix (0, m)) = C.c i m := fun i m ↦ by
    simp only [c', Equiv.symm_apply_apply, α, Fin.cons_zero, fn_one, one_mul]
  have hcs : ∀ i (s : Fin N) m, c' i (ix (s.succ, m)) = fn (C.j i ≫ p) (g s) * C.c i m := fun i s m ↦ by
    simp only [c', Equiv.symm_apply_apply, α, Fin.cons_succ]
  have E : ∀ i, ChartEquations 0 (C.j i ≫ p ≫ a) (fun _ ↦ 0) (fun e ↦ e.elim0) (σ i) (c' i) (fun e ↦ e.elim0) := fun i ↦
    ⟨by rw [hc0]; exact C.one i, fun k ↦ by simp [fn_zero], fun e ↦ e.elim0⟩
  have R : ∀ (i k : Fin (M + 1)) (B : SmallScheme₂) (a1 : B ⟶ C.A i) (b1 : B ⟶ C.A k), a1 ≫ C.j i = b1 ≫ C.j k →
      (∀ l, fn a1 (c' i l) = fn a1 (c' i (σ k)) * fn b1 (c' k l)) ∧
      ∀ e : Fin 0, fn a1 ((fun e ↦ e.elim0 : Fin 0 → Γ(C.A i, ⊤)) e) =
        fn a1 (c' i (σ k)) ^ 0 * fn b1 ((fun e ↦ e.elim0 : Fin 0 → Γ(C.A k, ⊤)) e) := by
    intro i k B a1 b1 e
    refine ⟨fun l ↦ ?_, fun e ↦ e.elim0⟩
    have hp : fn (a1 ≫ C.j i ≫ p) (α (ix.symm l).1) = fn (b1 ≫ C.j k ≫ p) (α (ix.symm l).1) := by
      rw [← Category.assoc, e, Category.assoc]
    rw [hc0]
    show fn a1 (fn (C.j i ≫ p) _ * C.c i _) = fn a1 (C.c i k) * fn b1 (fn (C.j k ≫ p) _ * C.c k _)
    rw [fn_mul, fn_mul, ← fn_comp, ← fn_comp, hp, (C.rel i k B a1 b1 e).1 (ix.symm l).2]
    ring
  obtain ⟨t, a', ht, ha⟩ := glue_into (ProjectiveBlowupCharts.chP κ K) (ProjectiveBlowupCharts.isW_projectiveSpace_charts _) C.A C.j C.cov σ c'
    (fun _ e ↦ e.elim0) (p ≫ a) E R
  have ov' : ∀ i k x, C.j k x ∈ Set.range (C.j i) ↔ x ∈ (C.A k).basicOpen (c' k (σ i)) := fun i k x ↦ by
    rw [hc0]; exact C.ov k i x
  have sq := fun i ↦ isPullback_into (ProjectiveBlowupCharts.chP κ K) C.cov ov' t a' (fun i ↦ (ha i).1) (fun i k ↦ (ha i).2.1 k) i
  have hcl : ∀ i, IsClosedImmersion (a' i) := fun i ↦ by
    have : IsAffine ((ProjectiveBlowupCharts.chP κ K).A (σ i)) := by dsimp [ProjectiveBlowupCharts.chP]; infer_instance
    have e : a' i ≫ (ProjectiveBlowupCharts.chP κ K).j (σ i) ≫ ProjSpace.π κ K = (C.j i ≫ p) ≫ a := by
      rw [← Category.assoc, (sq i).w, Category.assoc, ht, Category.assoc]
    have hr : ∀ z, fn (a' i) (fn ((ProjectiveBlowupCharts.chP κ K).j (σ i) ≫ ProjSpace.π κ K) z) = fn (C.j i ≫ p) (fn a z) :=
      fun z ↦ by rw [← fn_comp, e, fn_comp]
    have hle : Subring.closure (Set.range (fun c : κ ↦ fn a ((Scheme.ΓSpecIso (.of κ)).inv c)) ∪ Set.range g) ≤
        ((a' i).appTop.hom.range).comap (C.j i ≫ p).appTop.hom := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨c, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨_, hr _⟩
      · refine ⟨(ProjectiveBlowupCharts.chP κ K).c (σ i) (ix (s.succ, i)), ?_⟩
        change fn (a' i) _ = fn (C.j i ≫ p) (g s)
        rw [(ha i).2.1, hcs, C.one, mul_one]
    refine closed_chart C hW i (a' i) (fun y ↦ ?_) (fun k ↦ ⟨_, ((ha i).2.1 (ix (0, k))).trans (hc0 i k)⟩)
      (fun e ↦ e.elim0)
    obtain ⟨z, hz⟩ := hle (hg y)
    exact ⟨z, hz⟩
  have : IsImmersion t := immersion_of t (fun i ↦ (ProjectiveBlowupCharts.chP κ K).A (σ i)) (fun i ↦ (ProjectiveBlowupCharts.chP κ K).j (σ i))
    C.A C.j C.cov a' sq hcl
  have : QuasiCompact p := qc C hW
  have : QuasiCompact (t ≫ ProjSpace.π κ K) := by rw [ht]; infer_instance
  have : QuasiCompact t := QuasiCompact.of_comp t (ProjSpace.π κ K)
  refine ⟨t.image, t.imageι ≫ ProjSpace.π κ K, t.toImage, ⟨K, t.imageι, inferInstance, rfl⟩, inferInstance, ?_⟩
  rw [Scheme.Hom.toImage_imageι_assoc, ht]
end FiniteTypeCompactification
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality

theorem stW : BlowupTowerProperties where
  ex := fun n f h ↦ NaiveBlowupExistence.ex _ n f h
  map := fun C C' hnm hW hs ↦ BlowupFunctoriality.map C C' hnm hW hs
  bc := fun C sq hW ↦ ⟨_, NaiveBlowupBaseChange.bc C sq hW⟩
  chart := fun C hW ↦ ⟨fun i ↦ (BlowupSeparatedQuasiCompact.chart_props C hW i).1, BlowupSeparatedQuasiCompact.locallyOfFiniteType_of_universal C hW, BlowupSeparatedQuasiCompact.qc C hW,
    BlowupSeparatedQuasiCompact.sep C hW, BlowupIsoOverUnit.isoOver C hW⟩

theorem stWp : StWp where
  proj := fun C hW ↦ BlowupProjective.proj C hW
  cpt := by intros; exact FiniteTypeCompactification.cpt _ _ (by assumption)
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MorphismProperty
noncomputable section
namespace EtaleDuality
namespace ExcisionOpenSection
theorem pt_comp {Ω : Type} [Field Ω] [IsAlgClosed Ω] {A B : SmallScheme₂} (u : Sp Ω ⟶ A) (v : A ⟶ B) :
    (GPt.mk (X := B) Ω (u ≫ v)).pt = v (GPt.mk (X := A) Ω u).pt :=
  Scheme.Hom.comp_apply u v _
set_option backward.isDefEq.respectTransparency.types false in
theorem open_section {A B : SmallScheme₂} (q : A ⟶ B) [Etale q] (σ : B ⟶ A) (h : σ ≫ q = 𝟙 B) : IsOpenImmersion σ := by
  have : HasOfPostcompProperty @IsOpenImmersion @Etale := by
    rw [hasOfPostcompProperty_iff_le_diagonal]
    intro X Y f hf
    have : Etale f := hf
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal f))
  have : IsOpenImmersion (σ ≫ q) := by rw [h]; infer_instance
  exact of_postcomp (W := @IsOpenImmersion) (W' := @Etale) σ q ‹Etale q› ‹_›
theorem exists_nbhd {S V F : SmallScheme₂} (p : V ⟶ S) [Etale p] (i : F ⟶ S) [IsClosedImmersion i] (s : F ⟶ V) (h : s ≫ p = i) :
    ∃ U : V.Opens, ∀ x : GPt S, x.pt ∈ Set.range i → ∃! y : Sp x.Ω ⟶ U, y ≫ U.ι ≫ p = x.x := by
  let σ : F ⟶ pullback p i := pullback.lift s (𝟙 F) (by simpa using h)
  have hσf : σ ≫ pullback.fst p i = s := pullback.lift_fst _ _ _
  have hσs : σ ≫ pullback.snd p i = 𝟙 F := pullback.lift_snd _ _ _
  have : IsOpenImmersion σ := open_section (pullback.snd p i) σ hσs
  have hcl : IsClosed ((pullback.fst p i) '' (Set.range σ)ᶜ) :=
    (pullback.fst p i).isClosedEmbedding.isClosedMap _ σ.isOpenEmbedding.isOpen_range.isClosed_compl
  let U : V.Opens := ⟨_, hcl.isOpen_compl⟩
  have hinj : Function.Injective (pullback.fst p i) := (pullback.fst p i).isClosedEmbedding.injective
  have hr : Set.range U.ι = ((pullback.fst p i) '' (Set.range σ)ᶜ)ᶜ := Scheme.Opens.range_ι U
  refine ⟨U, fun x hx => ?_⟩
  obtain ⟨x', hx'⟩ := res_factor_closed i x hx
  have h0 : (GPt.mk (X := V) x.Ω (x' ≫ s)).pt ∈ Set.range U.ι := by
    rw [hr]
    rintro ⟨w, hw, e⟩
    refine hw ⟨(GPt.mk (X := F) x.Ω x').pt, hinj ?_⟩
    rw [e, ← hσf, pt_comp, Scheme.Hom.comp_apply]
  obtain ⟨y₀, hy₀⟩ := res_factor_open U.ι (GPt.mk (X := V) x.Ω (x' ≫ s)) h0
  have hy₀' : y₀ ≫ U.ι = x' ≫ s := hy₀
  refine ⟨y₀, ?_, fun y hy => ?_⟩
  · show y₀ ≫ U.ι ≫ p = x.x
    rw [← Category.assoc, hy₀', Category.assoc, h, hx']
  · have e1 : (y ≫ U.ι) ≫ p = x' ≫ i := by rw [Category.assoc, hy, hx']
    let t : Sp x.Ω ⟶ pullback p i := pullback.lift (y ≫ U.ι) x' e1
    have ht1 : t ≫ pullback.fst p i = y ≫ U.ι := pullback.lift_fst _ _ _
    have ht2 : t ≫ pullback.snd p i = x' := pullback.lift_snd _ _ _
    have h1 : (GPt.mk (X := pullback p i) x.Ω t).pt ∈ Set.range σ := by
      by_contra hc
      have hm : (GPt.mk (X := V) x.Ω (y ≫ U.ι)).pt ∈ Set.range U.ι := by
        rw [pt_comp]
        exact ⟨_, rfl⟩
      rw [hr] at hm
      refine hm ⟨_, hc, ?_⟩
      rw [← ht1, pt_comp]
    obtain ⟨b, hb⟩ := res_factor_open σ (GPt.mk (X := pullback p i) x.Ω t) h1
    have hb' : b ≫ σ = t := hb
    have hbx : b = x' := by
      rw [← ht2, ← hb', Category.assoc, hσs, Category.comp_id]
    have : y ≫ U.ι = y₀ ≫ U.ι := by
      rw [← ht1, ← hb', hbx, Category.assoc, hσf, hy₀']
    exact (cancel_mono U.ι).1 this
end ExcisionOpenSection
variable {Λ : Type} [Field Λ]
theorem stExc (hL : StLimHom Λ) : ProEtaleExcision Λ := by
  intro S S' F _ _ g i _ i' hg hi K L hK hC hV m c hc
  obtain ⟨I, _, _, D, π, ⟨hl⟩, hD⟩ := hg
  have hQ : ∀ j, IsQuasiCompactSeparated (D.obj j).left := fun j => over_isQuasiCompactSeparated_left (D.obj j) (hD j).2
  have hA : ∀ ⦃j k⦄ (a : j ⟶ k), IsAffineHom (D.map a).left := fun _ _ a => over_isAffineHom_left (D.map a) (hD _).2 (hD _).2
  obtain ⟨i₀⟩ : Nonempty I := IsCofiltered.nonempty
  let y : DerivedArrowOver (D.obj i₀).hom m ((derivedEtalePullback Λ (D.obj i₀).hom).obj K) L := (DerivedArrowOver.cartesianArrow (D.obj i₀).hom K).comp c (D.obj i₀).hom m
  have key : ∀ {T : SmallScheme₂} (b : T ⟶ (D.obj i₀).left) (a : T ⟶ S) (w : b ≫ (D.obj i₀).hom = a),
      (DerivedArrowOver.tr K b (D.obj i₀).hom a w).comp y a m = (DerivedArrowOver.cartesianArrow a K).comp c a m := by
    intro T b a w
    rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.tr K b (D.obj i₀).hom a w) (DerivedArrowOver.cartesianArrow (D.obj i₀).hom K) c w (Category.comp_id _)
      (Category.comp_id a) (add_zero 0) (zero_add m) (zero_add m), DerivedArrowOver.tr_comp_cart_eq_cart]
  obtain ⟨j, a, ha⟩ := (hL I D (Cone.mk _ π) hl hQ hA L K hC hK m).2 i₀ y (by
    have := key (π.app i₀).left g (Over.w _)
    exact this.trans hc)
  have hj : (DerivedArrowOver.cartesianArrow (D.obj j).hom K).comp c (D.obj j).hom m = 0 := (key (D.map a).left _ (Over.w _)).symm.trans ha
  have := (hD j).1
  have hs : (i' ≫ (π.app j).left) ≫ (D.obj j).hom = i := by
    rw [Category.assoc, Over.w (π.app j)]
    exact hi
  obtain ⟨U, hU⟩ := ExcisionOpenSection.exists_nbhd (D.obj j).hom i _ hs
  have hz : (DerivedArrowOver.cartesianArrow (U.ι ≫ (D.obj j).hom) K).comp c (U.ι ≫ (D.obj j).hom) m = 0 := by
    rw [← DerivedArrowOver.tr_comp_cart_eq_cart K U.ι (D.obj j).hom (U.ι ≫ (D.obj j).hom) rfl,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.tr K U.ι (D.obj j).hom _ rfl) (DerivedArrowOver.cartesianArrow (D.obj j).hom K) c rfl (Category.comp_id _)
      (Category.comp_id _) (add_zero 0) (zero_add m) (zero_add m), hj, DerivedArrowOver.comp_zero]
  obtain ⟨b, -, hb⟩ := res_excision (g := U.ι ≫ (D.obj j).hom) i.isClosedEmbedding.isClosed_range hU hV hK
    (DerivedArrowOver.cart_isCartesianOfDegree _ K) m 0
  exact (hb c hz).trans (hb 0 (DerivedArrowOver.comp_zero _ _ _)).symm
end EtaleDuality
end
end
