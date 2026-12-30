import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.NegligibleBlockStrata
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FiniteEnds
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PositiveSlope
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.NegligibleStrata
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.OperatorAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.SplitPairs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.NegligibleStrata

noncomputable section

namespace ArtinAllFieldsProofs.DiscComplexOperators
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂
open HomologicalComplex (homologyMap)
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [CharZero 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] {𝔅 : Type} [Ring 𝔅] [Algebra (ResidueField 𝔒) 𝔅]

set_option maxHeartbeats 4000000 in
theorem on_trait (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (clear : P.Clear ((residue 𝔒).comp 𝔡.f)) (𝕄 : Tail 𝔒) {ϖ : 𝔒} (irr : Irreducible ϖ) (z : List (DeepModulusLetter C.S 𝔡.w.rings.Λ) →₀ 𝔒)
    (nil : NilOn (.span {(.C ϖ : DiscRing₂ 𝔒)}) (𝕄.cx.map (𝔡.proj P.B P.y P.π)) (𝕄.cx.map (evalWords (fun c => (.C c : DiscRing₂ 𝔒)) (𝔡.op P.B P.y P.π {true}) z : End _)))
    {v : DeepModulusLetter C.S 𝔯.Λ → 𝔅} (inner : P.Inner ((algebraMap 𝔒 (FractionRing 𝔒)).comp 𝔡.f) (algebraMap 𝔒 _) (residue 𝔒) v)
    (o : DeepModulusLetter C.S 𝔡.w.rings.Λ → DeepModulusLetter C.S 𝔯.Λ) (ho : ∀ ν, ∃ h, o ν = ⟨ν.T, ν.mdl, fun g => Iwasawa.integral (B := 𝔯.Λ) (G := ClassGroupModTorsion C.S) (ν.l g) 1, h⟩) :
    IsNilpotent (evalWords (residue 𝔒) (v ∘ o) z) := by
  classical
  let K := FractionRing 𝔒
  let x : 𝔯.Λ →+* K := (algebraMap 𝔒 K).comp 𝔡.f
  let Rg := 𝔡.w.rings
  let cC : 𝔒 → DiscRing₂ 𝔒 := fun a => MvPowerSeries.C a
  let le₁ : ∀ b : Bool, C.D.faces n 1 C.S {b} ≤ C.D.faces n 1 C.S .univ := fun b _ => allow_le _ _ (Set.subset_univ _)
  let le₀ : ∀ b : Bool, C.D.faces n 1 C.S ∅ ≤ C.D.faces n 1 C.S {b} := fun b _ => allow_le _ _ (Set.empty_subset _)
  have suF : ∀ ℰ m, C.D.X.IsSupp (C.D.lev C.S m) (C.D.faces n 1 C.S ℰ m) := fun ℰ m => C.D.X.isSupp_allow (C.D.isLev C.S m)
  have suB : ∀ m, C.D.X.IsSupp (C.D.lev C.S m) ((⊥ : ℕ → Set (Pos C.D.K)) m) := fun m _ h => False.elim h
  let sup : Option (Set Bool) → ℕ → Set (Pos C.D.K) := fun j => j.elim ⊥ (C.D.faces n 1 C.S)
  have hsup : ∀ j m, C.D.X.IsSupp (C.D.lev C.S m) (sup j m) := fun j => by cases j with
    | none => exact suB
    | some ℰ => exact suF ℰ
  have disc : IsUnit (P.at_ 𝔡.f).disc := by
    have d := clear.disc
    have e : (P.at_ ((residue 𝔒).comp 𝔡.f)).disc = residue 𝔒 (P.at_ 𝔡.f).disc := by
      simp [Step.at_, Datum.disc, Sh.disc, Datum.map]
    rw [e] at d
    exact (residue_ne_zero_iff_isUnit _).1 d
  let 𝔄 : Type 1 := ArtinAllFieldsProofs.DiscComplexOperators.OpAlg 𝔡 n
  let act : (ℕ → Set (Pos C.D.K)) → Act 𝔒 𝔄 := fun 𝒜 =>
    ⟨ArtinAllFieldsProofs.DiscComplexOperators.discComplex P 𝔡 𝒜, ArtinAllFieldsProofs.DiscComplexOperators.discFreeAlgebraAction P 𝔡 𝒜, ArtinAllFieldsProofs.DiscComplexOperators.discComplex_flat P 𝔡 𝒜, ArtinAllFieldsProofs.DiscComplexOperators.discComplex_exists_subsingleton_above P 𝔡 𝒜⟩
  let rs : ∀ {𝒜 𝒜' : ℕ → Set (Pos C.D.K)} (le : 𝒜' ≤ 𝒜) (_ : ∀ m, C.D.X.IsSupp (C.D.lev C.S m) (𝒜 m) ∧ C.D.X.IsSupp (C.D.lev C.S m) (𝒜' m)), (act 𝒜).Hom (act 𝒜') :=
    fun le h => ⟨ArtinAllFieldsProofs.DiscComplexOperators.discFibreRestriction P 𝔡 le, fun T => ArtinAllFieldsProofs.DiscComplexOperators.discFreeAlgebraAction_comp_restriction P 𝔡 le h T⟩
  have ends : ∀ b : Bool, ∃ (B : Act 𝔒 𝔄) (i : B.Hom (act (C.D.faces n 1 C.S .univ))) (j : B.Hom (act (C.D.faces n 1 C.S {b}))),
      (∃ r, Betti (MvPowerSeries.C (p : 𝔒) : DiscRing₂ 𝔒) B.Y r) ∧ CyclicPatchedModules.IsSplit i.1 (ArtinAllFieldsProofs.DiscComplexOperators.discFibreRestriction P 𝔡 (le₁ (!b))) ∧ CyclicPatchedModules.IsSplit j.1 (ArtinAllFieldsProofs.DiscComplexOperators.discFibreRestriction P 𝔡 (le₀ b)) := fun b => by
    obtain ⟨Y, i, ⟨r, hr⟩, sp, sp'⟩ := P.exists_end 𝔡 disc b
    obtain ⟨op, hop⟩ := ArtinAllFieldsProofs.DiscComplexOperators.exists_kerAlg sp (fun T => ArtinAllFieldsProofs.DiscComplexOperators.discFreeAlgebraAction_comp_restriction P 𝔡 (le₁ (!b)) (fun m => ⟨suF _ m, suF _ m⟩) T)
    refine ⟨⟨Y, op, fun k => ?_, ?_⟩, ⟨i, hop⟩, ⟨i ≫ ArtinAllFieldsProofs.DiscComplexOperators.discFibreRestriction P 𝔡 (le₁ b), fun T => ?_⟩, ⟨r, by rw [map_natCast]; exact hr⟩, sp, sp'⟩
    · obtain ⟨a, _, ha, -⟩ := sp.2 k
      have := ArtinAllFieldsProofs.DiscComplexOperators.discComplex_flat P 𝔡 (C.D.faces n 1 C.S .univ) k
      exact Module.Flat.of_retract (i.f k).hom a.hom (LinearMap.ext fun v => congr($(ha).hom v))
    · obtain ⟨d, hd⟩ := ArtinAllFieldsProofs.DiscComplexOperators.discComplex_exists_subsingleton_above P 𝔡 (C.D.faces n 1 C.S .univ)
      refine ⟨d, fun k hk => ?_⟩
      obtain ⟨a, _, ha, -⟩ := sp.2 k
      have := hd k hk
      exact Function.Injective.subsingleton (f := (i.f k).hom) (Function.LeftInverse.injective (g := a.hom) fun v => congr($(ha).hom v))
    · show op T ≫ i ≫ _ = (i ≫ _) ≫ _
      rw [← Category.assoc, hop T, Category.assoc, Category.assoc]
      exact congrArg (i ≫ ·) (ArtinAllFieldsProofs.DiscComplexOperators.discFreeAlgebraAction_comp_restriction P 𝔡 (le₁ b) (fun m => ⟨suF _ m, suF _ m⟩) T)
  obtain ⟨Bf, i, jf, fin, sp, spf⟩ := ends false
  obtain ⟨Bt, it, i', fin', spt, sp'⟩ := ends true
  let q := rs (le₁ true) (fun m => ⟨suF _ m, suF _ m⟩)
  let q' := rs (le₀ true) (fun m => ⟨suF _ m, suF _ m⟩)
  let r := rs (𝒜 := C.D.faces n 1 C.S ∅) (𝒜' := ⊥) bot_le (fun m => ⟨suF _ m, suB m⟩)
  obtain ⟨e₁, -, res₁⟩ := ArtinAllFieldsProofs.DiscComplexOperators.exists_fibre P 𝔡 (RingHom.id 𝔒) sup hsup
  have ae := (factorsThroughGerm_of_isLim 𝔯.lim).comp 𝔡.f
  have ns : ∀ m, (up P.B).Inv C.D.X (C.D.faces n 1 C.S ∅ m) ∧ (up P.B).Inv C.D.X ((⊥ : ℕ → Set (Pos C.D.K)) m) := fun m =>
    ⟨Face.blk_inv (C.D.isLev C.S m) (fun v _ => .inl (P.B.le v)) _, fun _ _ _ _ _ _ m => False.elim m⟩
  have near : Near (residue 𝔒) ((ArtinAllFields.OperatorCalculus.tens MvPowerSeries.constantCoeff).cx.map r.1) := by
    have k := Num.near_res (D := C.D) (S := C.S) (y := P.y) (x := 𝔡.f.comp 𝔯.x) (𝒜 := C.D.faces n 1 C.S ∅) (𝒜' := ⊥) bot_le
      (fun m => ⟨suF _ m, suB m⟩) P.ok ae C.large.toFull (residue 𝔒) (by simpa using clear.char) (B := up P.B) P.wild ns P.test
      (Filter.Eventually.of_forall fun m I hI f => by
        obtain ⟨a, b⟩ := ArtinAllFieldsProofs.DiscComplexOperators.faces_strata P.pos hI.1 f
        exact ArtinAllFieldsProofs.DiscComplexOperators.negligible_frac ((residue 𝔒).comp (𝔡.f.comp 𝔯.x)) (clear.strata _ a b))
    have e := res₁ (some ∅) none bot_le
    exact ArtinAllFieldsProofs.DiscComplexOperators.near_conj _ (e₁ (some ∅)).symm (e₁ none).symm ((Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 e)).symm) k
  have perf : Perf (p : 𝔒) ((ArtinAllFields.OperatorCalculus.tens MvPowerSeries.constantCoeff).cx.obj (act ⊥).Y) := by
    obtain ⟨c, sl⟩ := P.slope
    obtain ⟨rk, h⟩ := Num.perf_bcx_of_isSlope (D := C.D) (S := C.S) (y := P.y) (x := 𝔡.f.comp 𝔯.x) (𝒜 := ⊥) (B := up P.B) P.ok ae (.inl rfl) P.nb P.wild P.test.isTower sl
    obtain ⟨u, hu⟩ := disc.exists_right_inv
    have h' := ArtinAllFieldsProofs.DiscComplexOperators.betti_unit (IsUnit.of_mul_eq_one_right _ hu) h
    have e : (p : 𝔒) * 𝔡.f (𝔯.x P.y.disc) * u = p := by
      have : (P.at_ 𝔡.f).disc = 𝔡.f (𝔯.x P.y.disc) := by simp [Step.at_, Datum.disc, Sh.disc, Datum.map]
      rw [mul_assoc, ← this, hu, mul_one]
    exact ArtinAllFieldsProofs.DiscComplexOperators.perf_iso (e₁ none).symm ⟨rk, e ▸ h'⟩
  let zz : 𝔄 := evalWords cC (fun ν : DeepModulusLetter C.S Rg.Λ => FreeAlgebra.ι (DiscRing₂ 𝔒) (C.katz Rg (n + 1) ν.l)) z
  have hz : (act (C.D.faces n 1 C.S {true})).op zz = evalWords (fun c => (MvPowerSeries.C c : DiscRing₂ 𝔒)) (𝔡.op P.B P.y P.π {true}) z := by
    show (ArtinAllFieldsProofs.DiscComplexOperators.discFreeAlgebraAction P 𝔡 _).toRingHom zz = _
    rw [ArtinAllFieldsProofs.DiscComplexOperators.map_evalListPolynomial (ArtinAllFieldsProofs.DiscComplexOperators.discFreeAlgebraAction P 𝔡 _).toRingHom cC cC (fun a y => map_smul (ArtinAllFieldsProofs.DiscComplexOperators.discFreeAlgebraAction P 𝔡 _) (cC a) y)]
    refine congrArg (evalWords cC · z) (funext fun ν => ?_)
    exact ArtinAllFieldsProofs.DiscComplexOperators.discFreeAlgebraAction_ι P 𝔡 _ _
  obtain ⟨Q, d, hQ, key⟩ := exists_slope (L := K) 𝕄 irr (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : 𝔒) ≠ 0) i q i' q' r sp sp' near fin fin' perf
    (z := zz) (by rw [hz]; exact nil)
  suffices dr : P.Drops x (evalWords (algebraMap 𝔒 K) (fun ν : DeepModulusLetter C.S 𝔯.Λ => P.op x ⊥ (C.katz 𝔯 _ ν.l)) (ArtinAllFieldsProofs.DiscComplexOperators.substP (z.mapDomain (List.map o)) Q)) by
    have h := inner _ dr
    rw [ArtinAllFieldsProofs.DiscComplexOperators.residue_wordEval_subst_eq_pow_of_map_eq_X_pow _ _ _ hQ, ArtinAllFieldsProofs.DiscComplexOperators.wordEval_mapDomain] at h
    exact ⟨d, h⟩
  intro w hw k
  obtain ⟨e, op, res⟩ := ArtinAllFieldsProofs.DiscComplexOperators.exists_fibre P 𝔡 (algebraMap 𝔒 K) sup hsup
  let xC : DiscRing₂ 𝔒 →+* K := (algebraMap 𝔒 K).comp MvPowerSeries.constantCoeff
  let Φ : ∀ j, 𝔄 →+* End (P.cx x (sup j)) := fun j =>
    (ArtinAllFields.OperatorCalculus.Lift.map ⟨ArtinAllFields.OperatorCalculus.tens xC, e j⟩).comp (ArtinAllFieldsProofs.DiscComplexOperators.discFreeAlgebraAction P 𝔡 (sup j)).toRingHom
  have Φι : ∀ j T, Φ j (FreeAlgebra.ι _ T) = P.op x (sup j) (fun i => (T i).push (ArtinAllFieldsProofs.DiscComplexOperators.stageAugmentation C 𝔯 i) _) := fun j T => by
    show (e j).inv ≫ (ArtinAllFields.OperatorCalculus.tens xC).cx.map (ArtinAllFieldsProofs.DiscComplexOperators.discFreeAlgebraAction P 𝔡 (sup j) (FreeAlgebra.ι _ T)) ≫ (e j).hom = _
    rw [ArtinAllFieldsProofs.DiscComplexOperators.discFreeAlgebraAction_ι, op j T, Iso.inv_hom_id_assoc]
  have Φs : ∀ j (a : 𝔒) y, Φ j (cC a • y) = algebraMap 𝔒 K a • Φ j y := fun j a y => by
    show (e j).inv ≫ (ArtinAllFields.OperatorCalculus.tens xC).cx.map (ArtinAllFieldsProofs.DiscComplexOperators.discFreeAlgebraAction P 𝔡 (sup j) (cC a • y)) ≫ (e j).hom = _ • ((e j).inv ≫ _ ≫ (e j).hom)
    rw [map_smul, ArtinAllFields.OperatorCalculus.Coeff.coeffComplex_map_smul, Linear.smul_comp, Linear.comp_smul]
    congr 1
  obtain ⟨w₀, c, hc, ew⟩ := ArtinAllFieldsProofs.DiscComplexOperators.exists_clear (R := 𝔒) w
  let lift : C.D.Ops (n + 1) C.S 𝔯.R → C.D.Ops (n + 1) C.S Rg.R := fun T i => (T i).push (algebraMap (𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1)) _
  let ww : 𝔄 := evalLetters cC (fun T => FreeAlgebra.ι (DiscRing₂ 𝔒) (lift T)) w₀
  have Φw : ∀ j, Φ j ww = c • evalLetters id (P.op x (sup j)) w := fun j => by
    rw [ArtinAllFieldsProofs.DiscComplexOperators.map_evalLinearCombination (Φ j) cC (algebraMap 𝔒 K) (Φs j)]
    have back : ∀ T, Φ j (FreeAlgebra.ι _ (lift T)) = P.op x (sup j) T := fun T => by
      rw [Φι]
      exact congrArg (P.op x (sup j)) (funext fun i => ArtinAllFieldsProofs.DiscComplexOperators.push_push_self _ _ (RingHom.ext fun a => ArtinAllFieldsProofs.DiscComplexOperators.stageAugmentation_algebraMap i a) _)
    rw [show (Φ j ∘ fun T => FreeAlgebra.ι (DiscRing₂ 𝔒) (lift T)) = P.op x (sup j) from funext back]
    calc evalLetters (algebraMap 𝔒 K) (P.op x (sup j)) w₀ = evalLetters id (P.op x (sup j)) (w₀.mapRange (algebraMap 𝔒 K) (map_zero _)) := by
          simp [evalLetters, Finsupp.sum_mapRange_index]
      _ = c • evalLetters id (P.op x (sup j)) w := by
          rw [ew]; simp [evalLetters, Finsupp.sum_smul_index, Finsupp.smul_sum, mul_smul]
  have killed : ∀ (b : Bool) (B : Act 𝔒 𝔄) (j : B.Hom (act (C.D.faces n 1 C.S {b}))), CyclicPatchedModules.IsSplit j.1 (ArtinAllFieldsProofs.DiscComplexOperators.discFibreRestriction P 𝔡 (le₀ b)) → ∀ k, B.at_ K ww k = 0 := by
    intro b B j spj k
    have M := ArtinAllFieldsProofs.DiscComplexOperators.map_split (ArtinAllFields.OperatorCalculus.tens xC).F spj
    show (homologyMap ((ArtinAllFields.OperatorCalculus.tens xC).cx.map (B.op ww)) k).hom = 0
    rw [ArtinAllFieldsProofs.DiscComplexOperators.homologyMap_ker M (t' := (ArtinAllFields.OperatorCalculus.tens xC).cx.map ((act (C.D.faces n 1 C.S {b})).op ww)) (by rw [← Functor.map_comp, ← Functor.map_comp, j.2 ww]) k
      (fun v hv dv => ?_), ModuleCat.hom_zero]
    have R := res (some {b}) (some ∅) (le₀ b)
    have com (j' : Option (Set Bool)) (a b' : ℤ) (y) : ((P.cx x (sup j')).d a b').hom (((e j').hom.f a).hom y) = ((e j').hom.f b').hom ((((ArtinAllFields.OperatorCalculus.tens xC).cx.obj (ArtinAllFieldsProofs.DiscComplexOperators.discComplex P 𝔡 (sup j'))).d a b').hom y) :=
      congr($((e j').hom.comm a b').hom y)
    have inv (j' : Option (Set Bool)) (a : ℤ) (y) : ((e j').hom.f a).hom (((e j').inv.f a).hom y) = y :=
      LinearMap.congr_fun (congrArg (fun φ : P.cx x (sup j') ⟶ P.cx x (sup j') => (φ.f a).hom) (e j').inv_hom_id) y
    have inj (j' : Option (Set Bool)) (a : ℤ) : Function.Injective ((e j').hom.f a).hom := Function.LeftInverse.injective (g := ((e j').inv.f a).hom) fun y =>
      LinearMap.congr_fun (congrArg (fun φ : (ArtinAllFields.OperatorCalculus.tens xC).cx.obj (ArtinAllFieldsProofs.DiscComplexOperators.discComplex P 𝔡 (sup j')) ⟶ (ArtinAllFields.OperatorCalculus.tens xC).cx.obj (ArtinAllFieldsProofs.DiscComplexOperators.discComplex P 𝔡 (sup j')) => (φ.f a).hom) (e j').hom_inv_id) y
    have Rv (a : ℤ) (y) : ((P.res x (sup (some {b})) (sup (some ∅)) (le₀ b)).f a).hom (((e (some {b})).hom.f a).hom y) =
        ((e (some ∅)).hom.f a).hom ((((ArtinAllFields.OperatorCalculus.tens xC).cx.map (ArtinAllFieldsProofs.DiscComplexOperators.discFibreRestriction P 𝔡 (le₀ b))).f a).hom y) :=
      (LinearMap.congr_fun (congrArg (fun φ : (ArtinAllFields.OperatorCalculus.tens xC).cx.obj (ArtinAllFieldsProofs.DiscComplexOperators.discComplex P 𝔡 (sup (some {b}))) ⟶ P.cx x (sup (some ∅)) => (φ.f a).hom) R) y).symm
    obtain ⟨u, ru, du⟩ := hw b (le₀ b) k (((e (some {b})).hom.f k).hom v)
      ((Rv k v).trans ((congrArg _ hv).trans (map_zero _)))
      ((com (some {b}) k (k + 1) v).trans ((congrArg _ dv).trans (map_zero _)))
    refine ⟨c • ((e (some {b})).inv.f (k - 1)).hom u, inj (some ∅) _ ?_, inj (some {b}) _ ?_⟩
    · refine ((Rv _ _).symm.trans ?_).trans (map_zero _).symm
      exact (congrArg _ ((map_smul _ c _).trans (congrArg (c • ·) (inv (some {b}) _ u)))).trans
        (LinearMap.mem_ker.1 (Submodule.smul_mem _ c (LinearMap.mem_ker.2 ru)))
    · refine ((com (some {b}) _ _ _).symm.trans ((congrArg _ ((map_smul _ c _).trans (congrArg (c • ·) (inv (some {b}) _ u)))).trans
        ((map_smul _ c u).trans ((congrArg (c • ·) du).trans ?_))))
      refine Eq.trans ?_ (LinearMap.congr_fun (congrArg (fun φ : (ArtinAllFields.OperatorCalculus.tens xC).cx.obj (ArtinAllFieldsProofs.DiscComplexOperators.discComplex P 𝔡 (sup (some {b}))) ⟶ P.cx x (sup (some {b})) => (φ.f k).hom)
        (show (ArtinAllFields.OperatorCalculus.tens xC).cx.map ((act (C.D.faces n 1 C.S {b})).op ww) ≫ (e (some {b})).hom = (e (some {b})).hom ≫ Φ (some {b}) ww from
          (Iso.hom_inv_id_assoc (e (some {b})) _).symm)) v).symm
      rw [Φw]; rfl
  have N₀ := key ww (fun k => ⟨killed false Bf jf spf k, killed true Bt i' sp' k⟩) k
  have N₁ := ArtinAllFieldsProofs.DiscComplexOperators.nilpotent_conj (e none) _ k N₀
  refine ArtinAllFieldsProofs.DiscComplexOperators.nilpotent_smul (u := c) (isUnit_iff_ne_zero.2 hc) _ k ?_
  have eq₁ : Φ none (Polynomial.aeval zz (Q.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) * ww) = c • (evalWords (algebraMap 𝔒 K) (fun ν : DeepModulusLetter C.S 𝔯.Λ => P.op x ⊥ (C.katz 𝔯 _ ν.l))
      (ArtinAllFieldsProofs.DiscComplexOperators.substP (z.mapDomain (List.map o)) Q) * evalLetters id (P.op x ⊥) w) := by
    rw [map_mul, Φw none]
    refine (mul_smul_comm c _ (evalLetters id (P.op x ⊥) w)).trans ?_
    refine congrArg (fun t => c • (t * evalLetters id (P.op x ⊥) w)) ?_
    rw [show Polynomial.aeval zz (Q.map (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)) = evalWords cC (fun ν : DeepModulusLetter C.S Rg.Λ => FreeAlgebra.ι (DiscRing₂ 𝔒) (C.katz Rg (n + 1) ν.l)) (ArtinAllFieldsProofs.DiscComplexOperators.substP z Q) from
        (ArtinAllFieldsProofs.DiscComplexOperators.wordEval_subst_eq_aeval (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒) _ z Q).symm,
      ArtinAllFieldsProofs.DiscComplexOperators.map_evalListPolynomial (Φ none) cC (algebraMap 𝔒 K) (Φs none), ArtinAllFieldsProofs.DiscComplexOperators.wordEval_subst_eq_aeval, ArtinAllFieldsProofs.DiscComplexOperators.wordEval_subst_eq_aeval, ArtinAllFieldsProofs.DiscComplexOperators.wordEval_mapDomain]
    refine congrArg (fun u => Polynomial.aeval (evalWords (algebraMap 𝔒 K) u z) (Q.map (algebraMap 𝔒 K))) (funext fun ν => ?_)
    show Φ none (FreeAlgebra.ι (DiscRing₂ 𝔒) (C.katz Rg (n + 1) ν.l)) = P.op x ⊥ (C.katz 𝔯 _ (o ν).l)
    rw [Φι]
    obtain ⟨φ, hφ, hf⟩ := ArtinAllFieldsProofs.DiscComplexOperators.exists_augHom 𝔡.w
    obtain ⟨h, ho⟩ := ho ν
    have el : (fun g => Iwasawa.integral (B := 𝔯.Λ) (G := ClassGroupModTorsion C.S) (ν.l g) 1) = φ.f ∘ ν.l := funext fun g => by
      rw [ArtinAllFieldsProofs.DiscComplexOperators.integral_one, hf]; rfl
    have same := Ctx.katz_map (C := C) (N := n + 1) ν.mdl.le ν.letter φ
    rw [ho]
    show P.op x ⊥ _ = P.op x ⊥ (C.katz 𝔯 _ (fun g => Iwasawa.integral (B := 𝔯.Λ) (G := ClassGroupModTorsion C.S) (ν.l g) 1))
    rw [el, show (fun i => ((C.katz Rg (n + 1) ν.l) i).push (ArtinAllFieldsProofs.DiscComplexOperators.stageAugmentation C 𝔯 i) _) = fun i => ((C.katz Rg (n + 1) ν.l) i).push (φ.φ i).toRingHom _ from
      funext fun i => by rw [hφ]]
    exact (congrArg (fun T => T.app P.π) (Ctx.Same.blockOperator_congr same x (up P.B) P.y ⊥)).symm
  exact (congrArg (fun t : End (P.cx x ⊥) => IsNilpotent (homologyMap t k).hom) eq₁).mp N₁

end ArtinAllFieldsProofs.DiscComplexOperators
