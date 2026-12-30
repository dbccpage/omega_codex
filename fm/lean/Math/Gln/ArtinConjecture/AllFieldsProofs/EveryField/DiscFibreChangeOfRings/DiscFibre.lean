import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FiniteEnds
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.SurjectiveBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.Augmentation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.DiscComplexOperators
open CategoryTheory _root_.ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.PatchedBaseChange ArtinAllFields.EF.BlockStep₂
open ArtinSoluble (Iwasawa IsFiniteZpModule)

section Swap
variable {p N : ℕ} [Fact p.Prime] {K R H : Type} [Group H] [TopologicalSpace H] [Field K] [NumberField K] [CommRing R]
  (X : Side p K) {S : Set (Pl K)} (𝔅 𝔅' : Set (GA K N × H × R))

def swapNat (A : Set (Pos K)) (V : RepCochainComplex R H) : (tot (chains X S 𝔅 A)).obj V ⟶ (tot (chains X S 𝔅' A)).obj V :=
  if h : 𝔅 = 𝔅' then eqToHom (by rw [h]) else 0

theorem swap_op (A : Set (Pos K)) (V : RepCochainComplex R H) (T : Oper N R X S) :
    (totMap (T.nat 𝔅 A)).app V ≫ swapNat X 𝔅 𝔅' A V = swapNat X 𝔅 𝔅' A V ≫ (totMap (T.nat 𝔅' A)).app V := by
  unfold swapNat
  split_ifs with h
  · subst h; simp
  · simp

theorem swap_res {A A' : Set (Pos K)} (le : A' ⊆ A) (V : RepCochainComplex R H) :
    (totMap (chainsRestrict X S 𝔅 le)).app V ≫ swapNat X 𝔅 𝔅' A' V = swapNat X 𝔅 𝔅' A V ≫ (totMap (chainsRestrict X S 𝔅' le)).app V := by
  unfold swapNat
  split_ifs with h
  · subst h; simp
  · simp

theorem swap_iso (h : 𝔅 = 𝔅') (A : Set (Pos K)) (V : RepCochainComplex R H) :
    swapNat X 𝔅 𝔅' (S := S) A V ≫ swapNat X 𝔅' 𝔅 A V = 𝟙 _ := by
  subst h; simp [swapNat]

end Swap

section Mod
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {φ : R' →+* R} (hφ : ∀ a, φ (algebraMap R R' a) = a) {G : Type} [Group G]
include hφ

theorem semi_bcRep (V : Rep.{0} R G) : ∃ w : Semi φ ((baseChangeRep R').obj V) V, (∀ g v, w.f (g ⊗ₜ[R] v) = φ g • v) ∧ (Module.Free R V → IsBC w.f) := by
  let l : TensorProduct R R' V →ₗ[R] V := TensorProduct.lift (LinearMap.mk₂ R (fun (g : R') (v : V) => φ g • v)
    (fun a b v => by simp [add_smul]) (fun r a v => by simp [Algebra.smul_def, hφ, mul_smul])
    (fun a u v => smul_add _ _ _) (fun r a v => smul_comm _ _ _))
  let f : TensorProduct R R' V →ₛₗ[φ] V :=
    { toFun := l
      map_add' := l.map_add
      map_smul' := fun r x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul g v => simp [l, TensorProduct.smul_tmul', mul_smul]
        | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb] }
  refine ⟨⟨f, fun g x => ?_⟩, fun g v => rfl, fun fr => ?_⟩
  · show l ((LinearMap.baseChange R' (V.ρ g)) x) = V.ρ g (l x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [l]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  · let b := Module.Free.chooseBasis R V
    exact ⟨_, b.baseChange R', b, fun k => by
      show l (b.baseChange R' k) = b k
      simp [l, map_one]⟩

omit hφ in
theorem isSmooth_baseChangeRep [TopologicalSpace G] {V : Rep.{0} R G} (h : IsSmoothRep V) : IsSmoothRep ((baseChangeRep R').obj V) := fun x => by
  show ∀ᶠ g in nhds 1, (LinearMap.baseChange R' (V.ρ g)) x = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => exact (h v).mono fun g k => by simp [k]
  | add a b ha hb => exact (ha.and hb).mono fun g k => by rw [map_add, k.1, k.2]

end Mod

section Main
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒]

variable (𝔯 C) in
def stageAugmentation (i : StageIndex₂) : 𝔯.Grp (ClassGroupModTorsion C.S) i.1 →+* 𝔯.R i.1 := aug (𝔯.R i.1) (ArtinAllFields.Pat.Qt (ClassGroupModTorsion C.S) i.1)

theorem stageAugmentation_algebraMap (i : StageIndex₂) (a : 𝔯.R i.1) : stageAugmentation C 𝔯 i (algebraMap (𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1) a) = a := aug_algebraMap a

theorem stageAugmentation_of (g : ClassGroupModTorsion C.S) (i : StageIndex₂) : stageAugmentation C 𝔯 i (𝔯.of (ClassGroupModTorsion C.S) g i) = 1 := aug_of _

theorem origin_comp (𝔡 : Disc C 𝔯 𝔒) : (MvPowerSeries.constantCoeff).comp (𝔡.g.comp 𝔡.w.rings.x) =
    (𝔡.f.comp 𝔯.x).comp (piMap (stageAugmentation C 𝔯)) := by
  obtain ⟨s, g, top⟩ := exists_generators_forall_quotient (p := p) (ClassGroupModTorsion C.S)
  refine RingHom.ext fun a => ?_
  let al : StageRingProduct 𝔯.R := fun i => stageAugmentation C 𝔯 i (a i)
  let c (k : Fin s) : StageRingProduct (𝔯.Grp (ClassGroupModTorsion C.S)) := 𝔯.of (ClassGroupModTorsion C.S) (g k) - 1
  have ex : ∀ i : StageIndex₂, ∃ b : Fin s → 𝔯.Grp (ClassGroupModTorsion C.S) i.1, a i - algebraMap (𝔯.R i.1) _ (al i) = ∑ k, b k * c k i := fun i => by
    have m := aug_ker (R := 𝔯.R i.1) (top i.1) (x := a i - algebraMap (𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1) (al i))
      (show stageAugmentation C 𝔯 i _ = 0 by rw [map_sub, stageAugmentation_algebraMap, sub_self])
    rw [← Set.range_comp] at m
    obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
    exact ⟨b, hb.symm⟩
  choose b hb using ex
  have e : a = (fun i => algebraMap (𝔯.R i.1) _ (al i)) + ∑ k, (fun i => b i k) * c k := funext fun i => by
    simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, ← hb i]; abel
  have z (k) : MvPowerSeries.constantCoeff (𝔡.g (𝔡.w.x (c k))) = 0 := by
    simp only [c, map_sub, map_one, 𝔡.w.of, 𝔡.origin, sub_self]
  show MvPowerSeries.constantCoeff (𝔡.g (𝔡.w.x a)) = 𝔡.f (𝔯.x al)
  conv_lhs => rw [e]
  simp only [map_add, map_sum, map_mul, z, mul_zero, Finset.sum_const_zero, add_zero, ← 𝔡.w.const, 𝔡.const, MvPowerSeries.constantCoeff_C]

theorem datum_aug (w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)) (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) (k : Fin (n + 1)) :
    ((w.datum y).map (sqMap (stageAugmentation C 𝔯))).δ k = y.δ k := by
  refine MonoidHom.ext fun a => Units.ext (funext fun i => ?_)
  show stageAugmentation C 𝔯 i (((w.datum y).δ k a : StageRingProduct w.rings.R) i) = ((y.δ k a : StageRingProduct 𝔯.R) i)
  induction k using Fin.lastCases with
  | last =>
    simp only [Rings.IwasawaLimitData.datum, Fin.snoc_last, div_eq_mul_inv, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
    rw [← map_inv]
    show stageAugmentation C 𝔯 i (algebraMap (𝔯.R i.1) _ ((y.δ (Fin.last n) a : StageRingProduct 𝔯.R) i) * 𝔯.of (ClassGroupModTorsion C.S) _ i) = _
    rw [map_mul, stageAugmentation_algebraMap, stageAugmentation_of, mul_one]
  | cast k =>
    simp only [Rings.IwasawaLimitData.datum, Fin.snoc_castSucc, Fin.init]
    exact stageAugmentation_algebraMap i _

theorem eventually_chrs_eq_augG_chrs (w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)) {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ k a, C.D.stageCharacter₂ y i k a = stageAugmentation C 𝔯 i (C.D.stageCharacter₂ (w.datum y) i k a) := by
  have : ∀ j, IsSt p (𝔯.R j) := fun j => inferInstance
  refine (eventually_chrs_map C.D (stageAugmentation C 𝔯) (w.datum_condition_and_last_delta ok).1).mono fun i h k a => ?_
  rw [← h k a]
  unfold Num.stageCharacter₂
  have e : ((((w.datum y).map (sqMap (stageAugmentation C 𝔯)))).at_ i).δ k = (y.at_ i).δ k := by
    show (Units.map _).comp _ = (Units.map _).comp _
    rw [datum_aug]
  rw [e]

abbrev discComplex (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (𝒜 : ℕ → Set (Pos C.D.K)) : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒) :=
  (C.D.bcx (𝔡.g.comp 𝔡.w.rings.x) 𝒜 (𝔡.w.datum P.y) (up P.B)).obj (𝔡.test P.π)

abbrev discOperator (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (𝒜 : ℕ → Set (Pos C.D.K)) (T : C.D.Ops (n + 1) C.S 𝔡.w.rings.R) : End (discComplex P 𝔡 𝒜) :=
  (C.D.blockPatchedOperator (𝔡.g.comp 𝔡.w.rings.x) 𝒜 T (𝔡.w.datum P.y) (up P.B)).app (𝔡.test P.π)

abbrev discFibreRestriction (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) {𝒜 𝒜' : ℕ → Set (Pos C.D.K)} (le : 𝒜' ≤ 𝒜) : discComplex P 𝔡 𝒜 ⟶ discComplex P 𝔡 𝒜' :=
  (patchRes C.D.X (C.D.lev C.S) (𝔡.g.comp 𝔡.w.rings.x) (fun i => parRel C.D.X (C.D.lev C.S i.2) (C.D.stageCharacter₂ (𝔡.w.datum P.y) i) (up P.B)) le).app (𝔡.test P.π)

set_option maxHeartbeats 2000000 in
theorem exists_fibre (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) {A : Type} [CommRing A] (g : 𝔒 →+* A) {J : Type} (𝒜 : J → ℕ → Set (Pos C.D.K))
    (hA : ∀ j m, C.D.X.IsSupp (C.D.lev C.S m) (𝒜 j m)) :
    ∃ e : ∀ j, (ArtinAllFields.OperatorCalculus.tens (g.comp MvPowerSeries.constantCoeff)).cx.obj (discComplex P 𝔡 (𝒜 j)) ≅ P.cx (g.comp 𝔡.f) (𝒜 j),
      (∀ j (T : C.D.Ops (n + 1) C.S 𝔡.w.rings.R), (ArtinAllFields.OperatorCalculus.tens (g.comp MvPowerSeries.constantCoeff)).cx.map (discOperator P 𝔡 (𝒜 j) T) ≫ (e j).hom =
          (e j).hom ≫ P.op (g.comp 𝔡.f) (𝒜 j) (fun i => (T i).push (stageAugmentation C 𝔯 i) _)) ∧
      ∀ j l (le : 𝒜 l ≤ 𝒜 j), (ArtinAllFields.OperatorCalculus.tens (g.comp MvPowerSeries.constantCoeff)).cx.map (discFibreRestriction P 𝔡 le) ≫ (e l).hom =
          (e j).hom ≫ P.res (g.comp 𝔡.f) (𝒜 j) (𝒜 l) le := by
  let Rg : StageIndex₂ → Type := fun i => 𝔯.Grp (ClassGroupModTorsion C.S) i.1
  let δ₀ (i : StageIndex₂) := C.D.stageCharacter₂ (𝔡.w.datum P.y) i
  let good (i : StageIndex₂) : Prop := ∀ k a, C.D.stageCharacter₂ P.y i k a = stageAugmentation C 𝔯 i (δ₀ i k a)
  let δ₁ (i : StageIndex₂) (k : Fin (n + 1)) : (Af C.D.K)ˣ →* (𝔯.R i.1)ˣ :=
    if good i then C.D.stageCharacter₂ P.y i k else (Units.map (stageAugmentation C 𝔯 i).toMonoidHom).comp (δ₀ i k)
  have eδ (i k a) : (δ₁ i k a : 𝔯.R i.1) = stageAugmentation C 𝔯 i (δ₀ i k a) := by
    by_cases h : good i
    · simp only [δ₁, if_pos h]; exact h k a
    · simp only [δ₁, if_neg h]; rfl
  let 𝔅₀ (i : StageIndex₂) := parRel C.D.X (C.D.lev C.S i.2) (δ₀ i) (up P.B)
  let 𝔅₁ (i : StageIndex₂) := parRel C.D.X (C.D.lev C.S i.2) (δ₁ i) (up P.B)
  let 𝔅 (i : StageIndex₂) := parRel C.D.X (C.D.lev C.S i.2) (C.D.stageCharacter₂ P.y i) (up P.B)
  have ev : ∀ᶠ i in StageUltrafilter₃, 𝔅₁ i = 𝔅 i := (eventually_chrs_eq_augG_chrs 𝔡.w P.ok).mono fun i h => by
    have : δ₁ i = C.D.stageCharacter₂ P.y i := funext fun k => by simp only [δ₁, good, δ₀]; rw [if_pos h]
    simp only [𝔅₁, 𝔅, this]
  have tw := P.test.isTower
  have stage (i : StageIndex₂) : ∃ M : ∀ j, SemilinearChainMap₂ (stageAugmentation C 𝔯 i) ((tot (chains C.D.X (C.D.lev C.S i.2) (𝔅₀ i) (𝒜 j i.2))).obj (𝔡.test P.π i))
      ((tot (chains C.D.X (C.D.lev C.S i.2) (𝔅₁ i) (𝒜 j i.2))).obj (P.π i)), (∀ j n, Univ ((M j).f n)) ∧
      (∀ j (T : Oper (n + 1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1) C.D.X (C.D.lev C.S i.2)), (M j).IsCommutingSemilinearSquare (M j) ((totMap (T.nat (𝔅₀ i) (𝒜 j i.2))).app _) ((totMap ((T.push (stageAugmentation C 𝔯 i) _).nat (𝔅₁ i) (𝒜 j i.2))).app _)) ∧
      ∀ j l (le : 𝒜 l i.2 ⊆ 𝒜 j i.2), (M j).IsCommutingSemilinearSquare (M l) ((totMap (chainsRestrict C.D.X _ (𝔅₀ i) le)).app _) ((totMap (chainsRestrict C.D.X _ (𝔅₁ i) le)).app _) := by
    choose w hw bc using fun a => semi_bcRep (R' := 𝔯.Grp (ClassGroupModTorsion C.S) i.1) (φ := stageAugmentation C 𝔯 i) (stageAugmentation_algebraMap i) ((P.π i).X a)
    have d : ∀ a b v, (w b).f (((𝔡.test P.π i).d a b).hom v) = ((P.π i).d a b).hom ((w a).f v) := fun a b v => by
      change TensorProduct (𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1) ((P.π i).X a) at v
      induction v using TensorProduct.induction_on with
      | zero => exact ((congrArg (w b).f (map_zero _)).trans (map_zero _)).trans ((congrArg _ (map_zero (w a).f)).trans (map_zero _)).symm
      | tmul g v =>
        show (w b).f (g ⊗ₜ ((P.π i).d a b).hom v) = _
        rw [hw, hw, map_smul]
      | add x y hx hy => exact ((congrArg _ (map_add _ x y)).trans (map_add _ _ _)).trans ((congrArg₂ (· + ·) hx hy).trans ((congrArg _ (map_add (w a).f x y)).trans (map_add _ _ _)).symm)
    obtain ⟨lev, nil, sm⟩ := C.D.isChar (𝔡.w.datum_condition_and_last_delta P.ok).1 i
    have le : (up P.B).V ⊆ C.D.lev C.S i.2 := P.wild.trans (C.D.isLev C.S i.2).wild
    refine exists_stage C.D.X (φ := stageAugmentation C 𝔯 i) (aug_surjective (R := 𝔯.R i.1)) (ExactFreeChains.off_par _ _ _) (ExactFreeChains.off_par _ _ _) ?_
      (fun j => 𝒜 j i.2) (fun j => hA j i.2) ⟨w, d, fun a => bc a (tw.mod i a).free⟩ fun a => ?_
    · rintro b ⟨t, tri, e⟩
      refine ⟨(b.1, b.2.1, _), ⟨t, tri, by dsimp only⟩, rfl, rfl, ?_⟩
      dsimp only; exact Units.isUnit _
    · obtain ⟨w', bc', e'⟩ := ArtinAllFields.EF.Sh.parabolicInduction_baseChange (δ := δ₀ i) C.D.X lev.finite nil sm (stageAugmentation C 𝔯 i) (fun k a => eδ i k _) le (isSmooth_baseChangeRep (tw.mod i a).smooth) (w a)
      exact ⟨w'.f, bc' (bc a (tw.mod i a).free), e'⟩
  choose Mi UM opM resM using stage
  have surj : ∀ i : StageIndex₂, Function.Surjective (stageAugmentation C 𝔯 i) := fun i => aug_surjective (R := 𝔯.R i.1)
  have bd : BddKer (stageAugmentation C 𝔯) := bdd_aug (R := 𝔯.R) (ClassGroupModTorsion C.S)
  obtain ⟨E, nat⟩ := exists_patched surj bd (𝔡.g.comp 𝔡.w.rings.x) ((g.comp 𝔡.f).comp 𝔯.x) (g.comp MvPowerSeries.constantCoeff)
    (congrArg g.comp (origin_comp 𝔡)) _ _
    (fun j i => Mi i j) (fun j i m => UM i j m)
  have ae : FactorsThroughGerm ((g.comp 𝔡.f).comp 𝔯.x) := (factorsThroughGerm_of_isLim 𝔯.lim).comp (g.comp 𝔡.f)
  let Y₁ (j : J) : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (𝔯.R i.1) := fun i => (tot (chains C.D.X (C.D.lev C.S i.2) (𝔅₁ i) (𝒜 j i.2))).obj (P.π i)
  let Y (j : J) : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (𝔯.R i.1) := fun i => (tot (chains C.D.X (C.D.lev C.S i.2) (𝔅 i) (𝒜 j i.2))).obj (P.π i)
  let t (j : J) : Y₁ j ⟶ Y j := fun i => swapNat C.D.X (𝔅₁ i) (𝔅 i) _ _
  let s (j : J) : Y j ⟶ Y₁ j := fun i => swapNat C.D.X (𝔅 i) (𝔅₁ i) _ _
  let Φ := patchingFunctor ((g.comp 𝔡.f).comp 𝔯.x)
  let I (j : J) : Φ.obj (Y₁ j) ≅ Φ.obj (Y j) :=
    ⟨Φ.map (t j), Φ.map (s j),
      by rw [← Φ.map_comp, ← Φ.map_id]; exact ae.map_congr (ev.mono fun i h => swap_iso _ _ _ h _ _),
      by rw [← Φ.map_comp, ← Φ.map_id]; exact ae.map_congr (ev.mono fun i h => swap_iso _ _ _ h.symm _ _)⟩
  refine ⟨fun j => E j ≪≫ I j, fun j T => ?_, fun j l le => ?_⟩
  · let a : Y₁ j ⟶ Y₁ j := fun i => (totMap (((T i).push (stageAugmentation C 𝔯 i) _).nat (𝔅₁ i) (𝒜 j i.2))).app _
    let a' : Y j ⟶ Y j := fun i => (totMap (((T i).push (stageAugmentation C 𝔯 i) _).nat (𝔅 i) (𝒜 j i.2))).app _
    have sw : Φ.map a ≫ Φ.map (t j) = Φ.map (t j) ≫ Φ.map a' := by
      rw [← Φ.map_comp, ← Φ.map_comp]; exact congrArg Φ.map (funext fun i => swap_op _ _ _ _ _ _)
    have n₁ := nat j j (ArtinAllFields.OperatorCalculus.piMap fun i => (totMap ((T i).nat (𝔅₀ i) (𝒜 j i.2))).app (𝔡.test P.π i)) (ArtinAllFields.OperatorCalculus.piMap a)
      fun m v i => opM i j (T i) m (v i)
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ.map (t j)) n₁).trans ((Category.assoc _ _ _).trans
      ((congrArg ((E j).hom ≫ ·) sw).trans (Category.assoc _ _ _).symm))))
  · let a : Y₁ j ⟶ Y₁ l := fun i => (totMap (chainsRestrict C.D.X _ (𝔅₁ i) (le i.2))).app _
    let a' : Y j ⟶ Y l := fun i => (totMap (chainsRestrict C.D.X _ (𝔅 i) (le i.2))).app _
    have sw : Φ.map a ≫ Φ.map (t l) = Φ.map (t j) ≫ Φ.map a' := by
      rw [← Φ.map_comp, ← Φ.map_comp]; exact congrArg Φ.map (funext fun i => swap_res _ _ _ _ _)
    have n₁ := nat j l (ArtinAllFields.OperatorCalculus.piMap fun i => (totMap (chainsRestrict C.D.X _ (𝔅₀ i) (le i.2))).app (𝔡.test P.π i)) (ArtinAllFields.OperatorCalculus.piMap a)
      fun m v i => resM i j l (le i.2) m (v i)
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ.map (t l)) n₁).trans ((Category.assoc _ _ _).trans
      ((congrArg ((E j).hom ≫ ·) sw).trans (Category.assoc _ _ _).symm))))

end Main
end ArtinAllFieldsProofs.DiscComplexOperators
end
