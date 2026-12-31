import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasures
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LetterLimits.OperatorLimit
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LetterLimits.MeasureLimit
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LetterZeta.Main
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  (C : Ctx F W) {𝔯 𝔯' : Rings p W} {T : F.Lev} {l l' : ClassGroupModTorsion T → 𝔯.Λ} {la : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1} {χ : F.G →* 𝔯.Λˣ}

namespace Ctx

theorem same_katz [NeZero N] (le : C.S ≤ T) (h : C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) la) : C.Same (C.katz 𝔯 N l) (C.D.katz N C.S (C.D.kr C.th) T la) := by
  have h₀ : C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) _ := Classical.epsilon_spec (p := fun la => C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) la) ⟨la, h⟩
  exact ArtinAllFieldsProofs.MeasureFamilyLimit.katz_near C.D (C.D.kr C.th) le 𝔯.lim h₀.cls h.cls fun a => (h₀.lim a).trans (h.lim a).symm

theorem katz_linear [NeZero N] (le : C.S ≤ T) (h : CyclicPatchedModules.IsLetter l) (h' : CyclicPatchedModules.IsLetter l') (a : StageRingProduct 𝔯.R) :
    C.Same (C.katz 𝔯 N (𝔯.x a • l + l')) fun i => a i • C.katz 𝔯 N l i + C.katz 𝔯 N l' i := by
  obtain h₁ : C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) _ := Classical.epsilon_spec (C.D.exists_approx 𝔯.lim (h.comp (ClassGroupModTorsion.mk T)))
  obtain h₂ : C.D.Approx 𝔯.x (l' ∘ ClassGroupModTorsion.mk T) _ := Classical.epsilon_spec (C.D.exists_approx 𝔯.lim (h'.comp (ClassGroupModTorsion.mk T)))
  have h₃ : C.D.Approx 𝔯.x ((𝔯.x a • l + l') ∘ ClassGroupModTorsion.mk T) fun i => a i • Classical.epsilon (C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T)) i + Classical.epsilon (C.D.Approx 𝔯.x (l' ∘ ClassGroupModTorsion.mk T)) i := by
    refine ⟨fun i => Pat.cls_comp₂ (h₁.cls i) (h₂.cls i) fun u v => a i * u + v, fun b => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    refine (map_add 𝔯.x _ _).trans (congrArg₂ _ ((map_mul 𝔯.x a _).trans ?_) (h₂.lim b))
    exact congrArg _ (h₁.lim b)
  have k := C.same_katz (N := N) le h₃
  rwa [funext (ArtinAllFieldsProofs.MeasureFamilyLimit.katz_linear C.D (C.D.kr C.th) le a _ _ h₁.cls h₂.cls)] at k

theorem katz_map [NeZero N] (le : C.S ≤ T) (h : CyclicPatchedModules.IsLetter l) (φ : 𝔯.Hom 𝔯') : C.Same (C.katz 𝔯' N (φ.f ∘ l)) fun i => (C.katz 𝔯 N l i).push (φ.φ i).toRingHom _ := by
  obtain h₁ : C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) _ := Classical.epsilon_spec (C.D.exists_approx 𝔯.lim (h.comp (ClassGroupModTorsion.mk T)))
  have h₃ : C.D.Approx 𝔯'.x ((φ.f ∘ l) ∘ ClassGroupModTorsion.mk T) fun i => φ.φ i ∘ Classical.epsilon (C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T)) i :=
    ⟨fun i => Pat.cls_comp (h₁.cls i) _, fun b => (φ.comm fun i => Classical.epsilon (C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T)) i (b i)).symm.trans (congrArg φ.f (h₁.lim b))⟩
  have k := C.same_katz (N := N) le h₃
  rwa [← funext (ArtinAllFieldsProofs.MeasureFamilyLimit.katz_push C.D (C.D.kr C.th) le φ.φ _ h₁.cls)] at k

variable {C} in
theorem Same.lowOp {U U' : C.D.Ops n C.S 𝔯.R} (h : C.Same U U') (f : 𝔯.Λ →+* A) (B : Blk n M _) (δ) : C.lowOp f B δ U = C.lowOp f B δ U' :=
  ArtinAllFieldsProofs.MeasureFamilyLimit.whiskerRight_pi_eq_of_near (f.comp 𝔯.x) (fun i (t : Oper n (𝔯.R i.1) C.D.X (C.D.lev C.S i.2)) => t.nat _ _) (fun _ _ _ => Tot.nat_add ..) (fun _ _ _ => Tot.nat_smul ..)
    (h.imp fun _ ⟨c, U, z, e⟩ => ⟨c, U, fun a => by simp [z a], e⟩)

variable {C} in
theorem Same.highOp {U U' : C.D.Ops (n + 1) C.S 𝔯.R} (h : C.Same U U') (f : 𝔯.Λ →+* A) (B : Blk n M _) (y 𝔈) : C.highOp f B y 𝔈 U = C.highOp f B y 𝔈 U' :=
  ArtinAllFieldsProofs.MeasureFamilyLimit.whiskerRight_pi_eq_of_near (f.comp 𝔯.x) (fun i (t : Oper (n + 1) (𝔯.R i.1) C.D.X (C.D.lev C.S i.2)) => t.nat _ _) (fun _ _ _ => Tot.nat_add ..) (fun _ _ _ => Tot.nat_smul ..)
    (h.imp fun _ ⟨c, U, z, e⟩ => ⟨c, U, fun a => by simp [z a], e⟩)

variable {C} in
theorem Same.blockOperator_congr {U U' : C.D.Ops N C.S 𝔯.R} (h : C.Same U U') (f : 𝔯.Λ →+* A) (B : Blk N M _) (y 𝒜) : C.D.blockPatchedOperator (f.comp 𝔯.x) 𝒜 U y B = C.D.blockPatchedOperator (f.comp 𝔯.x) 𝒜 U' y B :=
  ArtinAllFieldsProofs.MeasureFamilyLimit.whiskerRight_pi_eq_of_near (f.comp 𝔯.x) (fun i (t : Oper N (𝔯.R i.1) C.D.X (C.D.lev C.S i.2)) => totMap (t.nat _ _)) (fun _ _ _ => by rw [Tot.nat_add, totMap_add]) (fun _ _ _ => by rw [Tot.nat_smul, totMap_smul])
    (h.imp fun _ ⟨c, U, z, e⟩ => ⟨c, U, fun a => by simp [z a], e⟩)

theorem exists_measure (μ : ∀ i : StageIndex₂, ((Af C.D.K)ˣ → 𝔯.R i.1) → 𝔯.R i.1)
    (lin : ∀ (i : StageIndex₂) a b, IsClassFn (C.D.lev T i.2) a → IsClassFn (C.D.lev T i.2) b → ∀ c : 𝔯.R i.1, μ i (c • a + b) = c * μ i a + μ i b) : ∃ m : Iwasawa 𝔯.Λ (ClassGroupModTorsion T),
    ∀ (𝔯' : Rings p W) (φ : 𝔯.Hom 𝔯') (μ' : ∀ i : StageIndex₂, ((Af C.D.K)ˣ → 𝔯'.R i.1) → 𝔯'.R i.1),
      (∀ (i : StageIndex₂) a b, IsClassFn (C.D.lev T i.2) a → IsClassFn (C.D.lev T i.2) b → ∀ c : 𝔯'.R i.1, μ' i (c • a + b) = c * μ' i a + μ' i b) →
      (∀ (i : StageIndex₂) a, IsClassFn (C.D.lev T i.2) a → μ' i (φ.φ i ∘ a) = φ.φ i (μ i a)) →
      ∀ l la, CyclicPatchedModules.IsLetter l → C.D.Approx 𝔯'.x (l ∘ ClassGroupModTorsion.mk T) la → 𝔯'.x (fun i => μ' i (la i)) = CyclicPatchedModules.integ (Iwasawa.mapCoeff _ φ.f m) l := by
  obtain ⟨m, hm⟩ := ArtinAllFieldsProofs.MeasureFamilyLimit.exists_measure C.D (ClassGroupModTorsion.mk T) 𝔯.lim lin
  exact ⟨m, fun 𝔯' φ μ' lin' ext l la hl h => hm 𝔯'.R 𝔯'.Λ 𝔯'.x 𝔯'.lim (fun i => (φ.φ i).toRingHom) φ.f (fun a => (φ.comm a).symm) μ' lin' ext l la hl h⟩

theorem approx_bd (le : C.S ≤ T) (h : CyclicPatchedModules.IsLetter l) (a : C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) la) (hχ : CyclicPatchedModules.IsLetter fun g : ClassGroupModTorsion T => (χ g.out : 𝔯.Λ)) {c}
    (b : C.D.Approx 𝔯.x (fun g => (χ (ClassGroupModTorsion.mk T g).out : 𝔯.Λ)) c) (κ : ∀ i : StageIndex₂, C.D.X.KroneckerData (𝔯.R i.1))
    (hκ : ∀ i : StageIndex₂, Zeta.kernel (κ i) 1 1 = fun s U => algebraMap W _ (Zeta.kernel (C.D.kr C.th i.2) 1 1 s U)) :
    C.D.Approx 𝔯.x (C.bd 𝔯 χ l ∘ ClassGroupModTorsion.mk T) fun i z => Zeta.zetaOne (κ i) (C.D.lev T i.2) fun t => la i (z * t) * c i t := ArtinAllFieldsProofs.StageZetaIntegrals.approx_bd C le h a hχ b κ hκ

theorem zeta_map (φ : 𝔯.Hom 𝔯') : Iwasawa.mapCoeff _ φ.f (C.zeta 𝔯 T) = C.zeta 𝔯' T := ArtinAllFieldsProofs.StageZetaIntegrals.zeta_map C φ

variable (𝔯) in
theorem zeta_assoc (m : IsDeepModulus C.S T) : Associated (C.zeta 𝔯 T) (Iwasawa.mapCoeff _ (padicIntHom p _) (Iwasawa.push _ (ClassGroupModTorsion.mk T) T.zeta)) := ArtinAllFieldsProofs.StageZetaIntegrals.zeta_assoc C m

variable (small : ∀ g, ¬ IsUnit ((χ g : 𝔯.Λ) - 1)) (level : ∀ g, toG T g = 1 → χ g = 1)
include small level

theorem isLetter_bd (h : CyclicPatchedModules.IsLetter l) : CyclicPatchedModules.IsLetter (C.bd 𝔯 χ l) := ArtinAllFieldsProofs.StageZetaIntegrals.isLetter_bd C small level h

theorem exists_lift (m : IsDeepModulus C.S T) (h : CyclicPatchedModules.IsLetter l) : ∃ ν, C.Lifts χ ν l := ArtinAllFieldsProofs.StageZetaIntegrals.exists_lift C small level m h

end Ctx

theorem lastChr_sub_one_not_isUnit_and_eq_one {C : Ctx F W} {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) (le : C.S ≤ T) :
    (∀ g, ¬ IsUnit ((lastChr (y.map 𝔯.x) g : 𝔯.Λ) - 1)) ∧ ∀ g, toG T g = 1 → lastChr (y.map 𝔯.x) g = 1 := ArtinAllFieldsProofs.StageZetaIntegrals.lastCharacter_not_isUnit_sub_one_and_trivial ok tors le

end ArtinAllFields.EF.BlockStep₂
