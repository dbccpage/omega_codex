import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open CategoryTheory ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Cx ArtinAllFields.EF.Sh IsLocalRing
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  {C : Ctx F W} {𝔯 : Rings p W}

namespace ArtinAllFieldsProofs.ComplexesToMatrices
variable (P : Step C 𝔯 n M)

abbrev stageProductComplex (𝒜 : ℕ → Set (Pos C.D.K)) : ArtinAllFields.OperatorCalculus.Cx (StageRingProduct 𝔯.R) :=
  ArtinAllFields.OperatorCalculus.pi fun i => (tot (chains C.D.X (C.D.lev C.S i.2) (parRel C.D.X (C.D.lev C.S i.2) (C.D.stageCharacter₂ P.y i) (up P.B)) (𝒜 i.2))).obj (P.π i)

abbrev phi (𝒜 : ℕ → Set (Pos C.D.K)) (T : C.D.Ops (n + 1) C.S 𝔯.R) : stageProductComplex P 𝒜 ⟶ stageProductComplex P 𝒜 :=
  ArtinAllFields.OperatorCalculus.piMap fun i => (totMap ((T i).nat _ (𝒜 i.2))).app (P.π i)

abbrev rho {𝒜 𝒜' : ℕ → Set (Pos C.D.K)} (le : 𝒜' ≤ 𝒜) : stageProductComplex P 𝒜 ⟶ stageProductComplex P 𝒜' :=
  ArtinAllFields.OperatorCalculus.piMap fun i => (totMap (chainsRestrict C.D.X (C.D.lev C.S i.2) _ (le i.2))).app (P.π i)

theorem complex_eq_baseChange_stageProductComplex (f : 𝔯.Λ →+* A) (𝒜) : P.cx f 𝒜 = (ArtinAllFields.OperatorCalculus.tens (f.comp 𝔯.x)).cx.obj (stageProductComplex P 𝒜) := rfl
theorem op_eq (f : 𝔯.Λ →+* A) (𝒜) (T) : P.op f 𝒜 T = (ArtinAllFields.OperatorCalculus.tens (f.comp 𝔯.x)).cx.map (phi P 𝒜 T) := rfl
theorem res_eq (f : 𝔯.Λ →+* A) {𝒜 𝒜'} (le : 𝒜' ≤ 𝒜) : P.res f 𝒜 𝒜' le = (ArtinAllFields.OperatorCalculus.tens (f.comp 𝔯.x)).cx.map (rho P le) := rfl

private theorem complex_piMap_comp {I : Type} {B : I → Type} [∀ i, CommRing (B i)] {Y Y₁ Y₂ : ∀ i, ArtinAllFields.OperatorCalculus.Cx (B i)}
    (f : ∀ i, Y i ⟶ Y₁ i) (g : ∀ i, Y₁ i ⟶ Y₂ i) :
    ArtinAllFields.OperatorCalculus.piMap f ≫ ArtinAllFields.OperatorCalculus.piMap g = ArtinAllFields.OperatorCalculus.piMap (fun i => f i ≫ g i) := rfl

private theorem complex_piMap_add {I : Type} {B : I → Type} [∀ i, CommRing (B i)] {Y Y₁ : ∀ i, ArtinAllFields.OperatorCalculus.Cx (B i)}
    (f g : ∀ i, Y i ⟶ Y₁ i) : ArtinAllFields.OperatorCalculus.piMap f + ArtinAllFields.OperatorCalculus.piMap g = ArtinAllFields.OperatorCalculus.piMap (fun i => f i + g i) := rfl

private theorem complex_piMap_smul {I : Type} {B : I → Type} [∀ i, CommRing (B i)] {Y Y₁ : ∀ i, ArtinAllFields.OperatorCalculus.Cx (B i)}
    (a : ∀ i, B i) (f : ∀ i, Y i ⟶ Y₁ i) : a • ArtinAllFields.OperatorCalculus.piMap f = ArtinAllFields.OperatorCalculus.piMap (fun i => a i • f i) := rfl

theorem phi_add (𝒜) (T T') : phi P 𝒜 (T + T') = phi P 𝒜 T + phi P 𝒜 T' := by
  unfold phi
  rw [complex_piMap_add]
  congr 1
  funext i
  rw [Pi.add_apply, Tot.nat_add, totMap_add, NatTrans.app_add]
theorem phi_mul (𝒜) (T T') : phi P 𝒜 (T * T') = phi P 𝒜 T' ≫ phi P 𝒜 T := by
  unfold phi
  rw [complex_piMap_comp]
  congr 1
  funext i
  rw [Pi.mul_apply, Tot.nat_mul, totMap_comp, NatTrans.comp_app]
theorem phi_smul (𝒜) (a : StageRingProduct 𝔯.R) (T) : phi P 𝒜 (fun i => a i • T i) = a • phi P 𝒜 T := by
  unfold phi
  rw [complex_piMap_smul]
  congr 1
  funext i
  rw [Tot.nat_smul, totMap_smul, NatTrans.app_smul]
private theorem nat_comp_chainsRestrict {q N : ℕ} [Fact q.Prime] {K R H : Type} [Group H] [Field K] [NumberField K] [CommRing R]
    {X : Side q K} {S : Set (Pl K)} (𝔅 : Set (GA K N × H × R)) (T : Oper N R X S) {A A' : Set (Pos K)} (le : A' ⊆ A)
    (h : X.IsSupp S A) (h' : X.IsSupp S A') :
    T.nat 𝔅 A ≫ chainsRestrict X S 𝔅 le = chainsRestrict X S 𝔅 le ≫ T.nat 𝔅 A' :=
  NatTrans.ext (funext fun V => (T.chMap_on 𝔅 (𝟙 V) le h h').symm)

private theorem totMap_nat_comp_chainsRestrict {q N : ℕ} [Fact q.Prime] {K R H : Type} [Group H] [Field K] [NumberField K] [CommRing R]
    {X : Side q K} {S : Set (Pl K)} (𝔅 : Set (GA K N × H × R)) (T : Oper N R X S) {A A' : Set (Pos K)} (le : A' ⊆ A)
    (h : X.IsSupp S A) (h' : X.IsSupp S A') (V : CochainComplex (Rep.{0} R H) ℤ) :
    (totMap (T.nat 𝔅 A)).app V ≫ (totMap (chainsRestrict X S 𝔅 le)).app V =
      (totMap (chainsRestrict X S 𝔅 le)).app V ≫ (totMap (T.nat 𝔅 A')).app V := by
  rw [← NatTrans.comp_app, ← totMap_comp, nat_comp_chainsRestrict 𝔅 T le h h', totMap_comp, NatTrans.comp_app]

theorem phi_rho {𝒜 𝒜'} (le : 𝒜' ≤ 𝒜)
    (su : ∀ i : StageIndex₂, C.D.X.IsSupp (C.D.lev C.S i.2) (𝒜 i.2) ∧ C.D.X.IsSupp (C.D.lev C.S i.2) (𝒜' i.2)) (T) :
    phi P 𝒜 T ≫ rho P le = rho P le ≫ phi P 𝒜' T := by
  unfold phi rho
  rw [complex_piMap_comp, complex_piMap_comp]
  congr 1
  funext i
  exact totMap_nat_comp_chainsRestrict _ (T i) (le i.2) (su i).1 (su i).2 _

theorem faces_supp (𝔈 : Set Bool) (i : StageIndex₂) : C.D.X.IsSupp (C.D.lev C.S i.2) (C.D.faces n 1 C.S 𝔈 i.2) :=
  C.D.X.isSupp_allow (C.D.isLev C.S i.2)

end ArtinAllFieldsProofs.ComplexesToMatrices
