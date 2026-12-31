import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Chains.ToCochainComplex
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory Ch _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {K R R' W H : Type} [Group H] [Field K] [NumberField K] [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W]

variable (X : Side p K) (S T : Set (Pl K))

variable (K N) in
def top : ℤ := -(deg K * N.choose 2 : ℕ)

abbrev functionChainComplex (π : Submodule R (GA K N → W)) (A : Set (Pos K)) : ArtinAllFields.OperatorCalculus.Cx R := (X.valid_sys (S := S) (U := cong p K N) (π := π) (A := A)).isDifferentialGraded₂.cx

variable (𝔅 : Set (GA K N × H × R))

abbrev sysOf (V : Rep.{0} R H) (A : Set (Pos K)) : OrdinaryCoefficientSystem N K R V := X.sys (coef S (cong p K N) (indSub 𝔅 V)) A

omit [Fact p.Prime] in
theorem isMap_sysOf {V V' : Rep.{0} R H} (φ : V ⟶ V') {A A'} (le : A' ⊆ A) : (sysOf X S 𝔅 V A).IsMap (sysOf X S 𝔅 V' A') id id (φ.hom ∘ ·) where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => funext fun _ => map_add φ.hom _ _, fun _ _ _ => funext fun _ => map_smul φ.hom _ _⟩
  eqv _ _ _ _ _ := rfl
  sub := fun _ _ f ⟨a, b, c, C, k, e⟩ => ⟨fun x => (indMap 𝔅 φ ⟨_, a x⟩).2,
    fun u h x => congrArg φ.hom (b u h x), c.mono fun _ h x => congrArg φ.hom (h x), C, k, fun x h => by simp [e x h]⟩
  null _ _ f _ h := mem_vanish.2 fun y m => by
    rw [List.map_id] at m
    simp [mem_vanish.1 h y fun F s => (m F s).imp_right (.imp_right (le ·))]

def chMap {V V' : Rep.{0} R H} (φ : V ⟶ V') {A A'} (le : A' ⊆ A) : functionChainComplex X S (indSub 𝔅 V) A ⟶ functionChainComplex X S (indSub 𝔅 V') A' :=
  have _ := le
  IsDifferentialGraded.toHom _ _ (Sys.map _ _ id (φ.hom ∘ ·))

theorem isHom_sysOf {V V' : Rep.{0} R H} (φ : V ⟶ V') {A A'} (le : A' ⊆ A) : IsHom 0 ((sysOf X S 𝔅 V A).map (sysOf X S 𝔅 V' A') id (φ.hom ∘ ·)) :=
  (isMap_sysOf X S 𝔅 φ le).isHom X.valid_sys X.valid_sys

theorem chMap_comp {V V' V'' : Rep.{0} R H} (f : V ⟶ V') (g : V' ⟶ V'') {A A' A'' : Set (Pos K)} (a : A' ⊆ A) (b : A'' ⊆ A') :
    chMap X S 𝔅 (f ≫ g) (b.trans a) = chMap X S 𝔅 f a ≫ chMap X S 𝔅 g b := by
  refine .trans (congrArg (IsDifferentialGraded.toHom _ _) (Sys.hom_ext fun s n y m => ?_)) (IsDifferentialGraded.toHom_comp _ _ _ (isHom_sysOf X S 𝔅 f a) (isHom_sysOf X S 𝔅 g b))
  rw [(isMap_sysOf X S 𝔅 (f ≫ g) (b.trans a)).map_of m, LinearMap.comp_apply, (isMap_sysOf X S 𝔅 f a).map_of m,
    (isMap_sysOf X S 𝔅 g b).map_of ((isMap_sysOf X S 𝔅 f a).sub s n y m)]
  simp only [List.map_id]; rfl

def chains (A : Set (Pos K)) : Rep.{0} R H ⥤ ArtinAllFields.OperatorCalculus.Cx R where
  obj V := functionChainComplex X S (indSub 𝔅 V) A
  map φ := chMap X S 𝔅 φ le_rfl
  map_id V := .trans (congrArg (IsDifferentialGraded.toHom _ _) (Sys.hom_ext fun s _ a m => ((isMap_sysOf X S 𝔅 (𝟙 V) le_rfl).map_of m).trans (by simp))) (IsDifferentialGraded.toHom_id _)
  map_comp f g := chMap_comp X S 𝔅 f g le_rfl le_rfl

instance (A) : (chains X S 𝔅 A).Additive where
  map_add {V V' f g} := by
    have k := fun f : V ⟶ V' => isMap_sysOf X S 𝔅 f (le_refl A)
    refine .trans (congrArg (IsDifferentialGraded.toHom _ _) (Sys.hom_ext fun s n a m => ?_)) (IsDifferentialGraded.toHom_add _ _ (isHom_sysOf X S 𝔅 f le_rfl) (isHom_sysOf X S 𝔅 g le_rfl))
    rw [(k (f + g)).map_of m, LinearMap.add_apply, (k f).map_of m, (k g).map_of m]
    exact ((Sys.isCo_of _).lin _).add _ ((k f).sub s n a m) _ ((k g).sub s n a m)

def chainsRestrict {A A'} (le : A' ⊆ A) : chains X S 𝔅 A ⟶ chains X S 𝔅 A' :=
  ⟨fun _ => chMap X S 𝔅 (𝟙 _) le, fun _ _ f => (chMap_comp X S 𝔅 f (𝟙 _) le_rfl le).symm.trans (chMap_comp X S 𝔅 (𝟙 _) f le le_rfl)⟩

variable {X S} in
def locMap {C C' : X.Coef N R S} {φ} (_ : (C.sys (cong p K N)).IsMap (C'.sys (cong p K N)) id id (locOp S φ)) :
    functionChainComplex X S C.π C.A ⟶ functionChainComplex X S C'.π C'.A := IsDifferentialGraded.toHom _ _ (Sys.map _ _ id (locOp S φ))

def natAlg {I : Type 1} (Y : I → ArtinAllFields.OperatorCalculus.Cx R) (𝓕 : ∀ i j, Set (Y i ⟶ Y j)) : Subalgebra R (∀ i, End (Y i)) where
  carrier := {T | ∀ i j, ∀ f ∈ 𝓕 i j, f ≫ T j = T i ≫ f}
  mul_mem' a b i j f h := by simp [End.mul_def, reassoc_of% b i j f h, a i j f h]
  add_mem' a b i j f h := (Preadditive.comp_add ..).trans (.trans (congrArg₂ _ (a i j f h) (b i j f h)) (Preadditive.add_comp ..).symm)
  algebraMap_mem' r i j f _ := show f ≫ (r • 𝟙 _) = (r • 𝟙 _) ≫ f by simp

variable (N R) in
def Oper : Type 1 := natAlg (fun C : X.Coef N R S => functionChainComplex X S C.π C.A) fun _ _ => {f | ∃ φ h, f = locMap (φ := φ) h}

instance : Ring (Oper N R X S) := inferInstanceAs (Ring (natAlg _ _))
instance : Algebra R (Oper N R X S) := inferInstanceAs (Algebra R (natAlg _ _))

def Oper.of (T : ∀ C : X.Coef N R S, Module.End R (C.sys (cong p K N)).Ch) : Oper N R X S :=
  Classical.epsilon fun T' => ∀ C, T'.1 C = IsDifferentialGraded.toHom _ _ (T C)

def Oper.hecke (v : Pl K) (i : ℕ) : Oper N R X S := if v ∈ S then 0 else Oper.of X S fun _ => ArtinAllFields.Cx.hecke v i _

section
variable {X S} (T : Oper N R X S)

def Oper.on (π : Submodule R (GA K N → W)) (A) : functionChainComplex X S π A ⟶ functionChainComplex X S π A := if h : X.IsSupp S A then T.1 ⟨W, π, A, h⟩ else 0

theorem Oper.chMap_on {V V' : Rep.{0} R H} (φ : V ⟶ V') {A A'} (le : A' ⊆ A) (h : X.IsSupp S A) (h' : X.IsSupp S A') :
    chMap X S 𝔅 φ le ≫ T.on _ _ = T.on _ _ ≫ chMap X S 𝔅 φ le := by
  have e : locOp (N := N) S (fun f => φ.hom (f 1)) = (φ.hom ∘ ·) := by ext; simp [locOp]
  rw [Oper.on, Oper.on, dif_pos h, dif_pos h']
  exact T.2 ⟨V, _, A, h⟩ ⟨V', _, A', h'⟩ _ ⟨fun f => φ.hom (f 1), e ▸ isMap_sysOf X S 𝔅 φ le, by simp only [locMap, e]; rfl⟩

def Oper.nat (A) : chains X S 𝔅 A ⟶ chains X S 𝔅 A := ⟨fun _ => T.on _ A, fun _ _ φ => by
  by_cases h : X.IsSupp S A
  · exact T.chMap_on 𝔅 φ le_rfl h h
  · simp only [Oper.on, dif_neg h]; exact Limits.comp_zero.trans Limits.zero_comp.symm⟩

def Oper.Over (φ : R →+* R') {S'} (T' : Oper N R' X S') : Prop := ∀ (C : X.Coef N R S) (C' : X.Coef N R' S') (w : C.W →ₛₗ[φ] C'.W),
  IsChange w (C.sys (cong p K N)) (C'.sys (cong p K N)) → ∀ i x x',
    IsDifferentialGraded.val _ i x' = change w _ _ (IsDifferentialGraded.val _ i x) → IsDifferentialGraded.val _ i (((T'.1 C').f i).hom x') = change w _ _ (IsDifferentialGraded.val _ i (((T.1 C).f i).hom x))

def Oper.push (φ : R →+* R') (S') : Oper N R' X S' := Classical.epsilon (T.Over φ)
end

structure IsMod (V : Rep.{0} R (GA K N)) : Prop where
  smooth : IsSmoothRep V
  free : Module.Free R V
  at_ : ∀ g, V.ρ (part T g) = V.ρ g

structure IsCompactOpenSubgroupAt (J : Subgroup (GA K N)) : Prop where
  compact : IsCompact (J : Set (GA K N))
  isOpen : IsOpen (part T ⁻¹' (J : Set (GA K N)))
  at_ : ∀ j ∈ J, part T j = j

variable (R) in
abbrev compactInductionFunctor (J : Subgroup (GA K N)) : Rep.{0} R J ⥤ Rep.{0} R (GA K N) := ind {b | part T b.1 = b.2.1 ∧ b.2.2 = 1}

abbrev atPlace₂ (v : Pl K) : GA K N →* GL (Fin N) (v.adicCompletion K) := Matrix.GeneralLinearGroup.map (ev v)

variable (K N M) in
structure Blk where
  V : Set (Pl K)
  o : Pl K → ℕ
  le : ∀ v, o v + M ≤ N

def Blk.idx (B : Blk N M K) (v : Pl K) (i : Fin M) : Fin N := ⟨B.o v + i, by have := B.le v; omega⟩
def Blk.Has (B : Blk N M K) (v : Pl K) (i : ℕ) : Prop := v ∈ B.V ∧ B.o v ≤ i ∧ i < B.o v + M

structure Blk.IsTri (B : Blk N M K) (b : GA K N) (g : GA K M) (t : Fin N → (Af K)ˣ) : Prop where
  at_ : part B.V g = g
  block : ∀ v ∈ B.V, ∀ i j, ev v (b.val (B.idx v i) (B.idx v j)) = ev v (g.val i j)
  one : ∀ v (i : Fin N), B.Has v i → ev v (t i).val = 1
  tri : ∀ v (i j : Fin N), j ≤ i → ¬ (B.Has v i ∧ B.Has v j) → ev v (b.val i j) = ev v ((X.nat (diag t)).val i j)

variable (N R) in
def idRel : Set (GA K N × GA K N × R) := {b | part S b.1 = b.2.1 ∧ b.2.2 = 1}

variable [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ)

def Oper.zeta (c : Ker N N K R) (la : (Af K)ˣ → R) : Oper N R X S := Oper.of X S fun _ => X.zeta T c la _

def psRel : Set (GA K N × Unit × R) := {b | ∃ t, X.IsTri (part T b.1) t ∧ b.2.2 = ↑(X.wt T δ t)⁻¹}

abbrev ps : Rep.{0} R (GA K N) := (ind (psRel X T δ)).obj (.trivial R Unit R)

def parRel (B : Blk N M K) : Set (GA K N × GA K M × R) := {b | ∃ t, B.IsTri X (part T b.1) b.2.1 t ∧
  b.2.2 = ↑((X.wt T δ t)⁻¹ * ∏ᶠ v ∈ B.V, eps p {v} R (X.cls b.2.1) ^ if v ∈ X.P then B.o v else N - M - B.o v)}

abbrev par (B : Blk N M K) : Rep.{0} R (GA K M) ⥤ Rep.{0} R (GA K N) := ind (parRel X T δ B)

end ArtinAllFields.EF.Sh
