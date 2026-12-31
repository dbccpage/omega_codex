import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FaceDefs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh
variable {p n M Q q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  {N : ℕ} (X : Side p K) (S : Set (Pl K))

section
variable {𝒞 : Type*} [Category 𝒞] {Φ Ψ : 𝒞 ⥤ CyclicPatchedModules.Cx R} {Y Z Y' Z' : CyclicPatchedModules.Cx R} {G : Type} [Group G]

def kernelComplex₃ (f : Y ⟶ Z) : CyclicPatchedModules.Cx R where
  X i := .of R (LinearMap.ker (f.f i).hom)
  d i j := ModuleCat.ofHom ((Y.d i j).hom.restrict fun v (h : _ = _) => congr($(f.comm i j).hom v).symm.trans ((congrArg (Z.d i j).hom h).trans (map_zero _)))
  shape i j h := ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr($(Y.shape i j h).hom v.1))
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr($(Y.d_comp_d i j k).hom v.1))

def kerMap {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (a : Y ⟶ Y') {b : Z ⟶ Z'} (e : a ≫ f' = f ≫ b) : kernelComplex₃ f ⟶ kernelComplex₃ f' where
  f i := ModuleCat.ofHom ((a.f i).hom.restrict fun v (h : _ = _) => congr(($(e).f i).hom v).trans ((congrArg (b.f i).hom h).trans (map_zero _)))
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr($(a.comm i j).hom v.1))

def kernelComplexFunctor (f : Φ ⟶ Ψ) : 𝒞 ⥤ CyclicPatchedModules.Cx R where
  obj V := kernelComplex₃ (f.app V)
  map a := kerMap _ (f.naturality a)
  map_id V := HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr(($(Φ.map_id V).f i).hom v.1))
  map_comp a b := HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr(($(Φ.map_comp a b).f i).hom v.1))

instance [Preadditive 𝒞] [Φ.Additive] (f : Φ ⟶ Ψ) : (kernelComplexFunctor f).Additive := ⟨fun {_ _ a b} =>
  HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr(($(Φ.map_add (f := a) (g := b)).f i).hom v.1))⟩

def kerι (f : Φ ⟶ Ψ) : kernelComplexFunctor f ⟶ Φ := ⟨fun _ => ⟨fun _ => ModuleCat.ofHom (Submodule.subtype _), fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

variable (R') in
def baseChangeRep [Algebra R R'] : Rep.{0} R G ⥤ Rep.{0} R' G where
  obj V := .of (X := TensorProduct R R' V) ((Module.End.baseChangeHom R R' V).toMonoidHom.comp V.ρ)
  map f := Rep.ofHom ⟨f.hom.toLinearMap.baseChange R', fun g => (LinearMap.baseChange_comp _ _).symm.trans
    ((congrArg _ (f.hom.2 g)).trans (LinearMap.baseChange_comp _ _))⟩
  map_id _ := Rep.hom_ext (Representation.IntertwiningMap.ext LinearMap.baseChange_id)
  map_comp _ _ := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.baseChange_comp _ _))

instance [Algebra R R'] : (baseChangeRep (R := R) (G := G) R').Additive := ⟨Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.baseChange_add _ _))⟩
end

variable (K M n) in
abbrev GroupTimesTorus : Type := GA K M × (Fin n → (Af K)ˣ)

def torRel (δ : Fin N → (Af K)ˣ →* Rˣ) (B : Blk N M K) (ι : Fin n → Fin N) : Set (GA K N × GroupTimesTorus n M K × R) :=
  {b | (b.1, b.2.1.1, b.2.2) ∈ parRel X S δ B ∧ ∃ t, B.IsTri X (part S b.1) b.2.1.1 t ∧ b.2.1.2 = t ∘ ι}

variable (n) in
def infl : Rep.{0} R (GA K M) ⥤ Rep.{0} R (GroupTimesTorus n M K) :=
  ⟨fun V => .of (V.ρ.comp (.fst _ _)), fun f => Rep.ofHom ⟨f.hom.1, fun g => f.hom.2 g.1⟩, fun _ => rfl, fun _ _ => rfl⟩
instance : (infl (R := R) (K := K) (M := M) n).Additive := ⟨rfl⟩

variable (B : Blk n M K)

def cut (a : GroupTimesTorus n M K) : GroupTimesTorus n M K := (part B.V a.1, fun i => part {v ∈ S | ¬ B.Has v i} (a.2 i))

structure IsSmoothOfLevel (V : Rep.{0} R (GroupTimesTorus n M K)) : Prop where
  smooth : IsSmoothRep V
  at_ : ∀ a, V.ρ (cut S B a) = V.ρ a

variable (p) in
structure NeatLevel where
  (𝕂 : Subgroup (GA K M)) (Q : ℕ)
  wild : B.V ⊆ wild p K
  co : IsCompactOpenSubgroupAt B.V 𝕂
  pow : ∃ e, Q = p ^ (e + 1)
  le : 𝕂 ≤ cong (p * Q ^ 2) K M
  free : ∀ v ∈ ArtinAllFields.Cx.wild p K, ∀ a : v.adicCompletion K, (a ^ Q) ^ p = 1 → a ^ Q = 1

section
variable {B} (𝔫 : NeatLevel p B)
def NeatLevel.set : Set (GroupTimesTorus n M K) := {a | (cut S B a).1 ∈ 𝔫.𝕂 ∧ ∃ t, (cut S B a).2 = t ^ 𝔫.Q}

variable (R) in
abbrev NeatLevel.basic (F : Type) [AddCommGroup F] [Module R F] : Rep.{0} R (GroupTimesTorus n M K) := (ind {b : _ × Unit × R | b.1 ∈ 𝔫.set S ∧ b.2.2 = 1}).obj (.trivial R Unit F)

def NeatLevel.IsBasic (V : Rep.{0} R (GroupTimesTorus n M K)) : Prop := ∃ ι : Type, Nonempty (V ≅ 𝔫.basic R S (ι →₀ R))

def NeatLevel.fine : Set (GA K n) := {b | ∃ a ∈ 𝔫.set S, B.IsTri X (part S b) a.1 a.2}
end

abbrev lowChainFunctor (δ : Fin n → (Af K)ˣ →* Rˣ) : Rep.{0} R (GroupTimesTorus n M K) ⥤ CyclicPatchedModules.Cx R := chains X S (torRel X S δ B id) ∅

variable (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ)

abbrev highChainFunctor (𝔈 : Set Bool) : Rep.{0} R (GroupTimesTorus n M K) ⥤ CyclicPatchedModules.Cx R :=
  chains X S (torRel X S δ ⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩ Fin.castSucc) (X.allow S (Face.types n 1 𝔈))

omit [Fact p.Prime] in
theorem allow_le {𝔈 𝔈' : Set Bool} (h : 𝔈 ⊆ 𝔈') : X.allow S (Face.types n 1 𝔈) ⊆ X.allow S (Face.types n 1 𝔈') :=
  fun _ a => ⟨a.1, fun T s => Set.image_mono h (a.2 T s)⟩

def highChainRestriction : highChainFunctor X S B δ .univ ⟶ highChainFunctor X S B δ {true} := chainsRestrict X S _ (allow_le X S (Set.subset_univ _))

abbrev highChainRestrictionKernel := kernelComplexFunctor (highChainRestriction X S B δ)

abbrev chainBoundarySequence (V : Rep.{0} R (GroupTimesTorus n M K)) : BoundarySequence R :=
  ⟨(lowChainFunctor X S B (Fin.init δ)).obj V, (highChainRestrictionKernel X S B δ).obj V, (highChainFunctor X S B δ .univ).obj V, (highChainFunctor X S B δ {true}).obj V, (kerι _).app V, (highChainRestriction X S B δ).app V⟩

def IsSum (Φ : Rep.{0} R (GroupTimesTorus n M K) ⥤ CyclicPatchedModules.Cx R) : Prop := ∀ k, ∃ (ι : Type) (e : ∀ V, IsSmoothOfLevel S B V → (Φ.obj V).X k ≃ₗ[R] ι →₀ V),
  ∀ V V' h h' (f : V ⟶ V') v a, e V' h' (((Φ.map f).f k).hom v) a = f.hom (e V h v a)

end ArtinAllFields.EF.BlockStep₂
