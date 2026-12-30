import Gln.ArtinConjecture.SolubleLayers.Algebra.Cech.CechComplex
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.TwoTermComplexes
noncomputable section
namespace ArtinSoluble.Cech
open Function Cx ArtinSoluble.R
variable {S : Type} [CommRing S] {C D C' D' : Cx S}

@[reducible] def trunc (C : Cx S) : T2 S where
  C := C.X 1
  Z := LinearMap.ker (C.d 2)
  d := (C.d 1).codRestrict _ (C.dd 1)

@[reducible] def truncMap (φ : Hom C D) : (trunc C).Hom (trunc D) :=
  ⟨φ.f 1, (φ.f 2).restrict fun _ h => φ.closed h, fun x => Subtype.ext (φ.comm 1 x).symm⟩

@[reducible] def coker (φ : Hom C D) : Cx S where
  X n := D.X n ⧸ LinearMap.range (φ.f n)
  d n := Submodule.mapQ _ _ (D.d n) fun _ ⟨x, e⟩ => ⟨_, e ▸ (φ.comm n x).symm⟩
  dd n x := by obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x; exact congrArg (Submodule.mkQ _) (D.dd n x)

def toCoker (φ : Hom C D) : Hom D (coker φ) := ⟨fun _ => Submodule.mkQ _, fun _ _ => rfl⟩

theorem toCoker_surj (φ : Hom C D) (n) : Surjective ((toCoker φ).f n) := Submodule.mkQ_surjective _
theorem toCoker_exact (φ : Hom C D) (n) : Exact (φ.f n) ((toCoker φ).f n) := LinearMap.exact_map_mkQ_range _

def cokerMap {φ : Hom C D} {φ' : Hom C' D'} (α : Hom C C') (β : Hom D D')
    (h : ∀ n x, β.f n (φ.f n x) = φ'.f n (α.f n x)) : Hom (coker φ) (coker φ') where
  f n := Submodule.mapQ _ _ (β.f n) fun _ ⟨x, e⟩ => ⟨_, e ▸ (h n x).symm⟩
  comm n x := by obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x; exact congrArg (Submodule.mkQ _) (β.comm n x)

variable {X Y X' Y' : Cube S Face}

protected def Map.coker (φ : Map X Y) : Cube S Face where
  obj I := coker (φ.app I)
  res h := cokerMap (X.res h) (Y.res h) (φ.nat h)
  res_res h h' n x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x; exact congrArg (Submodule.mkQ _) (Y.res_res h h' n x)

protected def Map.toCoker (φ : Map X Y) : Map Y φ.coker := ⟨fun I => toCoker (φ.app I), fun _ _ _ => rfl⟩

protected def Map.cokerMap {φ : Map X Y} {φ' : Map X' Y'} (α : Map X X') (β : Map Y Y')
    (h : β.comp φ = φ'.comp α) : Map φ.coker φ'.coker where
  app I := cokerMap (α.app I) (β.app I) fun n x => congrArg (fun ψ : Map X Y' => (ψ.app I).f n x) h
  nat k n x := by obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x; exact congrArg (Submodule.mkQ _) (β.nat k n x)

def FreeMod (u : S) (M : Type) [AddCommGroup M] [Module S M] : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Nonempty (M ≃ₗ[S] (ι → S ⧸ Ideal.span {u}))

structure HasModel (u : S) (short : Prop) (C : Cx S) : Prop where
  h3 : ∀ x, C.d 3 x = 0 → ∃ y, C.d 2 y = x
  res : ∃ P : (trunc C).Res, FreeMod u P.P0 ∧ FreeMod u P.P1 ∧ FreeMod u P.P2 ∧ (short → Subsingleton P.P0)

end ArtinSoluble.Cech
