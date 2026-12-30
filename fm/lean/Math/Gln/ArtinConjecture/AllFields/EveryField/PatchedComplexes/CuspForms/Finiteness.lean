import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeRankDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Finiteness.HidaControl
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Finiteness.LatticeReduction
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open Polynomial Topology Ch _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K O C : Type} [Field K] [NumberField K] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Field C]
  {X : Side p K} {T : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Oˣ} {D : HidaTheory.Dat p N O C T} (h : D.For X δ) {A : Set (Pos K)} {I : Ideal O} {v : Pl K}

variable (X A) in
theorem valid {R : Type} [CommRing R] {𝒮 : Submodule R (GA K N → R)} (l : HidaTheory.Left 𝒮) : (X.sys 𝒮 A).Valid := HidaTheory.Both.valid X A l

variable (X δ D A I) in
abbrev reduce := change (Ideal.Quotient.mk I).toSemilinearMap (X.sys D.ps A) (X.ord T (HidaTheory.characterModIdeal δ I) A (O ⧸ I))

include h

theorem heckeT_mem (hv : v ∉ T) (i) {f} (m : f ∈ D.ps) : heckeT v i f ∈ D.ps := HidaTheory.Both.heckeT_mem h hv i m

variable (hA : A = ∅ ∨ A = .univ)
include hA

theorem isMap_hecke (hv : v ∉ T) (i) : (X.sys D.ps A).IsMap (X.sys D.ps A) id id (heckeP v i) :=
  ⟨fun _ _ => rfl, fun _ _ => Cx.HeckeOperators.heckeP_lin _, fun _ _ _ f _ => Cx.HeckeOperators.heckeP_left _ f, fun _ _ _ m => zsmul_mem (heckeT_mem h hv i m) _,
    fun s _ _ m k => s.map_id.symm ▸ (HidaTheory.Both.sph h hv m).vanish X hv (HidaTheory.Both.isSupp X hA T) k⟩

theorem commute_hecke (hv : v ∉ T) {w} (hw : w ∉ T) (i j) : Commute (hecke v i (X.sys D.ps A)) (hecke w j (X.sys D.ps A)) := Sys.hom_ext fun s n f m => by
  have a := isMap_hecke h hA hv i
  have b := isMap_hecke h hA hw j
  simp only [Module.End.mul_apply, hecke]
  rw [a.map_of m, b.map_of m, a.map_of (b.sub s n f m), b.map_of (a.sub s n f m), (HidaTheory.Both.sph h hv m).comm (HidaTheory.Both.sph h hw m)]

theorem torsionFree : ∀ c ≠ (0 : O), ∀ x : (X.sys D.ps A).Ch, c • x = 0 → x = 0 := fun c z x e => by
  have M : HidaTheory.IsCoefficientMap D.ps D.ps (c • .id) := D.mp fun _ _ => rfl
  refine HidaTheory.Both.mp_inj X hA M (fun f _ e => (smul_eq_zero.1 (show c • f = 0 from e)).resolve_left z) ?_
  rwa [map_zero, show HidaTheory.Both.mp X A M = c • .id from Sys.hom_ext fun s _ f m => (HidaTheory.Both.mp_of X hA M m).trans (((X.sys D.ps A).isCo_of.lin s).smul c f m)]

theorem finite (n) : HidaTheory.HasFiniteHomology O (X.sys D.ps A).Ch n := HidaTheory.Both.finite X D hA h.lev n

theorem isRed (ne : I ≠ ⊥) : HidaTheory.IsRed (reduce X δ D A I) := HidaTheory.Both.isRed h hA ne

theorem reduce_hecke (ne : I ≠ ⊥) (hv : v ∉ T) (i x) : reduce X δ D A I (hecke v i _ x) = hecke v i _ (reduce X δ D A I x) := by
  have a := isMap_hecke h hA hv i
  have c := HidaTheory.Both.isChange h hA ne
  refine Sys.Ch.ind (fun s f m => ?_) (fun _ _ a b => by simp only [map_add, a, b]) x
  rw [hecke, hecke, a.map_of m, c.of m, c.of (by exact a.sub [default] (by simp) f m),
    (X.isMap_hecke h.lev hv (HidaTheory.Both.isSupp X hA T) i).map_of (c.sub s f m), Sh.ExactFreeChains.map_heckeP]

end ArtinAllFields.EF.Sh.PatchedCuspForms
