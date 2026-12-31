import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ValueDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Theta
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Zeta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Patching
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W U R R' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing U] [CommRing R]
  [CommRing R'] {S : F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R}
variable {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) [Algebra (Witt p) W] [IsCNL R] [PComplete p R] [IsCNL R']

theorem OperatorMeasure.IsSys.map {𝔷 : OperatorMeasure 𝔫} {Θ} (h : 𝔷.IsSys 𝔣 θ Θ) (f : R →+* R') [IsLocalHom f] : 𝔷.IsSys 𝔣 (f ∘ θ) fun T => measureRingMap f (Θ T) :=
  fun c c' l t => (Th.coeff_measureRingMap_eq_map f _ _ _ _).trans (congrArg f (h c c' l t))

namespace FieldChoices
theorem isSeq {c : ThetaCoefficientIndex F} {c'} (l : 𝔬.X ⊔ S ≤ c.S) (h : c.Terms c') : 𝔬.patchedTheta.IsSeq S c' := Th.isSeq 𝔬 l h
theorem central {c} (h : 𝔬.patchedTheta.IsSeq S c) : Central 𝔫 (𝔬.patchedTheta.seq 𝔣 c) := Th.central 𝔬 h
theorem isConst (c) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ φ : Sh.TruncatedStageRing 𝔣.Λ i.1 →ₐ[W] Sh.TruncatedStageRing 𝔣.Λ i.1, (𝔬.patchedTheta.seq 𝔣 c i).Over φ.toRingHom (𝔬.patchedTheta.seq 𝔣 c i) := .of_forall fun _ φ => by
  have e (j : ℕ) (w : Witt p) : algebraMap _ (Sh.TruncatedStageRing 𝔣.Λ j) w = algebraMap W _ (algebraMap _ W w) :=
    congrArg (algebraMap 𝔣.Λ (Sh.TruncatedStageRing 𝔣.Λ j)) (IsScalarTower.algebraMap_apply (Witt p) W 𝔣.Λ w)
  simp only [OperatorMeasure.seq]; exact Th.op_over 𝔬 fun w => by rw [e]; exact φ.commutes _

variable {g : 𝕋 (OO W) F n →+* R} (dp : S.IsDeep) (v : IsOpChar 𝔣 𝔫 g θ)
include dp v

theorem exists_pole : ∃ N : ℕ → ℕ, ∀ e c, 𝔬.patchedTheta.IsSeq S c → (∀ᶠ m in NatHyperfilter, (c m).k + N e < 0 ∧ ∀ a : (c m).S.LevelClassGroup, a ^ p ^ e ∈ (c m).U) →
    θ (𝔬.patchedTheta.seq 𝔣 c) ∈ maximalIdeal R ^ e := by
  choose k z using fun e => (Th.laws 𝔬 dp v).small e e
  exact ⟨fun e => (k e).natAbs, fun e c s h => z e _ (𝔬.central s) (Th.ae fun j => (h.and s).mono fun m ⟨⟨l, o⟩, a, b⟩ =>
    Th.op_polar 𝔬 (Th.nil_st _ (Th.p_mem 𝔣) j) a (𝔫.isLev S m) b o (by beta_reduce at l; omega))⟩

theorem exists_sys : ∃ Θ, 𝔬.patchedTheta.IsSys 𝔣 θ Θ := by
  choose! Θ h using Th.exists_co 𝔬 (Th.laws 𝔬 dp v)
  exact ⟨Θ, (Th.isSys_iff 𝔬 (Th.laws 𝔬 dp v)).2 h⟩

theorem down_eq {Θ} (h : 𝔬.patchedTheta.IsSys 𝔣 θ Θ) {x : MatRep F.G (Fin (n + 1)) R} (hx : ∀ v ∉ S.primes, (eig 𝔣 g).hecke v = (x (frob v)).charpolyRev)
    {T T'} (m : 𝔬.X ⊔ S ≤ T) (l : T ≤ T') : down l (Θ T') = euler x T T' * Θ T :=
  Th.down_of_steps x Θ l fun _ _ l _ a _ => Th.step 𝔬 (Th.laws 𝔬 dp v) h hx (m.trans a) l
end FieldChoices

end ArtinAllFields.EF.MC
