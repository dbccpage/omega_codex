import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.Main
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ProductDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Unit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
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
variable [IsDomain R] [Algebra (OO W) R] [Ints p W] [Fits p W] [B.Over F.G] {A : Type} [CommRing A] [IsCNL A] [IsDomain A] [Algebra ℤ_[p] A]
  {P : Rep p n A} {φ : A →+* R} [IsLocalHom φ] {𝔤 : Ground B F} {κ : 𝔸 W (wildLev F).H}

variable (W) in
structure IsScalarExt (φ : A →+* R) : Prop where
  res : ∀ r : R, ∃ c : OO W, r - algebraMap _ R c ∈ maximalIdeal R
  rad : ((maximalIdeal A).map φ).radical = maximalIdeal R
  dim : ringKrullDim R = ringKrullDim A

theorem Interpolation₂.pushes : Interpolation₂.Pushes n 𝔬.patchedTheta := fun A A' _ _ _ _ _ _ φ a a' w L c md lev le => by
  have := (Th.adm_fixed (𝔬 := 𝔬) md lev le).push (n := n) a.nil φ w 1 c.k
  rw [Th.coeffReading_one, Th.coeffReading_one, ← Th.op_eq, ← Th.op_eq] at this
  have e {A : Type 1} [Ring A] (a b c d : A) : a - b + (b - c) + -1 * (d - c) * 1 = a - d := by noncomm_ring
  have k {T T' : Sh.Oper (n + 1) A 𝔫.X L} (h : (T - T').Null) : (T.push φ L - T'.push φ L).Null :=
    (congrArg Sh.Oper.Null ((Sh.Oper.pushHom φ subset_rfl).map_sub T T')).mp (Sh.Oper.push_null φ subset_rfl _ h)
  replace := ((k (Th.op_null 𝔬 a.nil md lev le)).add this).add ((Th.op_null (n := n) 𝔬 a'.nil md lev le).sandwich (-1) 1)
  rwa [e] at this

theorem Interpolation₂.hasEigs (gr : 𝔨.IsGround n 𝔤) (inp : Inputs) (hn : 0 < n) : Interpolation₂.HasEigs n 𝔬.patchedTheta 𝔤 := by
  intro A O _ _ _ _ _ _ _ _ _ _ _ _ f Q P δ t nb sm irr
  obtain ⟨θ, h⟩ := t.exists_eig 𝔬 inp hn f nb irr
  have a := 𝔬.hasPole t.fixed sm h
  have b := 𝔬.hasNorms t.fixed sm h
  have c := gr.values F le_rfl 𝔫 𝔬 A O f Q P δ θ t nb h
  rw [Interpolation₂.X_eq 𝔬 gr] at a b c
  exact ⟨θ, h, fun s => ⟨a, b, c, s⟩⟩

variable (gr : 𝔨.IsGround n 𝔤) (hκ : IsUnit κ) (res : 𝔬.Splits 𝔣 κ (maximalIdeal R) 1 θ) {Θ : Sys F R} (sys : 𝔬.patchedTheta.IsSys 𝔣 θ Θ) (fam : IsFamily S P)
include gr hκ res sys fam

theorem FieldChoices.associated_residue (ext : IsScalarExt W φ) {T} (l : 𝔤.X ⊔ S ≤ T) : Associated (Iwasawa.mapCoeff _ (residue _) (Θ T))
    (Iwasawa.mapCoeff _ (residue _) (Xi B 𝔤.t ((const W R).comp Ints.unr) ((P.map φ).rep F) T)) :=
  letI := (padicIntHom p R).toAlgebra
  (Interpolation₂.residual 𝔬 gr hκ res ext.res).associated (Interpolation₂.X_eq 𝔬 gr) sys l ((Interpolation₂.small_sup fam.toIsRep φ 𝔤.tame).mono l)

theorem FieldChoices.interpolates (inp : Inputs) (hn : 0 < n) (ext : IsScalarExt W φ) (η : TamePrime F → Fin (n + 1) → A) (sm : ∀ v i, η v i ∈ maximalIdeal A)
    (chart : ∀ v : TamePrime F, v.1 ∈ S.primes → P.rep F (Gal.tau v.1) = 1 + Polynomial.aeval (P.rep F (frob v.1) - 1) (poly (η v)) ∧
      ((P.rep F (frob v.1)).charpoly.map (algebraMap A (FractionRing A))).Separable)
    {g : 𝕋 (OO W) F n →+* R} (hg : g = (Dat.map φ { P.dat F with η }).hom (OO W)) (a : Simple 𝔣 𝔫 (RingHom.ker g)) (v : IsVal 𝔣 𝔫 g ⊥ (.id R) θ) :
    𝔤.Interpolates ((const W R).comp Ints.unr) S P φ Θ :=
  Interpolation₂.interpolates (Interpolation₂.X_eq 𝔬 gr) (Interpolation₂.pushes 𝔬) (Interpolation₂.hasEigs 𝔬 gr inp hn) (Interpolation₂.residual 𝔬 gr hκ res ext.res) sys fam ext.res ext.rad ext.dim η sm chart hg a v
    (fun _ => 𝔬.central) fun l => 𝔬.exists_pole a.deep (v.isOpChar a l)

end ArtinAllFields.EF.MC
