import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Cech.Hartogs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.Zigzag

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Function ArtinSoluble.Cech T2

variable {S a b c a' b' c' : Type} [CommRing S] [Fintype a] [Fintype b] [Fintype c] [Fintype a'] [Fintype b'] [Fintype c']
  {v : S} {f : Fin 5 → S} {𝔫 : Ideal S}

structure Base (v : S) (f : Fin 5 → S) (𝔫 : Ideal S) : Prop where
  deep : Deep f (S ⧸ Ideal.span {v})
  reg : IsSMulRegular S v
  mem : v ∈ 𝔫

namespace HartogsMatrixComplex
open TensorProduct LinearMap
variable {E E' : Type} [AddCommGroup E] [Module S E] [AddCommGroup E'] [Module S E'] (hE : ∀ e : E, v • e = 0)

def unit : E ⊗[S] (S ⧸ Ideal.span {v}) ≃ₗ[S] E :=
  tensorQuotEquivQuotSMul E _ ≪≫ₗ Submodule.quotEquivOfEqBot _ (by
    rw [Submodule.ideal_span_singleton_smul, eq_bot_iff]; rintro _ ⟨x, -, rfl⟩; exact hE x)

open Classical in
def vec : (a → S ⧸ Ideal.span {v}) ⊗[S] E ≃ₗ[S] (a → E) :=
  TensorProduct.comm _ _ _ ≪≫ₗ piRight S S E _ ≪≫ₗ .piCongrRight fun _ => unit hE

theorem vec_tmul (x : a → _) (e : E) (i) : vec hE (x ⊗ₜ e) i = unit hE (e ⊗ₜ x i) := rfl

theorem vec_rTensor (D : Matrix b a S) (x) : vec hE ((matVecLin _ D).rTensor E x) = matVecLin E D (vec hE x) := by
  induction x with
  | tmul x e => ext i; simp [vec_tmul, mvec, tmul_sum]
  | _ => simp only [map_add, map_zero, *]

theorem vec_symm (D : Matrix b a S) (x) : (matVecLin _ D).rTensor E ((vec hE).symm x) = (vec hE).symm (mvec D x) :=
  (vec hE).injective (by simp [vec_rTensor])

theorem vec_lTensor (hE' : ∀ e : E', v • e = 0) (g : E →ₗ[S] E') (x) (i : a) :
    vec hE' (g.lTensor _ x) i = g (vec hE x i) := by
  induction x with
  | tmul x e =>
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x i)
    simp [vec_tmul, ← hr, unit]
  | _ => simp only [map_add, map_zero, Pi.add_apply, Pi.zero_apply, *]

def kerEquiv (D : Matrix b a S) : ker (matVecLin E D) ≃ₗ[S] ker ((matVecLin (S ⧸ Ideal.span {v}) D).rTensor E) :=
  (vec hE).symm.ofSubmodules _ _ <| Submodule.ext fun x => by
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, mem_ker, ← vec_rTensor]; simp

theorem vec_kerEquiv (D : Matrix b a S) (x) : vec hE (kerEquiv hE D x).1 = x.1 := (vec hE).apply_symm_apply _

end HartogsMatrixComplex

theorem Base.kill (h : Base v f 𝔫) (x : S ⧸ 𝔫) : v • x = 0 := by
  simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.2 h.mem]

namespace Cmp
open HartogsMatrixComplex
variable {P : ThreeTermMatrixComplex v a b c} {P' : ThreeTermMatrixComplex v a' b' c'} {Θ : Face → c → Prop} {Θ' : Face → c' → Prop} {X X' : Cube S Face}
  {N N' : T2 S} {r : N.Hom (trunc (cech X))} {r' : N'.Hom (trunc (cech X'))}

theorem hasModel (C : Cmp f P Θ X) (hd : Deep f (S ⧸ Ideal.span {v})) {short : Prop} (h : short → IsEmpty a) :
    HasModel v short (cech X) :=
  ⟨C.exact3 hd, C.toRes hd, ⟨a, ‹_›, ⟨.refl S (a → _)⟩⟩, ⟨b, ‹_›, ⟨.refl S (b → _)⟩⟩, ⟨c, ‹_›, ⟨.refl S (c → _)⟩⟩,
    fun s => ⟨fun _ _ => funext (h s).elim⟩⟩

abbrev torEquiv (C : Cmp f P Θ X) (h : Base v f 𝔫) (hr : r.IsRed v) (i) :=
  hr.equiv i h.reg (C.isModel h.deep) h.kill

def t0 (C : Cmp f P Θ X) (h : Base v f 𝔫) (hr : r.IsRed v) :
    LinearMap.ker (matVecLin (S ⧸ 𝔫) P.D0) →ₗ[S] (tor S false (S ⧸ 𝔫)).obj N :=
  (kerEquiv h.kill P.D0 ≪≫ₗ (C.toRes h.deep).cl0 _ ≪≫ₗ (C.torEquiv h hr false).symm).toLinearMap

def t1 (C : Cmp f P Θ X) (h : Base v f 𝔫) (hr : r.IsRed v) :
    LinearMap.ker (matVecLin (S ⧸ 𝔫) P.D1) →ₗ[S] (tor S true (S ⧸ 𝔫)).obj N :=
  (C.torEquiv h hr true).symm.toLinearMap ∘ₗ (C.toRes h.deep).cl1 _ ∘ₗ (kerEquiv h.kill P.D1).toLinearMap

variable (C : Cmp f P Θ X) {C' : Cmp f P' Θ' X'} (h : Base v f 𝔫) (hr : r.IsRed v) (hr' : r'.IsRed v)

theorem torEquiv_t0 (x) : C.torEquiv h hr _ (C.t0 h hr x) = (C.toRes h.deep).cl0 _ (kerEquiv h.kill P.D0 x) :=
  (C.torEquiv h hr _).apply_symm_apply _

theorem torEquiv_t1 (x) : C.torEquiv h hr _ (C.t1 h hr x) = (C.toRes h.deep).cl1 _ (kerEquiv h.kill P.D1 x) :=
  (C.torEquiv h hr _).apply_symm_apply _

theorem t0_bij : Bijective (C.t0 h hr) := by unfold t0; exact LinearEquiv.bijective _

theorem t1_surj : Surjective (C.t1 h hr) :=
  (C.torEquiv h hr true).symm.surjective.comp (((C.toRes h.deep).cl1_surjective _).comp (kerEquiv h.kill P.D1).surjective)

theorem t1_eq_zero (x) : C.t1 h hr x = 0 ↔ ∃ y, mvec P.D0 y = x.1 := by
  rw [← (C.torEquiv h hr true).map_eq_zero_iff, torEquiv_t1]
  refine (Res.cl1_eq_zero_iff _ _ _).trans <| (vec (a := a) h.kill).symm.surjective.exists.trans <| exists_congr fun y => ?_
  exact (vec_symm h.kill P.D0 y).congr_left.trans (vec h.kill).symm.injective.eq_iff

include C h hr in
theorem spans (π : Matrix b b S) (hπ : ∀ (E : Type) [AddCommGroup E] [Module S E], Module.IsTorsionBySet S E 𝔫 →
    ∀ x : b → E, mvec P.D1 (mvec π x) = 0 ∧ (mvec P.D1 x = 0 → mvec π x = x)) : N.free.Spans 𝔫 := by
  classical
  refine hr.spans h.reg (C.isModel h.deep) h.mem fun E _ _ hE => ?_
  show LinearMap.ker ((matVecLin (S ⧸ Ideal.span {v}) P.D1).rTensor E) ≤
    ⨆ g : (S ⧸ 𝔫) →ₗ[S] E, (LinearMap.ker ((matVecLin (S ⧸ Ideal.span {v}) P.D1).rTensor (S ⧸ 𝔫))).map (g.lTensor _)
  intro z (hz : _ = _)
  have kE (e : E) : v • e = 0 := @hE e ⟨v, h.mem⟩
  have (j : b) : ∃ g : (S ⧸ 𝔫) →ₗ[S] E, g 1 = vec kE z j :=
    ⟨𝔫.liftQ (.toSpanSingleton S E (vec kE z j)) fun s hs => @hE _ ⟨s, hs⟩, one_smul S _⟩
  choose g hg using this
  have e : z = ∑ j, (g j).lTensor _ ((vec h.kill).symm (mvec π (Pi.single j 1))) := (vec kE).injective <| by
    rw [← (hπ E hE (vec kE z)).2 (by simpa [hz] using (vec_rTensor kE P.D1 z).symm)]
    ext i
    simp [vec_lTensor h.kill, mvec, Pi.single_apply, hg]
  rw [e]
  refine sum_mem fun j _ => Submodule.mem_iSup_of_mem (g j) (Submodule.mem_map_of_mem ?_)
  rw [LinearMap.mem_ker, vec_symm,
    (hπ (S ⧸ 𝔫) ((Module.isTorsionBySet_quotient_iff _ _).2 fun x _ => 𝔫.mul_mem_right x) _).1, map_zero]

variable {C} {φ : P.Hom P'} {ψ : Map X X'} {α : N.Hom N'}

theorem Over.t0 (o : C.Over C' φ ψ) (e : r'.comp α = (truncMap ψ.cech).comp r) (x) :
    ∃ x', C'.t0 h hr' x' = (tor S false (S ⧸ 𝔫)).map α (C.t0 h hr x) ∧ x'.1 = mvec φ.φ0 x.1 := by
  obtain ⟨y, hy⟩ := (kerEquiv h.kill P'.D0).surjective ((o.toOver h.deep).z0 _ (kerEquiv h.kill P.D0 x))
  refine ⟨y, (C'.torEquiv h hr' _).injective ?_,
    (vec h.kill).symm.injective ((congrArg Subtype.val hy).trans (vec_symm h.kill φ.φ0 x.1))⟩
  rw [torEquiv_t0, hy]
  refine .trans ?_ (hr.equiv_map _ h.reg (C.isModel h.deep) hr' (C'.isModel h.deep) h.kill e (o.toOver h.deep) _).symm
  exact (congrArg ((o.toOver h.deep).H _ _) (C.torEquiv_t0 h hr x)).symm

theorem Over.t1 (o : C.Over C' φ ψ) (e : r'.comp α = (truncMap ψ.cech).comp r) (x) :
    ∃ x', C'.t1 h hr' x' = (tor S true (S ⧸ 𝔫)).map α (C.t1 h hr x) ∧ x'.1 = mvec φ.φ1 x.1 := by
  obtain ⟨y, hy⟩ := (kerEquiv h.kill P'.D1).surjective ((o.toOver h.deep).z1 _ (kerEquiv h.kill P.D1 x))
  refine ⟨y, (C'.torEquiv h hr' _).injective ?_,
    (vec h.kill).symm.injective ((congrArg Subtype.val hy).trans (vec_symm h.kill φ.φ1 x.1))⟩
  rw [torEquiv_t1, hy]
  refine .trans ?_ (hr.equiv_map _ h.reg (C.isModel h.deep) hr' (C'.isModel h.deep) h.kill e (o.toOver h.deep) _).symm
  exact (congrArg ((o.toOver h.deep).H _ _) (C.torEquiv_t1 h hr x)).symm

attribute [irreducible] t0 t1

end Cmp
end ArtinSoluble.R.ModelComparison₂
