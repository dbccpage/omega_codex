import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.SemidirectProductTransfer.CrossedToSemidirect
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.SemidirectProductTransfer.WeightOneHomomorphisms

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : BaseAtEveryPrime p}

def crossedProductCoordinatesAtEveryPrime (A : ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime X) : tf_Ex A.ρ1 (ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime A) where
  l := ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.left
  r := ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.rightHom
  i := ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl
  pr a b := ⟨a, b⟩
  fst_pair₂ _ _ := rfl
  rightCoordPair _ _ := rfl
  eq _ _ h1 h2 := ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.ext h1 h2
  l_i _ := rfl
  r_i _ := rfl
  cj := ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.conj_inl

def transportCrossedToSemidirectAtEveryPrime {A : ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime X} {A' : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime X'} {φ : X.F ≃* X'.F} (c2 : Continuous φ.symm)
    (T : ClosedSurfaceTowers.CrossedProductTowers.PreAtEveryPrime A) {B' : Subgroup (AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.ArithSemidirectProductAtEveryPrime A')} {bk : B' →* T.E}
    (h : isCorrespondingSubgroup (crossedProductCoordinatesAtEveryPrime A) (semidirectProductCoordinatesAtEveryPrime A') φ T.E B' bk) : AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.PreAtEveryPrime A' where
  KK := T.KK
  iF := T.iF
  iR := T.iR
  iK := T.iK
  iT := T.iT
  E := B'
  act := T.act.comp bk
  faith := T.faith.comp h.inj
  semi e s := (T.semi (bk e) s).trans (congrArg (fun σ : padicAbsGaloisGroup p => algebraMap (Qb p) T.KK (σ s)) (h.rr e))
  cont z := by
    obtain ⟨N, U, hN, hU, hz⟩ := T.cont z
    obtain ⟨N', W, a1, a2, a3⟩ := h.cont N hN
    exact ⟨N', W ⊓ U, a1, a2.inter hU, fun e b1 b2 =>
      hz (bk e) (a3 e b1 b2.1) ((congrArg (fun σ : padicAbsGaloisGroup p => σ ∈ U) (h.rr e)).mpr b2.2)⟩
  img N' hN' := by
    obtain ⟨N, W, a1, a2, a3⟩ := h.img N' hN'
    obtain ⟨U, hU, h1⟩ := T.img N a1
    refine ⟨U ⊓ W, hU.inter a2, fun σ hσ => ?_⟩
    obtain ⟨e, k1, k2⟩ := h1 σ hσ.1
    obtain ⟨e', k3, k4⟩ := a3 e k1 ((congrArg (fun σ : padicAbsGaloisGroup p => σ ∈ W) k2).mpr hσ.2)
    exact ⟨e', k3, k4.trans k2⟩
  D_closed := by
    have k := T.D_closed.preimage c2
    exact (congrArg IsClosed (Set.ext fun d => h.mem d)).mpr k
  fixX e he r := T.fixX (bk e) (isCorrespondingSubgroup_proj_eq_one h e he) r
  fin := by
    obtain ⟨B, hB⟩ := T.fin
    refine ⟨B, fun z hz => hB z fun e he => ?_⟩
    obtain ⟨e', k1, k2⟩ := h.fw e he
    rw [← k2]
    exact hz e' k1
  ram := by
    obtain ⟨S, hS⟩ := T.ram
    refine ⟨S, fun O e h1 h2 h3 => ?_⟩
    obtain ⟨O0, hO0, d, hd1, hd2⟩ := hS O (bk e) (isCorrespondingSubgroup_proj_eq_one h e h1) (fun k => h2 (h.inj (k.trans (map_one bk).symm))) h3
    obtain ⟨d', k3, k4⟩ := h.fw d hd1
    subst k4
    exact ⟨O0, hO0, d', k3, hd2⟩
  cusp O e h1 h3 := h.inj ((T.cusp O (bk e) (isCorrespondingSubgroup_proj_eq_one h e h1) h3).trans (map_one bk).symm)

theorem form_transportCrossedToSemidirect_atEveryPrime {A : ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime X} {A' : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime X'} {φ : X.F ≃* X'.F} (c2 : Continuous φ.symm)
    (T : ClosedSurfaceTowers.CrossedProductTowers.PreAtEveryPrime A) {B' : Subgroup (AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.ArithSemidirectProductAtEveryPrime A')} {bk : B' →* T.E}
    (h : isCorrespondingSubgroup (crossedProductCoordinatesAtEveryPrime A) (semidirectProductCoordinatesAtEveryPrime A') φ T.E B' bk) {V : Subgroup X.F} {V' : Subgroup X'.F}
    {w : X.F → ℂ_[p]} {w' : X'.F → ℂ_[p]} (hV : ∀ v : X'.F, v ∈ V' ↔ φ.symm v ∈ V)
    (hw : ∀ v : X'.F, w' v = w (φ.symm v)) {g : T.KK} (hg : T.IsFormOfHom₂ V w g) : (transportCrossedToSemidirectAtEveryPrime c2 T h).IsDifferentialFormOf V' w' g := by
  refine weightOneForm_transfer_of_mulEquiv_atEveryPrime (KK := T.KK) (x := T.x) (a := T.a) (a' := (transportCrossedToSemidirectAtEveryPrime c2 T h).a) (D := T.D)
    (D' := (transportCrossedToSemidirectAtEveryPrime c2 T h).D) c2 (fun d hd => (h.mem d).1 hd) (fun d hd z => ?_) hV hw hg
  have k : (semidirectProductCoordinatesAtEveryPrime A').i d ∈ B' := hd
  have k' := (h.mem d).1 k
  have e1 : bk ⟨_, k⟩ = ⟨_, k'⟩ := Subtype.ext (h.ii d k)
  have e2 : T.a (φ.symm d) z = T.act ⟨_, k'⟩ z := dif_pos k'
  exact (dif_pos k).trans ((congrArg (fun e : T.E => T.act e z) e1).trans e2.symm)

end

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf
