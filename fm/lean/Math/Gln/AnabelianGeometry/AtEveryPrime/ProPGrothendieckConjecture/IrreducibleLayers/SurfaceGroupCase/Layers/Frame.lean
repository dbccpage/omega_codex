import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.Frame
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction


noncomputable section

namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.C ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions (FrAtEveryPrime)
open ProPGrothendieck.SenTheoryCharts (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroupAtEveryPrime p}

abbrev hdXAtEveryPrime (X : FrAtEveryPrime p) (φ : X.Q ≃* Y.Q) (hφ : Continuous φ ∧ Continuous φ.symm) : FrAtEveryPrime p where
  Q := Y.Q
  E := X.E × padicAbsGaloisGroup p
  g := X.g
  a := φ ∘ X.a
  b := φ ∘ X.b
  j := (X.j.comp φ.symm.toMonoidHom).prod 1
  κ := ((MulAut.congr φ).toMonoidHom.comp X.κ).comp (.fst _ _)
  G := X.G.comap (.fst _ _)
  χ := X.χ.comp (.fst _ _)
  odd := X.odd
  pro := fun U o _ => Y.pro ⟨U, o⟩
  sf := sf_comp_mulEquiv φ hφ.1 hφ.2 X.sf
  con := ⟨(X.con.1.comp hφ.2).prodMk continuous_const, X.con.2.1.comp continuous_fst,
    hφ.1.comp (X.con.2.2.comp (continuous_fst.fst.prodMk (hφ.2.comp continuous_snd)))⟩
  inn := fun e q => ⟨Prod.ext ((congrArg X.j (φ.symm_apply_apply _)).trans (X.inn e.1 _).1) (by simp), MulEquiv.ext fun y => by
    show φ (X.κ (X.j (φ.symm q)) (φ.symm y)) = _
    simp [(X.inn 1 _).2.1], (X.inn 1 _).2.2⟩
  geo := ⟨X.geo.1.comap _, X.geo.2.1.preimage continuous_fst, fun _ m => X.geo.2.2.1 m, by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 Prod.fst_surjective, ← MonoidHom.range_eq_map]
    exact X.geo.2.2.2⟩
  h2 := fun e l m u v => by simpa [om] using X.h2 e.1 (l.comp φ.toMonoidHom) (m.comp φ.toMonoidHom) (u.comp hφ.1) (v.comp hφ.1)
  sm := fun e l u q => by simpa using X.sm e.1 (l.comp φ.toMonoidHom) (u.comp hφ.1) (φ.symm q)
  op := X.op.imp fun N h u v x y => by
    obtain ⟨e, m, k⟩ := h (φ.symm ∘ u) (φ.symm ∘ v)
      (fun l m a b => by simpa [om] using x (l.comp φ.symm.toMonoidHom) (m.comp φ.symm.toMonoidHom) (a.comp hφ.2) (b.comp hφ.2))
      fun l a i => by simpa using y (l.comp φ.symm.toMonoidHom) (a.comp hφ.2) i
    exact ⟨(e, 1), m, fun l a i => by simpa using k (l.comp φ.toMonoidHom) (a.comp hφ.1) i⟩

end ProPGrothendieck.IR
