import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Analyticity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix
theorem onePunctureFamilies_NI_of_RP_OP_KF_GD_YF_MI : FamiliesFromGenerators₂ → FamilyOperatorExists → CommutingDerivationFamilyProperty → MovedGeneratorFamilyGood → TriangularFamilyScalarCentraliser → FamilyMinorsStatement → OnePunctureCommutingDerivation := by
  intro rp op kf gd yf mi p _ X M ν T nt cm o σ n _ _ _ _ si f fi
  obtain ⟨T', o', -, de⟩ := op p X 0 ν nt
  obtain ⟨ρ0, a1, s, a6, a7⟩ := yf p X σ n si f
  obtain ⟨⟨ρ, tk⟩, g⟩ := gd p X _ _ ρ0 a1
  have b3 := g M ρ 0 (by have := Fintype.card_pos (α := n); simp; omega) tk
  obtain ⟨b1, b2, -⟩ := tk
  have f1 : HasFiniteImageAtOrigin₂ ρ := fun k l => by
    rw [show (fun q => ρ q k l 0) = fun q => fromBlocks (si q) 0 0 1 k l 0 from funext fun q => by rw [← a6, b2, Finsupp.mapDomain_zero]]
    rcases k with k | k <;> rcases l with l | l
    exacts [fi k l, .const _, .const _, .const _]
  obtain ⟨O, h⟩ := (rp.2 p X σ n si f).2.2.2.1 fi
  convert a7 T' (mi p X _ _ ρ0 a1 _ ρ (cw T' ρ) _ b1 b2 (fun q k l I => congrArg (T' · q) (funext fun y => b2 y k l I)) (de _ _ ρ b1 f1) s
    ((b3.2 _ (de _ _ ρ b1 f1)).1 (kf p X _ _ ρ b1 M ν T' nt cm o' f1))) using 1
  funext q k l I
  obtain ⟨m, r, φ, c, -, e, -⟩ := ((an_holds₄ p X).2 O.toSubgroup (I.degree + 1) O.isOpen).2.2
  obtain ⟨x, w⟩ := e _ (h k l I)
  show T (fun y => si y k l I) q = T' (fun y => si y k l I) q
  rw [w, o _ r φ c, o' _ r φ c]
end ProPGrothendieck.SurfaceGroupOuterActions.K
