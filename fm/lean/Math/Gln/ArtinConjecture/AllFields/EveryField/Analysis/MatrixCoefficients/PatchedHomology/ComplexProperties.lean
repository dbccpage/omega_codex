import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Eigenclasses
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Devissage
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory HomologicalComplex Sh
set_option Elab.async false
attribute [local irreducible] Sh.patchingFunctor Sh.tot Sh.Num.sharp Sh.Num.blkWild
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} {A L : Type} [CommRing A] [Field L]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] (V : An.Places p D.K) (y : Datum N (StageRingProduct R) S) (x : StageRingProduct R →+* A)
  (P : ∀ Y : ArtinAllFields.OperatorCalculus.Cx A, (D.Ops N S R → (Y ⟶ Y)) → Prop) (π : Sh.Tower N D.K R)

structure HoldsW : Prop where
  out : P _ fun T => (D.op x ⊥ (id T)).app ((D.sharp y).obj π)

variable [NeZero N]

structure Holds : Prop where
  out : P _ fun T => (op V y x T).app π

theorem stages_iff (P : ∀ Y : ArtinAllFields.OperatorCalculus.Cx A, (D.Ops N S R → (Y ⟶ Y)) → ((π ⟶ π) → (Y ⟶ Y)) → Prop) :
    P _ (fun T => (patchingFunctor x).map (stageOp V y T π)) (fun f => (patchingFunctor x).map ((stages V y).map f)) ↔ P _ (fun T => (op V y x T).app π) fun f => (cx V y x).map f := .rfl

variable {V y x P π}

theorem HoldsW.holds (h : HoldsW y x P ((D.blkWild y (blk N V)).obj π)) : Holds V y x P π := ⟨h.1⟩

theorem holdsW_of_frame {W : Type} [CommRing W] [EF.IsScal p W] {n} {𝔣 : RankInduction₂.Frame W n S} {τ : 𝔣.Tower D} {g : _ →+* A} (P : ∀ Y : ArtinAllFields.OperatorCalculus.Cx A, (𝔣.Ops D → (Y ⟶ Y)) → Prop)
    (h : P _ (𝔣.op τ g)) : HoldsW 𝔣.y.st (g.comp 𝔣.x) P τ := ⟨h⟩

variable {𝒵 : Set (D.Ops N S R)} {θ : D.Ops N S R → L} {z : StageRingProduct R →+* L}

theorem Holds.point [Nontrivial A] {f : L →+* A} (h : Holds V y (f.comp z) (fun _ => Weak 𝒵 (f ∘ θ)) π) : Holds V y z (fun _ => Weak 𝒵 θ) π :=
  ⟨(stages_iff V y z π fun _ a _ => Weak 𝒵 θ a).1 (Weak.point z f _ ((stages_iff V y (f.comp z) π fun _ a _ => Weak 𝒵 (f ∘ θ) a).2 h.1))⟩

variable {M : LocalModuleFamily N R V} {r : V.ι → Fin N → StageRingProduct R} {c : ℕ} (hp : 2 < p) (ok : y.Ok) (ae : FactorsThroughGerm z) (un : IsUnit (p : L)) (ch : IsChr 𝒵 θ)
include hp ok ae un ch

theorem Holds.top (rz : IsRieszModule V M) (hr : ∀ u a, r u a ∣ p ^ c) (h : Holds V y z (fun _ => Weak 𝒵 θ) (test M r)) : Holds V y z (fun _ => Top 𝒵 θ) (test M r) :=
  ⟨Weak.top_test hp ok rz hr ae un ch h.1⟩

theorem Holds.piece [Fact (7 ≤ p)] (hN : 2 ≤ N) {𝒱 : Weight N} {k} {j : ∀ i : StageIndex₂, _} {d}
    (h : Holds V y z (fun _ a => OccursAsMatrixCoefficient 𝒵 θ fun T => hmap (a T) d) fun i => CochainComplex.mappingCone (V.toCrit 0 (r · · i) 𝒱 k (j i))) :
    ∃ (Q : ∀ u, Piece (V.𝒦 u) (V.s u) 𝒱) (u 𝔰 T : _), IsRieszModule V (pieces Q k j) ∧ (∀ u (f : Crit (V.𝒦 u) (V.s u) 𝒱), (.X : (NormalClosureIntegers (V.𝒦 u))[X]) • f ∈ (Q u).lo) ∧ insert 𝔰 T ⊆ (cmType (V.𝒦 u) !V.s u) ∧
      (Q u).hi = Crit.fil _ 𝒱 (insert 𝔰 T) ∧ (Q u).lo = Crit.fil _ 𝒱 T ∧ Holds V y z (fun _ => Weak 𝒵 θ) (test (pieces Q k j) r) := by
  have nil (j) := (ok.ring j).nil
  obtain ⟨P, th, e⟩ : ∃ P, GradedPieceDevissage.Thick p V.set P ∧ ∀ π, P π ↔ ∃ d, Holds V y z (fun _ a => OccursAsMatrixCoefficient 𝒵 θ fun T => hmap (a T) d) π :=
    ⟨_, GradedPieceDevissage.thick ok ae un (Set.range_subset_iff.2 fun u => (BlockExistence.isCpl V u).wild p) ch, fun _ => ⟨fun h => h.1.imp fun _ h => ⟨h⟩, fun h => ⟨h.imp fun _ h => h.1⟩⟩⟩
  obtain ⟨Q, u, 𝔰, T, lo, hi, le, a, b, o⟩ := th.goal (r := r) (𝒱 := 𝒱) (k := k) (j := j)
    (fun Q lo => ⟨fun i => ArtinAllFieldsProofs.RieszInductionTower.good_pieces V Q k (j i) hp (nil _), fun i u => piece_free (Q u) (lo u) (nil _) (k u) (j i u)⟩) nil ((e _).2 ⟨d, h⟩)
  have w {π} (h : P π) : Holds V y z (fun _ => Weak 𝒵 θ) π := ((e _).1 h).elim fun _ h => ⟨OccursAsMatrixCoefficient.weak h.1⟩
  exact ⟨Q, u, 𝔰, T, .piece Q k j hN lo hi, lo, le, a, b, w o⟩

end ArtinAllFields.EF.An.Find
