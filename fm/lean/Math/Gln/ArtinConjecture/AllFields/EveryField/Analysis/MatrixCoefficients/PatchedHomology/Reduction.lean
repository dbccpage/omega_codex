import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.ComplexProperties
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.PatchingQuotient
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Block
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory HomologicalComplex Sh IsLocalRing
set_option Elab.async false
attribute [local irreducible] Sh.patchingFunctor Sh.tot Sh.Num.sharp Sh.Num.blkWild
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {𝔫 : Sh.Num D.K} {S : D.K.Lev} {A Λ B : Type} [CommRing A] [CommRing Λ] [Ring B]
variable {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra ℤ_[p] (R' j)] [∀ j, IsSt p (R' j)] (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1)

theorem homologyMap_eq_of_homotopy₂ {Y : ArtinAllFields.OperatorCalculus.Cx A} {f g : Y ⟶ Y} (h : ArtinAllFields.OperatorCalculus.Htpy f g) (d) : hmap f d = hmap g d := congrArg ModuleCat.Hom.hom (h.some.homologyMap_eq d)

theorem op_htpy {V : An.Places p 𝔫.K} (y : Datum (n + 1) (StageRingProduct R) S) {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) {T T' : 𝔫.Ops (n + 1) S R} (e : ∀ᶠ i in StageUltrafilter₃, (T i - T' i).Null) (π) :
    Holds V y x (fun _ a => ArtinAllFields.OperatorCalculus.Htpy (a T) (a T')) π :=
  have k (τ) : ArtinAllFields.OperatorCalculus.Htpy ((𝔫.op x ⊥ (id T)).app τ) ((𝔫.op x ⊥ (id T')).app τ) := patchOp_htpy 𝔫.X (𝔫.lev S) x _ ⊥ (id T) (id T') ae e τ
  HoldsW.holds ⟨k _⟩

attribute [local irreducible] Sh.chains

set_option maxHeartbeats 600000 in
theorem stages_baseChange {y : Datum (n + 1) (StageRingProduct R) S} (ok : y.Ok) {V : An.Places p 𝔫.K} (le : V.set ⊆ ArtinAllFields.Cx.wild p _) {π : Sh.Tower (n + 1) 𝔫.K R} {π' : Sh.Tower (n + 1) 𝔫.K R'} (tw : IsTower V.set π)
    (b : ∀ i, ComplexBaseChangeData (φ i) (π i) (π' i)) : ∀ᶠ i in StageUltrafilter₃, ∃ m : PatchedBaseChange.SemilinearChainMap₂ (φ i) ((stages V y).obj π i) ((stages V (y.map (sqMap φ))).obj π' i), (∀ n, PatchedBaseChange.Univ (m.f n)) ∧
      (∀ T, m.IsCommutingSemilinearSquare m (stageOp V y T π i) (stageOp V (y.map (sqMap φ)) (𝔫.push S φ T) π' i)) ∧ ∀ (f : π ⟶ π) (f' : π' ⟶ π'), (∀ i, KosBC.Comm (b i) (b i) (f i) (f' i)) →
        m.IsCommutingSemilinearSquare m ((stages V y).map f i) ((stages V (y.map (sqMap φ))).map f' i) := by
  have h := 𝔫.isOver_blk (ι := {f : (π ⟶ π) × (π' ⟶ π') // ∀ i, KosBC.Comm (b i) (b i) (f.1 i) (f.2 i)}) φ ok (.inl rfl) (B := blk _ V) le tw b (·.1.1) (·.1.2) (·.2)
  delta stageOp; delta stages
  generalize 𝔫.blkWild y (blk _ V) = F, 𝔫.sharp y = G, 𝔫.blkWild (y.map (sqMap φ)) (blk _ V) = F', 𝔫.sharp (y.map (sqMap φ)) = G' at h ⊢
  obtain ⟨_, h⟩ := h
  refine h.mono fun i h => ?_
  obtain ⟨_, m, U, sq⟩ := h
  refine ⟨m, U, fun T => ?_, fun f f' h => ?_⟩
  · have := sq (.inl (T i)); rw [Sum.elim_inl, Sum.elim_inl] at this; exact this
  · have := sq (.inr ⟨(f, f'), h⟩); rw [Sum.elim_inr, Sum.elim_inr] at this; exact this

theorem exists_stage {y : Datum (n + 1) (StageRingProduct R) S} (ok : y.Ok) {V : An.Places p 𝔫.K} (le : V.set ⊆ ArtinAllFields.Cx.wild p _) {M : LocalModuleFamily (n + 1) R V} {M' : LocalModuleFamily (n + 1) R' V} (tw : IsTower V.set (ind M))
    (g : ∀ i, V.Good (M i)) (g' : ∀ i, V.Good (M' i)) (b : ∀ i u, LocalMonoidModule.LocalModuleBaseChange (φ i) (M i u) (M' i u)) :
    ∀ᶠ i in StageUltrafilter₃, ∃ m : PatchedBaseChange.SemilinearChainMap₂ (φ i) ((stages V y).obj (ind M) i) ((stages V (y.map (sqMap φ))).obj (ind M') i), (∀ n, PatchedBaseChange.Univ (m.f n)) ∧
      (∀ T, m.IsCommutingSemilinearSquare m (stageOp V y T _ i) (stageOp V _ (𝔫.push S φ T) _ i)) ∧ ∀ u, ∀ a ∈ IwahoriModuleEnd.ring (An.mon _ _),
        m.IsCommutingSemilinearSquare m ((stages V y).map (X := ind M) (Y := ind M) (fun i => one.map (V.hecke (M i) u a)) i)
          ((stages V (y.map (sqMap φ))).map (X := ind M') (Y := ind M') (fun i => one.map (V.hecke (M' i) u a)) i) := by
  choose η bc t using fun i => V.exists_baseChange_piTensorProduct (b i)
  choose w bw _ hk using fun i => (g i).exists_baseChange_induction_hecke (g' i) (b i) (bc i) (t i)
  choose c e using fun i => KosBC.single (w i) (bw i)
  exact (stages_baseChange (π' := ind M') φ ok le tw c).mono fun _ => .imp fun m h => ⟨h.1, h.2.1, fun u a m => h.2.2 _ _ fun i => KosBC.comm_single (e i) (e i) (hk i u a m)⟩

theorem reduce {y : Datum (n + 1) (StageRingProduct R) S} (ok : y.Ok) {V : An.Places p 𝔫.K} (le : V.set ⊆ ArtinAllFields.Cx.wild p _) {M : LocalModuleFamily (n + 1) R V} {M' : LocalModuleFamily (n + 1) R' V} (tw : IsTower V.set (ind M))
    (g : ∀ i, V.Good (M i)) (g' : ∀ i, V.Good (M' i)) (b : ∀ i u, LocalMonoidModule.LocalModuleBaseChange (φ i) (M i u) (M' i u)) (su : ∀ i, Function.Surjective (φ i)) {r} {G : Fin r → StageRingProduct R}
    (ker : ∀ i, RingHom.ker (φ i) = .span (.range (G · i))) {A' : Type} [CommRing A'] {f : A →+* A'} {x x'} (ae : FactorsThroughGerm x') (hx : f.comp x = x'.comp (sqMap φ)) {d} (v)
    (L : DualCohomology₂ ((cx V y x).obj (ind M)) d) : ∃ (w : ((cx V (y.map (sqMap φ)) x').obj (ind M')).homology d) (ℓ : _ →ₗ[A'] A'),
      (∀ (T : 𝔫.Ops _ S R) (T' : 𝔫.Ops _ S R'), (∀ᶠ i in StageUltrafilter₃, ((T i).push (φ i) _ - T' i).Null) →
        f (DualCohomology₂.ev v (DualCohomology₂.map ((op V y x T).app (ind M)) L)) = ℓ (hmap ((op V (y.map (sqMap φ)) x' T').app (ind M')) d w)) ∧
      ∀ u, ∀ a ∈ IwahoriModuleEnd.ring (An.mon _ _), ∀ (m : ℕ) (b : A), (m : A) • onCo y x M (fun i => V.hecke (M i) u a) L = b • L →
        ∀ h, m * ℓ (onInd (y.map (sqMap φ)) x' M' d (fun i => V.hecke (M' i) u a) h) = f b * ℓ h := by
  obtain ⟨m, h⟩ := Filter.skolem.1 (exists_stage φ ok le tw g g' b)
  obtain ⟨μ, red, sq⟩ := exists_red (f := f) (x := x) su ker ae (RingHom.congr_fun hx) m (h.mono fun _ h => h.1)
  let P (Y : ArtinAllFields.OperatorCalculus.Cx A) (o : 𝔫.Ops (n + 1) S R → (Y ⟶ Y)) (t : (ind M ⟶ ind M) → (Y ⟶ Y)) (Y' : ArtinAllFields.OperatorCalculus.Cx A') (o' : 𝔫.Ops (n + 1) S R' → (Y' ⟶ Y')) (t' : (ind M' ⟶ ind M') → (Y' ⟶ Y')) :=
    ∃ μ : PatchedBaseChange.SemilinearChainMap₂ f Y Y', IsRed μ ∧ (∀ T, μ.IsCommutingSemilinearSquare μ (o T) (o' (𝔫.push S φ T))) ∧
      ∀ u, ∀ a ∈ IwahoriModuleEnd.ring (An.mon _ _), μ.IsCommutingSemilinearSquare μ (t fun i => one.map (V.hecke (M i) u a)) (t' fun i => one.map (V.hecke (M' i) u a))
  have k := (stages_iff V (y.map (sqMap φ)) x' (ind M') (P _ (fun T => (patchingFunctor x).map (stageOp V y T (ind M))) fun f => (patchingFunctor x).map ((stages V y).map f))).1
    ⟨μ, red, fun T => sq _ _ (h.mono fun _ h => h.2.1 T), fun u a m => sq _ _ (h.mono fun _ h => h.2.2 u a m)⟩
  obtain ⟨μ, red, s₁, s₂⟩ := (stages_iff V y x (ind M) fun Y o t =>
    P Y o t _ (fun T => (op V (y.map (sqMap φ)) x' T).app (ind M')) fun f => (cx V (y.map (sqMap φ)) x').map f).1 k
  obtain ⟨w, ℓ, k⟩ := red.coef v L
  refine ⟨w, ℓ, fun T T' e => (k _ _ (s₁ T)).1.trans ?_, fun u a m => by rw [onCo, onInd]; exact (k _ _ (s₂ u a m)).2⟩
  rw [homologyMap_eq_of_homotopy₂ (op_htpy (V := V) (y.map (sqMap φ)) ae (T := 𝔫.push S φ T) e (ind M')).1]

end ArtinAllFields.EF.An.Find
