import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.StandardPlaces
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.ComplexProperties
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory HomologicalComplex Sh
open Pat (OO)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} {S : D.K.Lev} {W A Λ : Type} [CommRing W] [EF.IsScal p W] [CommRing A] [CommRing Λ] [Algebra ℤ_[p] Λ]

attribute [local irreducible] Sh.Num.cx Sh.Num.op Sh.Num.sharp

theorem Weak.eqv {ι : Type*} {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {𝒵} {θ : ι → A} {a : ι → (Y ⟶ Y)} {b : ι → (Y' ⟶ Y')} (h : Weak 𝒵 θ a) : RankInduction₂.InductionComplexes.Eqv a b → Weak 𝒵 θ b := fun ⟨e, k, _⟩ => h.map e k

theorem Weak.isog {𝒞 ι : Type*} [Category 𝒞] (F G : 𝒞 ⥤ 𝒞) (H : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx A) (o : ι → (H ⟶ H)) {α β V : 𝒞} (q : α ⟶ β) (he : IsHomotopyEquivalence ((F ⋙ G ⋙ H).map q)) (e : V ≅ F.obj β) {𝒵 θ}
    (h : Weak 𝒵 θ fun a => (o a).app (G.obj V)) : Weak 𝒵 θ fun a => (o a).app (G.obj (F.obj α)) :=
  (h.eqv (.iso (H.mapIso (G.mapIso e)) fun a => ((o a).naturality _).symm)).eqv (RankInduction₂.InductionComplexes.Eqv.of he fun a => ((o a).naturality _).symm).symm

open RankInduction₂.InductionComplexes _root_.ArtinAllFields.Cx in
theorem eqv_blk {N : ℕ} {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {x : StageRingProduct R →+* A} {y : Datum N (StageRingProduct R) S} {ι : Type*} (T : ι → 𝔫.Ops N S R) (ok : y.Ok)
    (u : IsUnit (p : A)) (ae : FactorsThroughGerm x) (B : Sh.Blk N N 𝔫.K) (le : B.V ⊆ wild p _) (hi : ∀ v k, B.idx v k = k) {α : Sh.Tower N 𝔫.K R} (t : IsTower B.V α) (c : ℕ)
    (q : ∀ i, ∃ q : α i ⟶ one.obj (ps 𝔫.X B.V (𝔫.stageCharacter₂ y i)), IsIsogenyQuasiIsoUpToScalar ((p : R i.1) ^ c) q) {𝒵 θ} (h : Weak 𝒵 θ (ops x y T (𝔫.ordWild y))) : Weak 𝒵 θ (ops x y T ((𝔫.blkWild y B).obj α)) := by
  choose q hq using q
  have fin := (𝔫.isLev S 0).finite.subset (𝔫.isLev S 0).wild
  have sm {Q} (l : Q ⊆ wild p 𝔫.K) (i k) : IsLocallyConstant (𝔫.stageCharacter₂ y i k ∘ part Q) := by
    simpa only [Function.comp_def, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (l.trans (𝔫.isLev S i.2).wild)] using
      ((𝔫.isChar ok i).smooth k).comp_continuous (Lc.continuous_part (T := Q))
  obtain ⟨k, -, i⟩ := 𝔫.blockComplex_isogeny ok ae (.inl rfl) le t (RankInduction₂.InductionComplexes.isTower_one fun i => isMod_ps 𝔫.X (fin.subset le) (ok.ring _).nil (sm le i)) (f := q) (u := p ^ c) (.of_forall hq)
  refine Weak.isog (𝔫.blkWild y B) (𝔫.sharp y) (𝔫.cx S x ⊥) (fun a => 𝔫.op x ⊥ (T a)) _ (i.isHomotopyEquivalence_of_isog_of_isUnit (by rw [map_pow, map_natCast]; exact (u.pow _).pow _)) (V := 𝔫.ordWild y) (Pi.isoMk fun i => ?_) h
  exact ((singleMapHomologicalComplex (par 𝔫.X (wild p _) (𝔫.stageCharacter₂ y i) B) (.up ℤ) 0).app _ ≪≫
    one.mapIso (par_ps 𝔫.X fin (ok.ring _).nil (sm subset_rfl i) le (δ' := 𝔫.stageCharacter₂ y i) fun v _ k _ => by rw [hi v]).choose).symm

attribute [local irreducible] Sh.Num.blkWild

theorem weak_change {N : ℕ} {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] [st : ∀ j, IsSt p (R' j)]
    {x : StageRingProduct R →+* A} {y : Datum N (StageRingProduct R) S} (ok : y.Ok) (un : IsUnit (p : A)) {φ} {x' : StageRingProduct R' →+* A} (ae : FactorsThroughGerm x') (e : x = x'.comp (sqMap φ)) (B : Sh.Blk N N 𝔫.K) (le : B.V ⊆ ArtinAllFields.Cx.wild p _)
    (hi : ∀ v k, B.idx v k = k) {π : Sh.Tower N 𝔫.K R} {α : Sh.Tower N 𝔫.K R'} (tw : IsTower B.V π) (sl : IsSlope p B.V 1 π) (t : IsTower B.V α) (b : ∀ i, ComplexBaseChangeData (φ i) (π i) (α i)) (c : ℕ)
    (q : ∀ i, ∃ q : α i ⟶ one.obj (ps 𝔫.X B.V (𝔫.stageCharacter₂ (y.map (sqMap φ)) i)), IsIsogenyQuasiIsoUpToScalar ((p : R' i.1) ^ c) q) {𝒵 θ} (h : HoldsW y x (fun _ => Weak 𝒵 θ) (𝔫.ordWild y)) :
    HoldsW y x (fun _ => Weak 𝒵 θ) ((𝔫.blkWild y B).obj π) :=
  ⟨(eqv_blk _ (RankInduction₂.InductionComplexes.datum_valid_map ok st φ) un ae B le hi t c q (Weak.eqv h.1 (RankInduction₂.InductionComplexes.eqv_change ok un ae e ⟨0, .ord⟩ (𝔫.nonempty_baseChange_ordWild φ ok)).symm)).eqv
    (RankInduction₂.InductionComplexes.eqv_change (V' := (𝔫.blkWild (y.map (sqMap φ)) B).obj α) ok un ae e ⟨0, .blk B π 0 le tw sl⟩ fun i => 𝔫.nonempty_baseChange_blkWild φ ok le tw i (b i))⟩

theorem nonempty_BC_test {V : An.Places p 𝔫.K} {B : Type} [CommRing B] {f : A →+* B} {M : ∀ u, LocalMonoidModule (n + 1) A (V.𝒦 u)} {M' : ∀ u, LocalMonoidModule (n + 1) B (V.𝒦 u)} (a : V.Good M) (b : V.Good M')
    (c : ∀ u, LocalMonoidModule.LocalModuleBaseChange f (M u) (M' u)) (r) : Nonempty (ComplexBaseChangeData f (V.test M 0 r) (V.test M' 0 fun u i => f (r u i))) := by
  have := a.exists_baseChange_comm_map 0 r a b b c c (fun _ => .id) (fun _ _ _ => rfl) (fun _ => .id) (fun _ _ _ => rfl) fun _ _ => rfl
  exact this.nonempty

attribute [local irreducible] An.Places.test

set_option maxHeartbeats 400000 in
theorem weak_alg [IsLocalRing Λ] [IsNoetherianRing Λ] [Nontrivial A] {y : Datum (n + 1) Λ S} (ok : y.st.Ok) {x : StageRingProduct (TruncatedStageRing Λ) →+* A} (ae : FactorsThroughGerm x) (un : IsUnit (p : A)) {U : Std 𝔫} {𝒱}
    (wt : U.HasUnramifiedWeights 𝒱 y (x.comp (algebraMap _ _))) (j : ∀ (i : StageIndex₂) u, NormalClosureIntegers (U.pr u).K →+* TruncatedStageRing Λ i.1) {𝒵 θ} (h : HoldsW y.st x (fun _ => Weak 𝒵 θ) (𝔫.ordWild y.st)) :
    Holds U.V y.st x (fun _ => Weak 𝒵 θ) (test (V := U.V) (fun i => U.V.alg 𝒱 (U.k 𝒱) (j i)) (U.permutedOrdinaryRoots 𝒱 y 1)) := by
  obtain ⟨R, _, st, φ, x', ae', e, k⟩ := RankInduction₂.InductionComplexes.exists_quot (p := p) Λ ae ok.ring
  let _ (j) := ((φ j).comp (algebraMap ℤ_[p] _)).toAlgebra
  have nil (j) := (ok.ring j).nil
  obtain ⟨c, o⟩ := U.V.ordinary 𝒱 (U.k 𝒱) 𝔫.X
  refine (weak_change ok un ae' e (blk (n + 1) U.V) U.set_le (fun _ _ => Fin.ext (zero_add _)) ((U.V.isTest_alg 𝒱 (U.k 𝒱) 0 nil j fun i => (U.permutedOrdinaryRoots 𝒱 y 1 · · i)).isTower 𝔫)
    (U.V.isSlope_alg _ _ _ nil _ _) ((U.V.isTest_alg 𝒱 (U.k 𝒱) 0 (fun j => (st j).nil) (fun i u => (φ i.1).comp (j i u)) fun i u a => φ i.1 (U.permutedOrdinaryRoots 𝒱 y 1 u a i)).isTower 𝔫)
    (fun i => ?_) c (fun i => ?_) h).holds
  · have a := U.V.good_alg 𝒱 (U.k 𝒱) (j i) (nil _)
    have b := U.V.good_alg 𝒱 (U.k 𝒱) (fun u => (φ i.1).comp (j i u)) (st _).nil
    exact (nonempty_BC_test a b (fun u => LocalMonoidModule.baseChangeRows 𝒱 (U.k 𝒱 u) (j i u) (φ i.1)) _).some
  have r : (fun u a => φ i.1 (U.permutedOrdinaryRoots 𝒱 y 1 u a i)) = U.V.ordRoots 𝒱 (U.units 𝒱 y ((φ i.1).comp (algebraMap _ _))) := by
    funext u a; rw [Std.permutedOrdinaryRoots, An.Places.ordRoots, map_mul, map_pow, map_natCast]; rfl
  have := o (R i.1) (st _).nil (fun u => (φ i.1).comp (j i u)) _ _ (Std.HasUnramifiedWeights.isOrd (y := y) (f := (φ i.1).comp (algebraMap _ _))
    (fun u a γ b c => (k _ 1 ((wt u a γ b c).trans (by simp)) _).trans (by simp)) (fun _ => rfl) _ i.2)
  rwa [← r] at this

end ArtinAllFields.EF.An.Find
