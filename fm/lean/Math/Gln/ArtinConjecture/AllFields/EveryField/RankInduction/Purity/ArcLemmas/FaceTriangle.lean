import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Triangles.FlagTriangle
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Triangles.OrdinaryRoots
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Gal Filter Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)}

seal Sh.Num.bcx Sh.Num.blockPatchedOperator Sh.Num.patchedFlagComplex Sh.Num.patchedOperatorEnd InductionComplexes.Tri

theorem ArcTriangles.three [Nontrivial B] (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (C : Cut n) (dp : S.IsDeep) (hb : b + 2 * D.b ≤ C.k) (h : C.c + b + D.N ≤ n + 1) (𝔈) (f : OO ν.Λ →+* B)
    (wt : (𝔱.fr n S).weightIdeal₂ (blk D (C.c + b)) ≤ RingHom.ker (f.comp ν.oo)) (w : f (ν.oo (𝔱.fr n S).wInLimitRing) = 0) {ι : Type 1} (T : ι → _) :
    InductionComplexes.BlockTriangle.Three (f.comp (Sh.lim _)) (faces S 𝔱 C 𝔈) ν.y.st (block 𝔱 h) T (ν.test (C.c + b) .crit) (ν.test (C.c + b) .comp) := by
  have ok := ArcTriangles.ok ν dp
  obtain ⟨R', _, st, φ, x, Q, ae, e, ker⟩ := Sh.PatchedBaseChange.QuotientComplexes.exists_quot ν.Λ (x := f.comp (Sh.lim _))
    ((Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing ν.Λ)) (Sh.isLim_lim ν.Λ)).comp f) ok.ring
  replace ker {a c} (q : value ν f a = value ν f c) (j) : φ j (ν.st j (algebraMap _ _ a)) = φ j (ν.st j (algebraMap _ _ c)) := by
    rw [st_alg, st_alg]; exact ker _ _ ((value_eq ν f a).symm.trans (q.trans (value_eq ν f c))) j
  have k := InductionComplexes.BlockTriangle.tri_gen 𝔱 dp h (𝒜 := faces S 𝔱 C 𝔈) (fun m => 𝔱.𝔫.X.isSupp_allow (𝔱.𝔫.isLev S m)) (faces_inv C hb h 𝔈) ok T φ Q ae e
    (fun i u => (algebraMap W _).comp (𝔱.j u)) (fun i => algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w))
    fun i => by simpa only [AlgHom.commutes, map_zero] using ker (value_w ν w) i.1
  replace k := k (fun i u a γ m => by rw [← st_δ, ← st_padic ν dp]; exact ker (value_δ 𝔱 ν h wt u a γ m) i.1) fun i u a => ν.st _ (𝔱.roots n (C.c + b) S i u (a - 1))
  replace k := @k (fun i u a => st_roots ν dp _ i u (a - 1)) (ν.test (C.c + b) .crit) (ν.test (C.c + b) .comp) (NumberedSplittingAlgebra.test.eq_1 ..) (NumberedSplittingAlgebra.test.eq_2 _ _ _ nofun)
  exact k

theorem side_tri (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (C : Cut n) (dp : S.IsDeep) (hb : b + 2 * D.b ≤ C.k) (h : C.c + b + D.N ≤ n + 1) (𝔈) (f : OO ν.Λ →+* B)
    (wt : (𝔱.fr n S).weightIdeal₂ (blk D (C.c + b)) ≤ RingHom.ker (f.comp ν.oo)) (w : f (ν.oo (𝔱.fr n S).wInLimitRing) = 0) {γ : B →+* R} (Φ : ArtinAllFields.OperatorCalculus.Coeff γ) (u : IsUnit (p : R)) :
    InductionComplexes.Tri (fun T => Φ.cx.map ((ordinaryFaceComplex ν C 𝔈 f).op T)) (fun T => Φ.cx.map ((blockFaceComplex ν C h .crit 𝔈 f).op T)) fun T => Φ.cx.map ((blockFaceComplex ν C h .comp 𝔈 f).op T) := by
  cases subsingleton_or_nontrivial R; exact InductionComplexes.tri_zero
  have := γ.domain_nontrivial
  refine InductionComplexes.BlockTriangle.All.out ?_ Φ u
  have k := (ArcTriangles.three ν C dp hb h 𝔈 f wt w fun T : (𝔱.fr n S).Ops 𝔱.𝔫 => 𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) T).1
  exact k

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
