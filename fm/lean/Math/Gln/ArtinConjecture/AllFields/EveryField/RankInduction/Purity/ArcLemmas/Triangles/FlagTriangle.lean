import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Triangles.BlockTriangle
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.QuotientComplexes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.InductionComplexes.BlockTriangle
open CategoryTheory IsLocalRing Gal CochainComplex
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [CommRing R] {D : Setting p} {n b : ℕ} {S : D.K.Lev} {ι : Type 1}
  [Algebra ℤ_[p] W] (𝔱 : ComplexChoices W D) (dp : S.IsDeep) (hb : b + D.N ≤ n + 1) {𝒜 : ℕ → Set (ArtinAllFields.Cx.Pos 𝔱.𝔫.K)}
  (su : ∀ m, 𝔱.𝔫.X.IsSupp (𝔱.𝔫.lev S m) (𝒜 m)) (inv : ∀ m, (block 𝔱 hb).Inv 𝔱.𝔫.X (𝒜 m))
seal Sh.Num.bcx Sh.Num.blockPatchedOperator Sh.Num.patchedFlagComplex Sh.Num.patchedOperatorEnd
include su

theorem tri_quot {A A' : ℕ → Type} [∀ j, CommRing (A j)] [∀ j, CommRing (A' j)] [∀ j, Algebra ℤ_[p] (A j)] [∀ j, Algebra ℤ_[p] (A' j)] [∀ j, Sh.IsSt p (A' j)]
    {N M} {y : Sh.Datum N (Sh.StageRingProduct A) S} (ok : y.Ok) {φ : ∀ i : StageIndex₂, A i.1 →+* A' i.1} (Q : Sh.PatchedBaseChange.QuotientComplexes.IsQuot φ) {x : Sh.StageRingProduct A' →+* R} (ae : Sh.FactorsThroughGerm x)
    {B : Sh.Blk N M 𝔱.𝔫.K} (le : B.V ⊆ ArtinAllFields.Cx.wild p _) {α β : Sh.Tower M 𝔱.𝔫.K A} {α' β'} (T : ι → 𝔱.𝔫.Ops N S A) (ta : Sh.IsTower B.V α) (tb : Sh.IsTower B.V β)
    (h : Three x 𝒜 (y.map (Sh.sqMap φ)) B (fun a => 𝔱.𝔫.push S φ (T a)) α' β') (a : ∀ i, Nonempty (Sh.ComplexBaseChangeData (φ i) (α i) (α' i)))
    (b : ∀ i, Nonempty (Sh.ComplexBaseChangeData (φ i) (β i) (β' i))) : Three (x.comp (Sh.sqMap φ)) 𝒜 y B T α β :=
  ⟨h.1.congr (Same.ex (Q.exists_patchedFlagComplex_iso_quotient 𝔱.𝔫 ae ok su) T).symm (Same.ex (Q.bcx 𝔱.𝔫 ae ok su le ta fun i => (a i).some) T).symm
    (Same.ex (Q.bcx 𝔱.𝔫 ae ok su le tb fun i => (b i).some) T).symm⟩

include dp inv
theorem tri_gen {A A' : ℕ → Type} [∀ j, CommRing (A j)] [∀ j, CommRing (A' j)] [∀ j, Algebra ℤ_[p] (A j)] [st : ∀ j, Sh.IsSt p (A' j)]
    {y : Sh.Datum (n + 1) (Sh.StageRingProduct A) S} (ok : y.Ok) (T : ι → 𝔱.𝔫.Ops (n + 1) S A) (φ : ∀ j, A j →+* A' j) (Q : Sh.PatchedBaseChange.QuotientComplexes.IsQuot fun i : StageIndex₂ => φ i.1)
    {x} {x' : Sh.StageRingProduct A' →+* R} (ae : Sh.FactorsThroughGerm x')
    (e : x = x'.comp (Sh.sqMap (R := A) fun i => φ i.1)) (j : ∀ (i : StageIndex₂) u, An.NormalClosureIntegers (𝔱.V.𝒦 u) →+* A i.1) (w : Sh.StageRingProduct A) (w0 : ∀ i, φ i.1 (w i) = 0)
    (wt : ∀ (i : StageIndex₂) u (a : Fin D.N) (γ : Dec (𝔱.V.idx u).1.1), γ.1.1 ∈ (𝔱.V.idx u).1.1.place.I →
      φ i.1 ((y.at_ i).δ (sh b a) (S.loc (𝔱.V.idx u).1.1.place γ.1)) = φ i.1 (algebraMap ℤ_[p] _ (D.K.ε γ.1 ^ (cond (𝔱.V.s u) 1 (-1) * D.h a)).val))
    (r : ∀ i : StageIndex₂, 𝔱.V.ι → Fin D.N → A i.1) (hr : ∀ i u a, r i u a = 𝔱.V.ordRoots 𝔱.V.𝒱 (fun u a =>
      ((y.at_ i).δ (sh b a) (S.loc (𝔱.V.idx u).1.1.place (frob (𝔱.V.idx u).1.1)) ^ cond (𝔱.V.s u) (1 : ℤ) (-1))⁻¹ *
        Units.map (algebraMap ℤ_[p] _).toMonoidHom (D.K.ε (frob (𝔱.V.idx u).1.1) ^ D.h a)) u (a - 1)) {C C' : Sh.Tower D.N 𝔱.𝔫.K A}
    (hC : C = fun i => 𝔱.V.test (𝔱.V.crit 𝔱.V.𝒱 𝔱.V.k (j i) (w i)) 0 (r i))
    (hC' : C' = fun i => mappingCone (𝔱.V.toCrit 0 (r i) 𝔱.V.𝒱 𝔱.V.k (j i))) :
    Three x 𝒜 y (block 𝔱 hb) T C C' := by
  have nil (j) := (ok.ring j).nil
  obtain ⟨_, al⟩ : ∃ _ : ∀ j, Algebra ℤ_[p] (A' j), ∀ j z, φ j (algebraMap ℤ_[p] _ z) = algebraMap ℤ_[p] _ z :=
    ⟨fun j => ((φ j).comp (algebraMap ℤ_[p] _)).toAlgebra, fun _ _ => rfl⟩
  have ok' := datum_valid_map ok st fun i => φ i.1
  obtain ⟨c, hc⟩ := 𝔱.V.ordinary_perm 𝔱.V.𝒱 𝔱.V.k 𝔱.𝔫.X 𝔱.V.gap
  subst e hC hC'
  have tw (w) := (𝔱.V.isTest_crit 𝔱.V.𝒱 𝔱.V.k 0 nil j w r (two_lt D)).isTower 𝔱.𝔫
  refine tri_quot (B := block 𝔱 hb) 𝔱 su ok Q ae 𝔱.V.set_le T (tw w) (isTower_cone ((𝔱.V.isTest_alg _ _ _ nil j r).isTower _) (tw fun _ => 0) _)
    (tri_blk _ ok' ae su inv 𝔱.V.set_le (sh b) (fun _ a => Fin.ext (sh_val hb a))
    (fun i => 𝔱.V.toCrit 0 (fun u a => φ i.1 (r i u a)) 𝔱.V.𝒱 𝔱.V.k fun u => (φ i.1).comp (j i u))
    ((𝔱.V.isTest_alg _ _ _ (fun j => (st j).nil) _ _).isTower _) c fun i => ?_) (fun i => ?_) fun i => ?_
  · let δ (a : Fin D.N) := (y.at_ i).δ (sh b a)
    let ε := Units.map (algebraMap ℤ_[p] (A i.1)).toMonoidHom
    let ψ := Units.map (φ i.1).toMonoidHom
    let z (u a) := ψ ((δ a (S.loc (𝔱.V.idx u).1.1.place (frob (𝔱.V.idx u).1.1)) ^ cond (𝔱.V.s u) (1 : ℤ) (-1))⁻¹ * ε (D.K.ε (frob (𝔱.V.idx u).1.1) ^ D.h a))
    have hε (t : ℤ_[p]ˣ) : algebraMap ℤ_[p] (A' i.1) t = ψ (ε t) := (al ..).symm
    have hr : (fun u a => φ i.1 (r i u a)) = fun u => 𝔱.V.ordRoots 𝔱.V.𝒱 z⁻¹⁻¹ u ∘ Equiv.subRight (1 : Fin D.N) :=
      funext₂ fun u a => by rw [hr, An.Places.ordRoots, map_mul, map_pow, map_natCast, inv_inv]; rfl
    rw [hr]
    refine hc _ (st _).nil _ _ _ (𝔱.V.isOrd dp _ (fun a => ψ.comp (δ a)) (fun a => (ok'.small i).δ _) z⁻¹ (fun u a γ => ?_) i.2) _
    simp only [hε, ← Units.val_mul, Units.val_eq_one, Units.val_inj, MonoidHom.comp_apply]
    refine ⟨fun m => ?_, fun f => by simp only [f, z, Pi.inv_apply, map_mul, map_inv, map_zpow, mul_inv, inv_inv, zpow_neg]⟩
    rw [show ψ (δ a _) = ψ (ε _) from Units.ext (wt i u a γ m)]
    cases 𝔱.V.s u <;> simp
  · obtain ⟨B⟩ := 𝔱.V.nonempty_baseChange_critical_test 𝔱.V.𝒱 𝔱.V.k 0 (r i) (j i) (two_lt D) (nil _) (φ i.1) (w i)
    rw [w0] at B
    exact ⟨B⟩
  · obtain ⟨_, _, h⟩ := 𝔱.V.exists_baseChange_comm_toCrit 𝔱.V.𝒱 𝔱.V.k 0 (r i) (j i) (two_lt D) (nil _) (φ i.1)
    exact (An.KosBC.cone h).nonempty

end ArtinAllFields.EF.RankInduction₂.InductionComplexes.BlockTriangle
