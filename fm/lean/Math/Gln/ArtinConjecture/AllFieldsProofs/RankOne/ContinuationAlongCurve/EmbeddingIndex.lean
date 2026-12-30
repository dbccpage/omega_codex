import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

omit [Fact (7 ≤ p)] [B.Over F.G] in
theorem mem_cm {σ : Emb p u.K} {b : Bool} : σ ∈ cmType u.K b ↔ side σ = b := by simp [cmType]

omit [Fact (7 ≤ p)] in
theorem hsIdx_bij (es : Half u × Unit ≃ cmType u.K !t) : Function.Bijective (hsIdx (u := u) t es) := by
  constructor
  · intro a b hab
    unfold hsIdx at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (by simpa using congrArg Fin.val ((rig u t).injective (Subtype.ext hab)))
    · exfalso
      have h1 := mem_cm.1 (rig u t ⟨a, ha⟩).2
      have h2 := mem_cm.1 (es (⟨b - hu u, by have h := b.2; simp only [hu] at h hb ⊢; omega⟩, ())).2
      rw [hab] at h1; rw [h1] at h2; cases t <;> simp at h2
    · exfalso
      have h1 := mem_cm.1 (rig u t ⟨b, hb⟩).2
      have h2 := mem_cm.1 (es (⟨a - hu u, by have h := a.2; simp only [hu] at h ha ⊢; omega⟩, ())).2
      rw [hab] at h2; rw [h1] at h2; cases t <;> simp at h2
    · have := congrArg (fun q => (q.1 : ℕ)) (es.injective (Subtype.ext hab))
      simp only at this
      exact Fin.ext (by omega)
  · intro σ
    by_cases hs : side σ = t
    · refine ⟨⟨(rig u t).symm ⟨σ, mem_cm.2 hs⟩, by have h := ((rig u t).symm ⟨σ, mem_cm.2 hs⟩).2; simp only [hu] at h ⊢; omega⟩, ?_⟩
      unfold hsIdx
      rw [dif_pos (by exact ((rig u t).symm ⟨σ, mem_cm.2 hs⟩).2)]
      simp
    · have hs' : side σ = !t := by cases h : side σ <;> cases t <;> simp_all
      obtain ⟨q, hq⟩ := es.surjective ⟨σ, mem_cm.2 hs'⟩
      refine ⟨⟨hu u + q.1, by have h := q.1.2; simp only [hu] at h ⊢; omega⟩, ?_⟩
      unfold hsIdx
      rw [dif_neg (by simp)]
      rw [show σ = (es q : Emb p u.K) from by rw [hq]]
      congr 2
      ext
      simp

end ArtinAllFieldsProofs.RankOneLaplace
