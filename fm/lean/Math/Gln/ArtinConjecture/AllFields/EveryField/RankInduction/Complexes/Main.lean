import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.InductionComplexes
open CategoryTheory IsLocalRing Gal CochainComplex
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [CommRing R] {D : Setting p} {n b : ℕ} {S : D.K.Lev}

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.ordWild Tri

theorem tri_frame {𝔣 : Frame W n S} {g : 𝕋 (OO W) D.K n →+* R} {𝔫} {A B C : 𝔣.Tower 𝔫}
    (h : Tri (ops (g.comp 𝔣.x) 𝔣.y.st id A) (ops (g.comp 𝔣.x) 𝔣.y.st id B) (ops (g.comp 𝔣.x) 𝔣.y.st id C)) : Tri (𝔣.op A g) (𝔣.op B g) (𝔣.op C g) := by
  delta Frame.op Frame.cx; delta ops id at h; exact h

variable [Algebra ℤ_[p] W] (𝔱 : ComplexChoices W D) (dp : S.IsDeep) (hb : b + D.N ≤ n + 1)
include dp hb

theorem triangle_ord_crit_comp [IsScal p (OO W)] (g : 𝕋 (OO W) D.K n →+* R) (un : IsUnit (p : R)) (k : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker g)
    (w : g (uT _ _ n).w = 0) : Tri ((𝔱.fr n S).op ((𝔱.fr n S).ord 𝔱.𝔫) g) ((𝔱.fr n S).op (𝔱.crit n b S) g) ((𝔱.fr n S).op (𝔱.comp n b S) g) := by
  apply tri_frame
  cases subsingleton_or_nontrivial R; exact tri_zero
  have ok := frame_datum_valid_of_isDeep (𝔱.fr n S) dp
  obtain ⟨R', _, st, φ, x, ae, e, ker⟩ := exists_quot (𝔱.fr n S).Λ (frame_ae (𝔱.fr n S) g) ok.ring
  have w0 := ker _ _ (w_zero (𝔱.fr n S) w)
  have h := tri_gen 𝔱 dp hb ok un φ ae e (fun i u => (algebraMap W _).comp (𝔱.j u)) (fun i => algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w))
    fun i => (w0 i.1).trans (by simp)
  replace h := h (fun i u a γ m => ker _ _ (weights 𝔱 hb (𝔱.fr n S) k u a γ m) i.1) fun i u a => 𝔱.roots n b S i u (a - 1)
  replace h := @h fun _ _ _ => rfl
  replace h := h (fin_crit 𝔱 dp hb) (fin_comp 𝔱 dp hb)
  replace h := h (onBlock_eq 𝔱 hb _) (onBlock_eq 𝔱 hb _)
  delta Frame.ord; exact h

end ArtinAllFields.EF.RankInduction₂.InductionComplexes
