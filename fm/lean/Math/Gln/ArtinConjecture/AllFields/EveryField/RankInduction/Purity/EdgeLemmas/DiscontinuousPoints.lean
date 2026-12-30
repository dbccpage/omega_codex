import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.HeckePolynomials
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.DeterminantCharacter
noncomputable section
open scoped Classical ArtinAllFields.EF.RankInduction₂.Fr
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
open CategoryTheory IsLocalRing Gal Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W W₀ R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝒪 : OrdTh D.E W₀} {𝔶 𝔰 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)}

theorem det_other (dp : S.IsDeep) (large : S.Large) [IsLocalRing R] {g : C.𝕋₃ (OO W) D.K →+* R} (ker : ends₃ (OO W) C S ≤ RingHom.ker g) {f : OO ν.Λ →+* R}
    (ov : ∀ a, f (ν.oo a) = g (C.in₀ _ _ ((𝔱.fr n S).ι a))) (disc : IsUnit (p * f (Sh.lim _ ν.y.st.disc))) {L : Type} [Field L] (k : R →+* L) [IsLocalHom k]
    (sp : ν.Splits C (k.comp f) (k.comp g)) {a} (m : a ∈ S.U) : ∏ i : Fin (C.k' + 1), f (ultraLimitHom _ fun _ => (ν.y.δ (sh C.c' i) a).1) = 1 := by
  obtain ⟨j, e, l, hj⟩ := DeterminantCharacter.frame_disc (𝔱.fr C.k' S)
  obtain ⟨τ, _, c, Ω, co, det, one⟩ := DeterminantCharacter.exists_univ dp j (fun i => e.toMonoidHom.comp ((Units.coeHom _).comp ((𝔱.fr C.k' S).y.δ i)))
    (fun i a u => (𝔱.fr C.k' S).small.δ i a (l.1 _ (by rw [e.map_sub, e.map_one]; exact u)))
    (fun v a i => (congrArg (· - _ ∈ _) (hj _)).mpr ((𝔱.fr C.k' S).δ v a i)) (g.comp (C.in₂ _ _).toRingHom)
    fun r m => ker (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ m))))
  replace ov (a) : f.comp (Fr.const _) (algebraMap (𝔱.fr n S).Λ ν.Λ a) = g (C.in₀ _ _ ((𝔱.fr n S).ι (Fr.const _ a))) := by rw [← ov, ν.oo_const_eq_const_algebraMap]; rfl
  rw [show ν.y.st.disc = algebraMap _ _ ν.y.disc by simp only [Sh.Datum.disc, Sh.disc, map_prod, map_sub]; rfl, NumberedRoots.lim_const] at disc
  obtain ⟨χ, sm, hχ⟩ : ∃ χ : S.H →* ν.Λ, (∀ a, χ a - 1 ∈ maximalIdeal _) ∧ ∀ a, χ a = ∏ i : Fin (C.k' + 1), (ν.y.δ (sh C.c' i) a).1 :=
    ⟨(Units.coeHom _).comp (∏ i : Fin (C.k' + 1), ν.y.δ (sh C.c' i)), LocusDeterminant.mem_small.1 (prod_mem fun i _ => LocusDeterminant.mem_small.2 (ν.small.δ _)), by simp⟩
  replace hχ (a) := (congrArg (f.comp (Fr.const _)) (hχ a)).trans (map_prod _ _ _)
  have det' := DeterminantCharacter.det_split (C := C) (P := (uT (OO W) D.K n).map (C.in₀ _ _).toRingHom) (P₁ := (uT (OO W) D.K _).map (C.in₁ _ _).toRingHom)
    (P₂ := (uT (OO W) D.K _).map (C.in₂ _ _).toRingHom) (fun r h => ker (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span h)))) k ν.nb
    (f := f.comp (Fr.const _)) (isUnit_of_mul_isUnit_right disc) (fun v a i => by
      rw [ν.δ_wild (NumberedRoots.wildProjection_loc v _), ov]
      exact (RingHom.sub_mem_ker_iff (g.comp (C.in₀ _ _).toRingHom)).1 (ker (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ((𝔱.fr n S).δ v a i)))))
    (fun v i => by rw [ν.η_eq, ov]; exact congrArg (fun x => g (C.in₀ _ _ x)) ((𝔱.fr n S).η v i))
    (fun v i => by rw [ν.same.s, Summands₂.Q_map, ← NumberedRoots.map_auxCoefficient]; exact (ov _).trans (congrArg (fun x => g (C.in₀ _ _ x)) ((𝔱.fr n S).s v i)))
    (fun v => by rw [Summands₂.Q_map, Polynomial.map_map, Polynomial.map_map]; exact sp v) (χ := (f.comp (Fr.const _)).toMonoidHom.comp χ) hχ
  obtain ⟨j, e, l, hj⟩ := DeterminantCharacter.frame_disc (𝔱.fr n S)
  exact ((hχ a).symm.trans (DeterminantCharacter.global_of_finite dp g ((C.in₂ _ _).comp c) ((C.in₀ _ _).comp j) e l (f.comp (Fr.const _))
    (fun a => by rw [ov, ← hj]; rfl) co sm det det' a)).trans (one a m)

theorem exists_poly (dp : S.IsDeep) {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {R' : Type} [CommRing R'] {g : 𝕋 (OO W) D.K n →+* R} {g' : 𝕋 (OO W) D.K n →+* R'} {val val'}
    (h : 𝔣.Has (𝔣.ord 𝔫) g val) (h' : 𝔣.Has (𝔣.ord 𝔫) g' val') (k : rel₀ _ n S ≤ RingHom.ker g) (k' : rel₀ _ n S ≤ RingHom.ker g') (r) :
    ∃ x ∈ ThetaCoefficients.graph 𝔣 𝔫, g x.2 = g r ∧ g' x.2 = g' r := by
  obtain ⟨_, c, N, fg, m⟩ := DeterminantCharacter.fg_has dp h
  obtain ⟨_, c', N', fg', m'⟩ := DeterminantCharacter.fg_has dp h'
  obtain ⟨x, hx, e⟩ := DeterminantCharacter.poly_of_fg (𝔫 := 𝔫) (g := g.prod g') (fun x => Prod.ext (c x) (c' x)) (fg.prod fg') (fun x h => ⟨m x h, m' x h⟩) (fun x h => Prod.ext (k h) (k' h)) r
  exact ⟨x, hx, Prod.ext_iff.1 e⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
