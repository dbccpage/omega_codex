import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Dimension.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.PolynomialHeckeRing
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open RankInduction₂
open scoped RankInduction₂.Fr
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev}
  {𝔶 : Ideal (𝒰 (OO W) D.K n)}

theorem LocusDimension.ι_w (𝔣 : RankInduction₂.Frame W n S) : 𝔣.ι (Pat.ultraLimitHom 𝔣.Λ fun _ => .X 𝔣.w) = Ser.X (OO W) (.par .w) := by rw [𝔣.ι_X, 𝔣.var_w]

theorem exists_flat (𝔣 : RankInduction₂.Frame W n S) : ∃ j : FrameRingQuotient 𝔣 →+* 𝕋 (OO W) D.K n ⧸ Ideal.span {(uT (OO W) D.K n).w},
    j.Flat ∧ ∀ a, j (toRw 𝔣 a) = Ideal.Quotient.mk _ (𝔣.ι a) := by
  refine LocusDimension.flat_quot (f := 𝔣.ι) ?_ (by rw [Ideal.map_span, Set.image_singleton, LocusDimension.ι_w]; rfl)
  obtain ⟨e, he⟩ := 𝔣.exists_equiv
  have jX := Ser.ev_X (O := OO W) fun k => Ser.X_mem (O := OO W) (𝔣.var k)
  generalize Ser.ev (OO W) (fun k => Ser.X (OO W) (𝔣.var k)) = j at he jX
  have inj : Function.Injective 𝔣.ι := (RingHom.injective_iff_ker_eq_bot _).2 (bot_unique ((Ideal.ker_le_comap _).trans 𝔣.inj.le))
  rw [show 𝔣.ι = j.toRingHom.comp e.toRingHom from RingHom.ext he] at inj ⊢
  refine .comp (.of_bijective e.bijective) (LocusDimension.flat_var (fun a b h => ?_) j jX)
  obtain ⟨s, hs⟩ := Ser.exists_equiv (O := OO W) (σ := Fin 𝔣.r)
  have : Ser.X (OO W) a = Ser.X (OO W) b := Function.Injective.of_comp_right (f := j) inj e.surjective (by rw [jX, jX, h])
  exact (MvPowerSeries.X_inj (R := OO W)).1 (by rw [← hs, this, hs])

theorem height_le (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ (𝔣 : RankInduction₂.Frame W n S) 𝔫, 𝔣.IsLine 𝔫 (RankInduction₂.hecke (Cond.locus {} 𝔶 S)) →
    (((RankInduction₂.hecke (Cond.locus {} 𝔶 S)).comap 𝔣.ι).map (toRw 𝔣)).height ≤ Sh.codim (n + 1) S := by
  filter_upwards [high_le (LocusDimension.far_wide y)] with S H 𝔣 _ _
  obtain ⟨B, _, _, _, _, _, g, e, h⟩ := H
  obtain ⟨r, a, b, c, d⟩ := Purity₃.PurityFamilies.exists_retract 𝔣
  rw [e]
  exact h.retract 𝔣.ι r a b c (fun c (o : Purity₃.PurityFamilies.IsNonHeckeCoordinate S c) => by simpa only [if_pos o] using d c)
    (fun c (o : ¬ Purity₃.PurityFamilies.IsNonHeckeCoordinate S c) => by simpa only [if_neg o, sub_zero] using d c) (LocusDimension.ι_w 𝔣)

end ArtinAllFields.EF.Sh.AutomorphicLocus
