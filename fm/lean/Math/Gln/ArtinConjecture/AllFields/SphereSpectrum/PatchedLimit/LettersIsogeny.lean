import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Tower
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.StageDefs
import Gln.ArtinConjecture.AllFields.Lifts.WordSequenceDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Layer
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitMap
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitDefs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.Lim
open ArtinSoluble Filter IsLocalRing
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
variable {p N n s : ℕ} [Fact p.Prime] {E : ImagQuad p} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]

theorem approx_lc {F : Fld E} {S : F.Lev} {Y : Type} {f : S.LevelClassGroup → Y} (lc : IsLocallyConstant f) (c : Y → StageIndex₂ → W) :
    ArtinAllFields.Pat.Approx (fun g => algebraMap (OO W) (Iwasawa (OO W) (S.Tor N)) (ultraLimitHom W (c (f g)))) fun a x => algebraMap W _ (c (f (ArtinAllFields.Pat.toCl S a x).out) a) := by
  obtain ⟨l, h⟩ := (locallyConstant_factors_through_pow lc).exists
  have e (g) : f (QuotientGroup.mk g : Qt S.LevelClassGroup l).out = f g := by
    obtain ⟨⟨_, x, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (pw _ l).toSubgroup g
    exact (congrArg f e).trans (h x g)
  simpa only [e, ArtinAllFields.Pat.lim_algebraMap] using ArtinAllFields.Pat.approx_step (W := W) (Γ := S.Tor N) (pw S.LevelClassGroup l) fun q a => algebraMap W _ (c (f q.out) a)

theorem prod_repeat {A ι : Type} [CommRing A] [CharP A p] (f : ι → A) (ts : List ι) (a b : ℕ) :
    ((List.replicate (p ^ a * b) ts).flatten.map (f · - 1)).prod = (ts.map (f · ^ p ^ a - 1)).prod ^ b := by
  rw [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate, List.prod_replicate, pow_mul]
  congr 1
  induction ts <;> simp [*, mul_pow, sub_pow_char_pow]

variable {L : ℕ → Fld E} {le : ∀ k, L k ≤ L 0} {S : (L 0).Lev}

theorem exists_pieces [CharP (ResidueField W) p] (Pr : GaloisLifts.Probes (OO W) le S N n s) (i : ℕ) :
    ∃ (Y : Type) (φ : S.LevelClassGroup → Y) (v : StageIndex₂ → Y → Fin s → ResidueField W × Qt (S.Tor N) i) (u : ∀ k, Fin s → Qt (S.Tor N) i → StageIndex₂ → (S.above (le k)).LevelClassGroup → W),
      (∀ k ≤ n, IsLocallyConstant (φ ∘ downCl le S n k)) ∧
      (∀ k x d, ArtinAllFields.Pat.Approx ({g | QuotientGroup.mk (layerTorusNorm le S _ n k (Pr.t k g x)) = d}.indicator fun g =>
        algebraMap (OO W) (Iwasawa (OO W) ((S.above (le k)).Tor N)) (Pr.lift (Pr.a k g x)))
          fun a z => algebraMap W _ (u k x d a (ArtinAllFields.Pat.toCl (S.above (le k)) a z).out)) ∧
      ∀ k ≤ n, ∀ᶠ a in StageUltrafilter₃, ∀ x d g, residue W (u k x d a g) ^ p ^ (n - k) =
        Finsupp.single (v a (φ (downCl le S n k g)) x).2 (v a (φ (downCl le S n k g)) x).1 d := by
  classical
  let _ := Pr.field
  have := Pr.finite
  obtain ⟨f, hf⟩ := Pr.hom
  have su : Function.Surjective (ultraLimitHom W) := fun z => by
    obtain ⟨a, e⟩ := (UltraRing.mk_surjective (A := UltraRing W)).comp UltraRing.mk_surjective.comp_left z
    exact ⟨fun i => a i.1 i.2, e⟩
  choose Λ hΛ using fun x => su (Pr.lift x)
  have lc (k) : IsLocallyConstant fun g => (Pr.a k g, fun x => (QuotientGroup.mk (layerTorusNorm le S _ n k (Pr.t k g x)) : Qt (S.Tor N) i)) :=
    (Pr.smooth k).prodMk ((IsLocallyConstant.iff_continuous _).2 (continuous_pi fun x =>
      QuotientGroup.continuous_mk.comp (((map_continuous _).comp ((continuous_apply x).comp (Pr.cont k))).pow _)))
  refine ⟨Fin s → Pr.𝔽 × Qt (S.Tor N) i, fun g x => ((Pr.φ g x).1, (Pr.φ g x).2), fun a y x => (residue W (Λ (y x).1 a), (y x).2),
    fun k x d a g => (if QuotientGroup.mk (layerTorusNorm le S _ n k (Pr.t k g x)) = d then Λ (Pr.a k g x) else 0) a, fun k l => ?_, fun k x d => ?_, fun k l => ?_⟩
  · simp only [Function.comp_def, Pr.down k l]; exact (lc k).comp fun y x => (y.1 x ^ p ^ (n - k), y.2 x)
  · convert approx_lc (N := N) (lc k) fun y => if y.2 x = d then Λ (y.1 x) else 0 using 2 with g
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
    split_ifs <;> simp only [hΛ, map_zero]
  have pow (x) : ultraLimitHom W (Λ (x ^ p ^ (n - k)) - Λ x ^ p ^ (n - k)) ∈ maximalIdeal _ ^ 1 := by
    simp only [pow_one, ← residue_eq_zero_iff, map_sub, map_pow, hΛ, hf, sub_self]
  filter_upwards [eventually_all.2 fun x => (ArtinAllFields.Pat.ultraLimitHom_mem_maximalIdeal_pow_iff W).1 (pow x)] with a h x d g
  simp only [Pr.down k l, Finsupp.single_apply]
  split_ifs
  · have := map_dvd (residue W) (h (Pr.a k g x))
    rwa [pow_one, map_natCast, CharP.cast_eq_zero, zero_dvd_iff, Pi.sub_apply, map_sub, sub_eq_zero, eq_comm] at this
  · exact zero_pow (NeZero.ne _)

end ArtinAllFields.SphereSpectrum.Lim
