import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.GoodPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.Unit
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.GoodDerivative
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.Factorization
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.ArtinSection
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.Fubini
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Reflection.Main
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.S1
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O K : Type} [CommRing O] [IsCoef p O] [Field K] {Pa : Patched E O} {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)}
open EisensteinContinuation₃
local instance (σ : Spot Th S j) : PComplete p σ.B := (Sh.spot_near σ).pComplete
variable (H : IsReal Pa Th) {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
include H

theorem vals (e) {z} {y : (ℕ → S.𝔸 O (n + 2)) →+* σ.B} (hy : base y = σ.δ) (ul : IsUltra σ.δ.centre y)
    (w : Pa.IsSeedWord (.id _) (σ.δ.pull (head S (j + 1) _)).centre z) : Vals (Pa := Pa) σ z e y := by
  have sh : Th.sheet (σ.δ.pull (head S (j + 1) _)) ≤ RingHom.ker σ.π := fun r hr => σ.ker ▸ Ideal.mem_sup_left (Ideal.mem_sup_left hr)
  refine ⟨?_, fun i lt => ?_⟩
  · obtain ⟨μ, u, m, h, -⟩ := Reflection₂.exists_measure_specialPoint H hy ul w e
    exact ⟨μ, u, u.isUnit, h, SetLike.le_def.1 (sup_le_sup_right (Ideal.map_mono (sup_le_sup_right sh _)) _) m⟩
  have ulh := isUltra_comap ul (push O (head S (j + 1) (n + 2))).toRingHom
  have u : MovedPoints.IsUltraMove Pa z (head S (j + 1) (n + 2)) y := ⟨H.imports, σ.large, _, w, ulh⟩
  have le : MovedPoints.lowestRankIdeal Pa z (head S (j + 1) _) e y ≤ RingHom.ker σ.π := by
    rw [lowestRankIdeal_eq_hat H.imports σ.large e w (δ := head S (j + 1) _) ulh (by rw [hy])]
    exact (hat_le_sheet H.imports H.gives H.partI σ.large e w (δ := head S (j + 1) _) ulh (by rw [hy]) (hy ▸ Sh.near_low σ.eis_le σ.sp1)).trans (hy ▸ sh)
  obtain ⟨μ, hμ⟩ := MovedPoints.IsUltraMove.exists_measure_of_isUltraMove (δ := .id _) u e i.succ
  let t := Pa.tail (head S i.1 (n + 2)) (le_refl S) (j + 1)
  have split : Pa.tail ((ContinuousMonoidHom.id _).comp (head S (i.1 + 1) (n + 2))) (le_refl S) (j + 1) = t * shift (S.glob i.castSucc) (Pa.katz S) := by
    rw [PolarWords.tail_succ Pa _ _ (show j.1 + 1 ≤ i.1 from lt), PolarWords.comp_lower, MovedPoints.trunc_eq, MovedPoints.head_head (Nat.le_succ _), MovedPoints.head_glob (by omega)]; rfl
  choose m hm using fun f => u.exists_val e (conv t (divBy O (S.glob i.succ) f))
  obtain ⟨M, hM⟩ := exists_measure (S := S) (MovedPoints.lowestRankIdeal Pa z (head S (j + 1) _) e y) m fun f f' h h' => (MovedPoints.low_sub (hm _)).1 (by
    have := u.lin 1 ((isLetter_divBy _ h).conv t) ((isLetter_divBy _ h').conv t) (hm f) (hm f')
    rwa [map_one, one_mul, ← MovedPoints.conv_lin _ _ (isLetter_divBy _ h) (isLetter_divBy _ h'), ← MovedPoints.divBy_add] at this)
  replace hM (f hf) := (MovedPoints.low_sub (hm f)).2 (hM f hf)
  have un := isUnit_factor_at_special_point H.imports σ hy ul w u (ne_top_of_le_ne_top (RingHom.ker_ne_top _) le) lt (hM 1 isFn_one)
  rw [int_one] at un
  have k := Ideal.map_mono le (fubini u t (χ := S.glob i.castSucc) (μ := μ) hM (by rw [← split]; exact hμ))
  obtain ⟨v, hv⟩ := (H.imports.katz_zeta σ.large.1).symm
  generalize S.glob i.castSucc / S.glob i.succ = χ at k ⊢
  have zp : (σ.δ.pull χ).taylor (mapCoeff _ (padicIntHom p O) S.zeta) = (σ.δ.pull χ).zp.taylor S.zeta :=
    (RingHom.congr_fun (Pt.taylor_map ((Pt.univ O _).pull χ) σ.δ) _).trans ((congrArg (mapCoeff _ σ.δ) (PolarWords.shift_mapCoeff_padicIntHom_eq_taylor (χ := χ) S.zeta)).trans
      (RingHom.congr_fun (Pt.taylor_map ((Pt.univ O _).pull χ).zp σ.δ) _).symm)
  rw [hy, ← hv, RingHom.map_mul, zp, mul_rotate] at k
  exact ⟨μ, _, (v.isUnit.map _).mul (.of_map (aug σ.B S.LevelClassGroup) _ un), hμ, Ideal.mem_sup_left k⟩

theorem exists_at (hc : ∀ g, S.art (c g) = g) [𝔤.IsPrime] [PComplete p 𝔤.ResidueField]
    (d : IsFibreTaylorCondition S (mapCoeff _ ((algebraMap σ.Λ 𝔤.ResidueField).comp σ.π) (specialPointMeasure σ))) : Nonempty (At Pa σ 𝔤 c) := by
  have hp : (p : σ.Λ) ∈ 𝔤 := by
    rw [← Ideal.algebraMap_residueField_eq_zero, map_natCast, ← Ideal.mem_bot, ← maximalIdeal_eq_bot]
    exact PComplete.mem_maximalIdeal p _
  obtain ⟨y, hy, ul⟩ := exists_moved σ
  obtain ⟨R, _, _, _, _, f, st, cen⟩ := exists_stalk_at σ 𝔤
  obtain ⟨z, hz, th⟩ := exists_word_through H.imports σ.large hc σ.katz.seed
  exact ⟨{ y, z, R, f, base_eq := hy, ultra := ul, word := hz, sec := hc, through := th, stalk := st, centre := cen,
           good := fun e => point_good H σ e hy ul hz f 𝔤 hp d cen (vals H e hy ul hz) }⟩

theorem of_good [𝔤.IsPrime] (h : σ.eis.Good 𝔤) : (p : σ.Λ) ∈ 𝔤 ∧
    ∃ _ : PComplete p 𝔤.ResidueField, IsFibreTaylorCondition S (mapCoeff _ ((algebraMap σ.Λ 𝔤.ResidueField).comp σ.π) (specialPointMeasure σ)) := by
  have hp : (p : σ.Λ) ∈ 𝔤 := by rw [show (p : σ.Λ) = σ.eis.p from congrArg Nat.cast σ.p_eq.symm]; exact h.le (Ideal.subset_span (Set.mem_insert _ _))
  have : PComplete p 𝔤.ResidueField := .of_isNilpotent ⟨1, by
    rw [pow_one, ← map_natCast (algebraMap σ.Λ 𝔤.ResidueField), Ideal.algebraMap_residueField_eq_zero]; exact hp⟩
  exact ⟨hp, this, isFibreTaylorCondition_of_good σ (H.partI.hypU σ.large) (algebraMap σ.Λ 𝔤.ResidueField) (by rwa [Ideal.ker_algebraMap_residueField])⟩

theorem isGoodPt (a : At Pa σ 𝔤 c) (e) {R : Type} [CommRing R] [IsLocalRing R] (g : σ.B →+* R) {𝔥} (h : σ.eis.Good 𝔥)
    (cen : (maximalIdeal R).comap g = 𝔥.comap σ.π) : Pa.IsGoodPt a.z e (.id _) (g.comp a.y) := by
  have := h.prime
  obtain ⟨hp, _, d⟩ := of_good H h
  exact point_good H σ e a.base_eq a.ultra a.word g 𝔥 hp d cen (vals H e a.base_eq a.ultra a.word)

end ArtinAllFields.CyclicPatchedModules.S1
