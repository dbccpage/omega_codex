import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.ZetaFunction
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.S1
open ArtinSoluble ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev Iwasawa ArtinAllFields.CyclicPatchedModules IsLocalRing ArtinAllFields.EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n : ℕ} {j : Fin (n + 1)} (σ : Spot Th S j) {K : Type} [Field K] [PComplete p K] [PComplete p σ.B]

theorem isD_mapCoeff_of_unit_mul_zeta (hp : (p : K) = 0) (φ : σ.Λ →+* K) {i : Fin (n + 1)} (hi : j < i) {ν u : Iwasawa σ.B S.LevelClassGroup} (hu : IsUnit u)
    {I : Ideal σ.B} (hI : I ≤ RingHom.ker (φ.comp σ.π))
    (h : ν - u * ((σ.δ.pull (S.glob i.castSucc / S.glob i.succ)).zp).taylor S.zeta ∈ I.map (algebraMap σ.B _) ⊔ tors σ.B S.LevelClassGroup) :
    IsFibreTaylorCondition S (mapCoeff S.LevelClassGroup (φ.comp σ.π) ν) := by
  refine isFibreTaylorCondition_mapCoeff_of_congr hp _ hI hu h ?_
  set x := (σ.δ.pull (S.glob i.castSucc / S.glob i.succ)).zp with hx
  rw [show mapCoeff S.LevelClassGroup (φ.comp σ.π) (x.taylor S.zeta) = (x.map (φ.comp σ.π)).taylor S.zeta from
    (RingHom.congr_fun (Pt.taylor_map x (φ.comp σ.π)) S.zeta).symm]
  have ker : ∀ z ∈ ({S.zeta, S.zeta'} : Set S.Λ), φ (σ.π (x z)) = 0 := fun z hz => by
    have m : x z ∈ RingHom.ker σ.π := by
      rw [σ.ker]
      exact Ideal.mem_sup_right (Ideal.mem_iSup_of_mem i (Ideal.mem_iSup_of_mem hi (Ideal.mem_map_of_mem x (Ideal.subset_span hz))))
    rw [RingHom.mem_ker.1 m, map_zero]
  have lk : S.IsLink (S.ratios σ.δ.centre i.castSucc i.succ) :=
    σ.sp1.link i.castSucc i.succ (by simp) fun e => hi.ne' (Fin.succ_inj.1 e)
  have := RingHom.ker_isPrime (x.map (φ.comp σ.π))
  refine isFibreTaylorCondition_taylor_zeta hp (lk.of_le (𝔮 := RingHom.ker (x.map (φ.comp σ.π))) (fun z hz => ?_) ?_ ?_ ?_) _ rfl
  · refine Fld.Lev.Sd.mem_ratios.2 (fun hu : IsUnit (x z) => ?_)
    exact (hu.map (φ.comp σ.π)).ne_zero hz
  · exact (map_natCast _ p).trans hp
  · exact ker _ (Set.mem_insert _ _)
  · exact ker _ (Set.mem_insert_of_mem _ rfl)

end ArtinAllFields.CyclicPatchedModules.S1
