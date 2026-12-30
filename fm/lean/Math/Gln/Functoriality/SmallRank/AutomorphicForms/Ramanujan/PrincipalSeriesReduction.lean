import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArchimedeanExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.UnitaryIsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.BaseChangeInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentSupports
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
theorem ExponentsOverExtension.principalSeriesReduction_of_tower (C : AutomorphicTensorProduct.Core) (H : TotallyRealFunctoriality.TemperednessDescent.Hy) (h90 : CMBaseChange.PrincipalSeriesOverTower) : PrincipalSeriesReduction := fun F _ tr π v u => by
  have I := C.gl
  have O := AutomorphicTensorProduct.own C
  have fin0 : {u | ¬ SphI {π} u}.Finite := sph_ev I {π}
  obtain ⟨Q, A₁, -, -, wb₁, -, uA₁, rk⟩ := TotallyRealFunctoriality.TemperednessDescent.lift_ex H tr π u fin0.toFinset fun u hu =>
    fin0.mem_toFinset.2 fun s => hu (s π (Multiset.mem_singleton_self π))
  obtain ⟨x, ex⟩ := AutomorphicTensorProduct.exists_placeUnder_eq Q.le v
  have fin : {u | ¬ SphI A₁ u}.Finite := sph_ev I A₁
  obtain ⟨k', _, _, h, A', bK, tow, uA, wb, hR⟩ := h90 Q.k Q.base A₁ (hull (insert x fin.toFinset)) uA₁
  obtain ⟨w, e⟩ := AutomorphicTensorProduct.exists_placeUnder_eq h x
  have mR : und h w ∈ hull (insert x fin.toFinset) := by
    rw [e]; exact mem_hull.2 (.inl (Finset.mem_insert_self _ _))
  have mR' : und h (cv w) ∈ hull (insert x fin.toFinset) := by rw [placeBelow_conjPlace]; exact cst_hull _ _ mR
  have pA : ∀ u, und h u ∈ hull (insert x fin.toFinset) → PS (isobaricSupport A' u) := fun u m c mc => by
    obtain ⟨z, rfl⟩ := (hR u m).2 c mc
    exact dim_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter z)
  have sA : ∀ u, Split u ∨ SphI A' u := fun u => by
    by_cases m : und h u ∈ hull (insert x fin.toFinset)
    · exact .inl (hR u m).1
    · refine .inr ((O.bct.2 Q.k Q.base.1 _ k' h A₁ A' u tow uA₁ uA wb).2.2.1 ?_)
      by_contra c
      exact m (mem_hull.2 (.inl (Finset.mem_insert_of_mem (fin.mem_toFinset.2 c))))
  have r1 : rank A₁ ≠ 0 := by rw [rk]; exact π.2.ne'
  have r2 : rank A' = rank A₁ := ((I.wops _ _ h A₁ A₁ A' A').2 wb).2.1
  refine ⟨k', inferInstance, inferInstance, Q.le.trans h, A', w, bK, uA, ?_, BaseChangeAndInduction.weakBaseChange_trans₃ wb₁ wb, ?_, sA, pA w mR, pA _ mR'⟩
  · rintro rfl
    exact r1 (by rw [← r2]; simp [rank])
  · rw [AutomorphicTensorProduct.placeUnder_trans Q.le h w, e, ex]
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace ExponentsOverExtension
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem restriction_irreducible_ne_zero {x y : Pt} {s : G} (o : WeilDeligneTheory.Ov x y s) (a : IrrF x) : restrictIndecomposable x y s a ≠ 0 := fun h => by
  have W := LocalCoefficients.wlf
  have := dim_restrictParameter W.weil o {(a, 0)}
  rw [restrictParameter₂, Multiset.singleton_bind, h] at this
  have p := (W.laws x).dim_pos a
  simp [SymmetricPowerDeduction.Loc.parameterDim] at this
  omega
theorem over_placeBelow {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (w : AutomorphicTensorProduct.Pl K) : AutomorphicRepresentationsGL.PlaceLiesOver₆ h (und h w) w :=
  (AutomorphicRepresentationsGL.finite_placeLiesOver h _).mem_toFinset.1 (TotallyRealFunctoriality.x2.placesOver_eq_toFinset₂ h _ ▸ AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
end ExponentsOverExtension
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction ExponentsOverExtension
theorem ExponentsOverExtension.upX0 (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (hx : TotallyRealFunctoriality.X2) : UpX :=
    fun F K _ _ h tF tK π A' w u uA' wb => by
  have uA : AutomorphicTensorProduct.Unit {π} := fun τ m => by rw [Multiset.mem_singleton.1 m]; exact u
  have e := (hx F K h tF tK {π} A' uA uA').1 wb
  have ow := over_placeBelow h w
  have P := TotallyRealFunctoriality.x2.par_res S T hs hr h {π} A' uA uA' e ow
  have Op := _root_.AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver ow
  have P' : LocalLanglandsCorrespondence.parI (ptV K w) A' = resP (ptV F (und h w)) (ptV K w) (WeilDeligneTheory.mv (ptV F (und h w)) (ptV K w))
      (π.f.par (ptV F (und h w))) :=
    P.trans (congrArg (resP _ _ _) (Multiset.singleton_bind _ _))
  constructor
  · intro σ hσ t ht
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ht
    obtain ⟨b, m, j, hj, rfl⟩ := TotallyRealFunctoriality.mem_sup (l := locOf _).1 hp
    have mb : b ∈ LocalLanglandsCorrespondence.parI (ptV K w) A' := Multiset.mem_bind.2 ⟨σ, hσ, m⟩
    rw [P'] at mb
    obtain ⟨a, ha, mb⟩ := Multiset.mem_bind.1 mb
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 mb
    obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 hc
    exact Multiset.mem_map.2 ⟨_, TotallyRealFunctoriality.mem_sup (l := locOf _).2 ⟨a, ha, j, hj, rfl⟩, rfl⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 ht
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero (restriction_irreducible_ne_zero Op a.1)
    have mb : (c, a.2) ∈ LocalLanglandsCorrespondence.parI (ptV K w) A' := by
      rw [P']
      exact Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map.2 ⟨c, hc, rfl⟩⟩
    obtain ⟨σ, hσ, m⟩ := Multiset.mem_bind.1 mb
    exact ⟨σ, hσ, Multiset.mem_map.2 ⟨_, m, rfl⟩⟩
end CyclicBaseChange
end
end
section
namespace CyclicBaseChange
theorem exponentDictionary_of_supercuspidal (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : ExponentDictionary := ExponentsOverExtension.exponentDictionary_of_inputs I S
theorem upX (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (hx : TotallyRealFunctoriality.X2) : UpX := ExponentsOverExtension.upX0 S T hs hr hx
theorem principalSeriesReduction_holds (C : AutomorphicTensorProduct.Core) (H : TotallyRealFunctoriality.TemperednessDescent.Hy) (h90 : CMBaseChange.PrincipalSeriesOverTower) : PrincipalSeriesReduction := ExponentsOverExtension.principalSeriesReduction_of_tower C H h90
end CyclicBaseChange
end
