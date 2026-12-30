import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.GrowthBounds.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.RankFactorization.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.KernelLemma.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem exists_endomorphism_killing_ker {R V W : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup V] [Module R V] [Module.Finite R V] [AddCommGroup W] [Module R W] [Module.IsTorsionFree R W]
    (F : V →ₗ[R] W) : ∃ E : V →ₗ[R] V, ∀ v, F (E v) = F v ∧ (F v = 0 → E v = 0) := by
  obtain ⟨g, hg⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  exact ⟨g ∘ₗ F.rangeRestrict, fun v => ⟨congrArg Subtype.val (LinearMap.congr_fun hg (F.rangeRestrict v)), fun e => by
    rw [LinearMap.comp_apply, show F.rangeRestrict v = 0 from Subtype.ext e, map_zero]⟩⟩
variable {p : ℕ} [Fact p.Prime]
theorem isometry_padicInt_coe_padicComplex : Isometry (zC p) := AddMonoidHomClass.isometry_of_norm _ fun _ => padicComplex_norm_algebraMap _
theorem exists_continuous_character_of_norm_sub_one_lt {I : Type} [Fintype I] [DecidableEq I] (d : I → ℂ_[p]) (h : ∀ i, ‖d i - 1‖ < 1) : ∃ g : (I → ℤ_[p]) → ℂ_[p], Continuous g ∧ g 0 = 1 ∧ (∀ a b, g (a + b) = g a * g b) ∧ ∀ i, g (Pi.single i 1) = d i := by
  let al : Algebra ℤ_[p] ℂ_[p] := (zC p).toAlgebra
  have : @IsBoundedSMul ℤ_[p] ℂ_[p] _ _ _ _ al.toSMul := .of_norm_smul_le fun a b => (norm_mul (zC p a) b).trans_le (by rw [isometry_padicInt_coe_padicComplex.norm_map_of_map_zero (map_zero _)])
  let k := fun i => PadicInt.addChar_of_value_at_one (p := p) (d i - 1) (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (h i))
  refine ⟨fun a => ∏ i, k i (a i), continuous_finsetProd _ fun i _ => (PadicInt.continuous_addChar_of_value_at_one _).comp (continuous_apply i), by simp,
    fun a b => by simp [AddChar.map_add_eq_mul, Finset.prod_mul_distrib], fun i => ?_⟩
  beta_reduce
  rw [Finset.prod_eq_single i (fun j _ o => by simp [o]) (by simp)]
  simp [k, PadicInt.addChar_of_value_at_one_def]
theorem exists_abelianization_coordinates {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (y : Y.IsSurfaceSystemOf O x) : ∃ n : Y.Q → Ix h → ℤ_[p], ContinuousOn n O ∧ n 1 = 0 ∧ (∀ u ∈ O, ∀ v ∈ O, n (u * v) = n u + n v) ∧
    (∀ i, n (x i) = Pi.single i 1) ∧ (∀ a, ∃ u ∈ O, n u = a) ∧ ∀ u ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (n u i) * l (x i) := by
  choose! n hn using ((systemsCocyclesSecondHomology_holds p Y O).2 h x y).2.2.2
  have xO : ∀ i, x i ∈ O := fun i => y.2.elim fun z o => o.1 i ▸ (z i).2
  have q : ∀ j k, NodalCurveWithGroup.hm (p := p) O x (Pi.single j 1) (x k) = Pi.single (M := fun _ => ℂ_[p]) j 1 k := fun j => congrFun (Zc_hm_and_hm_comp₂ y _).2
  have e : ∀ u ∈ O, ∀ j, zC p (n u j) = NodalCurveWithGroup.hm O x (Pi.single j 1) u := fun u m j => by simp [hn u m _ (Zc_hm_and_hm_comp₂ y _).1, q, Pi.single_apply]
  have c : ContinuousOn n O := continuousOn_pi.2 fun j => isometry_padicInt_coe_padicComplex.isEmbedding.isInducing.continuousOn_iff.2 ((Zc_hm_and_hm_comp₂ y _).1.2.1.congr fun u m => e u m j)
  have n1 : n 1 = 0 := funext fun j => isometry_padicInt_coe_padicComplex.injective (by rw [e _ O.one_mem, trivial_cocycle_map_one (Zc_hm_and_hm_comp₂ y _).1, Pi.zero_apply, map_zero])
  have a : ∀ u ∈ O, ∀ v ∈ O, n (u * v) = n u + n v := fun u m v m' => funext fun j => isometry_padicInt_coe_padicComplex.injective (by
    rw [Pi.add_apply, map_add, e _ (mul_mem m m'), e u m, e v m', trivial_cocycle_map_mul (Zc_hm_and_hm_comp₂ y _).1 m m'])
  have b : ∀ i, n (x i) = Pi.single i 1 := fun i => funext fun j => isometry_padicInt_coe_padicComplex.injective (by rw [e _ (xO i), q]; by_cases o : i = j <;> simp [o, eq_comm])
  refine ⟨n, c, n1, a, b, fun v => ?_, hn⟩
  let T : AddSubmonoid (Ix h → ℤ_[p]) := ⟨⟨n '' O, by
    rintro _ _ ⟨u, m, rfl⟩ ⟨v, m', rfl⟩
    exact ⟨_, mul_mem m m', a u m v m'⟩⟩, 1, O.one_mem, n1⟩
  have cl : IsClosed (T : Set (Ix h → ℤ_[p])) := ((O.isClosed_of_isOpen y.1).isCompact.image_of_continuousOn c).isClosed
  rw [← Finset.univ_sum_single v]
  refine T.sum_mem fun i _ => PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => (Pi.single i a : Ix h → ℤ_[p]) ∈ T) (v i) (cl.preimage (continuous_single (A := fun _ => ℤ_[p]) i)) fun k => ?_
  simpa [← Pi.single_smul] using T.nsmul_mem (show Pi.single i 1 ∈ T from ⟨_, xO i, b i⟩) k
theorem vanishingOnSubdisc_of_kernelValuesFinrank (hY : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows ∧ ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) : ProPGrothendieck.HyperbolicCurves.VanishingOnSubdisc := by
  classical
  intro p _ Y S O h x y ch Λ l θ φ hb t1 ⟨c, w⟩ lk hz m z ψ ow pk
  obtain ⟨n, n0, n1, n2, n3, n4, n5⟩ := exists_abelianization_coordinates y
  choose g g0 g1 g2 g3 using fun ψ : CharacterSpace₂ p O => exists_continuous_character_of_norm_sub_one_lt (ψ.1 ∘ x) (((hY.1 p Y S O h x y ch).1 _).2 ⟨ψ, rfl⟩)
  have g4 : ∀ ψ : CharacterSpace₂ p O, ∀ u ∈ O, ψ.1 u = g ψ (n u) := fun ψ u o => (((systemsCocyclesSecondHomology_holds p Y O).2 h x y).2.2.1 _ _ (g ψ ∘ n) 0 ψ.2.1 (Zc_zero_of_character ((g0 ψ).comp_continuousOn n0) (by simp [n1, g1])
    fun u o v o' => by simp [n2 u o v o', g2]) (funext fun i => by simp [n3, g3])).1 o
  obtain ⟨E, hE⟩ : ∃ E : (Ix h → ℤ_[p]) →ₗ[ℤ_[p]] Ix h → ℤ_[p], ∀ v, (∀ l ∈ Λ, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∑ i, zC p (E v i) * l (x i) = ∑ i, zC p (v i) * l (x i)) ∧
      ((∀ l ∈ Λ, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∑ i, zC p (v i) * l (x i) = 0) → E v = 0) := by
    let _ : Algebra ℤ_[p] ℂ_[p] := (zC p).toAlgebra
    have : Module.IsTorsionFree ℤ_[p] ℂ_[p] := Module.isTorsionFree_iff_algebraMap_injective.2 isometry_padicInt_coe_padicComplex.injective
    obtain ⟨E, hE⟩ := exists_endomorphism_killing_ker (LinearMap.pi fun l : {l ∈ Λ | NodalCurveWithGroup.IsCharacterCocyclePair O 1 l} => Fintype.linearCombination ℤ_[p] (l.1 ∘ x))
    exact ⟨E, fun v => ⟨fun l a b => congrFun (hE v).1 ⟨l, a, b⟩, fun o => (hE v).2 (funext fun l => o l l.2.1 l.2.2)⟩⟩
  choose ε e1 e2 using fun u => n4 (E (n u))
  have ek : ∀ u ∈ O, u⁻¹ * ε u ∈ CommonHomKernel O Λ := fun u o => ⟨mul_mem (inv_mem o) (e1 u), fun l a b => by
    have := trivial_cocycle_map_mul b o (mul_mem (inv_mem o) (e1 u))
    rwa [mul_inv_cancel_left, n5 _ (e1 u) l b, e2, (hE _).1 l a b, ← n5 u o l b, left_eq_add] at this⟩
  obtain ⟨P, hP⟩ : ∃ P : CharacterSpace₂ p O → CharacterSpace₂ p O, ∀ ψ, ∀ u ∈ O, (P ψ).1 u = ψ.1 (ε u) := ⟨fun ψ => ⟨(O : Set Y.Q).indicator (g ψ ∘ E ∘ n), d1_mono le_rfl
    (Zc_zero_of_character (((g0 ψ).comp E.continuous_on_pi).comp_continuousOn n0) (by simp [n1, g1]) fun u o v o' => by simp [n2 u o v o', g2]) fun u o => Set.indicator_of_mem o _,
      fun u o => Set.indicator_of_notMem o _⟩, fun ψ u o => (Set.indicator_of_mem o _).trans (by rw [g4 ψ _ (e1 u), e2]; rfl)⟩
  have e : P ψ = ψ := Subtype.ext (funext fun u => by
    by_cases o : u ∈ O
    · rw [hP ψ u o, ← mul_inv_cancel_left u (ε u), (ψ.2.1.2.2.2 u o _ (ek u o).1).1, pk _ (ek u o), mul_one]
    · rw [ψ.2.2 u o, (P ψ).2.2 u o])
  rw [← e]
  refine hY.2.2.1 p Y S O h x y ch l θ (φ ∘ P) hb t1 ⟨c, fun k => ?_⟩ (fun ζ ⟨j, t⟩ => hz _ ⟨j, fun u o => by rw [hP ζ u o, t _ (e1 u)]⟩ fun u o => ?_) m z ψ ow
  · obtain ⟨s, a, f, R, M, r1, r2, r3⟩ := w k
    refine ⟨s, fun i => ⟨_, e1 (a i)⟩, f, R, M, r1, r2, fun z ψ o => ?_⟩
    simpa only [hP ψ _ (a _).2, Function.comp_apply] using r3 z (P ψ) ⟨o.1, fun u q => by
      rw [hP ψ u q, o.2 _ (e1 u), ← mul_inv_cancel_left u (ε u), trivial_cocycle_map_mul hb.1 q (ek u q).1, lk _ (ek u q), add_zero]⟩
  · rw [hP ζ u o.1, g4 ζ _ (e1 u), e2, (hE _).2 fun l a b => (n5 u o.1 l b).symm.trans (o.2 l a b), g1]
end ProPGrothendieck.HyperbolicCurves
