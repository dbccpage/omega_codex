import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.PairsFixingZeros.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.GaloisActionOnZeros.NormalSubgroupFixingZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CriticalValue.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SmallGroups.AbsoluteGroupNotSmall
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CharacterAndRepresentation

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X}
theorem exists_isResidueFree_iff_mem_span (hp : p ≠ 2) (A : CurveWithCusps X) : ∃ (k : ℕ) (b : Fin k → X.Au → ℤ_[p]), ∀ x, IsResidueFree A x ↔ x ∈ Submodule.span ℤ_[p] (Set.range b) := by
  obtain ⟨⟨m, E, -, sp⟩, -⟩ := smallTowerSecondLemma_holds p X hp A
  let Z : Submodule ℤ_[p] (X.Au → ℤ_[p]) :=
    { carrier := {x | ∀ V ∈ A.C, A.Z0 V x}
      add_mem' := fun {x y} a c V v s j o => by rw [Pi.add_apply, a V v s j o, c V v s j o, add_zero]
      zero_mem' := fun _ _ _ _ _ => rfl
      smul_mem' := fun c x a V v s j o => by rw [Pi.smul_apply, a V v s j o, smul_zero] }
  have : IsNoetherian ℤ_[p] (Submodule.span ℤ_[p] (Set.range E)) := isNoetherian_span_of_finite _ (Set.finite_range E)
  obtain ⟨k, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (isNoetherian_submodule.1 this (Submodule.span ℤ_[p] (Set.range E) ⊓ Z) inf_le_left)
  exact ⟨k, b, fun x => by rw [hb]; exact and_congr (sp x) Iff.rfl⟩
theorem iw_of_hz_of_gi {e : X.Au → ℤ_[p]} (he : A.IsPadicClass p e) {g : X.Au} (h : AutomorphismAuxCondition A g) : IsInertiaFixingClasses A e (l := 2) 0 g := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 e he, conjAction_eq_self_iff.2 fun _ => rfl⟩
theorem zero_data_fixed_near_one (hp : p ≠ 2) {e b : X.Au → ℤ_[p]} {d : SheetWithZero 2 X} {Φ : ℕ → ℂ_[p]} (z : IsSimpleZeroOffCusps A e d) (L : IsFormSeriesOnSheet A b d Φ) :
    HyperbolicCurves.HoldsNearIdentity₃ X fun g => AutomorphismAuxCondition A g → (∀ k, X.res g • d.φ k = d.φ k) ∧ (∀ k, X.res g • Φ k = Φ k) ∧ (X.res g • d.z = d.z → ∃ w ∈ A.J, d.FixesPlaceAndRoots (w⁻¹ * g)) := by
  obtain ⟨η, zη⟩ := (kummerExponentsExist_holds p hp 2).1
  have t : Tendsto (fun n : ℕ => fun _ : Fin 1 => (p : ℤ_[p]) ^ n) atTop (𝓝 0) := tendsto_pi_nhds.2 fun _ => tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ k1_p1)
  obtain ⟨n, y, -, -, z', -⟩ := (t.eventually (Vl_perturbed_sheet hp z (E := fun _ : Fin 1 => b) (Φ := fun _ => Φ) (fun _ => L) one_pos)).exists
  simp only [Finset.univ_unique, Finset.sum_singleton] at z'
  refine (nearOne_inter (vertexValues_holds p X hp A 2 η e 0 d (Ne.symm hp) zη (z.1 η zη)).1 (vertexValues_holds p X hp A 2 η _ 0 _ (Ne.symm hp) zη (z'.1 η zη)).1).imp fun S h => ⟨h.1, fun g m G => ?_⟩
  obtain ⟨⟨a1, a2⟩, c1, -⟩ := (h.2 g m).imp (· (iw_of_hz_of_gi (Lz_and_norm_le_and_Sz_of_Zo hp z).1.2.2.1 G)) (· (iw_of_hz_of_gi (Lz_and_norm_le_and_Sz_of_Zo hp z').1.2.2.1 G))
  refine ⟨a1, fun k => ?_, fun f => ?_⟩
  · have := c1 k
    change galoisExtendCompletion (X.res g) (d.φ k + zC p ((p : ℤ_[p]) ^ n) * Φ k) = d.φ k + zC p ((p : ℤ_[p]) ^ n) * Φ k at this
    rw [map_add, map_mul, show galoisExtendCompletion (X.res g) (d.φ k) = d.φ k from a1 k, show galoisExtendCompletion (X.res g) (zC p ((p : ℤ_[p]) ^ n)) = _ from k1_sz _ _] at this
    have nz : zC p ((p : ℤ_[p]) ^ n) ≠ 0 := by rw [← norm_ne_zero_iff, norm_zC₂, norm_ne_zero_iff]; exact pow_ne_zero _ (NeZero.ne _)
    exact mul_left_cancel₀ nz (add_left_cancel this)
  · obtain ⟨x, y, u, hu, -, -, -, bs, -⟩ := a2 f
    exact ⟨u, hu, bs⟩
theorem exists_subgroup_fixing_zeros (hp : p ≠ 2) {e : X.Au → ℤ_[p]} {r : ℕ} {d : Fin r → SheetWithZero 2 X} (zf : ∀ i, IsSimpleZeroOffCusps A e (d i)) : ∃ K : Subgroup (padicAbsGaloisGroup p), Sk K ∧ ∀ σ ∈ K, ∀ i, σ • (d i).z = (d i).z := by
  choose N _ n2 n3 using fun i => exists_normal_closedSubgroupSmCondition_fixing_zero hp smallGroupProperties_holds smallTowerSecondLemma_holds (zf i)
  have : ∀ F : Finset (Fin r), closedSubgroupSmCondition (⨅ i ∈ F, N i) := fun F => by
    induction F using Finset.induction_on with
    | empty => exact ⟨by simp, by simp +contextual⟩
    | insert q F _ h => rw [Finset.iInf_insert]; exact closedSubgroupSmCondition_inf (n2 _) h
  exact ⟨_, this Finset.univ, fun σ m i => n3 i σ (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 m i) (Finset.mem_univ i))⟩
theorem kummer_cocycle_one {ζ : ℕ → Qb p} {x : ℂ_[p]} (n : x ≠ 0) : HasKummerExponent ζ (1 : padicAbsGaloisGroup p) x (0 : ℤ_[p]) := ⟨n, fun m y _ => (instMulSemiringActionAbsGaloisPadicComplex.one_smul y).trans (by simp)⟩
theorem kl_swap_zero (hp : p ≠ 2) {ζ : ℕ → Qb p} (z : IsCompatibleRootsOfUnity₃ p ζ) {σ : padicAbsGaloisGroup p} {x x' : ℂ_[p]} (h : KummerExponentsMatch ζ ζ (1, σ) x x') : KummerExponentsMatch ζ ζ (σ, 1) x' 0 := h.mono fun j ⟨a, k, k'⟩ => by
  obtain rfl : a = 0 := (((kummerExponentsExist_holds p hp p).2 ζ z 1 _).1 (fun _ => rfl) k.1 (instMulSemiringActionAbsGaloisPadicComplex.one_smul _)).unique k (kummer_cocycle_one k.1)
  exact ⟨0, k', by rw [mul_zero, exp_zero]; exact kummer_cocycle_one one_ne_zero⟩
theorem zero_values_not_affine_of_residues : SecondTailReductionStatement := by
  intro p _ X hp A η e r d zη zf H
  obtain ⟨k, b, sp⟩ := exists_isResidueFree_iff_mem_span hp A
  have rf t : IsResidueFree A (b t) := (sp _).2 (Submodule.subset_span ⟨t, rfl⟩)
  choose Φ hΦ using fun i t => exists_Lz_of_Zo (zf i).1 (rf t).1
  obtain ⟨K, sk, fz⟩ := exists_subgroup_fixing_zeros hp fun i => (zf i).1
  choose S₀ f₀ h₀ using fun i => zero_data_fixed_near_one hp (zf i).1 (Lz_and_norm_le_and_Sz_of_Zo hp (zf i).1).1
  choose S₁ f₁ h₁ using fun i t => zero_data_fixed_near_one hp (zf i).1 (hΦ i t)
  refine ⟨k, b, (⋃ i, S₀ i) ∪ ⋃ i, ⋃ t, S₁ i t, K, rf, (Set.finite_iUnion f₀).union (Set.finite_iUnion fun i => Set.finite_iUnion (f₁ i)), sk, fun I J _ g N μ ν sN on hg => ?_⟩
  have G s i : fixesDataAtZero X.ζ (d i).φ (Φ i) (d i).z (X.res (g s)) ∧ ∃ w ∈ A.J, (d i).FixesPlaceAndRoots (w⁻¹ * g s) := by
    obtain ⟨gi, m, mk⟩ := hg s
    have a := h₀ i _ (Fx_le_Fx_of_subset (Set.subset_union_of_subset_left (Set.subset_iUnion S₀ i) _) m) gi
    exact ⟨⟨gi.2.1, gi.2.2.1, a.1, fun t => (h₁ i t _ (Fx_le_Fx_of_subset (Set.subset_union_of_subset_right (Set.subset_iUnion₂ (s := S₁) i t) _) m) gi).2.1, fz _ mk i⟩, a.2.2 (fz _ mk i)⟩
  choose w hw bs using fun s i => (G s i).2
  by_contra no
  rw [not_frequently] at no
  have ev : ∀ δ > 0, ∀ᶠ a : Fin k → ℤ_[p] in 𝓝 0, ∃ (i : Fin r) (j : J) (y : ℂ_[p]), ‖y - (d i).z‖ ≤ δ ∧ IsSimpleZeroOfDlogForm 0 ((d i).φ + ∑ t, zC p (a t) • Φ i t) y ∧
      ∀ s, ∃ u, HasKummerExponent X.ζ (X.res (g s)) (exp (ser ((d i).φ + ∑ t, zC p (a t) • Φ i t) y)) u ∧ (e + ∑ t, a t • b t) (w s i) - u = μ s j + ∑ t, a t * ν s j t := fun δ d0 => by
    filter_upwards [no, eventually_all.2 fun i => Vl_perturbed_sheet hp (zf i).1 (hΦ i) d0] with a na Ha
    choose y y1 y2 y3 y4 using Ha
    choose u ku vu using fun i s => y4 i (g s) (G s i).1
    by_contra q
    exact na ⟨fun i => sheetWithSeriesAndZero (d i) _ (y i), fun i s => (e + ∑ t, a t • b t) (w s i) - u i s, fun i => ⟨y3 i, (zf i).2⟩, fun i => ⟨fun s => vu i s _ (hw s i) (bs s i) η zη,
      fun j => by_contra fun c => q ⟨i, j, y i, y1 i, y2 i, fun s => ⟨u i s, ku i s, not_not.1 (not_exists.1 c s)⟩⟩⟩⟩
  obtain ⟨-, i₀, -⟩ := (ev 1 one_pos).exists
  obtain ⟨L₀, n₀, sz₀⟩ := Lz_and_norm_le_and_Sz_of_Zo hp (zf i₀).1
  have x0 : exp (ser (d i₀).φ (d i₀).z) ≠ 0 := norm_ne_zero_iff.1 (by rw [(l2_ne hp (m := 0) (norm_ser_le_inv L₀.1 n₀) (by rw [sub_self]; simp)).2.2]; exact one_ne_zero)
  let c := (Finite.equivFin (Fin r × J)).symm
  obtain ⟨j', hj⟩ := criticalValueLemma_holds p hp X.ζ X.ζ I (fun s => (1, X.res (g s))) k _ (d i₀).φ (d i₀).z (fun _ => 0) ‖(d i₀).ρ‖ (fun j => (d (c j).1).φ) (fun j => (d (c j).1).z) (fun j => Φ (c j).1) (fun j => ‖(d (c j).1).ρ‖)
    (fun s j => μ s (c j).2 - e (w s (c j).1)) (fun s j t => ν s (c j).2 t - b t (w s (c j).1)) X.ep X.ep ⟨L₀.1, fun _ => ⟨rfl, fun _ => by simp⟩, n₀, sz₀⟩
    (fun j => ⟨(Lz_and_norm_le_and_Sz_of_Zo hp (zf (c j).1).1).1.1, fun t => (hΦ (c j).1 t).1, (Lz_and_norm_le_and_Sz_of_Zo hp (zf (c j).1).1).2⟩) (fun δ d0 => by
    filter_upwards [ev δ d0] with a ⟨i, j, y, y1, y2, y3⟩
    obtain ⟨j', e'⟩ : ∃ j', c j' = (i, j) := ⟨_, Equiv.symm_apply_apply _ _⟩
    refine ⟨j', (d i₀).z, y, by simpa using d0.le, ?_⟩
    simp only [e', smul_zero, Finset.sum_const_zero, add_zero]
    refine ⟨y1, sz₀, y2, fun s => ?_⟩
    obtain ⟨u, ku, q⟩ := y3 s
    refine ⟨0, u, kummer_cocycle_one x0, ku, ?_⟩
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at q
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination q)
  obtain ⟨σ, mσ, n, b', φ', hb, nk⟩ := H (c j').1 N sN
  obtain ⟨s, rfl⟩ := on σ mσ
  choose a ha using fun t => (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 ((sp _).1 (hb t).1)
  have e1 : φ' = fun t => ∑ i₁, zC p (a t i₁) • Φ (c j').1 i₁ := funext fun t => formSeries_sum_smul_eq hp (zf (c j').1).1 (hΦ (c j').1) (a t) (ha t ▸ (hb t).2)
  exact nk (e1 ▸ kl_swap_zero hp X.ep (hj s n a))
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
