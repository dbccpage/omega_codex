import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.ValuesOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TaylorPolynomial.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SpecializationOfRank.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {r : ℕ} {x : Fin r → Q}
  (oO : IsOpen (O : Set Q)) (ex : ∀ w, ∃ c : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O 1 c ∧ c ∘ x = w ∧ ∀ u ∈ O, ‖c u‖ ≤ ‖w‖)
  (nu : ∀ u ∈ O, ∃ n : Fin r → ℤ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (n i) * l (x i))
include oO nu
theorem bz_eq_dotProduct_dual_cocycles (hp : p ≠ 2) (A : Cu X Q) {E : Fin r → Q → ℂ_[p]} (zj : ∀ j, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (E j)) (ej : ∀ j, E j ∘ x = Pi.single j 1) (c V) (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 c) :
    A.bz 1 c V = (fun j => A.bz 1 (E j) V) ⬝ᵥ (c ∘ x) := by
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_le_openSubgroup ⟨O, oO⟩
  have cr' := corner_entry_of_base_of_fieldNaturality padicSimpson_w0 fieldNaturality_holds
  have k : ∀ γ ∈ O, c γ = ∑ k, (c ∘ x) k * E k γ := fun γ h => by
    obtain ⟨n, q⟩ := nu γ h
    have : ∀ j i, E j (x i) = (Pi.single j 1 : _ → ℂ_[p]) i := fun j => congrFun (ej j)
    rw [q c z]
    exact Finset.sum_congr rfl fun j _ => by simp [q _ (zj j), this, Pi.single_apply, mul_comm]
  refine (corner_pullback_congr (functionRing_pull A.mp N.toSubgroup) cr' hp V.2 (N := N) fun γ h => ⟨rfl, k γ (hN h)⟩).trans
    ((corner_pullback_sum (functionRing_pull A.mp N.toSubgroup) cr' hp V.2 le_rfl _ _ (twistedCocycle_mono duality_isCocycle_aux hN) fun j _ => twistedCocycle_mono (zj j) hN).2.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _))
include ex
theorem exists_family_zo_of_dotProduct_eq_zero₂ (hp : p ≠ 2) (A : Cu X Q) {s : ℕ} (rk : A.HasRank₂ O s) :
    ∃ (n : ℕ) (G : Fin n → X.Ω) (M : Matrix (Fin n) (Fin r) ℂ_[p]) (α : Fin s → _) (D : Derivation (Qb p) X.Ω X.Ω), LinearIndependent (Qb p) G ∧ (LinearIndependent ℂ_[p] fun i => M *ᵥ α i) ∧ D A.t = 1 ∧
      (∀ (V : A.P) i, G i ∈ V.1) ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ (V : A.P) e, (∀ j < e, (faE V (D^[j] ∘ G) ᵥ* M) ⬝ᵥ (l ∘ x) = 0) → A.HasZeroOfOrderAtLeast O l V e := by
  choose E zj ej _ using fun j => ex (Pi.single j 1)
  have mp : IsUnramifiedContinuousMap X A.t A.B (co_sub A.mp O) A.π := co_mp A.mp ⟨O, oO⟩ continuousOn_id fun _ _ _ _ => rfl
  choose n a G g e _ using fun j : Fin r => hv_holds₂ p X hp A.t A.B _ _ (affine_matrix_cocycle_comp_openSubgroup A.mp ⟨O, oO⟩ (zj j)) mp.ft mp.ne
  obtain ⟨N, b, c, li, -, hc⟩ := exists_basis_expansion_values_at_places fun u : Σ j, Fin (n j) => G u.1 u.2
  let M : Matrix (Fin N) (Fin r) ℂ_[p] := .of fun i j => ∑ k, a j k * algebraMap _ _ (c ⟨j, k⟩ i)
  have q : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ V : A.P, A.bz 1 l V = (M *ᵥ (l ∘ x)) ⬝ᵥ faE V fun i => G (b i).1 (b i).2 := fun l z V => by
    rw [bz_eq_dotProduct_dual_cocycles oO nu hp A zj ej l V z, dotProduct_comm (M *ᵥ _), Matrix.dotProduct_mulVec]
    refine congrArg (· ⬝ᵥ _) (funext fun j => (e j V V.2).trans ?_)
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => (congrArg (a j k * ·) (hc V V.2.1 (fun i => (g _ _).2.1 V V.2) ⟨j, k⟩).2).trans ?_
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm.trans (mul_comm _ _)
  obtain ⟨l, z, o⟩ := rk
  obtain ⟨D, d⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp A.mp.rc.1
  refine ⟨N, _, M, fun i => l i ∘ x, D, li, .of_comp (LinearMap.pi fun V : A.P => (dotProductBilin ℂ_[p] ℂ_[p]).flip (faE V fun i => G (b i).1 (b i).2)) ?_, d,
    fun V i => (g _ _).2.1 V V.2, fun l z V e h => ?_⟩
  · rwa [show (fun i => A.bz 1 (l i)) = _ from funext fun i => funext (q _ (z i))] at o
  · obtain ⟨ρ, w, s1, s2⟩ := orderOfZeroOfForms_holds p X hp A.t A.B _ Q A.π mp N _ (M *ᵥ (l ∘ x)) D e d (fun i => g (b i).1 (b i).2) V V.2 fun j o => by
      have := h j o
      rwa [← Matrix.dotProduct_mulVec, dotProduct_comm] at this
    exact ⟨ρ, w, s1, fun W o => (q l z W).symm ▸ s2 W o⟩
theorem infinitelyMany_boundedHom_minimalKernel_with_zeros (dg : PlacesOfLargeDegree) (hp : p ≠ 2) (A A₀ : Cu X Q) (k₀ : A₀.HasRank₂ O 2) (k : A.HasRank₂ O 4) :
    InfinitelyManyParameterValues X A₀.t A₀.B fun V => InfinitelyManyParameterValues X A.t A.B fun W => ∃ l, IsBoundedHom O l ∧ HasMinimalKernel O l ∧ A₀.HasZeroOfOrderAtLeast O l V 1 ∧ A.HasZeroOfOrderAtLeast O (-l) W 2 := by
  have : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  obtain ⟨n₀, G₀, M₀, α₀, D₀, g₀, a₀, -, -, z₀⟩ := exists_family_zo_of_dotProduct_eq_zero₂ oO ex nu hp A₀ k₀
  obtain ⟨n, G, M, α, D, g, a, d, gm, z⟩ := exists_family_zo_of_dotProduct_eq_zero₂ oO ex nu hp A k
  obtain ⟨N, b, c, li, e, hc⟩ := exists_basis_expansion_values_at_places (Sum.elim (fun u : Fin n × Fin n => G u.1 * D (G u.2) - G u.2 * D (G u.1)) fun i => D (G i))
  obtain ⟨L₀, l₀, i₀⟩ := valuesOfFamily_of_dg_of_rc dg hp A₀.mp.rc g₀ ((Set.finite_range α₀.uncurry).union (Set.finite_range (fun i => M₀ *ᵥ α₀ i).uncurry))
  refine i₀.mono ?_
  rintro _ ⟨V, ⟨-, v⟩, rfl⟩
  refine ⟨V, ?_, rfl⟩
  obtain ⟨L, l, i⟩ := valuesOfFamily_of_dg_of_rc dg hp A.mp.rc li (((Set.finite_range α.uncurry).union (Set.finite_range (fun i => M *ᵥ α i).uncurry)).union
    ((Set.finite_range (algebraMap _ ℂ_[p] ∘ c.uncurry)).union (Set.finite_range fun i => (faE V G₀ ᵥ* M₀) ⬝ᵥ α i)))
  refine i.mono ?_
  rintro _ ⟨W, ⟨m, w⟩, rfl⟩
  refine ⟨W, ?_, rfl⟩
  replace hc := hc W W.2.1 m
  have sw : ∀ {n} (M : Matrix (Fin n) (Fin r) ℂ_[p]) v β, (v ᵥ* M) ⬝ᵥ β = (M *ᵥ β) ⬝ᵥ v := fun M v β => by rw [← Matrix.dotProduct_mulVec, dotProduct_comm]
  obtain ⟨β, b1, b2⟩ := exists_solution_with_independent_coordinates (F := ℚ_[p]) ![faE V G₀ ᵥ* M₀, faE W G ᵥ* M, faE W (D ∘ G) ᵥ* M] (fun s T => by
      obtain ⟨_, U, u, -⟩ := (dg p X hp A.t A.B s (fun i => A.t ^ i.1) T A.mp.rc.1 A.mp.rc.2.1 (by
        simpa [Function.comp_def] using ((Polynomial.basisMonomials (Qb p)).linearIndependent.comp _ (Fin.val_injective (n := s))).map' (Polynomial.aeval A.t).toLinearMap
          (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 A.mp.rc.1)))).nonempty
      exact ⟨_, u.2⟩) fun ν κ o => by
    have mem : ∀ (K : IntermediateField ℚ_[p] ℂ_[p]) (γ : _ → ℂ_[p]), (∀ i, γ i ∈ K) →
        κ 0 * (faE V G₀ ᵥ* M₀) ⬝ᵥ γ + κ 1 * (M *ᵥ γ) ⬝ᵥ faE W G + κ 2 * (M *ᵥ γ) ⬝ᵥ faE W (D ∘ G) ∈ K := fun K γ h => by
      have : (algebraMap ℚ_[p] ℂ_[p] ∘ ν) ⬝ᵥ γ ∈ K := sum_mem fun i _ => mul_mem (K.algebraMap_mem _) (h i)
      rw [o, Fin.sum_univ_three, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct] at this
      rwa [← sw M, ← sw M]
    obtain ⟨k1, k2⟩ := coefficients_eq_zero_of_combination_mem_subfield a (fun i j => l (.inl (.inr ⟨(i, j), rfl⟩))) w (w := fun i j => algebraMap _ ℂ_[p] ∘ c (.inl (i, j))) (fun i j m => l (.inr (.inl ⟨(_, m), rfl⟩))) (fun i j => by
        have h : ∀ i, D (G i) ∈ W.1 := fun i => (hc (.inr i)).1
        rw [← (hc (.inl (i, j))).2]
        simp only [faE, Sum.elim_inl, Function.comp]
        rw [place_ev_sub W.2.1 (mul_mem (gm W i) (h j)) (mul_mem (gm W j) (h i)), place_ev_mul W.2.1 (gm W i) (h j), place_ev_mul W.2.1 (gm W j) (h i), coe_Qb_sub, coe_Qb_mul, coe_Qb_mul])
      (not_linearIndependent_of_wronskian_sum_eq_zero countableConstantsSpecialise_holds D (fun _ => exists_eq_algebraMap_of_derivation_eq_zero₂ X.dim d) g fun i j => e (.inl (i, j))) (fun i => l (.inr (.inr ⟨i, rfl⟩))) fun i => mem L _ fun j => l (.inl (.inl ⟨(i, j), rfl⟩))
    have k0 := scalar_eq_zero_of_dotProduct_mem_subfield a₀ (fun i j => l₀ (.inr ⟨(i, j), rfl⟩)) v (c := κ 0) fun i => by
      simpa only [k1, k2, zero_mul, add_zero, sw] using mem L₀ (α₀ i) fun j => l₀ (.inl ⟨(i, j), rfl⟩)
    rw [Fin.sum_univ_three, k0, k1, k2, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at o
    exact funext fun i => (map_eq_zero _).1 (congrFun o i)
  obtain ⟨s, s0, s1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (‖β‖ + 1)⁻¹) (by positivity)
  obtain ⟨E, e1, e2, e3⟩ := ex (s • β)
  refine ⟨_, ⟨e1, fun u o => (e3 u o).trans ?_⟩, fun u o h μ hμ => ?_, z₀ _ e1 V 1 fun j o => ?_, z _ (by simpa using twistedCocycle_smul_add e1 duality_isCocycle_aux (-1)) W 2 fun j o => ?_⟩
  · rw [← one_div, lt_div_iff₀ (by positivity)] at s1
    rw [norm_smul]
    nlinarith
  · obtain ⟨ν, q⟩ := nu u o
    have := b2 (fun i => ν i) (mul_left_cancel₀ (norm_pos_iff.1 s0) (by
      rw [mul_zero, ← h, q _ e1, ← smul_eq_mul, ← dotProduct_smul]
      exact congrArg (_ ⬝ᵥ ·) e2.symm))
    rw [q _ hμ]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ((congrArg (algebraMap ℚ_[p] ℂ_[p]) (congrFun this i)).trans (map_zero _)) _
  · obtain rfl : j = 0 := by omega
    rw [e2, dotProduct_smul]
    exact smul_eq_zero_of_right _ (b1 0)
  · rw [show (-E) ∘ x = -(s • β) from congrArg Neg.neg e2, dotProduct_neg, neg_eq_zero, dotProduct_smul]
    interval_cases j
    exacts [smul_eq_zero_of_right _ (b1 1), smul_eq_zero_of_right _ (b1 2)]
end
theorem properLinesWithZeros_of_placesOfLargeDegree (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (dg : ProPGrothendieck.HyperbolicCurves.PlacesOfLargeDegree) : ProPGrothendieck.HyperbolicCurves.ProperLinesWithZeros := by
  intro p _ Y S O h x sx ch X A A₀
  refine infinitelyMany_boundedHom_minimalKernel_with_zeros (x := x ∘ finSumFinEquiv.symm) sx.1 (fun w => ?_) (fun u o => ?_) dg Y.odd A A₀
  · obtain ⟨c, a, b, d⟩ := ((hB.1 p Y S O h x sx ch).2.2 1 (w ∘ finSumFinEquiv) duality_isCocycle_aux).2 (by simp [sy])
    refine ⟨c, a, by rw [← Function.comp_assoc, b]; exact funext fun i => by simp, fun u o => (d u o).trans ?_⟩
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm w _
  · obtain ⟨n, q⟩ := ((systemsCocyclesSecondHomology_holds p Y O).2 h x sx).2.2.2 u o
    exact ⟨n ∘ finSumFinEquiv.symm, fun l z => (q l z).trans (finSumFinEquiv.symm.sum_comp fun i => zC p (n i) * l (x i)).symm⟩
end ProPGrothendieck.HyperbolicCurves
