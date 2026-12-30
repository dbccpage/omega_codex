import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise Matrix
theorem exists_linearIndependent_spanning_subfamily {k M ι : Type} [Field k] [AddCommGroup M] [Module k M] [Finite ι] (v : ι → M) :
    ∃ (n : ℕ) (a : Fin n → ι) (c : ι → Fin n → k), LinearIndependent k (v ∘ a) ∧ ∀ i, v i = ∑ j, c i j • v (a j) := by
  obtain ⟨κ, a, ha, sp, li⟩ := exists_linearIndependent' k v
  haveI : Finite κ := Finite.of_injective a ha
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have : ∀ i, ∃ c : Fin n → k, ∑ j, c j • (v ∘ a ∘ e.symm) j = v i := fun i => by
    refine (Submodule.mem_span_range_iff_exists_fun k).1 ?_
    rw [← Function.comp_assoc, e.symm.surjective.range_comp, sp]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose c hc using this
  exact ⟨n, a ∘ e.symm, c, li.comp _ e.symm.injective, fun i => (hc i).symm⟩
theorem existsFormMatrix_reduction (co : RestrictionCompositionFormRules) : ExistsFormMatrix := by
  classical
  intro p _ _ X t B J Y S π mp O h x' hx hJ
  have hp := Y.odd
  have h3 := ((weightCriterion_sy_holds p Y O.toSubgroup).2 h x' hx).1
  obtain ⟨-, x, e0, h2⟩ := hx
  obtain rfl : x' = fun i => (x i : Y.Q) := funext e0
  obtain ⟨_, hm⟩ := lp_HM' p hp
  obtain ⟨m1, -⟩ := hm Y.Q Y.g h S O x Y.pro h2 h3
  obtain ⟨-, c2⟩ := co p X hp t B J Y.Q π mp O.toOpenSubgroup
  obtain ⟨l, hl⟩ : ∃ l : (Ix h → ℂ_[p]) → _, l = NodalCurveWithGroup.hm O.toSubgroup fun i => (x i : Y.Q) := ⟨_, rfl⟩
  unfold IsFormMatrix
  rw [← hl] at m1 ⊢
  have lin : ∀ (u : ℂ_[p]) α β, CocycleForm X t B π 1 (l (u • α + β)) = u • CocycleForm X t B π 1 (l α) + CocycleForm X t B π 1 (l β) := fun u α β => by
    rw [← (c2 1 _ (m1 α).1).2.1 u _ (m1 β).1]
    exact (c2 1 _ (m1 _).1).1 _ _ (fun _ _ => rfl) fun a ha => ((m1 α).2.2 a ha).2 u β
  have z0 : CocycleForm X t B π 1 (l 0) = 0 := by simpa using lin 1 0 0
  let Φ : (Ix h → ℂ_[p]) →ₗ[ℂ_[p]] (X.PP t Bᶜ → ℂ_[p]) :=
    { toFun := fun α => CocycleForm X t B π 1 (l α)
      map_add' := fun α β => by simpa using lin 1 α β
      map_smul' := fun u α => by simpa [z0] using lin u α 0 }
  have eJ : co_sub mp O.toSubgroup = J := le_antisymm (fun _ hs => hs.1) fun s hs => ⟨hs, hJ s hs⟩
  have hv : ∀ j : Ix h, ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (G : Fin n → X.Ω), (∀ i, ChartFunctionCondition t B J (G i)) ∧
      ∀ V : X.PP t Bᶜ, Φ (Pi.single j 1) V = ∑ i, a i * X.ev V (G i) := fun j => by
    have r := affine_matrix_cocycle_comp_openSubgroup mp O.toOpenSubgroup (m1 (Pi.single j 1)).1
    rw [show co_sub mp O.toOpenSubgroup.toSubgroup = J from eJ] at r
    obtain ⟨n, a, G, g, e, -⟩ := hv_holds₂ p X hp t B J _ r mp.ft mp.ne
    exact ⟨n, a, G, g, fun V => e V V.2⟩
  choose n a G g e using hv
  obtain ⟨N, b, c, li, hc⟩ := exists_linearIndependent_spanning_subfamily (k := Qb p) fun u : Σ j, Fin (n j) => G u.1 u.2
  refine ⟨N, _, Matrix.of fun i j => ∑ r, a j r * c ⟨j, r⟩ i, li, fun i => g _ _, fun α V => ?_⟩
  have ev : ∀ j r, (X.ev V (G j r) : ℂ_[p]) = ∑ i, (c ⟨j, r⟩ i : ℂ_[p]) * X.ev V (G (b i).1 (b i).2) := fun j r => by
    have mem : ∀ i, G (b i).1 (b i).2 ∈ V.1 := fun i => (g _ _).2.1 V V.2
    have := hc ⟨j, r⟩
    simp only [Algebra.smul_def, ← c_eq_algebraMap₂] at this
    rw [this, place_ev_sum V.2.1 _ _ fun i _ => mul_mem (c_mem_valuationSubring V.2.1 _) (mem i)]
    simp only [place_ev_c_mul V.2.1 _ (mem _), PadicComplex.coe_eq, map_sum, map_mul]
  change Φ α V = _
  conv_lhs => rw [pi_eq_sum_univ' α, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ev, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end ProPGrothendieck.HyperbolicCurves
