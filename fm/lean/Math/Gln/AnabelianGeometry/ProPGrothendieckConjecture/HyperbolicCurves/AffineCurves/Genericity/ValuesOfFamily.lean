import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.Wronskian
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.IndependentSubfamily.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
abbrev faE {J : Type} (V : X.ValuationRings) (G : J → X.Ω) (i : J) : ℂ_[p] := X.ev V (G i)
theorem exists_basis_expansion_values_at_places {J : Type} [Finite J] (w : J → X.Ω) : ∃ (n : ℕ) (a : Fin n → J) (c : J → Fin n → Qb p), LinearIndependent (Qb p) (w ∘ a) ∧ (∀ i, w i = ∑ j, c i j • w (a j)) ∧
    ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → (∀ j, w (a j) ∈ V) → ∀ i, w i ∈ V ∧ faE V w i = (algebraMap _ ℂ_[p] ∘ c i) ⬝ᵥ faE V (w ∘ a) := by
  obtain ⟨n, a, c, li, e⟩ := exists_linearIndependent_spanning_subfamily (k := Qb p) w
  refine ⟨n, a, c, li, e, fun V v m i => ?_⟩
  have := e i
  simp only [Algebra.smul_def, ← c_eq_algebraMap₂] at this
  have m' : ∀ j ∈ Finset.univ, X.c (c i j) * w (a j) ∈ V := fun j _ => mul_mem (c_mem_valuationSubring v _) (m j)
  rw [faE, this, place_ev_sum v _ _ m']
  simp only [place_ev_c_mul v _ (m _), PadicComplex.coe_eq, map_sum, map_mul]
  exact ⟨sum_mem m', rfl⟩
theorem valuesOfFamily_of_dg_of_rc (dg : PlacesOfLargeDegree) (hp : p ≠ 2) {t B} {J : Subgroup X.Au} (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) {n} {G : Fin n → X.Ω} (li : LinearIndependent (Qb p) G) {S : Set ℂ_[p]} (f : S.Finite) :
    ∃ L : IntermediateField ℚ_[p] ℂ_[p], S ⊆ L ∧ InfinitelyManyParameterValues X t B fun V => (∀ i, G i ∈ V.1) ∧ LinearIndependent L (faE V G) :=
  ⟨_, f.coe_toFinset.ge.trans (IntermediateField.subset_adjoin _ _), dg p X hp t B n G f.toFinset rc.1 rc.2.1 li⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q}
theorem exists_family_zo_of_dotProduct_eq_zero (ec' : CharactersCocyclesFromValues) (ri : RowsStatement) (zo : OrderOfZeroOfForms) (hp : p ≠ 2) (A : Cu X Q) (r1 : 1 ≤ r) (fr : Fr p O x) {s : ℕ} (rk : A.HasRank₂ O s) :
    ∃ (n : ℕ) (G : Fin n → X.Ω) (M : Matrix (Fin n) (Fin (r + 1)) ℂ_[p]) (α : Fin s → _) (D : Derivation (Qb p) X.Ω X.Ω), LinearIndependent (Qb p) G ∧ (LinearIndependent ℂ_[p] fun i => M *ᵥ α i) ∧ D A.t = 1 ∧
      (∀ (V : A.P) i, G i ∈ V.1) ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ (V : A.P) e, (∀ j < e, (faE V (D^[j] ∘ G) ᵥ* M) ⬝ᵥ (l ∘ x) = 0) → A.HasZeroOfOrderAtLeast O l V e := by
  obtain ⟨-, -, -, ec', -⟩ := ec' p Q O r x hp r1 fr
  have mp : IsUnramifiedContinuousMap X A.t A.B (co_sub A.mp O) A.π := co_mp A.mp ⟨O, fr.1⟩ continuousOn_id fun _ _ _ _ => rfl
  choose n a G g e _ using fun j : Fin (r + 1) => hv_holds₂ p X hp A.t A.B _ _ (affine_matrix_cocycle_comp_openSubgroup A.mp ⟨O, fr.1⟩ (ec' 1 (Pi.single j 1) duality_isCocycle_aux).1) mp.ft mp.ne
  obtain ⟨N, b, c, li, -, hc⟩ := exists_basis_expansion_values_at_places fun u : Σ j, Fin (n j) => G u.1 u.2
  let M : Matrix (Fin N) (Fin (r + 1)) ℂ_[p] := .of fun i j => ∑ k, a j k * algebraMap _ _ (c ⟨j, k⟩ i)
  have q : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ V : A.P, A.bz 1 l V = (M *ᵥ (l ∘ x)) ⬝ᵥ faE V fun i => G (b i).1 (b i).2 := fun l z V => by
    rw [(ri p X hp Q A O r x r1 fr).2.1 1 l V z, dotProduct_comm (M *ᵥ _), Matrix.dotProduct_mulVec]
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
  · obtain ⟨ρ, w, s1, s2⟩ := zo p X hp A.t A.B _ Q A.π mp N _ (M *ᵥ (l ∘ x)) D e d (fun i => g (b i).1 (b i).2) V V.2 fun j o => by
      have := h j o
      rwa [← Matrix.dotProduct_mulVec, dotProduct_comm] at this
    exact ⟨ρ, w, s1, fun W o => (q l z W).symm ▸ s2 W o⟩
end
theorem freeLinesZeroAndDoubleZero_of (hP : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues ∧ ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.FX ∧ ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.FreeLineConnected ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.F1 ∧ ProPGrothendieck.HyperbolicCurves.F3 ∧ ProPGrothendieck.HyperbolicCurves.FZ ∧ ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers)
    (sp : ProPGrothendieck.HyperbolicCurves.CountableConstantsSpecialise) (dg : ProPGrothendieck.HyperbolicCurves.PlacesOfLargeDegree) : ProPGrothendieck.HyperbolicCurves.FreeLinesZeroAndDoubleZero := by
  intro p _ X hp Q _ _ _ _ _ _ A O r x r1 fr A₀ k₀ k
  have : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  have zo := hP.2.2.2.2.2.2.2.2.2.1
  obtain ⟨n₀, G₀, M₀, α₀, D₀, g₀, a₀, -, -, z₀⟩ := exists_family_zo_of_dotProduct_eq_zero hP.1 (rowsStatement_of hP) zo hp A₀ r1 fr k₀
  obtain ⟨n, G, M, α, D, g, a, d, gm, z⟩ := exists_family_zo_of_dotProduct_eq_zero hP.1 (rowsStatement_of hP) zo hp A r1 fr k
  obtain ⟨-, -, -, ec', -, nu⟩ := hP.1 p Q O r x hp r1 fr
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
  have sw : ∀ {n} (M : Matrix (Fin n) (Fin (r + 1)) ℂ_[p]) v β, (v ᵥ* M) ⬝ᵥ β = (M *ᵥ β) ⬝ᵥ v := fun M v β => by rw [← Matrix.dotProduct_mulVec, dotProduct_comm]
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
      (not_linearIndependent_of_wronskian_sum_eq_zero sp D (fun _ => exists_eq_algebraMap_of_derivation_eq_zero₂ X.dim d) g fun i j => e (.inl (i, j))) (fun i => l (.inr (.inr ⟨i, rfl⟩))) fun i => mem L _ fun j => l (.inl (.inl ⟨(i, j), rfl⟩))
    have k0 := scalar_eq_zero_of_dotProduct_mem_subfield a₀ (fun i j => l₀ (.inr ⟨(i, j), rfl⟩)) v (c := κ 0) fun i => by
      simpa only [k1, k2, zero_mul, add_zero, sw] using mem L₀ (α₀ i) fun j => l₀ (.inl ⟨(i, j), rfl⟩)
    rw [Fin.sum_univ_three, k0, k1, k2, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at o
    exact funext fun i => (map_eq_zero _).1 (congrFun o i)
  obtain ⟨s, s0, s1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (‖β‖ + 1)⁻¹) (by positivity)
  obtain ⟨e1, e2, e3, -⟩ := ec' 1 (s • β) duality_isCocycle_aux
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
  · rw [show (-ec O x 1 (s • β)) ∘ x = -(s • β) from congrArg Neg.neg e2, dotProduct_neg, neg_eq_zero, dotProduct_smul]
    interval_cases j
    exacts [smul_eq_zero_of_right _ (b1 1), smul_eq_zero_of_right _ (b1 2)]
end ProPGrothendieck.HyperbolicCurves
