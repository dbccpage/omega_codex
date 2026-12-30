import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Norms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
open Filter MumfordTateTateForms.LG Comparison

namespace Generic
open TopologicalSpace MvPolynomial

section topology
open scoped Pointwise
variable {A : Type} [AddCommGroup A]

theorem preirreducibleSpace [TopologicalSpace A] [NoetherianSpace A]
    (hdiv : ∀ m : ℕ, m ≠ 0 → ∀ x : A, ∃ x', m • x' = x) (hadd : ∀ v : A, Continuous (v + ·)) :
    PreirreducibleSpace A := by
  have hC := irreducibleComponent_mem_irreducibleComponents (0 : A)
  have hirr (v : A) {s : Set A} (hs : IsIrreducible s) : IsIrreducible (v +ᵥ s) :=
    hs.image _ (hadd v).continuousOn
  have hfin : (AddAction.orbit A (irreducibleComponent (0 : A))).Finite := by
    refine NoetherianSpace.finite_irreducibleComponents.subset ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨hirr v hC.1, fun s hs h => Set.subset_vadd_set_iff.2
      (hC.2 (hirr (-v) hs) (Set.vadd_set_subset_iff_subset_neg_vadd_set.1 h))⟩
  have hindex : (AddAction.stabilizer A (irreducibleComponent (0 : A))).index ≠ 0 := by
    rw [AddAction.index_stabilizer]
    exact Set.ncard_ne_zero_of_mem (AddAction.mem_orbit_self _) hfin
  have h : irreducibleComponent (0 : A) = Set.univ := Set.eq_univ_of_forall fun x => by
    obtain ⟨x', hx⟩ := hdiv _ hindex x
    have := (AddAction.stabilizer A (irreducibleComponent (0 : A))).nsmul_index_mem x'
    rw [hx, AddAction.mem_stabilizer_iff] at this
    rw [← this]
    exact ⟨0, mem_irreducibleComponent, add_zero x⟩
  exact ⟨h ▸ hC.1.2⟩

def IsContinuousFor (S : Set (Set A)) (φ : A → A) : Prop :=
  ∀ s ∈ S, ∀ x, φ x ∈ s → ∃ s' ∈ S, x ∈ s' ∧ Set.MapsTo φ s' s

theorem exists_filter {Y : Type} [TopologicalSpace Y] [NoetherianSpace Y] (ρ : A → Y) {S : Set (Set A)}
    (hS : ∀ s ∈ S, ∃ W, IsOpen W ∧ ρ ⁻¹' W = s) (hdiv : ∀ m : ℕ, m ≠ 0 → ∀ x : A, ∃ x', m • x' = x)
    (hadd : ∀ v : A, IsContinuousFor S (v + ·)) :
    ∃ 𝓖 : Filter A, 𝓖.NeBot ∧ (∀ s ∈ S, s.Nonempty → s ∈ 𝓖) ∧
      ∀ φ, IsContinuousFor S φ → φ.Surjective → Tendsto φ 𝓖 𝓖 := by
  have hind : @NoetherianSpace A (.induced ρ ‹_›) :=
    letI : TopologicalSpace A := .induced ρ ‹_›
    (Topology.IsInducing.induced ρ).noetherianSpace
  have hgen : @NoetherianSpace A (generateFrom S) :=
    @noetherianSpace_of_surjective A A (.induced ρ ‹_›) (generateFrom S) hind id
      (continuous_id_of_le (le_generateFrom fun s hs => isOpen_induced_iff.2 (hS s hs)))
      Function.surjective_id
  let _ : TopologicalSpace A := generateFrom S
  have hcont {φ} (h : IsContinuousFor S φ) : Continuous φ :=
    continuous_generateFrom_iff.2 fun s hs => isOpen_iff_forall_mem_open.2 fun x hx =>
      let ⟨s', hs', hx', hφ⟩ := h s hs x hx
      ⟨s', hφ, isOpen_generateFrom_of_mem hs', hx'⟩
  have := preirreducibleSpace hdiv fun v => hcont (hadd v)
  have hB : IsBasis (fun s : Set A => IsOpen s ∧ s.Nonempty) id :=
    ⟨⟨_, isOpen_univ, Set.univ_nonempty⟩, fun hs ht =>
      ⟨_, ⟨hs.1.inter ht.1, nonempty_preirreducible_inter hs.1 ht.1 hs.2 ht.2⟩, subset_rfl⟩⟩
  exact ⟨hB.filter, hB.hasBasis.neBot_iff.2 fun h => h.2,
    fun s hs h => hB.hasBasis.mem_of_mem ⟨isOpen_generateFrom_of_mem hs, h⟩,
    fun φ hφ h => hB.hasBasis.tendsto_right_iff.2 fun s hs =>
      hB.hasBasis.mem_of_mem ⟨hs.1.preimage (hcont hφ), hs.2.preimage h⟩⟩

end topology

theorem aeval_const_mul {κ R : Type} [CommRing R] [Algebra R ℂ] {P : MvPolynomial κ R} {e : ℕ}
    (hP : P.IsHomogeneous e) (c : ℂ) (x : κ → ℂ) :
    aeval (fun i => c * x i) P = c ^ e * aeval x P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hP.degree_eq_sum_deg_support hd, mul_left_comm]

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}

variable (ι) in
def valuationRing : ValuationSubring ℂ := (NormedField.valuation.comap ι).valuationSubring

theorem mem_valuationRing {x : ℂ} : x ∈ valuationRing ι ↔ ‖ι x‖ ≤ 1 := .rfl

theorem isUnit_iff (x : valuationRing ι) : IsUnit x ↔ ‖ι x‖ = 1 :=
  (Valuation.valuationSubring.integers (NormedField.valuation.comap ι)).isUnit_iff_valuation_eq_one.trans
    NNReal.eq_iff

variable (Φ ι y) in
def basicOpens : Set (Set (Fin g → ℂ)) :=
  {s | ∃ (P : MvPolynomial Φ.ι (valuationRing ι)) (e : ℕ), P.IsHomogeneous e ∧
    s = {u | ‖ι (aeval (Φ.θ · y u) P)‖ = thetaNorm Φ ι y u ^ e}}

variable (G : IsGoodFibre Φ ι r y Z)
include G

theorem exists_primitive (u : Fin g → ℂ) : ∃ (c : ℂ) (x : Φ.ι → valuationRing ι),
    ‖ι c‖ = thetaNorm Φ ι y u ∧ c ≠ 0 ∧ ∀ i, Φ.θ i y u = c * x i := by
  obtain ⟨j, hj⟩ := exists_norm_theta_eq Φ ι y u
  have h0 := (map_ne_zero ι).1 (norm_pos_iff.1 (hj ▸ thetaNorm_pos G u))
  refine ⟨_, fun i => ⟨Φ.θ i y u / Φ.θ j y u, ?_⟩, hj, h0, fun i => (mul_div_cancel₀ _ h0).symm⟩
  rw [mem_valuationRing, map_div₀, norm_div, hj]
  exact div_le_one_of_le₀ (norm_theta_le i u) (thetaNorm_nonneg u)

theorem exists_norm_aeval_eq (u : Fin g → ℂ) : ∃ x : Φ.ι → valuationRing ι,
    ∀ (P : MvPolynomial Φ.ι (valuationRing ι)) e, P.IsHomogeneous e →
      ‖ι (aeval (Φ.θ · y u) P)‖ = thetaNorm Φ ι y u ^ e * ‖ι (eval x P)‖ := by
  obtain ⟨c, x, hc, -, hx⟩ := exists_primitive G u
  refine ⟨x, fun P e hP => ?_⟩
  simp only [hx, aeval_const_mul hP, map_mul, map_pow, norm_mul, norm_pow, hc]
  exact congrArg (fun t => _ * ‖ι t‖) (aeval_algebraMap_apply ℂ x P)

theorem norm_aeval_le {P : MvPolynomial Φ.ι (valuationRing ι)} {e : ℕ} (hP : P.IsHomogeneous e)
    (u : Fin g → ℂ) : ‖ι (aeval (Φ.θ · y u) P)‖ ≤ thetaNorm Φ ι y u ^ e := by
  obtain ⟨x, hx⟩ := exists_norm_aeval_eq G u
  rw [hx P e hP]
  exact mul_le_of_le_one_right (pow_nonneg (thetaNorm_nonneg u) e) (eval x P).2

theorem exists_reduction :
    ∃ ρ : (Fin g → ℂ) → PrimeSpectrum (MvPolynomial Φ.ι (IsLocalRing.ResidueField (valuationRing ι))),
      ∀ s ∈ basicOpens Φ ι y, ∃ W, IsOpen W ∧ ρ ⁻¹' W = s := by
  choose x hx using exists_norm_aeval_eq G
  refine ⟨fun u => ⟨RingHom.ker (eval (IsLocalRing.residue _ ∘ x u)), RingHom.ker_isPrime _⟩, ?_⟩
  rintro _ ⟨P, e, hP, rfl⟩
  refine ⟨_, (PrimeSpectrum.basicOpen (P.map (IsLocalRing.residue _))).2, Set.ext fun u => ?_⟩
  change eval _ (P.map _) ≠ 0 ↔ _ = _
  rw [hx u P e hP, mul_eq_left₀ (pow_pos (thetaNorm_pos G u) e).ne', ← isUnit_iff,
    ← IsLocalRing.residue_ne_zero_iff_isUnit, eval_map, eval₂_comp]

theorem isContinuousFor_of_forms {φ : (Fin g → ℂ) → Fin g → ℂ} (m : ℕ)
    (h : ∀ v, ∃ c : (Fin g → ℂ) → ℂ, ‖ι (c v)‖ * thetaNorm Φ ι y (φ v) = thetaNorm Φ ι y v ^ m ∧
      ∀ i, ∃ B : MvPolynomial Φ.ι (valuationRing ι), B.IsHomogeneous m ∧
        ∀ u, aeval (Φ.θ · y u) B = c u * Φ.θ i y (φ u)) : IsContinuousFor (basicOpens Φ ι y) φ := by
  rintro _ ⟨P, e, hP, rfl⟩ v (hv : _ = _)
  obtain ⟨c, hc, hB⟩ := h v
  choose B hB hval using hB
  have key (u) : ‖ι (aeval (Φ.θ · y u) (aeval B P))‖ =
      ‖ι (c u)‖ ^ e * ‖ι (aeval (Φ.θ · y (φ u)) P)‖ := by
    simp only [comp_aeval_apply, hval, aeval_const_mul hP, map_mul, map_pow, norm_mul, norm_pow]
  refine ⟨_, ⟨aeval B P, m * e, hP.aeval B hB, rfl⟩, ?_, fun u (hu : _ = _) => ?_⟩
  · exact (key v).trans (by rw [hv, ← mul_pow, hc, pow_mul])
  rw [key] at hu
  obtain ⟨i, hi⟩ := exists_norm_theta_eq Φ ι y (φ u)
  have hle := norm_aeval_le G (hB i) u
  rw [hval, map_mul, norm_mul, hi] at hle
  refine (norm_aeval_le G hP _).antisymm (le_of_mul_le_mul_left (a := ‖ι (c u)‖ ^ e) ?_
    (pos_of_mul_pos_left (hu ▸ pow_pos (thetaNorm_pos G u) _) (norm_nonneg _)))
  rw [hu, ← mul_pow, pow_mul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (thetaNorm_nonneg _)) hle e

theorem exists_addition (i j : Φ.ι) : ∃ c : Φ.ι × Φ.ι × Φ.ι × Φ.ι → valuationRing ι, ∀ u v,
    Φ.θ i y (u + v) * Φ.θ j y (u - v) =
      ∑ s, c s * (Φ.θ s.1 y u * Φ.θ s.2.1 y u * (Φ.θ s.2.2.1 y v * Φ.θ s.2.2.2 y v)) := by
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨c, hc⟩ := hΦ.add i j
  exact ⟨fun s => ⟨_, G.norm_le_one (c s).2⟩, hc y G.integral.mem⟩

theorem isContinuousFor_add (v : Fin g → ℂ) : IsContinuousFor (basicOpens Φ ι y) (v + ·) := by
  refine isContinuousFor_of_forms G 2 fun w => ?_
  obtain ⟨t, x, ht, h0, hx⟩ := exists_primitive G v
  obtain ⟨j, hj⟩ := exists_norm_theta_eq Φ ι y (v - w)
  refine ⟨fun u => Φ.θ j y (v - u) / t ^ 2, ?_, fun i => ?_⟩
  · simp only [map_div₀, map_pow, norm_div, norm_pow, ht, hj]
    rw [div_mul_eq_mul_div, mul_comm, thetaNorm_add_mul_sub G,
      mul_div_cancel_left₀ _ (pow_pos (thetaNorm_pos G v) 2).ne']
  obtain ⟨c, hc⟩ := exists_addition G i j
  refine ⟨∑ s, C (c s * x s.1 * x s.2.1) * (X s.2.2.1 * X s.2.2.2),
    .sum _ _ _ fun s _ => ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).C_mul _, fun u => ?_⟩
  rw [div_mul_eq_mul_div, mul_comm, hc, Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_mul, aeval_C, aeval_X, hx, ValuationSubring.algebraMap_apply]
  field_simp

theorem isContinuousFor_double : IsContinuousFor (basicOpens Φ ι y) fun u => u + u := by
  obtain ⟨j, hj⟩ := exists_norm_theta_eq Φ ι y 0
  refine isContinuousFor_of_forms G 4 fun w => ⟨fun _ => Φ.θ j y 0, ?_, fun i => ?_⟩
  · rw [hj, thetaNorm_zero G, one_mul, thetaNorm_double G]
  obtain ⟨c, hc⟩ := exists_addition G i j
  have h (a b : Φ.ι) := (isHomogeneous_X (valuationRing ι) a).mul (isHomogeneous_X _ b)
  refine ⟨∑ s, C (c s) * (X s.1 * X s.2.1 * (X s.2.2.1 * X s.2.2.2)),
    .sum _ _ _ fun s _ => ((h _ _).mul (h _ _)).C_mul _, fun u => ?_⟩
  rw [mul_comm, ← sub_self u, hc]
  simp

end Generic

open Generic in
theorem genericFilterExists (p : ℕ) [Fact p.Prime] : GenericFilterExists p := by
  intro K₀ n g Φ ι r y Z G
  generalize (ι : ℂ →+* ℂ_[p]) = ι at G
  have hdiv (m : ℕ) (hm : m ≠ 0) (x : Fin g → ℂ) : ∃ x', m • x' = x :=
    ⟨(m : ℂ)⁻¹ • x, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]⟩
  obtain ⟨ρ, hρ⟩ := exists_reduction G
  obtain ⟨𝓖, h𝓖, hmem, hmap⟩ := exists_filter ρ hρ hdiv (isContinuousFor_add G)
  refine ⟨𝓖, h𝓖, fun v => hmap _ (isContinuousFor_add G v) (add_left_surjective v),
    hmap _ (isContinuousFor_double G) fun x => by simpa only [two_nsmul] using hdiv 2 two_ne_zero x,
    fun P e hP hint h0 => ?_⟩
  obtain ⟨P, rfl⟩ : P ∈ Set.range (MvPolynomial.map (algebraMap (valuationRing ι) ℂ)) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun x hx => ?_
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, hint d⟩, rfl⟩
  simp only [LevelRing.frm, MvPolynomial.eval_map] at h0 ⊢
  exact hmem _ ⟨P, e, hP.of_map Subtype.val_injective, rfl⟩
    ⟨0, h0.trans (by rw [thetaNorm_zero G, one_pow])⟩

end MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
