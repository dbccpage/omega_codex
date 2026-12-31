import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Lattice
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.IntegralThetaNorm
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.ThetaNullstellensatz
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {L : Submodule ℤ (n × X.Φ → ℂ)} {H : Matrix (n × X.Φ) (n × X.Φ) ℂ} {θ : (n × X.Φ → ℂ) → ℂ} {d : ℕ}
local notation "𝐞" => Z.K.emb X.Φ

theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem exists_nat (B : ℝ) : ∃ q : ℕ, q ≠ 0 ∧ ‖(q : ℂ_[p])‖ * B ≤ 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨e, h⟩ := pow_unbounded_of_one_lt B (Nat.one_lt_cast.2 hp.one_lt)
  exact ⟨p ^ e, pow_ne_zero _ hp.ne_zero, by
    rw [Nat.cast_pow, norm_pow, norm_p, inv_pow]; exact inv_mul_le_one_of_le₀ h.le (by positivity)⟩

theorem exists_int (hL : tors L = X.M n) (h : IsPol L H) (hθ : θ ∈ theta L H) : ∃ q : ℕ, q ≠ 0 ∧ IsInt X.ι L H ((q : ℂ) • θ) := by
  obtain ⟨x, -, hx⟩ := X.exists_max hL h hθ
  obtain ⟨q, q0, hq⟩ := exists_nat (p := p) ‖X.ι (normalisedValue H θ x)‖
  exact ⟨q, q0, Submodule.smul_mem _ _ hθ, fun y hy => by rw [normalisedValue_smul, map_mul, map_natCast, norm_mul]; grw [hx y (hL.le hy), hq]⟩

theorem exists_bezout (hL : tors L = X.M n) (c : Chart X.ι L) {t : Fin d → (n × X.Φ → ℂ) → ℂ} (ht : ∀ j, c.IsFn (t j))
    (hg : ∀ z ∈ c.gen, ∃ j, t j z ≠ 0) (hs : ∀ z ∈ c.tube, ∃ j, 1 ≤ ‖X.ι (t j z)‖) :
    ∃ τ : Fin d → (n × X.Φ → ℂ) → ℂ, (∀ j, c.IsFn (τ j)) ∧ ∀ z ∈ c.gen, ∑ j, τ j z * t j z = 1 := by
  choose m θ hθ e using id ht
  obtain ⟨M, s, g, h1, h2⟩ := X.nullstellensatz hL c
    (fun j => ⟨m j • c.H + c.H, θ j * c.θ, succ_nsmul c.H _ ▸ c.pol.nsmul (by simp), (hθ j).mul c.int⟩)
    (fun z hz => Set.mem_iUnion.2 <| (hg z hz).imp fun j h => mul_ne_zero (div_ne_zero_iff.1 (e j z hz ▸ h)).1 hz)
    fun z hz => Set.mem_iUnion.2 <| (hs z hz).imp fun j h => ⟨hz.1, by
      have := ((ht j).norm_le hz).antisymm h
      rw [e j z (c.tube_subset_gen hz), ← Pi.pow_apply, ← normalizedValue_div (H := m j • c.H), normalisedValue_pow] at this
      simpa [normalisedValue_mul, hz.2] using this⟩
  refine ⟨fun j => if j ∈ s then g j * (c.θ ^ m j * c.θ) / c.θ ^ M else 0, fun j => ?_, fun z (hz : c.θ z ≠ 0) => ?_⟩
  · dsimp only; split_ifs
    · exact ⟨M, g j * (c.θ ^ m j * c.θ), by simpa only [sub_add_cancel] using (h1 j).mul ((c.int.pow (m j)).mul c.int), fun _ _ => rfl⟩
    · exact c.isFn_const (a := 0) (by simp)
  refine mul_left_cancel₀ (pow_ne_zero M hz) (.trans ?_ ((mul_one _).trans (congrFun h2 z)).symm)
  rw [Finset.mul_sum, Finset.sum_apply, ← Fintype.sum_ite_mem s]
  exact Finset.sum_congr rfl fun j _ => by dsimp only; split_ifs <;> simp [e j z hz]; field_simp

theorem exists_translate (c : Chart X.ι L) {t} (ht : t ∈ tors L) : ∃ c' : Chart X.ι L, (∀ z, z ∈ c'.gen ↔ z + t ∈ c.gen) ∧
    (∀ z ∈ tors L, z ∈ c'.tube ↔ z + t ∈ c.tube) ∧ ∀ G, c.IsFn G → c'.IsFn fun z => G (z + t) := by
  obtain ⟨N, N0, hN⟩ := id ht
  have N2 := pow_ne_zero 2 N0
  refine ⟨⟨_, _, c.pol.nsmul N2, Model.isInt_shift c.pol N0 hN (c.int.pow _)⟩, by simp [Chart.gen, shift_apply, N0], fun z hz => ?_, ?_⟩
  · simp only [Chart.tube, Set.mem_setOf_eq, Model.norm_map_normalisedValue_shift (c.pol.nsmul N2) ht hz, normalisedValue_pow, hz, add_mem_tors hz ht, map_pow,
      norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) N2]
  rintro G ⟨m, θ, hθ, e⟩
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (m.le_succ.trans (Nat.le_mul_of_pos_left (m + 1) (Nat.pos_of_ne_zero N2)))
  have := Model.isInt_shift (ι := X.ι) (c.pol.nsmul m.add_one_ne_zero) N0 hN (f := θ * c.θ ^ l)
    (by rw [smul_smul, hl, add_smul]; exact hθ.mul (c.int.pow l))
  rw [smul_comm] at this
  refine ⟨m + 1, _, this, fun z hz => ?_⟩
  replace hz : c.θ (z + t) ≠ 0 := by simpa [Chart.gen, shift_apply, N0] using hz
  simp only [e _ hz, shift_apply, mul_pow, ← Complex.exp_nat_mul, Pi.pow_apply, ← pow_mul, hl, herm_nsmul, Pi.mul_apply]
  rw [mul_div_mul_comm, ← Complex.exp_sub, pow_add _ m, mul_div_mul_right _ _ (pow_ne_zero l hz), sub_eq_zero.2 (by ring)]; simp

theorem exists_params (hL : X.IsLevel L) : ∃ (c : Chart X.ι L) (t : n × X.Φ → (n × X.Φ → ℂ) → ℂ), 0 ∈ c.tube ∧
    (∀ a, c.IsFn (t a) ∧ t a 0 = 0) ∧ LinearIndependent ℂ (fun a => fderiv ℂ (t a) 0) ∧ (∀ z ∈ c.gen, (∀ a, t a z = 0) → z ∈ L) ∧
    ∀ z, 𝐞 z ∈ c.tube → (∀ a, ‖X.ι (t a (𝐞 z))‖ < 1) → X.IsConn L z := by
  obtain ⟨c, t, h0, ht, li, sp⟩ := X.exists_params hL.lat hL.tors ⟨0, map_zero _⟩
  replace sp {m : ℕ} {θ} (h : IsInt X.ι L (m • c.H) θ) := sp c le_rfl le_rfl h0 (θ / c.θ ^ m) ⟨m, θ, h, fun _ _ => rfl⟩
  refine ⟨c, t, h0, ht, li, fun z (hz : c.θ z ≠ 0) h => by_contra fun ne => ?_, fun z hz h => by_contra fun ne => ?_⟩
  · obtain ⟨θ, m, h1, h2⟩ := c.pol.separate (z := z) (w := 0) (by simpa)
    obtain ⟨q, q0, hq⟩ := exists_int hL.tors (c.pol.nsmul (by simp)) m
    obtain ⟨g, -, e⟩ := sp hq
    simpa [h, h1, h2, q0, hz] using e z hz
  obtain ⟨c', h1, -, h2⟩ := X.exists_chart hL {z} {0} ∅ (by simpa) (by simp)
  obtain ⟨m, hm⟩ := Variety.exists_isPol_sub c.pol c'.pol
  obtain ⟨c'', eH, h3⟩ := X.exists_unit_two hL.tors hm {z}
  obtain ⟨b, b1, b2, b3⟩ : ∃ b : Chart X.ι L, b.H = (2 * m) • c.H ∧ 𝐞 z ∈ b.tube ∧ 0 ∉ b.gen :=
    ⟨c'.mul (c'.mul c''), by simp only [Chart.mul, eH]; module, by simp [h1, h3], by simp [show 0 ∉ c'.gen by simpa using h2]⟩
  obtain ⟨g, hg, e⟩ := sp (b1 ▸ b.int)
  specialize e _ (c.tube_subset_gen hz)
  rw [Pi.div_apply, Pi.div_apply, not_not.1 b3, zero_div, zero_add, ← normalizedValue_div (H := (2 * m) • c.H), normalisedValue_pow, ← b1] at e
  have : ‖X.ι (∑ a, g a (𝐞 z) * t a (𝐞 z))‖ < 1 := Finset.sum_induction _ (‖X.ι ·‖ < 1)
    (fun a b ha hb => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)) (by simp) fun a _ => by
      rw [map_mul, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((hg a).norm_le hz) (norm_nonneg _) (h a)
  rw [← e] at this; simp [hz.2, b2.2] at this

theorem exists_local (o : Fin d ≃ n × X.Φ) : ∃ D : ℂ, D ≠ 0 ∧ ∀ a ≠ 0, ∀ x : n → k,
    ∃ (c : Chart X.ι (lat X n a)) (t : Fin d → (n × X.Φ → ℂ) → ℂ), 𝐞 x ∈ c.tube ∧ (∀ j, c.IsFn (t j)) ∧
      (∀ z ∈ c.gen, (∀ j, t j z = 0) → z - 𝐞 x ∈ lat X n a) ∧
      (∀ z, 𝐞 z ∈ c.tube → (∀ j, ‖X.ι (t j (𝐞 z))‖ < 1) → X.IsConn (lat X n a) (z - x)) ∧
      ∀ z, z - 𝐞 x ∈ lat X n a → (∀ j, t j z = 0) ∧
        (of fun i j => fderiv ℂ (t i) z (Pi.single (o j) 1)).det = D / ∏ b : n × X.Φ, b.2.1 a := by
  have hs := X.isLevel_std (n := n)
  obtain ⟨c, t, h0, ht, li, hg, hc⟩ := exists_params hs
  refine ⟨(of fun i j => fderiv ℂ (t i) 0 (Pi.single j 1)).det, fun e => ?_, fun a a0 x => ?_⟩
  · obtain ⟨v, v0, hv⟩ := exists_vecMul_eq_zero_iff.2 e
    exact v0 (funext (Fintype.linearIndependent_iff.1 li v (ContinuousLinearMap.coe_injective <| (Pi.basisFun ℂ _).ext fun j => by
      simpa [vecMul, dotProduct] using congrFun hv j)))
  have hL := isLevel_lat (X := X) (n := n) a0
  obtain ⟨c', g', t', f'⟩ := exists_translate (c.comap (scal X n a⁻¹) (Function.LeftInverse.injective (scal_inv a0)) hL.lat fun _ h => h)
    (neg_mem_tors (hL.tors.ge ⟨x, rfl⟩))
  simp only [← sub_eq_add_neg] at g' t' f'
  replace t' (z) : 𝐞 z ∈ c'.tube ↔ 𝐞 (a⁻¹ • (z - x)) ∈ c.tube := by
    rw [t' _ (hL.tors.ge ⟨z, rfl⟩), ← map_sub]
    simp only [Chart.tube, Chart.comap, Set.mem_setOf_eq, normalizedValue_comp_mulVec, scal_emb, hL.tors, hs.tors, CMTypeData.M, Set.mem_range_self]
  refine ⟨c', fun j z => t (o j) (scal X n a⁻¹ *ᵥ (z - 𝐞 x)), by simpa [t'], fun j => f' (fun z => t (o j) (scal X n a⁻¹ *ᵥ z)) ?_,
    fun z hz h => hg _ ((g' z).1 hz) (o.surjective.forall.2 h), fun z hz h w hw => ?_, fun z hz => ?_⟩
  · obtain ⟨m, θ, h, e⟩ := (ht (o j)).1
    refine ⟨m, fun z => θ (scal X n a⁻¹ *ᵥ z), ?_, fun z hz => e _ hz⟩
    simpa only [Chart.comap, pullbackHermitianForm, Matrix.mul_smul, Matrix.smul_mul] using h.comp (L' := lat X n a) (scal X n a⁻¹) fun _ h => h
  · refine (hc _ ((t' z).1 hz) (o.surjective.forall.2 (by rwa [← scal_emb, map_sub])) w hw).imp fun b e => ?_
    rwa [mem_lat', scal_emb, smul_comm]
  have der : HasFDerivAt (fun w => scal X n a⁻¹ *ᵥ (w - z)) (scal X n a⁻¹).mulVecLin.toContinuousLinearMap z := by
    simp only [mulVec_sub]; exact (scal X n a⁻¹).mulVecLin.toContinuousLinearMap.hasFDerivAt.sub_const _
  have nh : c.gen ∈ 𝓝 (scal X n a⁻¹ *ᵥ (z - z)) := by simpa using c.isAff.isOpen.mem_nhds (c.tube_subset_gen h0)
  have eq (j) : (fun w => t j (scal X n a⁻¹ *ᵥ (w - 𝐞 x))) =ᶠ[𝓝 z] fun w => t j (scal X n a⁻¹ *ᵥ (w - z)) := by
    filter_upwards [der.continuousAt.eventually_mem nh] with w hw
    rw [← sub_add_sub_cancel w z, mulVec_add]
    exact (ht j).1.isReg.periodic (mem_lat'.1 hz) hw ((c.isAff.add_mem_iff (mem_lat'.1 hz)).2 hw)
  refine ⟨fun j => (eq _).self_of_nhds.trans (by simp [ht]), ?_⟩
  rw [div_eq_inv_mul, ← Finset.prod_inv_distrib, ← det_mul_row, ← det_submatrix_equiv_self o]
  congr 1; ext i j
  simp only [of_apply, submatrix_apply]
  rw [((((ht (o i)).1.isReg.analyticAt nh).differentiableAt.hasFDerivAt.comp z der).congr_of_eventuallyEq (eq _)).fderiv,
    sub_self, mulVec_zero, ← smul_eq_mul, ← map_smul, ← Pi.single_smul', ← map_inv₀]
  exact congrArg (fderiv ℂ (t (o i)) 0) (diagonal_mulVec_single _ _ _)

end ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
