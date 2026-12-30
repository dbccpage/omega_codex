import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.Congruence
import Gln.GaussianModel.AllRanks.ShtukaField.GenericDirections
import Mathlib.Analysis.Matrix.Normed

namespace Grand.Far
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix
open scoped NumberField
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n N N₀ : ℕ} {ε : ℝ} {g g' : GL (Fin n) 𝔸}

theorem _root_.Filter.Eventually.recedingFilter_near {P : GL (Fin n) 𝔸 → Prop} (h : ∀ᶠ g in recedingFilter n, P g) :
    ∀ᶠ g in recedingFilter n, ∀ᶠ g' in comap Units.val (𝓝 g.1), P g' := by
  obtain ⟨U, m, l⟩ := hasBasis_recedingFilter.eventually_iff.1 h
  obtain ⟨V, v, U', u, sub⟩ := mem_nhds_prod_iff.1 (Continuous.tendsto' (f := fun q : Matrix (Fin n) (Fin n) 𝔸 × _ => q.1 *ᵥ q.2) (by fun_prop) (1, 0) 0 (by simp) m)
  refine (eventually_dense u).mono fun g d => (((continuous_mul_const g⁻¹.1).tendsto' g.1 1 g.mul_inv).comp tendsto_comap).eventually_mem v |>.mono fun g' k => ?_
  exact l fun x => (d ((g * g'⁻¹).1 *ᵥ x)).imp fun t a => by simpa [address_apply, mulVec_sub, mul_assoc, -coe_units_inv] using @sub (_, _) ⟨k, a⟩

theorem exists_refines_of_near (int : finiteGL g ∈ integralGL _) (re : realGL g' = realGL g) (near : ∀ i j, ((finiteGL g').1 - (finiteGL g).1) i j ∈ multiples N) :
    ∃ (γ : GL (Fin n) ℚ) (M : Matrix (Fin n) (Fin n) ℤ), M.map (↑) = γ⁻¹.1 ∧ Refines N M g (g' * ratGL γ) := by
  obtain ⟨γ, m⟩ := exists_mul_mem_integralGL (finiteGL g')
  rw [← map_mul] at m
  choose D d using fun i j => (algebraMap_mem_Zhat (q := γ⁻¹.1 i j)).1 <| show (finiteGL (ratGL γ⁻¹)).1 i j ∈ _ by
    rw [show ratGL γ⁻¹ = (g' * ratGL γ)⁻¹ * g' by simp, map_mul, map_inv, Units.val_mul, mul_apply]
    exact sum_mem fun l _ => mul_mem ((mem_integralGL.1 (inv_mem m)).1 i l)
      (by simpa using add_mem (mem_multiples_one.1 (multiples_le_of_dvd (one_dvd N) (near l j))) ((mem_integralGL.1 int).1 l j))
  have a : (of D).map (↑) = (realGL (ratGL γ⁻¹)).1 := by generalize γ⁻¹ = δ at d; ext; simp [realGL, ratGL, ← d]
  have b : (of D).map (↑) = (finiteGL (ratGL γ⁻¹)).1 := by generalize γ⁻¹ = δ at d; ext; simp [finiteGL, ratGL, ← d]
  refine ⟨γ, of D, Matrix.ext d, int, m, ?_, ?_⟩
  · rw [a, ← Units.val_mul, ← map_mul, map_inv, mul_inv_cancel_right, re]
  · rwa [b, ← Units.val_mul, ← map_mul, map_inv, mul_inv_cancel_right]

theorem count_smul_eq (t : FarTest L n) {a : Qbar} (z : a ≠ 0) (α) : FarPoint.count W ⟨g, a • α⟩ t = FarPoint.count W ⟨g, α⟩ t :=
  SameCounts.of_alike _ (T := FarPoint.model W ⟨g, α⟩) (T' := FarPoint.model W ⟨g, a • α⟩) (fun w => by
    unfold FarPoint.model; exact FarPoint.alike_smul ⟨g, α⟩ ((levels W).frame (w * density g)).toActs (w := w) (l := id) z (by simp) (by simp) (by simp)) t

variable [HasField n]

theorem sum_mulVec_mul (A : Matrix (Fin n) (Fin n) ℚ) (v) (α : Fin n → Fld n) : ∑ i, (A *ᵥ v) i * α i = ∑ i, v i * (α ᵥ* A.map (↑)) i := by
  simp only [mulVec, vecMul, dotProduct, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp; ring)

theorem exists_fieldCyclic {𝔭 : FPrime (Fld n)} {γ : GL (Fin n) ℚ} {M : Matrix (Fin n) (Fin n) ℤ} (e : M.map (↑) = γ⁻¹.1) (α : Fin n → 𝓞 (Fld n)) {v}
    (co : ¬(𝔭.p : ℕ) ∣ N₀) (m : ratToFinite v ∈ lattice _ (N₀ : ℚ)⁻¹) (l : M.det.natAbs < 2 * ‖𝔭.hom (∑ i, (γ.1 *ᵥ v) i * (α i : Fld n))‖) :
    ∃ q α', FCyclic 𝔭 q M α α' ∧ intDir α' = (q : Qbar) • intDir α ᵥ* γ.1.map (↑) := by
  have z : M.det.natAbs ≠ 0 := fun h => γ⁻¹.det_ne_zero (by rw [← e, ← Int.cast_det]; simpa using h)
  obtain ⟨B, b⟩ : ∃ B : Matrix (Fin n) (Fin n) ℤ, B * M = M.det.natAbs • 1 := let ⟨u, h⟩ := Int.associated_natAbs M.det
    ⟨u.1 • M.adjugate, by rw [smul_mul, adjugate_mul, smul_smul, mul_comm, h, natCast_zsmul]⟩
  generalize det : M.det.natAbs = q at *
  have mul (R : Type) [CommRing R] : (B.map (↑) * M.map (↑) : Matrix _ _ R) = q • 1 := by
    simpa only [map_mul, map_nsmul, map_one] using! congrArg (Int.castRingHom R).mapMatrix b
  have val (i j : Fin n) : (B i j : ℚ) = q * γ.1 i j := by
    have := mul ℚ
    rw [e, Units.mul_inv_eq_iff_eq_mul, smul_one_mul] at this
    exact (congrFun₂ this i j).trans (nsmul_eq_mul q (γ.1 i j))
  have new (j : Fin n) : ((α ᵥ* B.map (↑)) j : Fld n) = q * ((fun i => (α i : Fld n)) ᵥ* γ.1.map (↑)) j := by
    simp only [vecMul, dotProduct, Finset.mul_sum, map_apply, NumberField.RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul, map_intCast]
    exact Finset.sum_congr rfl fun i _ => by rw [← Rat.cast_intCast, val]; push_cast; ring
  have site : ∑ i, v i * ((α ᵥ* B.map (↑)) i : Fld n) = q * ∑ i, (γ.1 *ᵥ v) i * (α i : Fld n) := by
    simp only [sum_mulVec_mul, new, Finset.mul_sum, mul_left_comm]
  have int := 𝔭.mem_ring.1 (site ▸ site_mem_ring (α ᵥ* B.map (↑)) co m)
  generalize ∑ i, (γ.1 *ᵥ v) i * (α i : Fld n) = s at *
  obtain ⟨k, power⟩ : ∃ k, q = (𝔭.p : ℕ) ^ k := by
    obtain ⟨k, r, h, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z _ 𝔭.p.2.ne_one
    have pos : (0 : ℝ) < (𝔭.p : ℕ) ^ k := pow_pos (Nat.cast_pos.2 𝔭.p.2.pos) k
    have : ‖𝔭.hom s‖ ≤ (𝔭.p : ℕ) ^ k := by simpa [Padic.norm_natCast_eq_one_iff.2 (𝔭.p.2.coprime_iff_not_dvd.2 h), inv_mul_le_one₀ pos] using int
    have : r < 2 := by rify at l ⊢; nlinarith
    exact ⟨k, by rw [show r = 1 by have := right_ne_zero_of_mul z; omega, mul_one]⟩
  refine ⟨q, α ᵥ* B.map (↑), ⟨⟨k, power⟩, det, by rw [vecMul_vecMul, mul, vecMul_smul, vecMul_one], ?_⟩, funext fun j => by rw [intDir, new]; simp [vecMul, dotProduct]⟩
  by_contra! h
  have : ‖𝔭.hom (q * s)‖ ≤ 2⁻¹ := by
    rw [← site, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [map_mul, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (𝔭.mem_ring.1 (by simpa [Pi.single_apply] using site_mem_ring (Pi.single i (1 : 𝓞 (Fld n))) co m))).trans ?_
    refine ((Padic.norm_le_pow_iff_norm_lt_pow_add_one _ (-1)).2 (by simpa using 𝔭.res_eq_zero.1 (h i))).trans ?_
    rw [_root_.zpow_neg_one]; exact inv_anti₀ two_pos (mod_cast 𝔭.p.2.two_le)
  rw [map_mul, norm_mul, show ‖𝔭.hom q‖ = (q : ℝ)⁻¹ by simp [power], inv_mul_le_iff₀ (by positivity)] at this
  linarith

theorem eventually_count_finite (t : FarTest L n) (pos : 0 < ε) : ∀ᶠ g in recedingFilter n, ∀ (α : Fin n → Fld n) K, IsCompact K →
    ∀ᶠ z : _ × FPrime (Fld n) in comap Units.val (𝓝 g.1) ×ˢ cofinite, realGL z.1 = realGL g → ∀ v, finite (address z.1 v) ∈ K →
      density z.1 < 2 * ‖z.2.hom (∑ i, v i * α i)‖ * density g → FarPoint.count W ⟨z.1, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ t ≤ FarPoint.count W ⟨g, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ t + ε := by
  obtain ⟨N, z, h⟩ := (divisible_ne_zero.and (eventually_count_refine W t pos)).exists
  filter_upwards [h.recedingFilter_rat] with g h α K k
  obtain ⟨δ, int⟩ := exists_mul_mem_integralGL (finiteGL g)
  obtain ⟨N₀, z₀, den, whole⟩ := (divisible_ne_zero.and ((eventually_subset_lattice k).and (eventually_all.2 fun i => eventually_isIntegral ((α ᵥ* δ.1.map (↑)) i)))).exists
  obtain ⟨β, b⟩ : ∃ β : Fin n → 𝓞 (Fld n), ∀ i, (β i : Fld n) = N₀ * (α ᵥ* δ.1.map (↑)) i := ⟨fun i => ⟨_, whole i⟩, fun _ => rfl⟩
  have same (g : GL (Fin n) 𝔸) : FarPoint.count W ⟨g * ratGL δ, intDir β⟩ t = FarPoint.count W ⟨g, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ t := by
    rw [← FarPoint.count_mul_rat W ⟨g, _⟩ δ, ← count_smul_eq W t (Nat.cast_ne_zero.2 z₀) (_ ᵥ* _)]
    congr 2; ext i; rw [intDir, b]; simp [vecMul, dotProduct]
  have near : ∀ᶠ X in 𝓝 g.1, ∀ i j, ((X * (ratGL δ).1 - g.1 * (ratGL δ).1 : Matrix _ _ 𝔸) i j).2 ∈ multiples N := eventually_all.2 fun i => eventually_all.2 fun j =>
    (continuous_snd.comp (.matrix_elem (by fun_prop) i j)).continuousAt.eventually_mem ((isOpen_multiples (Nat.cast_ne_zero.2 z)).mem_nhds (by simp))
  filter_upwards [(tendsto_comap.eventually near).prod_mk ((h δ β).and (FPrime.tendsto_p.eventually_gt_atTop N₀))]
  rintro ⟨g', 𝔭⟩ ⟨near, h, large⟩ re v m l
  have co := Nat.not_dvd_of_pos_of_lt z₀.bot_lt large
  obtain ⟨γ, M, e, r⟩ := exists_refines_of_near (g := g * ratGL δ) (g' := g' * ratGL δ) (N := N) (by rwa [map_mul]) (by simpa using re) near
  obtain ⟨v, rfl⟩ := ((mulVec_surjective_iff_isUnit.2 δ.isUnit).comp (mulVec_surjective_iff_isUnit.2 γ.isUnit)) v
  replace m := den _ m
  rw [Function.comp_apply, ← address_mul_rat, ← address_mul_rat, finite_address_eq, integralGL_mem_iff r.2] at m
  obtain ⟨q, β', c, e⟩ := exists_fieldCyclic e β co m <| by
    have : density g' = M.det.natAbs * density g := by simpa [density] using r.density_eq
    rw [Function.comp_apply, sum_mulVec_mul, this, mul_lt_mul_iff_left₀ (density_pos g)] at l
    simp only [b, mul_left_comm _ (N₀ : Fld n), ← Finset.mul_sum]
    rwa [map_mul, norm_mul, map_natCast, Padic.norm_natCast_eq_one_iff.2 (𝔭.p.2.coprime_iff_not_dvd.2 co), one_mul]
  have := h r c
  rwa [e, count_smul_eq W t (Nat.cast_ne_zero.2 c.pos.ne'), FarPoint.count_mul_rat W ⟨g' * ratGL δ, _⟩, same, same] at this

open scoped Norms.Operator in
omit [HasField n] in
theorem tendsto_realGL_near (g : GL (Fin n) 𝔸) : Tendsto realGL (comap Units.val (𝓝 g.1)) (𝓝 (realGL g)) :=
  Units.isOpenEmbedding_val.tendsto_nhds_iff.2 (((continuous_id.matrix_map continuous_fst).tendsto g.1).comp tendsto_comap)

theorem eventually_count_step (t : FarTest L n) (pos : 0 < ε) : ∀ᶠ g in recedingFilter n, ∀ (α : Fin n → Fld n) K, IsCompact K →
    ∀ᶠ z : _ × FPrime (Fld n) in comap Units.val (𝓝 g.1) ×ˢ cofinite, ∀ v, finite (address z.1 v) ∈ K →
      density z.1 < 3 / 2 * ‖z.2.hom (∑ i, v i * α i)‖ * density g → FarPoint.count W ⟨z.1, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ t ≤ FarPoint.count W ⟨g, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ t + ε := by
  obtain ⟨V, v, S, s, near⟩ := eventually_prod_iff.1 (eventually_count_near W t (half_pos pos))
  filter_upwards [s.recedingFilter_near, eventually_count_finite W t (half_pos pos)] with g s fine α K k
  let h (g' : GL (Fin n) 𝔸) := joinGL (realGL g * (realGL g')⁻¹) 1
  have one : Tendsto h (comap Units.val (𝓝 g.1)) (𝓝 1) :=
    ((continuous_joinGL (g := fun A => realGL g * A⁻¹) (k := fun _ => 1) (by fun_prop) continuous_const).tendsto' _ _ (by simp)).comp (tendsto_realGL_near g)
  have move : Tendsto (fun g' => h g' * g') (comap Units.val (𝓝 g.1)) (comap Units.val (𝓝 g.1)) :=
    tendsto_comap_iff.2 (by simpa [Function.comp_def] using ((Units.continuous_val.tendsto _).comp one).mul (tendsto_comap (f := Units.val) (x := 𝓝 g.1)))
  filter_upwards [(move.prodMap tendsto_id).eventually (fine α K k), s.prod_inl _, (one.eventually v).prod_inl _,
    (((continuous_density.tendsto _).comp one).eventually_lt_const (u := 4 / 3) (by norm_num)).prod_inl _]
  rintro ⟨g', 𝔭⟩ fine s small dense v m l
  have := fine (by simp [h]) v (by simpa [finite_address_eq, h] using m)
    ((density_mul ..).trans_lt ((mul_lt_mul'' dense l (density_pos _).le (density_pos _).le).trans_eq (by simp only [Prod.map_apply, id]; ring)))
  have near := neg_lt_of_abs_lt (near small s (embeddingInAlgebraicClosure₂ n <| α ·))
  dsimp only [Prod.map_apply] at this near ⊢; linarith

theorem eventually_leastCount_step (t : FarTest L n) (pos : 0 < ε) : ∀ᶠ g in recedingFilter n, ∀ β : Fin n → Fld n, (embeddingInAlgebraicClosure₂ n <| β ·) ∈ linearAt g → ∀ K, IsCompact K →
    ∀ᶠ z : _ × FPrime (Fld n) in comap Units.val (𝓝 g.1) ×ˢ cofinite, linearAt z.1 = linearAt g → ∀ v, finite (address z.1 v) ∈ K →
      density z.1 < 3 / 2 * ‖z.2.hom (∑ i, v i * β i)‖ * density g → leastCount W t z.1 ≤ leastCount W t g + ε := by
  filter_upwards [eventually_count_step W t (half_pos pos)] with g step β lin K k
  obtain ⟨α, mem, good⟩ := exists_int ((directions_mem g).and (directions_count_lt W t g (half_pos pos)))
  obtain ⟨c, z, good'⟩ := ((eventually_cofinite_ne 0).and ((embeddingInAlgebraicClosure₂ n).injective.tendsto_cofinite.eventually (lineOpen_count_lt W t g _ _ good (embeddingInAlgebraicClosure₂ n <| β ·)))).exists
  filter_upwards [step (α ·) K k, step (fun i => α i + c * β i) K k, (FPrime.eventually_norm z).prod_inr _]
  rintro ⟨g', 𝔭⟩ a b unit e v m l
  have r := density_pos g
  have : ‖𝔭.hom (∑ i, v i * β i)‖ ≤ max ‖𝔭.hom (∑ i, v i * (α i + c * β i))‖ ‖-𝔭.hom (∑ i, v i * (α i : Fld n))‖ := by
    refine le_of_eq_of_le ?_ (IsUltrametricDist.norm_add_le_max ..)
    rw [← one_mul ‖_‖, ← unit, ← norm_mul, ← map_mul, ← map_neg, ← map_add]; congr 2
    simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  obtain h | h := le_max_iff.1 this
  · have s : (fun i => embeddingInAlgebraicClosure₂ n (α i + c * β i)) = intDir α + embeddingInAlgebraicClosure₂ n c • (embeddingInAlgebraicClosure₂ n <| β ·) := by ext; simp
    replace b := b v m (l.trans_le (by gcongr))
    rw [s] at b
    exact (FarPoint.leastCount_le W ⟨g', _⟩ t (e.ge (add_mem mem (Submodule.smul_mem _ _ lin)))).trans (b.trans (by linarith))
  · rw [norm_neg] at h
    exact (FarPoint.leastCount_le W ⟨g', _⟩ t (e.ge mem)).trans ((a v m (l.trans_le (by gcongr))).trans (by linarith))

end Grand.Far
