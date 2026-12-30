import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangFrameFrequencies
import Gln.GaussianModel.AllRanks.Twisted.Lang.PoissonFormula
import Gln.GaussianModel.AllRanks.Twisted.CharacterEquidistribution

namespace Grand.Twisted
open GaussianFoundations Maass Filter Topology 𝔸 Matrix Far Mirror ComplexConjugate Function MeasureTheory
open ZMod (toCircle)
noncomputable section

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] (m : Crossings W n) {K : Set (Fin n → 𝔸)} {f : (Fin n → 𝔸) → Circle → ℝ} {δ : ℝ}

theorem integral_harmonics (a b : ℝ) (ν κ : ℂ) (θ : Circle) :
    ∫ z, (a + (ν * conj ((z * θ : Circle) : ℂ)).re) * (b + (κ * conj ((z * θ : Circle) : ℂ)).re) ∂phases = a * b + (κ * conj ν).re / 2 := by
  let F (z : Circle) := (a + (ν * conj (z : ℂ)).re) * (b + (κ * conj (z : ℂ)).re)
  obtain ⟨i, e⟩ : ∃ i : Circle, (i : ℂ) = .I := ⟨⟨.I, by simp [Submonoid.unitSphere]⟩, rfl⟩
  have h z : ∑ k : Fin 4, F (z * i ^ k.1) = 4 * (a * b + (κ * conj ν).re / 2) := by
    have := z.normSq_coe
    rw [Complex.normSq_apply] at this
    simp [F, Fin.sum_univ_four, e, pow_succ]; linear_combination 2 * (κ.re * ν.re + κ.im * ν.im) * this
  have := integral_finsetSum (μ := phases) .univ (f := fun (k : Fin 4) z => F (z * i ^ k.1)) fun _ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  simp [h, integral_mul_right_eq_self F] at this
  exact (integral_mul_right_eq_self F θ).trans (by simp [← this])

theorem eventually_toCircle {U : Set Circle} (u : U ∈ 𝓝 1) : ∀ᶠ i in m.𝒰, ∀ z, ∃ k : ZMod (m.p i), z * toCircle k ∈ U := by
  obtain ⟨ε, p, h⟩ := Metric.eventually_nhds_iff.1 (Real.continuous_fourierChar.tendsto' 0 1 (by simp) u)
  filter_upwards [m.tendsto_p.eventually_gt_atTop ε⁻¹] with i l z
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  have q : (0 : ℝ) < (m.p i : ℕ) := (inv_pos.2 p).trans l
  refine ⟨(-⌊x / (2 * Real.pi) * (m.p i : ℕ)⌋ : ℤ), ?_⟩
  convert h (y := Int.fract (x / (2 * Real.pi) * (m.p i : ℕ)) / (m.p i : ℕ)) (by
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]; grw [Int.fract_lt_one]; simpa using (inv_lt_of_inv_lt₀ p l).le) using 1
  exact Circle.ext (by rw [Circle.coe_mul, ZMod.toCircle_intCast, Real.fourierChar_apply, Circle.coe_exp, ← Complex.exp_add, Int.fract]; push_cast; congr 1
                       have := NeZero.ne ((m.p i : ℕ) : ℂ); field_simp; ring)

omit [NeZero n] in
theorem eventually_uniform (c : Continuous ↿f) (k : IsCompact K) (p : 0 < δ) :
    ∀ᶠ y : _ × Circle in 𝓝 (0, 1), ∀ u ∈ K, ∀ z, |f (u + y.1) (z * y.2) - f u z| < δ :=
  ((k.prod isCompact_univ).eventually_forall_of_forall_eventually (P := fun (y x : _ × Circle) => |f (x.1 + y.1) (x.2 * y.2) - f x.1 x.2| < δ) fun x _ =>
    (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_lt_const p).mono fun _ h u m z => h (u, z) ⟨m, trivial⟩

theorem tendsto_plane (c : Continuous ↿f) (k : IsCompact K) (s : ∀ z, support (f · z) ⊆ K) :
    Tendsto (fun i => (∑ b : ZMod (m.p i) × ZMod (m.p i), orders (m.c i) (f · (toCircle b.2)) b.1) / (m.p i : ℕ) / density (m.c i).g) m.𝒰 (𝓝 (∫ u, ∫ z, f u z ∂phases)) := by
  have s' : support (fun u => ∫ z, f u z ∂phases) ⊆ K := support_subset_iff'.2 fun u n => by simp [support_subset_iff'.1 (s _) u n]
  let F : ContinuousProfile n := ⟨⟨_, by simpa using continuous_parametric_integral_of_continuous (μ := phases) c isCompact_univ⟩, .of_support_subset_isCompact k s'⟩
  refine ((tendsto_finsum F).comp m.tendsto_g).congr_dist (Metric.tendsto_nhds.2 fun ε p => ?_)
  obtain ⟨D, d⟩ := Mirror.exists_card_le k
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt p D
  filter_upwards [m.tendsto_g.eventually d, eventually_toCircle m (((Continuous.prodMk_right 0).tendsto 1).eventually (eventually_uniform c k q))] with i d h
  have r := density_pos (m.c i).g
  have P : (0 : ℝ) < (m.p i : ℕ) := mod_cast (m.p i).2.pos
  have e z := orders_eq_sum (m.c i) (f := (f · z)) (S := (finite_address (m.c i).g k).toFinset) fun _ n => (Set.Finite.mem_toFinset _).2 (s z n)
  simp only [Fintype.sum_prod_type_right, e, Finset.sum_fiberwise, Function.comp_apply, dist_zero_right, Real.norm_of_nonneg dist_nonneg]
  rw [finsum_eq_sum_of_support_subset_of_finite _ (fun _ n => by exact s' n) (finite_address (m.c i).g k), Finset.sum_comm, Finset.sum_div _ _ ((m.p i : ℕ) : ℝ), Real.dist_eq,
    ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos r]
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ δ fun t n => ?_, nsmul_eq_mul, mul_div_right_comm, d]
  · exact lt
  replace n := (Set.Finite.mem_toFinset _).1 n
  rw [Set.mem_preimage] at n
  generalize address _ t = u at n
  have j (k : ZMod (m.p i)) : Integrable (fun z => f u (z * toCircle k)) phases := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have := norm_integral_le_of_norm_le_const (μ := phases) (C := (m.p i : ℕ) * δ) (f := fun z => ∑ k : ZMod (m.p i), f u (z * toCircle k) - ∑ k : ZMod (m.p i), f u (toCircle k))
    (.of_forall fun z => by
      obtain ⟨a, h⟩ := h z
      rw [← Equiv.sum_comp (.addLeft a), ← Finset.sum_sub_distrib]
      exact (norm_sum_le_of_le _ (n := fun _ => δ) fun k _ => by simpa [AddChar.map_add_eq_mul, mul_comm (toCircle k), mul_assoc] using (h u n (toCircle k)).le).trans (by simp))
  rw [integral_sub (integrable_finsetSum _ fun k _ => j k) (integrable_const _), integral_finsetSum _ fun k _ => j k] at this
  rw [sub_div' P.ne', abs_div, abs_of_pos P, div_le_iff₀' P, mul_comm (F u)]
  simpa [integral_mul_right_eq_self (f u), F] using this

theorem eventually_distinct (k : IsCompact K) : ∀ᶠ i in m.𝒰, Set.InjOn (res (m.p i) (m.c i).α) (address (m.c i).g ⁻¹' K) :=
  let ⟨B, h⟩ := (Crossing.eventually_injOn k).exists; (m.apart B).mono fun _ a => h _ _ a.1

theorem eventually_unit {N : ℕ} (z : N ≠ 0) : ∀ᶠ i in m.𝒰, (N : ZMod (m.p i)) ≠ 0 := (m.tendsto_p.eventually_gt_atTop N).mono fun _ => Mirror.natCast_ne_zero z

omit [NeZero n] in
theorem PhaseProfile.exists_compact (χ : PhaseProfile (Addr n)) : ∃ K, IsCompact K ∧ ∀ z, support (fun u : Fin n → 𝔸 => χ (shift u) z) ⊆ K :=
  let ⟨B, h⟩ := χ.bounded; ⟨_, B.hasCompactSupport.comp_homeomorph shift, fun z _ n => subset_tsupport _ fun e => n (((h _ z).trans_eq e).antisymm (by simp))⟩

theorem eventually_lines {S : Set (PhaseProfile (Addr n))} (s : S.Finite) (p : 0 < δ) : ∃ N ∈ 𝓝 0, ∀ᶠ ξ in cocompact _, ∀ᶠ i in m.𝒰, ∀ k : ZMod (m.p i),
    ∃ b : ZMod (m.p i), ∀ χ ∈ S, ∀ j l,
    tw (address (m.c i).h l) - ξ ∈ N → orders (m.c i) ((χ.profileAtFrequency (shift ξ)).lower δ <| shift ·) j ≤
      orders (m.c i) (fun u => χ (shift u) (toCircle (k + res (m.p i) (m.c i).π l * (j + b)))) (j + b) := by
  choose K k sub using PhaseProfile.exists_compact (n := n)
  let e : 𝕋 →+ Additive Circle := QuotientAddGroup.lift _ psi.toAddMonoidHom fun _ ⟨q, h⟩ => h ▸ psi_algebraMap q
  have ph x : (e (phase x)).toMul = psi x := rfl
  have ce : Continuous fun ϑ => (e ϑ).toMul := isOpenQuotientMap_phase.isQuotientMap.continuous_iff.2 continuous_psi
  obtain ⟨N, u, h⟩ := m.eventually_follows (s.isCompact_biUnion fun χ _ => k χ) (((continuous_id.prodMap ce).tendsto' 0 (0, 1) (by simp [Prod.map])).eventually
    (s.eventually_all.2 fun χ _ => eventually_uniform (f := fun u => χ (shift u)) (by fun_prop) (k χ) p))
  refine ⟨tw ⁻¹' N, continuous_tw.tendsto' 0 0 (map_zero _) u, (Tendsto.eventually (f := tw) tw.toHomeomorph.map_cocompact.le h).mono fun ξ h => ?_⟩
  filter_upwards [h, s.eventually_all.2 fun χ _ => eventually_distinct m (k χ)] with i h inj a
  obtain ⟨b, -, h⟩ := h a
  refine ⟨res _ (m.c i).α b, fun χ x j l near => ?_⟩
  obtain z | ne := eq_or_ne (orders (m.c i) ((χ.profileAtFrequency (shift ξ)).lower δ <| shift ·) j) 0
  · exact z.trans_le (orders_nonneg _ (by simp) _)
  have low u (n : (χ.profileAtFrequency (shift ξ)).lower δ (shift u) ≠ 0) : u ∈ K χ := sub χ (psi (tw ξ ⬝ᵥ u)) fun e => n (by simp at e; simp [e])
  obtain ⟨t, z, rfl⟩ := exists_of_orders _ ne
  obtain ⟨add, h⟩ := h t (Set.mem_biUnion x (low _ z))
  replace h := (abs_lt.1 (h l (by simpa using near) χ x _ (low _ z) (psi (tw ξ ⬝ᵥ address (m.c i).g t)))).1
  simp only [Prod.map, id, map_sub, toMul_sub, angle, ph, mul_div_cancel, ← map_add, psi_pole (p := m.p i) (N := 1) (by simp) (.val ..)] at h
  simp [p.le] at z
  rw [← add, orders_res _ (inj χ x) low (low _ (by simpa [p.le])), orders_res _ (inj χ x) (sub χ _) (sub χ _ (ne_of_gt ((sub_pos.2 z).trans (by simpa [neg_add_eq_sub] using lt_sub_iff_add_lt.1 h))))]
  simp [p.le, -map_add]; linarith

end
end Grand.Twisted
