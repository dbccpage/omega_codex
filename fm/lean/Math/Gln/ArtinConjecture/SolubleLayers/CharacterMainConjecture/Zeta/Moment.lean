import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.TaylorCoefficients
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Ramified
namespace ArtinSoluble.C.Zeta.MeasureMoments
open Z Filter Topology PowerSeries Iwasawa
variable {p : ℕ} [hp : Fact p.Prime] {W G : Type} [CommRing W] [CA.IsCNL W] [PComplete p W] {x : W →+* Ultra ℂ_[p]}
  (lt : ∀ a, ¬ IsUnit a → ‖x a‖ < 1)
include lt

theorem norm_le (a : W) : ‖x a‖ ≤ 1 := by
  by_contra! h
  have p0 : 0 < ‖x p‖ := by
    rw [map_natCast, ← map_natCast (algebraMap ℂ_[p] _), norm_pos_iff, map_ne_zero]; exact_mod_cast hp.1.ne_zero
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖x p‖) h
  have := lt _ (Ideal.mul_mem_left _ (a ^ n) (PComplete.mem_maximalIdeal p W))
  rw [map_mul, map_pow, norm_mul, norm_pow] at this
  exact this.not_gt ((div_lt_iff₀ p0).1 hn)

variable [Algebra ℤ_[p] W]

theorem map_algebraMap_padicInt (c : ℤ_[p]) : x (algebraMap _ _ c) = ofZp p c := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (lt _ (PComplete.mem_maximalIdeal p W))) fun n => ?_))
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (c.appr_spec n)
  rw [eq_add_of_sub_eq hd]
  simp only [map_add, map_mul, map_pow, map_natCast, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_pow]
  rw [sub_eq_add_neg]
  exact mul_le_of_le_one_right (by positivity) ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (norm_le lt _) ((norm_neg _).trans_le (norm_ofPadicInt_le_one d))))

variable [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFiniteZpModule p G] {B : Base p} {K : LimitField p}
  {π : ℕ → Form} {T : Set (Place p)} {star : Bool} {γ : K.toSubgroup →ₜ* G} (hγ : UnrOut T γ) (l : Dir p G) (n : ℕ)
include hγ

omit lt in
theorem isLimFn : IsLimFn T fun g => ofZp p (Ring.choose (l (γ g)).toAdd n) :=
  hγ.isLimFn.comp (continuous_ofPadicInt.comp ((PadicInt.continuous_choose n).comp (continuous_toAdd.comp l.continuous)))

theorem coeff_ser (s : Seq B K π T) {θ : Iwasawa W G} (m : B.IsMeas star π T x 1 γ θ) :
    x (coeff n (ser (aug W G) l θ)) = B.lim star π T fun g => ofZp p (Ring.choose (l (γ g)).toAdd n) := by
  classical
  refine eq_of_forall_dist_le fun ε e0 => ?_
  have cb (j) (a : Multiplicative ℤ_[p]) : x (coeff j (bin W W a)) = ofZp p (Ring.choose a.toAdd j) := by
    rw [coeff_bin]; exact map_algebraMap_padicInt lt _
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup G, ∀ u ∈ U, ∀ F, ‖x (coeff n (F * (bin W W (l u) - 1)))‖ ≤ ε := by
    have (j : ℕ) : ∀ᶠ a : Multiplicative ℤ_[p] in 𝓝 1, ‖x (coeff j (bin W W a - 1))‖ ≤ ε := by
      filter_upwards [Metric.tendsto_nhds.1 ((continuous_ofPadicInt.comp ((PadicInt.continuous_choose (p := p) j).comp continuous_toAdd)).tendsto 1) ε e0] with a h
      rw [← bin_one (W := W) (p := p), map_sub, map_sub, cb, cb, ← dist_eq_norm]; exact h.le
    obtain ⟨V, a, b, c⟩ := eventually_nhds_iff.1 ((eventually_all_finset (Finset.HasAntidiagonal.antidiagonal n)).2 fun j _ => this j.2)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c
    refine ⟨N.toOpenSubgroup.comap l.toMonoidHom l.continuous, fun u hu F => ?_⟩
    rw [coeff_mul, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e0.le fun j hj => ?_
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le lt _)).trans (a _ (hN hu) j hj)
  obtain ⟨F, hF⟩ : ∃ F : G ⧸ U.toSubgroup → Ultra ℂ_[p], ∀ g : G, ‖F g - ofZp p (Ring.choose (l g).toAdd n)‖ ≤ ε := by
    refine ⟨fun c => x (coeff n (bin W W (l c.out))), fun g => ?_⟩
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
    simpa only [e, map_mul, bin_mul, mul_sub, mul_one, map_sub, ← cb] using hU u u.2 (bin W W (l g))
  have fn := hγ.isLimFn.comp ((isLocallyConstant_mk U).comp F).continuous
  refine (IsUltrametricDist.dist_triangle_max _ (B.lim star π T fun g => F (γ g)) _).trans (max_le ?_ ?_) <;> rw [dist_eq_norm]
  swap
  · exact (congrArg norm (s.sub fn (isLimFn hγ l n))).symm.trans_le
      (s.norm_le (fn.comp₂ (isLimFn hγ l n) (· - ·) continuous_sub) fun g => hF _)
  have := s.lim_eq_sum (star := star) (η := 1) (.const 1) hγ U F
  simp only [← (s.isMeas_iff_coeff (η := 1) (.const 1) hγ).1 m] at this
  simp only [Pi.one_apply, one_mul] at this
  rw [this]; clear this m
  generalize θ = θ'
  revert θ'
  refine measure_induction (p := p) U ?_ ?_ ?_
  · intro a b h k
    refine le_trans (le_of_eq ?_) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k))
    simp [mul_add, Finset.sum_add_distrib, add_sub_add_comm]
  · intro a g
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (norm_le lt a)).trans (hF g))
    rw [← norm_mul, norm_sub_rev, Finset.sum_eq_single (g : G ⧸ U.toSubgroup) (fun c _ h => by simp [h]) (by simp)]
    congr 1; simp [cb]; ring
  · intro a u hu
    have : proj U (of W u) = 1 := by rw [proj_of, (QuotientGroup.eq_one_iff u).2 hu]; rfl
    simpa [this, -proj_of] using hU u hu (ser (aug W G) l a)

end ArtinSoluble.C.Zeta.MeasureMoments
