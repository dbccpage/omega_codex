import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Iwasawa.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
open Filter Topology Function
noncomputable section
namespace ArtinSoluble.L.Blk.BlockVolumeForm
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R : Type}

variable (K) in
theorem nonempty_iwasawaVolumeForm [HasQuad K] (hp : p ≠ 2) : Nonempty (IwasawaVolumeForm K) := ⟨IwAux.iwasawaVolumeForm₂ K⟩

lemma _root_.ArtinSoluble.L.Blk.IwAux.cyc_eq (w : weil K) :
    ((cyc w.1 : ℤ_[p]) : ℚ_[p]) = Algebra.norm ℚ_[p] (recip w : K) * (p : ℚ_[p]) ^ (-(Algebra.norm ℚ_[p] (recip w : K)).valuation) := by
  have p0 := zpow_ne_zero (deg w.1) (NeZero.ne (p : ℚ_[p]))
  have v := PadicInt.valuation_mul (cyc w.1).ne_zero (cyc w.1)⁻¹.ne_zero
  rw [Units.mul_inv, PadicInt.valuation_one] at v
  rw [algNorm_recip, Padic.valuation_mul (by simp) p0, PadicInt.valuation_coe, Nat.eq_zero_of_add_eq_zero_right v.symm]; simp [p0]

lemma _root_.ArtinSoluble.L.Blk.IwAux.exists_compact [NormedCommRing R] [IwAux.Good R] (a : Rˣ) {τ : R} (o : IsOfFinOrder τ) (h : IsTopologicallyNilpotent (a.1 - τ)) :
    ∃ U : Subgroup Rˣ, IsCompact (U : Set Rˣ) ∧ a ∈ U := by
  obtain ⟨A, t, x, c⟩ : ∃ A : Subring R, τ ∈ A ∧ a - τ ∈ A ∧ IsCompact (closure (A : Set R)) := by
    refine ⟨.closure {τ, a - τ}, Subring.subset_closure (.inl rfl), Subring.subset_closure (.inr rfl),
      (IwAux.Good.cpt _ (o.finite_powers.isCompact.mul (Tendsto.isCompact_insert_range h))).of_isClosed_subset isClosed_closure
      (closure_mono fun x m => AddSubgroup.closure_mono (fun y m => ?_) (Subring.mem_closure_iff.1 m))⟩
    obtain ⟨i, j, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).1 m
    exact Set.mul_mem_mul ⟨i, rfl⟩ (.inr ⟨j, rfl⟩)
  refine ⟨A.topologicalClosure.toSubmonoid.units, Submonoid.units_isCompact c, subset_closure (by simpa using add_mem t x : a.1 ∈ A), ?_⟩
  obtain ⟨m, m0, e⟩ := o.exists_pow_eq_one
  have l := (Tendsto.const_sub 1 h).const_mul a⁻¹.1
  rw [sub_zero, mul_one] at l
  refine mem_closure_of_frequently_of_tendsto (s := (A : Set R)) (frequently_atTop.2 fun n => ⟨m * (2 * n), by nlinarith, ?_⟩) l
  obtain ⟨y, k⟩ := sub_dvd_pow_sub_pow (⟨_, t⟩ : A) (-⟨_, x⟩) (m * (2 * n))
  have k : τ ^ (m * (2 * n)) - (-(a - τ)) ^ (m * (2 * n)) = (τ - -(a - τ)) * y := congrArg Subtype.val k
  rw [Even.neg_pow (by simp), pow_mul τ, e, one_pow] at k
  simp [k]

theorem isGal_of_frob [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {δ : Kˣ →ₜ* Rˣ} {Φ : weil K} (hΦ : IsFrob Φ) {τ : Unr p} (hτ : IsOfFinOrder τ)
    (h : IsTopologicallyNilpotent ((δ (recip Φ) : R) - algebraMap _ R τ)) : IsGal δ := by
  have := Coef.ultra p (R := R)
  have := IwAux.GoodRing.good p (R := R)
  obtain ⟨U, c, m⟩ := IwAux.exists_compact (δ (recip Φ)) ((algebraMap (Unr p) R).toMonoidHom.isOfFinOrder hτ) h
  have cδ : Continuous fun w : inertia K => δ (recip ⟨w.1, w.2.1⟩) := δ.continuous.comp (recip.continuous.comp (continuous_subtype_val.subtype_mk _))
  obtain ⟨T, _, mem⟩ : ∃ T : Subgroup Rˣ, CompactSpace T ∧ ∀ u, δ u ∈ T := by
    refine ⟨δ.toMonoidHom.range.topologicalClosure, isCompact_iff_compactSpace.1 (((isCompact_range cδ).mul c).closure_of_subset ?_), fun u => subset_closure ⟨u, rfl⟩⟩
    rintro _ ⟨u, rfl⟩
    obtain ⟨w, rfl⟩ := recip_surjective u
    obtain ⟨n, e⟩ := hΦ.2 w
    refine ⟨δ (recip (w / Φ ^ n)), ⟨⟨(w / Φ ^ n).1, (w / Φ ^ n).2, ?_⟩, rfl⟩, _, U.zpow_mem m n, by simp⟩
    change degHom (w.1 / Φ.1 ^ n) = 1
    rw [map_div, map_zpow, div_eq_one]; exact Multiplicative.toAdd.injective (e.trans (Int.toAdd_zpow ..).symm)
  have : TotallyDisconnectedSpace Rˣ := ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨χ, e⟩ := onUnits_surjective (K := K) (G := T) ⟨δ.toMonoidHom.codRestrict T mem, δ.continuous.subtype_mk _⟩
  exact ⟨.comp ⟨T.subtype, continuous_subtype_val⟩ χ, fun w => congrArg Subtype.val ((onUnits_recip χ w).symm.trans (DFunLike.congr_fun e _))⟩

theorem noEps_of_near [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {δ : Kˣ →ₜ* Rˣ} (h : Near 2 δ) : NoEps δ := by
  have := Coef.complete p (R := R)
  obtain ⟨w, e⟩ := recip_surjective (K := K) (.mk0 (p + 1) (Nat.cast_add_one_ne_zero p))
  obtain ⟨m, hm⟩ := sub_one_dvd_pow_sub_one (p + 1 : ℤ_[p]) (Module.finrank ℚ_[p] K)
  have c : (cyc w.1).1 = 1 + p * m := by
    have n := IwAux.cyc_eq w
    rw [e, Units.val_mk0, show (p + 1 : K) = algebraMap ℚ_[p] K (p + 1 : ℕ) by simp, Algebra.norm_algebraMap, Padic.valuation_pow, Padic.valuation_natCast,
      padicValNat.eq_zero_of_not_dvd (by simp [(Fact.out : p.Prime).ne_one])] at n
    rw [add_sub_cancel_right] at hm; rw [← hm]; exact PadicInt.ext (by simpa using n)
  obtain ⟨m, le, s⟩ : ∃ m : R, ‖m‖ ≤ 1 ∧ subEps δ w = tOf δ - p * m := ⟨IwAux.zp p R m, Coef.norm_le _, by
    change _ - IwAux.zp p R (cyc w.1) = _; rw [c, e, tOf]; simp [sub_sub]⟩
  obtain ⟨x, hx⟩ := (h.unit.pow 2).dvd (a := (p : R))
  obtain ⟨C, b⟩ := h.bdd.exists_norm_le
  obtain ⟨n, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := p * (m * m))
    ((norm_mul_le_of_le le_rfl (norm_mul_le_of_le le le)).trans_lt (by simpa using Coef.norm_p (p := p) (R := R)))).zero_mul_isBoundedUnder_le (g := (x ^ ·))
    (isBoundedUnder_of ⟨C, fun n => b _ (Submonoid.pow_mem _ (Submonoid.subset_closure (.inl hx.symm)) n)⟩)).eventually_mem (Metric.ball_mem_nhds 0 one_pos)).exists
  rw [← mul_pow, mem_ball_zero_iff] at l
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨w, rfl⟩) (isUnit_of_dvd_unit ⟨1 + tOf δ * x * m, by rw [s, hx]; ring⟩
    (h.unit.mul (isUnit_of_dvd_unit (one_sub_dvd_one_sub_pow _ n) (isUnit_one_sub_of_norm_lt_one l))))

theorem noEps_of_noH2 [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
    {δ : Kˣ →ₜ* Rˣ} (h : AvoidsH2Collisions δ) : NoEps δ := by
  refine top_unique ((h 1 fun _ => one_pos).ge.trans (Ideal.span_mono (Set.range_subset_iff.2 (recip_surjective.forall.2 fun w => ⟨w, ?_⟩))))
  refine congrArg (_ - algebraMap (PadicAlgCl p) R ·) ((congrArg (algebraMap ℚ_[p] (PadicAlgCl p)) (IwAux.cyc_eq w)).trans ?_)
  rw [map_mul, Algebra.norm_eq_prod_embeddings]; simp [mono, absK]

end ArtinSoluble.L.Blk.BlockVolumeForm
