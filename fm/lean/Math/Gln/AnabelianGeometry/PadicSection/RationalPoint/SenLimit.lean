import Gln.AnabelianGeometry.PadicSection.RationalPoint.TameBasis
import Gln.AnabelianGeometry.PadicSection.RationalPoint.SenEstimate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Tame
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SenTheoryCharts Sen Filter Topology NormedSpace

variable {p : ℕ} [Fact p.Prime]

theorem coe_unit_ne_zero (a : ℤ_[p]ˣ) : ((a : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.2 a.ne_zero

theorem norm_inv_sub_one (a : ℤ_[p]ˣ) : ‖((a : ℤ_[p]) : ℚ_[p])⁻¹ - 1‖ = ‖(a : ℤ_[p]) - 1‖ := by
  rw [← one_div, div_sub_one (coe_unit_ne_zero a), norm_div, norm_sub_rev, ← PadicInt.norm_def,
    PadicInt.norm_units, div_one]
  rfl

theorem exp_mul_eq_iff (hp : p ≠ 2) {E : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E]
    [IsUltrametricDist E] [CompleteSpace E] (h1 : ‖(1 : E)‖ ≤ 1) {l : ℚ_[p]} (hl : ‖l‖ ≤ (p : ℝ)⁻¹)
    {A b : E} (hA : ‖l • A‖ ≤ (p : ℝ)⁻¹) {k : ℕ} (hk : k ≤ 1) :
    exp (l • A) * b = (exp l)⁻¹ ^ k • b ↔ l • (A * b + k • b) = 0 := by
  have nx : ‖-(k • l)‖ ≤ (p : ℝ)⁻¹ := by interval_cases k <;> simp [hl]
  have ex : exp (-(k • l)) = (exp l)⁻¹ ^ k := by
    have := ((ex_holds₂ p ℚ_[p] hp (by simp)).1 (-l) l (by rwa [norm_neg]) hl).2.2 (.all _ _)
    rw [neg_add_cancel, exp_zero] at this
    interval_cases k <;> simp [eq_inv_of_mul_eq_one_left this.symm]
  have := (ey_holds₂ p E hp h1 (algebraMap ℚ_[p] E (-(k • l))) ((norm_algebraMap _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) h1).trans nx))).1 _ b hA
  rw [← (ey_holds₂ p ℚ_[p] hp (by simp) _ nx).2 E _ (continuous_algebraMap _ _), ex] at this
  simp only [Algebra.algebraMap_eq_smul_one, mul_smul_one] at this
  rw [eq_comm, ← norm_sub_eq_zero_iff, this, norm_sub_rev, norm_eq_zero, smul_mul_assoc]
  exact Eq.congr_left (by module)

theorem fixed_map {G G' E : Type} [Group G] [Group G'] [NormedRing E] [MulSemiringAction G E]
    (χ : G →* G') {H : Subgroup G} (U : Subgroup H) :
    FixedElements₂ (U.map H.subtype ⊓ χ.ker) (Set.univ : Set E) = FixedElements₂ (U ⊓ (χ.comp H.subtype).ker) Set.univ := by
  refine Set.ext fun x => and_congr_right' ⟨fun h s hs => h s ⟨⟨s, hs.1, rfl⟩, hs.2⟩, ?_⟩
  rintro h _ ⟨⟨s, hs, rfl⟩, hχ⟩
  exact h s ⟨hs, hχ⟩

variable {n : Type} [Fintype n] [DecidableEq n] {H : Subgroup (padicInertiaSubgroup p)}
  {ρ : padicInertiaSubgroup p → Matrix n n ℚ_[p]}

def toCocycle (ρ : padicInertiaSubgroup p → Matrix n n ℚ_[p]) (s : padicInertiaSubgroup p) : Mx n ℂ_[p] :=
  (ρ s).map (algebraMap ℚ_[p] ℂ_[p])

theorem IsRepOn.compactSpace (h : IsRepOn H ρ) : CompactSpace H :=
  isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen h.isOpen).isCompact

theorem IsRepOn.isCocycle (h : IsRepOn H ρ) : IsCocycle fun s : H => toCocycle ρ s where
  continuous := h.continuousOn.domRestrict.matrix_map (continuous_algebraMap _ _)
  mul s t := by
    have : s • toCocycle ρ t = toCocycle ρ t := Matrix.ext fun i j => by
      change s.1.1 • algebraMap ℚ_[p] ℂ_[p] _ = algebraMap ℚ_[p] ℂ_[p] _
      rw [Algebra.algebraMap_eq_smul_one]
      exact (act_smul (p := p) norm_padicAbsGalois_smul s.1.1 _ (1 : ℂ_[p])).trans (congrArg _ (smul_one s.1.1))
    rw [this, toCocycle, H.coe_mul, h.map_mul s s.2 t t.2]
    exact Matrix.map_mul

theorem toCocycle_mul_eq_iff {s : padicInertiaSubgroup p} {k : ℕ} {b : Mx n ℂ_[p]} :
    toCocycle ρ s * s • b = ((inertiaCyclotomicChar p s : ℤ_[p]) : ℚ_[p])⁻¹ ^ k • b ↔
      ∀ j, FixesTwist ρ k s fun i => b i j := by
  rw [inv_pow, eq_inv_smul_iff₀ (pow_ne_zero _ (coe_unit_ne_zero _))]
  exact ⟨fun h j => funext fun i => congrFun (congrFun h i) j,
    fun h => Matrix.ext fun i j => congrFun (h j) i⟩

theorem IsHodgeTate.hasTwoWeights (h : IsHodgeTate ρ) (hρ : IsRepOn H ρ) :
    HasTwoWeights ((inertiaCyclotomicChar p).comp H.subtype) fun s : H => toCocycle ρ s := by
  intro T hT
  refine (Matrix.toLin' (R := ℂ_[p]) (m := n) (n := n)).map_eq_zero_iff.1
    (LinearMap.ext_on (h.span_eq_top hρ) ?_)
  rintro v ⟨k, hk, hv⟩
  have := hT (fun i _ => v i) k hk fun s => toCocycle_mul_eq_iff.2 fun _ => hv s s.2
  exact funext fun i => congrFun (congrFun this i) i

theorem isHodgeTate_of_sum (P : (Mx n ℂ_[p])ˣ) (b : ℕ → Mx n ℂ_[p]) (hP : P = b 0 + b 1)
    (h : ∀ k ≤ 1, ∀ᶠ s in 𝓝 1,
      toCocycle ρ s * s • b k = ((inertiaCyclotomicChar p s : ℤ_[p]) : ℚ_[p])⁻¹ ^ k • b k) : IsHodgeTate ρ := by
  have top := (LinearMap.range_eq_top (f := Matrix.mulVecLin (R := ℂ_[p]) (m := n) (n := n) P.1)).2
    (Matrix.mulVec_surjective_iff_isUnit.2 P.isUnit)
  refine top_unique ((top.symm.trans (Matrix.range_mulVecLin _)).trans_le (Submodule.span_le.2 ?_))
  rintro _ ⟨j, rfl⟩
  have mem (k) (hk : k ≤ 1) : (fun i => b k i j) ∈
      Submodule.span ℂ_[p] {v | ∃ k ≤ 1, ∀ᶠ σ in 𝓝 1, FixesTwist ρ k σ v} :=
    Submodule.subset_span ⟨k, hk, (h k hk).mono fun s hs => toCocycle_mul_eq_iff.1 hs j⟩
  rw [hP]
  exact Submodule.add_mem _ (mem 0 zero_le_one) (mem 1 le_rfl)

theorem IsTameLimit.restrict (h : IsTameLimit H ρ) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (U : OpenNormalSubgroup H) : IsTameLimit (U.toSubgroup.map H.subtype) ρ := by
  intro η hη
  obtain ⟨H', -, ρ', hi, r, ht, near⟩ := h η hη
  refine ⟨H' ⊓ U.toSubgroup.map H.subtype, inf_le_right, ρ', fun d => hi (d.trans ?_),
    ⟨r.isOpen.inter (hH.isOpenMap_subtype_val _ U.isOpen), r.continuousOn.mono fun _ h => h.1,
      r.map_one, fun s hs t ht => r.map_mul s hs.1 t ht.1⟩, ht, fun s hs => near s hs.1⟩
  rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_comap]
  exact relIndex_dvd_index _ _

theorem IsTameLimit.quadratic_eq_zero (hp : p ≠ 2) (h : IsTameLimit H ρ)
    (hχ : ∀ s ∈ H, ‖(inertiaCyclotomicChar p s : ℤ_[p]) - 1‖ < 1) {g : padicInertiaSubgroup p} (hg : g ∈ H) {M δ : ℝ}
    (hM : 1 ≤ M) (sl : KernelImageSplittingBound nb g (FixedElements₂ (H ⊓ (inertiaCyclotomicChar p).ker) (Set.univ : Set ℂ_[p])) M) (δ0 : 0 < δ)
    (hδ : (p * M) ^ 2 * (p * M * δ) < 1) (ng : ‖(inertiaCyclotomicChar p g : ℤ_[p]) - 1‖ ≤ δ)
    (P : (Mx n ℂ_[p])ˣ) {v : Mx n ℂ_[p]} (nv : ‖v - 1‖ ≤ δ)
    (hv : ∀ s ∈ H, s • v = v ∧ (inertiaCyclotomicChar p s = 1 → rebase P (toCocycle ρ) s = 1) ∧
      (inertiaCyclotomicChar p s = inertiaCyclotomicChar p g → rebase P (toCocycle ρ) s = v)) :
    (v - 1) * (v - ((inertiaCyclotomicChar p g : ℤ_[p]) : ℚ_[p])⁻¹ • 1) = 0 := by
  have hc : 1 ≤ p * M := one_le_mul_of_one_le_of_one_le (mod_cast (Fact.out : p.Prime).one_le) hM
  have lim : Tendsto (fun η : ℝ => p * (‖P⁻¹.1‖ * (η * ‖P.1‖))) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine norm_le_zero_iff.1 ((ge_of_tendsto (lim.const_mul ((p * M) ^ 2)) ?_).trans_eq (mul_zero _))
  filter_upwards [self_mem_nhdsWithin, lim.eventually_le_const δ0] with η (η0 : 0 < η) hη
  obtain ⟨H', le, ρ', hi, r, ht, near⟩ := h η η0
  obtain ⟨g', hg', e, sl⟩ := exists_tateBound r.isOpen le hi hχ hg hM sl
  have := r.compactSpace
  have o := Od_matrix (n := n) (Od_inertiaCyclotomicChar_of_isOpen hp H' r.isOpen)
  have close (s : H') : ‖rebase P (toCocycle ρ') s.1 - rebase P (toCocycle ρ) s.1‖ ≤
      ‖P⁻¹.1‖ * (η * ‖P.1‖) := by
    rw [rebase, rebase, ← mul_sub, ← sub_mul]
    refine norm_mul_le_of_le le_rfl (norm_mul_le_of_le ((Mx.le_iff _ η0.le).2 fun i j => ?_)
      (o.iso s _).le)
    change ‖algebraMap ℚ_[p] ℂ_[p] _ - algebraMap ℚ_[p] ℂ_[p] _‖ ≤ η
    rw [← map_sub, norm_algebraMap']
    exact near s s.2 i j
  have fixed := fixed_map (E := ℂ_[p]) (inertiaCyclotomicChar p) (⊤ : Subgroup H')
  rw [← MonoidHom.range_eq_map, H'.range_subtype, top_inf_eq] at fixed
  rw [fixed] at sl
  rw [← e] at ng ⊢
  refine ((ht.hasTwoWeights r).rebase P).norm_quadratic_le (r.isCocycle.rebase o P) o (g := ⟨g', hg'⟩)
    (Mx.sl (zero_le_one.trans hc) sl) hc (hv g' (le hg')).1 nv ((norm_inv_sub_one _).trans_le ng)
    hδ hη (fun s hs => ?_) ?_
  · rw [← (hv s (le s.2)).2.1 hs]
    exact close s
  · rw [← (hv g' (le hg')).2.2 e]
    exact close ⟨g', hg'⟩

theorem exists_projections {E : Type} [Ring E] [Algebra ℚ_[p] E] {v : E} {a : ℚ_[p]} (ha : a ≠ 1)
    (h : (v - 1) * (v - a • 1) = 0) : ∃ b : ℕ → E, b 0 + b 1 = 1 ∧
      ∀ k ≤ 1, v * b k = a ^ k • b k ∧ ∃ x y : ℚ_[p], b k = x • (v - y • 1) := by
  refine ⟨fun k => ((-1) ^ k * (1 - a)⁻¹) • (v - a ^ (1 - k) • 1), ?_, fun k hk => ⟨?_, _, _, rfl⟩⟩
  · linear_combination (norm := module) inv_mul_cancel₀ (sub_ne_zero.2 ha.symm) • (1 : E)
  · rw [mul_smul_comm, smul_comm (a ^ k)]
    congr 1
    simp only [mul_sub, sub_mul, mul_smul_one, one_mul] at h ⊢
    interval_cases k <;> linear_combination (norm := module) h

theorem IsTameLimit.isHodgeTate (hp : p ≠ 2) (h : IsTameLimit H ρ) (hρ : IsRepOn H ρ) :
    IsHodgeTate ρ := by
  have := hρ.compactSpace
  have o := Od_matrix (n := n) (Od_inertiaCyclotomicChar_of_isOpen hp H hρ.isOpen)
  have hu := hρ.isCocycle
  obtain ⟨P, A, sen⟩ := exists_senOperator hp o hu.mul (show (ρ 1).map (algebraMap ℚ_[p] ℂ_[p]) = 1 by
    simp [hρ.map_one]) hu.continuous
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_of_eventually_nhds_one (sen.and ((senOperator_eventually_fixed hp o hu.mul sen).and
    (lo_small hp o.cc A (δ := (p : ℝ)⁻¹) (inv_pos.2 (mod_cast (Fact.out : p.Prime).pos)))))
  simp only [forall_and] at hU
  obtain ⟨form, fixA, log, small⟩ := hU
  have form' (s) (hs : s ∈ U) (l) (hl : OdL (inertiaCyclotomicChar p) s.1 l) :
      rebase P (toCocycle ρ) s.1 = exp ((l : ℚ_[p]) • A) :=
    P.inv_mul_eq_iff_eq_mul.2 (form s hs l hl)
  obtain ⟨M, hM, tate⟩ := (Od_inertiaCyclotomicChar_of_isOpen hp H hρ.isOpen).tb U
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt one_pos ((p * M) ^ 2 * (p * M))
  obtain ⟨ε, ε0, hε⟩ := exists_pos_forall_norm_smul_le (p := p) A δ0
  obtain ⟨g, hg, g1, ng, sl⟩ := tate (min δ ε) (lt_min δ0 ε0)
  rw [← fixed_map] at sl
  rw [lt_min_iff] at ng
  obtain ⟨m, hm⟩ := log g hg
  have nm := small g hg m hm
  have a1 : exp (m : ℚ_[p]) ≠ 1 := fun e => g1 (Units.ext (Subtype.ext (hm.2.symm.trans e)))
  have fixv (s) (hs : s ∈ U) : s • exp ((m : ℚ_[p]) • A) = exp ((m : ℚ_[p]) • A) := by
    rw [act_exp ex_holds₂ hp o.one o.iso s nm, act_smul o.iso, fixA s hs]
  have root : (exp ((m : ℚ_[p]) • A) - 1) * (exp ((m : ℚ_[p]) • A) - (exp (m : ℚ_[p]))⁻¹ • 1) = 0 := by
    rw [hm.2]
    refine (h.restrict hρ.isOpen U).quadratic_eq_zero hp ?_ (g := g.1) ⟨g, hg, rfl⟩ hM sl δ0
      (by linarith) ng.1.le P
      ((exp_norm ex_holds₂ hp o.one nm).trans_le (hε m ((lo_norm hp hm).trans_le ng.2.le))) ?_
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨l, hl⟩ := log s hs
      exact (lo_norm hp hl).symm.trans_lt hl.1
    · rintro _ ⟨s, hs, rfl⟩
      rw [H.subtype_apply]
      refine ⟨fixv s hs, fun e => ?_, fun e => form' s hs m ⟨hm.1, e ▸ hm.2⟩⟩
      simpa using form' s hs 0 ⟨by simp, by simp [e]⟩
  obtain ⟨b, sum, hb⟩ := exists_projections (inv_ne_one.2 a1) root
  refine isHodgeTate_of_sum P (fun k => P * b k) (by rw [← mul_add, sum, mul_one]) fun k hk => ?_
  obtain ⟨eigen, x, y, e⟩ := hb k hk
  rw [exp_mul_eq_iff hp o.one (norm_coe_le_inv_prime_of_norm_lt_one hm.1) nm hk,
    smul_eq_zero_iff_right fun z => a1 (by rw [z, exp_zero])] at eigen
  filter_upwards [(hρ.isOpen.isOpenMap_subtype_val _ U.isOpen).mem_nhds ⟨1, U.one_mem, rfl⟩]
  rintro _ ⟨s : H, hs, rfl⟩
  obtain ⟨l, hl : OdL (inertiaCyclotomicChar p) s.1 l⟩ := log s hs
  have fixb : s.1 • b k = b k := by
    change s • b k = b k
    rw [e, act_smul o.iso, smul_sub, fixv s hs, act_smul o.iso, smul_one]
  rw [← rebase_mul_eq_iff, form' s hs l hl, fixb, ← hl.2,
    exp_mul_eq_iff hp o.one (norm_coe_le_inv_prime_of_norm_lt_one hl.1) (small s hs l hl) hk, eigen, smul_zero]

end MainClauses.AnabelianReciprocity.PadicSection.Point.Tame
