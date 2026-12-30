import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.HaarBall
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes
open NumberField IsDedekindDomain WithZero Module
open scoped nonZeroDivisors
set_option linter.unusedSectionVars false
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n] (P : Finset (Pl k))

def SemilocalRing : Subalgebra (𝓞 k) k where
  carrier := {x | ∀ w ∈ P, w.valuation k x ≤ 1}
  add_mem' a b w m := Valuation.map_add_le _ (a w m) (b w m)
  mul_mem' a b w m := (map_mul _ _ _).trans_le (mul_le_one' (a w m) (b w m))
  algebraMap_mem' a w _ := HeckeSeries₂.val_int w a

theorem dvd_iff {a b : SemilocalRing P} (h : a.1 ≠ 0) : a ∣ b ↔ b.1 ∈ ball P a.1 :=
  ⟨by rintro ⟨c, rfl⟩ w m; exact (map_mul _ a.1 c.1).trans_le (mul_le_of_le_one_right' (c.2 w m)),
    fun l => ⟨⟨b / a, fun w m => by rw [map_div₀]; exact div_le_one_of_le₀ (l w m) zero_le⟩, Subtype.ext (mul_div_cancel₀ _ h).symm⟩⟩

instance : IsPrincipalIdealRing (SemilocalRing P) := ⟨fun I => by
  classical
  obtain rfl | ne := eq_or_ne I ⊥
  · infer_instance
  obtain ⟨x, xI, x0⟩ := I.exists_mem_ne_zero_of_ne_bot ne
  replace x0 : x.1 ≠ 0 := by simpa
  suffices ∃ a ∈ I, a.1 ≠ 0 ∧ ∀ b ∈ I, b.1 ∈ ball P a.1 from let ⟨a, m, a0, h⟩ := this
    ⟨a, le_antisymm (fun b hb => Ideal.mem_span_singleton.2 ((dvd_iff P a0).2 (h b hb))) (I.span_singleton_le_iff_mem.2 m)⟩
  obtain e | ⟨w₀, h₀⟩ := P.eq_empty_or_nonempty
  · exact ⟨x, xI, x0, fun _ _ w m => by simp [e] at m⟩
  have top (w) (m : w ∈ P) : ∃ a ∈ I, a.1 ≠ 0 ∧ ∀ b ∈ I, w.valuation k b.1 ≤ w.valuation k a.1 := by
    obtain ⟨z, ⟨a, h, e⟩, l⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ a ∈ I, w.valuation k a.1 = exp z)
      ⟨0, fun z ⟨a, _, e⟩ => exp_le_exp.1 (e ▸ a.2 w m)⟩ ⟨_, x, xI, HeckeSeries₂.val_eq w x0⟩
    refine ⟨a, h, (w.valuation k).ne_zero_iff.1 (e.trans_ne exp_ne_zero), fun b hb => ?_⟩
    by_cases b0 : b.1 = 0
    · simp [b0]
    rw [e, HeckeSeries₂.val_eq w b0, exp_le_exp]; exact l _ ⟨b, hb, HeckeSeries₂.val_eq w b0⟩
  choose! a aI a0 le using top
  choose t _ ht _ using fun u => exists_val P fun w => if u = w then 0 else 1
  have val (w) (m : w ∈ P) : w.valuation k (∑ u ∈ P, t u * a u) = w.valuation k (a w) := by
    have e : w.valuation k (t w * a w) = w.valuation k (a w) := by simp [ht w w m]
    rw [Valuation.map_sum_eq_of_lt _ m, e]
    intro u h
    rw [Finset.mem_sdiff, Finset.mem_singleton] at h
    rw [e, map_mul, ht u w m, if_neg h.2]
    exact (mul_lt_of_lt_one_left ((Valuation.pos_iff _).2 (a0 u h.1)) (by decide)).trans_le (le w m _ (aI u h.1))
  refine ⟨∑ u ∈ P, ⟨t u, fun w m => by rw [ht u w m]; split_ifs <;> decide⟩ * a u, sum_mem fun u m => I.mul_mem_left _ (aI u m), ?_⟩
  push_cast
  exact ⟨(w₀.valuation k).ne_zero_iff.1 ((val _ h₀).trans_ne ((Valuation.ne_zero_iff _).2 (a0 _ h₀))), fun b h w m => (le w m b h).trans (val w m).ge⟩⟩

theorem card_det {R M : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] (f : R →* ℝ)
    (H : ∀ a ≠ 0, Nat.card (R ⧸ Ideal.span {a}) * f a = 1) {N : Submodule R M} (b : Basis n R M) (c : Basis n R N) :
    Nat.card (M ⧸ N) * f (b.det fun i => c i) = 1 := by
  have h := (c.equiv b (.refl _)).finrank_eq
  have un {a} (u : IsUnit a) : f a = 1 := by have := H a u.ne_zero; rw [Ideal.span_singleton_eq_top.2 u] at this; simpa using this
  have := DFunLike.congr_fun ((b.det.compLinearMap N.subtype).eq_smul_basis_det (Submodule.smithNormalFormBotBasis b h)) ⇑c
  simp only [AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply, N.subtype_apply, Submodule.smithNormalFormBotBasis_def,
    AlternatingMap.map_smul_univ, smul_eq_mul] at this
  rw [this, map_mul, map_mul, un (Basis.isUnit_det _ _), un (Basis.isUnit_det _ _), mul_one, mul_one, Nat.card_congr (N.quotientEquivPiSpan b h).toEquiv,
    Nat.card_pi, Nat.cast_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => H _ (Submodule.smithNormalFormCoeffs_ne_zero b h i)

theorem relIndex_det {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra R k] [IsFractionRing R k] [Module R F] [IsScalarTower R k F]
    (f : k →* ℝ) (H : ∀ a ≠ 0, Nat.card (R ⧸ Ideal.span {a}) * f (algebraMap R k a) = 1) {e e' : Basis n k F}
    (le : Submodule.span R (.range e) ≤ .span R (.range e')) :
    (Submodule.span R (.range e)).toAddSubgroup.relIndex (Submodule.span R (.range e')).toAddSubgroup * f (e'.det e) = 1 := by
  refine Eq.trans (congrArg (_ * f ·) ?_) (card_det (f.comp (algebraMap R k).toMonoidHom) H (e'.restrictScalars R)
    ((e.restrictScalars R).map (Submodule.comapSubtypeEquivOfLe le).symm))
  refine Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) ((algebraMap R k).map_det _).symm
  simp [Basis.toMatrix_apply]

def lat (e : Basis n k F) : AddSubgroup F := (Submodule.span (SemilocalRing P) (.range e)).toAddSubgroup

variable {P} {e e' : Basis n k F}

theorem mem_lat {y} : y ∈ lat P e ↔ ∀ i, e.repr y i ∈ SemilocalRing P :=
  (e.mem_span_iff_repr_mem (SemilocalRing P) y).trans (forall_congr' fun _ => ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩)

theorem index_lat (le : lat P e ≤ lat P e') : (lat P e).relIndex (lat P e') * ab P (e'.det e) = 1 := by
  refine relIndex_det (R := SemilocalRing P) (ab P) (fun a a0 => ?_) le
  replace a0 : a.1 ≠ 0 := by simpa
  have one {x} : x ∈ ball P 1 ↔ x ∈ SemilocalRing P := by simp only [mem_ball, map_one]; rfl
  have := index_ball P a0 one_ne_zero (one.2 a.2)
  let f : SemilocalRing P →+ k := .mk' Subtype.val fun _ _ => rfl
  rwa [map_one, show ball P 1 = f.range from AddSubgroup.ext fun x => one.trans ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨a, e⟩ => e ▸ a.2⟩, ← AddSubgroup.index_comap,
    show (ball P a.1).comap f = (Ideal.span {a}).toAddSubgroup from AddSubgroup.ext fun x => (Ideal.mem_span_singleton.trans (dvd_iff P a0)).symm] at this

theorem discr_eq (e : Basis n k F) (v : n → F) : Algebra.discr k v = e.det v ^ 2 * Algebra.discr k e := by
  rw [e.det_apply, ← Algebra.discr_of_matrix_vecMul, e.toMatrix_map_vecMul]

theorem det_dual (e : Basis n k F) : e.traceDual.det e = Algebra.discr k e :=
  congrArg Matrix.det (Matrix.ext fun i j => by simp [Basis.toMatrix_apply, mul_comm])

theorem index_discr (le : lat P e ≤ lat P e') : (lat P e).relIndex (lat P e') ^ 2 * ab P (Algebra.discr k e) = ab P (Algebra.discr k e') := by
  rw [discr_eq e' e, map_mul, map_pow, ← mul_assoc, ← mul_pow, index_lat le]; ring

variable (k) in
theorem val_smul (v : Pl F) : ∃ m : ℕ, ∀ (s : k) (y : F), v.valuation F (s • y) = (v.under (𝓞 k)).valuation k s ^ m * v.valuation F y :=
  have : v.asIdeal.LiesOver (v.under (𝓞 k)).asIdeal := ⟨rfl⟩
  ⟨_, fun s y => by rw [Algebra.smul_def, map_mul, ← HeightOneSpectrum.valuation_liesOver F (v.under (𝓞 k)) v]⟩

variable (P) in
theorem exists_loc (y : F) : ∃ s : k, s ≠ 0 ∧ (∀ w ∈ P, w.valuation k s = 1) ∧ (∀ v : Pl F, v.under (𝓞 k) ∈ P → v.valuation F (s • y) = v.valuation F y) ∧
    ∀ v : Pl F, v.under (𝓞 k) ∉ P → v.valuation F (s • y) ≤ 1 := by
  obtain ⟨m, m0, h⟩ := exists_integral_multiples ℤ ℚ {y}
  replace m0 : (m : k) ≠ 0 := Int.cast_ne_zero.2 m0
  obtain ⟨a, a0, ha, l⟩ := exists_val P fun w => -ord w (m : k)
  have one (w) (h : w ∈ P) : w.valuation k (a * m) = 1 := by simp [ha w h, HeckeSeries₂.val_eq w m0, -WithZero.inv_exp, WithZero.exp_neg]
  choose r hr using val_smul k (F := F)
  refine ⟨_, mul_ne_zero a0 m0, one, fun v h => by rw [hr, one _ h]; simp, fun v n => ?_⟩
  rw [mul_smul, hr, Int.cast_smul_eq_zsmul]
  exact CompatibilityTheory.mul_le_one' (pow_le_one' (l _ n) _) (HeckeSeries₂.val_int v ⟨_, h y (by simp)⟩)

variable (k) in
def dif (v : Pl F) : ℕ := multiplicity v.asIdeal (differentIdeal (𝓞 k) (𝓞 F))

theorem trace_iff {y : F} : (∀ (x : 𝓞 F) (w : Pl k), w.valuation k (Algebra.trace k F (y * x)) ≤ 1) ↔ ∀ v : Pl F, v.valuation F y ≤ exp (dif k v : ℤ) := by
  have int {K : Type} [Field K] [NumberField K] (x : K) : (∃ a, algebraMap (𝓞 K) K a = x) ↔ ∀ v : Pl K, v.valuation K x ≤ 1 :=
    ⟨fun ⟨a, e⟩ v => e ▸ HeckeSeries₂.val_int v a, HeightOneSpectrum.mem_integers_of_valuation_le_one K x⟩
  have ne : differentIdeal (𝓞 k) (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have := FractionalIdeal.mem_inv_iff (x := y) ((FractionalIdeal.coeIdeal_ne_zero (K := F)).2 ne)
  conv_lhs at this => rw [coeIdeal_differentIdeal (𝓞 k) k F, inv_inv, FractionalIdeal.mem_dual (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F))]
  simp only [FractionalIdeal.mem_one_iff, FractionalIdeal.mem_coeIdeal, forall_exists_index, and_imp, forall_apply_eq_imp_iff, forall_apply_eq_imp_iff₂] at this
  simp only [RingHom.mem_range, int] at this
  have pw (v : Pl F) (m : ℕ) : (∀ d ∈ differentIdeal (𝓞 k) (𝓞 F), v.valuation F (algebraMap _ F d) ≤ exp (-m : ℤ)) ↔ m ≤ dif k v := by
    rw [dif, ← (FiniteMultiplicity.of_prime_left v.prime ne).pow_dvd_iff_le_multiplicity, Ideal.dvd_iff_le]
    simp only [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]; rfl
  refine this.trans ⟨fun h v => ?_, fun h d m v => by simpa [-WithZero.inv_exp, WithZero.exp_neg] using mul_le_mul' (h v) ((pw v _).2 le_rfl d m)⟩
  rw [← lt_mul_exp_iff_le exp_ne_zero, ← not_le]
  refine fun l => (dif k v).not_succ_le_self ((pw v _).1 fun d m => ?_)
  rw [exp_neg, ← one_div, le_div_iff₀' exp_pos]
  exact (mul_le_mul' l le_rfl).trans ((map_mul _ _ _).ge.trans (h d m v))

theorem one_le_dif (v : Pl F) : 1 ≤ exp (dif k v : ℤ) := exp_le_exp.2 (Int.natCast_nonneg _)

theorem trace_le' {w : Pl k} {y : F} (h : ∀ v : Pl F, v.under (𝓞 k) = w → v.valuation F y ≤ exp (dif k v : ℤ)) : w.valuation k (Algebra.trace k F y) ≤ 1 := by
  obtain ⟨s, -, a, b, c⟩ := exists_loc {w} y
  simp only [Finset.mem_singleton] at a b c
  simpa [a w rfl] using (trace_iff (k := k) (y := s • y)).2 (fun v => (em _).elim (fun e => (b v e).trans_le (h v e)) fun e => (c v e).trans (one_le_dif v)) 1 w

theorem trace_le {w : Pl k} {y : F} (h : ∀ v : Pl F, v.under (𝓞 k) = w → v.valuation F y ≤ 1) : w.valuation k (Algebra.trace k F y) ≤ 1 :=
  trace_le' fun v e => (h v e).trans (one_le_dif v)

theorem exists_basis {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra R k] [IsFractionRing R k] [Module R F] [IsScalarTower R k F]
    (β : Basis n k F) (M : Submodule R F) (h : M.IsLattice k) : ∃ e : Basis n k F, .span R (.range e) = M := by
  let b := Free.chooseBasis R M
  refine ⟨(b.extendOfIsLattice k).reindex ((b.extendOfIsLattice k).indexEquiv β), ?_⟩
  rw [Basis.range_reindex, show ⇑(b.extendOfIsLattice k) = M.subtype ∘ b from funext (b.extendOfIsLattice_apply k), Set.range_comp, Submodule.span_image, b.span_eq]
  simp

variable {V : Finset (Pl F)} (hV : ∀ v, v ∈ V ↔ v.under (𝓞 k) ∈ P)
include hV

theorem trace_mem {y : F} (h : ∀ v ∈ V, v.valuation F y ≤ 1) : Algebra.trace k F y ∈ SemilocalRing P := fun _ m => trace_le fun v e => h v ((hV v).2 (e ▸ m))

theorem exists_intBasis (β : Basis n k F) : ∃ e : Basis n k F, lat P e = ball V 1 := by
  obtain ⟨e, h⟩ := exists_basis β (.span (SemilocalRing P) (.range (integralBasis F))) ⟨Submodule.fg_span (Set.finite_range _), eq_top_iff.2 fun x _ =>
    Submodule.span_mono Submodule.subset_span (Submodule.span_subset_span ℚ k _ ((integralBasis F).mem_span x))⟩
  refine ⟨e, AddSubgroup.ext fun y => ?_⟩
  simp only [lat, h, mem_ball, map_one, Submodule.mem_toAddSubgroup]
  refine ⟨fun h v m => ?_, fun h => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    obtain ⟨r, hr⟩ := val_smul k v
    exact Valuation.map_sum_le _ fun i _ => (hr (c i) _).trans_le (mul_le_one' (pow_le_one' ((c i).2 _ ((hV v).1 m)) _) (by
      rw [integralBasis_apply]; exact HeckeSeries₂.val_int v _))
  obtain ⟨s, s0, a, b, c⟩ := exists_loc P y
  simp only [← hV] at b c
  rw [← inv_smul_smul₀ s0 y]
  exact Submodule.smul_mem _ (⟨s⁻¹, fun w m => by simp [a w m]⟩ : SemilocalRing P) (Submodule.span_subset_span ℤ (SemilocalRing P) _
    ((mem_span_integralBasis F).2 (exists_int V (fun v m => (b v m).trans_le (h v m)) c)))

theorem mem_dual (h : lat P e = ball V 1) {y} : y ∈ lat P e.traceDual ↔ ∀ v ∈ V, v.valuation F y ≤ exp (dif k v : ℤ) := by
  have one {x} : x ∈ Submodule.span (SemilocalRing P) (.range e) ↔ ∀ v ∈ V, v.valuation F x ≤ 1 := (SetLike.ext_iff.1 h x).trans (by simp [mem_ball])
  simp only [mem_lat, Basis.traceDual_repr_apply, Algebra.traceForm_apply]
  refine ⟨fun H v m => ?_, fun H i w m => trace_le' fun v u => ?_⟩
  swap
  · have m := (hV v).2 (u ▸ m)
    rw [map_mul]; exact mul_le_of_le_of_le_one (H v m) (one.1 (Submodule.subset_span ⟨i, rfl⟩) v m)
  obtain ⟨s, -, a, b, c⟩ := exists_loc P y
  rw [← b v ((hV v).1 m)]
  refine trace_iff.1 (fun x w => ?_) v
  by_cases m : w ∈ P
  swap
  · exact trace_le fun v u => (map_mul _ _ _).trans_le (mul_le_one' (c v (u ▸ m)) (HeckeSeries₂.val_int v x))
  have := mem_lat.1 (one.2 fun v _ => HeckeSeries₂.val_int v x)
  rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul, map_mul, a w m, one_mul, ← e.sum_repr x]
  simp only [Finset.mul_sum, map_sum, mul_smul_comm, LinearMap.map_smul]
  exact (SemilocalRing P).sum_mem (fun i _ => mul_mem (this i) (H i)) w m

theorem index_eq {t : F} (t0 : t ≠ 0) (t1 : t ∈ ball V 1) (le : ball V t ≤ lat P e') :
    ((ball V t).relIndex (lat P e') * ab V t) ^ 2 = (∏ v ∈ V, (v.asIdeal.absNorm : ℝ) ^ dif k v) * ab P (Algebra.discr k e') := by
  obtain ⟨e, he⟩ := exists_intBasis hV e'
  obtain ⟨δ, δ0, hδ, -⟩ := exists_val V fun v => -dif k v
  have hd : lat P e.traceDual = ball V δ := AddSubgroup.ext fun y => (mem_dual hV he).trans (forall₂_congr fun v m => by rw [hδ v m, neg_neg])
  obtain ⟨f, hf⟩ : ∃ f : Basis n k F, lat P f = ball V t := ⟨e.map (DistribMulAction.toLinearEquiv k F (Units.mk0 t t0)), AddSubgroup.ext fun y => by
    trans t⁻¹ * y ∈ lat P e
    · simp [mem_lat, Units.smul_def]
    rw [he, mem_ball, mem_ball]; exact forall₂_congr fun v _ => by rw [map_mul, map_inv₀, map_one, inv_mul_le_one₀ ((v.valuation F).pos_iff.2 t0)]⟩
  have δ1 : 1 ∈ ball V δ := fun v m => by rw [map_one, hδ v m, neg_neg]; exact one_le_dif v
  have h1 := index_lat (P := P) (e := e) (e' := e.traceDual) (by rw [he, hd]; exact fun _ h v m => (h v m).trans (δ1 v m))
  have h2 := index_discr (P := P) (e := f) (e' := e) (by rw [he, hf]; exact fun _ h v m => (h v m).trans (t1 v m))
  have h3 := index_ball V one_ne_zero δ0 δ1
  have h4 := index_ball V t0 one_ne_zero t1
  simp only [map_one, mul_one, ab_of_val V δ0 hδ, neg_neg, zpow_natCast] at h3 h4
  rw [det_dual, ← h2, he, hd, hf, h3] at h1
  rw [← index_discr (hf.trans_le le), hf]
  have alg {D j d a i : ℝ} (h : D * (j ^ 2 * d) = 1) (k : j * a = 1) : (i * a) ^ 2 = D * (i ^ 2 * d) := by
    linear_combination -(i * a) ^ 2 * h + D * i ^ 2 * d * (j * a + 1) * k
  exact alg h1 h4

end ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes
