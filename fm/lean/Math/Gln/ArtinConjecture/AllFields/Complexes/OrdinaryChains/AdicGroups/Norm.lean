import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdicGroups.Modulus
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdelicCoordinates
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars.FiniteAdeles
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Cx.Adic
open NumberField IsDedekindDomain Filter Topology Matrix ArtinSoluble.Z.K.Ad
open Kron.RestrictionOfScalars (up adelicExtension up_alg adelicExtension_algebraMap adelicExtension_mul continuous_up continuous_adelicExtension)
variable {K : Type} [Field K] [NumberField K]

theorem co_ints_toAddSubgroup : IsCompactOpenAddSubgroup (integralFiniteAdeles₈ K).toAddSubgroup := ⟨isCompact_integral_finiteAdeles, isOpen_integral_finiteAdeles₂⟩

def nm : (Af K)ˣ →* ℚ := co_ints_toAddSubgroup.char (fun x : (Af K)ˣ => .mulLeft x.val) (fun x => continuous_const_mul x.val) (by simp) (by simp [mul_assoc])
theorem nm_eq_modulus_mulLeft (x : (Af K)ˣ) : nm x = md (integralFiniteAdeles₈ K).toAddSubgroup (.mulLeft x.val) := rfl

theorem val_ne (v : Pl K) (x : (Af K)ˣ) : val v x.val ≠ 0 := (x.isUnit.map (val v)).ne_zero
theorem coe_princ (a : Kˣ) : (princ a).val = algebraMap K _ a := rfl
theorem coe_part (T : Set (Pl K)) (x : (Af K)ˣ) : (part T x).val = idem T * x + idem Tᶜ := by simp [part, val_mix]

theorem nm_eq_inv_absNorm {x : (Af K)ˣ} (m : x.val ∈ integralFiniteAdeles₈ K) (I : Ideal (𝓞 K)) (h : ∀ a : 𝓞 K, a ∈ I ↔ ∀ v : Pl K, v.valuation K a ≤ val v x.val) :
    nm x = (I.absNorm : ℚ)⁻¹ := by
  let N := (integralFiniteAdeles₈ K).toAddSubgroup.map (.mulLeft x.val)
  let f : 𝓞 K →+ Af K := ((algebraMap K (Af K)).comp (algebraMap (𝓞 K) K)).toAddMonoidHom
  have hN : ∀ y, y ∈ N ↔ x⁻¹.val * y ∈ integralFiniteAdeles₈ K := fun y =>
    ⟨by rintro ⟨y, h, rfl⟩; simpa using h, fun h => ⟨_, h, by simp⟩⟩
  have le : N ≤ (integralFiniteAdeles₈ K).toAddSubgroup := by rintro _ ⟨y, h, rfl⟩; exact (integralFiniteAdeles₈ K).mul_mem m h
  have e : N ⊔ f.range = (integralFiniteAdeles₈ K).toAddSubgroup := le_antisymm (sup_le le (by rintro _ ⟨a, rfl⟩; exact alg_mem a)) fun y hy => by
    obtain ⟨a, ha⟩ := denseRange_algebraMap.exists_mem_open (isOpen_integral_finiteAdeles₂.preimage ((continuous_sub_left y).const_mul x⁻¹.val)) ⟨y, by simp⟩
    have ha := (hN (y - algebraMap K _ a)).2 ha
    obtain ⟨b, rfl⟩ := of_alg_mem (x := a) (by simpa using sub_mem hy (le ha))
    exact AddSubgroup.mem_sup.2 ⟨_, ha, algebraMap K _ b, ⟨b, rfl⟩, sub_add_cancel _ _⟩
  have c : N.comap f = I.toAddSubgroup := AddSubgroup.ext fun a => (hN (algebraMap K _ a)).trans (.trans (forall_congr' fun v => by
    rw [map_mul, map_units_inv, val_alg, inv_mul_le_one₀ (zero_lt_iff.2 (val_ne v x))]) (h a).symm)
  rw [nm_eq_modulus_mulLeft, modulus_eq_inv_relIndex_of_map_le le]
  show ((N.relIndex _ : ℕ) : ℚ)⁻¹ = _
  rw [← e, AddSubgroup.relIndex_sup_left, ← AddSubgroup.index_comap, c]; rfl

theorem norm_eq_one_of_val_eq_one {x : (Af K)ˣ} (h : ∀ v, val v x.val = 1) : nm x = 1 := by
  simpa using nm_eq_inv_absNorm (fun v => (h v).le) ⊤ fun a => iff_of_true trivial fun v => h v ▸ v.valuation_le_one a

theorem norm_princ_eq_inv_abs (x : Kˣ) : nm (princ x) = |Algebra.norm ℚ x.val|⁻¹ := by
  have : ∀ (x : Kˣ) (a : 𝓞 K), x.val = a → nm (princ x) = |Algebra.norm ℚ x.val|⁻¹ := fun x a e => by
    rw [nm_eq_inv_absNorm (by rw [coe_princ, e]; exact alg_mem a) (.span {a}) fun b => ?_, e, ← Algebra.coe_norm_int]
    · simp
    simp only [coe_princ, val_alg, e, Ideal.mem_span_singleton]
    refine ⟨fun h v => v_dvd h, fun h => ?_⟩
    obtain ⟨c, hc⟩ := of_alg_mem (x := (b : K) / a) fun v => by rw [val_alg, map_div₀]; exact div_le_one_of_le₀ (h v) zero_le'
    exact ⟨c, RingOfIntegers.ext (show (b : K) = a * c by rw [hc, mul_div_cancel₀ _ (e ▸ x.ne_zero)])⟩
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x.val
  obtain ⟨y, hy⟩ := IsLocalization.map_units K b
  have h := this (x * y) a (by rw [Units.val_mul, hy]; exact e)
  rw [map_mul, map_mul, Units.val_mul, map_mul, abs_mul, mul_inv, ← this y b hy] at h
  exact ((Group.isUnit _).map nm).mul_right_cancel h

theorem norm_eq_prod_absNorm_pow (S : Finset (Pl K)) (x : (Af K)ˣ) (h : ∀ v ∉ S, val v x.val = 1) :
    nm x = ∏ v ∈ S, (v.asIdeal.absNorm : ℚ) ^ WithZero.log (val v x.val) := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => exact norm_eq_one_of_val_eq_one (by simpa using h)
  | insert v S hv ih =>
    obtain ⟨u, u1, u2⟩ : ∃ u : (Af K)ˣ, val v u.val = WithZero.exp (-1) ∧ ∀ w ≠ v, val w u.val = 1 := by
      obtain ⟨a, ha⟩ := v.valuation_exists_uniformizer K
      refine ⟨part {v} (princ (.mk0 a ((v.valuation K).ne_zero_iff.1 (by simp [ha])))), ?_, fun w n => ?_⟩
      · rw [coe_part, coe_princ, Units.val_mk0, ← ha, ← val_alg, val_eq, val_eq]; simp [ev_idem]
      · simp [val_eq, coe_part, ev_idem, n]
    have k : ∀ a : 𝓞 K, v.valuation K a ≤ val v u.val ↔ a ∈ v.asIdeal := fun a => by
      rw [u1]; erw [v.valuation_of_algebraMap]; simpa using v.intValuation_le_pow_iff_mem a 1
    have hu := nm_eq_inv_absNorm (x := u) (fun w => by
      by_cases e : w = v
      · rw [e, u1]; decide
      · exact (u2 w e).le) v.asIdeal fun a => ⟨fun m w => by
      by_cases e : w = v
      · rwa [e, k]
      · exact u2 w e ▸ w.valuation_le_one a, fun h => (k a).1 (h v)⟩
    have z : ∀ w (n : ℤ), val w (x * u ^ n).val = val w x.val * val w u.val ^ n := fun w n => by
      rw [Units.val_mul, map_mul]; congr 1; exact map_zpow ((val w).toMonoidWithZeroHom.toMonoidHom.comp (Units.coeHom _)) u n
    have := ih (x * u ^ WithZero.log (val v x.val)) fun w hw => by
      rw [z]
      by_cases e : w = v
      · rw [e, u1, ← WithZero.exp_zsmul]; simp [WithZero.exp_neg, -WithZero.inv_exp, WithZero.exp_log (val_ne v x), val_ne v x]
      · simp [u2 w e, h w (by simp [e, hw])]
    rw [Finset.prod_congr rfl fun w hw => by rw [z, u2 w (ne_of_mem_of_not_mem hw hv), _root_.one_zpow, mul_one]] at this
    have ne : (v.asIdeal.absNorm : ℚ) ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot
    rw [Finset.prod_insert hv, ← this, map_mul, map_zpow, hu, _root_.inv_zpow]; field_simp

theorem isUnit_finiteAdele_iff {x : Af K} : IsUnit x ↔ (∀ v, val v x ≠ 0) ∧ ∀ᶠ v in cofinite, val v x = 1 :=
  FiniteAdeleRing.isUnit_iff.trans (and_congr (forall_congr' fun _ => (Valuation.ne_zero_iff Valued.v).symm) Iff.rfl)

theorem cast_nm_eq_finprod_absNorm_zpow {F : Type} [Field F] [CharZero F] (x : (Af K)ˣ) :
    (nm x : F) = ∏ᶠ v : Pl K, (v.asIdeal.absNorm : F) ^ WithZero.log (val v x.val) := by
  have f := eventually_cofinite.1 (isUnit_finiteAdele_iff.1 x.isUnit).2
  rw [norm_eq_prod_absNorm_pow f.toFinset x (by simp), finprod_eq_prod_of_mulSupport_subset (s := f.toFinset)]
  · simp
  · exact fun v h => f.mem_toFinset.2 fun e => h (by simp [e])

theorem isLocallyConstant_norm : IsLocallyConstant (nm (K := K)) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  have : ∀ᶠ y : (Af K)ˣ in 𝓝 1, nm y = 1 := by
    have m := isOpen_integral_finiteAdeles₂.mem_nhds (integralFiniteAdeles₈ K).one_mem
    filter_upwards [Units.continuous_val.tendsto' (1 : (Af K)ˣ) 1 (by simp) m, Units.continuous_coe_inv.tendsto' (1 : (Af K)ˣ) 1 (by simp) m] with y a b
    exact norm_eq_one_of_val_eq_one fun v => (a v).antisymm ((inv_le_one₀ (zero_lt_iff.2 (val_ne v y))).1 (by simpa only [map_units_inv] using b v))
  filter_upwards [((continuous_const_mul x⁻¹).tendsto' x 1 (inv_mul_cancel x)).eventually this] with y h
  rw [← mul_inv_cancel_left x y, map_mul, h, mul_one]

theorem stable_rank (w a b : Af K) (e : w * a + b = 1) : ∃ t, IsUnit (a + t * b) := by
  obtain ⟨T, hT⟩ : ∃ T : Set (Pl K), ∀ v, v ∈ T ↔ val v a < val v b := ⟨{v | val v a < val v b}, fun _ => Iff.rfl⟩
  have h : ∀ v, val v (a + idem T * b) = max (val v a) (val v b) := fun v => by
    by_cases m : v ∈ T
    · rw [← (val v).map_add_of_distinct_val ((hT v).1 m).ne]; simp [val_eq, ev_idem, m]
    · rw [max_eq_left (not_lt.1 ((hT v).not.1 m))]; simp [val_eq, ev_idem, m]
  have l : ∀ v, 1 ≤ max (val v w * val v a) (val v b) := fun v => by simpa only [e, map_one, map_mul] using (val v).map_add (w * a) b
  have i : ∀ x : Af K, ∀ᶠ v in cofinite, val v x ≤ 1 := fun x => x.2
  refine ⟨idem T, isUnit_finiteAdele_iff.2 ⟨fun v z => ?_, ?_⟩⟩
  · have := max_le_iff.1 ((h v).symm.trans z).le
    simpa [le_zero_iff.1 this.1, le_zero_iff.1 this.2] using l v
  · filter_upwards [i w, i a, i b] with v hw ha hb
    rw [h]; exact (max_le ha hb).antisymm ((l v).trans (max_le_max (mul_le_of_le_one_left' hw) le_rfl))

theorem tendsto_fin {α : Type} {l : Filter α} {f : α → Af K} {x : Af K} {W : Set (Pl K)} (fin : W.Finite) (off : ∀ v ∉ W, ∀ a, ev v (f a) = ev v x)
    (h : ∀ v ∈ W, Tendsto (fun a => ev v (f a)) l (𝓝 (ev v x))) : Tendsto f l (𝓝 x) := by
  refine Tendsto.apply_nhds (f := fun a (_ : Unit) => f a) (x := fun _ => x) ((hasBasis_box _).tendsto_right_iff.2 fun m m0 => ?_) ()
  filter_upwards [fin.eventually_all.2 fun v hv => (tendsto_sub_nhds_zero_iff.2 (h v hv)).eventually
    ((isClopen_v v (m := (m : K)) (by simpa using m0)).2.mem_nhds (by simp))] with a ha
  refine mem_box.2 fun _ v _ => ?_
  rw [val_eq, map_sub]
  by_cases hv : v ∈ W
  · exact ha v hv
  · simp [off v hv]

theorem char_ext {M : Type} [Monoid M] [TopologicalSpace M] [T2Space M] {f g : (Af K)ˣ →* M} (cf : Continuous f) (cg : Continuous g) {W : Set (Pl K)}
    (fin : W.Finite) (h1 : ∀ a, f (princ a) = g (princ a)) (h2 : ∀ x, part W x = 1 → f x = g x) (x) : f x = g x := by
  have k : ∀ x, x ∈ f.eqLocus g ↔ part W x ∈ f.eqLocus g := fun x => by
    have : part W (part W x) = part W x := Units.ext (ev_ext fun v => by by_cases m : v ∈ W <;> simp [coe_part, ev_idem, m])
    rw [← (f.eqLocus g).mul_mem_cancel_right (x := x⁻¹ * part W x) (h2 _ (by simp [this])), mul_inv_cancel_left]
  rcases W.eq_empty_or_nonempty with rfl | ⟨w, -⟩
  · exact h2 _ (Units.ext (ev_ext fun v => by simp [coe_part, ev_idem]))
  have : Nontrivial (Af K) := (ev w).domain_nontrivial
  let l : Filter Kˣ := (𝓝 x.val).comap fun a => (princ a).val
  have : l.NeBot := comap_neBot fun U hU => by
    obtain ⟨a, h, n⟩ := denseRange_algebraMap.mem_nhds (inter_mem hU (eventually_ne_nhds x.ne_zero))
    exact ⟨.mk0 a (by rintro rfl; simp at n), h⟩
  have t : ∀ v, Tendsto (fun a => ev v (princ a).val) l (𝓝 (ev v x.val)) := fun v => ((continuous_ev v).tendsto _).comp tendsto_comap
  have s : ∀ (u : Kˣ → (Af K)ˣ) (x : (Af K)ˣ), (∀ v, Tendsto (fun a => ev v (u a).val) l (𝓝 (ev v x.val))) →
      Tendsto (fun a => (part W (u a)).val) l (𝓝 (part W x).val) := fun u x t =>
    tendsto_fin fin (fun v m a => by simp [coe_part, ev_idem, m]) fun v m => by simpa [coe_part, ev_idem, m] using t v
  have s' := s (fun a => (princ a)⁻¹) x⁻¹ fun v => by simpa only [map_units_inv] using (t v).inv₀ (x.isUnit.map _).ne_zero
  simp only [map_inv] at s'
  refine (k x).2 ((isClosed_eq cf cg).mem_of_tendsto (b := l) (f := fun a => part W (princ a)) ?_ (.of_forall fun a => (k _).1 (h1 a)))
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  simp only [Function.comp_def, Units.embedProduct_apply]
  exact (s _ _ t).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp s')

open ComplexOrder in
theorem norm_nonneg_of_complex [IsTotallyComplex K] (x : K) : 0 ≤ Algebra.norm ℚ x := by
  classical
  have : (0 : ℂ) ≤ algebraMap ℚ ℂ (Algebra.norm ℚ x) := by
    rw [Algebra.norm_eq_prod_embeddings, ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => f x) (fun f => f x) fun _ => rfl,
      ← Finset.prod_fiberwise _ InfinitePlace.mk]
    refine Finset.prod_nonneg fun w _ => ?_
    have : ({φ | InfinitePlace.mk φ = w} : Finset (K →+* ℂ)) = {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
      ext φ; simpa [eq_comm] using InfinitePlace.mk_eq_iff (φ := w.embedding) (ψ := φ)
    rw [this, Finset.prod_pair fun e => IsTotallyComplex.complexEmbedding_not_isReal _ (ComplexEmbedding.isReal_iff.2 e.symm)]
    exact mul_star_self_nonneg _
  simpa using this.1

variable (p : ℕ) [hp : Fact p.Prime]

theorem exists_padic_retraction : ∃ (q : Af ℚ →+* ℚ_[p]) (j : ℚ_[p] →+ Af ℚ), Continuous q ∧ Continuous j ∧ (∀ z, q (j z) = z) ∧ ∀ x, j (q x) = idem (wild p ℚ) * x := by
  classical
  obtain ⟨v, hv, e, c1, c2⟩ : ∃ v, wild p ℚ = {v} ∧ ∃ e : ℚ_[p] ≃+* v.adicCompletion ℚ, Continuous e ∧ Continuous e.symm := by
    let e := Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, hp.out⟩
    refine ⟨_, Set.ext fun v => ?_, e.toRingEquiv, e.continuous, e.symm.continuous⟩
    have := Rat.HeightOneSpectrum.natGenerator_dvd_iff v (n := p)
    rw [← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), Ideal.apply_mem_of_equiv_iff,
      Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator v) hp.out] at this
    exact (((Equiv.eq_symm_apply _).trans Subtype.ext_iff).trans this).symm
  obtain ⟨s, s1, s2⟩ : ∃ s : v.adicCompletion ℚ → Af ℚ, (∀ z, ev v (s z) = z) ∧ ∀ w ≠ v, ∀ z, ev w (s z) = 0 :=
    ⟨RestrictedProduct.single (fun w : Pl ℚ => w.adicCompletionIntegers ℚ) v, fun z => Pi.single_eq_same (M := fun w : Pl ℚ => w.adicCompletion ℚ) v z,
      fun w n z => Pi.single_eq_of_ne (M := fun w : Pl ℚ => w.adicCompletion ℚ) n z⟩
  refine ⟨e.symm.toRingHom.comp (ev v), .mk' (fun z => s (e z)) fun x y => ev_ext fun w => ?_, c2.comp (continuous_ev v),
    continuous_iff_continuousAt.2 fun z => tendsto_fin (Set.finite_singleton v) (fun w n a => by simp [s2 w n]) ?_, by simp [s1], fun x => ev_ext fun w => ?_⟩
  · rcases eq_or_ne w v with rfl | n; simp [s1]; simp [s2 w n]
  · rintro w rfl; simpa [s1] using c1.tendsto z
  · rcases eq_or_ne w v with rfl | n; simp [s1, ev_idem, hv]; simp [s2 w n, ev_idem, hv, n]

variable (K) in
structure Chart where
  d : ℕ
  e : Af K →+ Fin d → ℚ_[p]
  s : (Fin d → ℚ_[p]) →+ Af K
  ρ : Af K →+* Matrix (Fin d) (Fin d) ℚ_[p]
  ce : Continuous e
  cs : Continuous s
  cρ : Continuous ρ
  es : ∀ z, e (s z) = z
  se : ∀ x, s (e x) = idem (wild p K) * x
  mul : ∀ x y, e (x * y) = ρ x *ᵥ e y
  det : ∀ a : K, (ρ (algebraMap K _ a)).det = Algebra.norm ℚ a

theorem exists_coord {E : Type} [Field E] [NumberField E] [Algebra E K] : ∃ (d : ℕ) (b : Fin d → Af K) (c : Fin d → Af K →+ Af E), (∀ i, Continuous (c i)) ∧
    (∀ i x y, c i (up K x * y) = x * c i y) ∧ (∀ i k, c i (b k) = if i = k then 1 else 0) ∧ (∀ y, ∑ i, up K (c i y) * b i = y) ∧
    ∀ a : K, (Matrix.of fun i k => c i (algebraMap K _ a * b k)).det = algebraMap E _ (Algebra.norm E a) := by
  let b := Module.finBasis E K
  refine ⟨_, fun i => algebraMap K _ (b i), fun i => adelicExtension (b.coord i), fun _ => continuous_adelicExtension _, fun _ => adelicExtension_mul _, fun i k => ?_, ?_, fun a => ?_⟩
  · by_cases e : i = k <;> simp [e]
  · refine Kron.RestrictionOfScalars.eq_of_alg (fun a => ?_) (continuous_finset_sum _ fun i _ => (continuous_up.comp' (continuous_adelicExtension _)).mul_const _) continuous_id
    simp only [← map_mul, adelicExtension_algebraMap, up_alg, ← map_sum]
    exact congrArg _ (by simpa only [Algebra.smul_def, b.coord_apply] using b.sum_repr a)
  · rw [Algebra.norm_eq_matrix_det b, RingHom.map_det]
    refine congrArg _ (Matrix.ext fun i k => ?_)
    simp only [← map_mul, adelicExtension_algebraMap]; simp [Algebra.leftMulMatrix_eq_repr_mul]

variable (K) in
theorem nonempty_chart : Nonempty (Chart K p) := by
  obtain ⟨q, j, cq, cj, qj, jq⟩ := exists_padic_retraction p
  obtain ⟨d, b, c, cc, c1, c2, c3, c4⟩ := exists_coord (K := K) (E := ℚ)
  have w : up K (idem (wild p ℚ)) = idem (wild p K) := (Kron.RestrictionOfScalars.up_idem _).trans (congrArg _ (Set.ext fun w =>
    ⟨fun ⟨v, h, e⟩ => by simpa [wild, ← e] using h, fun h => ⟨w.under (𝓞 ℚ), by simpa [wild] using h, rfl⟩⟩))
  have cu := continuous_up (E := ℚ) (K := K)
  generalize up (E := ℚ) K = u at *
  have m : ∀ x y i, q (c i (x * y)) = ∑ k, q (c i (x * b k)) * q (c k y) := fun x y i => by
    conv_lhs => rw [← c3 y, Finset.mul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_left_comm, c1, map_mul, mul_comm]
  exact ⟨{
    d := d
    e := .mk' (fun x i => q (c i x)) fun x y => by ext; simp
    s := .mk' (fun z => ∑ i, u (j (z i)) * b i) fun x y => by simp [add_mul, Finset.sum_add_distrib]
    ρ := .mk' ⟨⟨fun x => .of fun i k => q (c i (x * b k)), by ext; simp [c2, Matrix.one_apply]⟩, fun x y => by
      ext i k; simp only [of_apply, Matrix.mul_apply]; rw [mul_assoc, m]⟩ fun x y => by ext; simp [add_mul]
    ce := continuous_pi fun i => cq.comp (cc i)
    cs := continuous_finset_sum .univ fun i _ => (cu.comp' (cj.comp' (continuous_apply i))).mul_const (b i)
    cρ := continuous_matrix fun i k => cq.comp' ((cc i).comp' (continuous_mul_const (b k)))
    es := fun z => by ext i; simp only [AddMonoidHom.mk'_apply, map_sum (c i), c1, c2]; simp [qj]
    se := fun x => by simp only [AddMonoidHom.mk'_apply, jq, map_mul, w, mul_assoc, ← Finset.mul_sum, c3]
    mul := fun x y => funext (m x y)
    det := fun a => ((q.map_det _).symm.trans (congrArg q (c4 a))).trans (eq_ratCast (q.comp (algebraMap ℚ (Af ℚ))) _) }⟩

theorem wild_fin : (wild p K).Finite := by
  simpa [wild] using Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)}) (by simpa using hp.out.ne_zero)

namespace Chart
variable {p} (C : Chart K p)

def cyc : (Af K)ˣ →* ℚ_[p] := ⟨⟨fun x => (C.ρ x).det * nm x, by simp⟩, fun x y => by simp; ring⟩
theorem cyc_apply (x) : C.cyc x = (C.ρ x).det * nm x := rfl

theorem continuous_cyc : Continuous C.cyc :=
  (C.cρ.comp' Units.continuous_val).matrix_det.mul (isLocallyConstant_norm.comp (Rat.cast : ℚ → ℚ_[p])).continuous

theorem cyc_tame {x : (Af K)ˣ} (h : part (wild p K) x = 1) : C.cyc x = ∏ᶠ v : Pl K, (v.asIdeal.absNorm : ℚ_[p]) ^ WithZero.log (val v x.val) := by
  have e : idem (wild p K) * x.val = idem (wild p K) := add_right_cancel (b := idem (wild p K)ᶜ) (by rw [← coe_part, h, idem_add_compl, Units.val_one])
  have : C.ρ x = 1 := ext_iff_mulVec.2 fun z => by
    rw [one_mulVec, ← C.es z, ← C.mul, ← C.es (C.e (_ * _)), C.se, ← mul_assoc, e, ← C.se, C.es]
  rw [cyc_apply, this, det_one, one_mul, cast_nm_eq_finprod_absNorm_zpow]

variable [IsTotallyComplex K]

theorem cyc_princ (a : Kˣ) : C.cyc (princ a) = 1 := by
  rw [cyc_apply, coe_princ, C.det, norm_princ_eq_inv_abs, abs_of_nonneg (norm_nonneg_of_complex _)]; simp

theorem norm_cyc (x) : ‖C.cyc x‖ = 1 := by
  refine char_ext (f := normHom.toMonoidHom.comp C.cyc) (g := 1) C.continuous_cyc.norm continuous_const (wild_fin p) (by simp [C.cyc_princ]) (fun x h => ?_) x
  show ‖C.cyc x‖ = 1
  rw [C.cyc_tame h]
  refine finprod_induction (fun z : ℚ_[p] => ‖z‖ = 1) norm_one (fun x y a b => by simp [a, b]) fun v => ?_
  by_cases m : v ∈ wild p K
  · have : ev v x.val = 1 := by simpa [coe_part, ev_idem, m] using congrArg (ev v ·.val) h
    simp [val_eq, this]
  rw [norm_zpow, Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 fun d => ?_), _root_.one_zpow]
  have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 K ⧸ v.asIdeal) p d
  rw [addOrderOf_eq_prime_iff, nsmul_eq_mul, mul_eq_zero] at hy
  exact m (Ideal.Quotient.eq_zero_iff_mem.1 (hy.1.resolve_right hy.2))

theorem eq_cyc {ε : (Af K)ˣ →* ℤ_[p]ˣ} (h : IsEps p ε) (x) : ((ε x : ℤ_[p]) : ℚ_[p]) = C.cyc x :=
  char_ext (f := PadicInt.Coe.ringHom.toMonoidHom.comp ((Units.coeHom _).comp ε)) (PadicInt.isOpenEmbedding_coe.continuous.comp ((Units.continuous_val (M := ℤ_[p])).comp h.cont))
    C.continuous_cyc (wild_fin p) (by simp [h.princ, C.cyc_princ]) (fun x e => (h.tame x e).trans (C.cyc_tame e).symm) x

include C in
theorem existsUnique : ∃! ε : (Af K)ˣ →* ℤ_[p]ˣ, IsEps p ε := by
  obtain ⟨f, c, e⟩ : ∃ f : (Af K)ˣ →* ℤ_[p], Continuous f ∧ ∀ x, (f x : ℚ_[p]) = C.cyc x :=
    ⟨⟨⟨fun x => ⟨C.cyc x, (C.norm_cyc x).le⟩, Subtype.ext (map_one C.cyc)⟩, fun x y => Subtype.ext (map_mul C.cyc x y)⟩,
      C.continuous_cyc.subtype_mk _, fun _ => rfl⟩
  exact ⟨f.toHomUnits, ⟨Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩, fun a => Units.ext (Subtype.ext ((e _).trans (C.cyc_princ a))),
    fun x h => (e x).trans (C.cyc_tame h)⟩, fun ε h => MonoidHom.ext fun x => Units.ext (Subtype.ext ((C.eq_cyc h x).trans (e x).symm))⟩

theorem coe_eps (T : Set (Pl K)) (x) : ((eps p T ℤ_[p] x : ℤ_[p]) : ℚ_[p]) = C.cyc (part T x) := by
  simpa [eps] using C.eq_cyc (Classical.epsilon_spec C.existsUnique.exists) (part T x)

end Chart
end ArtinAllFields.Cx.Adic
