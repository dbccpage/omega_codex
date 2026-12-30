import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.HaarLattice
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes
open NumberField IsDedekindDomain WithZero Module Matrix
open Z.K hiding Pl emb psi
set_option linter.unusedSectionVars false
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n] {P : Finset (Pl k)}
  {V : Finset (Pl F)} {p : ℕ} [hp : Fact p.Prime] (β : Basis n k F) (b : (Af k)ˣ)

theorem dif_eq (unr : ¬ (p : ℤ) ∣ NumberField.discr k) {v : Pl F} (h : (p : 𝓞 F) ∈ v.asIdeal) : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = dif k v := by
  refine multiplicity_eq_of_emultiplicity_eq ?_
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 k) (𝓞 F), emultiplicity_mul v.prime, (emultiplicity_eq_zero (b := Ideal.map _ _)).2, add_zero]
  intro d
  have := Ideal.le_of_dvd d (Ideal.mem_map_of_mem _ (discr_mem_differentIdeal k (𝓞 k)))
  obtain ⟨a, b, e⟩ := ((Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd.2 unr).intCast (R := 𝓞 F)
  exact v.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ (by simpa)) (Ideal.mul_mem_left _ _ (by simpa using this)))

theorem norm_ab (X : CMTypeData k p) (h : X.mixed = ∅) (hP : X.conn = P) {x : k} (x0 : x ≠ 0) : ‖X.ι (ab P x)‖ * ∏ σ ∈ X.Φ, ‖X.ι (σ x)‖ = 1 := by
  classical
  have m {w} : w ∈ P ↔ w ∈ X.conn := by rw [hP]; rfl
  obtain ⟨S, hS⟩ := (Ideal.finite_factors (I := .span {(p : 𝓞 k)}) (by simp [hp.out.ne_zero])).exists_finset
  simp only [Set.mem_setOf, Ideal.dvd_span_singleton] at hS
  have ind {σ w} (i : Induces X.ι σ w) : w ∈ S := (hS w).2 ((exists_induces X.ι w).1 ⟨σ, i⟩)
  have eq {σ w} (i : Induces X.ι σ w) {x y : k} (e : w.valuation k x = w.valuation k y) : ‖X.ι (σ x)‖ = ‖X.ι (σ y)‖ :=
    have := Ad.le_iff_of_one (w.valuation k) (X.ι.comp σ) (Ad.norm_le_one i); ((this _ _).2 e.le).antisymm ((this _ _).2 e.ge)
  obtain ⟨a, a0, ha, -⟩ := exists_val S fun w => if w ∈ P then ord w x else 0
  have h1 (w) (k : w ∈ P) : w.valuation _ a = w.valuation _ x := by obtain ⟨σ, -, i⟩ := m.1 k; rw [ha w (ind i), if_pos k, HeckeSeries₂.val_eq w x0]
  have nm : ∏ σ ∈ X.Φ, ‖X.ι (σ x)‖ = ‖X.ι (algebraMap ℚ ℂ (Algebra.norm ℚ a))‖ := by
    rw [Algebra.norm_eq_prod_embeddings, ← (RingHom.equivRatAlgHom (R := k) (S := ℂ)).prod_comp, map_prod, norm_prod]
    refine Finset.prod_subset_one_on_sdiff (Finset.subset_univ _) (fun σ n => ?_) fun σ n => ?_ <;> obtain ⟨w, i, -⟩ := existsUnique_induces X.ι σ
    · refine (eq i (x := a) (y := 1) ?_).trans (by simp)
      rw [ha w (ind i), if_neg fun k => h.subset ⟨m.1 k, σ, (Finset.mem_sdiff.1 n).2, i⟩]; simp
    · exact (eq i (h1 w (m.2 ⟨σ, n, i⟩))).symm
  have pr := FinitePlace.prod_eq_inv_abs_norm a0
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at pr
  replace pr := (finprod_eq_prod_of_mulSupport_subset (fun w => FinitePlace.mk w a) (s := P ∪ (HeckeSeries₂.finite_ord a0).toFinset)
    fun w n => Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 fun e => n (by simp only [mk_eq w a0, e, neg_zero, zpow_zero]))).symm.trans pr
  have : ‖X.ι (ab P a)‖ = ‖X.ι (∏ w ∈ P ∪ (HeckeSeries₂.finite_ord a0).toFinset, FinitePlace.mk w a : ℝ)‖ := by
    simp only [ab_eq P a0, mk_eq _ a0, Complex.ofReal_prod, map_prod, norm_prod]
    refine Finset.prod_subset Finset.subset_union_left fun w _ n => ?_
    by_cases s : w ∈ S
    · simp [ord, ha w s, n]
    suffices ‖(w.asIdeal.absNorm : ℂ_[p])‖ = 1 by simp [this]
    refine (IsUltrametricDist.norm_natCast_le_one _ _).eq_of_not_lt fun l => s ((hS w).2 ?_)
    have := w.isMaximal
    obtain ⟨y, e⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 k ⧸ w.asIdeal) p (Ad.norm_nat.1 l)
    rw [addOrderOf_eq_prime_iff, nsmul_eq_mul, mul_eq_zero] at e
    exact Ideal.Quotient.eq_zero_iff_mem.1 (e.1.resolve_right e.2)
  rw [← ab_congr P h1, this, pr, nm, ← norm_mul, ← map_mul]
  have := (Algebra.norm_ne_zero_iff (R := ℚ)).2 a0
  generalize Algebra.norm ℚ a = q at this
  obtain e | e := abs_choice q <;> simp [e, this]

theorem coordinate_dotProduct_eq_trace (y l : F) : scaledAdelicCoordinates β.traceDual b y ⬝ᵥ scaledAdelicCoordinates β b⁻¹ l = algebraMap k _ (Algebra.trace k F (y * l)) := by
  conv_rhs => rw [← β.sum_repr l]
  simp only [Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_mul_mul_comm _ _ _ _).trans (by simp [mul_comm])

theorem denseRange_coordinateMap : DenseRange (scaledAdelicCoordinates β b) :=
  ((MulAction.surjective b).denseRange.comp (Ad.dense_diag (k := k) (n := n)) (continuous_const_smul b)).mono (Set.range_subset_iff.2
    (β.equivFun.surjective.forall.2 fun y => ⟨y, rfl⟩))

variable (hV : ∀ v, v ∈ V ↔ v.under (𝓞 k) ∈ P)
include hV

theorem psi_trace (y : F) : Z.K.psi k (-(idem (P : Set (Pl k)) * algebraMap k _ (Algebra.trace k F y))) = Zeta.psi (V : Set (Pl F)) y := by
  obtain ⟨t, h, h'⟩ := HeckeSeries₂.exists_part V.finite_toSet y
  have one : (Ad.integralFiniteAdeles₈ k : Set (Af k)) ⊆ {x | Z.K.psi k x = 1} :=
    Ad.of_dense Ad.denseRange_algebraMap Ad.isOpen_integral_finiteAdeles₂ (isClosed_eq Ad.continuous_psi continuous_const) fun a m => by
      obtain ⟨a, rfl⟩ := Ad.of_alg_mem m
      exact (Ad.psi_spec.2 _).trans (Ad.eQ_eq_one.2 ⟨_, Algebra.coe_trace_int a⟩)
  have : Z.K.psi k (algebraMap k _ (Algebra.trace k F t) - idem (P : Set (Pl k)) * algebraMap k _ (Algebra.trace k F y)) = 1 := one fun w => by
    rw [Ad.val_eq, map_sub, map_mul, Ad.ev_idem]
    split_ifs with m
    · rw [one_mul, ← map_sub, ← map_sub, ← map_sub, ← Ad.val_eq, Ad.val_alg]; exact trace_mem hV h w m
    · rw [zero_mul, sub_zero, ← Ad.val_eq, Ad.val_alg]; exact trace_le fun v e => h' v fun k => m (e ▸ (hV v).1 k)
  rw [← neg_add_cancel_left (algebraMap k (Af k) (Algebra.trace k F t)) (-_), ← sub_eq_add_neg, AddChar.map_add_eq_mul, this, ← map_neg, psi_algebraMap, HeckeSeries₂.psi_eq h h']
  simp

theorem has_schwartz {M : ℕ} (M0 : M ≠ 0) {H Λ : AddSubgroup F} (hΛ : ∀ y, y ∈ Λ ↔ scaledAdelicCoordinates β.traceDual b y ∈ box P 0 (M : k)) (le : H ≤ Λ) (fin : H.relIndex Λ ≠ 0)
    {l : F} (h : ∀ y ∈ H, Zeta.psi (V : Set (Pl F)) (y * l) = 1) (x) (a : ℂ) :
    Has H (fun y => (box .univ x (M : k)).indicator (fun _ => a) (cd β b P (l, y)) * Zeta.psi (V : Set (Pl F)) (y * l))
      (a * schwartz P x M (scaledAdelicCoordinates β b⁻¹ l) * (H.relIndex Λ / ab P (M : k) ^ Fintype.card n : ℝ)) := by
  classical
  have M0 : (M : k) ≠ 0 := Nat.cast_ne_zero.2 M0
  have glue (y) : cd β b P (l, y) ∈ box .univ x (M : k) ↔ scaledAdelicCoordinates β.traceDual b y ∈ box P x (M : k) ∧ scaledAdelicCoordinates β b⁻¹ l ∈ box (↑P)ᶜ x (M : k) := by
    rw [← Ad.glue_mem, add_comm]; rfl
  by_cases hl : scaledAdelicCoordinates β b⁻¹ l ∈ box (↑P)ᶜ x (M : k)
  swap
  · simp [Has, glue, hl, Ad.schwartz_zero hl, hasSum_zero]
  let ψ : AddChar (n → Af k) ℂ := ⟨fun u => Z.K.psi k (-(idem (P : Set (Pl k)) * (u ⬝ᵥ scaledAdelicCoordinates β b⁻¹ l))), by simp,
    fun _ _ => by rw [add_dotProduct, mul_add, neg_add, AddChar.map_add_eq_mul]⟩
  have lc : IsLocallyConstant ψ := psi_const.comp_continuous (continuous_const.mul (continuous_id.dotProduct continuous_const)).neg
  have val (y) : ψ (scaledAdelicCoordinates β.traceDual b y) = Zeta.psi (V : Set (Pl F)) (y * l) := by rw [← psi_trace hV, ← coordinate_dotProduct_eq_trace β b]; rfl
  obtain ⟨y₀, m₀, e₀⟩ := (denseRange_coordinateMap β.traceDual b).exists_mem_open ((isClopen_box P x M0).2.inter (lc.isOpen_fiber (ψ x))) ⟨x, Ad.mem_box_self _ _, rfl⟩
  have mem (y) : y - y₀ ∈ Λ ↔ scaledAdelicCoordinates β.traceDual b y ∈ box P x (M : k) := by
    rw [hΛ, map_sub, ← Ad.sub_mem_box (x := x), ← sub_add_sub_cancel _ (scaledAdelicCoordinates β.traceDual b y₀) x]
    exact ((Ad.boxGrp n P (M : k)).add_mem_cancel_right (Ad.sub_mem_box.2 m₀)).symm
  have co : (∀ y ∈ Λ, ψ (scaledAdelicCoordinates β.traceDual b y) = 1) ↔ scaledAdelicCoordinates β b⁻¹ l ∈ coset P x M := by
    refine ⟨fun h => ⟨hl, fun u m => ?_⟩, fun h y m => ?_⟩
    · simpa [ψ, AddChar.map_neg_eq_inv] using Ad.of_dense (denseRange_coordinateMap β.traceDual b) (isClopen_box P 0 M0).2 (lc.isClosed_fiber 1)
        (fun y m => h y ((hΛ y).2 m)) (a := u) fun i w _ => m i w trivial
    have := h.2 _ ((Ad.glue_mem (P := P)).2 ⟨(hΛ y).1 m, Ad.mem_box_self _ _⟩)
    simpa [ψ, AddChar.map_neg_eq_inv, Ad.idem_idem] using this
  have := HasSum.mul_left a (has_coset le fin (ψ.compAddMonoidHom (scaledAdelicCoordinates β.traceDual b)) (fun y m => (val y).trans (h y m)) y₀)
  simp only [AddChar.compAddMonoidHom_apply, co, show ψ (scaledAdelicCoordinates β.traceDual b y₀) = ψ x from e₀] at this
  refine (congrArg₂ (HasSum · ·) (funext fun c => ?_) ?_).mp this
  · simp [Set.indicator_apply, glue, hl, mem, val]
  rw [schwartz, Set.indicator_apply, finprod_mem_coe_finset, show ∏ w ∈ P, FinitePlace.mk w (M : k) = ab P (M : k) from rfl]
  have := Complex.ofReal_ne_zero.2 (ab_pos P M0).ne'
  split_ifs
  · simp only [ψ, AddChar.coe_mk]; push_cast; field_simp
  · simp

theorem sum_schwartz (hd : ∀ v ∈ V, multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = dif k v) {b₀ : k} (b0 : b₀ ≠ 0) (hb : ∀ w ∈ P, w.valuation k b₀ = Ad.val w b.1)
    {A : Type} [Fintype A] {a : A → ℂ} {x : A → n → Af k} {M : ℕ} {γ : F} {G : F × F → ℂ} (M0 : M ≠ 0) (γ0 : γ ≠ 0)
    (hG : ∀ z, ∑ q, (box .univ (x q) (M : k)).indicator (fun _ => a q) (cd β b P z) = G z) (su : ∀ z, G z ≠ 0 → ∀ v ∈ V, v.valuation F (γ * z.2) = 1) (l : F) :
    ∑ q, a q * schwartz P (x q) M (scaledAdelicCoordinates β b⁻¹ (γ * l)) = √(ab P (Algebra.discr k β * b₀ ^ (2 * Fintype.card n))) * nrm (V : Set (Pl F)) γ *
      transform (V : Set (Pl F)) (fun z => G (γ * z.1, (γ * z.2.1)⁻¹)) l := by
  classical
  have M1 : (M : k) ≠ 0 := Nat.cast_ne_zero.2 M0
  obtain ⟨e, he, di⟩ : ∃ e : Basis n k F, (∀ y, y ∈ lat P e ↔ scaledAdelicCoordinates β.traceDual b y ∈ box P 0 (M : k)) ∧
      Algebra.discr k e * (Algebra.discr k β * b₀ ^ (2 * Fintype.card n)) = (M ^ Fintype.card n) ^ 2 := by
    refine ⟨β.traceDual.unitsSMul fun _ => .mk0 (M / b₀) (div_ne_zero M1 b0), fun y => ?_, ?_⟩
    · rw [mem_lat, Ad.mem_box]
      exact forall₃_congr fun i w m => by
        simp [scaledAdelicCoordinates, Units.smul_def, hb w m, div_mul_eq_mul_div, div_le_one₀ ((w.valuation k).pos_iff.2 M1)]
    have h := discr_eq β.traceDual β
    rw [det_dual, sq, mul_assoc, left_eq_mul₀ (Algebra.discr_not_zero_of_basis k β)] at h
    rw [discr_eq β.traceDual, Basis.det_unitsSMul_self, pow_mul']
    simp only [Units.val_mk0, Finset.prod_const, Finset.card_univ, div_pow]
    field_simp; linear_combination h
  obtain ⟨t, t0, ht⟩ := exists_small V ({1, γ, γ * l} ∪ Finset.univ.image e.traceDual)
  have le : ball V t ≤ lat P e := fun y m => mem_lat.2 fun i => by
    rw [← e.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm]
    exact trace_mem hV fun v k => (ht _ (by simp) y m v k).le
  have ix := index_eq hV t0 (fun v m => by simpa using (ht 1 (by simp) t (fun _ _ => le_rfl) v m).le) le
  have Mp := ab_pos P M1
  have tp := ab_pos V t0
  have Np (v : Pl F) : 0 < (v.asIdeal.absNorm : ℝ) ^ dif k v := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))) _
  have Dp := Real.sqrt_pos.2 (Finset.prod_pos (s := V) fun v _ => Np v)
  replace ix := congrArg (fun r => √(r * ab P (Algebra.discr k β * b₀ ^ (2 * Fintype.card n)))) ix
  beta_reduce at ix
  rw [mul_assoc, ← map_mul, di, map_pow, map_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_sq (by positivity)] at ix
  have fin := Nat.cast_ne_zero.1 (left_ne_zero_of_mul (left_ne_zero_of_mul (ix.trans_ne (mul_pos Dp (pow_pos Mp _)).ne')))
  have one (y) (m : y ∈ ball V t) : Zeta.psi (V : Set (Pl F)) (y * (γ * l)) = 1 := HeckeSeries₂.psi_eq_one fun v k => mul_comm y _ ▸ (ht (γ * l) (by simp) y m v k).le
  have h1 := hasSum_sum (s := .univ) fun q _ => has_schwartz β b hV M0 he le fin one (x q) (a q)
  simp only [← Finset.sum_mul, hG] at h1
  have h2 := h1.unique (has_mean V t0 γ0 (ht γ (by simp) t fun _ _ => le_rfl) (f := fun y => G (γ * l, y) * Zeta.psi (V : Set (Pl F)) (y * (γ * l)))
    (fun y u m => by
      rw [add_mul, HeckeSeries₂.psi_add V.finite_toSet, one u m, mul_one, ← hG, ← hG]
      have glue (y) : cd β b P (γ * l, y) = idem (P : Set (Pl k)) • scaledAdelicCoordinates β.traceDual b y + idem (P : Set (Pl k))ᶜ • scaledAdelicCoordinates β b⁻¹ (γ * l) := by rw [add_comm]; rfl
      have mem (x) : scaledAdelicCoordinates β.traceDual b (y + u) ∈ box P x (M : k) ↔ scaledAdelicCoordinates β.traceDual b y ∈ box P x (M : k) := by
        simp only [← Ad.sub_mem_box (x := x), map_add, add_sub_right_comm]
        exact (Ad.boxGrp n P (M : k)).add_mem_cancel_right ((he u).1 (le m))
      simp only [Set.indicator_apply, glue, Ad.glue_mem, mem]) fun y h => su _ (left_ne_zero_of_mul h))
  simp only [show ∀ u : F, (γ * u)⁻¹ * (γ * l) = l / u from fun u => by rw [inv_mul_eq_div, mul_div_mul_left _ _ γ0]] at h2
  have hv : Zeta.vol (V : Set (Pl F)) = (∏ v ∈ V, (1 - (v.asIdeal.absNorm : ℝ)⁻¹)) / √(∏ v ∈ V, (v.asIdeal.absNorm : ℝ) ^ dif k v) := by
    rw [Zeta.vol, finprod_mem_coe_finset, Real.sqrt_prod _ fun v _ => (Np v).le, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun v m => by rw [hd v m]
  rw [transform, hv, show nrm (V : Set (Pl F)) γ = (ab V γ : ℂ)⁻¹ by rw [nrm, finprod_mem_coe_finset, ab_eq V γ0]; simp]
  have alg {i t c D m : ℝ} {S U g e : ℂ} (h : i * t * c = D * m) (D0 : 0 < D) (m0 : 0 < m) (k : S * (i / m : ℝ) = U / g / t * e) : S = c * g⁻¹ * (U / D * e) := by
    have n := left_ne_zero_of_mul (h.trans_ne (by positivity))
    obtain rfl := eq_div_of_mul_eq n ((mul_comm _ _).trans h)
    rw [eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 (div_ne_zero (left_ne_zero_of_mul n) m0.ne')) k]
    have := Complex.ofReal_ne_zero.2 D0.ne'
    push_cast; field_simp
  refine (alg ix Dp (pow_pos Mp _) h2).trans ?_
  push_cast; rfl

end ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes
