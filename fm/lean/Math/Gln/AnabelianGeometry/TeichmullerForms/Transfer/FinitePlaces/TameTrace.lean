import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.SpectralNorm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Spectral
open Filter Module Topology

variable {K L : Type} [Field K] [Field L] {k : AbsoluteValue K ℝ}

theorem exists_denominatorInv_finset {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (hk : IsNonarchimedean k) (e : Basis ι K V) {B : Set V} (he : ∀ i, e i ∈ B) {c R : ℝ}
    (hB : ∀ b ∈ B, ∀ i, k (e.repr b i) ≤ c) (hR : 1 < R) : ∃ S : Finset V, ↑S ⊆ B ∧
      ∀ (φ : V →ₗ[K] K) (M : ℝ), 0 ≤ M → (∀ s ∈ S, k (φ s) ≤ M) → ∀ b ∈ B, k (φ b) ≤ R * M := by
  classical
  let D := (fun f => k (e.det f)) '' {f : ι → V | ∀ i, f i ∈ B}
  have hD : BddAbove D := ⟨_, Set.forall_mem_image.2 fun f hf =>
    Matrix.det_le (A := e.toMatrix f) fun i j => hB _ (hf j) i⟩
  have h1 : 1 ∈ D := ⟨e, he, by simp [e.det_self]⟩
  have h0 : 0 < sSup D := one_pos.trans_le (le_csSup hD h1)
  have hR0 := one_pos.trans hR
  obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨1, h1⟩ (div_lt_self h0 hR)
  have hpos : 0 < k (e.det f) := (div_pos h0 hR0).trans hlt
  obtain ⟨hi, hs⟩ := (e.is_basis_iff_det (v := f)).2 (k.pos_iff.1 hpos).isUnit
  refine ⟨Finset.univ.image f, by simpa [Set.range_subset_iff] using hf, fun φ M hM h b hb => ?_⟩
  rw [← (Basis.mk hi hs.ge).sum_repr b, map_sum]
  refine sum_le hk (by positivity) fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  refine mul_le_mul (le_of_mul_le_mul_left ?_ hpos) (h _ (by simp)) (k.nonneg _) hR0.le
  have : e.det f * (Basis.mk hi hs.ge).repr b i = e.det (Function.update f i b) :=
    LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update hi hs.ge i) b
  rw [← map_mul, this]
  refine (le_csSup hD ⟨_, fun j => ?_, rfl⟩).trans ((div_lt_iff₀ hR0).1 hlt).le
  by_cases hj : j = i
  · simpa [hj]
  · simpa [hj] using hf j

variable [Algebra K L]

theorem exists_approximation (hk : k.IsNontrivial) {S : Set (AbsoluteValue L ℝ)} (hS : S.Finite)
    (h : ∀ w ∈ S, ∀ a, w (algebraMap K L a) = k a) (f : AbsoluteValue L ℝ → L)
    {ε : AbsoluteValue L ℝ → ℝ} (hε : ∀ w, 0 < ε w) : ∃ b, ∀ w ∈ S, w (b - f w) < ε w := by
  have := hS.to_subtype
  obtain ⟨a, ha⟩ := hk.exists_abv_gt_one
  have hd := AbsoluteValue.denseRange_algebraMap_pi (v := fun w : S => w.1)
    (fun w => ⟨algebraMap K L a, by simpa using k.pos_iff.1 (one_pos.trans ha), by
      rw [h _ w.2]; exact ha.ne'⟩) fun w w' hne he => by
      obtain ⟨c, -, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 he
      have h1 : k a ^ c = k a ^ (1 : ℝ) := by simpa [h _ w.2, h _ w'.2] using congrFun hc (algebraMap K L a)
      obtain rfl := (Real.rpow_right_inj (one_pos.trans ha) ha.ne').1 h1
      exact hne (Subtype.ext (AbsoluteValue.ext fun b => by simpa using congrFun hc b))
  obtain ⟨b, hb⟩ := hd.exists_mem_open
    (isOpen_set_pi Set.finite_univ fun (w : S) _ =>
      Metric.isOpen_ball (x := algebraMap L (WithAbs w.1) (f w)) (ε := ε w))
    ⟨_, fun w _ => Metric.mem_ball_self (hε w)⟩
  exact ⟨b, fun w hw => mem_ball_iff_norm.1 (hb ⟨w, hw⟩ trivial)⟩

variable {Ω : Type} [Field Ω] [Algebra K Ω]

open scoped Classical in
theorem card_eq_mul {G D : Subgroup (L ≃ₐ[K] L)} (hD : D ≤ G) (A : Finset (L →ₐ[K] Ω))
    (h : ∀ σ ∈ A, ∀ g ∈ G, σ.comp g.toAlgHom ∈ A ↔ g ∈ D) :
    A.card = (A.image fun σ => {τ | ∃ g ∈ G, σ.comp g.toAlgHom = τ}).card * Nat.card D := by
  rw [Finset.card_eq_sum_card_image (fun σ : L →ₐ[K] Ω => {τ | ∃ g ∈ G, σ.comp g.toAlgHom = τ}) A]
  refine Finset.sum_const_nat (Finset.forall_mem_image.2 fun σ hσ => ?_)
  rw [← Nat.card_eq_finsetCard]
  refine (Nat.card_eq_of_bijective (fun g : D => ⟨σ.comp g.1.toAlgHom, ?mem⟩) ⟨?_, ?_⟩).symm
  case mem =>
    refine Finset.mem_filter.2 ⟨(h σ hσ g (hD g.2)).2 g.2, Set.ext fun τ => ⟨?_, ?_⟩⟩
    · rintro ⟨g', hg', rfl⟩
      exact ⟨g * g', mul_mem (hD g.2) hg', rfl⟩
    · rintro ⟨g', hg', rfl⟩
      exact ⟨g.1⁻¹ * g', mul_mem (inv_mem (hD g.2)) hg', by ext; simp⟩
  · intro g g' he
    ext b
    exact σ.injective (congrArg (fun τ => τ.1 b) he)
  · rintro ⟨τ, hτ⟩
    obtain ⟨hA, he⟩ := Finset.mem_filter.1 hτ
    obtain ⟨g, hg, rfl⟩ := (Set.ext_iff.1 he τ).1 ⟨1, one_mem _, rfl⟩
    exact ⟨⟨g, (h σ hσ g hg).1 hA⟩, rfl⟩

variable [FiniteDimensional K L] [CharZero K] (G : Subgroup (L ≃ₐ[K] L)) {n : ℕ}

open scoped Classical in
theorem localDegree_dvd [IsAlgClosed Ω] (hn : finrank K L ≤ n * Nat.card G) (w : AbsoluteValue Ω ℝ)
    (σ₀ : L →ₐ[K] Ω) :
    (Finset.univ.filter fun σ : L →ₐ[K] Ω => restrict w σ.toRingHom = restrict w σ₀.toRingHom).card ∣
      n.factorial * Nat.card G := by
  let D : Subgroup (L ≃ₐ[K] L) :=
    { carrier := {g | ∀ b, w (σ₀ (g b)) = w (σ₀ b)}
      one_mem' _ := rfl
      mul_mem' hg hg' b := (hg _).trans (hg' b)
      inv_mem' {g} hg b := by simpa using (hg (g⁻¹ b)).symm }
  rw [card_eq_mul (inf_le_left : G ⊓ D ≤ G)]
  · refine mul_dvd_mul (Nat.dvd_factorial
      (Finset.card_pos.2 (.image ⟨σ₀, by rw [Finset.mem_filter_univ]⟩ _)) ?_)
      (Subgroup.card_dvd_of_le inf_le_left)
    rw [← AlgHom.card K L Ω, ← Finset.card_univ, card_eq_mul (le_refl G) _ (by simp)] at hn
    exact (Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))).trans
      (Nat.le_of_mul_le_mul_right hn Nat.card_pos)
  · intro σ hσ g hg
    have hσ' : ∀ b, w (σ b) = w (σ₀ b) := DFunLike.congr_fun (Finset.mem_filter.1 hσ).2
    have : g ∈ D ↔ ∀ b, w (σ₀ (g b)) = w (σ₀ b) := Iff.rfl
    simp [hg, this, AbsoluteValue.ext_iff, hσ']

theorem exists_le_trace [IsAlgClosed Ω] (hk : k.IsNontrivial) (hn : finrank K L ≤ n * Nat.card G)
    {w : AbsoluteValue Ω ℝ} (hw : Extends (algebraMap K Ω) k w) (σ₀ : L →ₐ[K] Ω) {δ : L}
    (hδ : 1 ≤ w (σ₀ δ)) : ∃ b : L, (∀ σ : L →ₐ[K] Ω, w (σ b) ≤ 1) ∧
      k (n.factorial * Nat.card G : ℕ) ≤ k (Algebra.trace K L (b * δ)) := by
  classical
  have h0 : δ ≠ 0 := by rintro rfl; norm_num at hδ
  set N := n.factorial * Nat.card G
  have hN : 0 < k N := k.pos (Nat.cast_ne_zero.2 (mul_ne_zero n.factorial_ne_zero Nat.card_pos.ne'))
  let r (σ : L →ₐ[K] Ω) := restrict w σ.toRingHom
  obtain ⟨e, he⟩ := exists_approximation hk (Set.finite_range r)
    (Set.forall_mem_range.2 fun σ a => by simpa [r] using hw.2 a) (fun u => if u = r σ₀ then 1 else 0)
    (ε := fun u => min (k N) (u δ)) fun u => lt_min hN (u.pos h0)
  simp only [Set.forall_mem_range, lt_min_iff] at he
  refine ⟨e / δ, fun σ => ?_, ?_⟩
  · change r σ (e / δ) ≤ 1
    rw [map_div₀, div_le_one ((r σ).pos h0), ← sub_add_cancel e (if r σ = r σ₀ then 1 else 0)]
    refine (isNonarchimedean_restrict hw.1 _ _ _).trans (max_le (he σ).2.le ?_)
    split_ifs with h
    · rw [map_one, h]; exact hδ
    · simp
  have h1 : k N ≤ w (∑ σ : L →ₐ[K] Ω, σ (if r σ = r σ₀ then 1 else 0)) := by
    rw [← hw.2, map_natCast]
    refine (natCast_le_of_dvd hw.1 (localDegree_dvd G hn w σ₀)).trans_eq (congrArg w ?_)
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun σ _ => by rw [apply_ite σ, map_one, map_zero]
  have h2 : w (∑ σ : L →ₐ[K] Ω, σ (e - if r σ = r σ₀ then 1 else 0)) < k N :=
    sum_lt hw.1 hN fun σ _ => (he σ).1
  rw [div_mul_cancel₀ _ h0, ← hw.2 (Algebra.trace K L e), trace_eq_sum_embeddings]
  rw [← hw.1.add_eq_right_of_lt w.map_neg (h2.trans_le h1), ← Finset.sum_add_distrib] at h1
  simpa only [map_sub, sub_add_cancel] using h1

variable (k L) in
def HasTestSet (ε : ℝ) : Prop :=
  ∃ S : Finset L, (∀ s ∈ S, ∀ w, Extends (algebraMap K L) k w → w s ≤ 1) ∧
    ∀ δ, (∀ s ∈ S, k (Algebra.trace K L (s * δ)) ≤ ε) → ∀ w, Extends (algebraMap K L) k w → w δ ≤ 1

theorem hasTestSet (hk : IsNonarchimedean k) (hk' : k.IsNontrivial)
    (hn : finrank K L ≤ n * Nat.card G) {ε : ℝ} (hε : 0 < ε) (hε' : ε < k (n.factorial * Nat.card G : ℕ)) :
    HasTestSet L k ε := by
  classical
  obtain ⟨w, hw⟩ := exists_extends hk (AlgebraicClosure K)
  let B := {b : L | ∀ σ : L →ₐ[K] AlgebraicClosure K, w (σ b) ≤ 1}
  have hs (b : L) : ∃ a : Kˣ, a • b ∈ B := by
    obtain ⟨a, ha0, ha⟩ := hk'.exists_abv_lt_one
    obtain ⟨m, hm⟩ := (eventually_all.2 fun σ : L →ₐ[K] AlgebraicClosure K =>
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (k.nonneg a) ha).mul_const (w (σ b))).eventually_le_const
        (u := 1) (by simp)).exists
    exact ⟨.mk0 (a ^ m) (pow_ne_zero _ ha0), fun σ => by simpa [Algebra.smul_def, hw.2] using hm σ⟩
  choose a ha using hs
  obtain ⟨e, he⟩ : ∃ e : Basis (Fin (finrank K L)) K L, ∀ i, e i ∈ B :=
    ⟨(finBasis K L).unitsSMul fun i => a (finBasis K L i), fun i => by
      rw [Basis.unitsSMul_apply]; exact ha _⟩
  have hb (i) : ∀ᶠ c in atTop, ∀ b ∈ B, k (e.repr b i) ≤ c := by
    obtain ⟨f, hf⟩ := ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).surjective (e.coord i)
    filter_upwards [eventually_ge_atTop 0,
      eventually_all.2 fun σ : L →ₐ[K] AlgebraicClosure K => eventually_ge_atTop (w (σ f))] with c h0 hc b hb
    have : Algebra.trace K L (f * b) = e.repr b i := LinearMap.congr_fun hf b
    rw [← this, ← hw.2, trace_eq_sum_embeddings]
    refine sum_le hw.1 h0 fun σ _ => ?_
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_right (w.nonneg _) (hb σ)).trans (hc σ)
  obtain ⟨c, hc⟩ := (eventually_all.2 hb).exists
  obtain ⟨R, hR, hR'⟩ := exists_between ((one_lt_div hε).2 hε')
  obtain ⟨S, hS, h⟩ := exists_denominatorInv_finset hk e he (fun b hb i => hc i b hb) hR
  refine ⟨S, fun s hs _ => le_of_embeddings hw (hS hs), fun δ hδ _ => le_of_embeddings hw fun σ => ?_⟩
  by_contra! hσ
  obtain ⟨b, hb, hle⟩ := exists_le_trace G hk' hn hw σ hσ.le
  exact (hle.trans (h (Algebra.trace K L ∘ₗ LinearMap.mulRight K δ) ε hε.le hδ b hb)).not_gt
    ((lt_div_iff₀ hε).1 hR')

theorem HasTestSet.of_algHom {M : Type} [Field M] [Algebra K M] [FiniteDimensional K M] {ε : ℝ}
    (h : HasTestSet M k ε) (j : L →ₐ[K] M) : HasTestSet L k ε := by
  classical
  let _ := j.toRingHom.toAlgebra
  have : IsScalarTower K L M := .of_algHom j
  have : FiniteDimensional L M := .right K L M
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have H {w w'} (hw : Extends (algebraMap K L) k w) (hw' : Extends (algebraMap L M) w w') :
      Extends (algebraMap K M) k w' :=
    ⟨hw'.1, fun a => by rw [IsScalarTower.algebraMap_apply K L M, hw'.2, hw.2]⟩
  obtain ⟨S, hS, h⟩ := h
  refine ⟨S.image (Algebra.trace L M), Finset.forall_mem_image.2 fun s hs w hw => ?_, fun δ hδ w hw => ?_⟩
  · obtain ⟨w', hw'⟩ := exists_extends hw.1 (AlgebraicClosure L)
    rw [← hw'.2, trace_eq_sum_embeddings]
    exact sum_le hw'.1 zero_le_one fun σ _ => hS s hs (restrict w' σ)
      (H hw ⟨isNonarchimedean_restrict hw'.1 _, fun a => by simpa using hw'.2 a⟩)
  · obtain ⟨w', hw'⟩ := exists_extends hw.1 M
    rw [← hw'.2]
    refine h _ (fun s hs => ?_) w' (H hw hw')
    rw [← Algebra.trace_trace (S := L), mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    exact hδ _ (Finset.mem_image_of_mem _ hs)

theorem hasTestSet_of_isGalois (X : Type) {F : Type} [Field X] [Field F] [Algebra K X] [Algebra X F]
    [Algebra K F] [IsScalarTower K X F] [FiniteDimensional K X] [IsGalois X F] (j : L →ₐ[K] F)
    (hk : IsNonarchimedean k) (hk' : k.IsNontrivial) (h : ∀ f : F, k (minpoly X f).natDegree = 1) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < k (finrank K X).factorial) : HasTestSet L k ε := by
  let e := finBasis K L
  obtain ⟨M, _, _, hM⟩ : ∃ M : IntermediateField X F, FiniteDimensional X M ∧ IsGalois X M ∧
      Set.range (j ∘ e) ⊆ M :=
    ⟨FiniteGaloisIntermediateField.adjoin X (Set.range (j ∘ e)), inferInstance, inferInstance,
      FiniteGaloisIntermediateField.subset_adjoin X _⟩
  have : FiniteDimensional K M := .trans K X M
  have hj (b : L) : j b ∈ (M.restrictScalars K).toSubalgebra := by
    rw [← e.sum_repr b, map_sum]
    exact sum_mem fun i _ => by rw [map_smul]; exact (M.restrictScalars K).smul_mem (hM ⟨i, rfl⟩)
  let φ : (M ≃ₐ[X] M) →* M ≃ₐ[K] M := .mk' (AlgEquiv.restrictScalars K) fun _ _ => rfl
  have hc : Nat.card φ.range = finrank X M := (Nat.card_congr (MonoidHom.ofInjective (f := φ)
    (AlgEquiv.restrictScalars_injective K)).toEquiv).symm.trans (IsGalois.card_aut_eq_finrank X M)
  refine (hasTestSet φ.range (n := finrank K X) hk hk' (by rw [hc, finrank_mul_finrank]) hε ?_).of_algHom
    (j.codRestrict _ hj)
  obtain ⟨f, hf⟩ := Field.exists_primitive_element X M
  rwa [hc, ← (Field.primitive_element_iff_minpoly_natDegree_eq X f).1 hf, IntermediateField.minpoly_eq,
    Nat.cast_mul, map_mul, h, mul_one]

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Spectral
