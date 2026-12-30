import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.EquivariantMeans
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Sen
open Tilt
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] (γ : Γ p) {x y : Qp p}

def df : Qp p →+ Qp p := (γ : Qp p →+ Qp p) - .id _
theorem df_apply : df γ x = γ x - x := rfl
theorem norm_galois_apply₂ (x : Qp p) : ‖γ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv γ x).symm
theorem pow_fix (h : γ x = x) (n : ℕ) : (γ ^ n) x = x := (MulAction.stabilizer (Γ p) x).pow_mem h n
theorem pow_comm (n : ℕ) (x) : (γ ^ n) (γ x) = γ ((γ ^ n) x) := congr($(pow_mul_comm' γ n) x)
theorem df_pow (n : ℕ) : df γ ((γ ^ n) x) = (γ ^ n) (df γ x) := by simp only [df_apply, map_sub, pow_comm]

theorem near_fix (x : Qp p) : ∀ᶠ g : Γ p in 𝓝 1, g x = x := (stabilizer_isOpen_of_isIntegral x).mem_nhds (one_mem _)

theorem exists_pow_fix (x : Qp p) : ∃ m : ℕ, m ≠ 0 ∧ (γ ^ m) x = x := by
  have := (MulAction.stabilizer (Γ p) x).quotient_finite_of_isOpen (stabilizer_isOpen_of_isIntegral x)
  obtain ⟨m, a, -, b⟩ := (MulAction.stabilizer (Γ p) x).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite γ
  exact ⟨m, a.ne', b⟩

theorem tel (m : ℕ) (x) : ∑ i ∈ .range m, (γ ^ i) (df γ x) = (γ ^ m) x - x := by
  simp only [df_apply, map_sub, ← AlgEquiv.mul_apply, ← pow_succ]; exact Finset.sum_range_sub (fun i => (γ ^ i) x) m

theorem norm_pow_sub (m : ℕ) (x) : ‖(γ ^ m) x - x‖ ≤ ‖df γ x‖ := by
  rw [← tel]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ => (norm_galois_apply₂ ..).le

theorem df_df (h : df γ (df γ x) = 0) : df γ x = 0 := by
  obtain ⟨m, m0, e⟩ := exists_pow_fix γ x
  have := tel γ m x
  simp only [pow_fix γ (sub_eq_zero.1 h), e] at this
  simpa [m0] using this

theorem exists_df (x) : ∃ y, df γ (df γ y) = df γ x ∧ ∀ S : Subfield (Qp p), Set.MapsTo γ S S → x ∈ S → y ∈ S := by
  obtain ⟨m, m0, e⟩ := exists_pow_fix γ x
  have d : ∀ x, df γ (x / m) = df γ x / m := by simp [df_apply, sub_div]
  refine ⟨-(∑ i ∈ .range m, ∑ k ∈ .range i, (γ ^ k) x) / m, ?_, fun S h k =>
    div_mem (neg_mem (sum_mem fun _ _ => sum_mem fun n _ => by rw [AlgEquiv.coe_pow]; exact h.iterate n k)) (natCast_mem ..)⟩
  simp only [d, map_neg, map_sum, df_pow]; simp only [tel, Finset.sum_sub_distrib, e]; simp [m0]

theorem exists_inv : ∃ Y : Qp p →+ Qp p, ∀ x u, df γ (df γ (df γ u)) = df γ x → Y x = df γ u := by
  choose y h _ using exists_df γ
  have k : ∀ x u, df γ (df γ (df γ u)) = df γ x → df γ (y (y x)) = df γ u := fun x u e => by
    rw [← sub_eq_zero, ← map_sub]; exact df_df γ (df_df γ (by simp [h, e]))
  exact ⟨.mk' (fun x => df γ (y (y x))) fun a b => by rw [← map_add]; exact k _ _ (by simp [h]), k⟩

def inv : Qp p →+ Qp p := (exists_inv γ).choose

theorem inv_spec (x) : ∃ u, df γ (df γ (df γ u)) = df γ x ∧ inv γ x = df γ u := by
  choose y h _ using exists_df γ
  exact ⟨y (y x), by rw [h, h], (exists_inv γ).choose_spec _ _ (by rw [h, h])⟩

theorem inv_stable {S : Subfield (Qp p)} (s : Set.MapsTo γ S S) (m : x ∈ S) : inv γ x ∈ S := by
  choose y h k using exists_df γ
  rw [show inv γ x = df γ (y (y x)) from (exists_inv γ).choose_spec _ _ (by rw [h, h])]
  exact S.sub_mem (s (k _ S s (k x S s m))) (k _ S s (k x S s m))

theorem df_inv (x) : df γ (df γ (inv γ x)) = df γ x := by obtain ⟨u, a, b⟩ := inv_spec γ x; rw [b, a]
theorem fix_inv (x) : γ (x - df γ (inv γ x)) = x - df γ (inv γ x) := by rw [← sub_eq_zero, ← df_apply, map_sub, df_inv, sub_self]

theorem inv_map (f : Qp p →+ Qp p) (h : ∀ x, f (γ x) = γ (f x)) (x) : inv γ (f x) = f (inv γ x) := by
  have d : ∀ x, df γ (f x) = f (df γ x) := by simp [df_apply, h]
  obtain ⟨u, a, b⟩ := inv_spec γ x
  rw [b, ← d]; exact (exists_inv γ).choose_spec _ _ (by simp only [d, a])

theorem inv_mul (h : γ y = y) (x) : inv γ (y * x) = y * inv γ x := inv_map γ (.mulLeft y) (by simp [h]) x
theorem inv_pow (m : ℕ) (x) : inv γ ((γ ^ m) x) = (γ ^ m) (inv γ x) := inv_map γ (γ ^ m : Γ p) (pow_comm γ m) x

theorem norm_inv_level {m : ℕ} (h : (γ ^ m) x = x) : ‖(m : Qp p)‖ * (‖(m : Qp p)‖ * ‖inv γ x‖) ≤ ‖x‖ := by
  have k : ∀ u, (γ ^ m) (df γ u) = df γ u → ‖(m : Qp p)‖ * ‖df γ u‖ ≤ ‖df γ (df γ u)‖ := fun u e => by
    have z := df_df γ (x := ∑ i ∈ .range m, (γ ^ i) u) (by simp only [map_sum, df_pow]; rw [tel, e, sub_self])
    simp only [map_sum, df_pow] at z
    have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .range m) (norm_nonneg _) fun i _ => norm_pow_sub γ i (df γ u)
    rw [Finset.sum_sub_distrib, z] at this
    simpa using this
  obtain ⟨u, -, b⟩ := inv_spec γ x
  have := k u (by rw [← b, ← inv_pow, h])
  rw [← b] at this
  refine (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans ((k _ (by rw [← df_pow, ← inv_pow, h])).trans ?_)
  rw [df_inv]; exact (Tilt.norm_sub_le_max_ultrametric₃ _ _).trans (max_le (norm_galois_apply₂ γ x).le le_rfl)

theorem norm_inv_root (z : P.Roots p) (h : ‖chi γ - 1‖ < ‖(p : ℤ_[p])‖) (a : ℚ_[p]) : ‖(p : Qp p) * inv γ (ee z a)‖ ≤ 1 := by
  have G : ∀ (g : Γ p) a, g (ee z a) = ee z (↑(chi g - 1) * a) * ee z a := fun g a => by
    rw [gal_rootOfUnityChar, ← AddChar.map_add_eq_mul]; congr 1; push_cast; ring
  have n1 : ∀ a, ‖ee z a‖ = 1 := fun a => (exists_prime_pow_torsion z a).elim fun n e => (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.1.pos n, e⟩).norm_eq_one
  have N : ∀ n : ℕ, ‖↑(chi (γ ^ p ^ n) - 1) * a‖ = (p : ℝ)⁻¹ ^ n * ‖↑(chi γ - 1) * a‖ := fun n => by
    simp only [norm_mul, PadicInt.padic_norm_e_of_padicInt]; rw [chi_pow, norm_pow_p_pow h, PadicInt.norm_p]; ring
  by_cases f : ‖↑(chi γ - 1) * a‖ ≤ 1
  · rw [show inv γ (ee z a) = df γ 0 from (exists_inv γ).choose_spec _ _ (by rw [df_apply γ (x := ee z a), G, (rootOfUnityChar_eq_one_iff z).2 f]; simp)]; simp
  obtain ⟨n, l, u⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => (p : ℝ)⁻¹ ^ n * ‖↑(chi γ - 1) * a‖ ≤ 1) (by rwa [pow_zero, one_mul])
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (Tilt.prime_inv_pos (p := p)).le Tilt.prime_inv_lt_one).mul_const _).eventually_le_const (by simp)).exists
  rw [pow_succ', mul_assoc] at u
  rw [← N] at l u
  have e := G (γ ^ p ^ n) a
  generalize ↑(chi (γ ^ p ^ n) - 1) * a = b at l u e
  have fb : γ (ee z b) = ee z b := by
    rw [G, (rootOfUnityChar_eq_one_iff z).2 (le_trans (by rw [norm_mul, ← PadicInt.norm_p]; gcongr; exact h.le) u), one_mul]
  rw [← rootOfUnityChar_eq_one_iff z] at l
  have bp : ee z b ^ p = 1 := by rwa [rootOfUnityChar_pow, rootOfUnityChar_eq_one_iff, norm_mul, Padic.norm_p]
  have lo : ‖(p : Qp p)‖ ≤ ‖ee z b - 1‖ := by
    have : ‖∑ i ∈ .range p, (ee z b ^ i - 1)‖ ≤ ‖ee z b - 1‖ := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => by
      rw [← geom_sum_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (by simp [n1]))
    simpa [geom_sum_eq l, bp] using this
  have t := pow_fix γ (fix_inv γ (ee z a)) (p ^ n)
  have s := norm_pow_sub γ (p ^ n) (inv γ (ee z a))
  rw [map_sub, ← df_pow, ← inv_pow, e, inv_mul γ fb, df_apply, map_mul, fb, ← mul_sub, ← df_apply, ← mul_sub] at t
  rw [← sub_eq_zero.1 (eq_zero_of_mul_eq_self_left l t), ← inv_pow, e, inv_mul γ fb, ← sub_one_mul, norm_mul, n1] at s
  rw [norm_mul]; exact le_trans (by gcongr) s

theorem norm_inv_ball (i : Inert γ) (h : ‖chi γ - 1‖ < ‖(p : ℤ_[p])‖) (hx : ∀ g, Inert g → chi g = 1 → g x = x) (x1 : ‖x‖ ≤ 1) :
    ‖(p : Qp p) * inv γ x‖ ≤ 1 := by
  obtain ⟨z⟩ : Nonempty (P.Roots p) := P.Disc.nonempty_roots
  obtain ⟨n, hn⟩ : ∃ n, ∀ g, Inert g → ‖chi g - 1‖ ≤ (p : ℝ)⁻¹ ^ n → g x = x := by
    have cl : IsClosed {g : Γ p | Inert g} := by
      simp only [Inert, Set.setOf_forall]
      exact isClosed_biInter fun t _ => (MulAction.stabilizer (Γ p) t).isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral t)
    obtain ⟨r, r0, k⟩ := (cl.isCompact.diff (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x)).exists_forall_le' (f := fun g => ‖chi g - 1‖) (a := 0)
      ((Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qp p))).sub continuous_const).norm.continuousOn
      fun g m => norm_sub_pos_iff.2 fun e => m.2 (hx g m.1 e)
    exact (exists_pow_lt_of_lt_one r0 (Tilt.prime_inv_lt_one (p := p))).imp fun n l g a b => by_contra fun c => ((k g ⟨a, c⟩).trans b).not_gt l
  have pr := isPrimitiveRoot_ee_inv_prime_pow z n
  generalize ((p : ℚ_[p]) ^ (n + 1))⁻¹ = a at pr
  have F : ∀ g : Γ p, Inert g → g (ee z a) = ee z a → g x = x := fun g i e => hn g i (((fix_iff pr g).1 e).trans (by
    rw [zpow_neg, zpow_natCast, ← _root_.inv_pow]; exact pow_le_pow_of_le_one Tilt.prime_inv_pos.le Tilt.prime_inv_lt_one.le n.le_succ))
  have mem : x ∈ Tilt.fld (1 - ee z a) := (InfiniteGalois.fixedField_fixingSubgroup _).le fun g =>
    F g (fun t ht => g.2 ⟨t, IntermediateField.subset_adjoin _ _ (.inr ht)⟩) (by simpa using g.2 ⟨_, IntermediateField.subset_adjoin _ _ (.inl rfl)⟩)
  obtain ⟨m, m0, e⟩ := exists_pow_fix γ (ee z a)
  have M : 0 < ‖(m : Qp p)‖ := by simpa using m0
  have im : Inert (γ ^ m) := fun t ht => pow_fix γ (i t ht) m
  obtain ⟨y, hy, l⟩ := (unif_root pr).approx (.closure (.powers (ee z a) ⊔ per p (Qp p) : Submonoid _))
    (sub_mem (one_mem _) (Subring.subset_closure (Submonoid.mem_sup_left (Submonoid.mem_powers _))))
    (fun t ht => Subring.subset_closure (Submonoid.mem_sup_right ht)) (exists_pow_lt_of_lt_one (mul_pos M M) (unif_root pr).lt).choose x mem x1
  replace l := l.trans (exists_pow_lt_of_lt_one (mul_pos M M) (unif_root pr).lt).choose_spec.le
  rw [Subring.mem_closure_iff, Submonoid.closure_eq] at hy
  obtain ⟨f, b⟩ : (γ ^ m) y = y ∧ ‖(p : Qp p) * inv γ y‖ ≤ 1 := by
    clear l
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨_, ⟨k, rfl⟩, t, ht, rfl⟩ := Submonoid.mem_sup.1 hy
      beta_reduce
      refine ⟨by rw [map_mul, map_pow, e, im t ht], ?_⟩
      rw [mul_comm _ t, inv_mul γ (i t ht), mul_left_comm, norm_mul, rootOfUnityChar_pow]
      exact mul_le_one₀ (norm_per_le ht) (norm_nonneg _) (norm_inv_root γ z h _)
    | zero => simp
    | add _ _ _ _ a b => exact ⟨by rw [map_add, a.1, b.1], by rw [map_add, mul_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2 b.2)⟩
    | neg _ _ a => simpa only [map_neg, neg_inj, mul_neg, norm_neg] using a
  have := (norm_inv_level γ (m := m) (by rw [map_sub, f, F _ im e])).trans l
  rw [← mul_assoc, mul_le_iff_le_one_right (mul_pos M M)] at this
  rw [← sub_add_cancel x y, map_add, mul_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_mul]; exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one _ _) (norm_nonneg _) this) b)

theorem exists_scale {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] {x : C} (h : x ≠ 0) :
    ∃ (n : ℤ) (y : C), ‖y‖ ≤ 1 ∧ (p : ℝ)⁻¹ ^ n ≤ p * ‖x‖ ∧ x = (p : C) ^ n * y := by
  obtain ⟨n, a, b⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 h) (Tilt.one_lt_p (p := p))
  have p0 := Tilt.p_pos (p := p)
  have e : ‖(p : C) ^ (-(n + 1))‖ = (p : ℝ) ^ (n + 1) := by
    rw [norm_zpow, ← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap', Padic.norm_p, inv_zpow', neg_neg]
  refine ⟨-(n + 1), _, ?_, ?_, (mul_div_cancel₀ x (norm_pos_iff.1 (e ▸ zpow_pos p0 _))).symm⟩
  · rw [norm_div, e]; exact div_le_one_of_le₀ b.le (by positivity)
  · rw [inv_zpow', neg_neg, zpow_add_one₀ p0.ne', mul_comm]; gcongr

theorem npQ : ‖(p : Qp p)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap', Padic.norm_p]

theorem norm_inv_base (i : Inert γ) (h : ‖chi γ - 1‖ < ‖(p : ℤ_[p])‖) (hx : ∀ g, Inert g → chi g = 1 → g x = x) : ‖inv γ x‖ ≤ p * ‖x‖ * p := by
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  obtain ⟨n, y, y1, l, rfl⟩ := exists_scale (p := p) x0
  have := norm_inv_ball γ i h (fun g a b => mul_left_cancel₀ (left_ne_zero_of_mul x0) (by rw [← hx g a b]; simp)) y1
  rw [norm_mul, npQ, inv_mul_le_one₀ Tilt.p_pos] at this
  rw [inv_mul γ (by simp), norm_mul, norm_zpow, npQ]; gcongr

section
variable {G : Type} [Group G] {U : Subgroup G} [Fintype (G ⧸ U)]

theorem sum_out {M : Type} [AddCommMonoid M] (f : G → M) (h : ∀ g, ∀ u ∈ U, f (g * u) = f g) (g : G) :
    ∑ q : G ⧸ U, f (g * q.out) = ∑ q : G ⧸ U, f q.out :=
  Fintype.sum_bijective _ (MulAction.bijective g) _ _ fun q => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U (g • q.out)
    rw [← MulAction.Quotient.mk_smul_out, e, h _ _ u.2, smul_eq_mul]

variable (U) in
theorem sum_ite_out {M : Type} [AddCommMonoid M] (f : G → M) : ∃ u ∈ U, ∑ q : G ⧸ U, (if q.out ∈ U then f q.out else 0) = f u := by
  have : ∀ q : G ⧸ U, q.out ∈ U ↔ (1 : G) = q := fun q => by simpa using (QuotientGroup.eq (s := U) (a := 1) (b := q.out)).symm
  exact ⟨_, (this _).2 rfl, by simp [this]⟩

theorem exists_dual [TopologicalSpace G] [CompactSpace G] (φ : G →ₜ* Γ p) (inj : Function.Injective φ) (cl : IsClosed (U : Set G)) :
    ∃ (ι : Type) (_ : Fintype ι) (x y : ι → Qp p), (∀ i, ∀ u ∈ U, φ u (y i) = y i) ∧ ∀ g, ∑ i, x i * φ g (y i) = if g ∈ U then 1 else 0 := by
  have : ∀ q : G ⧸ U, ∃ x y : Fin 2 → Qp p, (∀ i, ∀ u ∈ U, φ u (y i) = y i) ∧ ∑ i, x i * y i = 1 ∧ (q.out ∉ U → ∑ i, x i * φ q.out (y i) = 0) := fun q => by
    generalize q.out = g
    by_cases! h : ∀ y, (∀ u ∈ U, φ u y = y) → φ g y = y
    · obtain ⟨u, m, e⟩ := (InfiniteGalois.fixingSubgroup_fixedField ⟨U.map φ.toMonoidHom, (cl.isCompact.image φ.continuous).isClosed⟩).le
        (x := φ g) fun y => h y fun u m => y.2 ⟨_, u, m, rfl⟩
      exact ⟨![1, 0], 1, by simp, by simp, absurd (inj e ▸ m)⟩
    obtain ⟨y, f, n⟩ := h
    have := sub_ne_zero.2 n.symm
    exact ⟨![1 / (y - φ g y), -φ g y / (y - φ g y)], ![y, 1], by simpa using f, by simp; field_simp; ring, fun _ => by simp; ring⟩
  choose x y f a b using this
  refine ⟨G ⧸ U → Fin 2, inferInstance, fun i => ∏ q, x q (i q), fun i => ∏ q, y q (i q), fun i u m => by simp [f _ _ u m], fun g => ?_⟩
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun q i => x q i * φ g (y q i)]
  split_ifs with m
  · simp only [f _ _ g m, a, Finset.prod_const_one]
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U g
  exact Finset.prod_eq_zero (Finset.mem_univ ↑g) (by
    simpa only [e, map_mul, AlgEquiv.mul_apply, f _ _ u u.2] using b g (by rwa [e, U.mul_mem_cancel_right u.2]))
end

theorem inert_gal {w : Weil p} (h : deg w = 0) : Inert (gal w) := fun t ht => by
  obtain ⟨a, b, e, k⟩ := w.2
  obtain rfl : a = b := by have := h.symm.trans e; omega
  have ⟨n, n0, f⟩ := ht
  obtain ⟨c, hc⟩ := pow_dvd_pow p (Nat.le_mul_of_pos_left a n0)
  rw [← per_mul f a, hc, map_pow, pow_mul, pow_mul]; exact congrArg (· ^ c) (k t ht)

theorem cont_cyc : Continuous (cyc (p := p)) := (cyclotomicCharacter.continuous p ℚ_[p] (Qp p)).comp gal.continuous

theorem compact_cycKer : IsCompact (cycKer p : Set (Weil p)) := by
  have := ((isCompact_iff_compactSpace (s := (inertia (⊥ : PField p) : Set (Weil p)))).2 (inferInstance : CompactSpace (inertia (⊥ : PField p)))).inter_right (isClosed_eq cont_cyc (continuous_const (y := 1)))
  convert this using 1
  exact Set.ext fun w => mem_cycKer.trans (and_congr_left' (mem_inertia.trans (and_iff_right (by simp [weil]))).symm)

theorem norm_inv_le {V : Subgroup (Weil p)} (o : IsOpen (V : Set (Weil p))) : ∃ C ≥ 0, ∀ᶠ γ : Weil p in 𝓝 1, ∀ a,
    (∀ w ∈ cycKer p ⊓ V, gal w a = a) → ‖inv (gal γ) a‖ ≤ C * ‖a‖ := by
  have : CompactSpace (cycKer p) := isCompact_iff_compactSpace.1 compact_cycKer
  let U := V.subgroupOf (cycKer p)
  have oU : IsOpen (U : Set (cycKer p)) := o.preimage continuous_subtype_val
  have := @Fintype.ofFinite _ (U.quotient_finite_of_isOpen oU)
  let φ : cycKer p →ₜ* Γ p := gal.comp ⟨Subgroup.subtype _, continuous_subtype_val⟩
  obtain ⟨ι, _, x, y, f, d⟩ := exists_dual φ (gal_injective.comp Subtype.val_injective) (U.isClosed_of_isOpen oU)
  refine ⟨∑ i, ‖x i‖ * p * ‖y i‖ * p, by positivity, ?_⟩
  filter_upwards [eventually_deg, ((map_continuous gal).tendsto' 1 1 (map_one _)).eventually (eventually_all.2 fun i => near_fix (x i)),
    ((Units.continuous_val.comp cont_cyc).tendsto' (1 : Weil p) 1 (by simp)).eventually (eventually_norm_sub_lt _ (norm_pos_iff.2 (NeZero.ne (p : ℤ_[p]))))]
    with γ d0 fx l a ha
  replace ha : ∀ u ∈ U, φ u a = a := fun u m => ha u ⟨u.2, m⟩
  have e : ∑ i, x i * ∑ q : _ ⧸ U, φ q.out (y i * a) = a := by
    obtain ⟨u, m, e⟩ := sum_ite_out U fun g => φ g a
    simp only [Finset.mul_sum, map_mul, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, d, ite_mul, one_mul, zero_mul, e, ha u m]
  conv_lhs => rw [← e, map_sum]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  have b := norm_inv_base _ (inert_gal d0) l (x := ∑ q : _ ⧸ U, φ q.out (y i * a)) fun g h c => (map_sum ..).trans <|
    sum_out (fun g => φ g (y i * a)) (fun g u m => by simp [f i u m, ha u m]) ⟨h.weil, mem_cycKer.2 ⟨rfl, Units.ext c⟩⟩
  have c : ‖∑ q : _ ⧸ U, φ q.out (y i * a)‖ ≤ ‖y i * a‖ := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ => (norm_galois_apply₂ ..).le
  rw [inv_mul _ (fx i), norm_mul]; grw [b, c]; rw [norm_mul]; exact le_of_eq (by ring)

variable {H : Subgroup (Weil p)} [CompactSpace H]

theorem haar_alg (hH : H ≤ cycKer p) : Nonempty (Haar (fun (g : H) (x : Qp p) => gal g.1 x) 2) := by
  obtain ⟨U, o, t⟩ := Tate.exists_opens hH
  refine Haar.nonempty U o t norm_one.le (by simp) (by simp) (fun V W _ h o c c1 => ?_) one_lt_two
  obtain ⟨η, f, l, u⟩ : ∃ η : Cfl p, (∀ g : H, g.1 • η = η) ∧ max (p : ℝ)⁻¹ c⁻¹ < ‖η‖ ∧ ‖η‖ < 1 := by
    obtain ⟨z⟩ : Nonempty (P.Roots p) := P.Disc.nonempty_roots
    obtain ⟨n, l⟩ := exists_pow_pow_lt (p := p) (a := max (p : ℝ)⁻¹ c⁻¹) (by positivity) (max_lt Tilt.prime_inv_lt_one (inv_lt_one_of_one_lt₀ c1)) (rho_pos (p := p))
    obtain ⟨η, e⟩ := pow_surj n (Tilt.zeta z 1 - 1)
    have N : ‖η‖ ^ p ^ n = rho p := by rw [← norm_pow, e, norm_zeta_sub_one z one_ne_zero]; simp
    refine ⟨η, fun g => (Tilt.pow_inj n).1 ?_, lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) (l.trans_eq N.symm),
      lt_of_pow_lt_pow_left₀ (p ^ n) zero_le_one (by rw [N, one_pow]; exact rho_lt)⟩
    obtain ⟨a, b⟩ := mem_cycKer.1 (hH g.2)
    rw [← smul_pow', e, smul_sub, smul_zeta z a, b]; simp
  have η0 : 0 < ‖η‖ := lt_of_le_of_lt (by positivity) l
  obtain ⟨z, n, e, s⟩ := Tate.step_tilt hH V W h o _ ((one_lt_inv₀ η0).2 u)
  obtain ⟨b, gr, fb⟩ := graph_right (x := η * z (1 : H)) (by rw [norm_mul]; grw [n]; exact mul_inv_le_one)
  have E : ∀ g : H, g.1 • (η * z (1 : H)) = η * z g := fun g => by rw [smul_mul', f, ← e]; simp
  have D := fun g : H => (mem_cycKer.1 (hH g.2)).1
  obtain ⟨y, Y⟩ : ∃ y : H ⧸ W → Qp p, ∀ g : H, y g = gal g.1 b := ⟨fun r => gal r.out.1 b, fun g => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul W g
    simp [e, fb _ (D u) (by rw [E, ← QuotientGroup.mk_mul_of_mem 1 u.2, one_mul])]⟩
  have A : ∀ (g : H) r, y (g • r) = gal g.1 (y r) := fun g => QuotientGroup.mk_surjective.forall.2 (by simp [Y])
  have Gr : ∀ r, (η * z r, y r) ∈ graph p := QuotientGroup.mk_surjective.forall.2 fun g => by rw [← E, Y]; exact graph_smul gr (D g)
  have S : ∀ q, c⁻¹ < ‖∑ r with Subgroup.quotientMapOfLE h r = q, y r‖ := fun q => by
    have := (graph p).sum_mem (t := {r | Subgroup.quotientMapOfLE h r = q}) fun r _ => Gr r
    rw [← prod_mk_sum, ← Finset.mul_sum, s, mul_one] at this
    exact not_le.1 fun k => l.not_ge ((graph_norm this (le_max_left ..)).2 (le_max_of_le_right k))
  have c0 : 0 < c⁻¹ := by positivity
  refine ⟨fun r => y r / ∑ t with Subgroup.quotientMapOfLE h t = Subgroup.quotientMapOfLE h r, y t, fun r => ?_, fun g r => ?_, fun q => ?_⟩
  · rw [norm_div]
    exact (div_le_div₀ zero_le_one ((graph_norm (Gr r) Tilt.prime_inv_lt_one.le).1 (by rw [norm_mul]; grw [n]; exact mul_inv_le_one)) c0 (S _).le).trans (by simp)
  · beta_reduce; rw [Haar.map_smul_quot, Tate.fibre_smul]; simp [A]
  · rw [← div_self (norm_pos_iff.1 (c0.trans (S q))), Finset.sum_div]
    exact Finset.sum_congr rfl fun r m => by beta_reduce; rw [(Finset.mem_filter.1 m).2]

theorem exists_proj (μ : Haar (fun (g : H) (x : Qp p) => gal g.1 x) 2) : ∃ P : Qp p →+ Qp p,
    (∀ a, ∀ᶠ k in atTop, P a = ∑ q, μ.y k q * gal q.out.1 a) ∧ (∀ a, ‖P a‖ ≤ 2 * ‖a‖) ∧ (∀ a, ∀ w ∈ H, gal w (P a) = P a) ∧ P 1 = 1 ∧
      ∀ b, (∀ w ∈ H, gal w b = b) → ∀ a, P (b * a) = b * P a := by
  have F : ∀ a, ∀ᶠ k in atTop, ∀ g h : H, (g : H ⧸ μ.V k) = h → gal h.1 a = gal g.1 a := fun a =>
    (μ.small _ ((((map_continuous gal).comp continuous_subtype_val).tendsto' (1 : H) 1 rfl).eventually (near_fix a))).mono fun k l g h e => by
      have : gal (g⁻¹ * h).1 a = a := l (QuotientGroup.eq.1 e)
      conv_rhs => rw [← this]
      simp
  have : ∀ a, ∃ b, ∀ᶠ k in atTop, b = ∑ q, μ.y k q * gal q.out.1 a := fun a => by
    obtain ⟨k, h⟩ := eventually_atTop.1 (F a)
    refine ⟨_, eventually_atTop.2 ⟨k, Nat.le_induction rfl fun n l e => e.trans ?_⟩⟩
    rw [← Finset.sum_fiberwise _ (Subgroup.quotientMapOfLE (μ.le n))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← μ.fibre, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r m => congrArg _ (h n l _ _ (by
      rw [QuotientGroup.out_eq' q, ← (Finset.mem_filter.1 m).2]; exact congrArg (Subgroup.quotientMapOfLE (μ.le n)) r.out_eq'))
  choose P h using this
  refine ⟨.mk' P fun a b => ?_, h, fun a => ?_, fun a w m => ?_, ?_, fun b f a => ?_⟩ <;> try simp only [AddMonoidHom.mk'_apply]
  · obtain ⟨k, x, y, z⟩ := ((h a).and ((h b).and (h (a + b)))).exists
    simp only [x, y, z, map_add, mul_add, Finset.sum_add_distrib]
  · rw [(h a).exists.choose_spec]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ => norm_mul_le_of_le (μ.norm_le ..) (norm_galois_apply₂ ..).le
  · obtain ⟨k, e, f⟩ := ((h a).and (F a)).exists
    rw [e, map_sum]
    refine Fintype.sum_bijective _ (MulAction.bijective (⟨w, m⟩ : H)) _ _ fun q => ?_
    rw [μ.act, f _ _ ((MulAction.Quotient.mk_smul_out _ (⟨w, m⟩ : H) q).trans (QuotientGroup.out_eq' _).symm), map_mul]; rfl
  · obtain ⟨k, e⟩ := (h 1).exists; simp [e, μ.sum_one]
  · obtain ⟨k, x, y⟩ := ((h a).and (h (b * a))).exists
    simp only [x, y, map_mul, f _ (Subtype.prop _), Finset.mul_sum, mul_left_comm]

end ArtinSoluble.L.Blk.Sen
