import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Homology

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

open Matrix

variable {p g : ℕ} [hp : Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

namespace Growth

variable {ι : Type} [Fintype ι]

theorem dvd_of_norm_le {a b : ℤ_[p]} (h : ‖b‖ ≤ ‖a‖) : a ∣ b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using h
  exact ⟨⟨b / a, norm_div (b : ℚ_[p]) a ▸ div_le_one_of_le₀ h (norm_nonneg _)⟩,
    Subtype.ext (mul_div_cancel₀ _ (PadicInt.coe_ne_zero.2 ha)).symm⟩

theorem dvd_index_of_dvd_mulVec {B : Matrix ι ι ℤ_[p]} {δ : ℤ_[p]} (hδ : δ ≠ 0)
    (hB : B.trace ^ 2 - (B * B).trace = δ) {C : AddSubgroup (ι → ℤ_[p])} {k : ℕ}
    (hC : ∀ v ∈ C, ∀ i, δ * p ^ k ∣ (B *ᵥ v) i) : p ^ k * p ^ k ∣ C.index := by
  classical
  have hs : ∑ z : ι × ι, (B z.1 z.1 * B z.2 z.2 - B z.1 z.2 * B z.2 z.1) = δ := by
    simp [← hB, Fintype.sum_prod_type, trace, sq, Finset.sum_mul_sum, mul_apply]
  obtain ⟨⟨i, j⟩, -, h⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_of_sum_ne_zero (hs ▸ hδ)) fun z : ι × ι => B z.1 z.1 * B z.2 z.2 - B z.1 z.2 * B z.2 z.1
  have key {a : ℤ} (ha : δ * p ^ k ∣ (B i i * B j j - B i j * B j i) * a) :
      a ∈ AddSubgroup.zmultiples (p ^ k : ℤ) := by
    rw [Int.mem_zmultiples_iff, ← PadicInt.pow_p_dvd_int_iff, ← mul_dvd_mul_iff_left hδ]
    exact ha.trans (mul_dvd_mul_right (dvd_of_norm_le (hs ▸ h)) _)
  let f (i : ι) : ℤ →+ ι → ℤ_[p] := (AddMonoidHom.single (fun _ => ℤ_[p]) i).comp (Int.castAddHom _)
  have : C.comap ((f i).coprod (f j)) ≤ .prod (.zmultiples (p ^ k)) (.zmultiples (p ^ k)) := fun z hz => by
    have hz (l : ι) : δ * p ^ k ∣ B l i * z.1 + B l j * z.2 := by
      simpa [f, mulVec_add, mul_comm] using hC _ hz l
    exact ⟨key ((((hz i).mul_left (B j j)).sub ((hz j).mul_left (B i j))).trans (dvd_of_eq (by ring))),
      key ((((hz j).mul_left (B i i)).sub ((hz i).mul_left (B j i))).trans (dvd_of_eq (by ring)))⟩
  refine .trans ?_ (C.relIndex_dvd_index_of_normal ((f i).coprod (f j)).range)
  simpa [C.index_comap] using AddSubgroup.index_dvd_of_le this

section Powers

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {N Q : Subgroup E} {m n : ℕ}

def layerPowers (N : Subgroup E) (n : ℕ) : Subgroup E :=
  ((powMonoidHom n).range.comap (Layer.mk N).toMonoidHom).map N.subtype

theorem layerPowers_le : layerPowers N n ≤ N := Subgroup.map_subtype_le _

theorem mem_layerPowers {x : N} : x.1 ∈ layerPowers N n ↔ ∃ t, t ^ n = Layer.mk N x :=
  Subgroup.mem_map_iff_mem N.subtype_injective

omit [Fintype ι] in
theorem mem_layerPowers_iff_dvd (b : Layer N ≃ₜ* Multiplicative (ι → ℤ_[p])) {x : N} :
    x.1 ∈ layerPowers N n ↔ ∀ i, (n : ℤ_[p]) ∣ (b (Layer.mk N x)).toAdd i := by
  refine mem_layerPowers.trans ⟨fun ⟨t, ht⟩ i => by simp [← ht], fun h => ?_⟩
  choose v hv using h
  exact ⟨b.symm (.ofAdd v), b.injective (Multiplicative.toAdd.injective (funext fun i => by simp [hv]))⟩

theorem isOpenIn_layerPowers (b : Layer N ≃ₜ* Multiplicative (ι → ℤ_[p])) (hn : n ≠ 0) :
    IsOpenIn (layerPowers N n) N := by
  have : Continuous fun x => ‖(b (Layer.mk N x)).toAdd‖ :=
    (continuous_toAdd.comp (b.continuous.comp (Layer.mk N).continuous)).norm
  refine ⟨layerPowers_le, Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_⟩
  filter_upwards [(this.tendsto 1).eventually_le_const (u := ‖(n : ℤ_[p])‖) (by simpa)] with x hx
  exact (mem_layerPowers_iff_dvd b).2 fun i => dvd_of_norm_le ((norm_le_pi_norm _ i).trans hx)

variable [hN : N.Normal]

theorem exists_layer_conj (e : E) :
    ∃ f : Layer N →ₜ* Layer N, ∀ x, Layer.mk N (MulAut.conjNormal e x) = f (Layer.mk N x) :=
  ⟨Layer.conjugate e fun x hx => hN.conj_mem x hx e, fun _ => rfl⟩

instance layerPowers_normal : (layerPowers N n).Normal where
  conj_mem := by
    rintro _ ⟨x, ⟨t, ht : t ^ n = Layer.mk N x⟩, rfl⟩ e
    obtain ⟨f, hf⟩ := exists_layer_conj (N := N) e
    exact (mem_layerPowers (x := MulAut.conjNormal e x)).2 ⟨f t, by rw [hf, ← ht, map_pow]⟩

theorem commutator_pow_mem_layerPowers (hQ : N ≤ Q) (hm : m ∣ n) {c : E}
    (hc : ∀ x ∈ Q, c * x * c⁻¹ * x⁻¹ ∈ layerPowers N n) {x : E} (hx : x ∈ Q) :
    c ^ m * x * (c ^ m)⁻¹ * x⁻¹ ∈ layerPowers N (n * m) := by
  obtain ⟨f, hf⟩ := exists_layer_conj (N := N) c
  obtain ⟨u, ⟨s, hs : s ^ n = Layer.mk N u⟩, hu : u.1 = _⟩ := hc x hx
  obtain ⟨s, rfl⟩ := Layer.mk_surjective N s
  obtain ⟨t, ht⟩ := (mem_layerPowers (x := MulAut.conjNormal c s * s⁻¹)).1 (hc s (hQ s.2))
  obtain ⟨d, hd⟩ := hm
  let π := QuotientGroup.mk' (layerPowers N (n * m))
  have hcu : π (c * u * c⁻¹) = π u := by
    rw [← mul_inv_eq_one]
    refine (QuotientGroup.eq_one_iff _).2 ((mem_layerPowers (x := MulAut.conjNormal c u * u⁻¹)).2 ⟨t ^ d, ?_⟩)
    rw [← pow_mul, mul_comm, mul_assoc, ← hd, pow_mul, ht]
    simp only [map_mul, map_inv, hf, ← hs, map_pow, mul_pow, inv_pow]
  have key (i : ℕ) : π (c ^ i * x * (c ^ i)⁻¹ * x⁻¹) = π u ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc _ = π (c * (c ^ i * x * (c ^ i)⁻¹ * x⁻¹) * c⁻¹ * u) := by rw [hu]; group
        _ = π (c * u * c⁻¹) ^ i * π u := by
          rw [map_mul, map_mul, map_mul, ih, map_mul, map_mul, map_inv, conj_pow]
        _ = _ := by rw [hcu, pow_succ]
  exact (QuotientGroup.eq_one_iff _).1 <| (key m).trans <| (QuotientGroup.eq_one_iff _).2 <|
    (mem_layerPowers (x := u ^ m)).2 ⟨Layer.mk N s, by rw [pow_mul, hs, map_pow]⟩

theorem dvd_index_of_commutator_mem (b : Layer N ≃ₜ* Multiplicative (ι → ℤ_[p])) {y : E} {r k : ℕ} (hr : 2 ≤ r)
    (h₀ : homologyTrace p N 1 = 2 + r) (h₁ : homologyTrace p N y = 2) (h₂ : homologyTrace p N (y * y) = 2)
    (hn : r * (r - 1) * p ^ k ∣ n) {C : Subgroup N} (hC : ∀ x ∈ C, y * x * y⁻¹ * x.1⁻¹ ∈ layerPowers N n) :
    p ^ k * p ^ k ∣ C.index := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Matrix ι ι ℤ_[p], ∀ x,
      (b (Layer.mk N (MulAut.conjNormal y x))).toAdd = A *ᵥ (b (Layer.mk N x)).toAdd := by
    obtain ⟨f, hf⟩ := exists_layer_conj (N := N) y
    let F : (ι → ℤ_[p]) →+ ι → ℤ_[p] := .mk' (fun v => (b (f (b.symm (.ofAdd v)))).toAdd) (by simp)
    have hF : Continuous F := b.continuous.comp (f.continuous.comp b.symm.continuous)
    exact ⟨LinearMap.toMatrix' (IsLinearMap.mk' F ⟨F.map_add, Profinite.map_padic_smul F hF⟩),
      fun x => by simp [F, hf]⟩
  rw [homologyTrace_eq_trace b (A := 1) (by simp)] at h₀
  rw [homologyTrace_eq_trace b hA] at h₁
  rw [homologyTrace_eq_trace b (A := A * A) (by simp [hA])] at h₂
  let φ : N →* Multiplicative (ι → ℤ_[p]) := b.toMonoidHom.comp (Layer.mk N).toMonoidHom
  refine .trans ?_ (C.index_map_dvd (f := φ) (b.surjective.comp (Layer.mk_surjective N)))
  refine dvd_index_of_dvd_mulVec (B := A - 1) (C := (C.map φ).toAddSubgroup') (δ := ((r * (r - 1) : ℕ) : ℤ_[p]))
    (Nat.cast_ne_zero.2 (mul_ne_zero (by omega) (by omega))) ?_ ?_
  · refine PadicInt.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective ?_)
    simp only [sub_mul, mul_sub, mul_one, one_mul, trace_sub, PadicInt.coe_sub, PadicInt.coe_pow,
      PadicInt.coe_natCast, map_sub, map_pow, map_natCast, h₀, h₁, h₂]
    rw [Nat.cast_mul, Nat.cast_pred (by omega)]
    ring
  · rintro v ⟨x, hx, hv⟩ i
    obtain rfl : (b (Layer.mk N x)).toAdd = v := hv
    simpa [hA, sub_mulVec, ← sub_eq_add_neg] using (Nat.cast_dvd_cast hn).trans
      ((mem_layerPowers_iff_dvd b (x := MulAut.conjNormal y x * x⁻¹)).1 (hC x hx) i)

end Powers

theorem exists_layerEquiv (hg : 1 ≤ g) {N : Subgroup Φ.group} (hN : IsOpenIn N Φ.kernel) :
    ∃ d, Nonempty (Layer N ≃ₜ* Multiplicative (Fin d ⊕ Fin d → ℤ_[p])) := by
  obtain ⟨θ, hθ, hr⟩ := SurfaceGroup.exists_embedding hg
    (hN.isOpen_comap Φ.embedding fun x => Φ.range_embedding.le ⟨x, rfl⟩)
  replace hθ : Function.Injective (Φ.embedding.comp θ).toMonoidHom := Φ.embedding_injective.comp hθ
  refine ⟨_, (SurfaceGroup.isBasis_layer (θ := Φ.embedding.comp θ) ((MonoidHom.range_comp _ _).trans ?_)
    (((MonoidHom.ker_eq_bot_iff _).2 hθ).trans_le bot_le)).nonempty⟩
  exact (congrArg _ hr).trans (Subgroup.map_comap_eq_self (hN.le.trans Φ.range_embedding.ge))

theorem mem_of_mul_self_mem (h : Odd p) {N : Subgroup Φ.group} [N.Normal] (hN : IsOpenIn N Φ.kernel)
    {y : Φ.group} (hy : y ∈ Φ.kernel) (h₂ : y * y ∈ N) : y ∈ N := by
  obtain ⟨a, ha⟩ := hN.exists_relIndex_eq p Φ.isClosed_kernel
  obtain ⟨m, hm⟩ := h.pow (n := a)
  have := N.pow_relIndex_mem hy
  rwa [ha, hm, pow_succ, pow_mul, sq, N.mul_mem_cancel_left (pow_mem h₂ m)] at this

end Growth

open Growth in
theorem exists_large_classes (h : Setting ρ Φ) (e : Φ.group) (N : Subgroup Φ.group) [N.Normal]
    (hN : IsOpenIn N Φ.kernel) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : Subgroup Φ.group) (_ : M.Normal) (j : ℕ), IsOpenIn M Φ.kernel ∧ M ≤ N ∧ 0 < j ∧
      e ^ j ∈ fixer (QuotientGroup.mk' (M.subgroupOf Φ.kernel)) ∧ ∀ y : Φ.kernel, y.1 ∉ N →
        ‖((Subgroup.centralizer {(y : Φ.kernel ⧸ M.subgroupOf Φ.kernel)}).relIndex
          ((N.subgroupOf Φ.kernel).map (QuotientGroup.mk' _)) : ℚ_[p])‖ ≤ ε * ‖(j : ℚ_[p])‖ := by
  have ⟨hg, hpg, _⟩ := h
  obtain ⟨d, ⟨b⟩⟩ := Growth.exists_layerEquiv (by omega) hN
  have deck := (isIntegralOn_homologyTrace h).deck N hN
  obtain ⟨r, hr, h₀⟩ : ∃ r : ℕ, 2 ≤ r ∧ homologyTrace p N 1 = 2 + r :=
    ⟨(2 * g - 2) * N.relIndex Φ.kernel,
      le_mul_of_le_of_one_le (by omega) (Nat.pos_of_ne_zero (hN.relIndex_ne_zero Φ.isClosed_kernel)), by
        simp [(deck 1 (one_mem _)).1 (one_mem _), show 2 ≤ 2 * g by omega]⟩
  have hM (k : ℕ) : IsOpenIn (layerPowers N (r * (r - 1) * p ^ (k + 1))) Φ.kernel :=
    (isOpenIn_layerPowers b (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (NeZero.ne _))).trans hN
  obtain ⟨U, hU⟩ := (hM 0).exists_openNormal_commutator_le
  obtain ⟨j, hj, -, he⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite e
  have hc (k : ℕ) : ∀ x ∈ Φ.kernel,
      e ^ (j * p ^ k) * x * (e ^ (j * p ^ k))⁻¹ * x⁻¹ ∈ layerPowers N (r * (r - 1) * p ^ (k + 1)) := by
    induction k with
    | zero => exact fun x hx => hU (Subgroup.commutator_mem_commutator (by simpa using he) hx)
    | succ k ih =>
      intro x hx
      simpa only [← pow_mul, mul_assoc, ← pow_succ] using
        commutator_pow_mem_layerPowers hN.le ((dvd_pow_self p k.succ_ne_zero).mul_left _) ih hx
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (x := ε * ‖(j : ℚ_[p])‖) (mul_pos hε (by simpa using hj.ne'))
    (Padic.norm_p_lt_one (p := p))
  refine ⟨_, inferInstance, j * p ^ k, hM k, layerPowers_le, mul_pos hj (NeZero.pos _),
    fun x => mul_inv_eq_one.1 ((QuotientGroup.eq_one_iff _).2 (hc k x x.2)), fun y hy => ?_⟩
  have key {n : ℕ} (hn : p ^ k * p ^ k ∣ n) : ‖(n : ℚ_[p])‖ ≤ ε * ‖((j * p ^ k : ℕ) : ℚ_[p])‖ := by
    obtain ⟨a, rfl⟩ := hn
    simp only [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, ← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
      (mul_le_mul_of_nonneg_right hk.le (by positivity))
  rw [← Subgroup.inclusion_range hN.le, ← MonoidHom.range_comp, ← Subgroup.index_comap]
  refine key (dvd_index_of_commutator_mem b hr h₀ ((deck y y.2).2 hy)
    ((deck _ (y * y).2).2 (mt (mem_of_mul_self_mem (hp.out.odd_of_ne_two (by omega)) hN y.2) hy))
    (mul_dvd_mul_left _ (pow_dvd_pow p k.le_succ)) fun x hx => ?_)
  exact (QuotientGroup.eq_one_iff (y * Subgroup.inclusion hN.le x * y⁻¹ * (Subgroup.inclusion hN.le x)⁻¹)).1
    (commutatorElement_eq_one_iff_mul_comm.2 (hx _ rfl))

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
