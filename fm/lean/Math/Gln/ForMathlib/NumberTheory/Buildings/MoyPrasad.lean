import Gln.ForMathlib.NumberTheory.Buildings.Norm

open Module

namespace Science.Buildings

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V] (x : UltraNorm K V) {ϖ : K}

theorem mem_moyPrasad {x : UltraNorm K V} {r : ℝ} {g : V ≃ₗ[K] V} :
    g ∈ moyPrasad x ϖ r ↔ (∀ v, x (g v) = x v) ∧ ∀ v, x (g v - v) ≤ ‖ϖ‖ ^ r * x v :=
  and_congr UltraNorm.smul_eq_iff Iff.rfl

private theorem map_add_eq {c : ℝ} (hc : c < 1) {v w : V} (h : x w ≤ c * x v) :
    x (v + w) = x v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [map_zero, mul_zero] at h
    rw [zero_add, map_zero, le_antisymm h (apply_nonneg x w)]
  · exact x.add_eq_left (h.trans_lt (mul_lt_of_lt_one_left (x.pos hv) hc))

theorem mem_moyPrasad_iff (hϖ : ‖ϖ‖ < 1) {r : ℝ} (hr : 0 < r) (g : V ≃ₗ[K] V) :
    g ∈ moyPrasad x ϖ r ↔ ∀ v, x (g v - v) ≤ ‖ϖ‖ ^ r * x v := by
  refine mem_moyPrasad.trans (and_iff_right_of_imp fun h v => ?_)
  simpa using map_add_eq x (Real.rpow_lt_one (norm_nonneg ϖ) hϖ hr) (h v)

theorem moyPrasad_zero : moyPrasad x ϖ 0 = MulAction.stabilizer (V ≃ₗ[K] V) x := by
  ext g
  rw [mem_moyPrasad, MulAction.mem_stabilizer_iff, UltraNorm.smul_eq_iff, and_iff_left_iff_imp]
  intro h v
  simpa [h] using x.sub_le_max (g v) v

theorem moyPrasadLie_antitone (h₀ : ϖ ≠ 0) (hϖ : ‖ϖ‖ ≤ 1) : Antitone (moyPrasadLie x ϖ) :=
  fun _ _ hrs _ hX v => (hX v).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 h₀) hϖ hrs) (apply_nonneg x v))

theorem moyPrasad_antitone (h₀ : ϖ ≠ 0) (hϖ : ‖ϖ‖ ≤ 1) : Antitone (moyPrasad x ϖ) :=
  fun _ _ hrs _ hg => ⟨hg.1, moyPrasadLie_antitone x h₀ hϖ hrs hg.2⟩

theorem iInf_moyPrasad (hϖ : ‖ϖ‖ < 1) : ⨅ r, moyPrasad x ϖ r = ⊥ := by
  refine eq_bot_iff.2 fun g hg => Subgroup.mem_bot.2 (LinearEquiv.ext fun v => ?_)
  have h (n : ℕ) : x (g v - v) ≤ ‖ϖ‖ ^ n * x v := by
    simpa using (mem_moyPrasad.1 (Subgroup.mem_iInf.1 hg n)).2 v
  have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ϖ) hϖ).mul_const
    (x v)) h
  rw [zero_mul] at this
  exact sub_eq_zero.1 (eq_zero_of_map_eq_zero x (le_antisymm this (apply_nonneg _ _)))

theorem moyPrasad_smul (g : V ≃ₗ[K] V) (r : ℝ) :
    moyPrasad (g • x) ϖ r = (moyPrasad x ϖ r).map (MulAut.conj g).toMonoidHom := by
  ext h
  rw [Subgroup.mem_map_equiv, mem_moyPrasad, mem_moyPrasad]
  simp only [UltraNorm.smul_apply, map_sub]
  refine and_congr ?_ ?_ <;>
    exact ⟨fun H v => by simpa using H (g v), fun H v => by simpa using H (g.symm v)⟩

theorem mem_normalizer_moyPrasad (r : ℝ) {g : V ≃ₗ[K] V} {c : ℝ} (hg : ∀ v, x (g v) = c * x v) :
    g ∈ Subgroup.normalizer (moyPrasad x ϖ r : Set (V ≃ₗ[K] V)) := by
  have key (v) (a : ℝ) (w) : x (g v) ≤ a * x (g w) ↔ x v ≤ a * x w := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [(apply_nonneg x _).ge_iff_eq', map_eq_zero_iff_eq_zero]
    · have hc : 0 < c := (pos_iff_pos_of_mul_pos (hg w ▸ x.pos (by simpa using hw))).2 (x.pos hw)
      rw [hg, hg, mul_left_comm, mul_le_mul_iff_right₀ hc]
  have key' (v w) : x (g v) = x (g w) ↔ x v = x w := by
    simpa [le_antisymm_iff] using and_congr (key v 1 w) (key w 1 v)
  intro h
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_moyPrasad, mem_moyPrasad]
  refine and_congr ?_ ?_
  · exact ⟨fun H v => by simpa using (key' _ _).2 (H (g.symm v)),
      fun H v => (key' _ _).1 (by simpa using H (g v))⟩
  · exact ⟨fun H v => by simpa using (key _ _ _).2 (H (g.symm v)),
      fun H v => (key _ _ _).1 (by simpa using H (g v))⟩

theorem moyPrasad_normal (r : ℝ) : moyPrasad x ϖ r ≤ MulAction.stabilizer (V ≃ₗ[K] V) x ∧
    ((moyPrasad x ϖ r).subgroupOf (MulAction.stabilizer (V ≃ₗ[K] V) x)).Normal :=
  ⟨fun _ hg => hg.1, moyPrasad_zero x (ϖ := ϖ) ▸ inferInstance⟩

theorem mul_mem_moyPrasadLie (h₀ : ϖ ≠ 0) {r s : ℝ} {X Y : End K V} (hX : X ∈ moyPrasadLie x ϖ r)
    (hY : Y ∈ moyPrasadLie x ϖ s) : X * Y ∈ moyPrasadLie x ϖ (r + s) := fun v => by
  rw [Real.rpow_add (norm_pos_iff.2 h₀), mul_assoc]
  exact (hX _).trans (mul_le_mul_of_nonneg_left (hY v) (by positivity))

theorem lie_mem_moyPrasadLie (h₀ : ϖ ≠ 0) {r s : ℝ} {X Y : End K V} (hX : X ∈ moyPrasadLie x ϖ r)
    (hY : Y ∈ moyPrasadLie x ϖ s) : ⁅X, Y⁆ ∈ moyPrasadLie x ϖ (r + s) :=
  sub_mem (mul_mem_moyPrasadLie x h₀ hX hY) (add_comm s r ▸ mul_mem_moyPrasadLie x h₀ hY hX)

theorem commutator_moyPrasad_le (h₀ : ϖ ≠ 0) (r s : ℝ) :
    ⁅moyPrasad x ϖ r, moyPrasad x ϖ s⁆ ≤ moyPrasad x ϖ (r + s) := by
  refine Subgroup.commutator_le.2 fun g hg h hh => mem_moyPrasad.2 ?_
  have hg₁ := (mem_moyPrasad.1 hg).1
  have hh₁ := (mem_moyPrasad.1 hh).1
  have hg₂ := (mem_moyPrasad.1 (inv_mem hg)).1
  have hh₂ := (mem_moyPrasad.1 (inv_mem hh)).1
  refine ⟨fun v => by simp only [commutatorElement_def, LinearEquiv.mul_apply, *], fun v => ?_⟩
  have := lie_mem_moyPrasadLie x h₀ hg.2 hh.2 (g⁻¹ (h⁻¹ v))
  rw [hg₂, hh₂] at this
  convert this using 2
  simp [commutatorElement_def, Ring.lie_def]
  abel

theorem smul_mem_moyPrasadLie_iff (h₀ : ϖ ≠ 0) (r : ℝ) (X : End K V) :
    ϖ • X ∈ moyPrasadLie x ϖ (r + 1) ↔ X ∈ moyPrasadLie x ϖ r := by
  refine forall_congr' fun v => ?_
  have := norm_pos_iff.2 h₀
  rw [LinearMap.smul_apply, x.map_smul, Real.rpow_add this, Real.rpow_one, mul_right_comm,
    mul_comm, mul_le_mul_iff_left₀ this]

theorem exists_mem_moyPrasad [Module.Finite K V] (hϖ : ‖ϖ‖ < 1) {r : ℝ} (hr : 0 < r) {X : End K V}
    (hX : X ∈ moyPrasadLie x ϖ r) : ∃ g ∈ moyPrasad x ϖ r, g.toLinearMap - 1 = X := by
  have hi : Function.Injective (1 + X : End K V) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have := map_add_eq x (Real.rpow_lt_one (norm_nonneg ϖ) hϖ hr) (hX v)
    rw [show v + X v = 0 from hv, map_zero] at this
    exact eq_zero_of_map_eq_zero x this.symm
  refine ⟨LinearEquiv.ofInjectiveEndo _ hi, (mem_moyPrasad_iff x hϖ hr _).2 fun v => ?_, ?_⟩
  · simpa using hX v
  · ext v
    simp

theorem moyPrasad_iso [Module.Finite K V] (h₀ : ϖ ≠ 0) (hϖ : ‖ϖ‖ < 1) {r s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) (hs : s ≤ 2 * r) :
    moyPrasad x ϖ s ≤ moyPrasad x ϖ r ∧ moyPrasadLie x ϖ s ≤ moyPrasadLie x ϖ r ∧
    ∃ e : (moyPrasad x ϖ r ⧸ (moyPrasad x ϖ s).subgroupOf (moyPrasad x ϖ r)) ≃*
        Multiplicative (moyPrasadLie x ϖ r ⧸
          (moyPrasadLie x ϖ s).addSubgroupOf (moyPrasadLie x ϖ r)),
      ∀ g : moyPrasad x ϖ r, e (QuotientGroup.mk g) =
        Multiplicative.ofAdd (QuotientAddGroup.mk ⟨g.1.toLinearMap - 1, g.2.2⟩) := by
  refine ⟨moyPrasad_antitone x h₀ hϖ.le hrs, moyPrasadLie_antitone x h₀ hϖ.le hrs, ?_⟩
  let φ : moyPrasad x ϖ r →* Multiplicative (moyPrasadLie x ϖ r ⧸
      (moyPrasadLie x ϖ s).addSubgroupOf (moyPrasadLie x ϖ r)) := MonoidHom.mk'
    (fun g => Multiplicative.ofAdd (QuotientAddGroup.mk ⟨g.1.toLinearMap - 1, g.2.2⟩))
    fun g h => by
      rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
      refine congrArg _ (QuotientAddGroup.eq_iff_sub_mem.2 ?_)
      have := moyPrasadLie_antitone x h₀ hϖ.le (hs.trans_eq (two_mul r))
        (mul_mem_moyPrasadLie x h₀ g.2.2 h.2.2)
      rw [AddSubgroup.mem_addSubgroupOf]
      convert this using 1
      ext v
      simp
      abel
  have hker : φ.ker = (moyPrasad x ϖ s).subgroupOf (moyPrasad x ϖ r) := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    exact (QuotientAddGroup.eq_zero_iff _).trans (and_iff_right g.2.1).symm
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨X, hX⟩ := QuotientAddGroup.mk_surjective y.toAdd
    obtain ⟨g, hg, hgX⟩ := exists_mem_moyPrasad x hϖ hr X.2
    exact ⟨⟨g, hg⟩, congrArg Multiplicative.ofAdd ((congrArg _ (Subtype.ext hgX)).trans hX)⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj), fun g => rfl⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι K V}

theorem mem_moyPrasadLie_iff (hb : x.IsOrthogonal b) (r : ℝ) (X : End K V) :
    X ∈ moyPrasadLie x ϖ r ↔
      ∀ i j, ‖LinearMap.toMatrix b b X i j‖ * x (b i) ≤ ‖ϖ‖ ^ r * x (b j) := by
  simp only [LinearMap.toMatrix_apply]
  exact ⟨fun h i j => (hb.repr_le _ i).trans (h _), fun h => hb.map_le x X (by positivity)
    fun j => x.le_of_repr b (by positivity) fun i => h i j⟩

private theorem mem_iff_toMatrix (hϖ : ‖ϖ‖ < 1) (hb : x.IsOrthogonal b) {r : ℝ} (hr : 0 < r)
    (g : V ≃ₗ[K] V) : g ∈ moyPrasad x ϖ r ↔ ∀ i j,
      ‖(LinearMap.toMatrix b b g.toLinearMap - 1) i j‖ * x (b i) ≤ ‖ϖ‖ ^ r * x (b j) := by
  rw [mem_moyPrasad_iff x hϖ hr, ← LinearMap.toMatrix_one b, ← map_sub,
    ← mem_moyPrasadLie_iff x hb]
  rfl

omit [Fintype ι] in
private theorem single_le {r : ℝ} {i j : ι} {c : K} (h : ‖c‖ * x (b i) ≤ ‖ϖ‖ ^ r * x (b j))
    (i' j' : ι) : ‖Matrix.single i j c i' j'‖ * x (b i') ≤ ‖ϖ‖ ^ r * x (b j') := by
  rw [Matrix.single_apply]
  split_ifs with hij
  · exact hij.1 ▸ hij.2 ▸ h
  · rw [norm_zero, zero_mul]
    positivity

theorem moyPrasad_eq_closure (hϖ : ‖ϖ‖ < 1) (hb : x.IsOrthogonal b) {r : ℝ} (hr : 0 < r) :
    moyPrasad x ϖ r = Subgroup.closure
      ({g | ∃ t : ι → K, (∀ i, ‖t i - 1‖ ≤ ‖ϖ‖ ^ r) ∧
          LinearMap.toMatrix b b g.toLinearMap = Matrix.diagonal t} ∪
        {g | ∃ i j c, i ≠ j ∧ ‖c‖ * x (b i) ≤ ‖ϖ‖ ^ r * x (b j) ∧
          LinearMap.toMatrix b b g.toLinearMap = Matrix.transvection i j c}) := by
  have := Module.Finite.of_basis b
  set H := Subgroup.closure (G := V ≃ₗ[K] V) _ with hHdef
  have hH : H ≤ moyPrasad x ϖ r := by
    rw [hHdef, Subgroup.closure_le]
    rintro g (⟨t, ht, hg⟩ | ⟨i, j, c, -, hc, hg⟩) <;>
      refine (mem_iff_toMatrix x hϖ hb hr g).2 fun i' j' => ?_
    · rcases eq_or_ne i' j' with rfl | h
      · simpa [hg, x.basis_pos] using ht i'
      · simp only [hg, Matrix.sub_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h,
          sub_self, norm_zero, zero_mul]
        positivity
    · simpa [hg, Matrix.transvection] using single_le x hc i' j'
  have hmul (g h : V ≃ₗ[K] V) : LinearMap.toMatrix b b (g * h).toLinearMap =
      LinearMap.toMatrix b b g.toLinearMap * LinearMap.toMatrix b b h.toLinearMap :=
    LinearMap.toMatrix_mul b _ _
  have hrow (k : ι) (c : ι → K) (T : Finset ι) (hT : k ∉ T)
      (hc : ∀ i ∈ T, ‖c i‖ * x (b i) ≤ ‖ϖ‖ ^ r * x (b k)) : ∃ u ∈ H,
        LinearMap.toMatrix b b u.toLinearMap = 1 + ∑ i ∈ T, Matrix.single i k (c i) := by
    induction T using Finset.induction with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert i T hi ih =>
      rw [Finset.mem_insert, not_or] at hT
      obtain ⟨u, hu, hu'⟩ := ih hT.2 fun j hj => hc j (Finset.mem_insert_of_mem hj)
      have hci := hc i (Finset.mem_insert_self i T)
      obtain ⟨t, -, ht⟩ := exists_mem_moyPrasad x hϖ hr
        (X := Matrix.toLin b b (Matrix.single i k (c i)))
        ((mem_moyPrasadLie_iff x hb r _).2 (by simpa using single_le x hci))
      have ht' : LinearMap.toMatrix b b t.toLinearMap = Matrix.transvection i k (c i) := by
        rw [sub_eq_iff_eq_add'.1 ht, map_add, LinearMap.toMatrix_one, LinearMap.toMatrix_toLin,
          Matrix.transvection]
      refine ⟨t * u, mul_mem (Subgroup.subset_closure (.inr ⟨i, k, c i, Ne.symm hT.1, hci, ht'⟩))
        hu, ?_⟩
      have h0 : Matrix.single i k (c i) * ∑ j ∈ T, Matrix.single j k (c j) = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun j hj =>
          Matrix.single_mul_single_of_ne _ _ _ _ (ne_of_mem_of_not_mem hj hT.2).symm _
      rw [hmul, ht', hu', Matrix.transvection, Finset.sum_insert hi, add_mul, one_mul, mul_add,
        mul_one, h0]
      abel
  have key (S : Finset ι) : ∀ g ∈ moyPrasad x ϖ r,
      (∀ j ∉ S, ∀ i ≠ j, LinearMap.toMatrix b b g.toLinearMap i j = 0) → g ∈ H := by
    induction S using Finset.induction with
    | empty =>
      refine fun g hg h => Subgroup.subset_closure (.inl
        ⟨fun i => LinearMap.toMatrix b b g.toLinearMap i i, fun i => ?_, ?_⟩)
      · simpa [x.basis_pos] using (mem_iff_toMatrix x hϖ hb hr g).1 hg i i
      · ext i j
        rcases eq_or_ne i j with rfl | hij
        · simp
        · rw [h j (by simp) i hij, Matrix.diagonal_apply_ne _ hij]
    | insert k S hk ih =>
      intro g hg h
      have hA := (mem_iff_toMatrix x hϖ hb hr g).1 hg
      set A := LinearMap.toMatrix b b g.toLinearMap with hAdef
      have hkk : ‖A k k‖ = 1 := by
        have := map_add_eq x (Real.rpow_lt_one (norm_nonneg ϖ) hϖ hr)
          (v := b k) (w := (A k k - 1) • b k) (by simpa [x.map_smul] using hA k k)
        rw [sub_smul, one_smul, add_sub_cancel, x.map_smul] at this
        exact (mul_eq_right₀ (x.basis_pos b k).ne').1 this
      have hk₀ : A k k ≠ 0 := norm_ne_zero_iff.1 (by simp [hkk])
      obtain ⟨u, hu, hu'⟩ := hrow k (fun i => -(A i k / A k k)) (Finset.univ.erase k) (by simp)
        fun i hi => by simpa [hkk, Matrix.one_apply_ne (Finset.ne_of_mem_erase hi)] using hA i k
      refine (mul_mem_cancel_left hu).1 (ih _ (mul_mem (hH hu) hg) fun j hj i hij => ?_)
      have hsum : ((∑ i ∈ Finset.univ.erase k, Matrix.single i k (-(A i k / A k k))) * A) i j =
          if i = k then 0 else -(A i k / A k k) * A k j := by
        rw [Finset.sum_mul, Matrix.sum_apply]
        split_ifs with hik
        · exact Finset.sum_eq_zero fun l hl => Matrix.single_mul_apply_of_ne _ _ _ _ _
            (hik ▸ (Finset.ne_of_mem_erase hl).symm) _
        · rw [Finset.sum_eq_single i
            (fun l _ hl => Matrix.single_mul_apply_of_ne _ _ _ _ _ hl.symm _)
            (by simp [hik]), Matrix.single_mul_apply_same]
      rw [hmul, hu', ← hAdef, add_mul, one_mul, Matrix.add_apply, hsum]
      rcases eq_or_ne j k with rfl | hjk
      · rw [if_neg hij]
        field_simp
        ring
      · have hj' : j ∉ insert k S := by simp [hjk, hj]
        simp [h j hj' i hij, h j hj' k hjk.symm]
  exact le_antisymm (fun g hg => key Finset.univ g hg (by simp)) hH

end Science.Buildings
