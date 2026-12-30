import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Adeles
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.Cl
set_option linter.unusedSectionVars false
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open Loc
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {v w : RamanujanSelberg.Pl K}
open AdelicRules (ev)

theorem exists_finset {X I : Type} {Y : I → Type} [TopologicalSpace X] [∀ i, TopologicalSpace (Y i)] [∀ i, T1Space (Y i)] {C W : Set X} {x : X}
    (hC : IsCompact C) (hW : W ∈ 𝓝 x) {f : ∀ i, X → Y i} (hf : ∀ i, Continuous (f i)) (inj : ∀ y, (∀ i, f i y = f i x) → y = x) :
    ∃ T : Finset I, ∀ y ∈ C, (∀ i ∈ T, f i y = f i x) → y ∈ W := by
  obtain ⟨V, sub, o, m⟩ := mem_nhds_iff.1 hW
  obtain ⟨T, h⟩ := (hC.diff o).elim_finite_subcover (fun i => {y | f i y ≠ f i x}) (fun i => isOpen_ne.preimage (hf i))
    fun y h => Set.mem_iUnion.2 (not_forall.1 fun e => h.2 (inj y e ▸ m))
  exact ⟨T, fun y c e => sub (by_contra fun n => let ⟨i, a, b⟩ := Set.mem_iUnion₂.1 (h ⟨c, n⟩); b (e i a))⟩

theorem tendsto_ind : Tendsto (fun T : Finset (RamanujanSelberg.Pl K) => ind (T : Set (RamanujanSelberg.Pl K))) atTop (𝓝 1) := fun W hW => by
  obtain ⟨T, h⟩ := exists_finset Z.K.Ad.isCompact_integral_finiteAdeles hW AdelicRules.continuous_ev fun _ => AdelicRules.ev_ext
  refine (eventually_ge_atTop T).mono fun S l => h _ (fun w => ?_) fun w m => by simp [l m]
  show Valued.v (ev w _) ≤ 1
  rw [AdelicRules.ev_ind]; split_ifs <;> simp

theorem mem_of_parts {A : Type} [Ring A] [Algebra (FiniteAdeles₈ K) A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul (FiniteAdeles₈ K) A]
    {H : Subgroup Aˣ} (cl : IsClosed (H : Set Aˣ)) {a : Aˣ} (h : ∀ w : RamanujanSelberg.Pl K, part {w} a ∈ H) : a ∈ H := by
  have T (x : A) : Tendsto (fun T : Finset (RamanujanSelberg.Pl K) => pr (T : Set (RamanujanSelberg.Pl K)) x) atTop (𝓝 x) := by
    simpa [AdelicRules.adelicProj_apply] using ((tendsto_ind (K := K)).smul_const (x - 1)).add_const 1
  refine cl.mem_of_tendsto (b := atTop) (f := fun T : Finset (RamanujanSelberg.Pl K) => part (T : Set (RamanujanSelberg.Pl K)) a)
    (Units.isEmbedding_embedProduct.tendsto_nhds_iff.2 ((T a).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp (T a⁻¹.val))))
    (.of_forall fun T => ?_)
  induction T using Finset.cons_induction with
  | empty => simp
  | cons w T n ih => rw [Finset.coe_cons, Set.insert_eq, AdelicRules.part_union (by simpa)]; exact H.mul_mem (h w) ih

theorem part_single (y : (FiniteAdeles₈ K)ˣ) : part {w} y = idele w (y.map (ev w).toMonoidHom) := Units.ext <| AdelicRules.ev_ext fun v => by
  obtain rfl | n := eq_or_ne v w
  exacts [by simp, by simp [AdelicRules.ev_idele_ne n, n]]

theorem part_finset (T : Finset (RamanujanSelberg.Pl K)) (y : (FiniteAdeles₈ K)ˣ) : part (T : Set (RamanujanSelberg.Pl K)) y = ∏ w ∈ T, idele w (y.map (ev w).toMonoidHom) := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons w T n ih => rw [Finset.coe_cons, Set.insert_eq, AdelicRules.part_union (by simpa), Finset.prod_cons, ih, part_single]

theorem exists_unif (w : RamanujanSelberg.Pl K) : ∃ ϖ, RamanujanSelberg.Unif w ϖ := by
  obtain ⟨x, h⟩ := w.valuedAdicCompletion_surjective K (WithZero.exp (-1 : ℤ))
  exact ⟨.mk0 x (ne_zero_of_map (h.trans_ne WithZero.exp_ne_zero)), h⟩

theorem exists_exp (x : (w.adicCompletion K)ˣ) : ∃ n : ℤ, Valued.v x.val = WithZero.exp n := ⟨_, (WithZero.exp_log (by simp)).symm⟩

theorem part_mem {H : Subgroup (FiniteAdeles₈ K)ˣ} (cl : IsClosed (H : Set (FiniteAdeles₈ K)ˣ)) {S : Set (RamanujanSelberg.Pl K)} (h : ∀ w ∈ S, ∀ ϖ, RamanujanSelberg.Unif w ϖ → idele w ϖ ∈ H) (y) :
    part S y ∈ H := mem_of_parts (K := K) cl fun w => by
  rw [AdelicRules.part_part]
  by_cases m : w ∈ S
  swap; simp [m]
  rw [Set.singleton_inter_of_mem m, part_single]
  generalize y.map (ev w).toMonoidHom = x
  obtain ⟨ϖ, u⟩ := exists_unif w
  obtain ⟨n, e⟩ := exists_exp x
  let L := H.comap (.mk' (idele w) AdelicRules.idele_mul)
  refine (L.mul_mem_cancel_right (L.zpow_mem (h w m ϖ u) (n + 1))).1 (h w m _ ?_)
  rw [RamanujanSelberg.Unif, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, u, e, ← WithZero.exp_zsmul, ← WithZero.exp_add]
  simp

theorem char_eq_one {A : Type} [CommGroup A] [TopologicalSpace A] [ContinuousMul A] [T2Space A] (z : (FiniteAdeles₈ K)ˣ →ₜ* A)
    (gl : ∀ x : Kˣ, z (x.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom) = 1) (h : ∀ᶠ w in cofinite, ∀ ϖ, RamanujanSelberg.Unif w ϖ → z (idele w ϖ) = 1) (y) : z y = 1 := by
  obtain ⟨T, hT⟩ := (eventually_cofinite.1 h).exists_finset
  let f (w : RamanujanSelberg.Pl K) := Function.extend Units.val (z ∘ idele w) 1
  have hf (w x) : f w (Units.val x) = z (idele w x) := Units.val_injective.extend_apply _ _ x
  have e (y : (FiniteAdeles₈ K)ˣ) : z y = ∏ w ∈ T, f w (ev w y) := by
    have : z (part (T : Set (RamanujanSelberg.Pl K))ᶜ y) = 1 := part_mem (H := z.toMonoidHom.ker) (isClosed_singleton.preimage z.continuous)
      (fun w n => not_not.1 (mt (hT w).2 n)) y
    conv_lhs => rw [← AdelicRules.part_mul_compl (T : Set (RamanujanSelberg.Pl K)) y, map_mul, this, mul_one, part_finset, map_prod]
    simp only [← hf]; rfl
  have c : ContinuousAt (fun a => ∏ w ∈ T, f w (ev w a)) y.val := tendsto_finset_prod _ fun w _ => by
    have o : IsOpenEmbedding (Units.val : (w.adicCompletion K)ˣ → _) := Units.isOpenEmbedding_val
    exact Tendsto.comp ((o.continuousAt_iff (g := f w) (x := y.map (ev w).toMonoidHom)).1
      ((z.continuous.comp (AdelicRules.continuous_idele w)).congr fun x => (hf w x).symm).continuousAt) ((AdelicRules.continuous_ev w).tendsto _)
  refine (e y).trans (isClosed_singleton.closure_subset (c.continuousWithinAt.mem_closure (Z.K.Ad.denseRange_algebraMap _) ?_))
  rintro _ ⟨x, rfl⟩
  obtain rfl | n := eq_or_ne x 0
  · exact Finset.prod_eq_one fun w _ => Function.extend_apply' _ _ _ (by simp)
  · exact (e _).symm.trans (gl (.mk0 x n))

variable (K) in
def units : Subgroup (FiniteAdeles₈ K)ˣ := (Z.K.Ad.integralFiniteAdeles₈ K).toSubmonoid.units

theorem mem_units {y : (FiniteAdeles₈ K)ˣ} : y ∈ units K ↔ ∀ w, Valued.v (ev w y.val) = 1 := forall_and.symm.trans <| forall_congr' fun w => by
  show Z.K.Ad.val w y.val ≤ 1 ∧ Z.K.Ad.val w y⁻¹.val ≤ 1 ↔ Z.K.Ad.val w y.val = 1
  rw [map_units_inv, inv_le_one₀ (zero_lt_iff.2 (y.isUnit.map (Z.K.Ad.val w)).ne_zero), le_antisymm_iff]

theorem isOpen_units : IsOpen (units K : Set (FiniteAdeles₈ K)ˣ) := Submonoid.isOpen_units Z.K.Ad.isOpen_integral_finiteAdeles₂
theorem isCompact_units : IsCompact (units K : Set (FiniteAdeles₈ K)ˣ) := Submonoid.units_isCompact Z.K.Ad.isCompact_integral_finiteAdeles

theorem mem_of_roots {H : Subgroup (FiniteAdeles₈ K)ˣ} (cl : IsClosed (H : Set (FiniteAdeles₈ K)ˣ)) (gl : ∀ x : Kˣ, x.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom ∈ H)
    (un : units K ≤ H) (root : ∀ y (n : ℕ), n ≠ 0 → y ^ n ∈ H → y ∈ H) (y) : y ∈ H := by
  rw [← AdelicRules.part_univ (K := K) y]
  refine part_mem cl (fun w _ ϖ u => ?_) y
  obtain ⟨h, h0, e⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)).exists_pow_eq_one
  rw [← map_pow] at e
  obtain ⟨g, hg : w.asIdeal ^ h = Ideal.span {g}⟩ := ((ClassGroup.mk0_eq_one_iff _).1 e).principal
  have g0 : (g : K) ≠ 0 := by simpa [hg] using pow_ne_zero h w.ne_bot
  let x := (Units.mk0 _ g0).map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom
  have lt (v) : Valued.v (ev v x) < 1 ↔ w.asIdeal ≤ v.asIdeal := by
    rw [show Valued.v (ev v x) = _ from Z.K.Ad.val_alg (g : K), ← Ideal.IsPrime.pow_le_iff h0.ne', hg, Ideal.span_singleton_le_iff_mem]
    exact v.valuation_lt_one_iff_mem g
  obtain ⟨n, e : Valued.v (ev w x) = _⟩ := exists_exp (x.map (ev w).toMonoidHom)
  have n0 : n < 0 := WithZero.exp_lt_exp.1 (e ▸ (lt w).2 le_rfl)
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat n0.le
  refine root _ n (by omega) ((H.mul_mem_cancel_right (x := x⁻¹) (inv_mem (gl _))).1 (un (mem_units.2 fun v => ?_)))
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, map_units_inv, map_inv₀]
  obtain rfl | ne := eq_or_ne v w
  · rw [AdelicRules.ev_idele, u, e, ← WithZero.exp_nsmul]; simp [WithZero.exp_neg, -WithZero.inv_exp]
  · have : Valued.v (ev v x) = 1 := eq_of_le_of_not_lt (Z.K.Ad.alg_mem g v) fun l =>
      ne (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top ((lt v).1 l)).symm)
    simp [AdelicRules.ev_idele_ne ne, this]

theorem norm_char {A : Type} [NormedField A] (z : (FiniteAdeles₈ K)ˣ →ₜ* Aˣ) (gl : ∀ x : Kˣ, z (x.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom) = 1) (y) :
    ‖(z y : A)‖ = 1 := by
  let f : (FiniteAdeles₈ K)ˣ →* ℝ := ⟨⟨fun y => ‖(z y : A)‖, by simp⟩, by simp⟩
  have c : Continuous f := (Units.continuous_val.comp z.continuous).norm
  obtain ⟨B, hB⟩ := (isCompact_units.image c).bddAbove
  have le (y) (h : y ∈ units K) : f y ≤ 1 := not_lt.1 fun l =>
    (pow_unbounded_of_one_lt B l).elim fun n k => k.not_ge (hB ⟨_, pow_mem h n, map_pow _ _ _⟩)
  exact mem_of_roots (H := f.ker) (isClosed_singleton.preimage c) (fun x => show ‖(z _ : A)‖ = 1 by rw [gl]; simp)
    (fun y h => (le y h).antisymm ((inv_le_one₀ (z y).norm_pos).1 ((map_inv f y).ge.trans (le _ (inv_mem h)))))
    (fun y n n0 h => (pow_eq_one_iff_of_nonneg (norm_nonneg (z y : A)) n0).1 ((map_pow f y n).symm.trans h)) y

theorem finite_quot {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {C V : Subgroup G} (c : IsCompact (C : Set G))
    (o : IsOpen (V : Set G)) : Finite (C ⧸ V.subgroupOf C) :=
  have : CompactSpace C := isCompact_iff_compactSpace.1 c
  Subgroup.quotient_finite_of_isOpen _ (o.preimage continuous_subtype_val)

theorem exists_complex {F : Type} [Field F] (ι : ℂ →+* F) (z : (FiniteAdeles₈ K)ˣ →* F) (sm : ∀ᶠ y in 𝓝 1, z y = 1)
    (gl : ∀ x : Kˣ, z (x.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom) ∈ ι.fieldRange) :
    ∃ χ : (FiniteAdeles₈ K)ˣ →* ℂ, IsLocallyConstant χ ∧ ∀ y, ι (χ y) = z y := by
  let H : Subgroup (FiniteAdeles₈ K)ˣ := ⟨ι.fieldRange.toSubmonoid.comap z, fun {y} h => show z y⁻¹ ∈ ι.fieldRange from map_inv z y ▸ inv_mem h⟩
  have o := H.isOpen_of_mem_nhds (sm.mono fun y e => show z y ∈ ι.fieldRange from e ▸ one_mem _)
  have root (y) (n : ℕ) (n0 : n ≠ 0) : y ^ n ∈ H → y ∈ H := fun ⟨c, e⟩ =>
    (IsAlgClosed.splits _).mem_range_of_isRoot (i := ι) (x := z y) (Polynomial.X_pow_sub_C_ne_zero n0.bot_lt c) (by simp [e])
  have := finite_quot isCompact_units o
  have all (y) : ∃ c, ι c = z y := mem_of_roots (H.isClosed_of_isOpen o) gl (fun y h =>
    (Subgroup.exists_pow_mem_of_relIndex_ne_zero (H := H) Subgroup.index_ne_zero_of_finite h).elim fun n k => root y n k.1.ne' k.2.2.1) root y
  choose χ e using all
  refine ⟨⟨⟨χ, ι.injective (by simp [e])⟩, fun _ _ => ι.injective (by simp [e])⟩, (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, e⟩
  rw [← map_mul_left_nhds_one y]
  exact sm.mono fun u h => ι.injective (by simp [e, h])

end ArtinSoluble.L.Op.Cl
