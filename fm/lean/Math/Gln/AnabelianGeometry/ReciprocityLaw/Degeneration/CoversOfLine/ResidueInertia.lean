import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.ResidueOrders
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Valuations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Residue
open PadicSections.B PadicSections.V MulAction Pointwise Filter

variable {κ K F Γ : Type} [Field κ] [Field K] [Field F] [Algebra κ K] [Algebra K F] [Group Γ]
  [MulSemiringAction Γ F]

variable (κ K F Γ) in
structure IsCover [TopologicalSpace Γ] : Prop where
  isFunField : IsFunField κ K
  smooth : ∀ z : F, IsOpen {g : Γ | g • z = z}
  tame : ∀ U : Subgroup Γ, IsOpen (U : Set Γ) → (U.index : κ) ≠ 0

variable [IsGaloisGroup Γ K F]

variable (K F) in
abbrev level (U : Subgroup Γ) : IntermediateField K F := FixedPoints.intermediateField U

variable (κ K F) in
theorem isScalarTower_level [Algebra κ F] [IsScalarTower κ K F] (U : Subgroup Γ) :
    IsScalarTower κ (level K F U) F := .of_algebraMap_eq fun _ => rfl

variable (K) in
theorem exists_algebraMap {z : F} (h : ∀ g : Γ, g • z = z) : ∃ a : K, algebraMap K F a = z :=
  Algebra.IsInvariant.isInvariant z h

variable (K) in
include K in
theorem smul_constant [Algebra κ F] [IsScalarTower κ K F] (g : Γ) (c : κ) :
    g • algebraMap κ F c = algebraMap κ F c := by
  rw [IsScalarTower.algebraMap_apply κ K F, smul_algebraMap]

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]

theorem compactSpace_of_isOpen {U : Subgroup Γ} (hU : IsOpen (U : Set Γ)) : CompactSpace U :=
  isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact

section Smooth
variable (hs : ∀ z : F, IsOpen {g : Γ | g • z = z})
include hs

open Polynomial in
variable (K) in
theorem isGalois_of_smooth : IsGalois K F := by
  have := isAlgebraic_of_fixed hs fun _ h => exists_algebraMap K h
  have key (z : F) :
      (minpoly K z).map (algebraMap K F) ∣ ∏ w ∈ (finite_orbit hs z).toFinset, (X - C w) := by
    obtain ⟨p, hp⟩ := (mem_lifts _).1 <| (lifts_iff_coeff_lifts (f := algebraMap K F)
      (∏ w ∈ (finite_orbit hs z).toFinset, (X - C w))).2
      fun n => exists_algebraMap K fun g : Γ => by rw [← coeff_smul, smul_prod_X_sub_C]
    refine hp ▸ Polynomial.map_dvd _ (minpoly.dvd K z ?_)
    rw [← eval_map_algebraMap, hp, eval_prod]
    exact Finset.prod_eq_zero (i := z) (by simp) (by simp)
  exact isGalois_iff.2 ⟨⟨fun z => (separable_map _).1
    ((separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h => h).of_dvd (key z))⟩,
    ⟨fun z => (Splits.prod fun w _ => .X_sub_C w).of_dvd (monic_prod_X_sub_C _ _).ne_zero (key z)⟩⟩

variable (K) in
include K in
theorem mem_of_fixes {U : Subgroup Γ} (hU : IsOpen (U : Set Γ)) {g : Γ}
    (h : ∀ z : F, (∀ u : U, u • z = z) → g • z = z) : g ∈ U := by
  have := compactSpace_of_isOpen hU
  obtain ⟨u, hu⟩ := exists_smul_eq_apply (Γ := U) (fun z => (hs z).preimage continuous_subtype_val)
    (MulSemiringAction.toRingHom Γ F g) h
  obtain rfl : g = u := (IsGaloisGroup.faithful K).eq_of_smul_eq_smul hu
  exact u.2

theorem finrank_level {U : Subgroup Γ} (hU : IsOpen (U : Set Γ)) :
    Module.finrank K (level K F U) = U.index := by
  have := isGalois_of_smooth K hs
  have surj : Function.Surjective (MulSemiringAction.toAlgAut Γ K F) := fun σ =>
    (exists_smul_eq_apply hs (σ : F →+* F) fun z hz => by
      obtain ⟨a, rfl⟩ := exists_algebraMap K hz
      exact σ.commutes a).imp fun g hg => AlgEquiv.ext fun z => (hg z).symm
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, ← Subgroup.index_comap_of_surjective _ surj]
  congr 1
  exact Subgroup.ext fun g => ⟨fun h => mem_of_fixes K hs hU fun z hz => h ⟨z, hz⟩,
    fun h z => z.2 ⟨g, h⟩⟩

theorem finiteDimensional_level {U : Subgroup Γ} (hU : IsOpen (U : Set Γ)) :
    FiniteDimensional K (level K F U) := by
  have := U.quotient_finite_of_isOpen hU
  exact .of_finrank_pos (by rw [finrank_level hs hU]; exact Nat.card_pos)

theorem valuation_smul {V : ValuationSubring F} {g : Γ} (hg : g • V = V) (z : F) :
    V.valuation (g • z) = V.valuation z := by
  have le {g : Γ} (hg : g • V = V) (z : F) : V.valuation z ≤ V.valuation (g • z) := by
    by_contra! h
    obtain ⟨n, hn, e⟩ := exists_pow_smul_eq hs g z
    have : StrictAnti fun n : ℕ => V.valuation (g ^ n • z) := strictAnti_nat_of_succ_lt fun n => by
      have := (smul_valuation_lt (g ^ n)).2 h
      rwa [show g ^ n • V = V from (stabilizer Γ V).pow_mem hg n, ← mul_smul, ← pow_succ] at this
    exact hn (this.injective (by simp [e]))
  exact le_antisymm (by simpa using le (inv_smul_eq_iff.2 hg.symm) (g • z)) (le hg z)

def tameCharacter {V : ValuationSubring F} (g : stabilizer Γ V) :
    F →*₀ IsLocalRing.ResidueField V where
  toFun z := IsLocalRing.residue V ⟨g.1 • z / z, V.mem_of_valuation_le_one _ <| by
    rw [map_div₀, valuation_smul hs g.2]; exact div_self_le_one _⟩
  map_zero' := (congrArg _ (Subtype.ext (by simp))).trans (map_zero _)
  map_one' := (congrArg _ (Subtype.ext (by simp))).trans (map_one _)
  map_mul' a b := (congrArg _ (Subtype.ext (by simp [div_mul_div_comm]))).trans (map_mul _ _ _)

theorem tameCharacter_eq_one {V : ValuationSubring F} {g : stabilizer Γ V} {z : F} (hz : z ≠ 0) :
    tameCharacter hs g z = 1 ↔ V.valuation (g.1 • z - z) < V.valuation z := by
  change IsLocalRing.residue V _ = IsLocalRing.residue V 1 ↔ _
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]
  change V.valuation (g.1 • z / z - 1) < 1 ↔ _
  rw [div_sub_one hz, map_div₀, div_lt_one₀ (V.valuation.pos_iff.2 hz)]

end Smooth

namespace IsCover
variable [IsAlgClosed κ] [Algebra κ F] [IsScalarTower κ K F] [IsGalois K F] (h : IsCover κ K F Γ)
include h

theorem subgroup {U : Subgroup Γ} (hU : IsOpen (U : Set Γ)) : IsCover κ (level K F U) F U where
  isFunField :=
    have := finiteDimensional_level (K := K) h.smooth hU
    isFunField_extension _ h.isFunField
  smooth z := (h.smooth z).preimage continuous_subtype_val
  tame H hH := by
    have := h.tame (H.map U.subtype) (hU.isOpenMap_subtype_val _ hH)
    rw [Subgroup.index_map_subtype, Nat.cast_mul] at this
    exact left_ne_zero_of_mul this

omit [IsAlgClosed κ] in
theorem below_eq_below {W W' : HPlace κ F} : below K W = below K W' ↔ ∃ g : Γ, g • W.1 = W'.1 := by
  refine below_eq_iff.trans ⟨fun e => exists_smul_eq h.smooth fun z hz => ?_, fun ⟨g, hg⟩ a => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_algebraMap K hz
    exact e a
  · rw [← hg, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]

variable (W : HPlace κ F)

theorem exists_uniformizer {U : Subgroup Γ} (hU : IsOpen (U : Set Γ)) :
    ∃ t : F, t ≠ 0 ∧ W.1.valuation t < 1 ∧ (∀ u : U, u • t = t) ∧
      ∀ z : F, z ≠ 0 → (∀ u : U, u • z = z) → ∃ n : ℤ, W.1.valuation z = W.1.valuation (t ^ n) := by
  have := isScalarTower_level κ K F U
  have hL := (h.subgroup hU).isFunField
  obtain ⟨t, ht⟩ := exists_isUnif hL (below _ W)
  refine ⟨t, by simpa using ne_zero_of_isUnif₁₄ ht, valuation_below_lt_one.1 ht.1, t.2, fun z h0 hz => ?_⟩
  have := valuation_eq_zpow hL (a := ⟨z, hz⟩) (fun e => h0 (congrArg Subtype.val e)) ht
  rw [← map_zpow₀, valuation_below_eq, map_zpow₀] at this
  exact ⟨_, this⟩

theorem eventually_pow_lt {u a : F} (hu : W.1.valuation u < 1) (ha : a ≠ 0) :
    ∀ᶠ n : ℕ in atTop, W.1.valuation u ^ n < W.1.valuation a := by
  rcases eq_or_ne u 0 with rfl | hu0
  · exact (eventually_ne_atTop 0).mono fun n hn => by simpa [hn, zero_lt_iff] using ha
  obtain ⟨t, t0, t1, -, ht⟩ := h.exists_uniformizer W (U := stabilizer Γ u ⊓ stabilizer Γ a)
    ((h.smooth u).inter (h.smooth a))
  obtain ⟨i, hi⟩ := ht u hu0 fun g => g.2.1
  obtain ⟨j, hj⟩ := ht a ha fun g => g.2.2
  have pos := W.1.valuation.pos_iff.2 t0
  rw [map_zpow₀] at hi hj
  rw [hi, zpow_lt_one_iff_right_of_lt_one₀ pos t1] at hu
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop j] with n hn
  rw [hi, hj, ← zpow_natCast, ← zpow_mul, zpow_lt_zpow_iff_right_of_lt_one₀ pos t1]
  nlinarith

theorem valuation_smul_sub {g : Γ} (hg : g • W.1 = W.1) {z : F} (hz : z ∈ W.1) :
    W.1.valuation (g • z - z) < 1 := by
  have := isScalarTower_level κ K F (stabilizer Γ z)
  obtain ⟨c, hc⟩ := PadicSections.G.degreeOnePlace_res (below (level K F (stabilizer Γ z)) W)
    (deg_eq_one (h.subgroup (h.smooth z)).isFunField _) ⟨z, fun g => g.2⟩ hz
  replace hc : W.1.valuation (z - algebraMap κ F c) < 1 := valuation_below_lt_one.1 hc
  simpa [smul_sub, smul_constant K] using
    W.1.valuation.map_sub_lt ((valuation_smul h.smooth hg _).trans_lt hc) hc

theorem tameCharacter_congr (g : stabilizer Γ W.1) {a b : F} (e : W.1.valuation a = W.1.valuation b) :
    tameCharacter h.smooth g a = tameCharacter h.smooth g b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using e
  have one : W.1.valuation (a / b) = 1 := by simp [e, hb]
  refine eq_of_div_eq_one ?_
  rw [← map_div₀, tameCharacter_eq_one _ (W.1.valuation.ne_zero_iff.1 (one ▸ one_ne_zero)), one]
  exact h.valuation_smul_sub W g.2 (W.1.mem_of_valuation_le_one _ one.le)

def tameHom {t : F} (ht : t ≠ 0) : stabilizer Γ W.1 →* IsLocalRing.ResidueField W.1 where
  toFun g := tameCharacter h.smooth g t
  map_one' := (tameCharacter_eq_one _ ht).2 (by simpa [zero_lt_iff] using ht)
  map_mul' g k := by
    rw [← h.tameCharacter_congr W g (valuation_smul h.smooth k.2 t)]
    refine (congrArg (IsLocalRing.residue W.1) (Subtype.ext ?_)).trans (map_mul _ _ _)
    change (g.1 * k.1) • t / t = g.1 • k.1 • t / k.1 • t * (k.1 • t / t)
    rw [mul_smul, div_mul_div_cancel₀ ((smul_ne_zero_iff_ne _).2 ht)]

theorem exists_generator (N : OpenNormalSubgroup Γ) :
    ∃ y ∈ stabilizer Γ W.1, ∀ g ∈ stabilizer Γ W.1, ∃ k : ℤ, (y ^ k)⁻¹ * g ∈ N := by
  obtain ⟨t, t0, -, fixed, ht⟩ := h.exists_uniformizer W (U := N.toSubgroup) N.isOpen
  set χ := (h.tameHom W t0).toHomUnits
  have ker (g : stabilizer Γ W.1) (hg : g ∈ χ.ker) : g.1 ∈ N := by
    refine mem_of_fixes K h.smooth (U := N.toSubgroup) N.isOpen fun z hz => ?_
    by_contra hw
    rw [← sub_eq_zero] at hw
    obtain ⟨n, hn⟩ := ht _ hw fun u => by
      have : (g.1⁻¹ * u * g) • z = z := hz ⟨_, Subgroup.Normal.conj_mem' inferInstance _ u.2 _⟩
      rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
      rw [smul_sub, hz u, Subgroup.smul_def, this]
    have near (i : ℕ) := (tameCharacter_eq_one h.smooth (g := g ^ i) hw).1 <| by
      rw [h.tameCharacter_congr W _ hn, map_zpow₀,
        show tameCharacter h.smooth (g ^ i) t = 1 from congrArg Units.val (pow_mem hg i), one_zpow]
    have sum : ∑ i ∈ Finset.range N.toSubgroup.index, (g ^ i).1 • (g.1 • z - z) = 0 := by
      simp only [Subgroup.coe_pow, smul_sub, ← mul_smul, ← pow_succ]
      rw [Finset.sum_range_sub (fun i => g.1 ^ i • z), pow_zero, one_smul, sub_eq_zero]
      exact hz ⟨_, N.toSubgroup.pow_index_mem g.1⟩
    have := W.1.valuation.map_sum_lt (s := Finset.range N.toSubgroup.index)
      (W.1.valuation.ne_zero_iff.2 hw) fun i _ => near i
    rw [Finset.sum_sub_distrib, sum, zero_sub, Valuation.map_neg, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, map_mul, ← map_natCast (algebraMap κ F),
      valuation_constant W (h.tame N.toSubgroup N.isOpen), one_mul] at this
    exact this.false
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : χ.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := N.toSubgroup.subgroupOf _) fun g hg =>
    Units.ext <| (tameCharacter_eq_one h.smooth t0).2 <| by
      simpa [show g.1 • t = t from fixed ⟨g.1, hg⟩, zero_lt_iff] using t0
  obtain ⟨y, hy⟩ := (isCyclic_of_injective_ringHom ((Units.coeHom _).comp (QuotientGroup.kerLift χ))
    (Units.val_injective.comp (QuotientGroup.kerLift_injective χ))).exists_generator
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨y, y.2, fun g hg => ?_⟩
  obtain ⟨k, hk⟩ := hy (QuotientGroup.mk ⟨g, hg⟩)
  exact ⟨k, ker ((y ^ k)⁻¹ * ⟨g, hg⟩) (QuotientGroup.eq.1 ((QuotientGroup.mk_zpow _ y k).trans hk))⟩

theorem procyclicClosure [TotallyDisconnectedSpace Γ] :
    ∃ y, stabilizer Γ W.1 = (Subgroup.zpowers y).topologicalClosure := by
  have hI := isClosed_stabilizer h.smooth W.1
  let S (N : OpenNormalSubgroup Γ) : Set Γ :=
    {y ∈ stabilizer Γ W.1 | ∀ g ∈ stabilizer Γ W.1, ∃ k : ℤ, (y ^ k)⁻¹ * g ∈ N}
  have closed (N : OpenNormalSubgroup Γ) : IsClosed (S N) := hI.inter <| by
    refine Eq.subst (motive := IsClosed) ?_ <| (isClosed_discrete {y : Γ ⧸ N.toSubgroup |
      ∀ g ∈ stabilizer Γ W.1, ∃ k : ℤ, y ^ k = g}).preimage QuotientGroup.continuous_mk
    exact Set.ext fun y => forall₂_congr fun g _ => exists_congr fun k =>
      QuotientGroup.eq (s := N.toSubgroup) (a := y ^ k) (b := g)
  have mono : Monotone S := fun N N' le y hy => ⟨hy.1, fun g hg => (hy.2 g hg).imp fun _ hk => le hk⟩
  let top : OpenNormalSubgroup Γ := ⟨⊤, Subgroup.normal_top⟩
  have : Nonempty (OpenNormalSubgroup Γ) := ⟨top⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    mono.directed_ge (h.exists_generator W) (fun N => (closed N).isCompact) closed
  rw [Set.mem_iInter] at hy
  refine ⟨y, le_antisymm (fun g hg => mem_closure_iff.2 fun O hO hgO => ?_)
    (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (hy top).1) hI)⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hO.preimage (continuous_const_mul g)) (by simpa)
  obtain ⟨k, hk⟩ := (hy N).2 g hg
  exact ⟨y ^ k, by simpa using hN (inv_mem hk), k, rfl⟩

theorem exists_valuation_eq {y : F} (hy : ∀ g : Γ, g • W.1 = W.1 → g • y = y) :
    ∃ a : K, W.1.valuation (algebraMap K F a) = W.1.valuation y := by
  rcases eq_or_ne y 0 with rfl | y0
  · exact ⟨0, by simp⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset F, ∀ g : Γ, (∀ a ∈ Z, a ∈ W.1 → g • a ∈ W.1) → g • y = y := by
    by_contra! H
    obtain ⟨g, hg⟩ := exists_forall_smul h.smooth (fun a w => (a ∈ W.1 → w ∈ W.1) ∧ (a = y → w ≠ y))
      fun Z => (H Z).imp fun g hg a ha => ⟨hg.1 a ha, fun e => by rw [e]; exact hg.2⟩
    exact (hg y).2 rfl (hy g (smul_eq_of_mapsTo h.smooth fun a => (hg a).1))
  obtain ⟨u, hu, H⟩ := exists_separating h.smooth W.1 Z
  replace hu := valuation_eq_one_of_sub_one hu
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ u' ∈ orbit Γ u, ∀ y' ∈ orbit Γ y, W.1.valuation u' < 1 →
      W.1.valuation u' ^ n < W.1.valuation (y / y') := by
    refine ((finite_orbit h.smooth u).eventually_all.2 fun u' _ =>
      (finite_orbit h.smooth y).eventually_all.2 ?_).exists (f := atTop)
    rintro _ ⟨g, rfl⟩
    exact eventually_imp_distrib_left.2 fun lt =>
      h.eventually_pow_lt W lt (div_ne_zero y0 ((smul_ne_zero_iff_ne g).2 y0))
  have near := valuation_sum_orbit_sub h.smooth (z := u ^ n * y) (W.1.valuation.ne_zero_iff.2 y0)
    fun g => (H g).1.imp (fun e => by
      rw [smul_mul', smul_pow', e, hZ g fun a ha haW => by
        have := (H g).2 a ha haW
        rw [← W.1.valuation_le_one_iff] at this ⊢
        rwa [smul_mul', e, map_mul, hu, one_mul] at this]) fun lt => by
      have := hn _ (mem_orbit u g) _ (mem_orbit y g) lt
      rw [map_div₀, lt_div_iff₀ (W.1.valuation.pos_iff.2 ((smul_ne_zero_iff_ne g).2 y0))] at this
      simpa using this
  obtain ⟨a, ha⟩ := exists_algebraMap K (smul_sum_orbit (finite_orbit h.smooth (u ^ n * y)))
  have e : W.1.valuation (u ^ n * y) = W.1.valuation y := by simp [hu]
  rw [← ha, ← e] at near
  exact ⟨a, (W.1.valuation.map_eq_of_sub_lt near).trans e⟩

theorem exists_valuation_eq_pow [TotallyDisconnectedSpace Γ] (y : F) :
    ∃ n : ℕ, (n : κ) ≠ 0 ∧ ∃ a : K, W.1.valuation (algebraMap K F a) = W.1.valuation (y ^ n) := by
  set I := stabilizer Γ W.1
  have fin : (orbit I y).Finite := (finite_orbit h.smooth y).subset (orbit_subgroup_subset _ _)
  obtain ⟨N, hN⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (h.smooth y) (one_smul _ _)
  have dvd : (stabilizer I y).index ∣ N.toSubgroup.index :=
    (Subgroup.relIndex_dvd_of_le_left (H := N.toSubgroup) (K := stabilizer Γ y) I hN).trans
      (Subgroup.relIndex_dvd_index_of_normal _ _)
  rw [index_stabilizer, Set.ncard_eq_toFinset_card _ fin] at dvd
  obtain ⟨a, ha⟩ := h.exists_valuation_eq W (y := ∏ w ∈ fin.toFinset, w) fun g hg => by
    rw [Finset.smul_prod']
    refine Finset.prod_equiv (toPerm (⟨g, hg⟩ : I)) (fun w => ?_) fun w _ => rfl
    simp only [Set.Finite.mem_toFinset, ← orbit_eq_iff, toPerm_apply, orbit_smul]
  refine ⟨_, ne_zero_of_dvd_ne_zero (h.tame N.toSubgroup N.isOpen) (Nat.cast_dvd_cast dvd), a, ?_⟩
  rw [ha, map_prod, map_pow]
  refine Finset.prod_eq_pow_card fun w hw => ?_
  obtain ⟨g, rfl⟩ := fin.mem_toFinset.1 hw
  exact valuation_smul h.smooth g.2 y

theorem dvd_ord_below_iff {y : F} {a : K} {m : ℕ} {χ : Γ → κ} (y0 : y ≠ 0) (hm : m ≠ 0)
    (ha : algebraMap K F a = y ^ m) (hy : ∀ g : Γ, g • y = algebraMap κ F (χ g) * y) :
    (m : ℤ) ∣ ord (below K W) a ↔ ∀ g : Γ, g • W.1 = W.1 → χ g = 1 := by
  have a0 : a ≠ 0 := (map_ne_zero (algebraMap K F)).1 (ha ▸ pow_ne_zero m y0)
  simp only [dvd_ord_iff h.isFunField a0 hm, valuation_below_eq]
  simp only [ha, map_pow, pow_left_inj₀ zero_le zero_le hm]
  refine ⟨fun ⟨b, hb⟩ g hg => ?_, fun H =>
    (h.exists_valuation_eq W fun g hg => by simp [hy, H g hg]).imp fun _ => Eq.symm⟩
  have b0 : algebraMap K F b ≠ 0 := fun e => by simp [e, y0] at hb
  have := (tameCharacter_eq_one h.smooth y0).1 <| (h.tameCharacter_congr W ⟨g, hg⟩ hb).trans <|
    (tameCharacter_eq_one h.smooth b0).2 (by simpa [zero_lt_iff] using b0)
  by_contra ne
  rw [hy, ← sub_one_mul, ← (algebraMap κ F).map_one, ← map_sub, map_mul,
    valuation_constant W (sub_ne_zero.2 ne), one_mul] at this
  exact this.false

end IsCover
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Residue
