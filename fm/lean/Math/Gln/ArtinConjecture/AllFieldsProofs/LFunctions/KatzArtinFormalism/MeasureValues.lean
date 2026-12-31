import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.TwistGroupDeterminant
open ArtinAllFieldsProofs.Z

variable {p : ℕ} [Fact p.Prime]

local instance instDecidableEqPadicComplex : DecidableEq ℂ_[p] := Classical.decEq _

theorem r_tendsto : Tendsto (fun n : ℕ => (p : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
  refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)


theorem r_anti {N n : ℕ} (h : N ≤ n) : (p : ℝ)⁻¹ ^ n ≤ (p : ℝ)⁻¹ ^ N :=
  pow_le_pow_of_le_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)).le h

theorem eq_of_near {a b : ℂ_[p]} (h : ∀ n : ℕ, ‖a - b‖ ≤ (p : ℝ)⁻¹ ^ n) : a = b :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (r_tendsto (p := p)) h))

theorem add_le {a b : ℂ_[p]} {C : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) : ‖a + b‖ ≤ C :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem sub_le_via {a b c : ℂ_[p]} {C : ℝ} (h : ‖a - b‖ ≤ C) (h' : ‖b - c‖ ≤ C) : ‖a - c‖ ≤ C := by
  rw [← sub_add_sub_cancel a b c]; exact add_le h h'

def ball : Subring ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' ha hb := add_le ha hb
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem witt_le_one (a : ArtinSoluble.Z.K.Witt p) : ‖(a : ℂ_[p])‖ ≤ 1 := by
  have hcl : IsClosed ((ball (p := p)) : Set ℂ_[p]) := isClosed_le continuous_norm continuous_const
  refine (show ArtinSoluble.Z.K.Witt p ≤ ball (p := p) from ?_) a.2
  refine Subring.topologicalClosure_minimal _ (Subring.closure_le.2 ?_) hcl
  rintro z ⟨n, hn, hz⟩
  have h0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  have h1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_one]
  exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) h0).1 h1).le

variable {G : Type} [CommGroup G] [TopologicalSpace G] {χ : G →* ℂ_[p]ˣ}

def IsCloseToOneOn (χ : G →* ℂ_[p]ˣ) (n : ℕ) (U : OpenSubgroup G) : Prop :=
  ∀ g ∈ U, ‖(χ g : ℂ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ ^ n

theorem IsCloseToOneOn.mono {n : ℕ} {U V : OpenSubgroup G} (h : V ≤ U) (hU : IsCloseToOneOn χ n U) : IsCloseToOneOn χ n V :=
  fun g hg => hU g (h hg)

theorem norm_chi [CompactSpace G] (hχ : Cont χ) (g : G) : ‖(χ g : ℂ_[p])‖ = 1 := by
  obtain ⟨C, hC⟩ := (isCompact_range (Continuous.norm (show Continuous fun g => (χ g : ℂ_[p]) from hχ))).bddAbove
  have le_one : ∀ g, ‖(χ g : ℂ_[p])‖ ≤ 1 := fun g => by
    by_contra h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (not_le.1 h)
    have := hC ⟨g ^ k, rfl⟩
    simp only [map_pow, Units.val_pow_eq_pow_val, norm_pow] at this
    linarith
  refine le_antisymm (le_one g) ?_
  have h : ‖(χ g : ℂ_[p])‖ * ‖(χ g⁻¹ : ℂ_[p])‖ = 1 := by
    rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, norm_one]
  calc (1 : ℝ) = _ := h.symm
    _ ≤ ‖(χ g : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (le_one _) (norm_nonneg _)
    _ = _ := mul_one _

theorem exists_nr [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (hχ : Cont χ) (n : ℕ) :
    ∃ U, IsCloseToOneOn χ n U := by
  have hp : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := by
    have := (Fact.out : p.Prime).pos
    positivity
  have ho : IsOpen {g : G | ‖(χ g : ℂ_[p]) - 1‖ < (p : ℝ)⁻¹ ^ n} :=
    isOpen_lt ((Continuous.sub (show Continuous fun g => (χ g : ℂ_[p]) from hχ) continuous_const).norm) continuous_const
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho (by simpa using hp)
  exact ⟨U.toOpenSubgroup, fun g hg => le_of_lt (hU hg)⟩

theorem chi_close [CompactSpace G] (hχ : Cont χ) {n : ℕ} {U : OpenSubgroup G} (hU : IsCloseToOneOn χ n U) {x y : G}
    (h : (x : G ⧸ U.toSubgroup) = y) : ‖(χ x : ℂ_[p]) - χ y‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have hy : y = x * (x⁻¹ * y) := by group
  rw [hy, map_mul, Units.val_mul, ← mul_one_sub, norm_mul, norm_chi hχ, one_mul, norm_sub_rev]
  exact hU _ (QuotientGroup.eq.1 h)

def rs (χ : G →* ℂ_[p]ˣ) (U : OpenSubgroup G) (x : ArtinSoluble.Iwasawa.Level (ArtinSoluble.Z.K.Witt p) U) : ℂ_[p] :=
  x.coeff.sum (fun g a => (a : ℂ_[p]) * (χ g.out : ℂ_[p]))

theorem characterRiemannSum_add (U : OpenSubgroup G) (x y) : rs χ U (x + y) = rs χ U x + rs χ U y := by
  simp only [rs, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by simp [add_mul])

theorem characterRiemannSum_single (U : OpenSubgroup G) (g : G ⧸ U.toSubgroup) (a) :
    rs χ U (MonoidAlgebra.single g a) = (a : ℂ_[p]) * χ g.out := by
  simp only [rs, MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

theorem characterRiemannSum_zero (U : OpenSubgroup G) : rs χ U 0 = 0 := by simp [rs]

theorem term_le [CompactSpace G] (hχ : Cont χ) (a : ArtinSoluble.Z.K.Witt p) (g : G) : ‖(a : ℂ_[p]) * χ g‖ ≤ 1 := by
  rw [norm_mul, norm_chi hχ, mul_one]; exact witt_le_one a

theorem norm_characterRiemannSum_le_one [CompactSpace G] (hχ : Cont χ) (U : OpenSubgroup G) (x) : ‖rs χ U x‖ ≤ 1 := by
  induction x using ArtinSoluble.Iwasawa.Level.induction with
  | single g a => rw [characterRiemannSum_single]; exact term_le hχ _ _
  | add x y hx hy => rw [characterRiemannSum_add]; exact add_le hx hy

theorem out_mk (U : OpenSubgroup G) (g : G) : (((g : G ⧸ U.toSubgroup).out : G) : G ⧸ U.toSubgroup) = g :=
  QuotientGroup.out_eq' _

theorem norm_rs_sub_transition_le [CompactSpace G] (hχ : Cont χ) {n : ℕ} {U V : OpenSubgroup G} (h : U ≤ V) (hV : IsCloseToOneOn χ n V) (x) :
    ‖rs χ U x - rs χ V (ArtinSoluble.Iwasawa.transition _ h x)‖ ≤ (p : ℝ)⁻¹ ^ n := by
  induction x using ArtinSoluble.Iwasawa.Level.induction with
  | single g a =>
    rw [ArtinSoluble.Iwasawa.transition_single, characterRiemannSum_single, characterRiemannSum_single, ← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (witt_le_one a)).trans (chi_close hχ hV ?_)
    rw [out_mk V g]
    exact QuotientGroup.eq.2 (h (QuotientGroup.eq.1 (out_mk U g)))
  | add x y hx hy =>
    rw [map_add, characterRiemannSum_add, characterRiemannSum_add, add_sub_add_comm]; exact add_le hx hy

theorem norm_characterRiemannSum_mul_sub_le [CompactSpace G] (hχ : Cont χ) {n : ℕ} {U : OpenSubgroup G} (hU : IsCloseToOneOn χ n U) (x y) :
    ‖rs χ U (x * y) - rs χ U x * rs χ U y‖ ≤ (p : ℝ)⁻¹ ^ n := by
  induction x using ArtinSoluble.Iwasawa.Level.induction with
  | single g a =>
    induction y using ArtinSoluble.Iwasawa.Level.induction with
    | single h b =>
      rw [MonoidAlgebra.single_mul_single, characterRiemannSum_single, characterRiemannSum_single, characterRiemannSum_single, Subring.coe_mul, mul_mul_mul_comm _ _ (b : ℂ_[p]),
        ← Units.val_mul, ← map_mul, ← mul_sub, norm_mul, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (witt_le_one a) (norm_nonneg _) (witt_le_one b))).trans
        (chi_close hχ hU ?_)
      simp only [QuotientGroup.mk_mul, QuotientGroup.out_eq']
    | add x y hx hy =>
      rw [mul_add, characterRiemannSum_add, characterRiemannSum_add, mul_add, add_sub_add_comm]; exact add_le hx hy
  | add x z hx hz =>
    rw [add_mul, characterRiemannSum_add, characterRiemannSum_add, add_mul, add_sub_add_comm]; exact add_le hx hz

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [TotallyDisconnectedSpace G] in
theorem norm_rs_proj_sub_le (hχ : Cont χ) {n : ℕ} {U V : OpenSubgroup G} (hU : IsCloseToOneOn χ n U) (hV : IsCloseToOneOn χ n V)
    (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) :
    ‖rs χ U (ArtinSoluble.Iwasawa.proj U θ) - rs χ V (ArtinSoluble.Iwasawa.proj V θ)‖ ≤ (p : ℝ)⁻¹ ^ n := by
  refine sub_le_via (b := rs χ (U ⊓ V) (ArtinSoluble.Iwasawa.proj (U ⊓ V) θ)) ?_ ?_
  · rw [norm_sub_rev, ← ArtinSoluble.Iwasawa.transition_proj (inf_le_left : U ⊓ V ≤ U)]
    exact norm_rs_sub_transition_le hχ _ hU _
  · rw [← ArtinSoluble.Iwasawa.transition_proj (inf_le_right : U ⊓ V ≤ V)]
    exact norm_rs_sub_transition_le hχ _ hV _

theorem exists_hasVal (hχ : Cont χ) (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : ∃ v, HasVal θ χ v := by
  choose U hU using exists_nr hχ
  let f : ℕ → ℂ_[p] := fun n => rs χ (U n) (ArtinSoluble.Iwasawa.proj (U n) θ)
  have hc : ∀ n m N : ℕ, N ≤ n → N ≤ m → dist (f n) (f m) ≤ (p : ℝ)⁻¹ ^ N := fun n m N hn hm => by
    rw [dist_eq_norm]
    exact norm_rs_proj_sub_le hχ (fun g hg => (hU n g hg).trans (r_anti hn)) (fun g hg => (hU m g hg).trans (r_anti hm)) θ
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 _ hc r_tendsto)
  refine ⟨v, fun n W hW => ?_⟩
  refine le_of_tendsto (hv.const_sub (rs χ W (ArtinSoluble.Iwasawa.proj W θ))).norm (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
  exact norm_rs_proj_sub_le hχ hW (fun g hg => (hU m g hg).trans (r_anti hm)) θ

theorem hasVal_val (hχ : Cont χ) (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : HasVal θ χ (val θ χ) :=
  Classical.epsilon_spec (exists_hasVal hχ θ)

theorem val_near (hχ : Cont χ) {n : ℕ} {U : OpenSubgroup G} (hU : IsCloseToOneOn χ n U) (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) :
    ‖rs χ U (ArtinSoluble.Iwasawa.proj U θ) - val θ χ‖ ≤ (p : ℝ)⁻¹ ^ n :=
  hasVal_val hχ θ n U hU

theorem val_le (hχ : Cont χ) (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : ‖val θ χ‖ ≤ 1 := by
  obtain ⟨U, hU⟩ := exists_nr hχ 0
  have h := val_near hχ hU θ
  rw [pow_zero, norm_sub_rev] at h
  rw [← sub_add_cancel (val θ χ) (rs χ U (ArtinSoluble.Iwasawa.proj U θ))]
  exact add_le h (norm_characterRiemannSum_le_one hχ _ _)

def valHom (hχ : Cont χ) : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G →+* ℂ_[p] where
  toFun θ := val θ χ
  map_one' := eq_of_near fun n => by
    obtain ⟨U, hU⟩ := exists_nr hχ n
    refine sub_le_via (b := rs χ U (ArtinSoluble.Iwasawa.proj U 1)) ((norm_sub_rev _ _).trans_le (val_near hχ hU 1)) ?_
    rw [map_one, MonoidAlgebra.one_def, characterRiemannSum_single, Subring.coe_one, one_mul]
    exact hU _ ((QuotientGroup.eq_one_iff _).1 (QuotientGroup.out_eq' _))
  map_zero' := eq_of_near fun n => by
    obtain ⟨U, hU⟩ := exists_nr hχ n
    have h := val_near hχ hU 0
    rw [map_zero, characterRiemannSum_zero, norm_sub_rev] at h
    exact h
  map_add' θ θ' := eq_of_near fun n => by
    obtain ⟨U, hU⟩ := exists_nr hχ n
    refine sub_le_via (b := rs χ U (ArtinSoluble.Iwasawa.proj U (θ + θ'))) ((norm_sub_rev _ _).trans_le (val_near hχ hU _)) ?_
    rw [map_add, characterRiemannSum_add, add_sub_add_comm]
    exact add_le (val_near hχ hU θ) (val_near hχ hU θ')
  map_mul' θ θ' := eq_of_near fun n => by
    obtain ⟨U, hU⟩ := exists_nr hχ n
    refine sub_le_via (b := rs χ U (ArtinSoluble.Iwasawa.proj U (θ * θ'))) ((norm_sub_rev _ _).trans_le (val_near hχ hU _)) ?_
    rw [map_mul]
    refine sub_le_via (norm_characterRiemannSum_mul_sub_le hχ hU _ _) ?_
    refine sub_le_via (b := rs χ U (ArtinSoluble.Iwasawa.proj U θ) * val θ' χ) ?_ ?_
    · rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_characterRiemannSum_le_one hχ _ _)).trans (val_near hχ hU θ')
    · rw [← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (val_le hχ θ')).trans (val_near hχ hU θ)

theorem valHom_apply (hχ : Cont χ) (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : valHom hχ θ = val θ χ := rfl

end ArtinAllFieldsLemmas.TwistGroupDeterminant
