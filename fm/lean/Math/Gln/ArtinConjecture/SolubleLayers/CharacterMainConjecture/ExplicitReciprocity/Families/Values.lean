import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
open Filter Topology IsUltrametricDist
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {𝒢 ι σ : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {R : Subring ℂ_[p]}
  [IsRingOfIntegersOfClosed R] {f : Char p 𝒢 → ℂ_[p]}

namespace IwasawaFamilies

theorem norm_coe (x : R) : ‖(x : ℂ_[p])‖ ≤ 1 := IsRingOfIntegersOfClosed.le x.2

theorem norm_mul_le_of {a b : ℂ_[p]} {ε : ℝ} (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ ε) : ‖a * b‖ ≤ ε :=
  (norm_mul_le_of_le h k).trans_eq (one_mul ε)

theorem dvd_iff {a b : R} : b ∣ a ↔ ‖(a : ℂ_[p])‖ ≤ ‖(b : ℂ_[p])‖ :=
  ⟨by rintro ⟨c, rfl⟩; rw [mul_comm]; exact norm_mul_le_of (norm_coe c) le_rfl,
    fun h => ⟨⟨_, IsRingOfIntegersOfClosed.div _ a.2 _ b.2 h⟩, Subtype.ext (mul_div_cancel_of_imp' fun e => by
      rwa [e, norm_zero, norm_le_zero_iff] at h).symm⟩⟩

theorem isUnit_iff {a : R} : IsUnit a ↔ 1 ≤ ‖(a : ℂ_[p])‖ := by rw [isUnit_iff_dvd_one, dvd_iff]; simp

theorem norm_p : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem norm_eq {a b : ℂ_[p]} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  simpa [h.le] using norm_add_eq_max_of_norm_ne_norm h.ne

instance : PComplete p R := ⟨inferInstance⟩

theorem exists_ideal (s : Finset R) : ∃ J : Ideal R, IsAdicComplete J R ∧ (p : R) ∈ J ∧ (∀ x ∈ J, ‖(x : ℂ_[p])‖ < 1) ∧
    ∀ y ∈ s, ‖(y : ℂ_[p])‖ < 1 → y ∈ J := by
  classical
  have h0 : (p : R) ∈ {y ∈ insert (p : R) s | ‖y.1‖ < 1} := Finset.mem_filter.2 ⟨by simp, norm_p⟩
  obtain ⟨b, hb, h⟩ := Finset.exists_max_image _ (fun y : R => ‖y.1‖) ⟨_, h0⟩
  replace hb := (Finset.mem_filter.1 hb).2
  refine ⟨.span {b}, ArtinSoluble.Iwasawa.Adic.isAdicComplete_of_le_radical (I := .span {(p : R)}) ((Ideal.span_singleton_le_iff_mem _).2 ?_) (Submodule.fg_span_singleton _), ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (NeZero.ne (p : ℂ_[p]))) hb
    exact ⟨n, Ideal.mem_span_singleton.2 (dvd_iff.2 (by simpa using hn.le))⟩
  · simp only [Ideal.mem_span_singleton, dvd_iff]
    exact ⟨h _ h0, fun _ k => k.trans_lt hb, fun y h1 h2 => h y (Finset.mem_filter.2 ⟨by simp [h1], h2⟩)⟩

omit [IsFiniteZpModule p 𝒢] in
@[simp] theorem toC_mul (χ η : Char p 𝒢) (g) : (χ * η).toC g = χ.toC g * η.toC g := map_mul (algebraMap (PadicAlgCl p) ℂ_[p]) _ _

omit [IsFiniteZpModule p 𝒢] in
@[simp] theorem toC_one (g) : (1 : Char p 𝒢).toC g = 1 := map_one (algebraMap (PadicAlgCl p) ℂ_[p])

noncomputable def characterEvaluation (g : 𝒢) : Char p 𝒢 →* ℂ_[p] := ⟨⟨(·.toC g), toC_one g⟩, fun _ _ => toC_mul _ _ g⟩

theorem toC_zpow (χ : Char p 𝒢) (n : ℤ) (g) : (χ ^ n).toC g = χ.toC (g ^ n) := (map_zpow (characterEvaluation g) χ n).trans (map_zpow χ.toC g n).symm

theorem toC_ext {χ η : Char p 𝒢} (h : ∀ g, χ.toC g = η.toC g) : χ = η :=
  DFunLike.ext _ _ fun g => Units.ext ((algebraMap (PadicAlgCl p) ℂ_[p]).injective (h g))

theorem continuous_toC (χ : Char p 𝒢) : Continuous χ.toC :=
  (continuous_algebraMap (PadicAlgCl p) ℂ_[p]).comp (Units.continuous_val.comp χ.continuous)

theorem exists_open (χ : Char p 𝒢) {ε : ℝ} (h : 0 < ε) : ∃ U : OpenSubgroup 𝒢, ∀ g ∈ U, ‖χ.toC g - 1‖ < ε :=
  IsFiniteZpModule.exists_openSubgroup (s := {g | ‖χ.toC g - 1‖ < ε})
    ((isOpen_lt ((continuous_toC χ).sub continuous_const).norm continuous_const).mem_nhds (by simpa))

end IwasawaFamilies
open IwasawaFamilies Iwasawa

theorem Char.norm_toC (χ : Char p 𝒢) (g : 𝒢) : ‖χ.toC g‖ = 1 := by
  obtain ⟨U, h⟩ := exists_open χ one_pos
  obtain ⟨n, hn⟩ := IsFiniteZpModule.pow_mem U g
  have := IwasawaFamilies.norm_eq ((h _ hn).trans_eq norm_one.symm)
  rwa [map_pow, norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)] at this

theorem Char.norm_sub_one (χ : Char p 𝒢) (g : 𝒢) : ‖χ.toC g - 1‖ < 1 := by
  obtain ⟨U, h⟩ := exists_open χ one_pos
  obtain ⟨n, hn⟩ := IsFiniteZpModule.pow_mem U g
  let x : padicComplexIntegers₄ p := ⟨_, (χ.norm_toC g).le⟩
  obtain ⟨J, -, hp, h1, h2⟩ := exists_ideal {x ^ p ^ n - 1}
  obtain ⟨k, hk⟩ := sub_one_mem_radical_of_pow Fact.out hp (h2 _ (Finset.mem_singleton_self _) (by simpa [x] using h _ hn))
  exact lt_of_pow_lt_pow_left₀ k zero_le_one (by simpa [x] using h1 _ hk)

theorem IwasawaFamilies.exists_max (χ : Char p 𝒢) : ∃ g₀, ∀ g, ‖χ.toC g - 1‖ ≤ ‖χ.toC g₀ - 1‖ :=
  (isCompact_univ.exists_isMaxOn Set.univ_nonempty ((continuous_toC χ).sub (continuous_const (y := 1))).norm.continuousOn).imp
    fun _ h g => h.2 (Set.mem_univ g)

theorem Char.val_spec (χ : Char p 𝒢) : (∀ r : R, χ.val (algebraMap R (Iwasawa R 𝒢) r) = r) ∧
    (∀ g, χ.val (of R g) = χ.toC g) ∧ ∀ θ : Iwasawa R 𝒢, ‖χ.val θ‖ ≤ 1 := by
  let x : 𝒢 →* padicComplexIntegers₄ p := χ.toC.codRestrict (padicComplexIntegers₄ p) fun g => (χ.norm_toC g).le
  obtain ⟨g₀, h⟩ := IwasawaFamilies.exists_max χ
  obtain ⟨J, _, hp, -, h2⟩ := exists_ideal {x g₀ - 1}
  obtain ⟨F, h3, h4⟩ := exists_ringHom (Subring.inclusion (IsRingOfIntegersOfClosed.le (R := R))) J hp x fun g =>
    J.mem_of_dvd (IwasawaFamilies.dvd_iff.2 (by exact h g)) (h2 _ (Finset.mem_singleton_self _) (χ.norm_sub_one g₀))
  exact Classical.epsilon_spec (p := fun F : Iwasawa R 𝒢 →+* ℂ_[p] =>
    (∀ r : R, F (algebraMap R _ r) = r) ∧ (∀ g, F (of R g) = χ.toC g) ∧ ∀ θ, ‖F θ‖ ≤ 1)
    ⟨(padicComplexIntegers₄ p).subtype.comp F, fun r => congrArg Subtype.val (h3 r), fun g => congrArg Subtype.val (h4 g), fun θ => (F θ).2⟩

theorem Char.val_algebraMap (χ : Char p 𝒢) (r : R) : χ.val (algebraMap R (Iwasawa R 𝒢) r) = r := χ.val_spec.1 r
theorem Char.val_of (χ : Char p 𝒢) (g : 𝒢) : χ.val (Iwasawa.of R g) = χ.toC g := χ.val_spec.2.1 g

namespace IwasawaFamilies
noncomputable local instance finLevel (U : OpenSubgroup 𝒢) : Fintype (𝒢 ⧸ U.toSubgroup) := .ofFinite _

theorem riemann {χ : Char p 𝒢} {U : OpenSubgroup 𝒢} {ε : ℝ} (h : ∀ g ∈ U, ‖χ.toC g - 1‖ ≤ ε) (θ : Iwasawa R 𝒢) :
    ‖χ.val θ - ∑ d, ((proj U θ).coeff d : R) * χ.toC d.out‖ ≤ ε := by
  classical
  have h1 : ∀ x ∈ augIdeal R (U : Set 𝒢), ‖χ.val x‖ ≤ ε := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; simpa [Char.val_of] using h g hg
    | zero => simpa using h 1 (one_mem _)
    | add x y _ _ a b => rw [map_add]; exact (norm_add_le_max _ _).trans (max_le a b)
    | smul x y _ a => rw [smul_eq_mul, map_mul]; exact norm_mul_le_of (χ.val_spec.2.2 x) a
  have h2 := mem_sup_of_coeff_mem (U := U) (J := ⊥)
    (x := θ - ∑ d, (proj U θ).coeff d • of R d.out) fun d => by simp [Finsupp.single_apply]
  rw [Ideal.map_bot, bot_sup_eq] at h2
  simpa [Algebra.smul_def, Char.val_of, Char.val_algebraMap] using h1 _ h2

theorem exists_inflate (U : OpenSubgroup 𝒢) :
    ∃ e : (𝒢 ⧸ U.toSubgroup →* (PadicAlgCl p)ˣ) →* Char p 𝒢, ∀ x g, (e x).toC g = 1 ↔ x g = 1 :=
  have := QuotientGroup.discreteTopology (N := U.toSubgroup) U.isOpen
  ⟨.mk' (fun x => ⟨x.comp (QuotientGroup.mk' _), (continuous_of_discreteTopology (f := x)).comp continuous_quot_mk⟩)
    fun _ _ => rfl, fun _ _ => (map_eq_one_iff _ (algebraMap (PadicAlgCl p) ℂ_[p]).injective).trans Units.val_eq_one⟩

theorem sum_toC_eq_zero {X : Type} [Group X] [Fintype X] (e : X →* Char p 𝒢) {g x} (h : (e x).toC g ≠ 1) : ∑ x, (e x).toC g = 0 :=
  sum_hom_units_eq_zero ((characterEvaluation g).comp e) fun k => h (DFunLike.congr_fun k x)

theorem sum_orth {F X Δ : Type} [Field F] [CharZero F] [Fintype X] [Nonempty X] [Fintype Δ] (a : X → F) (b : X → Δ → F) (d : Δ)
    (h1 : ∀ x, a x * b x d = 1) (h2 : ∀ d', d' ≠ d → ∑ x, a x * b x d' = 0) :
    ∃ c : X → F, ∀ v : Δ → F, v d = ∑ x, c x * ∑ d', v d' * b x d' := by
  refine ⟨fun x => (Fintype.card X : F)⁻¹ * a x, fun v => ?_⟩
  trans ∑ d', (Fintype.card X : F)⁻¹ * (∑ x, a x * b x d') * v d'
  · rw [Fintype.sum_eq_single d fun d' h => by simp [h2 d' h]]; simp [h1]
  · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem exists_dual (F Δ : Type) [Field F] [CharZero F] [IsAlgClosed F] [CommGroup Δ] [Finite Δ] :
    Finite (Δ →* Fˣ) ∧ ∀ d : Δ, d ≠ 1 → ∃ x : Δ →* Fˣ, x d ≠ 1 :=
  ⟨inferInstance, fun _ => CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Δ F⟩

theorem inversion (U : OpenSubgroup 𝒢) (d : 𝒢 ⧸ U.toSubgroup) : ∃ (σ : Type) (_ : Fintype σ) (c : σ → ℂ_[p]) (χ : σ → Char p 𝒢),
    (∀ s, IsOfFinOrder (χ s)) ∧ ∀ θ : Iwasawa R 𝒢, ((proj U θ).coeff d).1 = ∑ s, c s * (χ s).val θ := by
  obtain ⟨fin, sep⟩ := exists_dual (PadicAlgCl p) (𝒢 ⧸ U.toSubgroup)
  have ft := @Fintype.ofFinite _ fin
  obtain ⟨e, he⟩ := exists_inflate U
  obtain ⟨c, hc⟩ := sum_orth (fun x => (e x).toC d.out⁻¹) (fun x (d : 𝒢 ⧸ U.toSubgroup) => (e x).toC d.out) d
    (fun x => by rw [← MonoidHom.map_mul, inv_mul_cancel, map_one]) fun d' ne => by
      obtain ⟨x, hx⟩ := sep _ (mt inv_mul_eq_one.1 ne.symm)
      simp only [← MonoidHom.map_mul]
      exact sum_toC_eq_zero e (x := x) (by rwa [Ne, he, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', QuotientGroup.out_eq'])
  refine ⟨_, ft, c, e, fun x => ?_, fun θ => (hc fun d => ((proj U θ).coeff d).1).trans
    (Finset.sum_congr rfl fun x _ => congrArg (c x * ·) (Eq.symm ?_))⟩
  · exact e.isOfFinOrder (isOfFinOrder_of_finite x)
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine riemann (fun g hg => ?_) θ
  rw [(he x g).2 (by rw [(QuotientGroup.eq_one_iff g).2 hg, map_one]), sub_self, norm_zero]

theorem eq_zero {θ : Iwasawa R 𝒢} (h : ∀ χ : Char p 𝒢, IsOfFinOrder χ → χ.val θ = 0) : θ = 0 := ext_coeff fun U d => by
  obtain ⟨σ, _, c, χ, h1, h2⟩ := inversion (R := R) U d
  simpa [h _ (h1 _)] using h2 θ

theorem iwasawa_le_of_isClosed {S : Subring (Char p 𝒢 → ℂ_[p])} (hS : IsClosed (S : Set (Char p 𝒢 → ℂ_[p])))
    (h1 : ∀ c ∈ R, (fun _ => c) ∈ S) (h2 : ∀ g, (fun χ : Char p 𝒢 => χ.toC g) ∈ S) : iwasawaFunctionRing₂ 𝒢 R ≤ S := by
  rintro _ ⟨θ, rfl⟩
  refine hS.mem_of_tendsto (b := atBot) (f := fun U : OpenSubgroup 𝒢 =>
    ∑ d, (fun _ => ((proj U θ).coeff d).1) * fun χ : Char p 𝒢 => χ.toC d.out)
    (tendsto_pi_nhds.2 fun χ => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε h => ?_)
    (.of_forall fun U => sum_mem fun d _ => mul_mem (h1 _ (Subtype.prop _)) (h2 _))
  obtain ⟨U, hU⟩ := exists_open χ h
  filter_upwards [eventually_le_atBot U] with V hV
  rw [mem_closedBall_iff_norm', Finset.sum_apply]
  exact riemann (fun g hg => (hU g (hV hg)).le) θ

theorem _root_.ArtinSoluble.C.Rec.iwasawaFunctionRing₂.isClosed : IsClosed (iwasawaFunctionRing₂ 𝒢 R : Set (Char p 𝒢 → ℂ_[p])) := by
  classical
  refine isClosed_of_closure_subset fun f hf => ?_
  obtain ⟨l, _, hl⟩ : ∃ l : Filter (Iwasawa R 𝒢), l.NeBot ∧ Tendsto (fun θ (χ : Char p 𝒢) => χ.val θ) l (𝓝 f) :=
    ⟨_, comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 hf), tendsto_comap⟩
  rw [tendsto_pi_nhds] at hl
  have h1 : ∀ U d, ∃ c : R, Tendsto (fun θ => (proj U θ).coeff d) l (𝓝 c) := fun U d => by
    obtain ⟨σ, _, c, χ, -, h⟩ := inversion (R := R) U d
    have := (tendsto_finset_sum .univ fun s _ => (hl (χ s)).const_mul (c s)).congr fun θ => (h θ).symm
    exact ⟨⟨_, IsRingOfIntegersOfClosed.closed.mem_of_tendsto this (.of_forall fun _ => Subtype.prop _)⟩, tendsto_subtype_rng.2 this⟩
  choose c hc using h1
  obtain ⟨θ, hθ⟩ : ∃ θ : Iwasawa R 𝒢, ∀ U d, (proj U θ).coeff d = c U d := by
    refine ⟨(⟨fun U => .ofCoeff (Finsupp.equivFunOnFinite.symm (c U)), fun U V h => ?_⟩ : subalgebra R 𝒢), fun _ _ => rfl⟩
    refine MonoidAlgebra.coeff_injective (Finsupp.ext fun d => ?_)
    have tr : ∀ y : Level R U, (transition R h y).coeff d =
        ∑ e with QuotientGroup.map U.toSubgroup V.toSubgroup (.id 𝒢) h e = d, y.coeff e := fun y => by
      change Finsupp.mapDomain _ y.coeff d = _
      simp [Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.single_apply, Finset.sum_filter]
    rw [tr]
    exact tendsto_nhds_unique (tendsto_finset_sum _ fun e _ => hc U e)
      ((hc V d).congr fun θ => by rw [← tr, transition_proj])
  refine ⟨θ, funext fun χ => eq_of_forall_dist_le fun ε h => ?_⟩
  obtain ⟨U, hU⟩ := exists_open χ h
  have h2 := riemann (R := R) fun g hg => (hU g hg).le
  refine (_root_.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm _ _).trans_le (h2 θ)) ?_)
  simp only [dist_eq_norm', hθ]
  exact le_of_tendsto' ((hl χ).sub (tendsto_finset_sum _ fun d _ => (tendsto_subtype_rng.1 (hc U d)).mul_const _)).norm h2

theorem norm_mul_sub {a b a' b' : ℂ_[p]} {ε : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b'‖ ≤ 1) (h : ‖a - a'‖ ≤ ε) (k : ‖b - b'‖ ≤ ε) :
    ‖a * b - a' * b'‖ ≤ ε := by
  rw [show a * b - a' * b' = a * (b - b') + b' * (a - a') by ring]
  exact (norm_add_le_max _ _).trans (max_le (norm_mul_le_of ha k) (norm_mul_le_of hb h))

theorem uniform {l : Filter σ} {χ : σ → Char p 𝒢} {η : Char p 𝒢} (h : ∀ g, Tendsto (fun s => (χ s).toC g) l (𝓝 (η.toC g)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in l, ∀ g, ‖(χ s).toC g - η.toC g‖ ≤ ε := by
  obtain ⟨t, ht⟩ := IsFiniteZpModule.fg (G := 𝒢)
  filter_upwards [t.eventually_all.2 fun g _ => (h g).eventually_mem (Metric.closedBall_mem_nhds _ hε)] with s hs
  refine ht.induction (fun g hg => ?_) (isClosed_le ((continuous_toC _).sub (continuous_toC _)).norm continuous_const)
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact mem_closedBall_iff_norm.1 (hs g hg)
  | one => simpa using hε.le
  | mul x y _ _ a b => rw [map_mul, map_mul]; exact norm_mul_sub (Char.norm_toC _ _).le (Char.norm_toC _ _).le a b
  | inv x _ a =>
    rw [map_inv, map_inv, inv_sub_inv ((Group.isUnit x).map _).ne_zero ((Group.isUnit x).map _).ne_zero]
    simpa [Char.norm_toC, norm_sub_rev] using a

end IwasawaFamilies

theorem Char.val_injective {θ : Iwasawa R 𝒢} (h : ∀ χ : Char p 𝒢, χ.val θ = 0) : θ = 0 := IwasawaFamilies.eq_zero fun χ _ => h χ

namespace iwasawaFunctionRing₂
theorem const_mem {c : ℂ_[p]} (h : c ∈ R) : (fun _ => c) ∈ iwasawaFunctionRing₂ 𝒢 R := ⟨_, funext fun χ => χ.val_algebraMap ⟨c, h⟩⟩
theorem toC_mem_iwasawa (g : 𝒢) : (fun χ : Char p 𝒢 => χ.toC g) ∈ iwasawaFunctionRing₂ 𝒢 R := ⟨_, funext fun χ => χ.val_of g⟩
theorem norm_le (hf : f ∈ iwasawaFunctionRing₂ 𝒢 R) (χ) : ‖f χ‖ ≤ 1 := by obtain ⟨θ, rfl⟩ := hf; exact χ.val_spec.2.2 θ

theorem apply_mem (hf : f ∈ iwasawaFunctionRing₂ 𝒢 R) {χ : Char p 𝒢} (h : ∀ g, χ.toC g ∈ R) : f χ ∈ R :=
  iwasawa_le_of_isClosed (S := R.comap (Pi.evalRingHom _ χ)) ((IsRingOfIntegersOfClosed.closed (R := R)).preimage (continuous_apply χ)) (fun _ h => h) h hf

theorem norm_sub_le (hf : f ∈ iwasawaFunctionRing₂ 𝒢 R) {χ η : Char p 𝒢} {ε : ℝ} (h : ∀ g, ‖χ.toC g - η.toC g‖ ≤ ε) : ‖f χ - f η‖ ≤ ε := by
  have h0 := (norm_nonneg _).trans (h 1)
  let S : Subring (Char p 𝒢 → ℂ_[p]) :=
    { carrier := iwasawaFunctionRing₂ 𝒢 R ∩ {f | ‖f χ - f η‖ ≤ ε}
      zero_mem' := ⟨zero_mem _, by simpa⟩
      one_mem' := ⟨one_mem _, by simpa⟩
      neg_mem' h := ⟨neg_mem h.1, (congrArg _ (neg_sub_neg _ _)).trans_le ((norm_sub_rev _ _).trans_le h.2)⟩
      add_mem' h k := ⟨add_mem h.1 k.1, (congrArg _ (add_sub_add_comm _ _ _ _)).trans_le
        ((norm_add_le_max _ _).trans (max_le h.2 k.2))⟩
      mul_mem' h k := ⟨mul_mem h.1 k.1, norm_mul_sub (norm_le h.1 _) (norm_le k.1 _) h.2 k.2⟩ }
  exact (iwasawa_le_of_isClosed (S := S) (isClosed.inter (isClosed_le (by fun_prop) continuous_const))
    (fun _ h => ⟨const_mem h, by simpa⟩) (fun g => ⟨toC_mem_iwasawa g, h g⟩) hf).2

theorem tendsto (hf : f ∈ iwasawaFunctionRing₂ 𝒢 R) {l : Filter σ} {χ : σ → Char p 𝒢} {η : Char p 𝒢}
    (h : ∀ g, Tendsto (fun s => (χ s).toC g) l (𝓝 (η.toC g))) : Tendsto (fun s => f (χ s)) l (𝓝 (f η)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ hε =>
    (uniform h hε).mono fun _ k => mem_closedBall_iff_norm.2 (norm_sub_le hf k)

theorem exists_inv (hf : f ∈ iwasawaFunctionRing₂ 𝒢 R) {χ : Char p 𝒢} (h : ‖f χ‖ = 1) : ∃ g ∈ iwasawaFunctionRing₂ 𝒢 R, f * g = 1 := by
  have h1 : ∀ χ, ‖f χ - f 1‖ < 1 := fun χ =>
    let ⟨g, hg⟩ := IwasawaFamilies.exists_max χ; (norm_sub_le hf (by simpa using hg)).trans_lt (χ.norm_sub_one g)
  have h2 : ‖f 1‖ = 1 := (IwasawaFamilies.norm_eq (by rw [h, norm_sub_rev]; exact h1 χ)).trans h
  have h3 : f 1 ≠ 0 := fun e => by simp [e] at h2
  have hc := const_mem (𝒢 := 𝒢) (IsRingOfIntegersOfClosed.div _ R.one_mem _ (apply_mem hf (χ := 1) (by simp)) (by simp [h2]))
  have h4 : ∀ χ, ‖1 - f χ * (1 / f 1)‖ < 1 := fun χ => by
    rw [mul_one_div, one_sub_div h3, norm_div, h2, div_one, norm_sub_rev]; exact h1 χ
  have h5 : HasSum (fun n => (1 - f * fun _ => 1 / f 1) ^ n) fun χ => (1 - (1 - f χ * (1 / f 1)))⁻¹ :=
    Pi.hasSum.2 fun χ => hasSum_geometric_of_norm_lt_one (h4 χ)
  refine ⟨_, mul_mem hc (isClosed.mem_of_tendsto h5 (.of_forall fun _ =>
    sum_mem fun n _ => pow_mem (sub_mem (one_mem _) (mul_mem hf hc)) n)), funext fun χ => ?_⟩
  have : f χ ≠ 0 := fun e => by simpa [e] using h4 χ
  simp [h3, this]

theorem twist_mem (hf : f ∈ iwasawaFunctionRing₂ 𝒢 R) {η : Char p 𝒢} (h : ∀ g, η.toC g ∈ R) (n : ℤ) : (fun χ => f (η * χ ^ n)) ∈ iwasawaFunctionRing₂ 𝒢 R :=
  iwasawa_le_of_isClosed (S := (iwasawaFunctionRing₂ 𝒢 R).comap (Pi.ringHom fun χ => Pi.evalRingHom _ (η * χ ^ n)))
    ((isClosed (𝒢 := 𝒢) (R := R)).preimage (continuous_pi fun χ : Char p 𝒢 => continuous_apply (A := fun _ : Char p 𝒢 => ℂ_[p]) (η * χ ^ n))) (fun _ h => const_mem h)
    (fun g => show (fun χ => (η * χ ^ n).toC g) ∈ iwasawaFunctionRing₂ 𝒢 R by
      simp only [toC_mul, toC_zpow]; exact mul_mem (const_mem (h g)) (toC_mem_iwasawa _)) hf

theorem eq_zero (hf : f ∈ iwasawaFunctionRing₂ 𝒢 R) (χ : Char p 𝒢) (h : ∀ θ : Char p 𝒢, IsOfFinOrder θ → f (χ * θ) = 0) : f = 0 := by
  obtain ⟨x, hx⟩ := twist_mem (R := padicComplexIntegers₄ p) (iwasawa_le_of_isClosed isClosed (fun _ h => const_mem (IsRingOfIntegersOfClosed.le h)) toC_mem_iwasawa hf)
    (fun g => (χ.norm_toC g).le) 1
  obtain rfl : x = 0 := IwasawaFamilies.eq_zero fun θ k => (congrFun hx θ).trans (by simpa using h θ k)
  exact funext fun η => by simpa using (congrFun hx (χ⁻¹ * η)).symm

end iwasawaFunctionRing₂
end ArtinSoluble.C.Rec
