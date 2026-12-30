import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.DemushkinPresentation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Padic
noncomputable section
namespace ArtinSoluble.L.Blk.BlockBundleRank.EulerCharacteristicDuality
open Filter Topology Matrix Module
open Polynomial (X aeval)
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C G n : Type} [NormedField C] [Group G] [TopologicalSpace G]

def Ok (x : C) : Prop := ‖x‖ ≤ 1 ∧ ∃ f : Polynomial ℤ, f.Monic ∧ ‖aeval x f‖ < 1

theorem ok_of_norm_lt_one {x : C} (h : ‖x‖ < 1) : Ok x := ⟨h.le, X, Polynomial.monic_X, by simpa⟩

def mat (χ : G →ₜ* C) : G →ₜ* Matrix Unit Unit C :=
  ⟨⟨⟨fun g => of fun _ _ => χ g, by ext; simp⟩, fun _ _ => by ext; simp [mul_apply]⟩, continuous_matrix fun _ _ => χ.continuous⟩
@[simp] theorem mat_apply (χ : G →ₜ* C) (g i j) : mat χ g i j = χ g := rfl

theorem mem_mat {χ : G →ₜ* C} {z : G → Unit → C} : z ∈ cocycles (mat χ) ↔ Continuous (z · ()) ∧ ∀ a b, z (a * b) () = z a () + χ a * z b () :=
  and_congr (continuous_pi_iff.trans Unique.forall_iff) (by simp [funext_iff, Unique.forall_iff, mulVec, dotProduct])

variable [IsUltrametricDist C]

theorem norm_of_near {x : C} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using h.ne)

def principalUnitPreimage (χ : G →ₜ* C) : OpenSubgroup G := ⟨.ofDiv {g | ‖χ g - 1‖ < 1} ⟨1, by simp⟩ fun a x b y => by
  rw [Set.mem_setOf_eq, ← mul_one ‖_‖]; conv_lhs => rw [← norm_of_near y, ← norm_mul, sub_one_mul, ← map_mul, inv_mul_cancel_right, ← sub_add_sub_cancel _ 1]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt x ((norm_sub_rev _ _).trans_lt y)), isOpen_lt (by fun_prop) continuous_const⟩

theorem ok_character_of_finite_quotient (χ : G →ₜ* C) [Finite (G ⧸ (principalUnitPreimage χ).toSubgroup)] (g : G) : Ok (χ g) := by
  obtain ⟨m, m0, -, h : ‖χ _ - 1‖ < 1⟩ := (principalUnitPreimage χ).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite g
  exact ⟨(pow_le_one_iff_of_nonneg (norm_nonneg _) m0.ne').1 (by simpa using (norm_of_near h).le), _, Polynomial.monic_X_pow_sub_C 1 m0.ne', by simpa using h⟩

variable [NormedAlgebra (PadicAlgCl p) C]

variable (p C) in
def zp : ℤ_[p] →+* C := (algebraMap (PadicAlgCl p) C).comp ((algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom)
omit [IsUltrametricDist C] in
theorem norm_padicIntMap (a : ℤ_[p]) : ‖zp p C a‖ = ‖a‖ := (norm_algebraMap' _ _).trans (norm_algebraMap' (PadicAlgCl p) a.1)
omit [IsUltrametricDist C] in
theorem continuous_padicIntMap : Continuous (zp p C) := (AddMonoidHomClass.isometry_of_norm _ norm_padicIntMap).continuous

variable (K C) in
def cyclotomicCharacterHom₂ : K.fixingSubgroup →ₜ* C := ⟨(zp p C).toMonoidHom.comp ((Units.coeHom _).comp (((cyclotomicCharacter (PadicAlgCl p) p).comp
  (MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p))).comp K.fixingSubgroup.subtype)),
  continuous_padicIntMap.comp (Units.continuous_val.comp ((cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val))⟩

variable [CompleteSpace C]

variable (p) in
include p in
theorem exists_subring {S : Set C} (c : IsCompact S) (h : ∀ x ∈ S, Ok x) : ∃ Λ : Subring C, IsCompact (Λ : Set C) ∧ S ⊆ Λ ∧ ∀ a : Λ, ‖a.1‖ ≤ 1 := by
  obtain ⟨O, hO⟩ : ∃ O : Subring C, ∀ x, x ∈ O ↔ ‖x‖ ≤ 1 := ⟨(NormedField.valuation (K := C)).integer, fun _ => .rfl⟩
  obtain ⟨S, rfl⟩ := Set.subset_range_iff_exists_image_eq (f := O.subtype) (s := S) |>.1 fun x hx => ⟨⟨x, (hO x).2 (h x hx).1⟩, rfl⟩
  refine ⟨((Algebra.adjoin ℤ S).toSubring.map O.subtype).topologicalClosure,
    (TotallyBounded.image (s := (Algebra.adjoin ℤ S : Set O)) (Metric.totallyBounded_of_finite_discretization fun δ d => ?_) uniformContinuous_subtype_val).closure.isCompact_of_isClosed isClosed_closure,
    (Set.image_mono (Algebra.subset_adjoin (R := ℤ))).trans subset_closure,
    fun a => closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact (hO _).1 x.2) (isClosed_le continuous_norm continuous_const) a.2⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal O, ∀ x, x ∈ I ↔ ‖x.1‖ < δ := ⟨⟨⟨⟨{y | ‖y.1‖ < δ}, fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)⟩, by simpa⟩,
    fun a y h => (norm_mul_le_of_le ((hO _).1 a.2) le_rfl).trans_lt ((one_mul _).trans_lt h)⟩, fun _ => .rfl⟩
  obtain ⟨A, _, π, fin, e⟩ : ∃ (A : Type) (_ : CommRing A) (π : O →+* A), (π '' S).Finite ∧ ∀ x, π x = 0 ↔ ‖x.1‖ < δ := by
    have : DiscreteTopology (O ⧸ I) := QuotientAddGroup.discreteTopology (N := I.toAddSubgroup) ((congrArg IsOpen (Set.ext hI)).mpr (isOpen_lt continuous_subtype_val.norm (continuous_const (y := δ))))
    exact ⟨O ⧸ I, inferInstance, Ideal.Quotient.mk I, ((Subtype.isCompact_iff.2 c).image (show Continuous (Ideal.Quotient.mk I) from continuous_quot_mk)).finite_of_discrete,
      fun x => Ideal.Quotient.eq_zero_iff_mem.trans (hI x)⟩
  have nil (x : O) (h : ‖x.1‖ < 1) : ∃ m : ℕ, π x ^ m = 0 := (exists_pow_lt_of_lt_one d h).imp fun m h => by rw [← map_pow, e]; simpa
  have := Algebra.finite_adjoin_of_finite_of_isIntegral (R := ℤ) fin (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨f, mf, l⟩ := (h _ ⟨x, hx, rfl⟩).2
    obtain ⟨m, hm⟩ := nil (aeval x f) ((congrArg norm (Polynomial.aeval_algHom_apply O.subtype.toIntAlgHom x f)).ge.trans_lt l)
    exact ⟨_, mf.pow m, (map_pow (aeval (π x)) f m).trans ((congrArg (· ^ m) (Polynomial.aeval_algHom_apply π.toIntAlgHom x f)).trans hm)⟩)
  obtain ⟨m, hm⟩ := nil p (by rw [Subring.coe_natCast, ← map_natCast (zp p C), norm_padicIntMap, PadicInt.norm_lt_one_iff_dvd])
  rw [map_natCast] at hm
  have := Module.finite_of_fg_torsion (Algebra.adjoin ℤ (π '' S)) fun x => ⟨⟨p ^ m, by simp [hp.out.ne_zero]⟩, Subtype.ext (by simp [hm])⟩
  exact ⟨Algebra.adjoin ℤ (π '' S), .ofFinite _, fun x => ⟨π x, (π.toIntAlgHom.map_adjoin S).le ⟨x, x.2, rfl⟩⟩, fun x y h =>
    (dist_eq_norm _ _).trans_lt ((e (x.1 - y.1)).1 (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h))⟩

theorem exists_gal (χ : Kˣ →ₜ* Cˣ) (u : ∃ u : Kˣ, ‖(u : K)‖ ≠ 1 ∧ ‖(χ u : C) - 1‖ < 1) :
    ∃ φ : K.fixingSubgroup →ₜ* C, ∀ a s, artin K a = QuotientGroup.mk s → φ s = χ a := by
  let f : Kˣ →ₜ* C := .comp ⟨Units.coeHom C, Units.continuous_val⟩ χ
  obtain ⟨u, l, hu⟩ : ∃ u : Kˣ, 1 < ‖(u : K)‖ ∧ u ∈ (principalUnitPreimage f).toSubgroup := u.elim fun u h => h.1.lt_or_gt.elim
    (fun l => ⟨u⁻¹, by rwa [Units.val_inv_eq_inv_val, norm_inv, one_lt_inv₀ u.norm_pos], (principalUnitPreimage f).inv_mem h.2⟩) fun l => ⟨u, l, h.2⟩
  obtain ⟨A, c, hA⟩ : ∃ A : Set Kˣ, IsCompact A ∧ ∀ a, ∃ k : ℤ, a / u ^ k ∈ A := by
    have := FiniteDimensional.proper ℚ_[p] K
    refine ⟨_, Units.isEmbedding_val₀.isInducing.isCompact_preimage' ((isCompact_closedBall (0 : K) ‖(u : K)‖).diff (Metric.isOpen_ball (x := 0) (ε := 1)))
      fun a h => ⟨.mk0 a (by rintro rfl; simp at h), rfl⟩, fun a => (exists_mem_Ico_zpow a.norm_pos l).imp fun k h => ?_⟩
    have pos := zpow_pos u.norm_pos k
    rw [Set.mem_preimage, Set.mem_diff, mem_closedBall_zero_iff, mem_ball_zero_iff, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow,
      div_le_iff₀' pos, div_lt_one pos, ← zpow_add_one₀ u.norm_pos.ne']
    exact ⟨h.2.le, h.1.not_gt⟩
  have : Finite (Kˣ ⧸ (principalUnitPreimage f).toSubgroup) := .of_finite_univ ((c.image QuotientGroup.continuous_mk).finite_of_discrete.subset
    (QuotientGroup.mk_surjective.forall.2 fun a _ => (hA a).elim fun k h => ⟨_, h, QuotientGroup.eq.2 (by simpa using zpow_mem hu k)⟩))
  obtain ⟨Λ, c, le, -⟩ := exists_subring p (((c.insert u).insert u⁻¹).image f.continuous) (by rintro _ ⟨a, -, rfl⟩; exact ok_character_of_finite_quotient f a)
  have m (a : Kˣ) : (χ a : C) ∈ Λ := (hA a).elim fun k h => by
    have : χ u ∈ Λ.units := ⟨le ⟨u, by simp, rfl⟩, le ⟨u⁻¹, by simp, congrArg Units.val (map_inv χ u)⟩⟩
    rw [← div_mul_cancel a (u ^ k), map_mul, map_zpow]; exact Λ.mul_mem (le ⟨_, .inr (.inr h), rfl⟩) (zpow_mem this k).1
  have : CompactSpace Λ.units := isCompact_iff_compactSpace.1 (Submonoid.units_isCompact c)
  have : TotallyDisconnectedSpace Cˣ := Units.isEmbedding_val₀.isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨φ, h⟩ := onUnits_surjective (K := K) (G := Λ.units)
    ⟨χ.toMonoidHom.codRestrict Λ.units fun a => ⟨m a, by have := m a⁻¹; rwa [map_inv] at this⟩, χ.continuous.subtype_mk _⟩
  exact ⟨.comp ⟨(Units.coeHom C).comp Λ.units.subtype, Units.continuous_val.comp continuous_subtype_val⟩ φ,
    fun a s e => congrArg (·.1.1) ((onUnits_eq φ e).symm.trans (DFunLike.congr_fun h a))⟩

local instance instCompactSpaceSubtypeAlgEquivPadicPadicAlgClMemSubgroupFixingSubgroup_artinConjecture : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact

theorem finrank_cocycles [Fintype n] [DecidableEq n] [Nonempty n] (r : K.fixingSubgroup →ₜ* Matrix n n C) (ok : ∀ g i j, Ok (r g i j))
    (j : n → K.fixingSubgroup × n) :
    ((∀ g i l, r g i l = if i = l then cyclotomicCharacterHom₂ K C g else 0) → finrank C (cocycles r) = Nat.card n * (finrank ℚ_[p] K + 1) + Nat.card n) ∧
    ((of fun l i => r (j l).1 i (j l).2 - if i = (j l).2 then cyclotomicCharacterHom₂ K C (j l).1 else 0).det ≠ 0 → finrank C (cocycles r) = Nat.card n * (finrank ℚ_[p] K + 1)) := by
  obtain ⟨Λ, c, sub, le⟩ := exists_subring p ((isCompact_range (continuous_padicIntMap (p := p))).union
    (isCompact_iUnion fun i : n × n => isCompact_range ((map_continuous r).matrix_elem i.1 i.2))) (by
      rintro _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, g, rfl⟩)
      exacts [⟨(norm_padicIntMap a).trans_le a.2, _, Polynomial.monic_X_sub_C (a.zmodRepr : ℤ), by
        simpa using (norm_padicIntMap (C := C) _).trans_lt (PadicInt.mem_nonunits.1 a.sub_zmodRepr_mem)⟩, ok g _ _])
  have : CompactSpace Λ := isCompact_iff_compactSpace.1 c
  let ι : ℤ_[p] →+* Λ := (zp p C).codRestrict Λ fun a => sub (.inl ⟨a, rfl⟩)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : K.fixingSubgroup → n → n → Λ, ∀ g i j, ρ g i j = r g i j :=
    ⟨fun g i j => ⟨r g i j, sub (.inr ⟨_, ⟨(i, j), rfl⟩, g, rfl⟩)⟩, fun _ _ _ => rfl⟩
  let ε (g : K.fixingSubgroup) : ℤ_[p] := cyclotomicCharacter (PadicAlgCl p) p g.1.toRingEquiv
  let τ (j : K.fixingSubgroup × n) (i : n) : Λ := ρ j.1 i j.2 - if i = j.2 then ι (ε j.1) else 0
  have hτ (j i) : (τ j i : C) = r j.1 i j.2 - if i = j.2 then cyclotomicCharacterHom₂ K C j.1 else 0 := congrArg₂ (· - ·) (hρ _ _ _) (apply_ite _ _ _ _)
  refine (finrank_eq (ρ := ρ) (τ := τ) (N := Nat.card n * (finrank ℚ_[p] K + 1)) le (fun δ d M _ _ _ k => ?_) j (cocycles r) fun z =>
    and_congr_right' (by simp [funext_iff, hρ, mulVec, dotProduct])).imp (fun h e => h (by ext; simp [hτ, e]))
    fun h e => h fun z => e (by simp only [← hτ]; exact (Λ.subtype.map_det _).symm.trans (congrArg Λ.subtype z))
  let _ := Module.compHom M ι
  have one (i j : n) : ρ 1 i j = if i = j then 1 else 0 := Subtype.ext (by split_ifs with h <;> simp [hρ, h])
  have mul (a b i j) : ρ (a * b) i j = ∑ l, ρ a i l * ρ b l j := Subtype.ext (by simp [hρ, mul_apply])
  let α : LocEuler.Act K.fixingSubgroup (n → M) := ⟨fun g => .mk' (fun v i => ∑ j, ρ g i j • v j) fun _ _ => by ext; simp [Finset.sum_add_distrib],
    by simp [one], fun a b v => by ext; simp only [AddMonoidHom.mk'_apply, mul, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm⟩
  have t : IsTorsionKilledByPow p (n → M) := (exists_pow_lt_of_lt_one d ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).imp fun m h v => by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]; exact funext fun i => k (ι _) ((norm_padicIntMap _).trans_lt (by rwa [norm_pow])) _
  have := LocEuler.card_Z_padic K.fixingSubgroup_isOpen (τ := α) ⟨inferInstance, t, (eventually_all.2 fun i : n × n =>
    Metric.continuous_iff'.1 ((map_continuous r).matrix_elem i.1 i.2) 1 δ d).mono fun g h v => Eq.trans (funext fun i => Finset.sum_congr rfl fun j _ => by
      rw [← sub_eq_zero, ← sub_smul]; exact k _ (by simpa only [AddSubgroupClass.coe_sub, hρ, dist_eq_norm] using h (i, j)) _) (α.one v)⟩
  have e (g) (v : n → M) : α g v - pmul (ε g) v = fun i => ∑ l, τ (g, l) i • v l := by
    rw [pmul_eq_smul t]; ext i; simp only [τ, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Fintype.sum_ite_eq]; rfl
  rw [Nat.card_fun, ← pow_mul, ← IntermediateField.finrank_eq_fixingSubgroup_index] at this
  refine Eq.trans (Nat.card_congr ((Equiv.curry _ _ _).subtypeEquiv fun h => ?_)) (this.trans (congrArg (_ * AddSubgroup.index ·) ?_))
  · refine ⟨fun c => ⟨fun a b => funext (c.1 a b), (eventually_all.2 fun i => (c.2 i).eventually_eq 1).mono fun g e =>
      funext fun i => (e i).trans (by simpa [one] using c.1 1 1 i)⟩, fun c => ⟨fun a b => congrFun (c.1 a b), fun i => (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_⟩⟩
    rw [← map_mul_left_nhds_one, eventually_map]
    exact c.2.mono fun a e => by have := c.1 g a; rw [e, map_zero, add_zero] at this; exact congrFun this i
  apply le_antisymm <;> refine (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun a => ?_)
  · exact (congrArg (· ∈ rel M τ) (e a.1 a.2)).mpr (sum_mem_rel _ _)
  · exact AddSubgroup.subset_closure ⟨(a.1.1, Pi.single a.1.2 a.2), (e _ _).trans (by simp [Pi.single_apply])⟩

open Classical in
theorem finrank_char (χ : K.fixingSubgroup →ₜ* C) : finrank C (cocycles (mat χ)) = finrank ℚ_[p] K + 1 + if χ = cyclotomicCharacterHom₂ K C then 1 else 0 := by
  have h (g : K.fixingSubgroup) := finrank_cocycles (mat χ) (fun g _ _ => ok_character_of_finite_quotient χ g) fun _ => (g, ())
  split_ifs with e
  · simpa using (h 1).1 (by simp [e])
  · obtain ⟨g, e⟩ := DFunLike.ne_iff.1 e
    simpa using (h g).2 (by simpa [sub_eq_zero])

theorem finite_cocycles (χ : K.fixingSubgroup →ₜ* C) : FiniteDimensional C (cocycles (mat χ)) := by
  apply FiniteDimensional.of_finrank_pos; rw [finrank_char]; omega

set_option linter.unusedSectionVars false in
theorem duality {χ ψ : K.fixingSubgroup →ₜ* C} (e : ∀ g, cyclotomicCharacterHom₂ K C g = χ g * ψ g) {y} (hy : y ∈ cocycles (mat ψ))
    (H : ∀ z ∈ cocycles (mat χ), ∃ w : K.fixingSubgroup → C, Continuous w ∧ ∀ a b, w a + cyclotomicCharacterHom₂ K C a * w b - w (a * b) = y a () * χ a * z b ())
    (a b) : y a () * (ψ b - 1) = y b () * (ψ a - 1) := by
  obtain ⟨cy, hy⟩ := mem_mat.1 hy
  obtain ⟨t, t0, ht⟩ : ∃ t ≠ (0 : C), ∀ g, ‖t * y g ()‖ < 1 := by
    obtain ⟨M, M0, hM⟩ := (isCompact_range cy).isBounded.exists_pos_norm_le
    obtain ⟨t, t0, ht⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (one_div_pos.2 M0)
    exact ⟨algebraMap _ C t, by simpa using t0, fun g => (norm_mul_le_of_le (norm_algebraMap' C t).le (hM _ ⟨g, rfl⟩)).trans_lt ((lt_div_iff₀ M0).1 ht)⟩
  obtain ⟨r, hr⟩ : ∃ r : K.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) C, ∀ g, r g = !![cyclotomicCharacterHom₂ K C g, t * y g () * χ g; 0, χ g] :=
    ⟨⟨⟨⟨fun g => !![cyclotomicCharacterHom₂ K C g, t * y g () * χ g; 0, χ g], by simp [one_fin_two, show y 1 () = 0 by simpa using hy 1 1]⟩,
      fun a b => by simp [hy, e a]; ring⟩, continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop⟩, fun _ => rfl⟩
  by_contra ne
  have χ0 (g) : χ g ≠ 0 := ((Group.isUnit g).map χ).ne_zero
  have dim := (finrank_cocycles r (fun g i j => by
    rw [hr]; fin_cases i <;> fin_cases j
    exacts [ok_character_of_finite_quotient (cyclotomicCharacterHom₂ K C) g, ok_of_norm_lt_one ((norm_mul_le_of_le le_rfl (ok_character_of_finite_quotient χ g).1).trans_lt ((mul_one _).trans_lt (ht g))), ok_of_norm_lt_one (by simp), ok_character_of_finite_quotient χ g])
    ![(a, 1), (b, 1)]).2 fun h => ne (mul_left_cancel₀ (mul_ne_zero t0 (mul_ne_zero (χ0 a) (χ0 b))) (by simp [det_fin_two, hr, e] at h; linear_combination -h))
  rw [Nat.card_fin] at dim
  have : FiniteDimensional C (cocycles r) := .of_finrank_pos (by omega)
  obtain ⟨f, hf⟩ : ∃ f : cocycles r →ₗ[C] cocycles (mat χ), ∀ z, (f z).1 = fun g _ => z.1 g 1 := ⟨⟨⟨fun z => ⟨fun g _ => z.1 g 1, mem_mat.2 ⟨continuous_pi_iff.1 z.2.1 1, fun a b => by
    simp only [z.2.2, Pi.add_apply, mulVec, dotProduct]; simp [hr]⟩⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  have h1 : finrank C (cocycles (mat (cyclotomicCharacterHom₂ K C))) ≤ finrank C f.ker := by
    obtain ⟨i, hi⟩ : ∃ i : (K.fixingSubgroup → Unit → C) →ₗ[C] K.fixingSubgroup → Fin 2 → C, ∀ z, i z = fun g => ![z g (), 0] :=
      ⟨.compLeft (.vecCons (.proj ()) (.vecCons 0 .vecEmpty)) _, fun _ => rfl⟩
    rw [← Submodule.finrank_map_subtype_eq _ f.ker, (Submodule.equivMapOfInjective i (fun _ _ h => funext₂ fun g _ => by
      rw [hi, hi] at h; exact congrFun₂ h g 0) _).finrank_eq]
    apply Submodule.finrank_mono
    rintro _ ⟨z, m, rfl⟩
    have m : i z ∈ cocycles r := hi z ▸ ⟨(mem_mat.1 m).1.matrixVecCons continuous_const, fun a b => by simp [(mem_mat.1 m).2, hr, vecHead, vecTail, mul_comm]⟩
    exact ⟨⟨_, m⟩, Subtype.ext (by simp only [hf, hi]; rfl), rfl⟩
  have h2 := f.finrank_range_add_finrank_ker
  rw [finrank_char, if_pos rfl] at h1
  rw [f.range_eq_top.2 fun z => ?_, finrank_top, finrank_char] at h2
  · omega
  obtain ⟨w, cw, hw⟩ := H z z.2
  obtain ⟨cz, hz⟩ := mem_mat.1 z.2
  exact ⟨⟨fun g => ![-t * w g, z.1 g ()], (continuous_const.mul cw).matrixVecCons (cz.matrixVecCons continuous_const), fun a b => by
    simp [hr, hz, vecHead, vecTail]; exact ⟨by linear_combination t * hw a b, mul_comm _ _⟩⟩, Subtype.ext (hf _)⟩

end ArtinSoluble.L.Blk.BlockBundleRank.EulerCharacteristicDuality
