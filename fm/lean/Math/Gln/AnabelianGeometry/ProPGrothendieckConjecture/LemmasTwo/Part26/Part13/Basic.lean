import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition RotatesByRootOfOrder IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP E0)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsInertiaFrame)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition LiesOverDiscBoundary comapRingAut)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
theorem mk_lq {O : Subgroup P} {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} (f : U →* O) (c : Continuous f) {N : Subgroup O} (h : IsOpenNormalOfPrimePowerIndex p N) : IsOpenNormalOfPrimePowerIndex p (N.comap f) := by
  obtain ⟨a, b, e, k⟩ := h
  refine ⟨a.preimage c, b.comap f, ((Nat.dvd_prime_pow hp.out).1 (k ▸ ?_ : _ ∣ p ^ e)).imp fun _ o => o.2⟩
  rw [Subgroup.index_comap]
  exact Subgroup.relIndex_dvd_index_of_normal _ _
theorem proPKernel_mono {H O : Subgroup P} (l : H ≤ O) : ProPQuotientKernel p H ≤ ProPQuotientKernel p O := by
  rintro _ ⟨d, m, rfl⟩
  exact ⟨Subgroup.inclusion l d, Subgroup.mem_sInf.2 fun N n => Subgroup.mem_sInf.1 m _ (mk_lq (Subgroup.inclusion l) (continuous_inclusion l) n), rfl⟩
theorem proPKernel_le_of_top_le_subgroupOf {U N : Subgroup P} (h : ProPQuotientKernel p ⊤ ≤ N.subgroupOf U) : ProPQuotientKernel p U ≤ N := by
  rintro _ ⟨d, m, rfl⟩
  exact h ⟨⟨d, trivial⟩, Subgroup.mem_sInf.2 fun A n => Subgroup.mem_sInf.1 m _ (mk_lq (U := U) (O := (⊤ : Subgroup U)) ((MonoidHom.id U).codRestrict ⊤ fun _ => trivial) (continuous_id.subtype_mk _) n), rfl⟩
theorem mk_on {I J : Set P} {H H' V : Subgroup P} (h : SetSubgroupPairCondition I H V) (i : I ⊆ J) (l : H ≤ H') (l' : H' ≤ V) : SetSubgroupPairCondition J H' V := ⟨l', fun u m => let ⟨d, a, b⟩ := h.2 u m; ⟨d, i a, l b⟩⟩
theorem freeProPQuotient_of_subgroupOf (ff : GoodReductionTowerFrames.NormsInFreeQuotient) [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {U : OpenSubgroup P} {N : Subgroup P} (l : N ≤ U) (h : GoodReductionTowerFrames.QuotientIsFreeProP p (N.subgroupOf U)) : T1.G.IsFreeQuotient p N U.toSubgroup := by
  obtain ⟨a, b⟩ := ff p P U N l h
  refine ⟨?_, proPKernel_le_of_top_le_subgroupOf h.2.2.1, l, fun d m => ⟨m, fun s o => h.1.conj_mem ⟨d, l m⟩ m ⟨s, o⟩⟩, a, fun V k f o n c z => (b ⟨V, o⟩).2 n k f ((IsLocallyConstant.iff_continuous f).2 c) fun d m => z d m⟩
  convert U.isClosed.isClosedMap_subtype_val _ h.2.1
  exact Set.ext fun d => ⟨fun m => ⟨⟨d, l m⟩, m, rfl⟩, by rintro ⟨e, m, rfl⟩; exact m⟩
end
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p} {w : AbsoluteValue X.T.KK ℝ} {D : Derivation (Qb p) X.T.KK X.T.KK} {O O' : Subgroup X.P} {e : O →* Multiplicative ℤ_[p]} {e' : O' →* Multiplicative ℤ_[p]} {ξ ξ' a y : X.T.KK} {r r' : ℝ} {s d : X.P}
theorem towerAction_mul_apply (d s : X.P) (a : X.T.KK) : X.T.af (d * s) a = X.T.af d (X.T.af s a) := by rw [map_mul]; rfl
theorem conjValuation_apply (s : X.P) (a : X.T.KK) : cv X s a = X.v (X.T.af s a) := rfl
theorem towerAction_smul (d : X.P) (c : Qb p) (a : X.T.KK) : X.T.af d (c • a) = c • X.T.af d a := by rw [Algebra.smul_def, map_mul, X.T.lin.1, Algebra.smul_def]
theorem tower_value_normalized : NormalizedValueCondition p X.v := ⟨X.gd.1, X.gd.2.1⟩
theorem exists_element_for_conjugate_value (s : X.P) : ∃ y, LiesOverDiscBoundary p (cv X s) y := by
  obtain ⟨a, b, x, m, k⟩ := Z.subfieldAbsoluteValueCondition_fixedField (X := X) (O := ⊤)
  exact ⟨x, H.liesOverDiscBoundary_comapRingAut (X.T.lin.1 s) (by rw [(tower_mem_fixedField_iff X.T _ x).1 m s trivial]; exact ⟨⟨a, b⟩, k⟩)⟩
theorem mk_g1 : ∃ y, LiesOverDiscBoundary p X.v y := let ⟨a, b, x, _, k⟩ := Z.subfieldAbsoluteValueCondition_fixedField (X := X) (O := ⊤); ⟨x, ⟨a, b⟩, k⟩
theorem towerAction_pow_mul_logDeriv (d : X.P) (m : ℕ) (y : X.T.KK) : X.T.af d (p ^ m * X.D y / y) = p ^ m * X.D (X.T.af d y) / X.T.af d y := by rw [map_div₀, map_mul, map_pow, map_natCast, H.derivation_action_comm₂]
theorem pow_mul_logDeriv_mem_fixedField {m : ℕ} (h : Km X.T ζ e m y) : p ^ m * X.D y / y ∈ fx (Qb p) X.T.af O := (tower_mem_fixedField_iff X.T _ _).2 fun d o => by
  have k := h.2 ⟨d, o⟩
  have n : algebraMap _ X.T.KK (ζ m ^ (e ⟨d, o⟩).toAdd.appr m) ≠ 0 := fun z => (map_ne_zero (X.T.af d)).2 h.1 (by rw [k, Algebra.smul_def, z, zero_mul])
  rw [towerAction_pow_mul_logDeriv, k, X.D.map_smul, Algebra.smul_def, Algebra.smul_def, mul_left_comm, mul_div_mul_left _ _ n]
theorem leafData_mono_radius (h : IsLeadApproximation X.T w D ζ e ξ r) (l : r ≤ r') : IsLeadApproximation X.T w D ζ e ξ r' := ⟨h.1, h.2.mono fun _ a y b => (a y b).trans_le l⟩
theorem mk_nr (n : IsNonarchimedean w) (h : IsLeadApproximation X.T w D ζ e ξ r) (l : w (ξ - ξ') < r) : IsLeadApproximation X.T w D ζ e ξ' r := ⟨h.1, h.2.mono fun _ a y b => by
  rw [← sub_add_sub_cancel _ ξ]; exact (n _ _).trans_lt (max_lt (a y b) l)⟩
theorem leafData_conj_action (c : Continuous e') (k : ∀ a : O, ∃ m, e' ⟨d * a * d⁻¹, m⟩ = e a) (h : IsLeadApproximation X.T (comapRingAut w (X.T.af d)) X.D ζ e ξ r) : IsLeadApproximation X.T w X.D ζ e' (X.T.af d ξ) r := ⟨c, h.2.mono fun m a y b => by
  have i : X.T.af d (X.T.af d⁻¹ y) = y := by rw [← towerAction_mul_apply, mul_inv_cancel, map_one]; rfl
  have := a (X.T.af d⁻¹ y) ⟨(map_ne_zero _).2 b.1, fun u => let ⟨m', o⟩ := k u; (X.T.af d).injective (by rw [towerAction_smul, i, ← towerAction_mul_apply, ← towerAction_mul_apply, ← o]; exact b.2 ⟨_, m'⟩)⟩
  rwa [H.comapRingAut_apply, map_sub, towerAction_pow_mul_logDeriv, i] at this⟩
theorem conjValuation_eq_of_mem_fixedField (h : SetSubgroupPairCondition (X.DecompositionSet₂ X.v) O ⊤) (m : a ∈ fx (Qb p) X.T.af O) (s : X.P) : cv X s a = X.v a := by
  obtain ⟨d, k, o⟩ := h.2 s⁻¹ trivial
  rw [conjValuation_apply, ← k, ← towerAction_mul_apply, (tower_mem_fixedField_iff X.T _ _).1 m _ (by simpa using inv_mem o)]
theorem mk_lc (h : SetSubgroupPairCondition (X.DecompositionSet₂ X.v) O ⊤) (m : ξ ∈ fx (Qb p) X.T.af O) (l : IsLeadApproximation X.T X.v X.D ζ e ξ r) (s : X.P) : IsLeadApproximation X.T (cv X s) X.D ζ e ξ r :=
  ⟨l.1, l.2.mono fun _ a y b => (conjValuation_eq_of_mem_fixedField h (sub_mem (pow_mul_logDeriv_mem_fixedField b) m) s).trans_lt (a y b)⟩
theorem tower_condition_mul_left_iff {θ : RingAut X.T.KK} {b : Qb p} {n : ℕ} (g : X.P) : RotatesByRootOfOrder X (X.T.af g * θ) b n ↔ RotatesByRootOfOrder X θ b n := exists₂_congr fun b' _ => and_congr_left' (by
  rw [RingAut.mul_apply, ← X.T.lin.1 g b', (X.T.af g).injective.eq_iff, X.T.lin.1])
variable (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (o : IsOpen (O : Set X.P))
include z o
theorem mk_mv (n : IsNonarchimedean w) (h : IsLeadApproximation X.T w X.D ζ e ξ r) : ∃ ξ' ∈ fx (Qb p) X.T.af O, w (ξ' - ξ) < r ∧ IsLeadApproximation X.T w X.D ζ e ξ' r := by
  obtain ⟨m, l⟩ := h.2.exists
  obtain ⟨y, q⟩ := H.exists_kummer_root_of_isPrimitiveRoot (O := ⟨O, o⟩) z h.1 m
  exact ⟨_, pow_mul_logDeriv_mem_fixedField q, l y q, mk_nr n h (w.map_sub _ _ ▸ l y q)⟩
theorem mk_pos (n : IsNonarchimedean w) (h : IsLeadApproximation X.T w X.D ζ e ξ r) : 0 < r := let ⟨_, _, a, _⟩ := mk_mv z o n h; (w.nonneg _).trans_lt a
theorem leafData_restrict_open_subgroup (sm : H.InertiaFieldSmooth) (g : LiesOverDiscBoundary p w y) (o' : IsOpen (O' : Set X.P)) (k : ∀ a : O', ∃ m, e ⟨a, m⟩ = e' a) (h : IsLeadApproximation X.T w X.D ζ e ξ r) : IsLeadApproximation X.T w X.D ζ e' ξ r := by
  obtain ⟨Y, ι, c, i, -, lw⟩ := H.exists_local_inertia_pullbackTower ⟨O', o'⟩ sm z g
  exact H.leafData_of_pullbackTower (O := ⟨O', o'⟩) (V := ⊤) (e' := e'.comp (ι.comp (⊤ : Subgroup _).subtype)) (fun d => ⟨(ι d).2, rfl⟩) ((h.1.comp (continuous_subtype_val.subtype_mk fun d => (k d).1)).congr fun d => (k d).2)
    (H.leafData_pullbackTower (O := ⟨O, o⟩) (fun d => k (ι d)) lw isOpen_univ h)
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
