import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative Subgroup Topology
open ProPGrothendieck.CurveTowers.T.K (isNearInDegree isNearInDegree_pow_refl m2_of' m2_tr m2_mu isNearInDegree_pow m2_dp ClassKillsSubgroup EveryKillingClassIsNorm)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (SetSubgroupPairCondition)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p} {V : Subgroup X.P} {τ : V →* Multiplicative ℤ_[p]} (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)

def twI {P : Type} [Group P] {U W : Subgroup P} (le : W ≤ U) : W →* W.subgroupOf U := (Subgroup.inclusion le).codRestrict _ fun d => d.2
theorem continuous_inclusion_of_subgroup_le {P : Type} [Group P] [TopologicalSpace P] {U W : Subgroup P} (le : W ≤ U) : Continuous (twI le) := (continuous_subtype_val.subtype_mk _).subtype_mk _
theorem tw_r0 {P A : Type} [Group P] [CommGroup A] {U W : Subgroup P} (le : W ≤ U) [(W.subgroupOf U).FiniteIndex] (nH : (W.subgroupOf U).Normal) (l₀ : W.subgroupOf U →* A) {n : ℕ} (f : Fin n → U)
    (b : Function.Bijective fun i => (f i : U ⧸ W.subgroupOf U)) (d : P) (dW : d ∈ W) (cW : ∀ i, (f i).1⁻¹ * d * (f i).1 ∈ W) :
    MonoidHom.transfer l₀ ⟨d, le dW⟩ = ∏ i, (l₀.comp (twI le)) ⟨(f i).1⁻¹ * d * (f i).1, cW i⟩ :=
  transfer_eq_prod_conj_of_normal _ nH l₀ f b ⟨⟨d, le dW⟩, dW⟩

theorem normal_characterLevel_succ_subgroupOf (a : ℕ) : ((twW τ (a + 1)).subgroupOf (twW τ a)).Normal := ⟨fun x hx g => by
  obtain ⟨m, k⟩ := mem_characterLevel_iff.1 (mem_subgroupOf.1 hx)
  refine mem_subgroupOf.2 (mem_characterLevel_iff.2 ⟨characterLevel_le_domain a (g * x * g⁻¹).2, ?_⟩)
  have : (⟨((g * x * g⁻¹ : twW τ a) : X.P), characterLevel_le_domain a (g * x * g⁻¹).2⟩ : V) = ⟨g.1, characterLevel_le_domain a g.2⟩ * ⟨x.1, m⟩ * (⟨g.1, characterLevel_le_domain a g.2⟩ : V)⁻¹ := rfl
  rw [this, τ.map_mul, τ.map_mul, τ.map_inv, mul_comm (τ ⟨g.1, characterLevel_le_domain a g.2⟩), mul_inv_cancel_right]
  exact k⟩

theorem tw_r1 {t : V} (ht : τ t = ofAdd 1) (a : ℕ) [((twW τ (a + 1)).subgroupOf (twW τ a)).FiniteIndex] (l₀ : (twW τ (a + 1)).subgroupOf (twW τ a) →* Multiplicative ℤ_[p]) (d : V) (hd : d ∈ LevelSubgroupAt τ (a + 1)) :
    twE τ a (MonoidHom.transfer l₀) d = ∑ i ∈ Finset.range p, twE τ (a + 1) (l₀.comp (twI (characterLevel_succ_le a))) ((t ^ (i * p ^ a))⁻¹ * d * t ^ (i * p ^ a)) := by
  have dW : d.1 ∈ twW τ (a + 1) := ⟨d, hd, rfl⟩
  have cW : ∀ i : ℕ, ((t ^ (i * p ^ a))⁻¹ * d * t ^ (i * p ^ a) : V).1 ∈ twW τ (a + 1) := fun i => mem_characterLevel_iff.2 ⟨((t ^ (i * p ^ a))⁻¹ * d * t ^ (i * p ^ a) : V).2, by
    rw [Subtype.coe_eta, τ.map_mul, τ.map_mul, τ.map_inv, mul_comm _ (τ d), mul_assoc, inv_mul_cancel, mul_one]
    exact (mem_characterLevel_iff.1 dW).2⟩
  rw [extendedClass_apply_of_mem_characterLevel _ (characterLevel_succ_le a dW), tw_r0 (characterLevel_succ_le a) (normal_characterLevel_succ_subgroupOf a) l₀ (fun i : Fin p => (⟨_, generator_pow_mem_characterLevel ht a i.1⟩ : twW τ a)) (bijective_generator_pow_characterLevel_quotient ht a) d.1 dW (fun i => cW i.1), toAdd_prod, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => (extendedClass_apply_of_mem_characterLevel _ (cW i.1)).symm

include z
theorem exists_Km_m2E_logDeriv_step {b c r : ℝ} (mp : twM X b) (bc : b ≤ c) (c0 : 2⁻¹ ≤ c) (c1 : c ≤ 1) (U W : OpenSubgroup X.P) (le : W.toSubgroup ≤ U.toSubgroup) {N V' : Subgroup X.P} (UV : U.toSubgroup ≤ V')
    (nW : N ≤ W.toSubgroup) (fk : EveryKillingClassIsNorm p N V') {s y : X.T.KK} (sm : IsSmoothWithCoordinate X.v X.D (fx _ X.T.af U.toSubgroup) s) (sr : X.v (X.D s) ≤ r) (h : y ^ p ∈ fx (Qb p) X.T.af U.toSubgroup)
    (n : y ∉ fx (Qb p) X.T.af U.toSubgroup) (st : ∀ a : U.toSubgroup, a.1 ∈ W.toSubgroup ↔ X.T.af a y = y) (hin : ∀ u ∈ U.toSubgroup, ∃ d ∈ X.TowerInertiaSet X.v, d ∈ U.toSubgroup ∧ X.T.af d y = X.T.af u y) :
    ∃ s', IsSmoothWithCoordinate X.v X.D (fx _ X.T.af W.toSubgroup) s' ∧ X.v (X.D s') ≤ r / X.v p ∧ ∃ _ : (W.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex, ∀ l : U.toSubgroup →* Multiplicative ℤ_[p], ClassKillsSubgroup N l →
      ∃ l₀ : W.toSubgroup.subgroupOf U.toSubgroup →* Multiplicative ℤ_[p], MonoidHom.transfer l₀ = l ∧ ClassKillsSubgroup N (l₀.comp (twI le)) ∧
      ∀ w, Km X.T ζ (l₀.comp (twI le)) 1 w → ∃ ν, Km X.T ζ l 1 ν ∧ isNearInDegree X.v r c p ((p * (p * X.D w / w)) ^ p) ((p * X.D y / y) ^ (p - 1) * (p * X.D ν / ν)) := by
  obtain ⟨s', s1, s2, S⟩ := tw_step z mp bc c0 c1 U W le sm sr h n st hin
  have W3 : IsOpen (W.toSubgroup.subgroupOf U.toSubgroup : Set U.toSubgroup) := W.isOpen.preimage continuous_subtype_val
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have := Subgroup.quotient_finite_of_isOpen _ W3
  have fi := (W.toSubgroup.subgroupOf U.toSubgroup).finiteIndex_of_finite_quotient
  refine ⟨s', s1, s2, fi, fun l kl => ?_⟩
  obtain ⟨l₀, lc, lN, rfl⟩ := fk U.toSubgroup UV _ l U.isOpen W3 (fun d o => nW o) kl
  exact ⟨l₀, rfl, ⟨nW, lc.comp (continuous_inclusion_of_subgroup_le le), fun d o => lN _ o⟩, S l₀⟩

theorem tw_lev {b c r : ℝ} (mp : twM X b) (bc : b ≤ c) (c0 : 2⁻¹ ≤ c) (c1 : c ≤ 1) (oV : IsOpen (V : Set X.P)) (cτ : Continuous τ) {N : Subgroup X.P} (NV : N ≤ V)
    (hN : ∀ d (h : d ∈ N), τ ⟨d, NV h⟩ = 1) (fk : EveryKillingClassIsNorm p N V) (on : SetSubgroupPairCondition (X.TowerInertiaSet X.v) N V) {t : V} (ht : τ t = ofAdd 1) (a : ℕ) {y s : X.T.KK} (ky : Km X.T ζ τ (a + 1) y)
    (sm : IsSmoothWithCoordinate X.v X.D (fx _ X.T.af (twW τ a)) s) (sr : X.v (X.D s) ≤ r) :
    ∃ s', IsSmoothWithCoordinate X.v X.D (fx _ X.T.af (twW τ (a + 1))) s' ∧ X.v (X.D s') ≤ r / X.v p ∧ ∀ l : twW τ a →* Multiplicative ℤ_[p], ClassKillsSubgroup N l → ∃ l' : twW τ (a + 1) →* Multiplicative ℤ_[p], ClassKillsSubgroup N l' ∧
      (∀ d ∈ LevelSubgroupAt τ (a + 1), twE τ a l d = ∑ i ∈ Finset.range p, twE τ (a + 1) l' ((t ^ (i * p ^ a))⁻¹ * d * t ^ (i * p ^ a))) ∧
      ∀ w, Km X.T ζ l' 1 w → ∃ ν, Km X.T ζ l 1 ν ∧ isNearInDegree X.v r c p ((p * (p * X.D w / w)) ^ p) ((p * X.D y / y) ^ (p - 1) * (p * X.D ν / ν)) := by
  have pz : (p : ℤ_[p]) ^ a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have h : y ^ p ∈ fx (Qb p) X.T.af (twW τ a) := (tower_mem_fixedField_iff X.T _ _).2 fun d o => by
    obtain ⟨m, k⟩ := mem_characterLevel_iff.1 o
    refine (g2_kf z (isKummerRoot_pow z ky p) ⟨d, m⟩).2 ?_
    rw [MonoidHom.pow_apply, toAdd_pow, pow_succ', nsmul_eq_mul]
    exact mul_dvd_mul_left _ k
  have n : y ∉ fx (Qb p) X.T.af (twW τ a) := fun o => by
    have := (g2_kf z ky (t ^ (1 * p ^ a))).1 ((tower_mem_fixedField_iff X.T _ _).1 o _ (generator_pow_mem_characterLevel ht a 1))
    rw [toAdd_character_pow_generator ht, one_mul, Nat.cast_pow, pow_succ] at this
    exact PadicInt.prime_p.not_dvd_one ((mul_dvd_mul_iff_left pz).1 (by simpa using this))
  have st : ∀ u : twW τ a, u.1 ∈ twW τ (a + 1) ↔ X.T.af u y = y := fun u =>
    (Iff.intro (fun o => (mem_characterLevel_iff.1 o).2) fun k => mem_characterLevel_iff.2 ⟨characterLevel_le_domain a u.2, k⟩).trans (g2_kf z ky ⟨u.1, characterLevel_le_domain a u.2⟩).symm
  have hin : ∀ u ∈ twW τ a, ∃ d ∈ X.TowerInertiaSet X.v, d ∈ twW τ a ∧ X.T.af d y = X.T.af u y := fun u hu => by
    obtain ⟨m, k⟩ := mem_characterLevel_iff.1 hu
    obtain ⟨d, dI, dn⟩ := on.2 u m
    have dV : d ∈ V := by simpa [mul_assoc] using V.mul_mem (V.inv_mem (NV dn)) m
    have e : τ ⟨d, dV⟩ = τ ⟨u, m⟩ := by
      have := hN _ dn
      rw [show (⟨u * d⁻¹, NV dn⟩ : V) = ⟨u, m⟩ * (⟨d, dV⟩ : V)⁻¹ from rfl, τ.map_mul, τ.map_inv, mul_inv_eq_one] at this
      exact this.symm
    exact ⟨d, dI, mem_characterLevel_iff.2 ⟨dV, e ▸ k⟩, (ky.2 ⟨d, dV⟩).trans ((congrArg (fun x => ζ (a + 1) ^ (toAdd x).appr (a + 1) • y) e).trans (ky.2 ⟨u, m⟩).symm)⟩
  have nW : N ≤ twW τ (a + 1) := fun d o => mem_characterLevel_iff.2 ⟨NV o, by rw [hN d o]; simp⟩
  obtain ⟨s', s1, s2, fi, S⟩ := exists_Km_m2E_logDeriv_step z mp bc c0 c1 ⟨twW τ a, isOpen_characterLevel oV cτ a⟩ ⟨twW τ (a + 1), isOpen_characterLevel oV cτ (a + 1)⟩ (characterLevel_succ_le a) (characterLevel_le_domain a) nW fk sm sr h n st hin
  refine ⟨s', s1, s2, fun l kl => ?_⟩
  obtain ⟨l₀, rfl, k1, k2⟩ := S l kl
  exact ⟨l₀.comp (twI (characterLevel_succ_le a)), k1, fun d hd => tw_r1 ht a l₀ d hd, k2⟩

end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
