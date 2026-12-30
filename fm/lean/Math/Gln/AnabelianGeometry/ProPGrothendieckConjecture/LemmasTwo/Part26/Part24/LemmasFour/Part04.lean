import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative Subgroup Topology
open ProPGrothendieck.CurveTowers.T.K (isNearInDegree isNearInDegree_pow_refl m2_of' m2_tr m2_mu isNearInDegree_pow m2_dp ClassKillsSubgroup EveryKillingClassIsNorm)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (SetSubgroupPairCondition)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)

theorem tw_of (_ : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (_ : B.ST) (ff : NormsInFreeQuotient) (ml : FormsModP) : TowersOfRatios := by
  intro q
  obtain ⟨b, b1, hb⟩ := CurveTowers.T.K.mp_holds q
  refine ⟨max b (3 / 4), max_lt b1 (by norm_num), ?_⟩
  intro p hp X z1 V pr hV k _ ρ rc ζ K N₁ Λ N z e1 la NV fq kd on pq τ m hτ hm vm
  subst e1
  generalize hc : max b (3 / 4 : ℝ) = c
  have bc : b ≤ c := hc ▸ le_max_left _ _
  have c34 : 3 / 4 ≤ c := hc ▸ le_max_right _ _
  have c1 : c ≤ 1 := hc ▸ max_le b1.le (by norm_num)
  have c0 : 2⁻¹ ≤ c := le_trans (by norm_num) c34
  have cp : 0 ≤ c := le_trans (by norm_num) c0
  obtain ⟨vp0, vp2⟩ := valuation_prime_pos_and_le_half (X := X)
  have vpc : X.v p < c := lt_of_le_of_lt vp2 (lt_of_lt_of_le (by norm_num) c34)
  have na := X.gd.1
  have dx : X.D X.x = 1 := X.gd.2.2.1
  have mp : twM X b := fun L θ η G y g σ r => hb p _ X.v X.D L X.odd X.gd.1 X.gd.2.1 pq θ η G y g σ r
  have oV : IsOpen (V.toSubgroup : Set X.P) := V.toOpenSubgroup.isOpen
  have hΛ : Λ ≤ HomClassModule p := la.1.1
  have cτ : Continuous τ := continuous_ofAdd.comp (continuous_and_additive_of_mem_homClassModule (hΛ hτ)).1
  have smV : IsSmoothWithCoordinate X.v X.D (fx _ X.T.af V.toSubgroup) X.x := ((tl p X (ζ 1) V pr hV).2 V.toSubgroup le_rfl).1.1
  have kN : ∀ E ∈ Λ, ∀ d (h : d ∈ N), E ⟨d, NV h⟩ = 0 := fun E hE d h => ((kd E).1 hE).2 ⟨d, NV h⟩ (mem_subgroupOf.2 h)
  have hN : ∀ d (h : d ∈ N), τ ⟨d, NV h⟩ = 1 := fun d h => toAdd.injective (kN _ hτ d h)
  have fk : EveryKillingClassIsNorm p N V.toSubgroup := (ff p X.P V.toOpenSubgroup N NV fq).1
  have ML1 := ((ml p X (ζ 1) V pr hV k ρ rc V.toSubgroup le_rfl _ (hΛ hτ)).2 _ hm).2.2.1
  obtain ⟨y1, y10, hy1, hM⟩ := hm
  have ky1 : Km X.T ζ τ 1 y1 := ⟨y10, hy1⟩
  have m0 : m ≠ 0 := fun o => by simp [o] at vm
  have A : IsLeadApproximation X.T X.v X.D ζ τ m c := by
    have := leafData_pow_mul_logDeriv z smV cτ ky1 (r := c) (by rw [pow_one, dx, mul_one]; exact vpc)
    rwa [pow_one, ← hM] at this
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.toOpenSubgroup.isClosed.isCompact
  obtain ⟨d0, hd0⟩ : ∃ d : V.toSubgroup, ¬ (p : ℤ_[p]) ∣ (τ d).toAdd := by
    by_contra h
    exact (ML1 fun d _ => not_not.1 fun o => h ⟨d, o⟩).ne vm
  obtain ⟨u0, hu0⟩ := tw_on cτ hd0
  have B : ∃ t : V.toSubgroup, t.1 ∈ X.TowerInertiaSet X.v ∧ τ t = ofAdd 1 := by
    obtain ⟨d, dI, dn⟩ := on.2 u0.1 u0.2
    have dV : d ∈ V.toSubgroup := by simpa [mul_assoc] using V.toSubgroup.mul_mem (V.toSubgroup.inv_mem (NV dn)) u0.2
    refine ⟨⟨d, dV⟩, dI, ?_⟩
    have := hN _ dn
    rw [show (⟨u0.1 * d⁻¹, NV dn⟩ : V.toSubgroup) = u0 * (⟨d, dV⟩ : V.toSubgroup)⁻¹ from rfl, τ.map_mul, τ.map_inv, mul_inv_eq_one] at this
    rw [← this, hu0]
  refine ⟨A, B, fun E hE m' t hm' ht => ?_⟩
  obtain ⟨w0, w00, hw0, hM'⟩ := hm'
  have ry : ∀ a, ∃ y, Km X.T ζ τ a y := fun a => H.exists_kummer_root_of_isPrimitiveRoot (O := V.toOpenSubgroup) z cτ a
  choose yy hyy using ry
  have W0 : twW τ 0 = V.toSubgroup := by
    ext d; rw [mem_characterLevel_iff]; simp
  have SM : ∀ a, ∃ s, IsSmoothWithCoordinate X.v X.D (fx _ X.T.af (twW τ a)) s ∧ X.v (X.D s) ≤ (X.v p)⁻¹ ^ a := fun a => by
    induction a with
    | zero => exact ⟨X.x, W0.symm ▸ smV, by simp [dx]⟩
    | succ a ih =>
      obtain ⟨s, s1, s2⟩ := ih
      obtain ⟨s', a1, a2, -⟩ := tw_lev z mp bc c0 c1 oV cτ NV hN fk on ht a (hyy (a + 1)) s1 s2
      exact ⟨s', a1, by rw [pow_succ, ← div_eq_mul_inv]; exact a2⟩
  choose ss s1 s2 using SM
  have step : ∀ a (l : {l : twW τ a →* Multiplicative ℤ_[p] // ClassKillsSubgroup N l}), ∃ l' : {l : twW τ (a + 1) →* Multiplicative ℤ_[p] // ClassKillsSubgroup N l},
      (∀ d ∈ LevelSubgroupAt τ (a + 1), twE τ a l.1 d = ∑ i ∈ Finset.range p, twE τ (a + 1) l'.1 ((t ^ (i * p ^ a))⁻¹ * d * t ^ (i * p ^ a))) ∧
      ∀ w, Km X.T ζ l'.1 1 w → ∃ ν, Km X.T ζ l.1 1 ν ∧ isNearInDegree X.v ((X.v p)⁻¹ ^ a) c p ((p * (p * X.D w / w)) ^ p)
        ((p * X.D (yy (a + 1)) / yy (a + 1)) ^ (p - 1) * (p * X.D ν / ν)) := fun a l => by
    obtain ⟨-, -, -, S⟩ := tw_lev z mp bc c0 c1 oV cτ NV hN fk on ht a (hyy (a + 1)) (s1 a) (s2 a)
    obtain ⟨l', k1, k2, k3⟩ := S l.1 l.2
    exact ⟨⟨l', k1⟩, k2, k3⟩
  choose nx hnx using step
  obtain ⟨cE, aE⟩ := continuous_and_additive_of_mem_homClassModule (hΛ hE)
  let l0 : {l : twW τ 0 →* Multiplicative ℤ_[p] // ClassKillsSubgroup N l} := ⟨MonoidHom.mk' (fun d => ofAdd (E ⟨d.1, characterLevel_le_domain 0 d.2⟩)) (fun x y => by rw [← ofAdd_add, ← aE]; rfl),
    fun d h => mem_characterLevel_iff.2 ⟨NV h, by simp⟩, continuous_ofAdd.comp (cE.comp (Continuous.subtype_mk continuous_subtype_val _)), fun d h => congrArg ofAdd (kN E hE d.1 h)⟩
  let Ls : ∀ a, {l : twW τ a →* Multiplicative ℤ_[p] // ClassKillsSubgroup N l} := fun a => Nat.rec l0 (fun a x => nx a x) a
  have hL := fun a => hnx a (Ls a)
  have rw1 : ∀ a, ∃ w, Km X.T ζ (Ls a).1 1 w ∧ (a = 0 → w = w0) := fun a => by
    rcases a with _ | a
    · exact ⟨w0, ⟨w00, fun d => hw0 ⟨d.1, characterLevel_le_domain 0 d.2⟩⟩, fun _ => rfl⟩
    · obtain ⟨w, hw⟩ := H.exists_kummer_root_of_isPrimitiveRoot (O := ⟨twW τ (a + 1), isOpen_characterLevel oV cτ (a + 1)⟩) z (Ls (a + 1)).2.2.1 1
      exact ⟨w, hw, fun h => absurd h (Nat.succ_ne_zero a)⟩
  choose ww hww hw0' using rw1
  refine ⟨fun a => twE τ a (Ls a).1, fun a => (p : X.T.KK) ^ a * (p * X.D (ww a) / ww a) / m, ⟨ht, fun k => ⟨?_, ?_, (hL k).1⟩⟩, ?_, ?_, fun a W hW => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine (continuous_toAdd.comp ((Ls k).2.2.1.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) fun d : (LevelSubgroupAt τ k : Set V.toSubgroup) => (⟨d.1, d.2, rfl⟩ : d.1.1 ∈ twW τ k)))).congr fun d => ?_
    exact (extendedClass_apply_of_mem_characterLevel _ _).symm
  · intro x hx y hy
    have mx : x.1 ∈ twW τ k := ⟨x, hx, rfl⟩
    have my : y.1 ∈ twW τ k := ⟨y, hy, rfl⟩
    have mxy : (x * y).1 ∈ twW τ k := ⟨x * y, mul_mem hx hy, rfl⟩
    beta_reduce
    rw [extendedClass_apply_of_mem_characterLevel _ mx, extendedClass_apply_of_mem_characterLevel _ my, extendedClass_apply_of_mem_characterLevel _ mxy, ← toAdd_mul, ← map_mul]
    rfl
  · exact funext fun d => extendedClass_apply_of_mem_characterLevel _ (W0.symm ▸ d.2)
  · simp only [pow_zero, one_mul, hw0' 0 rfl, hM']
  · obtain rfl : W = twW τ a := hW
    beta_reduce
    have hwa := hww a
    have b1 : X.v (p * X.D (ww a) / ww a) ≤ (X.v p)⁻¹ ^ a := (valuation_mul_logDeriv_le_of_pow_mem (s1 a) hp.out.ne_zero (by simpa using kummerRoot_pow_mem_fixedField₂ z hwa)).trans (s2 a)
    have ia : X.v p ^ a * (X.v p)⁻¹ ^ a = 1 := by rw [← mul_pow, mul_inv_cancel₀ vp0.ne', one_pow]
    refine ⟨fun d h => ?_, ?_, ?_, ?_, ?_⟩
    · rw [extendedClass_apply_of_mem_characterLevel _ ((Ls a).2.1 h), (Ls a).2.2.2 _ h]; rfl
    · have f1 : X.D (ww a) / ww a ∈ fx (Qb p) X.T.af (twW τ a) := logDeriv_kummerRoot_mem_fixedField hwa
      have f2 : X.D y1 / y1 ∈ fx (Qb p) X.T.af (twW τ a) := fixedField_towerAction_antitone (characterLevel_le_domain a) (logDeriv_kummerRoot_mem_fixedField ky1)
      have hp' : (p : X.T.KK) ∈ fx (Qb p) X.T.af (twW τ a) := _root_.natCast_mem _ p
      have e : (p : X.T.KK) ^ a * (p * X.D (ww a) / ww a) / m = (p : X.T.KK) ^ a * (p * (X.D (ww a) / ww a)) / (p * (X.D y1 / y1)) := by rw [hM]; ring
      rw [e]
      exact div_mem (mul_mem (pow_mem hp' a) (mul_mem hp' f1)) (mul_mem hp' f2)
    · rw [map_div₀, vm, div_one, map_mul, map_pow, ← ia]
      exact mul_le_mul_of_nonneg_left b1 (by positivity)
    · obtain ⟨ν, kν, E1⟩ := (hL a).2 (ww (a + 1)) (hww (a + 1))
      have hB : X.v ((p : X.T.KK) ^ a * (p * X.D (yy (a + 1)) / yy (a + 1)) - m) ≤ c := by
        have := tw_cmp z smV ky1 (k := a) (y' := yy (a + 1)) (by rw [Nat.add_comm]; exact hyy (a + 1))
        rw [pow_one, ← hM, dx, mul_one, show (p : X.T.KK) ^ (1 + a) * X.D (yy (a + 1)) / yy (a + 1) = (p : X.T.KK) ^ a * (p * X.D (yy (a + 1)) / yy (a + 1)) by rw [pow_add, pow_one]; ring] at this
        exact this.trans vpc.le
      have hC : X.v (p * X.D ν / ν - p * X.D (ww a) / ww a) ≤ X.v p * (X.v p)⁻¹ ^ a := by
        have := tw_cmp z (s1 a) hwa (k := 0) kν
        simp only [add_zero, pow_one, map_mul] at this
        exact this.trans (mul_le_mul_of_nonneg_left (s2 a) vp0.le)
      have R := tw_rel na cp c1 hp.out.pos vp0 vpc.le vm E1 hB hC b1
      rwa [pow_succ, mul_assoc]
    · refine ⟨(Ls a).1 ^ p ^ a, fun d d' h => ?_, ?_⟩
      · obtain ⟨d'', hd''⟩ := d'
        obtain rfl : d'' = d.1 := h
        rw [toAdd_pow_prime_pow_apply, extendedClass_apply_of_mem_characterLevel _ hd'']
      · have := leafData_pow_mul_logDeriv z (s1 a) ((Ls a).2.2.1.pow _) (isKummerRoot_pow_prime_pow z hwa a) (r := c) (by
          rw [map_mul, map_pow, pow_add, pow_one, mul_assoc]
          calc X.v p * (X.v p ^ a * X.v (X.D (ss a))) ≤ X.v p * (X.v p ^ a * (X.v p)⁻¹ ^ a) := by gcongr; exact s2 a
            _ = X.v p := by rw [ia, mul_one]
            _ < c := vpc)
        rwa [show (p : X.T.KK) ^ (1 + a) * X.D (ww a) / ww a = m * ((p : X.T.KK) ^ a * (p * X.D (ww a) / ww a) / m) by
          rw [mul_div_cancel₀ _ m0, pow_add, pow_one]; ring] at this

end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
