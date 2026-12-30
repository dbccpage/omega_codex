import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.CosetsAndCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.WeightNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.StableCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.CharacterPartWeights.CuspCharacters

namespace AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ Multiplicative
noncomputable section
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def invPowSubOne (ξ : ℂ_[p]) : LocallyConstant ℤ_[p] ℂ_[p] :=
  if h : isPPowerRootOfUnity p ξ then AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1.rootPowerSubOne p h.choose ξ 1 else 0

theorem invPowSubOne_natCast {ξ : ℂ_[p]} (h : isPPowerRootOfUnity p ξ) (j : ℕ) : invPowSubOne ξ (j : ℤ_[p]) = (ξ ^ j)⁻¹ - 1 := by
  rw [invPowSubOne, dif_pos h, AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1.rootPowerSubOne_apply, one_mul, map_natCast, ZMod.val_natCast,
    ← pow_eq_pow_mod j h.choose_spec]

theorem locallyConstant_ext_natCast {L L' : LocallyConstant ℤ_[p] ℂ_[p]} (h : ∀ j : ℕ, L j = L' j) : L = L' :=
  LocallyConstant.ext (congrFun (PadicInt.denseRange_natCast.equalizer L.continuous L'.continuous (funext h)))

theorem invPowSubOne_one : invPowSubOne (1 : ℂ_[p]) = 0 := locallyConstant_ext_natCast fun j => by rw [invPowSubOne_natCast isPPowerRootOfUnity_one]; simp

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

omit [IsTopologicalGroup F] in
theorem exists_character_with_cusp_values {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x) (z : Fin n → ℂ_[p])
    (hz : ∀ c, isPPowerRootOfUnity p (z c)) (h1 : ∏ c, z c = 1) : ∃ ψ : F →* ℂ_[p]ˣ, IsLocallyConstant ψ ∧
      (∃ m : ℕ, ∀ v, ψ v ^ p ^ m = 1) ∧ ∀ c, (ψ (x c) : ℂ_[p]) = z c := by
  choose m hm using hz
  set N := Finset.univ.sup m
  have hN : ∀ c, z c ^ p ^ N = 1 := fun c => pow_prime_pow_eq_one_of_le (hm c) (Finset.le_sup (Finset.mem_univ c))
  have : NeZero (p ^ N) := ⟨(pow_pos (Fact.out : p.Prime).pos N).ne'⟩
  have hpw : ∀ u : rootsOfUnity (p ^ N) ℂ_[p], (u : ℂ_[p]ˣ) ^ p ^ N = 1 := fun u => u.2
  obtain ⟨T, ⟨hT, -, -, hx⟩, -⟩ := hM.2.2.2 (rootsOfUnity (p ^ N) ℂ_[p])
    (fun u => ⟨N, Subtype.ext (hpw u)⟩) (fun _ => 1) (fun _ => 1)
    (fun c => rootsOfUnity.mkOfPowEq (z c) (hN c)) (by
      simp only [rel, mul_one, inv_one, List.ofFn_const, List.prod_replicate, one_pow, one_mul, List.prod_ofFn]
      refine Subtype.ext (Units.ext ?_)
      simpa using h1)
  exact ⟨(rootsOfUnity (p ^ N) ℂ_[p]).subtype.comp T, hT.comp Subtype.val, ⟨N, fun v => hpw _⟩,
    fun c => by simp [hx]⟩

theorem map_mem_zpowers_of_mem_cyc (ψ : F →* ℂ_[p]ˣ) (hψ : IsLocallyConstant ψ) {w d : F} (h : d ∈ Cyc w) :
    ψ d ∈ Subgroup.zpowers (ψ w) := by
  have : Cyc w ≤ (Subgroup.zpowers (ψ w)).comap ψ := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.zpowers_le]; exact Subgroup.mem_zpowers _
    · exact ⟨hψ ((Subgroup.zpowers (ψ w) : Set ℂ_[p]ˣ)ᶜ)⟩
  exact this h

def charInvSubOneExtend (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) (z : F) : ℂ_[p] :=
  if hv : z ∈ V then (((ψ ⟨z, hv⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) - 1 else 0

theorem charInvSubOneExtend_eq {V : Subgroup F} (hV : IsOpen (V : Set F)) {ψ : V →* ℂ_[p]ˣ} (hψ : IsLocallyConstant ψ) (z : F) :
    charInvSubOneExtend V ψ z = CuspDistributionFormula.invCharSubTrivial p V _ (characterKerInAmbient_open hV hψ) (characterKerInAmbient_le V ψ) ψ
      (fun v hv => (characterKerInAmbient_mem V ψ v).1 hv) z := by
  simp only [charInvSubOneExtend, CuspDistributionFormula.invCharSubTrivial, LocallyConstant.sub_apply, CuspDistributionFormula.invCharExtendByZero_apply]
  split_ifs <;> simp

theorem charInvSubOneExtend_conj_out {V : Subgroup F} (hV : IsOpen (V : Set F)) {ψ : V →* ℂ_[p]ˣ} (hψ : IsLocallyConstant ψ)
    (r z : F) : charInvSubOneExtend V ψ ((Quotient.out (r : F ⧸ V))⁻¹ * z * Quotient.out (r : F ⧸ V)) =
      charInvSubOneExtend V ψ (r⁻¹ * z * r) := by
  rw [charInvSubOneExtend_eq hV hψ, charInvSubOneExtend_eq hV hψ, ← CuspDistributionFormula.invCharSubTrivial_conj_out]

def cuspCharacterFunction (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) (e : Multiplicative ℤ_[p] →* F) (t : F) :
    LocallyConstant ℤ_[p] ℂ_[p] :=
  if h : IsLocallyConstant fun a : ℤ_[p] => charInvSubOneExtend V ψ (t * e (ofAdd a) * t⁻¹) then ⟨_, h⟩ else 0

theorem cuspCharacterFunction_apply {V : Subgroup F} (hV : IsOpen (V : Set F)) {ψ : V →* ℂ_[p]ˣ} (hψ : IsLocallyConstant ψ)
    {e : Multiplicative ℤ_[p] →* F} (he : Continuous e) (t : F) (a : ℤ_[p]) :
    cuspCharacterFunction V ψ e t a = charInvSubOneExtend V ψ (t * e (ofAdd a) * t⁻¹) := by
  have h : IsLocallyConstant fun a : ℤ_[p] => charInvSubOneExtend V ψ (t * e (ofAdd a) * t⁻¹) := by
    simp only [charInvSubOneExtend_eq hV hψ]
    exact (LocallyConstant.isLocallyConstant _).comp_continuous
      ((continuous_const.mul (he.comp continuous_ofAdd)).mul continuous_const)
  rw [cuspCharacterFunction, dif_pos h]
  rfl

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem cuspCharacterFunction_congr {V : Subgroup F} (hV : IsOpen (V : Set F)) {ψ ψ' : V →* ℂ_[p]ˣ} (hψ : IsLocallyConstant ψ)
    (hψ' : IsLocallyConstant ψ') {e : Multiplicative ℤ_[p] →* F} (he : Continuous e) {y : V} {t : F} {k : ℕ}
    (h : cuspLiesOver V e y t k) (hy : ψ y = ψ' y) : cuspCharacterFunction V ψ e t = cuspCharacterFunction V ψ' e t := by
  ext a
  rw [cuspCharacterFunction_apply hV hψ he, cuspCharacterFunction_apply hV hψ' he, charInvSubOneExtend, charInvSubOneExtend]
  split_ifs with hv
  · have h1 : (⟨_, hv⟩ : V) ∈ Cyc y := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.mem_cyc_of_coe_mem_cyc _ _ (by
      rw [h.cyc]; exact ⟨conj_mem_procyclic_conj₂ t (padicInt_hom_mem_cyc p e he _), hv⟩)
    have h2 := map_mem_zpowers_of_mem_cyc (ψ / ψ') (hψ.div hψ') h1
    rw [MonoidHom.div_apply, MonoidHom.div_apply, hy, div_self', Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot,
      div_eq_one] at h2
    rw [h2]
  · rfl

theorem smul_cuspCharacterFunction_eq_sum {V : Subgroup F} (hV : IsOpen (V : Set F)) {ψ : V →* ℂ_[p]ˣ} (hψ : IsLocallyConstant ψ)
    {e : Multiplicative ℤ_[p] →* F} (he : Continuous e) {y t : F} {k : ℕ} (h : cuspLiesOver V e y t k)
    {ξ ω : ℂ_[p]} (hT : isPPowerRootOfUnity p ξ) (hξ : ξ ^ p ^ k = ψ ⟨_, (h.mem _).2 dvd_rfl⟩) (hω : IsPrimitiveRoot ω (p ^ k)) :
    (p ^ k) • cuspCharacterFunction V ψ e t = ∑ i ∈ Finset.range (p ^ k), (invPowSubOne (ξ * ω ^ i) - invPowSubOne (ω ^ i)) := by
  have hωT : ∀ i, isPPowerRootOfUnity p (ω ^ i) := isPPowerRootOfUnity_pow ⟨k, hω.pow_eq_one⟩
  refine locallyConstant_ext_natCast fun j => ?_
  have e1 : (∑ i ∈ Finset.range (p ^ k), (invPowSubOne (ξ * ω ^ i) - invPowSubOne (ω ^ i))) (j : ℤ_[p]) =
      ((ξ ^ j)⁻¹ - 1) * ∑ i ∈ Finset.range (p ^ k), (ω ^ j)⁻¹ ^ i := by
    rw [← LocallyConstant.evalRingHom_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LocallyConstant.evalRingHom_apply, LocallyConstant.sub_apply, invPowSubOne_natCast (isPPowerRootOfUnity_mul hT (hωT i)),
      invPowSubOne_natCast (hωT i), mul_pow, ← pow_mul, inv_pow, ← pow_mul, mul_comm i j, mul_inv]
    ring
  have e2 : ((p ^ k) • cuspCharacterFunction V ψ e t) (j : ℤ_[p]) = (p ^ k : ℕ) * cuspCharacterFunction V ψ e t j := by
    rw [← nsmul_eq_mul]; rfl
  rw [e1, e2, cuspCharacterFunction_apply hV hψ he, charInvSubOneExtend]
  by_cases hj : p ^ k ∣ j
  · obtain ⟨i, rfl⟩ := hj
    have hv := (h.mem ((p ^ k * i : ℕ) : ℤ_[p])).2 (by push_cast; exact dvd_mul_right _ _)
    have e3 : (⟨_, hv⟩ : V) = ⟨_, (h.mem _).2 dvd_rfl⟩ ^ i := Subtype.ext (by
      simp only [SubmonoidClass.coe_pow, conj_pow]
      rw [← AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.map_ofAdd_natCast_mul]; push_cast; rw [mul_comm (i : ℤ_[p])])
    rw [dif_pos hv, e3, map_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← hξ, pow_mul ω,
      hω.pow_eq_one, pow_mul ξ]
    simp [mul_comm]
  · have hv : t * e (ofAdd (j : ℤ_[p])) * t⁻¹ ∉ V := fun hv => hj (by
      have := (PadicInt.pow_p_dvd_int_iff k (j : ℤ)).1 (by simpa using (h.mem _).1 hv)
      exact_mod_cast this)
    have h0 := mul_geom_sum (ω ^ j)⁻¹ (p ^ k)
    rw [inv_pow, ← pow_mul, mul_comm j, pow_mul, hω.pow_eq_one, one_pow, inv_one, sub_self] at h0
    have h1 : (ω ^ j)⁻¹ - 1 ≠ 0 := fun h2 => hj ((hω.pow_eq_one_iff_dvd j).1 (inv_eq_one.1 (sub_eq_zero.1 h2)))
    rw [dif_neg hv, (mul_eq_zero.1 h0).resolve_left h1, mul_zero, mul_zero]

end
end AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
