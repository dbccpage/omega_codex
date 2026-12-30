import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part16

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Module Multiplicative
section
variable {P : Type} [Group P] {H : Subgroup P} {s : P} (hs : s ∈ Subgroup.normalizer (H : Set P))
def conjugationOnSubgroup : MulAut H where
  toFun d := ⟨s * d * s⁻¹, (Subgroup.mem_normalizer_iff.1 hs d).1 d.2⟩
  invFun d := ⟨s⁻¹ * d * s, (Subgroup.mem_normalizer_iff''.1 hs d).1 d.2⟩
  left_inv d := Subtype.ext (by simp [mul_assoc])
  right_inv d := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])
theorem o3_k (d : H) : (conjugationOnSubgroup hs d : P) = s * d * s⁻¹ := rfl
def subgroupGeneratedWithElement : Subgroup P := (semidirectPowersHom H s (conjugationOnSubgroup hs) (o3_k hs)).range
theorem o3_mem {x : P} : x ∈ subgroupGeneratedWithElement hs ↔ ∃ (d : H) (n : ℤ), x = d * s ^ n := mem_range_semidirectPowersHom_iff H s (conjugationOnSubgroup hs) (o3_k hs)
theorem o3_le : H ≤ subgroupGeneratedWithElement hs := fun d h => (o3_mem hs).2 ⟨⟨d, h⟩, 0, by simp⟩
theorem o3_s : s ∈ subgroupGeneratedWithElement hs := (o3_mem hs).2 ⟨1, 1, by simp⟩
theorem relIndex_subgroupGeneratedWithElement {l : ℕ} (hl : l.Prime) (sl : s ^ l ∈ H) (ns : s ∉ H) : H.relIndex (subgroupGeneratedWithElement hs) = l := by
  have : (H.subgroupOf (subgroupGeneratedWithElement hs)).Normal := Subgroup.normal_subgroupOf_of_le_normalizer fun x hx => by
    obtain ⟨d, n, rfl⟩ := (o3_mem hs).1 hx
    exact mul_mem (Subgroup.le_normalizer d.2) (zpow_mem hs n)
  refine index_eq_prime_of_pow_mem_of_generates (H.subgroupOf (subgroupGeneratedWithElement hs)) ⟨s, o3_s hs⟩ hl (Subgroup.mem_subgroupOf.2 sl) (fun h => ns (Subgroup.mem_subgroupOf.1 h)) fun x => ?_
  obtain ⟨d, n, e⟩ := (o3_mem hs).1 x.2
  refine ⟨-n, Subgroup.mem_subgroupOf.2 ?_⟩
  show (x : P) * ((⟨s, o3_s hs⟩ : subgroupGeneratedWithElement hs) ^ (-n) : subgroupGeneratedWithElement hs) ∈ H
  rw [Subgroup.coe_zpow, e, zpow_neg, mul_inv_cancel_right]
  exact d.2
end
theorem o3_u {p l : ℕ} [hp : Fact p.Prime] (hl : l.Prime) (lp : l ≠ p) : ∃ u : ℤ_[p], u * (l : ℤ_[p]) = 1 := by
  obtain ⟨w, hw⟩ : IsUnit (l : ℤ_[p]) := PadicInt.isUnit_iff.2 (le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h =>
    lp ((Nat.prime_dvd_prime_iff_eq hp.1 hl).1 (PadicInt.norm_natCast_lt_one_iff.1 h)).symm))
  exact ⟨↑w⁻¹, by rw [← hw, Units.inv_mul]⟩
variable {p : ℕ} [hp : Fact p.Prime]
def classAsMonoidHom {Q : Type} [Group Q] [TopologicalSpace Q] {E : Q → ℤ_[p]} (h : E ∈ HomClassModule p) : Q →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun d => ofAdd (E d)) fun a b => congrArg ofAdd ((mem_Hm_iff_continuous_additive.1 h).2 a b)
theorem Hm_conj_invariant {Q : Type} [Group Q] [TopologicalSpace Q] {E : Q → ℤ_[p]} (h : E ∈ HomClassModule p) (x y : Q) : E (x * y * x⁻¹) = E y := by
  have e : classAsMonoidHom h (x * y * x⁻¹) = classAsMonoidHom h y := by rw [map_mul, map_mul, map_inv, mul_comm (classAsMonoidHom h x), mul_inv_cancel_right]
  exact congrArg toAdd e
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {H : Subgroup P} {s : P} (hs : s ∈ Subgroup.normalizer (H : Set P))
variable (p) in
def conjugationOnFunctions : (H → ℤ_[p]) →ₗ[ℤ_[p]] (H → ℤ_[p]) := LinearMap.funLeft ℤ_[p] ℤ_[p] (conjugationOnSubgroup hs)
omit [TopologicalSpace P] [IsTopologicalGroup P] in
theorem conjugationOnFunctions_pow_apply (j : ℕ) (E : H → ℤ_[p]) : (conjugationOnFunctions p hs ^ j) E = E ∘ (conjugationOnSubgroup hs ^ j : MulAut H) := by
  induction j generalizing E with
  | zero => rfl
  | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ']; rfl
theorem o3_cM {E : H → ℤ_[p]} (h : E ∈ HomClassModule p) : conjugationOnFunctions p hs E ∈ HomClassModule p :=
  mem_Hm_iff_continuous_additive.2 ⟨(mem_Hm_iff_continuous_additive.1 h).1.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _), fun a b => by
    show E (conjugationOnSubgroup hs (a * b)) = _
    rw [map_mul, (mem_Hm_iff_continuous_additive.1 h).2]; rfl⟩
omit [IsTopologicalGroup P] in
theorem o3_cl {l : ℕ} (sl : s ^ l ∈ H) {E : H → ℤ_[p]} (h : E ∈ HomClassModule p) : (conjugationOnFunctions p hs ^ l) E = E := by
  rw [conjugationOnFunctions_pow_apply]
  refine funext fun d => ?_
  rw [← Hm_conj_invariant h ⟨s ^ l, sl⟩ d]
  refine congrArg E (Subtype.ext ?_)
  have := conj_zpow_apply_coe H s (conjugationOnSubgroup hs) (o3_k hs) l d
  rwa [zpow_natCast, zpow_natCast] at this
omit [TopologicalSpace P] [IsTopologicalGroup P] in
theorem o3_ev (l : ℕ) (E : H → ℤ_[p]) (d : H) : (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) E d = ∑ j ∈ Finset.range l, E ((conjugationOnSubgroup hs ^ j : MulAut H) d) := by
  rw [LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => congrFun (conjugationOnFunctions_pow_apply hs j E) d
theorem o3_res {l : ℕ} (hl : l.Prime) (lp : l ≠ p) (sl : s ^ l ∈ H) (ns : s ∉ H) (oH : IsOpen (H : Set P)) :
    finrank ℤ_[p] ↥(HomClassModule p ⊓ LinearMap.ker (conjugationOnFunctions p hs - 1)) = finrank ℤ_[p] (HomClassModule (P := subgroupGeneratedWithElement hs) p) := by
  obtain ⟨u, ul⟩ := o3_u (p := p) hl lp
  have l0 : (l : ℤ_[p]) ≠ 0 := fun q => by simp [q] at ul
  have ci : Continuous (Subgroup.inclusion (o3_le hs)) := continuous_subtype_val.subtype_mk _
  have inj : Function.Injective ((LinearMap.funLeft ℤ_[p] ℤ_[p] (Subgroup.inclusion (o3_le hs))).domRestrict (HomClassModule (P := subgroupGeneratedWithElement hs) p)) :=
    (injective_iff_map_eq_zero _).2 fun E' e => Subtype.ext (funext fun x => by
      have e' : ∀ d : H, E'.1 (Subgroup.inclusion (o3_le hs) d) = 0 := fun d => congrFun e d
      obtain ⟨d, n, q⟩ := (o3_mem hs).1 x.2
      have t : E'.1 ⟨s, o3_s hs⟩ = 0 := by
        have := congrArg toAdd (map_pow (classAsMonoidHom E'.2) ⟨s, o3_s hs⟩ l)
        rw [toAdd_pow, nsmul_eq_mul] at this
        exact (mul_eq_zero.1 (this.symm.trans (e' ⟨s ^ l, sl⟩))).resolve_left l0
      have x' : x = Subgroup.inclusion (o3_le hs) d * (⟨s, o3_s hs⟩ : subgroupGeneratedWithElement hs) ^ n := Subtype.ext (by rw [q]; simp)
      have := congrArg toAdd (map_zpow (classAsMonoidHom E'.2) ⟨s, o3_s hs⟩ n)
      rw [toAdd_zpow] at this
      show E'.1 x = 0
      rw [x', (mem_Hm_iff_continuous_additive.1 E'.2).2, e' d, zero_add]
      exact this.trans (by rw [show toAdd (classAsMonoidHom E'.2 ⟨s, o3_s hs⟩) = 0 from t, smul_zero]))
  rw [← LinearMap.finrank_range_of_inj inj]
  suffices rg : HomClassModule p ⊓ LinearMap.ker (conjugationOnFunctions p hs - 1) = LinearMap.range ((LinearMap.funLeft ℤ_[p] ℤ_[p] (Subgroup.inclusion (o3_le hs))).domRestrict (HomClassModule (P := subgroupGeneratedWithElement hs) p)) by rw [rg]
  ext E
  constructor
  · rintro ⟨hE, k⟩
    have iv : ∀ d, E (conjugationOnSubgroup hs d) = E d := fun d => sub_eq_zero.1 (congrFun k d)
    obtain ⟨E', h'⟩ : ∃ E' : subgroupGeneratedWithElement hs →* Multiplicative ℤ_[p], ∀ (d : H) (m : (d : P) ∈ subgroupGeneratedWithElement hs), E' ⟨d, m⟩ = classAsMonoidHom hE d := o3_ext H s (conjugationOnSubgroup hs) (o3_k hs) l sl (prime_dvd_of_zpow_mem H s hl sl ns) (classAsMonoidHom hE) (fun d => congrArg ofAdd (iv d)) (ofAdd (u * E ⟨s ^ l, sl⟩)) (by
      rw [← ofAdd_nsmul, nsmul_eq_mul, ← mul_assoc, mul_comm _ u, ul, one_mul]; rfl)
    have oe : Topology.IsOpenEmbedding (Subgroup.inclusion (o3_le hs)) :=
      Topology.IsOpenEmbedding.of_comp _ (Subgroup.isOpen_mono (o3_le hs) oH).isOpenEmbedding_subtypeVal oH.isOpenEmbedding_subtypeVal
    have cE : Continuous E' := continuous_of_continuousAt_one E' ((oe.continuousAt_iff (x := 1)).1 (by
      rw [show E' ∘ Subgroup.inclusion (o3_le hs) = ofAdd ∘ E from funext fun d => h' d _]
      exact (continuous_ofAdd.comp (mem_Hm_iff_continuous_additive.1 hE).1).continuousAt))
    exact ⟨⟨fun x => toAdd (E' x), mem_Hm_iff_continuous_additive.2 ⟨continuous_toAdd.comp cE, fun a b => by rw [map_mul]; rfl⟩⟩, funext fun d => congrArg toAdd (h' d _)⟩
  · rintro ⟨E', rfl⟩
    refine ⟨mem_Hm_iff_continuous_additive.2 ⟨(mem_Hm_iff_continuous_additive.1 E'.2).1.comp ci, fun a b => by
      show E'.1 (Subgroup.inclusion (o3_le hs) (a * b)) = _
      rw [map_mul, (mem_Hm_iff_continuous_additive.1 E'.2).2]; rfl⟩, funext fun d => sub_eq_zero.2 ?_⟩
    exact (congrArg E'.1 (Subtype.ext rfl)).trans (Hm_conj_invariant E'.2 ⟨s, o3_s hs⟩ (Subgroup.inclusion (o3_le hs) d))
theorem o3_rank {l g₁ g₂ : ℕ} (hl : l.Prime) (lp : l ≠ p) (sl : s ^ l ∈ H) (ns : s ∉ H) (oH : IsOpen (H : Set P)) (a b : Fin g₁ → H) (a' b' : Fin g₂ → subgroupGeneratedWithElement hs)
    (u : ∀ α β, ∃! E : H → ℤ_[p], E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β) (u' : ∀ α β, ∃! E : subgroupGeneratedWithElement hs → ℤ_[p], E ∈ HomClassModule p ∧ E ∘ a' = α ∧ E ∘ b' = β) :
    finrank ℤ_[p] ↥(HomClassModule p ⊓ LinearMap.ker (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j)) + 2 * g₂ = 2 * g₁ := by
  obtain ⟨w, wl⟩ := o3_u (p := p) hl lp
  have := (o3_fr a b u).1
  rw [← (o3_fr a b u).2, ← (o3_fr a' b' u').2, ← o3_res hs hl lp sl ns oH]
  exact o3_rk (HomClassModule p) (conjugationOnFunctions p hs) l w wl (fun _ => o3_cM hs) fun _ => o3_cl hs sl
theorem o3_nz (X : Fr p) {H : Subgroup X.P} {s : X.P} (hs : s ∈ Subgroup.normalizer (H : Set X.P)) (l : ℕ) (E : H → ℤ_[p]) :
    E ∈ NormZeroClasses X H s l ↔ E ∈ HomClassModule p ⊓ LinearMap.ker (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) := by
  constructor
  · rintro ⟨h, k⟩
    refine ⟨h, funext fun d => ?_⟩
    rw [o3_ev]
    exact k (fun j => (conjugationOnSubgroup hs ^ j : MulAut H) d) fun j => by rw [pow_succ']; rfl
  · rintro ⟨h, k⟩
    refine ⟨h, fun z hz => ?_⟩
    have zj : ∀ j, z j = (conjugationOnSubgroup hs ^ j : MulAut H) (z 0) := fun j => j.rec rfl fun j ih => by
      rw [pow_succ', MulAut.mul_apply, ← ih]; exact Subtype.ext (hz j)
    rw [Finset.sum_congr rfl fun j _ => congrArg E (zj j), ← o3_ev]
    exact congrFun k (z 0)
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
