import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.RelatorSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.Representatives

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
open Classical AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem map_mem_of_generators_mem (hx : PreAll α β x) {P : Type} [Group P] [Finite P] (t : F →* P) (ht : IsLocallyConstant t)
    (K : Subgroup P) (ha : ∀ i : Fin g, t (α i) ∈ K) (hb : ∀ i : Fin g, t (β i) ∈ K) (hc : ∀ c : Fin n, t (x c) ∈ K) (f : F) :
    t f ∈ K := by
  have hr : rel (fun i => t (α i)) (fun i => t (β i)) (fun c => t (x c)) = 1 := by
    rw [← AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients.gr_map_rel, hx.1, map_one]
  have hrK : rel (fun i => (⟨t (α i), ha i⟩ : K)) (fun i => ⟨t (β i), hb i⟩)
      (fun c => ⟨t (x c), hc c⟩) = 1 := by
    apply K.subtype_injective
    rw [AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients.gr_map_rel, map_one]
    exact hr
  obtain ⟨t', ⟨h1, h2, h3, h4⟩, -⟩ := hx.2 K _ _ _ hrK
  obtain ⟨t0, -, hu⟩ := hx.2 P _ _ _ hr
  have e1 := hu t ⟨ht, fun i => rfl, fun i => rfl, fun c => rfl⟩
  have e2 := hu (K.subtype.comp t') ⟨by rw [MonoidHom.coe_comp]; exact h1.comp _,
    fun i => by simp [h2], fun i => by simp [h3], fun c => by simp [h4]⟩
  have : t = K.subtype.comp t' := e1.trans e2.symm
  rw [this]; exact (t' f).2

theorem rho_lc [IsTopologicalGroup F] {U : Subgroup F} (hU : IsOpen (U : Set F)) [Finite (F ⧸ U)] :
    IsLocallyConstant (MulAction.toPermHom F (F ⧸ U)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro w
  refine ⟨⋂ v : F ⧸ U, {w' | w' • v = w • v}, ?_, by simp, ?_⟩
  · apply isOpen_iInter_of_finite
    intro v
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective v
    have e : {w' : F | w' • (s : F ⧸ U) = w • (s : F ⧸ U)} =
        (fun w' => (w' * s)⁻¹ * (w * s)) ⁻¹' (U : Set F) := by
      ext w'
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, MulAction.Quotient.smul_coe,
        QuotientGroup.eq, smul_eq_mul]
    rw [e]; exact hU.preimage (by fun_prop)
  · intro w' hw'
    ext v
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hw'
    simp [hw' v]

theorem toPermHom_pow_inv_apply_coe {U : Subgroup F} (w t : F) (j : ℕ) :
    ((MulAction.toPermHom F (F ⧸ U) w) ^ j)⁻¹ ((t : F) : F ⧸ U) = (((w ^ j)⁻¹ * t : F) : F ⧸ U) := by
  rw [← map_pow, ← map_inv]
  show (w ^ j)⁻¹ • ((t : F) : F ⧸ U) = _
  rw [MulAction.Quotient.smul_coe, smul_eq_mul]

theorem toPermHom_inv_apply_one {U : Subgroup F} (w : F) :
    (MulAction.toPermHom F (F ⧸ U) w)⁻¹ (((1 : F) : F ⧸ U)) = ((w⁻¹ : F) : F ⧸ U) := by
  have := toPermHom_pow_inv_apply_coe (U := U) w 1 1
  simpa using this

variable [IsTopologicalGroup F] [T2Space F] {U : Subgroup F} [Finite (F ⧸ U)]

theorem cusp_eq_of_coset_orbit_eq {n1 : ℕ} {cb : Fin n1 → Fin n} {tb : Fin n1 → F} (hL : ListsCuspDoubleCosets x U cb tb) {b b' : Fin n1}
    (hb : cb b = cb b') (w : F) (hw : w ∈ Subgroup.zpowers (x (cb b)))
    (h : ((w * (tb b)⁻¹ : F) : F ⧸ U) = (((tb b')⁻¹ : F) : F ⧸ U)) : b = b' := by
  rw [QuotientGroup.eq] at h
  have hu : tb b' * w * (tb b)⁻¹ ∈ U := by
    convert U.inv_mem h using 1; group
  obtain ⟨b0, -, huq⟩ := hL (cb b) (tb b')
  have e1 := huq b ⟨rfl, _, hu, w⁻¹, Subgroup.le_topologicalClosure _ ((Subgroup.zpowers _).inv_mem hw),
    by group⟩
  have e2 := huq b' ⟨hb.symm, 1, U.one_mem, 1, (Cyc _).one_mem, by simp⟩
  exact e1.trans e2.symm

theorem pow_not_mem_of_lt_relIndex (y : F) {j : ℕ} (h0 : 0 < j) (hj : j < U.relIndex (Subgroup.zpowers y)) : y ^ j ∉ U := by
  rw [AbsoluteGrothendieck.CrossedProductTowers.CP.relIndex_zpow] at hj
  intro hy
  apply Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.pos_iff_ne_zero.1 h0) hj
  rw [AbsoluteGrothendieck.CrossedProductTowers.CP.isPeriodicPt_smul_coset_iff_conj_pow_mem]; simpa using hy

theorem pow_relIndex_zpowers_mem (y : F) : y ^ U.relIndex (Subgroup.zpowers y) ∈ U := by
  have := (AbsoluteGrothendieck.CrossedProductTowers.CP.isPeriodicPt_smul_coset_iff_conj_pow_mem U y 1 _).1 (Function.isPeriodicPt_minimalPeriod _ _)
  rw [← AbsoluteGrothendieck.CrossedProductTowers.CP.relIndex_zpow] at this
  simpa using this

theorem toPermHom_pow_relIndex_inv_fixes (t y : F) :
    ((MulAction.toPermHom F (F ⧸ U) y) ^ U.relIndex (Subgroup.zpowers (t * y * t⁻¹)))⁻¹ ((t⁻¹ : F) : F ⧸ U) =
      ((t⁻¹ : F) : F ⧸ U) := by
  rw [toPermHom_pow_inv_apply_coe, QuotientGroup.eq]
  have := pow_relIndex_zpowers_mem (U := U) (t * y * t⁻¹)
  rw [conj_pow] at this
  convert this using 1; group

theorem relIndex_zpowers_pos_of_isOpen (hU : IsOpen (U : Set F)) (y : F) : 0 < U.relIndex (Subgroup.zpowers y) := by
  rw [← AbsoluteGrothendieck.CrossedProductTowers.CP.relIndex_cyc_eq_relIndex_zpowers _ U hU]; exact AbsoluteGrothendieck.CrossedProductTowers.CP.relIndex_cyc_pos U y

theorem cusp_pow_inv_coset_eq_iff {n1 : ℕ} {cb : Fin n1 → Fin n} {tb : Fin n1 → F} (hL : ListsCuspDoubleCosets x U cb tb) {b b' : Fin n1}
    (hb : cb b = cb b') {j : ℕ} (hj : j < U.relIndex (Subgroup.zpowers (tb b * x (cb b) * (tb b)⁻¹))) :
    ((MulAction.toPermHom F (F ⧸ U) (x (cb b))) ^ j)⁻¹ (((tb b)⁻¹ : F) : F ⧸ U) =
      (((tb b')⁻¹ : F) : F ⧸ U) ↔ j = 0 ∧ b = b' := by
  rw [toPermHom_pow_inv_apply_coe]
  constructor
  · intro h
    have hbb := cusp_eq_of_coset_orbit_eq hL hb _ ((Subgroup.zpowers _).inv_mem (Subgroup.npow_mem_zpowers _ j)) h
    subst hbb
    refine ⟨?_, rfl⟩
    by_contra hj0
    apply pow_not_mem_of_lt_relIndex _ (Nat.pos_of_ne_zero hj0) hj
    rw [QuotientGroup.eq] at h
    rw [conj_pow]
    convert h using 1; group
  · rintro ⟨rfl, rfl⟩; simp

end
end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
