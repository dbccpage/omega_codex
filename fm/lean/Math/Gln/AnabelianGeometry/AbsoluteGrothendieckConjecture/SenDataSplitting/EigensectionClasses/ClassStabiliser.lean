import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.BasisMultiplicitiesAction

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g h : ℕ} {G : GaussField₂ p g}

theorem gaussField_eventually_and {Q Q' : G.De → Prop} (h1 : G.HoldsOnOpenGaussSubgroup Q) (h2 : G.HoldsOnOpenGaussSubgroup Q') : G.HoldsOnOpenGaussSubgroup fun σ => Q σ ∧ Q' σ := by
  classical
  obtain ⟨T, hT, e⟩ := h1
  obtain ⟨T', hT', e'⟩ := h2
  exact ⟨T ∪ T', fun s hs => (Finset.mem_union.mp hs).elim (hT s) (hT' s), fun σ hσ =>
    ⟨e σ fun s hs => hσ s (Finset.mem_union_left _ hs), e' σ fun s hs => hσ s (Finset.mem_union_right _ hs)⟩⟩

theorem gaussField_eventually_mono {Q Q' : G.De → Prop} (h1 : G.HoldsOnOpenGaussSubgroup Q) (h2 : ∀ σ, Q σ → Q' σ) : G.HoldsOnOpenGaussSubgroup Q' := by
  obtain ⟨T, hT, e⟩ := h1
  exact ⟨T, hT, fun σ hσ => h2 σ (e σ hσ)⟩

theorem norm_map_sub_self_le_of_fixed {CC : Type} [NormedField CC] [IsUltrametricDist CC] {σ : RingAut CC} (hσ : ∀ a, ‖σ a‖ = ‖a‖)
    {y a : CC} (ha : σ a = a) : ‖σ y - y‖ ≤ ‖y - a‖ := by
  have e : σ y - y = σ (y - a) + -(y - a) := by rw [map_sub, ha]; ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [hσ, norm_neg, max_self])

theorem eventually_norm_map_sub_lt (y : G.CC) {ε : ℝ} (hε : 0 < ε) : G.HoldsOnOpenGaussSubgroup fun σ => ‖σ.1 y - y‖ < ε := by
  have h1 : y ∈ closure {s : G.CC | isAlgebraicOverSubfield G.FF s} := G.dense ▸ Set.mem_univ y
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp h1 ε hε
  refine ⟨{a}, fun s hs => Finset.mem_singleton.mp hs ▸ ha, fun σ hσ => ?_⟩
  exact (norm_map_sub_self_le_of_fixed σ.2.1 (hσ a (Finset.mem_singleton_self a))).trans_lt (by rwa [← dist_eq_norm])

theorem exists_pos_eqv_of_norm_sub_lt₂ {CC : Type} [NontriviallyNormedField CC] {R : ℕ} {β : (Fin h → ℤ_[p]) → CC} (hβ : Continuous β)
    (x : Fin R → CC) : ∃ ε : ℝ, 0 < ε ∧ ∀ i j a, ‖x j - x i - β a‖ < ε → Eqv β (x i) (x j) := by
  have hcl : IsClosed (Set.range β) := (isCompact_range hβ).isClosed
  have h1 : ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a, ‖x j - x i - β a‖ < ε → Eqv β (x i) (x j) := fun i j => by
    by_cases hm : x j - x i ∈ Set.range β
    · obtain ⟨a, ha⟩ := hm
      exact Eventually.of_forall fun _ _ _ => ⟨a, by rw [ha]; ring⟩
    · obtain ⟨e, e0, he⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl _ hm
      filter_upwards [Ioo_mem_nhdsGT e0] with ε hε a ha
      exact absurd ⟨a, rfl⟩ (he (show β a ∈ Metric.ball _ e by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm]
        exact ha.trans hε.2))
  obtain ⟨ε, h2, h3⟩ := ((eventually_all.mpr fun i => eventually_all.mpr (h1 i)).and self_mem_nhdsWithin).exists
  exact ⟨ε, h3, h2⟩

theorem pow_dvd_apply_of_norm_le {a : Fin h → ℤ_[p]} {k : ℕ} (ha : ‖a‖ ≤ (p : ℝ) ^ (-(k : ℤ))) (i : Fin h) : (p : ℤ_[p]) ^ k ∣ a i :=
  Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp ((norm_le_pi_norm a i).trans ha))

variable {β : (Fin h → ℤ_[p]) → G.CC}

def classStabilizer₂ (hc : holomorphicClosureProperties β) (hm : ∀ a, β a ∈ G.FF) (y : G.CC) : Subgroup G.De where
  carrier := {σ | Eqv β y (σ.1 y)}
  one_mem' := exponentEqv_refl hc y
  mul_mem' := fun {σ τ} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by
    change σ.1 (τ.1 y) = _
    rw [hb, map_add, ha, σ.2.2 _ (hm b), hc.add, add_assoc]⟩
  inv_mem' := fun {σ} ⟨a, ha⟩ => ⟨-a, σ.1.injective (by
    change σ.1 (σ.1.symm y) = _
    rw [RingEquiv.apply_symm_apply, map_add, σ.2.2 _ (hm _), ha, hc.neg]
    ring)⟩

theorem beta_PP_eq_sub {y : G.CC} {σ : G.De} (hσ : Eqv β y (σ.1 y)) : β (G.PP β y σ) = σ.1 y - y := by
  obtain ⟨a, ha⟩ := hσ
  exact Classical.epsilon_spec (p := fun a => β a = σ.1 y - y) ⟨a, by rw [ha]; ring⟩

theorem eq_of_beta_eq (hc : holomorphicClosureProperties β) (hi : ∀ a, β a = 0 → a = 0) {a b : Fin h → ℤ_[p]} (e : β a = β b) : a = b :=
  sub_eq_zero.mp (hi _ (by rw [sub_eq_add_neg, hc.add, hc.neg, e, add_neg_cancel]))

theorem PP_mul_eq_add (hc : holomorphicClosureProperties β) (hm : ∀ a, β a ∈ G.FF) (hi : ∀ a, β a = 0 → a = 0) {y : G.CC} {σ τ : G.De}
    (hσ : σ ∈ classStabilizer₂ hc hm y) (hτ : τ ∈ classStabilizer₂ hc hm y) : G.PP β y (σ * τ) = G.PP β y σ + G.PP β y τ := by
  refine eq_of_beta_eq hc hi ?_
  rw [hc.add, beta_PP_eq_sub ((classStabilizer₂ hc hm y).mul_mem hσ hτ), beta_PP_eq_sub hσ, ← σ.2.2 _ (hm (G.PP β y τ)), beta_PP_eq_sub hτ, map_sub]
  change σ.1 (τ.1 y) - y = _
  ring

theorem gHom_PP_of_stabiliser (hc : holomorphicClosureProperties β) (hm : ∀ a, β a ∈ G.FF) (hi : ∀ a, β a = 0 → a = 0) {c : ℝ} (c0 : 0 < c)
    (hl : ∀ a, c * ‖a‖ ≤ ‖β a‖) {y : G.CC} (hW : G.HoldsOnOpenGaussSubgroup (· ∈ classStabilizer₂ hc hm y)) : G.IsContinuousHomOnOpenSubgroup (G.PP β y) := by
  obtain ⟨T, hT, e⟩ := id hW
  refine ⟨T, hT, fun σ τ hσ hτ => PP_mul_eq_add hc hm hi (e σ hσ) (e τ hτ), fun k => ?_⟩
  have p0 : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  refine gaussField_eventually_mono (gaussField_eventually_and hW (eventually_norm_map_sub_lt y (mul_pos c0 p0))) fun σ hσ => pow_dvd_apply_of_norm_le ?_
  have h1 := hl (G.PP β y σ)
  rw [beta_PP_eq_sub hσ.1] at h1
  exact le_of_mul_le_mul_left (h1.trans hσ.2.le) c0

def fixingAutInclusion₂ {L : Subfield G.CC} (hL : G.FF ≤ L) (σ : isometricAutFixing L) : G.De := ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hL ha)⟩

theorem baseField_le_of_genOver {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x F) : G.FF ≤ L :=
  fun _ ha => hL.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)

theorem hom_comp_fixingAutInclusion {L : Subfield G.CC} (hL : G.FF ≤ L) {P : G.De → Fin h → ℤ_[p]} (hP : G.IsContinuousHomOnOpenSubgroup P)
    (hm : ∀ σ τ : isometricAutFixing L, P (fixingAutInclusion₂ hL σ * fixingAutInclusion₂ hL τ) = P (fixingAutInclusion₂ hL σ) + P (fixingAutInclusion₂ hL τ)) (i : Fin h) :
    GaussFieldAbelConverse.Hom L fun σ => P (fixingAutInclusion₂ hL σ) i := by
  refine ⟨fun σ τ => congrFun (hm σ τ) i, fun k => ?_⟩
  obtain ⟨-, -, -, h1⟩ := hP
  obtain ⟨T, hT, e⟩ := h1 k
  refine ⟨T, fun s hs => ?_, fun σ τ hστ => ?_⟩
  · obtain ⟨q, q0, q1, q2⟩ := hT s hs
    exact ⟨q, q0, fun n => hL (q1 n), q2⟩
  · have h2 := e (fixingAutInclusion₂ hL (σ⁻¹ * τ)) (fun s hs => by
      change σ.1.symm (τ.1 s) = s
      rw [← hστ s hs, RingEquiv.symm_apply_apply]) i
    have h3 := congrFun (hm σ (σ⁻¹ * τ)) i
    have h4 : fixingAutInclusion₂ hL σ * fixingAutInclusion₂ hL (σ⁻¹ * τ) = fixingAutInclusion₂ hL τ := Subtype.ext (by
      change (σ * (σ⁻¹ * τ)).1 = τ.1
      rw [mul_inv_cancel_left])
    rw [h4] at h3
    obtain ⟨t, ht⟩ := h2
    have h5 : PadicInt.toZModPow k ((p : ℤ_[p]) ^ k) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact Ideal.mem_span_singleton_self _
    simp only [h3, Pi.add_apply, map_add, ht, map_mul, h5, zero_mul, add_zero]

theorem gaussField_theta_ne_zero₂ (k : Fin g) : G.θ k ≠ 0 := fun h0 => by
  classical
  have := norm_le_norm_sum_gaussVariable_mul G (Pi.single k 1) k
  simp [Pi.single_apply, apply_ite, h0] at this
  linarith

theorem isKummerData_ext (hε : isCompatibleRootsOfUnity p (eps p)) {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x F) :
    isKummerData (G.ext hL) (fun n => G.io (eps p n)) G.rt fun k σ => G.κ k (fixingAutInclusion₂ (baseField_le_of_genOver hL) σ) :=
  ⟨⟨by simp [hε.1], fun h1 => hε.2.1 (G.io.injective (by simpa using h1)), fun n => by
    simp only [← map_pow, hε.2.2]⟩, fun k => ⟨(G.kum k).1, fun σ n => (G.kum k).2 (fixingAutInclusion₂ (baseField_le_of_genOver hL) σ) n⟩⟩

theorem euler_sum_beta_single_mul_hy_eq_zero (hH : EtaExistsUnique p) (hβ : ∀ a, β a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    (hm : ∀ a, β a ∈ G.FF) {y : G.CC} (hW : G.HoldsOnOpenGaussSubgroup fun σ => Eqv β y (σ.1 y)) (hP : G.IsContinuousHomOnOpenSubgroup (G.PP β y)) (k : Fin g) :
    ∑ i, β (Pi.single i 1) * G.hy (G.PP β y) i k = 0 := by
  obtain ⟨u, hu⟩ := ((hH g h G).2.1 _ hP).1
  have h1 : G.IsEtaFormOf (fun _ (_ : Fin 1) => 0) fun _ k => ∑ i, β (Pi.single i 1) * G.hy (G.PP β y) i k := by
    refine ⟨fun _ => ∑ i, β (Pi.single i 1) * u i - y, gaussField_eventually_mono (gaussField_eventually_and hu hW) fun σ hσ => ⟨fun _ k => ?_,
      fun _ => ?_⟩⟩
    · simp only [map_sum, map_mul, hσ.1.1, σ.2.2 _ (hm _)]
    · have h2 : ∑ i, β (Pi.single i 1) * (σ.1 (u i) - u i) = σ.1 y - y -
          ∑ k, (∑ i, β (Pi.single i 1) * G.hy (G.PP β y) i k) * G.θ k * G.zp (G.κ k σ) := by
        rw [← beta_PP_eq_sub hσ.2, hβ]
        simp only [← hσ.1.2, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [map_sub, map_sum, map_mul, σ.2.2 _ (hm _), map_zero]
      simp only [mul_sub, Finset.sum_sub_distrib] at h2
      linear_combination -h2
  have h3 : G.IsEtaFormOf (fun _ (_ : Fin 1) => 0) fun _ _ => 0 :=
    ⟨0, ∅, fun _ hs => absurd hs (Finset.notMem_empty _), fun σ _ => by simp⟩
  exact congrFun (congrFun ((hH g 1 G).1 _ _ _ h1 h3) 0) k

end
end AbsoluteGrothendieck.W71.Ch
