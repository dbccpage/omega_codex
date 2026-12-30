import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TwistsAndAdditivity

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.EigensectionCount
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : R.Ctx p}

theorem dec_three (X : R.Ctx p) : 3 ≤ p := by
  have h1 := X.p2
  have h2 := (Fact.out : p.Prime).two_le
  omega

theorem exists_isOpen_subgroup_pow_dvd_of_isHom {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} (hV : IsOpen (V : Set F)) {h : ℕ}
    {l : F → Fin h → ℤ_[p]} (hl : ∀ i, IsHom p V fun y => l y i) (k : ℕ) :
    ∃ W : Subgroup F, IsOpen (W : Set F) ∧ ∀ v ∈ W, ∀ i, (p : ℤ_[p]) ^ k ∣ l v i := by
  have h1 : ∀ i, l 1 i = 0 := fun i => by simpa using (hl i).2 1 V.one_mem 1 V.one_mem
  let W : Subgroup F :=
    { carrier := {v | v ∈ V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ l v i}
      one_mem' := ⟨V.one_mem, fun i => by rw [h1]; exact dvd_zero _⟩
      mul_mem' := fun {a b} ha hb => ⟨V.mul_mem ha.1 hb.1, fun i => by
        rw [show l (a * b) i = l a i + l b i from (hl i).2 a ha.1 b hb.1]
        exact dvd_add (ha.2 i) (hb.2 i)⟩
      inv_mem' := fun {a} ha => ⟨V.inv_mem ha.1, fun i => by
        have h4 : l (a⁻¹ * a) i = l a⁻¹ i + l a i := (hl i).2 a⁻¹ (V.inv_mem ha.1) a ha.1
        rw [inv_mul_cancel, h1] at h4
        rw [eq_neg_of_add_eq_zero_left h4.symm]
        exact (ha.2 i).neg_right⟩ }
  refine ⟨W, ?_, fun v hv => hv.2⟩
  have := hV.inter (isOpen_iInter_of_finite fun i => (hl i).1.isOpen_inter_preimage hV (Pn.isOpen_setOf_pow_dvd₃ k))
  convert this using 1
  ext v
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
  exact ⟨fun hv => ⟨hv.1, fun i => ⟨hv.1, hv.2 i⟩⟩, fun hv => ⟨hv.1, fun i => (hv.2 i).2⟩⟩

structure dec_S {n : ℕ} {G : GaussField₂ p n} {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    {hL : GaussFieldAbelConverse.GenOver G.FF L x0 F} (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U) (V : Subgroup X.F)
    (cc : RingAut G.CC → X.F) : Prop where
  io : A.io = G.io
  res_ : GaussFieldAbelConverse.IsRes A res
  mem : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ V
  inertiaCocycle : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)
  fac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)

variable {n : ℕ} {G : GaussField₂ p n} {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
  {hL : GaussFieldAbelConverse.GenOver G.FF L x0 F} {A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)} {res : isometricAutFixing A.H →* A.U} {V : Subgroup X.F}
  {cc : RingAut G.CC → X.F}

abbrev dec_i (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (δ : G.De) (h0 : δ.1 x0 = x0) : isometricAutFixing A.H :=
  ⟨δ.1, δ.2.1, fun a ha => Pn.ringAut_fixes_of_genOver hL δ.1 δ.2.2 h0 a (A.H_le ha)⟩

theorem dec_S.ker (S : dec_S A res V cc) (σ : isometricAutFixing A.H) : res σ = 1 ↔ ∀ a ∈ L, σ.1 a = a :=
  ((GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p G.CC (G.ext hL) A).2.2.2.2 res S.res_).2.1 σ

theorem dec_S.i1 (S : dec_S A res V cc) (δ : G.De) (h0 : δ.1 x0 = x0) : res (dec_i A δ h0) = 1 :=
  (S.ker _).mpr (Pn.ringAut_fixes_of_genOver hL δ.1 δ.2.2 h0)

theorem dec_S.one (S : dec_S A res V cc) : cc 1 = 1 := by
  have h0 := S.inertiaCocycle 1 1 1 (by simp)
  simp only [mul_one, map_one, MulAut.one_apply, OneMemClass.coe_one] at h0
  exact mul_eq_left.mp h0.symm

theorem dec_S.mul (S : dec_S A res V cc) (σ τ : isometricAutFixing A.H) (h : res σ = 1) : cc (σ.1 * τ.1) = cc σ.1 * cc τ.1 := by
  simpa using S.inertiaCocycle σ τ 1 (by rw [h]; rfl)

theorem dec_S.near (S : dec_S A res V cc) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    ∃ T, finsetAlgebraicOver A.H T ∧ ∀ σ : isometricAutFixing A.H, (∀ s ∈ T, σ.1 s = s) → cc σ.1 ∈ W := by
  obtain ⟨T, hT, e⟩ := S.fac W hW
  refine ⟨T, hT, fun σ hσ => ?_⟩
  have h1 := QuotientGroup.eq.mp (e σ 1 hσ)
  rwa [OneMemClass.coe_one, S.one, mul_one, inv_mem_iff] at h1

theorem dec_S.ev (S : dec_S A res V cc) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    G.HoldsOnOpenGaussSubgroup fun δ => δ.1 x0 = x0 ∧ cc δ.1 ∈ W := by
  classical
  obtain ⟨T, hT, e⟩ := S.near W hW
  refine ⟨insert x0 T, fun s hs => (Finset.mem_insert.mp hs).elim (fun e => e ▸ Pn.isAlgebraicOverSubfield_generator_of_genOver hL) fun hs => ?_,
    fun δ hδ => ⟨hδ x0 (Finset.mem_insert_self _ _), e (dec_i A δ (hδ x0 (Finset.mem_insert_self _ _)))
      fun s hs => hδ s (Finset.mem_insert_of_mem hs)⟩⟩
  obtain ⟨q, q0, q1, q2⟩ := hT s hs
  exact Pn.isAlgebraicOverSubfield_trans_of_genOver hL ⟨q, q0, fun n => A.H_le (q1 n), q2⟩

theorem dec_S.galoisHom_comp_cocycle (S : dec_S A res V cc) (hV : IsOpen (V : Set X.F)) {h : ℕ} {l : X.F → Fin h → ℤ_[p]}
    (hl : ∀ i, IsHom p V fun y => l y i) : G.IsContinuousHomOnOpenSubgroup fun δ => l (cc δ.1) := by
  refine ⟨{x0}, fun s hs => Finset.mem_singleton.mp hs ▸ Pn.isAlgebraicOverSubfield_generator_of_genOver hL, fun σ τ hσ hτ => funext fun i => ?_,
    fun k => ?_⟩
  · have h1 := hσ x0 (Finset.mem_singleton_self _)
    have h2 := hτ x0 (Finset.mem_singleton_self _)
    exact (congrArg (l · i) (S.mul (dec_i A σ h1) (dec_i A τ h2) (S.i1 σ h1))).trans
      ((hl i).2 _ (S.mem (dec_i A σ h1)) _ (S.mem (dec_i A τ h2)))
  · obtain ⟨W, W1, W2⟩ := exists_isOpen_subgroup_pow_dvd_of_isHom hV hl k
    exact gaussField_eventually_mono (S.ev W W1) fun δ hδ => W2 _ hδ.2

theorem dec_S.isometricAut_lies_over_res (S : dec_S A res V cc) (σ : isometricAutFixing A.H) : G.IsIsometricAutomorphismOver σ.1 (res σ : padicInertiaSubgroup p) :=
  ⟨σ.2.1, fun a => by have := S.res_ σ a; rwa [S.io] at this,
    fun k => σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_H0_le A (GaussFieldAbelConverse.GaloisRestriction.re_y_H0 A k))⟩

theorem dec_S.sol (S : dec_S A res V cc) (hV : IsOpen (V : Set X.F)) {h : ℕ} {l : X.F → Fin h → ℤ_[p]}
    (hl : ∀ i, IsHom p V fun y => l y i) {β : (Fin h → ℤ_[p]) → G.CC}
    (hβ : ∀ a, β a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (hm : ∀ a, β a ∈ G.FF)
    (hc : ∀ σ τ : isometricAutFixing A.H, β (l (cc (σ * τ).1)) = β (l (cc σ.1)) +
      G.io (chi p (res σ : padicInertiaSubgroup p)) * σ.1 (β (l (cc τ.1))))
    (h0 : ∀ k, ∑ i, β (Pi.single i 1) * G.hy (fun δ => l (cc δ.1)) i k = 0) :
    ∃ x, ∀ σ : isometricAutFixing A.H, G.io (chi p (res σ : padicInertiaSubgroup p)) * σ.1 x - x = -β (l (cc σ.1)) := by
  classical
  obtain ⟨u, T0, hT0, e⟩ := ((etaExistsUnique_holds₂ p n h G).2.1 _ (S.galoisHom_comp_cocycle hV hl)).1
  let jH : isometricAutFixing L → isometricAutFixing A.H := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (A.H_le ha)⟩
  have j1 : ∀ σ, res (jH σ) = 1 := fun σ => (S.ker _).mpr σ.2.2
  set y := ∑ i, β (Pi.single i 1) * u i with hy
  obtain ⟨N, hN, hNf, hNx⟩ := Pn.exists_normal_finite_index_fixing_finset L T0 fun s hs => by
    obtain ⟨q, q0, q1, q2⟩ := hT0 s hs
    exact ⟨q, q0, fun n => baseField_le_of_genOver hL (q1 n), q2⟩
  obtain ⟨y2, h2⟩ := Pn.coboundary_of_vanishes_on_finite_index_normal (isometricAutFixing L).subtype N (fun σ => σ.1 (-y) - (-y) + β (l (cc σ.1))) (fun σ τ => by
      have h3 := hc (jH σ) (jH τ)
      rw [j1, OneMemClass.coe_one, Pn.io_chi_one, one_mul] at h3
      change σ.1 (τ.1 (-y)) - -y + β (l (cc (jH σ * jH τ).1)) = _ + σ.1 (τ.1 (-y) - -y + β (l (cc τ.1)))
      rw [h3, map_add, map_sub]
      ring) fun σ hσ => by
    have h3 := (e (fixingAutInclusion₂ (baseField_le_of_genOver hL) σ) (hNx σ hσ)).2
    have h4 : β (l (cc σ.1)) = σ.1 y - y := by
      have h5 : ∀ i, G.io (GaussFieldAbelConverse.zc p (l (cc σ.1) i)) = σ.1 (u i) - u i + ∑ k, G.hy (fun δ => l (cc δ.1)) i k *
          G.θ k * G.zp (G.κ k (fixingAutInclusion₂ (baseField_le_of_genOver hL) σ)) := fun i => sub_eq_iff_eq_add.mp (h3 i)
      have h6 : ∑ i, (∑ k, G.hy (fun δ => l (cc δ.1)) i k * G.θ k * G.zp (G.κ k (fixingAutInclusion₂ (baseField_le_of_genOver hL) σ))) *
          β (Pi.single i 1) = 0 := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        have := congrArg (· * (G.θ k * G.zp (G.κ k (fixingAutInclusion₂ (baseField_le_of_genOver hL) σ)))) (h0 k)
        simp only [Finset.sum_mul, zero_mul] at this
        exact (Finset.sum_congr rfl fun i _ => by ring).trans this
      rw [hβ]
      simp only [h5, add_mul, Finset.sum_add_distrib, h6, add_zero, hy, map_sum, map_mul,
        σ.2.2 _ (baseField_le_of_genOver hL (hm _)), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h4, map_neg]
    ring
  obtain ⟨x, hx⟩ : ∃ x, x = -y - y2 := ⟨_, rfl⟩
  have hx1 : ∀ σ : isometricAutFixing L, σ.1 x - x = -β (l (cc σ.1)) := fun σ => by
    have := h2 σ
    simp only [Subgroup.coe_subtype] at this
    rw [hx, map_sub]
    linear_combination this
  obtain ⟨z, hz⟩ := Pn.weight_one_cocycle_is_coboundary (dec_three X) G hL A res S.res_
    (fun σ => G.io (chi p (res σ : padicInertiaSubgroup p)) * σ.1 x - x + β (l (cc σ.1))) (fun σ τ => by
      rw [hc, map_mul res, map_add, map_sub, map_mul σ.1, (S.isometricAut_lies_over_res σ).2.1, smul_chi_eq_chi]
      simp only [Subgroup.coe_mul, chi_map_mul, map_mul]
      change _ * σ.1 (τ.1 x) - x + _ = _
      ring) (fun σ hσ => by
      rw [hσ, OneMemClass.coe_one, Pn.io_chi_one, one_mul]
      linear_combination hx1 ⟨σ.1, σ.2.1, (S.ker σ).mp hσ⟩) fun ε ε0 => by
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have h5 := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (one_pos.trans hp)).le
      (inv_lt_one_of_one_lt₀ hp)).mul_const (∑ i, ‖β (Pi.single i 1)‖)
    rw [zero_mul] at h5
    obtain ⟨k, hk⟩ := (h5.eventually (gt_mem_nhds ε0)).exists
    obtain ⟨W, W1, W2⟩ := exists_isOpen_subgroup_pow_dvd_of_isHom hV hl k
    obtain ⟨T, hT, e1⟩ := S.near W W1
    obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp
      ((GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p G.CC (G.ext hL) A).2.2.2.1 ▸ Set.mem_univ x) _ ε0
    obtain ⟨O, O1, O2, O3⟩ := Pn.exists_open_nhds_subset_image_fixer G hL A res S.res_ (insert a T)
      fun s hs => (Finset.mem_insert.mp hs).elim (fun e => e ▸ ha) (hT s)
    refine ⟨O ∩ (cyclotomicNearOneSubgroup (p := p) (ε / (‖x‖ + 1)) (by positivity) : Subgroup (padicInertiaSubgroup p)), O1.inter (isOpen_cyclotomicNearOneSubgroup _ _), ⟨O2, (cyclotomicNearOneSubgroup _ _).one_mem⟩, fun v hv => ?_⟩
    obtain ⟨σ, rfl, h6⟩ := O3 v hv.1
    refine ⟨σ, rfl, (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (norm_chi_mul_map_sub_lt σ.2.1
      (h6 a (Finset.mem_insert_self _ _)) ε0 (by rwa [← dist_eq_norm]) hv.2) ?_)⟩
    refine (Fn.fn_beta_le G.io_norm hβ _ fun i => ?_).trans_lt hk
    obtain ⟨t, ht⟩ := W2 _ (e1 σ fun s hs => h6 s (Finset.mem_insert_of_mem hs)) i
    rw [ht, norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  refine ⟨x - z, fun σ => ?_⟩
  rw [map_sub]
  linear_combination hz σ

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.EigensectionCount
