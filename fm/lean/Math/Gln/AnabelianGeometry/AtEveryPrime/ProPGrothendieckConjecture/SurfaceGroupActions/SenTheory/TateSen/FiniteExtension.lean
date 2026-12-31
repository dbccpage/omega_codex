import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.FiniteExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedOperator
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

section
variable {G E : Type} [Group G] [NormedField E] [MulSemiringAction G E]

private theorem powers_basis_of_fixed_by_stabilizer (iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) (P Z : Subgroup G) (α : E) (hZ : ∀ s, s ∈ Z ↔ s ∈ P ∧ s • α = α)
    (hO : {β | ∃ s ∈ P, s • α = β}.Finite) : ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧
    (∀ y : E, (∀ s ∈ Z, s • y = y) → ∃ c : ℕ → E, (∀ i, ∀ s ∈ P, s • c i = c i) ∧ (∀ i < n, ‖c i‖ ≤ C * ‖y‖) ∧ y = ∑ i ∈ Finset.range n, c i * α ^ i) ∧
    ∀ c : ℕ → E, (∀ i, ∀ s ∈ P, s • c i = c i) → ∑ i ∈ Finset.range n, c i * α ^ i = 0 → ∀ i < n, c i = 0 := by
  classical
  set O := hO.toFinset with hOd
  have hm : ∀ β, β ∈ O ↔ ∃ s ∈ P, s • α = β := fun β => by simp [hOd]
  have hα : α ∈ O := (hm α).2 ⟨1, P.one_mem, one_smul _ _⟩
  have hev : ∀ (s : G) (q : E[X]) (x : E), (q.map (MulSemiringAction.toRingHom G E s)).eval (s • x) = s • q.eval x := fun s q x =>
    Polynomial.eval_map_apply (MulSemiringAction.toRingHom G E s) x
  choose! r hrP hr using fun β (h : β ∈ O) => (hm β).1 h
  refine ⟨O.card, ∑ i ∈ Finset.range O.card, ∑ β ∈ O, ‖(Lagrange.basis O id β).coeff i‖, by positivity, fun y hy => ?_, fun c hc h0 i hi => ?_⟩
  · set q := Lagrange.interpolate O id (fun β => r β • y) with hq
    have hd : q.degree < O.card := Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
    have hv : ∀ s ∈ P, q.eval (s • α) = s • y := fun s hs => by
      have h1 : s • α ∈ O := (hm _).2 ⟨s, hs, rfl⟩
      have h2 := Lagrange.eval_interpolate_at_node (fun β => r β • y) (Set.injOn_id (O : Set E)) h1
      have h3 := hy (s⁻¹ * r (s • α)) ((hZ _).2 ⟨P.mul_mem (P.inv_mem hs) (hrP _ h1), by rw [mul_smul, hr _ h1, inv_smul_smul]⟩)
      rw [mul_smul, inv_smul_eq_iff] at h3
      exact h2.trans h3
    refine ⟨q.coeff, fun i s hs => ?_, fun i hi => ?_, ?_⟩
    · have : q.map (MulSemiringAction.toRingHom G E s) = q := by
        refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq O (by rwa [Polynomial.degree_map]) hd fun β hβ => ?_
        obtain ⟨t, ht, rfl⟩ := (hm β).1 hβ
        have := hev s q ((s⁻¹ * t) • α)
        rw [hv _ (P.mul_mem (P.inv_mem hs) ht), mul_smul, mul_smul, smul_inv_smul, smul_inv_smul] at this
        rw [this, hv t ht]
      have h2 := congrArg (fun f => f.coeff i) this
      simpa using h2
    · rw [hq, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
      refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ β ∈ O, ‖(Lagrange.basis O id β).coeff i‖)
        (fun _ _ => by positivity) (Finset.mem_range.2 hi)) (norm_nonneg _)))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun β _ => ?_
      rw [Polynomial.coeff_C_mul, norm_mul, iso, mul_comm]
    · have := hv 1 P.one_mem
      rw [one_smul, one_smul] at this
      rw [← this]
      by_cases h : q = 0
      · simp [h]
      · exact Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt h).2 hd) α
  · set q : E[X] := ∑ i ∈ Finset.range O.card, monomial i (c i) with hq
    have hco : ∀ j, q.coeff j = if j < O.card then c j else 0 := fun j => by
      simp [hq, Polynomial.coeff_monomial]
    have hd : q.degree < O.card := (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => by rw [hco, if_neg (by omega)]
    have : q = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero O hd fun β hβ => by
      obtain ⟨t, ht, rfl⟩ := (hm β).1 hβ
      have := congrArg (t • ·) h0
      simp only [Finset.smul_sum, smul_mul', smul_pow', smul_zero, fun i => hc i t ht] at this
      simpa [hq, Polynomial.eval_finsetSum] using this
    have h := hco i
    rw [this, if_pos hi] at h
    simpa using h.symm

private theorem smul_smul_sub_eq_of_conj_fixes {g s : G} {x : E} (h1 : (g⁻¹ * s * g) • x = x) (h2 : s • x = x) : s • (g • x - x) = g • x - x := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at h1
  rw [smul_sub, h1, h2]

private theorem eq_add_smul_neg_sub_neg {g : G} {f a V : E} (e : f - a = V - g • V) : f = a + (g • -V - -V) := by
  rw [smul_neg]; linear_combination e

private theorem splitting_of_finite_extension (iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) (P Z : Subgroup G) (α : E) (hZ : ∀ s, s ∈ Z ↔ s ∈ P ∧ s • α = α)
    (hO : {β | ∃ s ∈ P, s • α = β}.Finite) (K : ℝ) : ∃ M : ℝ, ∀ g : G, g • α = α → (∀ s ∈ P, g⁻¹ * s * g ∈ P) →
      KernelImageSplittingBound nb g (FixedElements₂ P (Set.univ : Set E)) K → KernelImageSplittingBound nb g (FixedElements₂ Z (Set.univ : Set E)) M := by
  obtain ⟨n, C, hC, h1, h2⟩ := powers_basis_of_fixed_by_stabilizer iso P Z α hZ hO
  have hs : ∀ c : ℕ → E, ∀ g : G, g • α = α → g • ∑ i ∈ Finset.range n, c i * α ^ i = ∑ i ∈ Finset.range n, g • c i * α ^ i := fun c g hg => by
    simp only [Finset.smul_sum, smul_mul', smul_pow', hg]
  have hF : ∀ c : ℕ → E, (∀ i < n, c i ∈ FixedElements₂ P (Set.univ : Set E)) → ∑ i ∈ Finset.range n, c i * α ^ i ∈ FixedElements₂ Z (Set.univ : Set E) := fun c hc =>
    ⟨trivial, fun s h => by
      rw [hs c s ((hZ s).1 h).2]
      exact Finset.sum_congr rfl fun i hi => by rw [(hc i (Finset.mem_range.1 hi)).2 s ((hZ s).1 h).1]⟩
  have hB : ∀ (c : ℕ → E) (m : ℝ), (∀ i < n, nb (c i) (K * (C * m))) → nb (∑ i ∈ Finset.range n, c i * α ^ i) ((∑ i ∈ Finset.range n, ‖α ^ i‖) * K * C * m) := fun c m hc => by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_assoc, mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hc i (Finset.mem_range.1 hi)) (norm_nonneg _)
  refine ⟨(∑ i ∈ Finset.range n, ‖α ^ i‖) * K * C, fun g hg hN hS => ⟨fun f hf m hm => ?_, fun y hy e => ?_⟩⟩
  · obtain ⟨c, hc, hn, rfl⟩ := h1 f hf.2
    choose! a ha y hy e1 e2 b1 b2 using fun i (hi : i < n) => hS.1 (c i) ⟨trivial, hc i⟩ (C * m) ((hn i hi).trans (mul_le_mul_of_nonneg_left hm hC))
    refine ⟨_, hF a ha, _, hF y hy, ?_, ?_, hB a m b1, hB y m b2⟩
    · rw [hs a g hg]
      exact Finset.sum_congr rfl fun i hi => by rw [e1 i (Finset.mem_range.1 hi)]
    · rw [hs y g hg, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [e2 i (Finset.mem_range.1 hi)]; ring
  · obtain ⟨c, hc, -, rfl⟩ := h1 y hy.2
    have hg1 : ∀ x : E, (∀ s ∈ P, s • x = x) → ∀ s ∈ P, s • (g • x - x) = g • x - x := fun x hx s h => smul_smul_sub_eq_of_conj_fixes (hx _ (hN s h)) (hx s h)
    have := h2 (fun i => g • (g • c i - c i) - (g • c i - c i)) (fun i => hg1 _ (hg1 _ (hc i))) (by
      rw [hs c g hg, ← Finset.sum_sub_distrib] at e
      simp only [← sub_mul] at e
      rw [hs (fun i => g • c i - c i) g hg, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
      simpa only [← sub_mul] using e)
    rw [hs c g hg]
    exact Finset.sum_congr rfl fun i hi => by rw [hS.2 (c i) ⟨trivial, hc i⟩ (sub_eq_zero.1 (this i (Finset.mem_range.1 hi)))]

end

section
variable {p : ℕ} [hp : Fact p.Prime]

private theorem exists_mem_openSubgroup_iff_apply_eq (U : OpenSubgroup (padicAbsGaloisGroup p)) : ∃ a : PadicAlgCl p, ∀ s, s ∈ U.1 ↔ s a = a := by
  have h1 : (fixedField U.1).fixingSubgroup = U.1 := InfiniteGalois.fixingSubgroup_fixedField ⟨U.1, U.isClosed⟩
  have : FiniteDimensional ℚ_[p] (fixedField U.1) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [h1]; exact U.isOpen)
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ_[p] (fixedField U.1)
  have h2 : ℚ_[p]⟮(a : PadicAlgCl p)⟯ = fixedField U.1 := by
    rw [← lift_adjoin_simple, ha, IntermediateField.lift_top]
  refine ⟨a, fun s => ⟨fun h => a.2 ⟨s, h⟩, fun h => ?_⟩⟩
  rw [← h1, ← h2]
  have : ℚ_[p]⟮(a : PadicAlgCl p)⟯ ≤ fixedField (MulAction.stabilizer (padicAbsGaloisGroup p) (a : PadicAlgCl p)) :=
    adjoin_simple_le_iff.2 fun g => g.2
  exact (IntermediateField.le_iff_le _ _).1 this h

open AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Arch in
private theorem tate_splitting_inertia_inf_ker_cyclotomicChar_atEveryPrime (h3 : 2 ≤ p) (l : ℕ) (γ : padicInertiaSubgroup p) (hl : 2 ≤ l) (hγ : ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ))) :
    KernelImageSplittingBound nb γ.1 (FixedElements₂ (padicInertiaSubgroup p ⊓ padicCyclotomicChar.ker) (Set.univ : Set ℂ_[p])) (p * (p * p)) := by
  obtain ⟨R, r1, r2, r3, r4, r5⟩ := AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime h3 l γ hl hγ
  have hK : ∀ x, x ∈ FixedElements₂ (padicInertiaSubgroup p ⊓ padicCyclotomicChar.ker) (Set.univ : Set ℂ_[p]) ↔ x ∈ cyclotomicTowerClosure p := fun x =>
    ⟨fun h s hs => h.2 s.1 ⟨s.2, hs⟩, fun h => ⟨trivial, fun s hs => h ⟨s, hs.1⟩ hs.2⟩⟩
  have hp3 : (2 : ℝ) ≤ p := by exact_mod_cast h3
  have hb : ∀ x : ℝ, 1 ≤ x → (p : ℝ) ^ (1 / x) ≤ p := fun x hx => by
    have := Real.rpow_le_rpow_of_exponent_le (x := p) (by linarith) (show 1 / x ≤ 1 from (div_le_one (by linarith)).2 hx)
    rwa [Real.rpow_one] at this
  have b1 := hb ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1)) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith))
  have b2 := hb ((p : ℝ) - 1) (by linarith)
  have hlI : ∀ x ∈ cyclotomicLevelClosure p l, x ∈ cyclotomicTowerClosure p := fun x hx s hs => hx s (by
    have : cyclotomicCharValue p s = 1 := congrArg Units.val (show inertiaCyclotomicChar p s = 1 from hs)
    rw [this, sub_self, norm_zero]; positivity)
  refine ⟨fun f hf m hm => ?_, fun y hy e => ?_⟩
  · have hf' := (hK f).1 hf
    obtain ⟨V, hV, e, b⟩ := r5 f hf'
    have hm' : ‖f‖ ≤ m := hm
    refine ⟨R f, (hK _).2 (hlI _ (r1 f hf')), -V, ⟨trivial, fun s hs => by rw [smul_neg, ((hK V).2 hV).2 s hs]⟩, r1 f hf' γ hγ.le, ?_, (r4 f hf').trans ?_, ?_⟩
    · exact eq_add_smul_neg_sub_neg e
    · exact mul_le_mul (b1.trans (by nlinarith)) hm' (norm_nonneg _) (by positivity)
    · show ‖-V‖ ≤ _
      rw [norm_neg]
      refine b.trans ?_
      gcongr
  · have hy' := (hK y).1 hy
    have hz : γ.1 • y - y ∈ cyclotomicLevelClosure p l := fun σ hσ => by
      refine AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.mem_closed_subgroup_of_cyclotomicChar_sub_one_le_atEveryPrime h3 ⊤ ((MulAction.stabilizer (padicAbsGaloisGroup p) (γ.1 • y - y)).comap (padicInertiaSubgroup p).subtype)
        (isClosed_eq ((continuous_padicAbsGalois_orbit _).comp continuous_subtype_val) continuous_const) le_top (fun s hs => ?_) (γ := γ) e hl hγ σ trivial hσ
      have h1 : (γ⁻¹ * s * γ).1 • y = y := hy' _ ((MonoidHom.normal_ker _).conj_mem' s hs.2 γ)
      have h2 : s.1 • y = y := hy' s hs.2
      exact smul_smul_sub_eq_of_conj_fixes (G := padicAbsGaloisGroup p) (g := γ.1) (s := s.1) h1 h2
    have h1 := r2 _ hz
    have h2 : R (γ.1 • y) = R y := (r3 y hy').trans (r1 y hy' γ hγ.le)
    rw [map_sub, h2, sub_self] at h1
    exact sub_eq_zero.1 h1.symm

end

theorem tb_holds₃_atEveryPrime : TateBound₃AtEveryPrime := by
  intro p hp h2 U
  have h3 : 2 ≤ p := by have := hp.out.two_le; omega
  obtain ⟨a, ha⟩ := exists_mem_openSubgroup_iff_apply_eq U
  have ha' : ∀ s : padicAbsGaloisGroup p, s ∈ U.1 ↔ s • (a : ℂ_[p]) = a := fun s => by
    rw [ha, padicAbsGalois_smul_coe]
    exact (UniformSpace.Completion.coe_injective (PadicAlgCl p)).eq_iff.symm
  obtain ⟨M, hM⟩ := splitting_of_finite_extension norm_padicAbsGalois_smul (padicInertiaSubgroup p ⊓ padicCyclotomicChar.ker) (U.1 ⊓ padicInertiaSubgroup p ⊓ padicCyclotomicChar.ker) (a : ℂ_[p])
    (fun s => ⟨fun h => ⟨⟨h.1.2, h.2⟩, (ha' s).1 h.1.1⟩, fun h => ⟨⟨(ha' s).2 h.2, h.1.1⟩, h.1.2⟩⟩)
    ((((minpoly ℚ_[p] a).rootSet_finite (PadicAlgCl p)).image (↑)).subset (by
      rintro _ ⟨s, -, rfl⟩
      refine ⟨s a, ?_, (padicAbsGalois_smul_coe s a).symm⟩
      rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)), Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])) (p * (p * p))
  refine ⟨M, fun ε hε => ?_⟩
  have hn : (U : Set (padicAbsGaloisGroup p)) ∩ {s | ‖(padicCyclotomicChar s : ℤ_[p]) - 1‖ < ε} ∈ 𝓝 (1 : padicAbsGaloisGroup p) :=
    (U.isOpen.inter (isOpen_lt (padicCyclotomicChar_cont.sub continuous_const).norm continuous_const)).mem_nhds ⟨U.one_mem, by simpa using hε⟩
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hn
  obtain ⟨γ, l, hγ, hl, e⟩ := AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.exists_mem_norm_cyclotomicChar_sub_one_eq_atEveryPrime (L.fixingSubgroup.comap (padicInertiaSubgroup p).subtype) (L.fixingSubgroup_isOpen.preimage continuous_subtype_val)
  have hU := hs hγ
  refine ⟨γ.1, ⟨hU.1, γ.2⟩, fun h => ?_, hU.2, hM γ.1 ((ha' _).1 hU.1) (fun s h => ⟨(padicInertiaSubgroup p).mul_mem ((padicInertiaSubgroup p).mul_mem ((padicInertiaSubgroup p).inv_mem γ.2) h.1) γ.2,
    (MonoidHom.normal_ker _).conj_mem' s h.2 γ.1⟩) (tate_splitting_inertia_inf_ker_cyclotomicChar_atEveryPrime h3 l γ hl e)⟩
  have : AbsoluteGrothendieck.SenDataFromTilt.Stmt.inertiaCyclotomicCharVal p γ = 1 := congrArg Units.val h
  rw [this, sub_self, norm_zero] at e
  have : (0 : ℝ) < (p : ℝ) ^ (-(l : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  linarith

end ProPGrothendieck.SenTheoryCharts
