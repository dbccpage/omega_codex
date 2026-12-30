import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.FiniteSubgroups.GeneratorBound

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V MulAction Multiplicative Subgroup Topology AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [hp : Fact p.Prime]

theorem card_orderP_classes_le_generators (sd : SubgroupCohomologyStatement) {E : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] [FirstCountableTopology E] (pr : ProP p E) {F : Subgroup E} [nF : F.Normal] (o : IsOpen (F : Set E)) (i : F.index = p)
    (tf : ∀ z ∈ F, z ^ p = 1 → z = 1) (α : E →* Multiplicative ℤ_[p]) (cα : Continuous α) {σ : E} (hσ : α σ = ofAdd 1) (h2 : H2 p (F.subgroupOf α.ker)) {t : Finset E}
    (de : Dense (Subgroup.closure (t : Set E) : Set E)) {b : E} (nb : b ∉ F) (b1 : b ^ p = 1) {m : ℕ} (s : Fin m → E) (s1 : ∀ a, s a ^ p = 1 ∧ b⁻¹ * s a ∈ F)
    (nc : ∀ a a', a ≠ a' → ¬ IsConj (s a) (s a')) : m ≤ t.card := by
  classical
  have kp : ∀ c : E, c ^ p = 1 → c ∈ α.ker := fun c e => padicInt_torsionFree_multiplicative hp.1.ne_zero (by rw [← map_pow, e, map_one])
  have := profinite_of_isClosed₃ (U := α.ker) ((isClosed_singleton (x := (1 : Multiplicative ℤ_[p]))).preimage cα)
  have : FirstCountableTopology α.ker := Topology.IsInducing.subtypeVal.firstCountableTopology
  have oF : IsOpen (F.subgroupOf α.ker : Set α.ker) := o.preimage continuous_subtype_val
  have iF : (F.subgroupOf α.ker).index = p := by
    rcases (Nat.dvd_prime hp.1).1 (i ▸ relIndex_dvd_index_of_normal F α.ker) with h | h
    · exact absurd (relIndex_eq_one.1 h (kp b b1)) nb
    · exact h
  have tF : ∀ z ∈ F.subgroupOf α.ker, z ^ p = 1 → z = 1 := fun z m e => Subtype.ext (tf z.1 m (congrArg Subtype.val e))
  have sep : ∀ x : Fin m × Fin m, ∃ O : Subgroup E, IsOpen (O : Set E) ∧ O.Normal ∧ (x.1 ≠ x.2 → ∀ w ∈ O, ∀ g, g * s x.1 * g⁻¹ ≠ s x.2 * w) := fun x => by
    by_cases q : x.1 = x.2
    · exact ⟨⊤, isOpen_univ, inferInstance, fun h => absurd q h⟩
    · obtain ⟨O, oo, no, l⟩ := exists_open_normal_subset₂ ((isCompact_range (f := fun g => g * s x.1 * g⁻¹) (by fun_prop)).isClosed.isOpen_compl.preimage (continuous_const_mul (s x.2))) (by simpa using nc _ _ q)
      exact ⟨O, oo, no, fun _ w hw g e => l hw ⟨g, e⟩⟩
  choose O oO nO hO using sep
  have oOO : IsOpen ((⨅ x, O x : Subgroup E) : Set E) := by rw [coe_iInf]; exact isOpen_iInter_of_finite oO
  have nOO : (⨅ x, O x).Normal := normal_iInf_normal nO
  have hOO : ∀ a a', IsConj (s a : E ⧸ ⨅ x, O x) (s a' : E ⧸ ⨅ x, O x) ↔ a = a' := fun a a' => ⟨fun w => by_contra fun q =>
    (QuotientGroup.mk_surjective.exists.1 (isConj_iff.1 w)).elim fun g r => hO (a, a') q _ (mem_iInf.1 (QuotientGroup.eq.1 r.symm) (a, a')) g (by group), fun q => q ▸ .refl _⟩
  generalize (⨅ x, O x) = OO at oOO nOO hOO
  have := QuotientGroup.discreteTopology oOO
  have cjO : ∀ (a : Fin m) (g c : E), IsConj (s a : E ⧸ OO) ((g * c * g⁻¹ : E) : E ⧸ OO) ↔ IsConj (s a : E ⧸ OO) (c : E ⧸ OO) := fun a g c => by
    have q : IsConj (c : E ⧸ OO) ((g * c * g⁻¹ : E) : E ⧸ OO) := isConj_iff.2 ⟨(g : E ⧸ OO), rfl⟩
    exact ⟨fun h => h.trans q.symm, fun h => h.trans q⟩
  have hχ : ∀ a, ∃ χ : α.ker →* Multiplicative (ZMod p), Continuous χ ∧ ∀ c : α.ker, c ^ p = 1 → (⟨b, kp b b1⟩ : α.ker)⁻¹ * c ∈ F.subgroupOf α.ker →
      (χ c).toAdd = if IsConj (s a : E ⧸ OO) (c.1 : E ⧸ OO) then 1 else 0 := fun a =>
    exists_form_eq_invariant_function sd (pro_sub pr _) oF iF h2 tF (b := ⟨b, kp b b1⟩) nb (Subtype.ext b1) (fun c => if IsConj (s a : E ⧸ OO) (c.1 : E ⧸ OO) then 1 else 0)
      (((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_subtype_val)).comp fun z : E ⧸ OO => if IsConj (s a : E ⧸ OO) z then (1 : ZMod p) else 0)
      fun g c => if_congr (cjO a g.1 c.1) rfl rfl
  choose χ cχ eχ using hχ
  have hU : ∀ a, ∃ U : Subgroup E, IsOpen (U : Set E) ∧ U.Normal ∧ ∀ u : α.ker, u.1 ∈ U → χ a u = 1 := fun a => by
    obtain ⟨W, w, e⟩ := isOpen_induced_iff.1 ((isOpen_discrete {1}).preimage (cχ a))
    obtain ⟨U, oU, nU, l⟩ := exists_open_normal_subset₂ w (e.ge (χ a).map_one)
    exact ⟨U, oU, nU, fun u hu => e.le (l hu)⟩
  choose U oU nU hU using hU
  have oUU : IsOpen ((⨅ x, U x : Subgroup E) : Set E) := by rw [coe_iInf]; exact isOpen_iInter_of_finite oU
  have nUU : (⨅ x, U x).Normal := normal_iInf_normal nU
  have := finiteDimensional_kernelFormsModPKilling (U := ⨅ x, U x) cα oUU
  have hS : ∀ c : {c : α.ker // c ^ p = 1 ∧ b⁻¹ * c.1 ∈ F}, (MulAut.conjNormal σ c.1 : α.ker) ^ p = 1 ∧ b⁻¹ * (MulAut.conjNormal σ c.1 : α.ker).1 ∈ F := fun c =>
    ⟨by rw [← map_pow, c.2.1, map_one], by
      rw [MulAut.conjNormal_apply]
      exact QuotientGroup.eq.1 ((QuotientGroup.eq.2 c.2.2).trans (by simp [d1_cm i (σ : E ⧸ F)]))⟩
  refine (le_finrank_inf_ker (mxT α σ - 1) (LinearMap.funLeft (ZMod p) (ZMod p) (Subtype.val : {c : α.ker // c ^ p = 1 ∧ b⁻¹ * c.1 ∈ F} → α.ker)) (kernelFormsModPKilling α (⨅ x, U x)) (fun f => sub_one_mem_kernelFormsModPKilling)
    (fun f _ e => funext fun c => ?_) (fun a x => (χ a x).toAdd) (fun a => ⟨fun x y => by show (χ a (x * y)).toAdd = (χ a x).toAdd + (χ a y).toAdd; rw [map_mul, toAdd_mul], fun u hu => hU a u (mem_iInf.1 hu a)⟩) (fun a => funext fun c => ?_) fun c e => funext fun a' => ?_).trans
    (finrank_invariant_kernelForms_le_card pr cα hσ oUU de)
  · rw [LinearMap.funLeft_apply, mxT_sub, show f c.1 = 0 from congrFun e c, show f (MulAut.conjNormal σ c.1) = 0 from congrFun e ⟨_, hS c⟩, sub_zero]; rfl
  · rw [LinearMap.funLeft_apply, mxT_sub, eχ a _ (hS c).1 (hS c).2, eχ a _ c.2.1 c.2.2, MulAut.conjNormal_apply, if_congr (cjO a σ c.1.1) rfl rfl, sub_self]; rfl
  · have e1 := congrFun e ⟨⟨s a', kp _ (s1 a').1⟩, Subtype.ext (s1 a').1, (s1 a').2⟩
    rw [LinearMap.funLeft_apply, Finset.sum_apply] at e1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1
    rw [Finset.sum_eq_single a' (fun a _ n => by rw [eχ a _ (Subtype.ext (s1 a').1) (s1 a').2, if_neg (fun w => n ((hOO _ _).1 w)), mul_zero]) (fun n => absurd (Finset.mem_univ _) n),
      eχ a' _ (Subtype.ext (s1 a').1) (s1 a').2, if_pos ((hOO _ _).2 rfl), mul_one] at e1
    exact e1
end ProPGrothendieck.SO.D
