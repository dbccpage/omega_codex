import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.TwistedClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.CrossedHomsOffWalls

namespace AbsoluteGrothendieck.CrossedProductTowers.WeightSum₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_of_prod_ofFn_mem_of_others_mem {G : Type} [Group G] (S : Subgroup G) : ∀ (n : ℕ) (x : Fin n → G) (j : Fin n),
    (∀ c, c ≠ j → x c ∈ S) → (List.ofFn x).prod ∈ S → x j ∈ S := by
  intro n
  induction n with
  | zero => exact fun _ j => j.elim0
  | succ n ih =>
    intro x j h hp
    rw [List.ofFn_succ, List.prod_cons] at hp
    induction j using Fin.cases with
    | zero =>
      refine (S.mul_mem_cancel_right (list_prod_mem fun y hy => ?_)).1 hp
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
      exact h _ (Fin.succ_ne_zero i)
    | succ j =>
      exact ih _ j (fun c hc => h _ fun e => hc (Fin.succ_injective _ e))
        ((S.mul_mem_cancel_left (h 0 (Fin.succ_ne_zero j).symm)).1 hp)

variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {n : ℕ} {α β : Fin 0 → F}
  {x : Fin n → F} {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ}

theorem crossedHom_eq_zero_of_vanish_at_cusps (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p ⊤ ψ) (j : Fin n)
    (h : ∀ c, c ≠ j → φ (iso0_t (x c)) = 0) : φ = 0 := by
  have h1 : φ 1 = 0 := by
    have := hφ.2 1 1
    simp only [mul_one, map_one, Units.val_one, one_mul] at this
    linear_combination -this
  let S : Subgroup F :=
    { carrier := {z | φ (iso0_t z) = 0}
      one_mem' := h1
      mul_mem' := fun {a b} ha hb => by
        show φ (iso0_t a * iso0_t b) = 0
        rw [hφ.2, ha, hb, mul_zero, add_zero]
      inv_mem' := fun {a} ha => by
        have := hφ.2 (iso0_t a)⁻¹ (iso0_t a)
        rw [inv_mul_cancel, h1, ha, mul_zero, add_zero] at this
        exact this.symm }
  have hx : ∀ c, x c ∈ S := fun c => by
    by_cases hc : c = j
    · refine hc ▸ mem_of_prod_ofFn_mem_of_others_mem S n x j h ?_
      have := hyp.2.1.2.2.1
      rw [rel, List.ofFn_zero, List.prod_nil, one_mul] at this
      rw [this]
      exact S.one_mem
    · exact h c hc
  have hc : IsClosed (S : Set F) := isClosed_eq (hφ.1.comp (continuous_id.subtype_mk _)) continuous_const
  funext z
  have h2 := ProfiniteGrp.closedSubgroup_eq_sInf_open (G := F) ⟨S, hc⟩
  have h3 : (z : F) ∈ S := by
    refine (le_of_eq h2.symm) (Subgroup.mem_sInf.2 fun W hW => ?_)
    haveI : Finite (F ⧸ W) := W.quotient_finite_of_isOpen hW.1
    haveI : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    obtain ⟨s, hs, h4⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.exists_mem_coset_of_generators_mem p hyp.1.2.2.1 hyp.2.1 S (fun i => i.elim0) (fun i => i.elim0) hx
      W.normalCore (W.normalCore.isOpen_of_isClosed_of_finiteIndex
        (W.normalCore_isClosed (W.isClosed_of_isOpen hW.1))) z
    exact (W.mul_mem_cancel_left (inv_mem (hW.2 hs))).1 (W.normalCore_le h4)
  exact h3

theorem card_add_card_succ_le_of_vanish_at_cusps (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) {ι : Type} [Fintype ι] (φ : ι → (⊤ : Subgroup F) → ℂ_[p])
    (hZ : ∀ i, φ i ∈ crossedHomSubmodule p ⊤ ψ) (hl : LinearIndependent ℂ_[p] φ) (U : Finset (Fin n)) (j : Fin n) (hj : j ∉ U)
    (h0 : ∀ i, ∀ c ∈ U, φ i (iso0_t (x c)) = 0) : Fintype.card ι + U.card + 1 ≤ n := by
  classical
  have h1 : LinearIndependent ℂ_[p] fun i (c : ↥(insert j U)ᶜ) => φ i (iso0_t (x c)) := by
    rw [Fintype.linearIndependent_iff] at hl ⊢
    intro a ha
    refine hl a (crossedHom_eq_zero_of_vanish_at_cusps hyp (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hZ i)) j fun c hc => ?_)
    by_cases hU : c ∈ U
    · simp [h0 _ c hU]
    · simpa using congrFun ha ⟨c, by simp [hc, hU]⟩
  have h2 := h1.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_compl, Finset.card_insert_of_notMem hj,
    Fintype.card_fin] at h2
  have h3 := (insert j U).card_le_univ
  rw [Finset.card_insert_of_notMem hj, Fintype.card_fin] at h3
  omega

open Classical in
theorem sum_weights_bounds (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hW : OnlyWeightsZeroOne p ρ) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ)
    (hψ : IsPPowerOrderChar p ⊤ ψ) {r : ℕ} {ks : Fin r → ℤ} (h : HasCohomologyWeights p ρ ⊤ ψ r ks) :
    (ψ = 1 → ∑ i, ks i = n - 1) ∧ (ψ ≠ 1 →
      ((Finset.univ.filter fun c => ψ ⟨x c, Subgroup.mem_top _⟩ = 1).card : ℤ) ≤ ∑ i, ks i ∧ ∑ i, ks i ≤ n - 2) := by
  obtain ⟨H, hH, hH0, -, φ, hZ, hli, hsp, htw⟩ := h
  set U := characterKerInAmbient ⊤ ψ
  have hUo : IsOpen (U : Set F) := characterKerInAmbient_open isOpen_univ hψ.1
  have hNU := characterKerInAmbient_normal ⊤ ψ
  have hUn : U.Normal := ⟨fun u hu v => hNU v (Subgroup.mem_top v) u hu⟩
  have hU : ∀ z : F, z ∈ U ↔ ψ (iso0_t z) = 1 := fun z => characterKerInAmbient_mem ⊤ ψ (iso0_t z)
  have hB : ∀ f ∈ coboundarySubmodule p ⊤ ψ, ∀ z ∈ U, f (iso0_t z) = 0 := fun f hf z hz => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    simp [(hU z).1 hz]
  have hnB : ∀ i, φ i ∉ coboundarySubmodule p ⊤ ψ := fun i hi => by
    have := congrFun (hli (Pi.single i 1) (by simpa [Pi.single_apply] using hi)) i
    simp at this
  have heig : ∀ i, isCyclotomicEigenHom p ρ U H (ks i) fun u => φ i (iso0_t u) := fun i => by
    refine ⟨⟨(hZ i).1.comp (continuous_subtype_val.subtype_mk _), fun u v => ?_⟩, fun σ hσ u _ => ?_⟩
    · have := (hZ i).2 (iso0_t u) (iso0_t v)
      rwa [(hU u).1 u.2, Units.val_one, one_mul] at this
    · have := hB _ (htw σ hσ i) u u.2
      rw [twistedEquivarianceDefect, dif_pos (Subgroup.mem_top _), sub_eq_zero] at this
      exact this
  have h01 : ∀ i, ks i = 0 ∨ ks i = 1 := fun i => hW U H _ _ hUo hH hH0 (fun h0 => hnB i
    (((crossedHom_restriction_iso_psiPart p F ⊤ U le_top isOpen_univ hUo hNU ψ hψ fun u => (hU u).1 u.2).1 _ (hZ i)).1
      fun u => congrFun h0 u)) (heig i)
  have hv : ∀ i, ks i = 0 → ∀ c, x c ∈ U → φ i (iso0_t (x c)) = 0 := by
    intro i hi c hc
    choose e he he1 _ using hyp.2.2
    obtain ⟨HL, hHL, hL0, hL⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.loc_main_of p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) H0 F ρ 0 n α β x hyp e he he1
      U hUn hUo
    refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_of_ne_two hyp.1.1) (H ⊓ HL) (hH.inter hHL) 1 one_ne_zero _ fun σ hσ => ?_
    obtain ⟨s, hs, h1⟩ := (hL ⟨σ, hH0 hσ.1⟩ hσ.2).2 c
    have hle : ∀ a, e c a ∈ U := fun a => PadicInt.denseRange_natCast.induction_on
      (p := fun a => e c (Multiplicative.ofAdd a) ∈ U) a.toAdd
      ((U.isClosed_of_isOpen hUo).preimage ((he c).comp continuous_ofAdd)) fun m => by
        rw [← nsmul_one, ofAdd_nsmul, map_pow, he1]; exact pow_mem hc _
    obtain ⟨⟨k1, k2⟩, k3⟩ := heig i
    have h2 : ∀ a : ℤ_[p], φ i (iso0_t (e c (Multiplicative.ofAdd a))) =
        (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι a * φ i (iso0_t (x c)) := by
      intro a
      refine congrFun (PadicInt.denseRange_natCast.equalizer
        (k1.comp (((he c).comp continuous_ofAdd).subtype_mk fun a => hle _))
        ((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.mul continuous_const) (funext fun m => ?_)) a
      show φ i (iso0_t (e c _)) = _ * _
      induction m with
      | zero => simpa using k2 1 1
      | succ m ih =>
        have := k2 ⟨_, hle (Multiplicative.ofAdd (m : ℤ_[p]))⟩ ⟨_, hc⟩
        rw [Nat.cast_succ, ofAdd_add, map_mul, he1, map_add, map_one, add_mul, one_mul, ← ih]
        exact this
    have h3 := h1 1
    rw [he1, mul_one] at h3
    have h4 := k3 ⟨σ, hH0 hσ.1⟩ hσ.1 ⟨_, hc⟩ (h3 ▸ mul_mem (mul_mem hs (hle _)) (inv_mem hs))
    have h5 := k2 (⟨s, hs⟩ * ⟨_, hle (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ))⟩) (⟨s, hs⟩ : U)⁻¹
    have h6 := k2 ⟨s, hs⟩ (⟨s, hs⟩ : U)⁻¹
    have h7 := k2 1 1
    have h8 := k2 ⟨s, hs⟩ ⟨_, hle (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ))⟩
    rw [mul_inv_cancel] at h6
    rw [mul_one] at h7
    simp only [hi, zpow_zero, Units.val_one, map_one, one_mul, h3] at h4
    rw [chiPow_eq, zpow_one, ← h2, ← h4]
    refine h5.trans ?_
    linear_combination h8 - h6 - h7
  have hsum : ∑ i, ks i = r - Fintype.card {i // ks i = 0} := by
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) fun i _ => by rcases h01 i with h | h <;> simp [h]]
    simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hyp.2.1.1; omega⟩
  let b : (⊤ : Subgroup F) → ℂ_[p] := fun v => (ψ v : ℂ_[p]) - 1
  have hlow : ∀ S : Submodule ℂ_[p] ((⊤ : Subgroup F) → ℂ_[p]), FiniteDimensional ℂ_[p] S →
      crossedHomSubmodule p ⊤ ψ ≤ S → m ≤ Module.finrank ℂ_[p] S := fun S _ hS => by
    choose f hf hf2 using fun j : Fin (0 + 0 + m) =>
      AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂.cross_exists (iso0_free p hyp.2.1) ψ hψ (Pi.single j 1)
    have h1 : LinearIndependent ℂ_[p] fun j => (⟨f j, hS (hf j)⟩ : S) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha j
      simpa [hf2, Pi.single_apply] using congrFun (congrArg Subtype.val ha) (iso0_gen α β x (iso0_eq 0 m j))
    simpa using h1.fintype_card_le_finrank
  have hφli : LinearIndependent ℂ_[p] φ := Fintype.linearIndependent_iff.2 fun a ha =>
    congrFun (hli a (ha ▸ Submodule.zero_mem _))
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · subst h1
    have h2 : IsEmpty {i // ks i = 0} := ⟨fun i => hφli.ne_zero i.1 (crossedHom_eq_zero_of_vanish_at_cusps hyp (hZ i) 0 fun c _ =>
      hv i i.2 c ((hU _).2 rfl))⟩
    have h3 := card_add_card_succ_le_of_vanish_at_cusps hyp φ hZ hφli ∅ 0 (by simp) (by simp)
    have h4 := hlow (Submodule.span ℂ_[p] (Set.range φ)) (FiniteDimensional.span_of_finite _ (Set.finite_range _)) fun f hf => by
      obtain ⟨a, ha⟩ := hsp f hf
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ha
      have : f = ∑ i, a i • φ i := by
        rw [← sub_eq_zero, ← ht]
        funext v
        simp
      exact this ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [finrank_span_eq_card hφli] at h4
    simp only [Fintype.card_fin, Finset.card_empty] at h3 h4
    rw [hsum, Fintype.card_eq_zero]
    omega
  have hbZ : b ∈ crossedHomSubmodule p ⊤ ψ := ⟨((hψ.1.comp Units.val).continuous).sub continuous_const, fun v w => by
    simp only [b, map_mul, Units.val_mul]; ring⟩
  have hb0 : b ≠ 0 := fun h2 => h1 (MonoidHom.ext fun v => Units.ext (sub_eq_zero.1 (congrFun h2 v)))
  obtain ⟨j, hj⟩ : ∃ j, x j ∉ U := by
    by_contra h2
    push Not at h2
    exact hb0 (crossedHom_eq_zero_of_vanish_at_cusps hyp hbZ 0 fun c _ => by simp [b, (hU _).1 (h2 c)])
  let Φ : Option (Fin r) → (⊤ : Subgroup F) → ℂ_[p] := fun o => o.elim b φ
  have hΦ : LinearIndependent ℂ_[p] Φ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fintype.sum_option] at ha
    have h2 := hli (fun i => a (some i)) (by
      rw [show ∑ i, a (some i) • φ i = -(a none • b) from eq_neg_of_add_eq_zero_right ha]
      exact neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    have h3 : ∀ i, a (some i) = 0 := congrFun h2
    simp only [h3, zero_smul, Finset.sum_const_zero, add_zero] at ha
    rintro (_ | i)
    exacts [(smul_eq_zero.1 ha).resolve_right hb0, h3 i]
  have hΦZ : ∀ o, Φ o ∈ crossedHomSubmodule p ⊤ ψ := by rintro (_ | i); exacts [hbZ, hZ i]
  have h3 := card_add_card_succ_le_of_vanish_at_cusps hyp Φ hΦZ hΦ ∅ 0 (by simp) (by simp)
  have h4 := hlow (Submodule.span ℂ_[p] (Set.range Φ)) (FiniteDimensional.span_of_finite _ (Set.finite_range _)) fun f hf => by
    obtain ⟨a, ha⟩ := hsp f hf
    rw [← sub_add_cancel f (∑ i, a i • φ i)]
    exact add_mem (Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self (f := Φ) none)) ha)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨some i, rfl⟩))
  rw [finrank_span_eq_card hΦ] at h4
  have h5 := card_add_card_succ_le_of_vanish_at_cusps hyp (Φ ∘ Option.map (Subtype.val : {i // ks i = 0} → _)) (fun _ => hΦZ _)
    (hΦ.comp _ (Option.map_injective Subtype.val_injective))
    (Finset.univ.filter fun c => ψ ⟨x c, Subgroup.mem_top _⟩ = 1) j
    (fun h => hj ((hU _).2 (Finset.mem_filter.1 h).2)) (by
      rintro (_ | i) c hc
      · exact sub_eq_zero.2 (congrArg Units.val (Finset.mem_filter.1 hc).2)
      · exact hv i i.2 c ((hU _).2 (Finset.mem_filter.1 hc).2))
  simp only [Fintype.card_option, Fintype.card_fin, Finset.card_empty] at h3 h4 h5
  rw [hsum]
  omega

end
end AbsoluteGrothendieck.CrossedProductTowers.WeightSum₂
