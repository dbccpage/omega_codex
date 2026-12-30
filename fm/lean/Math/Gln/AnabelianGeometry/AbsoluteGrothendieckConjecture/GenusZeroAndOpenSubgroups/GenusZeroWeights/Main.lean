import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroWeights.LaminarFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroWeights.ProcyclicFamilies

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.LaminarFamilyFunctions
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def fin0_red (m : ℕ) : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ m)) :=
  AddMonoidHom.toMultiplicative (PadicInt.toZModPow m : ℤ_[p] →+* ZMod (p ^ m)).toAddMonoidHom

theorem fin0_red_lc {F : Type} [Group F] [TopologicalSpace F] (m : ℕ)
    (T : F →* Multiplicative ℤ_[p]) (hT : Continuous T) :
    IsLocallyConstant ((fin0_red p m).comp T) := by
  have h : IsLocallyConstant (fun z => PadicInt.toZModPow m (Multiplicative.toAdd (T z))) :=
    ((IsLocallyConstant.iff_continuous _).2 (AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound.toZMod_cont m)).comp_continuous
      (continuous_toAdd.comp hT)
  exact h.comp Multiplicative.ofAdd

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {ρ : H0 →* MulAut F} {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
  (b0 : Fin n) {N : ℕ} (y : Fin N → F) (J : Fin N → Finset (Fin n)) (u : Fin N → ℤ_[p]ˣ)

theorem fin0_val (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hg : g = 0)
    (hcl : ∀ c l, IsHom p ⊤ l → l (y c) = (u c : ℤ_[p]) * ∑ b ∈ J c, l (x b))
    (hJ0 : ∀ c, b0 ∉ J c)
    (e : Fin N → Multiplicative ℤ_[p] →* F) (he : ∀ c, Continuous (e c))
    (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = y c)
    (Q1 Q2 : Dist p F) (hQ1 : IsMomentDistribution p ρ 1 Q1) (hQ2 : IsMomentDistribution p ρ 2 Q2) (κ : Fin N → Dist p ℤ_[p])
    (hκ : ∀ (f : LocallyConstant F ℂ_[p]) (h : Fin N → LocallyConstant ℤ_[p] ℂ_[p]),
      (∀ s z, f (s * z * s⁻¹) = f z) → (∀ c a, h c a = f (e c (Multiplicative.ofAdd a))) →
      (Q2 - Q1) f = f 1 * (Q2 - Q1) 1 + ∑ c, κ c (h c))
    (hQone : (Q2 - Q1) 1 = 0) (m : ℕ) (χ : AddChar (ZMod (p ^ m)) ℂ_[p])
    (t : Fin n → ZMod (p ^ m)) :
    ∃ M : ℕ, ∑ c, κ c (levelAddChar p m χ (PadicInt.toZModPow m (u c : ℤ_[p]) * ∑ b ∈ J c, t b)) = M ∧
      ∀ i j, (∀ b, b ≠ i → b ≠ j → b ≠ b0 → t b = 0) →
        (b0 ≠ i → b0 ≠ j → ∑ b ∈ Finset.univ.erase b0, t b = 0) → M = 0 := by
  classical
  obtain ⟨tt, htt0, htt⟩ : ∃ tt : Fin n → ℤ_[p],
      tt b0 = ∑ b' ∈ Finset.univ.erase b0, (((t b').val : ℕ) : ℤ_[p]) ∧
      ∀ b, b ≠ b0 → tt b = -(((t b).val : ℕ) : ℤ_[p]) :=
    ⟨fun b => if b = b0 then ∑ b' ∈ Finset.univ.erase b0, (((t b').val : ℕ) : ℤ_[p])
      else -(((t b).val : ℕ) : ℤ_[p]), if_pos rfl, fun b hb => if_neg hb⟩
  have hsum : ∑ b, tt b = 0 := by
    rw [← Finset.add_sum_erase Finset.univ tt (Finset.mem_univ b0), htt0,
      Finset.sum_congr rfl fun b hb => htt b (Finset.ne_of_mem_erase hb), Finset.sum_neg_distrib,
      add_neg_cancel]
  obtain ⟨T, hT, hTx⟩ := fin0_hom p hyp.2.1 tt hsum
  obtain ⟨ψ, hψd⟩ : ∃ ψ, ψ = (fin0_red p m).comp T := ⟨_, rfl⟩
  have hψ : IsLocallyConstant ψ := hψd ▸ fin0_red_lc p m T hT
  have hψv : ∀ z, Multiplicative.toAdd (ψ z) = PadicInt.toZModPow m (Multiplicative.toAdd (T z)) :=
    fun z => by rw [hψd]; rfl
  have hx1 : ∀ b, b ≠ b0 → Multiplicative.toAdd (ψ (x b)) = - t b := by
    intro b hb
    rw [hψv, hTx, toAdd_ofAdd, htt b hb, map_neg, map_natCast, ZMod.natCast_zmod_val]
  have hx0 : Multiplicative.toAdd (ψ (x b0)) = ∑ b ∈ Finset.univ.erase b0, t b := by
    rw [hψv, hTx, toAdd_ofAdd, htt0, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_natCast, ZMod.natCast_zmod_val]
  have hy : ∀ c, Multiplicative.toAdd (ψ (y c)) =
      - (PadicInt.toZModPow m (u c : ℤ_[p]) * ∑ b ∈ J c, t b) := by
    intro c
    have h := hcl c _ (ActionOnDouble.phi_homOf p T hT)
    beta_reduce at h
    rw [hψv, h, map_mul, map_sum, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← hψv]
    exact hx1 b fun h => hJ0 c (h ▸ hb)
  obtain ⟨M, hM, hM0⟩ := moment_difference_inverseCharacterFunction p (vanishingOfLocalVanishing_holds₂ p) (eigenhomKillsCusps_holds p) (two_main p) (CharacterAverageTrace.momentEqIndexMulDistribution_holds p) hyp hg
    Q1 Q2 hQ1 hQ2 m χ ψ hψ
  refine ⟨M, ?_, fun i j h1 h2 => hM0 i j fun b hbi hbj => ?_⟩
  · rw [← hM, hκ (inverseCharacterFunction p m χ ψ hψ)
      (fun c => levelAddChar p m χ (PadicInt.toZModPow m (u c : ℤ_[p]) * ∑ b ∈ J c, t b)), hQone,
      mul_zero, zero_add]
    · intro s z
      have h1 : ψ (s * z * s⁻¹) = ψ z := by
        rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
      show χ (-(Multiplicative.toAdd (ψ (s * z * s⁻¹)))) = χ (-(Multiplicative.toAdd (ψ z)))
      rw [h1]
    · intro c a
      show χ _ = χ _
      rw [toAdd_map_padic_power p m ψ hψ (e c) (he c), he1, hy, neg_mul, neg_neg]
  · apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    by_cases hb : b = b0
    · rw [hb, hx0]
      exact h2 (hb ▸ hbi) (hb ▸ hbj)
    · rw [hx1 b hb, h1 b hbi hbj hb, neg_zero]

theorem fin0_ind (hBUN : LaminarFamilySingletons p) (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hg : g = 0)
    (hZ : GaloisEigenclassElements p ρ ⊆ Cusp y) (hmax : ∀ c, MaxCyc (y c))
    (hcl : ∀ c l, IsHom p ⊤ l → l (y c) = (u c : ℤ_[p]) * ∑ b ∈ J c, l (x b))
    (hJ0 : ∀ c, b0 ∉ J c) (hJn : ∀ c, (J c).Nonempty) (hJi : Function.Injective J)
    (hJs : ∀ b, b ≠ b0 → ∃ c, J c = {b})
    (hJl : ∀ c c', J c ⊆ J c' ∨ J c' ⊆ J c ∨ Disjoint (J c) (J c'))
    (Q1 Q2 : Dist p F) (hQ1 : IsMomentDistribution p ρ 1 Q1) (hQ2 : IsMomentDistribution p ρ 2 Q2) (V : Subgroup F)
    (hVn : V.Normal) (hVo : IsOpen (V : Set F)) (f : LocallyConstant F ℂ_[p])
    (hf : IsInd p f V) : (Q2 - Q1) f = 0 := by
  classical
  have hn : 3 ≤ n := by
    have := hyp.2.1.2.1
    omega
  have hP := hyp.1.2.2.1
  choose e he he1 _ using fun c => CuspGroups₂.exists_padicInt_hom_range_cyc p hP (y c)
  obtain ⟨κ, hκ1, hκ⟩ := CuspDistribution.kap_gen p y e he he1
    (fun c => fin0_inj p b0 y J u hyp.2.1 hcl hJ0 hJn c (e c) (he c) (he1 c))
    (malnormal_of_maximal_procyclic_family p hP hyp.2.1 y hmax (not_conjCyc_of_injective_cusp_sets p b0 y J u hyp.2.1 hcl hJ0 hJn hJi)) (Q2 - Q1)
    (fun f hf => by
      rw [LinearMap.sub_apply,
        AbsoluteGrothendieck.ProcyclicUniformWeights.ClopenVanishing.gc_main p H0 F ρ hyp.1 1 Q1 le_rfl hQ1 f fun d hd => hf d (hZ hd),
        AbsoluteGrothendieck.ProcyclicUniformWeights.ClopenVanishing.gc_main p H0 F ρ hyp.1 2 Q2 one_le_two hQ2 f fun d hd => hf d (hZ hd), sub_self])
  obtain ⟨m, hm⟩ := hP V hVo hVn
  obtain ⟨χ, hχ⟩ := exists_isPrimitive_addChar_zmod_pow p m
  have hQone : (Q2 - Q1) 1 = 0 := by
    obtain ⟨M, hM, hM0⟩ := moment_difference_inverseCharacterFunction p (vanishingOfLocalVanishing_holds₂ p) (eigenhomKillsCusps_holds p) (two_main p) (CharacterAverageTrace.momentEqIndexMulDistribution_holds p) hyp hg
      Q1 Q2 hQ1 hQ2 m χ 1 (IsLocallyConstant.const 1)
    have h1 : inverseCharacterFunction p m χ (1 : F →* Multiplicative (ZMod (p ^ m))) (IsLocallyConstant.const 1) = 1 := by
      ext z
      simp [inverseCharacterFunction]
    rw [h1, hM0 ⟨0, by omega⟩ ⟨0, by omega⟩ fun _ _ _ => rfl, Nat.cast_zero] at hM
    exact hM
  have hval := fin0_val p b0 y J u hyp hg hcl hJ0 e he he1 Q1 Q2 hQ1 hQ2 κ hκ hQone m χ
  have h0 : ∀ c, κ c (levelAddChar p m χ 0) = 0 := fun c => by
    have : levelAddChar p m χ 0 = 1 := by
      ext a
      simp [levelAddChar_apply]
    rw [this, hκ1]
  have hΦ := fin0_comb p hBUN b0 J hJi hJn hJ0 hJs hJl
    (fun c s => κ c (levelAddChar p m χ (PadicInt.toZModPow m (u c : ℤ_[p]) * s)))
    (fun c => by simp only [mul_zero]; exact h0 c) (fun t => (hval t).imp fun _ h => h.1)
    (fun i hi a => by
      obtain ⟨M, hM, hM0⟩ := hval (Pi.single i a)
      rw [hM, hM0 i b0 (fun b h _ _ => by simp [h]) (fun _ h => absurd rfl h),
        Nat.cast_zero])
    (fun i j hi hj hij a => by
      obtain ⟨M, hM, hM0⟩ := hval (Pi.single i a + Pi.single j (-a))
      rw [hM, hM0 i j (fun b h h' _ => by simp [h, h']) (fun _ _ => by
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_erase,
          Finset.mem_univ, and_true, ne_eq, hi, hj, not_false_eq_true, if_true, add_neg_cancel]),
        Nat.cast_zero])
  have hzero : ∀ c s, κ c (levelAddChar p m χ s) = 0 := by
    intro c s
    have := hΦ c (PadicInt.toZModPow m (((u c)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * s)
    beta_reduce at this
    rwa [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] at this
  have hcls : ∀ z w, (z ∈ V ↔ w ∈ V) → f z = f w := fun z w h => by
    by_cases hz : z ∈ V
    · rw [(hf z).1 hz, (hf w).1 (h.1 hz)]
    · rw [(hf z).2 hz, (hf w).2 fun hw => hz (h.2 hw)]
  rw [hκ f (fun c => f.comap ⟨fun a => e c (Multiplicative.ofAdd a), (he c).comp continuous_ofAdd⟩)
    (fun s z => hcls _ _ ⟨fun h => by simpa [mul_assoc] using hVn.conj_mem _ h s⁻¹,
      fun h => hVn.conj_mem _ h s⟩) (fun _ _ => rfl), hQone, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun c _ => fourier_distribution_eq_zero_of_level p m χ hχ (κ c) (hzero c) _ fun a b hab => ?_
  apply hcls
  have h1 : a - b ∈ RingHom.ker (PadicInt.toZModPow (p := p) m) := by
    rw [RingHom.mem_ker, map_sub, hab, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  obtain ⟨w, hw⟩ := h1
  have h2 : e c (Multiplicative.ofAdd (a - b)) ∈ V := by
    have h3 := map_ofAdd_natCast_mul p (e c) w (p ^ m)
    rw [Nat.cast_pow, ← hw] at h3
    rw [h3, ← hm]
    exact V.pow_index_mem _
  have h4 : e c (Multiplicative.ofAdd a) =
      e c (Multiplicative.ofAdd (a - b)) * e c (Multiplicative.ofAdd b) := by
    rw [← map_mul, ← ofAdd_add, sub_add_cancel]
  show e c (Multiplicative.ofAdd a) ∈ V ↔ e c (Multiplicative.ofAdd b) ∈ V
  rw [h4]
  exact V.mul_mem_cancel_left h2

theorem fin0_core (hBUN : LaminarFamilySingletons p) (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hg : g = 0)
    (hZ : GaloisEigenclassElements p ρ ⊆ Cusp y) (hmax : ∀ c, MaxCyc (y c))
    (hcl : ∀ c l, IsHom p ⊤ l → l (y c) = (u c : ℤ_[p]) * ∑ b ∈ J c, l (x b))
    (hJ0 : ∀ c, b0 ∉ J c) (hJn : ∀ c, (J c).Nonempty) (hJi : Function.Injective J)
    (hJs : ∀ b, b ≠ b0 → ∃ c, J c = {b})
    (hJl : ∀ c c', J c ⊆ J c' ∨ J c' ⊆ J c ∨ Disjoint (J c) (J c')) : OnlyWeightsZeroOne p ρ := by
  classical
  intro V H k φ hV hH hH0 hφ0 hφ
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set N' := V.normalCore with hN
  have hNo : IsOpen (N' : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed (V.isClosed_of_isOpen hV))
  have hNn : N'.Normal := Subgroup.normalCore_normal V
  have hNV : N' ≤ V := V.normalCore_le
  obtain ⟨Q1, hQ1⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments.momentDistributionExists_of_senOperator p (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p) H0 F ρ hyp.1 1
  obtain ⟨Q2, hQ2⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments.momentDistributionExists_of_senOperator p (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p) H0 F ρ hyp.1 2
  obtain ⟨hfd, ⟨Th, hTh⟩, -⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p H0 F ρ hyp.1 N' hNn hNo
  have hcl' : IsClopen (N' : Set F) := ⟨N'.isClosed_of_isOpen hNo, hNo⟩
  set f : LocallyConstant F ℂ_[p] := LocallyConstant.charFn ℂ_[p] hcl' with hf
  have hfi : IsInd p f N' := fun z =>
    ⟨fun hz => by rw [hf, LocallyConstant.coe_charFn, Set.indicator_of_mem hz]; rfl,
      fun hz => by rw [hf, LocallyConstant.coe_charFn, Set.indicator_of_notMem hz]⟩
  have hf1 : ∀ z, f z = if hz : z ∈ N' then
      ((((1 : N' →* ℂ_[p]ˣ) ⟨z, hz⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) else 0 := fun z => by
    by_cases hz : z ∈ N'
    · rw [dif_pos hz, (hfi z).1 hz]
      simp
    · rw [dif_neg hz, (hfi z).2 hz]
  have hLNK := CharacterAverageTrace.momentEqIndexMulDistribution_holds p
  have e1 := hLNK H0 F ρ hyp.1 1 Q1 hQ1 N' N' hNo hNo hNn le_rfl 1 (fun _ _ => rfl) Th hTh f hf1
  have e2 := hLNK H0 F ρ hyp.1 2 Q2 hQ2 N' N' hNo hNo hNn le_rfl 1 (fun _ _ => rfl) Th hTh f hf1
  have e3 := fin0_ind p b0 y J u hBUN hyp hg hZ hmax hcl hJ0 hJn hJi hJs hJl Q1 Q2 hQ1 hQ2 N' hNn
    hNo f hfi
  obtain ⟨M, hM, hM0⟩ := exists_pj_two_sub_pj_one_eq_nat p N' N' 1 Th
  rw [← e1, ← e2, ← mul_sub, ← LinearMap.sub_apply, e3, mul_zero] at hM
  have hbot := hM0.1 (Nat.cast_eq_zero.1 hM.symm)
  obtain ⟨H', hH', hH'0, hK, -⟩ := hyp.1.2.2.2.2.2 N' hNo
  have hres : isContinuousHomToCp p N' fun w => φ (Subgroup.inclusion hNV w) :=
    ⟨hφ.1.1.comp (continuous_inclusion hNV),
      fun w v => hφ.1.2 (Subgroup.inclusion hNV w) (Subgroup.inclusion hNV v)⟩
  set φ' : ContinuousPadicComplexHoms p N' := ⟨_, hres⟩ with hφ'
  have hTφ : Th φ' = (k : ℂ_[p]) • φ' :=
    hTh (H ⊓ H') k φ' (by rw [Subgroup.coe_inf]; exact hH.inter hH') (inf_le_left.trans hH0)
      (fun σ hσ => hK σ hσ.2) ⟨hres, fun σ hσ w h => hφ.2 σ hσ.1 (Subgroup.inclusion hNV w) (hNV h)⟩
  by_contra hk
  rw [not_or] at hk
  have hmem : φ' ∈ Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p N' N' 1 := by
    refine ⟨Module.End.mem_eigenspace_iff.2 hTφ, fun v w z hz => ?_⟩
    have : z = v * w * v⁻¹ := Subtype.ext hz
    rw [this, cpHom_map_conj p φ'.2]
    simp
  rw [hbot k hk.1 hk.2, Submodule.mem_bot] at hmem
  apply hφ0
  funext v
  have h1 : (v : F) ^ N'.index ∈ N' := N'.pow_index_mem _
  have h2 := congrFun (congrArg Subtype.val hmem) ⟨_, h1⟩
  have h3 : φ (v ^ N'.index) = 0 := h2
  rw [cpHom_map_pow p hφ.1] at h3
  exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)
end

theorem fin0_main : FiniteStructureReduction p := by
  classical
  intro hZ0 hBUN H0 F _ _ _ _ _ _ ρ g n α β x hyp hg
  have hn : 3 ≤ n := by
    have := hyp.2.1.2.1
    omega
  obtain ⟨b0, -⟩ : ∃ b0 : Fin n, True := ⟨⟨0, by omega⟩, trivial⟩
  obtain ⟨k, c, I, u, -, hZ, hc, hIi, hIl⟩ := hZ0 H0 F ρ g n α β x hyp hg b0
  obtain ⟨yS, hyS⟩ : ∃ yS : Fin n ⊕ Fin k → F, yS = Sum.elim x c := ⟨_, rfl⟩
  obtain ⟨JS, hJS⟩ : ∃ JS : Fin n ⊕ Fin k → Finset (Fin n),
    JS = Sum.elim (fun b => if b = b0 then Finset.univ.erase b0 else {b}) I := ⟨_, rfl⟩
  obtain ⟨vS, hvS⟩ : ∃ vS : Fin n ⊕ Fin k → ℤ_[p]ˣ,
    vS = Sum.elim (fun b => if b = b0 then -1 else 1) u := ⟨_, rfl⟩
  have hJb0 : JS (Sum.inl b0) = Finset.univ.erase b0 := by rw [hJS]; simp
  have hJb : ∀ b, b ≠ b0 → JS (Sum.inl b) = {b} := fun b hb => by rw [hJS]; simp [hb]
  have hJj : ∀ j, JS (Sum.inr j) = I j := fun j => by rw [hJS]; rfl
  have hcard0 : (Finset.univ.erase b0).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hmax : ∀ s, MaxCyc (yS s) := by
    rw [hyS]
    rintro (b | j)
    · exact (cuspDifferenceLowersWeight_holds₂ p hyp.1.1 F g n α β x hyp.1.2.2.1 hyp.2.1).1 b
    · exact (hc j).1
  have hcl : ∀ s l, IsHom p ⊤ l → l (yS s) = (vS s : ℤ_[p]) * ∑ b ∈ JS s, l (x b) := by
    rintro (b | j) l hl
    · by_cases hb : b = b0
      · have h1 := fin0_sum p hyp.2.1 hg hl
        rw [← Finset.add_sum_erase Finset.univ (fun b => l (x b)) (Finset.mem_univ b0)] at h1
        rw [hb, hJb0, hyS, hvS]
        simp only [Sum.elim_inl, if_true, Units.val_neg, Units.val_one]
        linear_combination h1
      · rw [hJb b hb, hyS, hvS]
        simp [hb]
    · rw [hJj, hyS, hvS]
      exact (hc j).2.2.2.2.2.2 l hl
  have hJ0 : ∀ s, b0 ∉ JS s := by
    rintro (b | j)
    · by_cases hb : b = b0
      · rw [hb, hJb0]; simp
      · rw [hJb b hb]; simpa using fun h : b0 = b => hb h.symm
    · rw [hJj]; exact (hc j).2.2.2.1
  have hJn : ∀ s, (JS s).Nonempty := by
    rintro (b | j)
    · by_cases hb : b = b0
      · rw [hb, hJb0, ← Finset.card_pos, hcard0]; omega
      · rw [hJb b hb]; exact Finset.singleton_nonempty b
    · rw [hJj, ← Finset.card_pos]
      have := (hc j).2.2.2.2.1
      omega
  have hJi : Function.Injective JS := by
    have hA : ∀ b j, JS (Sum.inl b) ≠ JS (Sum.inr j) := by
      intro b j h
      have h1 := (hc j).2.2.2.2.1
      have h2 := (hc j).2.2.2.2.2.1
      have h3 := congrArg Finset.card h
      rw [hJj] at h3
      by_cases hb : b = b0
      · rw [hb, hJb0, hcard0] at h3; omega
      · rw [hJb b hb, Finset.card_singleton] at h3; omega
    have hB : ∀ b, b ≠ b0 → JS (Sum.inl b0) ≠ JS (Sum.inl b) := by
      intro b hb h
      have h3 := congrArg Finset.card h
      rw [hJb0, hJb b hb, hcard0, Finset.card_singleton] at h3
      omega
    rintro (b | j) (b' | j') h
    · by_cases hb : b = b0
      · by_cases hb' : b' = b0
        · rw [hb, hb']
        · rw [hb] at h; exact absurd h (hB b' hb')
      · by_cases hb' : b' = b0
        · rw [hb'] at h; exact absurd h.symm (hB b hb)
        · rw [hJb b hb, hJb b' hb'] at h
          rw [Finset.singleton_inj.1 h]
    · exact absurd h (hA b j')
    · exact absurd h.symm (hA b' j)
    · rw [hJj, hJj] at h
      rw [hIi h]
  have hJl : ∀ s s', JS s ⊆ JS s' ∨ JS s' ⊆ JS s ∨ Disjoint (JS s) (JS s') := by
    have hA : ∀ b s', JS (Sum.inl b) ⊆ JS s' ∨ JS s' ⊆ JS (Sum.inl b) ∨
        Disjoint (JS (Sum.inl b)) (JS s') := by
      intro b s'
      by_cases hb : b = b0
      · refine Or.inr (Or.inl fun a ha => ?_)
        rw [hb, hJb0]
        exact Finset.mem_erase.2 ⟨fun h => hJ0 s' (h ▸ ha), Finset.mem_univ _⟩
      · rw [hJb b hb]
        by_cases hm : b ∈ JS s'
        · exact Or.inl (Finset.singleton_subset_iff.2 hm)
        · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.2 hm))
    rintro (b | j) s'
    · exact hA b s'
    · rcases s' with b' | j'
      · rcases hA b' (Sum.inr j) with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      · rw [hJj, hJj]; exact hIl j j'
  refine fin0_core p b0 (fun a => yS (finSumFinEquiv.symm a)) (fun a => JS (finSumFinEquiv.symm a))
    (fun a => vS (finSumFinEquiv.symm a)) hBUN hyp hg ?_ (fun a => hmax _) (fun a => hcl _)
    (fun a => hJ0 _) (fun a => hJn _) (hJi.comp finSumFinEquiv.symm.injective) ?_
    (fun a a' => hJl _ _)
  · intro d hd
    rcases hZ hd with ⟨b, t, h⟩ | ⟨j, t, h⟩
    · exact ⟨finSumFinEquiv (Sum.inl b), t, by
        beta_reduce; rw [Equiv.symm_apply_apply, hyS]; exact h⟩
    · exact ⟨finSumFinEquiv (Sum.inr j), t, by
        beta_reduce; rw [Equiv.symm_apply_apply, hyS]; exact h⟩
  · intro b hb
    exact ⟨finSumFinEquiv (Sum.inl b), by
      beta_reduce; rw [Equiv.symm_apply_apply]; exact hJb b hb⟩

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.LaminarFamilyFunctions
