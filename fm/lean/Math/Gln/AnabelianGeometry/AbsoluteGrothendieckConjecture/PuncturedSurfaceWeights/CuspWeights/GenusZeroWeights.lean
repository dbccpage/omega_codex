import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.EigenhomomorphismsKillCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.FiniteFourierAnalysis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.ClopenVanishing.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Moments.Distribution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.Main

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_nat_second_moment_sub_first (d : ℤ → ℕ) (hd : (Function.support d).Finite) :
    ∃ N : ℕ, (∑ᶠ k : ℤ, (k : ℂ_[p]) ^ 2 * (d k : ℂ_[p])) - (∑ᶠ k : ℤ, (k : ℂ_[p]) ^ 1 * (d k : ℂ_[p])) = N ∧
      (N = 0 ↔ ∀ k, k ≠ 0 → k ≠ 1 → d k = 0) := by
  classical
  have hs : ∀ j : ℕ, (Function.support fun k : ℤ => (k : ℂ_[p]) ^ j * (d k : ℂ_[p])) ⊆ hd.toFinset := by
    intro j k hk
    simp only [Set.Finite.coe_toFinset, Function.mem_support]
    intro h
    apply hk
    simp [h]
  have hnn : ∀ k : ℤ, 0 ≤ k * (k - 1) := fun k => by
    rcases le_or_gt k 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  refine ⟨∑ k ∈ hd.toFinset, (k * (k - 1)).toNat * d k, ?_, ?_⟩
  · rw [finsum_eq_sum_of_support_subset _ (hs 2), finsum_eq_sum_of_support_subset _ (hs 1),
      ← Finset.sum_sub_distrib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (((k * (k - 1)).toNat : ℕ) : ℂ_[p]) = ((k * (k - 1) : ℤ) : ℂ_[p]) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hnn k)]
    rw [Nat.cast_mul, this]
    push_cast
    ring
  · rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h k hk0 hk1
      by_contra hdk
      have := h k (by simpa using hdk)
      rcases Nat.mul_eq_zero.1 this with h' | h'
      · have h2 := Int.toNat_eq_zero.1 h'
        have h3 := le_antisymm h2 (hnn k)
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact hk0 h4
        · exact hk1 (by omega)
      · exact hdk h'
    · intro h k _
      by_cases hk0 : k = 0
      · simp [hk0]
      by_cases hk1 : k = 1
      · simp [hk1]
      rw [h k hk0 hk1, mul_zero]

theorem exists_pj_two_sub_pj_one_eq_nat {F : Type} [Group F] [TopologicalSpace F] (M V : Subgroup F) (ψ : V →* ℂ_[p]ˣ)
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M)] (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) :
    ∃ N : ℕ, pj p M V ψ Th 2 - pj p M V ψ Th 1 = N ∧ (N = 0 ↔ ∀ k : ℤ, k ≠ 0 → k ≠ 1 →
      Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ = ⊥) := by
  have hd : (Function.support fun k : ℤ => Module.finrank ℂ_[p]
      (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M))).Finite := by
    refine ((Module.End.finite_hasEigenvalue Th).preimage
      (f := fun k : ℤ => (k : ℂ_[p])) Int.cast_injective.injOn).subset ?_
    intro k hk h
    apply hk
    have h' : Module.End.eigenspace Th (k : ℂ_[p]) = ⊥ := h
    exact Submodule.finrank_eq_zero.2 (by rw [h', bot_inf_eq])
  obtain ⟨N, h1, h2⟩ := exists_nat_second_moment_sub_first p _ hd
  refine ⟨N, h1, h2.trans ?_⟩
  simp only [Submodule.finrank_eq_zero]

def inverseCharacterFunction {F : Type} [Group F] [TopologicalSpace F] (m : ℕ) (χ : AddChar (ZMod (p ^ m)) ℂ_[p])
    (ψ : F →* Multiplicative (ZMod (p ^ m))) (hψ : IsLocallyConstant ψ) : LocallyConstant F ℂ_[p] :=
  ⟨fun z => χ (-(Multiplicative.toAdd (ψ z))), hψ.comp fun b => χ (-(Multiplicative.toAdd b))⟩

theorem toAdd_map_padic_power {F : Type} [Group F] [TopologicalSpace F] (m : ℕ)
    (ψ : F →* Multiplicative (ZMod (p ^ m))) (hψ : IsLocallyConstant ψ)
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (a : ℤ_[p]) :
    Multiplicative.toAdd (ψ (e (Multiplicative.ofAdd a))) =
      Multiplicative.toAdd (ψ (e (Multiplicative.ofAdd 1))) * PadicInt.toZModPow m a := by
  have h1 : Continuous fun a : ℤ_[p] => Multiplicative.toAdd (ψ (e (Multiplicative.ofAdd a))) :=
    ((hψ.comp Multiplicative.toAdd).comp_continuous (he.comp continuous_ofAdd)).continuous
  have h2 : Continuous fun a : ℤ_[p] =>
      Multiplicative.toAdd (ψ (e (Multiplicative.ofAdd 1))) * PadicInt.toZModPow m a :=
    (((IsLocallyConstant.iff_continuous _).2 (AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound.toZMod_cont m)).comp
      fun b => Multiplicative.toAdd (ψ (e (Multiplicative.ofAdd 1))) * b).continuous
  refine PadicInt.denseRange_natCast.induction_on a (isClosed_eq h1 h2) fun j => ?_
  have : (Multiplicative.ofAdd (j : ℤ_[p])) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ j := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  rw [this, map_pow, map_pow, toAdd_pow, map_natCast, nsmul_eq_mul, mul_comm]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {ρ : H0 →* MulAut F} {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem eigenspace_eq_bot_of_two_ramified_cusps (hLOC : LocalProperty p) (hCW : EigenhomKillsCusps p) (hTWO : TwofoldProperty p)
    (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hg : g = 0) (m : ℕ) (ψ : F →* Multiplicative (ZMod (p ^ m)))
    (c c' : Fin n) (hψ : IsLocallyConstant ψ) (hb : ∀ b, b ≠ c → b ≠ c' → ψ (x b) = 1)
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p ψ.ker)) (hTh : ThSpec p ρ ψ.ker Th) (k : ℤ) (hk : k ≠ 1) :
    Module.End.eigenspace Th (k : ℂ_[p]) = ⊥ := by
  have hMo : IsOpen (ψ.ker : Set F) := hψ.isOpen_fiber 1
  have := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hyp.1 ψ.ker hMo
  obtain ⟨H, ι, _, bs, w, hH, hH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_basis ρ hyp.1.2.2.2.2.2 ψ.ker hMo
  have hw1 : ∀ i, w i = 1 := fun i => by
    by_contra h
    apply bs.ne_zero i
    apply Subtype.ext
    exact hTWO F g n α β x hyp.1.2.2.1 hyp.2.1 hg m ψ c c' hψ hb _ (hw i).1
      (hCW hLOC H0 F ρ g n α β x hyp ψ.ker H (w i) _ inferInstance hMo hH hH0 (hw i) h)
  have hid : Th = 1 := bs.ext fun i => by
    rw [hTh H (w i) (bs i) hH hH0 hK (hw i), hw1 i]
    simp
  rw [eq_bot_iff]
  intro v hv
  have h1 := Module.End.mem_eigenspace_iff.1 hv
  rw [hid, Module.End.one_apply] at h1
  have h2 : ((k : ℂ_[p]) - 1) • v = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
  have h3 : (k : ℂ_[p]) - 1 ≠ 0 := by
    intro h
    apply hk
    exact_mod_cast sub_eq_zero.1 h
  exact (Submodule.mem_bot _).2 ((smul_eq_zero.1 h2).resolve_left h3)

theorem moment_difference_inverseCharacterFunction (hLOC : LocalProperty p) (hCW : EigenhomKillsCusps p) (hTWO : TwofoldProperty p) (hLNK : MomentEqIndexMulDistribution p)
    (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hg : g = 0) (Q1 Q2 : Dist p F) (hQ1 : IsMomentDistribution p ρ 1 Q1)
    (hQ2 : IsMomentDistribution p ρ 2 Q2) (m : ℕ) (χ : AddChar (ZMod (p ^ m)) ℂ_[p])
    (ψ : F →* Multiplicative (ZMod (p ^ m))) (hψ : IsLocallyConstant ψ) :
    ∃ N : ℕ, (Q2 - Q1) (inverseCharacterFunction p m χ ψ hψ) = N ∧
      ∀ c c', (∀ b, b ≠ c → b ≠ c' → ψ (x b) = 1) → N = 0 := by
  classical
  have hMo : IsOpen (ψ.ker : Set F) := hψ.isOpen_fiber 1
  obtain ⟨hfd, ⟨Th, hTh⟩, -⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p H0 F ρ hyp.1 ψ.ker inferInstance hMo
  set ψ' : (⊤ : Subgroup F) →* ℂ_[p]ˣ :=
    χ.toMonoidHom.toHomUnits.comp (ψ.comp (⊤ : Subgroup F).subtype) with hψ'
  have h1 : ∀ z : (⊤ : Subgroup F), (z : F) ∈ ψ.ker → ψ' z = 1 := fun z hz => by
    have : ψ (z : F) = 1 := hz
    simp [hψ', this]
  have h2 : ∀ z, inverseCharacterFunction p m χ ψ hψ z = if hz : z ∈ (⊤ : Subgroup F) then
      (((ψ' ⟨z, hz⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) else 0 := fun z => by
    rw [dif_pos (Subgroup.mem_top z), ← map_inv]
    show χ (-(Multiplicative.toAdd (ψ z))) = χ (Multiplicative.toAdd (ψ z⁻¹))
    rw [map_inv, toAdd_inv]
  have e1 := hLNK H0 F ρ hyp.1 1 Q1 hQ1 ⊤ ψ.ker isOpen_univ hMo inferInstance le_top ψ' h1 Th hTh _ h2
  have e2 := hLNK H0 F ρ hyp.1 2 Q2 hQ2 ⊤ ψ.ker isOpen_univ hMo inferInstance le_top ψ' h1 Th hTh _ h2
  rw [Subgroup.index_top, Nat.cast_one, one_mul] at e1 e2
  obtain ⟨N, hN, hN0⟩ := exists_pj_two_sub_pj_one_eq_nat p ψ.ker ⊤ ψ' Th
  refine ⟨N, by rw [LinearMap.sub_apply, e1, e2, hN], fun c c' hb => hN0.2 fun k _ hk => ?_⟩
  rw [eigenspace_eq_bot_of_two_ramified_cusps p hLOC hCW hTWO hyp hg m ψ c c' hψ hb Th hTh k hk, bot_inf_eq]

theorem exists_character_cusp_values (hM : MarkSys p α β x) (m : ℕ) (t : Fin n → ZMod (p ^ m)) (ht : ∑ c, t c = 0) :
    ∃ ψ : F →* Multiplicative (ZMod (p ^ m)), IsLocallyConstant ψ ∧
      ∀ c, ψ (x c) = Multiplicative.ofAdd (t c) := by
  obtain ⟨ψ, ⟨h1, -, -, h2⟩, -⟩ := hM.2.2.2 (Multiplicative (ZMod (p ^ m)))
    (IsPGroup.of_card (n := m) (by simp)) (fun _ => 1) (fun _ => 1)
    (fun c => Multiplicative.ofAdd (t c)) (by
      simp only [rel, List.prod_ofFn, ← ofAdd_sum, ht]
      simp)
  exact ⟨ψ, h1, h2⟩

theorem moment_difference_indicator_eq_zero (hCuspFormOfCuspidalRep : CuspProperties p) (hLOC : LocalProperty p) (hCW : EigenhomKillsCusps p) (hTWO : TwofoldProperty p)
    (hKAP : KappaProperty p) (hLNK : MomentEqIndexMulDistribution p)
    (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hZ : GaloisEigenclassElements p ρ ⊆ Cusp x) (hg : g = 0) (Q1 Q2 : Dist p F)
    (hQ1 : IsMomentDistribution p ρ 1 Q1) (hQ2 : IsMomentDistribution p ρ 2 Q2) (N : Subgroup F) (hNn : N.Normal)
    (hNo : IsOpen (N : Set F)) (f : LocallyConstant F ℂ_[p]) (hf : IsInd p f N) :
    (Q2 - Q1) f = 0 := by
  classical
  have hn : 3 ≤ n := by
    have := hyp.2.1.2.1
    omega
  choose e he he1 _ using hyp.2.2
  obtain ⟨κ, hκ1, hκ⟩ := hKAP hCuspFormOfCuspidalRep hyp.1.1 F g n α β x hyp.1.2.2.1 hyp.2.1 e he he1 (Q2 - Q1)
    (fun f hf => by
      rw [LinearMap.sub_apply,
        AbsoluteGrothendieck.ProcyclicUniformWeights.ClopenVanishing.gc_main p H0 F ρ hyp.1 1 Q1 le_rfl hQ1 f fun d hd => hf d (hZ hd),
        AbsoluteGrothendieck.ProcyclicUniformWeights.ClopenVanishing.gc_main p H0 F ρ hyp.1 2 Q2 one_le_two hQ2 f fun d hd => hf d (hZ hd), sub_self])
  obtain ⟨m, hm⟩ := hyp.1.2.2.1 N hNo hNn
  obtain ⟨χ, hχ⟩ := exists_isPrimitive_addChar_zmod_pow p m
  have hQone : (Q2 - Q1) 1 = 0 := by
    obtain ⟨M, hM, hM0⟩ := moment_difference_inverseCharacterFunction p hLOC hCW hTWO hLNK hyp hg Q1 Q2 hQ1 hQ2 m χ 1
      (IsLocallyConstant.const 1)
    have h1 : inverseCharacterFunction p m χ (1 : F →* Multiplicative (ZMod (p ^ m))) (IsLocallyConstant.const 1) = 1 := by
      ext z
      simp [inverseCharacterFunction]
    rw [h1, hM0 ⟨0, by omega⟩ ⟨0, by omega⟩ fun _ _ _ => rfl, Nat.cast_zero] at hM
    exact hM
  have hval : ∀ t : Fin n → ZMod (p ^ m), ∑ c, t c = 0 → ∃ M : ℕ,
      ∑ c, κ c (levelAddChar p m χ (t c)) = M ∧ ∀ c c', (∀ b, b ≠ c → b ≠ c' → t b = 0) → M = 0 := by
    intro t ht
    obtain ⟨ψ, hψ, hψx⟩ := exists_character_cusp_values p hyp.2.1 m (fun c => - t c)
      (by rw [Finset.sum_neg_distrib, ht, neg_zero])
    obtain ⟨M, hM, hM0⟩ := moment_difference_inverseCharacterFunction p hLOC hCW hTWO hLNK hyp hg Q1 Q2 hQ1 hQ2 m χ ψ hψ
    refine ⟨M, ?_, fun c c' hb => hM0 c c' fun b h h' => by rw [hψx, hb b h h', neg_zero, ofAdd_zero]⟩
    rw [← hM, hκ (inverseCharacterFunction p m χ ψ hψ) (fun c => levelAddChar p m χ (t c)), hQone, mul_zero, zero_add]
    · intro s z
      have h1 : ψ (s * z * s⁻¹) = ψ z := by
        rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
      show χ (-(Multiplicative.toAdd (ψ (s * z * s⁻¹)))) = χ (-(Multiplicative.toAdd (ψ z)))
      rw [h1]
    · intro c a
      show χ _ = χ _
      rw [toAdd_map_padic_power p m ψ hψ (e c) (he c), he1, hψx, toAdd_ofAdd, neg_mul, neg_neg]
  have h0 : ∀ c, κ c (levelAddChar p m χ 0) = 0 := fun c => by
    have : levelAddChar p m χ 0 = 1 := by
      ext a
      simp [levelAddChar_apply]
    rw [this, hκ1]
  have hzero := eq_zero_of_add_neg_eq_zero_of_sum_nat hn (fun c s => κ c (levelAddChar p m χ s)) h0
    (fun t ht => (hval t ht).imp fun _ h => h.1) (fun c c' hcc s => by
      obtain ⟨M, hM, hM0⟩ := hval (Pi.single c s + Pi.single c' (-s)) (by
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
          if_true, add_neg_cancel])
      rw [hM0 c c' fun b h h' => by simp [h, h'], Nat.cast_zero,
        ← Finset.sum_subset (Finset.subset_univ {c, c'}) (by
          intro b _ hb
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          simp [hb.1, hb.2, h0]), Finset.sum_pair hcc] at hM
      simpa [hcc, hcc.symm] using hM)
  have hcls : ∀ z w, (z ∈ N ↔ w ∈ N) → f z = f w := fun z w h => by
    by_cases hz : z ∈ N
    · rw [(hf z).1 hz, (hf w).1 (h.1 hz)]
    · rw [(hf z).2 hz, (hf w).2 fun hw => hz (h.2 hw)]
  rw [hκ f (fun c => f.comap ⟨fun a => e c (Multiplicative.ofAdd a), (he c).comp continuous_ofAdd⟩)
    (fun s z => hcls _ _ ⟨fun h => by simpa [mul_assoc] using hNn.conj_mem _ h s⁻¹,
      fun h => hNn.conj_mem _ h s⟩) (fun _ _ => rfl), hQone, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun c _ => fourier_distribution_eq_zero_of_level p m χ hχ (κ c) (hzero c) _ fun a b hab => ?_
  apply hcls
  have h1 : a - b ∈ RingHom.ker (PadicInt.toZModPow (p := p) m) := by
    rw [RingHom.mem_ker, map_sub, hab, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  obtain ⟨u, hu⟩ := h1
  have h2 : e c (Multiplicative.ofAdd (a - b)) ∈ N := by
    have h3 := map_ofAdd_natCast_mul p (e c) u (p ^ m)
    rw [Nat.cast_pow, ← hu] at h3
    rw [h3, ← hm]
    exact N.pow_index_mem _
  have h4 : e c (Multiplicative.ofAdd a) =
      e c (Multiplicative.ofAdd (a - b)) * e c (Multiplicative.ofAdd b) := by
    rw [← map_mul, ← ofAdd_add, sub_add_cancel]
  show e c (Multiplicative.ofAdd a) ∈ N ↔ e c (Multiplicative.ofAdd b) ∈ N
  rw [h4]
  exact N.mul_mem_cancel_left h2
end

theorem g0_of (hCuspFormOfCuspidalRep : CuspProperties p) (hLOC : LocalProperty p) (hCW : EigenhomKillsCusps p) (hTWO : TwofoldProperty p)
    (hKAP : KappaProperty p) (hLNK : MomentEqIndexMulDistribution p) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hZ : GaloisEigenclassElements p ρ ⊆ Cusp x) : g = 0 → OnlyWeightsZeroOne p ρ := by
  classical
  intro hg V H k φ hV hH hH0 hφ0 hφ
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set N := V.normalCore with hN
  have hNo : IsOpen (N : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed (V.isClosed_of_isOpen hV))
  have hNn : N.Normal := Subgroup.normalCore_normal V
  have hNV : N ≤ V := V.normalCore_le
  obtain ⟨Q1, hQ1⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments.momentDistributionExists_of_senOperator p (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p) H0 F ρ hyp.1 1
  obtain ⟨Q2, hQ2⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments.momentDistributionExists_of_senOperator p (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p) H0 F ρ hyp.1 2
  obtain ⟨hfd, ⟨Th, hTh⟩, -⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p H0 F ρ hyp.1 N hNn hNo
  have hcl : IsClopen (N : Set F) := ⟨N.isClosed_of_isOpen hNo, hNo⟩
  set f : LocallyConstant F ℂ_[p] := LocallyConstant.charFn ℂ_[p] hcl with hf
  have hfi : IsInd p f N := fun z =>
    ⟨fun hz => by rw [hf, LocallyConstant.coe_charFn, Set.indicator_of_mem hz]; rfl,
      fun hz => by rw [hf, LocallyConstant.coe_charFn, Set.indicator_of_notMem hz]⟩
  have hf1 : ∀ z, f z = if hz : z ∈ N then
      ((((1 : N →* ℂ_[p]ˣ) ⟨z, hz⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) else 0 := fun z => by
    by_cases hz : z ∈ N
    · rw [dif_pos hz, (hfi z).1 hz]
      simp
    · rw [dif_neg hz, (hfi z).2 hz]
  have e1 := hLNK H0 F ρ hyp.1 1 Q1 hQ1 N N hNo hNo hNn le_rfl 1 (fun _ _ => rfl) Th hTh f hf1
  have e2 := hLNK H0 F ρ hyp.1 2 Q2 hQ2 N N hNo hNo hNn le_rfl 1 (fun _ _ => rfl) Th hTh f hf1
  have e3 := moment_difference_indicator_eq_zero p hCuspFormOfCuspidalRep hLOC hCW hTWO hKAP hLNK hyp hZ hg Q1 Q2 hQ1 hQ2 N hNn hNo f hfi
  obtain ⟨M, hM, hM0⟩ := exists_pj_two_sub_pj_one_eq_nat p N N 1 Th
  rw [← e1, ← e2, ← mul_sub, ← LinearMap.sub_apply, e3, mul_zero] at hM
  have hbot := hM0.1 (Nat.cast_eq_zero.1 hM.symm)
  obtain ⟨H', hH', hH'0, hK, -⟩ := hyp.1.2.2.2.2.2 N hNo
  have hres : isContinuousHomToCp p N fun u => φ (Subgroup.inclusion hNV u) :=
    ⟨hφ.1.1.comp (continuous_inclusion hNV), fun u v => hφ.1.2 (Subgroup.inclusion hNV u) (Subgroup.inclusion hNV v)⟩
  set φ' : ContinuousPadicComplexHoms p N := ⟨_, hres⟩ with hφ'
  have hTφ : Th φ' = (k : ℂ_[p]) • φ' :=
    hTh (H ⊓ H') k φ' (by rw [Subgroup.coe_inf]; exact hH.inter hH') (inf_le_left.trans hH0)
      (fun σ hσ => hK σ hσ.2) ⟨hres, fun σ hσ u h => hφ.2 σ hσ.1 (Subgroup.inclusion hNV u) (hNV h)⟩
  by_contra hk
  rw [not_or] at hk
  have hmem : φ' ∈ Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p N N 1 := by
    refine ⟨Module.End.mem_eigenspace_iff.2 hTφ, fun v y z hz => ?_⟩
    have : z = v * y * v⁻¹ := Subtype.ext hz
    rw [this, cpHom_map_conj p φ'.2]
    simp
  rw [hbot k hk.1 hk.2, Submodule.mem_bot] at hmem
  apply hφ0
  funext v
  have h1 : (v : F) ^ N.index ∈ N := N.pow_index_mem _
  have h2 := congrFun (congrArg Subtype.val hmem) ⟨_, h1⟩
  have h3 : φ (v ^ N.index) = 0 := h2
  rw [cpHom_map_pow p hφ.1] at h3
  exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights
