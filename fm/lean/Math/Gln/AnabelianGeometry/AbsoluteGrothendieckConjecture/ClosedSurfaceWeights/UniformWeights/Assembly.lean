import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Main

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem u0_mem_of_lift {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {W : Subgroup F} {c y : F} (h : IsLift W c y) : y ∈ W := by
  obtain ⟨t, ht⟩ := h
  have hy : y ∈ Cyc y := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)
  rw [ht] at hy
  exact (Subgroup.mem_inf.mp hy).2

theorem u0_sum_split (m : ℤ → ℕ) (K L : Finset ℤ) (hKL : K ⊆ L) (hK : ∀ k ∉ K, m k = 0) :
    ∑ k ∈ K, m k = m 0 + m 1 + ∑ k ∈ (L ∪ {0, 1}) \ {0, 1}, m k := by
  have e1 : ∑ k ∈ K, m k = ∑ k ∈ L ∪ {0, 1}, m k :=
    Finset.sum_subset (fun x hx => Finset.mem_union_left _ (hKL hx)) (fun x _ hx => hK x hx)
  rw [e1, ← Finset.sum_sdiff (s₁ := ({0, 1} : Finset ℤ)) (s₂ := L ∪ {0, 1}) Finset.subset_union_right,
    Finset.sum_pair (by norm_num)]
  ring

theorem zg_trivial_of_orthogonalProcyclicFiniteness (hKR : OrthogonalProcyclicFiniteness p) (hZP : existsPadicPowerHom p) (hMX : memMaximalProcyclicOfNeOne p)
    (hPR : primitiveInOpenSubgroups p) (hWT : existsUniqueWeightOnOpen p) (hCO : weightIndependentOfSubgroup p) (hTR : procyclicLiftsKeepWeight p)
    (hCY : actionKeepsMaximalProcyclic p) (hIW : actionKeepsWeight p) (hH2 : openSubgroupFormScaledByCyclotomic p) (hIS : WeightsOrthogonalOfSumNeOne p)
    (hFI : boundedOrbitOpenStabiliser p)
    (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (hG : GalHypS p H0 F ρ)
    (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
    (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph)
    (hL : IsSpecialLift p ρ Ph g gen pr ρt e) (hN : NoStableMaximalProcyclicClass p ρ) : ∀ d ∈ GaloisEigenclassElements p ρ, d = 1 := by
  intro d hd
  by_contra h1
  have hPF : ProP p F := hG.2.2.1
  have hSF : Surf p (⊤ : Subgroup F) := hG.2.2.2.1
  have hS := hL.2.2.2.2.1
  obtain ⟨c, hc, hdc⟩ := hMX hZP F hPF hSF d h1
  obtain ⟨w0, hw0⟩ := hCO H0 F ρ hG Ph g gen pr ρt e hL d
    (hWT H0 F ρ hG Ph g gen pr ρt e hL d hd) (hPR F hPF hSF d h1)
  have hw : u0_Wt p ρ d w0 := hTR hZP H0 F ρ hG Ph g gen pr ρt e hL d w0 h1 hw0
  apply hN c hc
  refine hFI hZP H0 F ρ hG Ph g gen pr ρt e hL c hc (4 * g) ?_
  intro k τ hτ
  have hk := hKR F g _ _ k (fun i => ρ (τ i) c) hPF hS
    (fun i => (hCY H0 F ρ hG Ph g gen pr ρt e hL (τ i) c d).1 hc) hτ ?_
  · omega
  intro W hWn hWo g' a' b' hS' i j y y' hy hy'
  have hci := hCY H0 F ρ hG Ph g gen pr ρt e hL (τ i) c d
  have hcj := hCY H0 F ρ hG Ph g gen pr ρt e hL (τ j) c d
  have hwi := hIW H0 F ρ hG Ph g gen pr ρt e hL (τ i) d w0 hw
  have hwj := hIW H0 F ρ hG Ph g gen pr ρt e hL (τ j) d w0 hw
  exact hIS H0 F ρ hG Ph g gen pr ρt e hL W hWo g' a' b' hS'
    (hH2 H0 F ρ hG Ph g gen pr ρt e hL W hWo g' a' b' hS') y y' w0 w0
    (u0_mem_of_lift hy) (u0_mem_of_lift hy')
    (hwi _ (hci.1 hc) (hci.2 hdc) W hWn hWo y hy) (hwj _ (hcj.1 hc) (hcj.2 hdc) W hWn hWo y' hy')
    (by omega)

theorem u0_core_of (hKR : OrthogonalProcyclicFiniteness p) (hZP : existsPadicPowerHom p) (hMX : memMaximalProcyclicOfNeOne p)
    (hPR : primitiveInOpenSubgroups p) (hWT : existsUniqueWeightOnOpen p) (hCO : weightIndependentOfSubgroup p) (hTR : procyclicLiftsKeepWeight p)
    (hCY : actionKeepsMaximalProcyclic p) (hIW : actionKeepsWeight p) (hH2 : openSubgroupFormScaledByCyclotomic p) (hIS : WeightsOrthogonalOfSumNeOne p)
    (hFI : boundedOrbitOpenStabiliser p) (hEN : weightMultiplicityIndexMul p) (hDG : senOperatorDiagonalisable p) (hRH : riemannHurwitzSurfaceGroup p)
    (hDU : weightMultiplicityDuality p) (hIX : existsProperOpenNormal p) : U0core p := by
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e hL hN
  have hZ := zg_trivial_of_orthogonalProcyclicFiniteness p hKR hZP hMX hPR hWT hCO hTR hCY hIW hH2 hIS hFI H0 F ρ hG Ph g gen pr ρt e hL hN
  refine ⟨hZ, ?_⟩
  have hPF : ProP p F := hG.2.2.1
  have hSF : Surf p (⊤ : Subgroup F) := hG.2.2.2.1
  obtain ⟨T1, -, hT1, -⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.Top.surfaceSenConjOperatorsExist_unconditional p H0 F ρ hG ⊤ inferInstance isOpen_univ 1
  obtain ⟨KT, hKT0, hKTs⟩ := hDG H0 F ρ hG Ph g gen pr ρt e hL ⊤ inferInstance isOpen_univ T1 hT1
  have hDT := hDU hH2 H0 F ρ hG Ph g gen pr ρt e hL ⊤ inferInstance isOpen_univ T1 hT1
  have key : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ Th, ThSpec p ρ N Th →
      mult p N Th 0 + N.index = 1 + N.index * mult p (⊤ : Subgroup F) T1 0 := by
    intro N hNn hNo Th hTh
    obtain ⟨KN, hKN0, hKNs⟩ := hDG H0 F ρ hG Ph g gen pr ρt e hL N hNn hNo Th hTh
    have hE : ∀ k : ℤ, k ≠ 0 → k ≠ 1 → mult p N Th k = N.index * mult p (⊤ : Subgroup F) T1 k :=
      hEN H0 F ρ hG Ph g gen pr ρt e hL N hNn hNo (fun d hd => by rw [hZ d hd]; exact N.one_mem)
        Th T1 hTh hT1
    have hDN := hDU hH2 H0 F ρ hG Ph g gen pr ρt e hL N hNn hNo Th hTh
    have hR := hRH F hPF hSF N hNn hNo
    have sN := u0_sum_split (fun k => mult p N Th k) KN (KN ∪ KT) Finset.subset_union_left hKN0
    have sT := u0_sum_split (fun k => mult p (⊤ : Subgroup F) T1 k) KT (KN ∪ KT)
      Finset.subset_union_right hKT0
    have hS' : ∑ k ∈ (KN ∪ KT ∪ {0, 1}) \ {0, 1}, mult p N Th k =
        N.index * ∑ k ∈ (KN ∪ KT ∪ {0, 1}) \ {0, 1}, mult p (⊤ : Subgroup F) T1 k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' := (Finset.mem_sdiff.mp hk).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
      exact hE k hk'.1 hk'.2
    have h1N : mult p N Th 1 = mult p N Th 0 := by simpa using hDN 1
    have h1T : mult p (⊤ : Subgroup F) T1 1 = mult p (⊤ : Subgroup F) T1 0 := by simpa using hDT 1
    rw [hKNs] at sN
    rw [hKTs] at sT
    rw [h1N, hS'] at sN
    rw [h1T] at sT
    rw [sN, sT] at hR
    generalize ∑ k ∈ (KN ∪ KT ∪ {0, 1}) \ {0, 1}, mult p (⊤ : Subgroup F) T1 k = A at hR
    generalize mult p N Th 0 = a at hR ⊢
    generalize mult p (⊤ : Subgroup F) T1 0 = b at hR ⊢
    generalize N.index = n at hR ⊢
    have : n * (b + b + A) = n * b + n * b + n * A := by ring
    rw [this] at hR
    generalize n * A = nA at hR
    generalize n * b = nb at hR ⊢
    omega
  have hT0 : 1 ≤ mult p (⊤ : Subgroup F) T1 0 := by
    obtain ⟨N2, hN2n, hN2o, hN2i⟩ := hIX F hPF hSF
    obtain ⟨T2, -, hT2, -⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.Top.surfaceSenConjOperatorsExist_unconditional p H0 F ρ hG N2 hN2n hN2o 1
    have := key N2 hN2n hN2o T2 hT2
    by_contra h0
    have h0' : mult p (⊤ : Subgroup F) T1 0 = 0 := by omega
    rw [h0', mul_zero] at this
    omega
  refine ⟨fun k => mult p (⊤ : Subgroup F) T1 k - (if k = 0 then 1 else 0) - (if k = 1 then 1 else 0),
    ?_, ?_, ?_⟩
  · refine (Finset.finite_toSet KT).subset (fun k hk => ?_)
    by_contra hkK
    apply hk
    simp only [hKT0 k hkK, Nat.zero_sub]
  · intro k
    show mult p (⊤ : Subgroup F) T1 k - _ - _ = mult p (⊤ : Subgroup F) T1 (1 - k) - _ - _
    rw [hDT k]
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h1 : k = 1
      · subst h1; simp
      · have h0' : 1 - k ≠ 0 := by omega
        have h1' : 1 - k ≠ 1 := by omega
        simp [h0, h1, h0', h1']
  · intro N hNn hNo Th hTh k
    show mult p N Th k = N.index * (mult p (⊤ : Subgroup F) T1 k - _ - _) + _ + _
    by_cases h0 : k = 0
    · subst h0
      have := key N hNn hNo Th hTh
      obtain ⟨b, hb⟩ : ∃ b, mult p (⊤ : Subgroup F) T1 0 = b + 1 := ⟨_, (Nat.sub_add_cancel hT0).symm⟩
      rw [hb] at this ⊢
      rw [if_pos rfl, if_neg (by norm_num : (0 : ℤ) ≠ 1), Nat.sub_zero, Nat.add_sub_cancel, add_zero]
      have e1 : N.index * (b + 1) = N.index * b + N.index := by ring
      rw [e1] at this
      generalize N.index * b = nb at this ⊢
      omega
    · by_cases h1 : k = 1
      · subst h1
        have := key N hNn hNo Th hTh
        have hDN := hDU hH2 H0 F ρ hG Ph g gen pr ρt e hL N hNn hNo Th hTh 1
        have h1T : mult p (⊤ : Subgroup F) T1 1 = mult p (⊤ : Subgroup F) T1 0 := by
          simpa using hDT 1
        simp only [sub_self] at hDN
        obtain ⟨b, hb⟩ : ∃ b, mult p (⊤ : Subgroup F) T1 0 = b + 1 := ⟨_, (Nat.sub_add_cancel hT0).symm⟩
        rw [hDN, h1T, hb, if_pos rfl, if_neg (by norm_num : (1 : ℤ) ≠ 0), Nat.sub_zero,
          Nat.add_sub_cancel, add_zero]
        rw [hb] at this
        have e1 : N.index * (b + 1) = N.index * b + N.index := by ring
        rw [e1] at this
        generalize N.index * b = nb at this ⊢
        omega
      · simp only [if_neg h0, if_neg h1, Nat.sub_zero, add_zero]
        exact hEN H0 F ρ hG Ph g gen pr ρt e hL N hNn hNo (fun d hd => by rw [hZ d hd]; exact N.one_mem)
          Th T1 hTh hT1 k h0 h1

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
