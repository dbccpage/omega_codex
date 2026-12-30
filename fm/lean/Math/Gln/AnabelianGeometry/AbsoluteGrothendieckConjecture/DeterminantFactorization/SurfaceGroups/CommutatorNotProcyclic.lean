import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.CentralizersNormalizers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem gr_comm_le (M : Subgroup F) : (⁅M, M⁆ : Subgroup F) ≤ M := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [commutatorElement_def]
  exact M.mul_mem (M.mul_mem (M.mul_mem hx hy) (M.inv_mem hx)) (M.inv_mem hy)

theorem gr_n1_normal (M : Subgroup F) {g : F} (hg : g ∈ M) {x : F}
    (hx : x ∈ (⁅M, M⁆ : Subgroup F).topologicalClosure) :
    g * x * g⁻¹ ∈ (⁅M, M⁆ : Subgroup F).topologicalClosure := by
  set N1 := (⁅M, M⁆ : Subgroup F).topologicalClosure
  let K : Subgroup F := N1.comap ((MulAut.conj g : MulAut F) : F →* F)
  have hKc : IsClosed (K : Set F) :=
    (Subgroup.isClosed_topologicalClosure _).preimage (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.continuous_mulAut_conj₃ g)
  have hconj : ∀ z : F, ((MulAut.conj g : MulAut F) : F →* F) z = g * z * g⁻¹ := fun z => by
    simp [MulAut.conj_apply]
  have hle : (⁅M, M⁆ : Subgroup F) ≤ K := by
    intro y hy
    show ((MulAut.conj g : MulAut F) : F →* F) y ∈ N1
    have hyM : y ∈ M := gr_comm_le M hy
    have hc : g * y * g⁻¹ * y⁻¹ ∈ (⁅M, M⁆ : Subgroup F) := by
      have := Subgroup.commutator_mem_commutator hg hyM
      rwa [commutatorElement_def] at this
    have e : g * y * g⁻¹ = (g * y * g⁻¹ * y⁻¹) * y := by group
    rw [hconj, e]
    exact Subgroup.le_topologicalClosure _ ((⁅M, M⁆ : Subgroup F).mul_mem hc hy)
  have h2 : ((MulAut.conj g : MulAut F) : F →* F) x ∈ N1 :=
    Subgroup.topologicalClosure_minimal _ hle hKc hx
  rwa [hconj] at h2

theorem not_procyclic_commutator_inf_open_normal (hSG : AbsoluteGrothendieck.DeterminantFactorization.IsProPSurfaceGroup₂ p F) (N : Subgroup F) (hnc : ¬ ∃ c : F, N ≤ Cyc c)
    (U1 : Subgroup F) (hU1o : IsOpen (U1 : Set F)) (hU1n : U1.Normal) :
    ¬ ∃ c : F, (⁅N ⊓ U1, N ⊓ U1⁆ : Subgroup F).topologicalClosure ≤ Cyc c := by
  have hGi := gr_Gi p F hSG
  have hP := hSG.1
  set M := N ⊓ U1 with hMdef
  obtain ⟨k, hk⟩ := hP U1 hU1o hU1n
  have hidx : 0 < U1.index := by rw [hk]; exact pow_pos (Fact.out : p.Prime).pos k
  have hpow : ∀ n ∈ N, n ^ U1.index ∈ M := fun n hn =>
    ⟨N.pow_mem hn _, Subgroup.pow_index_mem U1 n⟩
  have htor : ∀ n : F, n ^ U1.index = 1 → n = 1 := by
    intro n hn
    by_contra hne
    exact (hGi n hne).1 _ hidx hn
  have stepA : ¬ ∃ c : F, M ≤ Cyc c := by
    rintro ⟨c, hMc⟩
    by_cases hM1 : ∀ m ∈ M, m = 1
    · apply hnc
      refine ⟨1, fun n hn => ?_⟩
      rw [htor n (hM1 _ (hpow n hn))]
      exact (Cyc (1 : F)).one_mem
    push Not at hM1
    obtain ⟨m0, hm0M, hm0⟩ := hM1
    obtain ⟨-, C, -, -, hCl⟩ := hGi m0 hm0
    apply hnc
    refine ⟨C, fun n hn => ?_⟩
    by_cases hn' : n ^ U1.index = 1
    · rw [htor n hn']
      exact (Cyc C).one_mem
    obtain ⟨-, C', hC'cent, -, hC'l⟩ := hGi _ hn'
    have hcomm : n ∈ Subgroup.centralizer {n ^ U1.index} := by
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.1 hh]
      exact pow_mul_comm' n _
    rw [hC'cent] at hcomm
    have heq : Cyc C' = Cyc C :=
      le_antisymm (hCl C' (hC'l c (hMc (hpow n hn)) (hMc hm0M)))
        (hC'l C (hCl c (hMc hm0M) (hMc (hpow n hn))))
    rw [heq] at hcomm
    exact hcomm
  rintro ⟨c, hN1c⟩
  set N1 := (⁅M, M⁆ : Subgroup F).topologicalClosure with hyp221
  by_cases h1 : ∀ y ∈ N1, y = 1
  · have hcomm : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x := by
      intro x hx y hy
      have h := h1 _ (Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hx hy))
      rw [commutatorElement_def] at h
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = y * x := by rw [h, one_mul]
    by_cases hM1 : ∀ m ∈ M, m = 1
    · exact stepA ⟨1, fun m hm => by rw [hM1 m hm]; exact (Cyc (1 : F)).one_mem⟩
    push Not at hM1
    obtain ⟨m0, hm0M, hm0⟩ := hM1
    obtain ⟨-, C, hCcent, -, -⟩ := hGi m0 hm0
    refine stepA ⟨C, fun x hx => ?_⟩
    rw [← hCcent, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff.1 hh]
    exact hcomm _ hm0M _ hx
  push Not at h1
  obtain ⟨y, hyN1, hy1⟩ := h1
  obtain ⟨-, C, -, -, hCl⟩ := hGi y hy1
  have hyC : y ∈ Cyc C := hCl c (hN1c hyN1) (hN1c hyN1)
  have hCne : C ≠ 1 := by
    intro h
    rw [h] at hyC
    exact hy1 (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.eq_one_of_mem_cyc_one₂ hyC)
  obtain ⟨-, C2, -, hC2n, hC2l⟩ := hGi C hCne
  have hC2C : Cyc C2 ≤ Cyc C := hCl C2 ((hC2l C (grp_self C)) hyC)
  have key : ∀ g ∈ M, ∀ h ∈ Cyc C, g * h * g⁻¹ ∈ Cyc C := by
    intro g hg h hh
    have hz : g * y * g⁻¹ ∈ N1 := gr_n1_normal M hg hyN1
    have hz1 : g * y * g⁻¹ ≠ 1 := by
      intro e
      apply hy1
      have := congrArg (fun w => g⁻¹ * w * g) e
      simpa [mul_assoc] using this
    obtain ⟨-, Cz, -, -, hCzl⟩ := hGi _ hz1
    have h1 : Cyc (g * C * g⁻¹) ≤ Cyc Cz := hCzl _ (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conj_mem_cyc_conj_of_mem₂ g hyC)
    have heq : Cyc Cz = Cyc C :=
      le_antisymm (hCl Cz (hCzl c (hN1c hz) (hN1c hyN1))) (hCzl C (hCl c (hN1c hyN1) (hN1c hz)))
    rw [← heq]
    exact h1 (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conj_mem_cyc_conj_of_mem₂ g hh)
  refine stepA ⟨C, fun m hm => ?_⟩
  have hmN : m ∈ Subgroup.normalizer (Cyc C : Set F) := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · exact key m hm h
    · intro hh
      have := key m⁻¹ (M.inv_mem hm) _ hh
      simpa [mul_assoc] using this
  rw [hC2n] at hmN
  exact hC2C hmN
end

end
end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
