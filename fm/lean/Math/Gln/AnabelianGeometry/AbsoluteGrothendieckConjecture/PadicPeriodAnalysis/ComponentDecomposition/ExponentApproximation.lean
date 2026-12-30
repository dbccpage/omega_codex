import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Polynomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.QuotientNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def exponentIntegerApprox (S : W4Base p Cp G) : Prop :=
  ∀ n : ℕ, ∀ b ∈ S.lat n, ∀ ε : ℝ, 0 < ε → ∃ m : Fin S.h → ℤ,
    b - scaledLatticeVector S n m ∈ S.T ∧ S.gauss (S.expLin (S.lin (b - scaledLatticeVector S n m)) - 1) ≤ ε

def componentBoundConstCoeff (S : W4Base p Cp G) : Prop :=
  W4Norm S → S.taAreMonomialVariables → ∃ K : ℝ, ∀ C1 : Subfield Cp, IsClosed (C1 : Set Cp) → S.C ≤ C1 →
    C1 ≤ S.F' → TaMonomialOverSubfield S C1 → ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (padicRationalSpace p S.h)) (cf : padicRationalSpace p S.h → Cp), (∀ b ∈ s, b ∈ S.lat n) →
      (∀ b ∈ s, cf b ∈ C1) →
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
      ∀ b ∈ s, ‖cf b‖ ≤ K * S.snorm (∑ a ∈ s, S.mono a (MvPowerSeries.C (cf a)))

theorem mono_sub_mono (S : W4Base p Cp G) (b : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono b f - S.mono b g = S.mono b (f - g) := by
  simp only [W4Base.mono, ← map_sub, AddMonoidAlgebra.single_sub]

theorem neg_eq_mono_C_neg_one_mul (S : W4Base p Cp G) (x : S.Ainf) :
    -x = S.mono 0 (MvPowerSeries.C (-1 : Cp)) * x := by
  have : S.mono 0 (MvPowerSeries.C (-1 : Cp)) = -1 := by
    rw [map_neg, map_one, W4Base.mono, AddMonoidAlgebra.single_neg, map_neg,
      ← AddMonoidAlgebra.one_def, map_one]
  rw [this, neg_one_mul]

theorem componentBoundConstCoeff_of_intExponents (S : W4Base p Cp G) (h0 : spectralNormBasicProps S) (happ : exponentIntegerApprox S) :
    componentBoundIntExponents S → componentBoundConstCoeff S := by
  classical
  intro h4b hW hmono
  obtain ⟨hnn, hadd, hsmul, hmonoG⟩ := h0 hW
  obtain ⟨K, hK⟩ := h4b hW hmono
  set K' := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hK'0 : 0 < K' := by linarith
  refine ⟨K', ?_⟩
  intro C1 hC1 hCC1 hC1F hmo n hTn s cf hs hcf hdist
  set x := ∑ a ∈ s, S.mono a (MvPowerSeries.C (cf a)) with hx
  set ε : ℝ := 1 / (2 * K') with hε
  have hε0 : 0 < ε := by positivity
  have happ' : ∀ b : padicRationalSpace p S.h, ∃ m : Fin S.h → ℤ, b ∈ S.lat n →
      b - scaledLatticeVector S n m ∈ S.T ∧ S.gauss (S.expLin (S.lin (b - scaledLatticeVector S n m)) - 1) ≤ ε := by
    intro b
    by_cases hb : b ∈ S.lat n
    · obtain ⟨m, hm⟩ := happ n b hb ε hε0
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose mm hmm using happ'
  set t : padicRationalSpace p S.h → padicRationalSpace p S.h := fun b => b - scaledLatticeVector S n (mm b) with ht
  have htT : ∀ b ∈ s, t b ∈ S.T := fun b hb => (hmm b (hs b hb)).1
  have hte : ∀ b ∈ s, S.gauss (S.expLin (S.lin (t b)) - 1) ≤ ε := fun b hb => (hmm b (hs b hb)).2
  have hTcl : ∀ b ∈ s, t b ∈ AddSubgroup.closure S.T := fun b hb =>
    AddSubgroup.subset_closure (htT b hb)
  have hinj : Set.InjOn mm s := by
    intro b hb b' hb' hbb
    apply hdist b hb b' hb'
    have : b - b' = t b - t b' := by simp only [ht]; rw [hbb]; abel
    rw [this]
    exact sub_mem (hTcl b hb) (hTcl b' hb')
  set x' := ∑ a ∈ s, S.mono (scaledLatticeVector S n (mm a)) (MvPowerSeries.C (cf a)) with hx'
  have hxe : x = ∑ a ∈ s, S.mono (scaledLatticeVector S n (mm a))
      (MvPowerSeries.C (cf a) * S.expLin (S.lin (t a))) := by
    rw [hx]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation.groupRingMonomial_add_eq_mul_expLin S (htT a ha) (scaledLatticeVector S n (mm a))
      (MvPowerSeries.C (cf a))
    rw [← this]
    congr 1
    simp [ht]
  have hdiff : x - x' = ∑ a ∈ s, S.mono (scaledLatticeVector S n (mm a))
      (MvPowerSeries.C (cf a) * (S.expLin (S.lin (t a)) - 1)) := by
    rw [hxe, hx', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mono_sub_mono, mul_sub, mul_one]
  obtain ⟨M, hM0, hMle, hMatt⟩ : ∃ M : ℝ, 0 ≤ M ∧ (∀ b ∈ s, ‖cf b‖ ≤ M) ∧
      (s.Nonempty → ∃ b ∈ s, ‖cf b‖ = M) := by
    by_cases hne : s.Nonempty
    · obtain ⟨b0, hb0, hmax⟩ := Finset.exists_max_image s (fun b => ‖cf b‖) hne
      exact ⟨‖cf b0‖, norm_nonneg _, hmax, fun _ => ⟨b0, hb0, rfl⟩⟩
    · exact ⟨0, le_rfl, fun b hb => absurd ⟨b, hb⟩ hne, fun h => absurd h hne⟩
  have hmemOP : ∀ a ∈ s, MvPowerSeries.C (cf a) * (S.expLin (S.lin (t a)) - 1) ∈ S.PolydiscTateAlgebra ⊤ := by
    intro a ha
    refine Subring.mul_mem _ (C_mem_OP S _) (Subring.sub_mem _ ?_ (Subring.one_mem _))
    refine ⟨AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation.isRestricted_expLin_of_small S ?_, fun _ => Subfield.mem_top _⟩
    exact (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation.mem_smallExponents_iff S).mp (htT a ha)
  have hsumle : ∀ (u : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ u, f a ∈ S.PolydiscTateAlgebra ⊤) → ∀ B : ℝ, 0 ≤ B → (∀ a ∈ u, S.gauss (f a) ≤ B) →
      (∑ a ∈ u, S.mono (scaledLatticeVector S n (mm a)) (f a)) ∈ S.A n ⊤ ∧
        S.snorm (∑ a ∈ u, S.mono (scaledLatticeVector S n (mm a)) (f a)) ≤ B := by
    intro u f hf B hB hfB
    induction u using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨Subring.zero_mem _, ?_⟩
      have h := hsmul n 0 (Subring.zero_mem _) 0
      simp only [mul_zero, norm_zero, zero_mul] at h
      rw [h]; exact hB
    | insert a u ha ih =>
      rw [Finset.sum_insert ha]
      have ih' := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
        (fun b hb => hfB b (Finset.mem_insert_of_mem hb))
      have hm := mono_mem_levelAlgebra_top S (scaledLatticeVector_mem S n (mm a)) (hf a (Finset.mem_insert_self a u))
      refine ⟨Subring.add_mem _ hm ih'.1, (hadd n _ hm _ ih'.1).trans (max_le ?_ ih'.2)⟩
      rw [hmonoG _ _ (hf a (Finset.mem_insert_self a u))]
      exact hfB a (Finset.mem_insert_self a u)
  have hsd : S.snorm (x - x') ≤ M * ε := by
    rw [hdiff]
    refine (hsumle s _ hmemOP (M * ε) (by positivity) ?_).2
    intro a ha
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_C_mul₂]
    exact mul_le_mul (hMle a ha) (hte a ha) (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) hM0
  have hmemA : ∀ a ∈ s, ∀ f : S.PS, f ∈ S.PolydiscTateAlgebra ⊤ → S.mono (scaledLatticeVector S n (mm a)) f ∈ S.A n ⊤ :=
    fun a _ f hf => mono_mem_levelAlgebra_top S (scaledLatticeVector_mem S n _) hf
  have hx'A : x' ∈ S.A n ⊤ :=
    Subring.sum_mem _ fun a ha => hmemA a ha _ (C_mem_OP S _)
  have hdA : x - x' ∈ S.A n ⊤ := by
    rw [hdiff]; exact Subring.sum_mem _ fun a ha => hmemA a ha _ (hmemOP a ha)
  have hxA : x ∈ S.A n ⊤ := by
    have : x = (x - x') + x' := by abel
    rw [this]; exact Subring.add_mem _ hdA hx'A
  have hx'le : S.snorm x' ≤ max (S.snorm x) (M * ε) := by
    have e : x' = x + (-(x - x')) := by abel
    have hnegA : -(x - x') ∈ S.A n ⊤ := Subring.neg_mem _ hdA
    rw [e]
    refine (hadd n x hxA _ hnegA).trans (max_le_max le_rfl ?_)
    rw [neg_eq_mono_C_neg_one_mul S, hsmul n _ hdA, norm_neg, norm_one, one_mul]
    exact hsd
  have hF4b : ∀ b ∈ s, ‖cf b‖ ≤ K * S.snorm x' := by
    intro b hb
    have h := hK C1 hC1 hCC1 hC1F hmo n hTn (s.image mm)
      (fun m => cf (Function.invFunOn mm (s : Set (padicRationalSpace p S.h)) m))
      (by
        intro m hm
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
        have := Function.invFunOn_eq (f := mm) ⟨a, ha, rfl⟩
        exact hcf _ (Function.invFunOn_mem (f := mm) ⟨a, ha, rfl⟩))
      (by
        intro m1 hm1 m2 hm2 h12
        obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hm1
        obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hm2
        have : a1 - a2 = (scaledLatticeVector S n (mm a1) - scaledLatticeVector S n (mm a2)) + (t a1 - t a2) := by
          simp only [ht]; abel
        rw [hdist a1 ha1 a2 ha2 (by
          rw [this]; exact add_mem h12 (sub_mem (hTcl a1 ha1) (hTcl a2 ha2)))])
      (mm b) (Finset.mem_image_of_mem _ hb)
    have hinv : ∀ a ∈ s, Function.invFunOn mm (s : Set (padicRationalSpace p S.h)) (mm a) = a :=
      fun a ha => hinj.leftInvOn_invFunOn ha
    rw [hinv b hb, Finset.sum_image (fun a ha a' ha' h => hinj ha ha' h)] at h
    convert h using 3
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hinv a ha]
  intro b hb
  have hKK : K ≤ K' := le_max_left _ _
  have hmain : ∀ b ∈ s, ‖cf b‖ ≤ max (K' * S.snorm x) (M / 2) := by
    intro b' hb'
    refine (hF4b b' hb').trans ?_
    refine (mul_le_mul_of_nonneg_right hKK (hnn _)).trans ?_
    refine (mul_le_mul_of_nonneg_left hx'le hK'0.le).trans ?_
    rw [mul_max_of_nonneg _ _ hK'0.le]
    refine max_le_max le_rfl (le_of_eq ?_)
    rw [hε]; field_simp
  obtain ⟨b0, hb0, hb0M⟩ := hMatt ⟨b, hb⟩
  have h1 := hmain b0 hb0
  rw [hb0M] at h1
  rcases le_max_iff.mp h1 with h | h
  · exact (hMle b hb).trans h
  · have : M = 0 := by linarith
    have := hMle b hb
    rw [‹M = 0›] at this
    exact this.trans (mul_nonneg hK'0.le (hnn _))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
