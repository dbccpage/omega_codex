import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GlobalIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.ClassMembership

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity GeneralLinearForms.Proofs₂.OpenFinitePart

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem nr0 {S : Set (Pl k)} {M : (Ad k)ˣ} {y : G k m} (h : Near S 0 M y) : glInfiniteComponent y = 1 :=
  Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))

theorem zGk (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (hm : St_mat) (M : (Ad k)ˣ) (κ : G k m) (F : G k m → ℂ) (hZ : IsInvariantUnipotentTrivialColumns 0 F) :
    IsInvariantUnipotentTrivialColumns 0 ((FinitePartPreimage (D M κ)).indicator F) := by
  intro y g hy
  have hy' : Uni y := ((hm _ m).z0 y).2.1.2 hy
  have e : y * g ∈ FinitePartPreimage (D M κ) ↔ g ∈ FinitePartPreimage (D M κ) := by
    rw [mem_Ct_iff_finite_part_mem, mem_Ct_iff_finite_part_mem, fin_mul hc]
    exact D_left hm M κ _ _ (uni_fin hb hc y hy') (ginf_fin_eq_one hc y)
  by_cases hg : g ∈ FinitePartPreimage (D M κ)
  · rw [Set.indicator_of_mem (e.2 hg), Set.indicator_of_mem hg, hZ y g hy]
  · rw [Set.indicator_of_notMem (fun h => hg (e.1 h)), Set.indicator_of_notMem hg]

theorem sGk (hc : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) (κ g : G k m) (hg : g ∈ FinitePartPreimage (D M κ)) :
    ∃ (y : G k m) (x : GL (Fin m) (EE k)) (σ : G k m), Uni y ∧ Near Set.univ 0 M σ ∧ g = y * jE x * κ * σ := by
  obtain ⟨y, σ, hy, hy1, hσ, e⟩ := (mem_Ct_iff_finite_part_mem _ _).1 hg
  refine ⟨y, glInfiniteComponent g, σ, hy, hσ, ?_⟩
  calc g = jE (glInfiniteComponent g) * fin g := eq_fin g
    _ = jE (glInfiniteComponent g) * (y * κ * σ) := by rw [e]
    _ = (jE (glInfiniteComponent g) * y) * κ * σ := by simp only [mul_assoc]
    _ = _ := by rw [arch_embedding_comm_of_infinite_part_eq_one hc _ y hy1]

theorem mGk (hc : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) (κ : G k m) (hκ : glInfiniteComponent κ = 1) (x : GL (Fin m) (EE k)) (σ : G k m)
    (hσ : Near Set.univ 0 M σ) : jE x * κ * σ ∈ FinitePartPreimage (D M κ) := by
  rw [mem_Ct_iff_finite_part_mem, fin_mul hc, fin_mul hc, finite_part_arch_embedding hc, fin_id hc κ hκ, fin_id hc σ (nr0 hσ)]
  exact ⟨1, σ, uni_one, map_one _, hσ, rfl⟩

def ee {N : ℕ} (M : (Ad k)ˣ) (z : Fin N → G k m) (j : Fin N) : ℂ := if ∃ i < j, D M (z i) = D M (z j) then 0 else 1

theorem hsum (hc : AdelicGLComponentProperties k m) (hm : St_mat) {N : ℕ} (M : (Ad k)ˣ) (z : Fin N → G k m) (F : G k m → ℂ)
    (hsup : ∀ g, F g ≠ 0 → ∃ j, fin g ∈ D M (z j)) (g : G k m) :
    F g = ∑ j, ee M z j * (FinitePartPreimage (D M (z j))).indicator F g := by
  by_cases hg : F g = 0
  · rw [hg]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    by_cases h : g ∈ FinitePartPreimage (D M (z j))
    · rw [Set.indicator_of_mem h, hg, mul_zero]
    · rw [Set.indicator_of_notMem h, mul_zero]
  · obtain ⟨j, hj⟩ := hsup g hg
    obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => fin g ∈ D M (z j)) id
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    replace hj₀ := (Finset.mem_filter.1 hj₀).2
    rw [Finset.sum_eq_single j₀ (fun j _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h),
      Set.indicator_of_mem ((mem_Ct_iff_finite_part_mem _ g).2 hj₀)]
    · have : ee M z j₀ = 1 := by
        unfold ee
        rw [if_neg]
        rintro ⟨i, hi, he⟩
        have := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, he ▸ hj₀⟩)
        exact absurd hi (not_lt.2 this)
      rw [this, one_mul]
    · by_cases h : g ∈ FinitePartPreimage (D M (z j))
      · have h1 := hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have : ee M z j = 0 := by
          unfold ee
          rw [if_pos]
          exact ⟨j₀, lt_of_le_of_ne h1 (Ne.symm hne), D_eq hm hc M hj₀ h⟩
        rw [this, zero_mul]
      · rw [Set.indicator_of_notMem h, mul_zero]

end GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition
