import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.RestrictScalars
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.StableSpan
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.FiniteFamily

noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]

theorem isAlgebraic_of_mem_FN (N : ℕ) (z : ℂ_[l]) (hz : z ∈ PadicCyclotomicLayer l N) : IsAlgebraic ℚ_[l] z := by
  have hA : Algebra.IsAlgebraic ℚ_[l] (PadicCyclotomicLayer l N) := by
    refine IntermediateField.isAlgebraic_adjoin fun x hx => ?_
    have hx' : x ^ l ^ N = 1 := hx
    refine IsIntegral.of_pow (pow_pos (Fact.out : l.Prime).pos N) ?_
    rw [hx']; exact isIntegral_one
  have h1 : IsIntegral ℚ_[l] (⟨z, hz⟩ : PadicCyclotomicLayer l N) := (hA.isAlgebraic _).isIntegral
  exact (h1.map (IsScalarTower.toAlgHom ℚ_[l] (PadicCyclotomicLayer l N) ℂ_[l])).isAlgebraic

theorem isAlgebraic_sum_conjugates_of_mem_span (k : FinitePadicSubfield l) (hn : ∀ σ : Au l, Iso σ → ∀ a ∈ k.1, σ a ∈ k.1)
    (TH : Finset (Au l)) (hTH : IsCosetTransversal₃ IsIsometricChiTrivial (IsIsometryFixingField k) TH) {n : Type} [Fintype n] (v : n → ℂ_[l])
    (hfixv : ∀ g, IsCyclotomicKernelElement k g → ∀ i, g (v i) = v i) (Lmax : ℝ)
    (hγ : ∀ δ > (0 : ℝ), ∃ (γ : Au l) (N : ℕ) (L : ℝ) (R : ℂ_[l] → ℂ_[l]), IsIsometryFixingField k γ ∧ Prj γ N L R ∧
      (∀ a ∈ PadicCyclotomicLayer l N, γ a = a) ∧ 0 ≤ L ∧ L ≤ Lmax ∧ (∀ i, ‖γ (v i) - v i‖ ≤ δ) ∧
      ∀ x ∈ Submodule.span k.1 (Set.range v), γ x ∈ Submodule.span k.1 (Set.range v)) :
    ∀ x ∈ Submodule.span k.1 (Set.range v), IsAlgebraic ℚ_[l] (∑ τ ∈ TH, τ x) := by
  set M := SpanOverSubfield k v
  have := finiteDimensional_spanOverSubfield k v
  set b := Module.finBasis ℚ_[l] M
  set r := Module.finrank ℚ_[l] M
  have bN : ∀ i, ((b i : M) : ℂ_[l]) ∈ Submodule.span k.1 (Set.range v) :=
    fun i => mem_span_of_mem_spanOverSubfield k v _ (b i).2
  choose Bf hBf0 hBf using fun i => exists_norm_apply_sub_le_of_mem_span k v _ (bN i)
  choose Cf hCf0 hCf using fun j => exists_coordinate_norm_bound M (b.coord j)
  set Bs := ∑ i, Bf i
  set Cs := ∑ j, Cf j
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg fun i _ => hBf0 i
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun j _ => hCf0 j
  have hBle : ∀ i, Bf i ≤ Bs := fun i => Finset.single_le_sum (fun j _ => hBf0 j) (Finset.mem_univ i)
  have hCle : ∀ j, Cf j ≤ Cs := fun j => Finset.single_le_sum (fun j _ => hCf0 j) (Finset.mem_univ j)
  have hm0 : 0 ≤ max Lmax 0 := le_max_right _ _
  set P := max Lmax 0 * r * Cs * Bs
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg (mul_nonneg hm0 (Nat.cast_nonneg _)) hCs0) hBs0
  set δ := 1 / (P + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨γ, N, L, R, hγk, hR, hfix, hL0, hLm, hmv, hst⟩ := hγ δ hδ
  have hfixM : ∀ x ∈ Submodule.span k.1 (Set.range v), ∀ g, IsCyclotomicKernelElement k g → g x = x :=
    fun x hx g hg => fixed_of_mem_span_range k v g hg.1.2 (hfixv g hg) x hx
  have hγM : ∀ i, γ ((b i : M) : ℂ_[l]) ∈ M := fun i => mem_spanOverSubfield_of_mem_span k v _ (hst _ (bN i))
  let C : Matrix (Fin r) (Fin r) ℚ_[l] := fun i j => b.repr ⟨_, hγM i⟩ j
  have hexp : ∀ i, γ ((b i : M) : ℂ_[l]) =
      ∑ j, algebraMap ℚ_[l] ℂ_[l] (C i j) * ((b j : M) : ℂ_[l]) := by
    intro i
    have := congrArg (fun y : M => (y : ℂ_[l])) (b.sum_repr ⟨_, hγM i⟩)
    simp only at this
    conv_lhs => rw [← this]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_smul, Algebra.smul_def]
  have hCb : ∀ i j, ‖algebraMap ℚ_[l] ℂ_[l] (C i j) - (if i = j then 1 else 0)‖ ≤ Cs * Bs * δ := by
    intro i j
    have e1 : algebraMap ℚ_[l] ℂ_[l] (C i j) - (if i = j then 1 else 0) =
        algebraMap ℚ_[l] ℂ_[l] (b.coord j (⟨_, hγM i⟩ - b i)) := by
      rw [map_sub, Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, map_sub]
      split_ifs <;> simp [C]
    rw [e1]
    refine (le_of_eq (PadicComplex.norm_extends' l _)).trans ?_
    refine (hCf j _).trans ?_
    have e2 : ((⟨_, hγM i⟩ - b i : M) : ℂ_[l]) = γ ((b i : M) : ℂ_[l]) - ((b i : M) : ℂ_[l]) := rfl
    rw [e2]
    have h3 := hBf i γ δ hγk.2 hmv
    calc Cf j * ‖γ ((b i : M) : ℂ_[l]) - ((b i : M) : ℂ_[l])‖ ≤ Cf j * (Bf i * δ) :=
          mul_le_mul_of_nonneg_left h3 (hCf0 j)
      _ ≤ Cs * (Bs * δ) := mul_le_mul (hCle j) (mul_le_mul_of_nonneg_right (hBle i) hδ.le)
          (mul_nonneg (hBf0 i) hδ.le) hCs0
      _ = Cs * Bs * δ := by ring
  let t : Fin r → ℂ_[l] := fun i => ∑ τ ∈ TH, τ ((b i : M) : ℂ_[l])
  have ht : ∀ i, IsFixedByCyclotomicKernel₂ (t i) := fun i => T7_C_tr k TH hTH _ (fun g hg => hfixM _ (bN i) g hg)
  have htγ : ∀ i, γ (t i) = ∑ j, algebraMap ℚ_[l] ℂ_[l] (C i j) * t j := by
    intro i
    simp only [t, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [apply_comm_of_fixed k hn τ γ (hTH.1 τ hτ).1 hγk _ (fun g hg => hfixM _ (bN i) g hg), hexp i, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, G0_A_fixQ τ (hTH.1 τ hτ).1]
  have hsmall : L * (Fintype.card (Fin r) * (Cs * Bs * δ)) < 1 := by
    rw [Fintype.card_fin]
    have h1 : L * (r * (Cs * Bs * δ)) ≤ P * δ := by
      have hLm' : L ≤ max Lmax 0 := hLm.trans (le_max_left _ _)
      calc L * (r * (Cs * Bs * δ)) = L * (r * Cs * Bs * δ) := by ring
        _ ≤ max Lmax 0 * (r * Cs * Bs * δ) := mul_le_mul_of_nonneg_right hLm'
            (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCs0) hBs0) hδ.le)
        _ = P * δ := by simp only [P]; ring
    have h2 : P * δ < 1 := by
      simp only [δ]
      rw [mul_one_div, div_lt_one (by linarith)]
      linarith
    linarith
  have hkill := T7_D_kill hR hfix t ht C htγ (fun i j => by convert hCb i j) hL0
    (mul_nonneg (mul_nonneg hCs0 hBs0) hδ.le) hsmall
  intro x hx
  have hxM := mem_spanOverSubfield_of_mem_span k v x hx
  have hsr := congrArg (fun y : M => (y : ℂ_[l])) (b.sum_repr ⟨x, hxM⟩)
  simp only at hsr
  have e : ∑ τ ∈ TH, τ x = ∑ i, algebraMap ℚ_[l] ℂ_[l] (b.repr ⟨x, hxM⟩ i) * t i := by
    conv_lhs => rw [← hsr]
    rw [Submodule.coe_sum]
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [Submodule.coe_smul, Algebra.smul_def, map_mul, G0_A_fixQ τ (hTH.1 τ hτ).1]
  rw [e, ← mem_algebraicClosure_iff]
  refine Subfield.sum_mem (algebraicClosure ℚ_[l] ℂ_[l]).toSubfield fun i _ => ?_
  exact (algebraicClosure ℚ_[l] ℂ_[l]).toSubfield.mul_mem (IntermediateField.algebraMap_mem _ _)
    (mem_algebraicClosure_iff.mpr (isAlgebraic_of_mem_FN N _ (hkill i)))

end PadicSections.G.SectionDatumSenTheory
