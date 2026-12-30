import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DivisionOffDiscs.ExpansionMembership
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DivisionOffDiscs.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory

section V
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}

theorem finite_polarIndex_le_norm (f : LaurentCoefficientFamily r ℂ_[l]) (ht : ∀ j, Tendsto (f j) atBot (nhds 0)) (η : ℝ) (hη : 0 < η) :
    {p : PolarIndex r | η ≤ ‖po f p‖}.Finite := by
  have hN : ∀ j, ∃ N : ℤ, ∀ i ≤ N, ‖f j i‖ < η := by
    intro j
    have h := (ht j).eventually (Metric.ball_mem_nhds (0 : ℂ_[l]) hη)
    rw [Filter.eventually_atBot] at h
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun i hi => by simpa using hN i hi⟩
  choose N hN using hN
  apply Set.Finite.subset (Set.finite_univ.prod (Set.finite_Iio (∑ j, (-(N j)).toNat)))
  rintro ⟨j, m⟩ hp
  simp only [Set.mem_ofPred_eq, po] at hp
  refine ⟨Set.mem_univ _, ?_⟩
  have hm : m < (-(N j)).toNat := by
    by_contra hc
    have h2 := hN j (-((m : ℤ) + 1)) (by omega)
    linarith
  exact lt_of_lt_of_le hm (Finset.single_le_sum (f := fun j => (-(N j)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

end V

section W
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}

theorem exists_expansion_norm_sub_lt (X : ModelInDiscsAtInfinity M τ C) (y : K) (hy : y ∈ C.A) (ε : ℝ) (hε : 0 < ε) :
    ∃ y₀ : F, X.ex y₀ ∈ C.A ∧ ‖y - X.ex y₀‖ < ε := by
  have hη : 0 < ε / 2 := by positivity
  set η := ε / 2 with hηd
  set f := C.co y with hf
  have hfin := finite_polarIndex_le_norm f ((C.rg f).1 ⟨y, rfl⟩).2 η hη
  set S := hfin.toFinset with hS
  choose g hg using fun z : ℂ_[l] => exists_embedding_norm_sub_lt b z η hη
  refine ⟨algebraMap Ω F (g (f 0 0)) + ∑ p ∈ S, algebraMap Ω F (g (po f p)) * X.fn p, ?_, ?_⟩
  · rw [map_add, map_sum, X.xp.1]
    refine C.A.add_mem (const_mem_regularOffDiscs _) (C.A.sum_mem fun p _ => ?_)
    rw [map_mul, X.xp.1]; exact C.A.mul_mem (const_mem_regularOffDiscs _) (expansion_basisFun_mem X p)
  · refine lt_of_le_of_lt ((C.nr _ η hη.le).2 ?_) (by linarith)
    intro j n
    have hA := ((C.ft y).1.1 hy) j n
    simp only [iota_polarCoeff_eq_coe X] at hA
    have hB : HasSum (fun p => (if p ∈ S then b.j (g (po f p)) else 0) * ((D.a p j n : IntegerSubring₃ k) : ℂ_[l]))
        (∑ p ∈ S, b.j (g (po f p)) * ((D.a p j n : IntegerSubring₃ k) : ℂ_[l])) := by
      have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional (PolarIndex r)) (s := S)
        (f := fun p => (if p ∈ S then b.j (g (po f p)) else 0) * ((D.a p j n : IntegerSubring₃ k) : ℂ_[l]))
        (fun p hp => by simp [hp])
      convert this using 1
      exact Finset.sum_congr rfl fun p hp => by simp [hp]
    have hC := hA.sub hB
    have hbd : ‖(f j n - if n = 0 then f 0 0 else 0) - ∑ p ∈ S, b.j (g (po f p)) * ((D.a p j n : IntegerSubring₃ k) : ℂ_[l])‖ ≤ η := by
      refine padicComplex_norm_hasSum_le hη.le hC fun p => ?_
      rw [← sub_mul]
      refine (norm_mul_le _ _).trans ?_
      have ha : ‖((D.a p j n : IntegerSubring₃ k) : ℂ_[l])‖ ≤ 1 := (D.ec p).2.2.2 j n
      have hc : ‖po f p - if p ∈ S then b.j (g (po f p)) else 0‖ ≤ η := by
        split_ifs with hp
        · rw [norm_sub_rev]; exact (hg _).le
        · rw [sub_zero]
          have : p ∉ {p : PolarIndex r | η ≤ ‖po f p‖} := by simpa [hS] using hp
          simp only [Set.mem_ofPred_eq, not_le] at this
          exact this.le
      calc ‖po f p - (if p ∈ S then b.j (g (po f p)) else 0)‖ * ‖((D.a p j n : IntegerSubring₃ k) : ℂ_[l])‖ ≤ η * 1 :=
            mul_le_mul hc ha (norm_nonneg _) hη.le
        _ = η := mul_one η
    have hco : C.co (y - X.ex (algebraMap Ω F (g (f 0 0)) + ∑ p ∈ S, algebraMap Ω F (g (po f p)) * X.fn p)) j n =
        ((f j n - if n = 0 then f 0 0 else 0) - ∑ p ∈ S, b.j (g (po f p)) * ((D.a p j n : IntegerSubring₃ k) : ℂ_[l])) +
          (if n = 0 then f 0 0 - b.j (g (f 0 0)) else 0) := by
      rw [map_sub, map_add, map_sum, X.xp.1, map_add, map_sum]
      simp only [map_mul, X.xp.1, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, C.cs, co_c_mul_eq_mul_co]
      rw [← hf]
      simp only [X.xp.2.1]
      split_ifs <;> ring
    rw [hco]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hbd ?_)
    split_ifs
    · rw [norm_sub_rev]; exact (hg _).le
    · simpa using hη.le

theorem divisionOffDiscs_of_exact (hX : ExactDivisionOffDiscs) : DivisionOffDiscs := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X c hc hcA k'' x hx hco ε hε
  obtain ⟨x₀, y, hy, hxy⟩ := hX l Ω κ F b M k r D K τ C X c hc hcA k'' x hx hco
  obtain ⟨y₀, hy₀, hn⟩ := exists_expansion_norm_sub_lt X y hy ε hε
  refine ⟨x₀ + c * y₀, y - X.ex y₀, C.A.sub_mem hy hy₀, hn, ?_⟩
  rw [hxy, map_add, map_mul]; ring

end W
end PadicSections.G.LocalCurveModels.Q
