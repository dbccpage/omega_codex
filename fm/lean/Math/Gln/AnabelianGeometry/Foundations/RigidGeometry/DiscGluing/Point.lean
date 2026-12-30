import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.SpanningRows
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.CoefficientShift
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.ExpansionOnDisc
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem eq_zero_below_order_sub {S : Type} [NormedCommRing S] [NoZeroDivisors S] (y t n : ℤ → S)
    (hmu : ∀ k, HasSum (fun i => y i * t (k - i)) (n k)) (Q0 : ℤ) (hy : ∀ i < Q0, y i = 0)
    (o : ℤ) (ht0 : t o ≠ 0) (ht : ∀ i < o, t i = 0) (a : ℤ) (hn : ∀ i < a, n i = 0) :
    ∀ i < a - o, y i = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0, hyi0⟩ := hne
  have hbdd : ∃ c : ℤ, ∀ z : ℤ, y z ≠ 0 → c ≤ z :=
    ⟨Q0, fun z hz => by by_contra h; exact hz (hy z (by omega))⟩
  obtain ⟨e, he, hmin⟩ := Int.exists_least_of_bdd hbdd ⟨i0, hyi0⟩
  have hs : HasSum (fun i => y i * t (e + o - i)) (y e * t o) := by
    have := hasSum_single (f := fun i => y i * t (e + o - i)) e (fun i hi => by
      rcases lt_or_gt_of_ne hi with h | h
      · have h0 : y i = 0 := by
          by_contra hh
          have := hmin i hh
          omega
        simp [h0]
      · have h0 : t (e + o - i) = 0 := ht _ (by omega)
        simp [h0])
    convert this using 1
    simp
  have h1 := (hmu (e + o)).unique hs
  have hle := hmin i0 hyi0
  have h2 : n (e + o) = 0 := hn _ (by omega)
  rw [h2] at h1
  exact mul_ne_zero he ht0 h1.symm

section G
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

private theorem coeff_mul_monomial_shift (y : K) (ν : Fin (r + 1) → ℤ) (j : Fin (r + 1)) (i : ℤ) :
    C.co (y * mo C ν) j i = C.co y j (i - ν j) :=
  PoleBoundCriterion.coeff_mul_of_coeff_eq_single C (congrFun (PoleBoundCriterion.coeff_monomial_eq_single C ν) j) y i
end G

section H
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {S' : Sv P r'} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)

theorem SyQ_div {m n' q₀ q' : ℕ} {x y s s' : F'} {U : S'.K} {o : Fin (r' + 1) → ℤ}
    (hoq : ∀ j', (m : ℤ) + n' + o j' ≤ q') (hx : ExpansionIsSectionAtLevel X' m x)
    (hs' : X'.ex s' * U * mo S'.C (fun _ => (n' : ℤ)) ∈ S'.C.B)
    (ho : ∀ j', HasOrderAt₄ S'.C (X'.ex s * U) j' (o j')) (hy : ExpansionIsSectionAtLevel X' q₀ y) (hys : y * s = x * s') : ExpansionIsSectionAtLevel X' q' y := by
  unfold ExpansionIsSectionAtLevel IsTwistedSectionAtLevel at hx hy ⊢
  have hP := mul_mem hx.2 hs'
  refine ⟨hy.1, ?_⟩
  have hyB := hy.2
  rw [DeL.mem_B_iff_coeff_neg_eq_zero] at hyB hP ⊢
  intro j i hi
  rw [coeff_mul_monomial_shift]
  simp only [mul_one]
  have hN : X'.ex y * (X'.ex s * U) = X'.ex x * X'.ex s' * U := by
    rw [← mul_assoc, ← map_mul, hys, map_mul]
  have key := eq_zero_below_order_sub (S'.C.co (X'.ex y) j) (S'.C.co (X'.ex s * U) j) (S'.C.co (X'.ex x * X'.ex s' * U) j)
    (fun k => by rw [← hN]; exact S'.C.mu _ _ j k) (-(q₀ : ℤ)) ?_ (o j) (ho j).1 (ho j).2 (-((m : ℤ) + n')) ?_
  · exact key _ (by have := hoq j; omega)
  · intro i' hi'
    have := hyB j (i' + q₀) (by omega)
    rw [coeff_mul_monomial_shift, mul_one] at this
    simpa using this
  · intro i' hi'
    have := hP j (i' + m + n') (by omega)
    have e : ∀ A1 A2 A3 A4 A5 : S'.K, A1 * 1 * A4 * (A2 * A3 * A5) = A1 * A2 * A3 * A4 * A5 := by
      intros; ring
    rw [e, coeff_mul_monomial_shift, coeff_mul_monomial_shift] at this
    simpa using this

theorem generatorCombination_mul {q1 q2 q3 : ℕ} (μ : PoleGeneratorIndex S'.D q1 → PoleGeneratorIndex S'.D q2 → PoleGeneratorIndex S'.D q3 → Ω)
    (hμ : ∀ a b, PoleGenerator X' q1 a * PoleGenerator X' q2 b = GeneratorCombination X' q3 (μ a b)) (ξ : PoleGeneratorIndex S'.D q1 → Ω) (η : PoleGeneratorIndex S'.D q2 → Ω) :
    GeneratorCombination X' q1 ξ * GeneratorCombination X' q2 η = GeneratorCombination X' q3 (fun c => ∑ a, ∑ b, μ a b c * ξ a * η b) := by
  have h1 : ∀ a b, (ξ a • PoleGenerator X' q1 a) * (η b • PoleGenerator X' q2 b) = ∑ c, (μ a b c * ξ a * η b) • PoleGenerator X' q3 c := by
    intro a b
    rw [smul_mul_smul_comm, hμ, GeneratorCombination, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul]
    congr 1
    ring
  rw [GeneratorCombination, GeneratorCombination, Finset.sum_mul_sum]
  simp_rw [h1]
  rw [GeneratorCombination]
  simp_rw [Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm

theorem generatorCombination_inj_of_linearIndependent {q : ℕ} (hli : LinearIndependent Ω (PoleGenerator X' q)) {v1 v2 : PoleGeneratorIndex S'.D q → Ω}
    (h : GeneratorCombination X' q v1 = GeneratorCombination X' q v2) : v1 = v2 := by
  have h0 : ∑ p, (v1 - v2) p • PoleGenerator X' q p = 0 := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact h
  funext p
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 p)

theorem SyQ_poleBoundCombination {q Q : ℕ} (Em : Set (PoleGeneratorIndex S'.D Q → Ω))
    (hEm : ∀ x, ExpansionIsSectionAtLevel X' Q x ↔ ∃ v, x = GeneratorCombination X' Q v ∧ ∀ e ∈ Em, ∑ p, e p * v p = 0)
    (hg : ∀ p, ExpansionIsSectionAtLevel X' Q (PoleGenerator X' q p)) (v : PoleGeneratorIndex S'.D q → Ω) : ExpansionIsSectionAtLevel X' Q (GeneratorCombination X' q v) := by
  have hadd : ∀ x y, ExpansionIsSectionAtLevel X' Q x → ExpansionIsSectionAtLevel X' Q y → ExpansionIsSectionAtLevel X' Q (x + y) := by
    intro x y hx hy
    obtain ⟨v1, rfl, h1⟩ := (hEm _).1 hx
    obtain ⟨v2, rfl, h2⟩ := (hEm _).1 hy
    refine (hEm _).2 ⟨v1 + v2, ?_, fun e he => ?_⟩
    · simp [GeneratorCombination, add_smul, Finset.sum_add_distrib]
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1 e he, h2 e he, add_zero]
  have hsm : ∀ (c : Ω) x, ExpansionIsSectionAtLevel X' Q x → ExpansionIsSectionAtLevel X' Q (c • x) := by
    intro c x hx
    obtain ⟨v1, rfl, h1⟩ := (hEm _).1 hx
    refine (hEm _).2 ⟨c • v1, ?_, fun e he => ?_⟩
    · simp [GeneratorCombination, Finset.smul_sum, smul_smul]
    · have : ∑ p, e p * (c • v1) p = c * ∑ p, e p * v1 p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [this, h1 e he, mul_zero]
  have h0 : ExpansionIsSectionAtLevel X' Q 0 := (hEm 0).2 ⟨0, by simp [GeneratorCombination], fun e _ => by simp⟩
  unfold GeneratorCombination
  exact Finset.sum_induction _ (ExpansionIsSectionAtLevel X' Q) hadd h0 fun p _ => hsm _ _ (hg p)
end H

theorem SyQ_holds (h2L : GeneratorsFreeConstantSystem) (h2Lb : GeneratorSpanPoleBound) : SpanningRowsAtPoint := by
  intro l f r' _ k ρ R Ω κ _ _ _ P b S' F' _ _ M' τ' X' m n' q q' q'' G0 hG0 μ μ' hμ hμ' KEm hKEm U o hoq Si' K' hK' hK'2
    σ hσ0 hσo p w hw hspan
  have L2 := fun Q => h2L l f r' k ρ R Ω κ P b S' F' M' τ' X' Q G0 hG0
  let Lc := Fintype.linearCombination Ω (PoleGenerator X' m)
  have hLc : ∀ v, Lc v = GeneratorCombination X' m v := fun v => by
    simp [Lc, Fintype.linearCombination_apply, GeneratorCombination]
  have hrange : (Set.range fun i => ∑ a, w i a • PoleGenerator X' m a) = Lc '' Set.range w := by
    rw [← Set.range_comp]
    congr 1
  have hmem : ∀ ξ, ξ ∈ Submodule.span Ω (Set.range w) ↔ ξ ∈ KEm ∧ ∀ σ' ∈ K', ∃ x' : PoleGeneratorIndex S'.D q' → Ω,
      ∀ c, ∑ a, ∑ b, μ a b c * ξ a * σ' b = ∑ a, ∑ b, μ' a b c * σ a * x' b := fun ξ =>
    SetLike.mem_coe.symm.trans (Set.ext_iff.1 hspan ξ)
  refine ⟨fun i hi0 => ?_, fun x => ?_⟩
  · have h := generatorCombination_inj_of_linearIndependent X' (L2 m).1 (v1 := w i) (v2 := 0) (by simpa [GeneratorCombination] using hi0)
    exact hw.ne_zero i h
  · rw [hrange, Submodule.span_image, Submodule.mem_map]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      obtain ⟨hξK, hξN⟩ := (hmem ξ).1 hξ
      rw [hLc]
      refine ⟨(hKEm _).2 ⟨ξ, hξK, rfl⟩, fun s' hs' => ?_⟩
      obtain ⟨σ', hσ'K, rfl⟩ := (hK' s').1 hs'
      obtain ⟨x', hx'⟩ := hξN σ' hσ'K
      refine ⟨q' + G0, ?_⟩
      have he : GeneratorCombination X' m ξ * GeneratorCombination X' q σ' = GeneratorCombination X' q σ * GeneratorCombination X' q' x' := by
        rw [generatorCombination_mul X' μ hμ, generatorCombination_mul X' μ' hμ']
        congr 1
        funext c
        exact hx' c
      have hq : GeneratorCombination X' q σ * GeneratorCombination X' q' x' / GeneratorCombination X' q σ = GeneratorCombination X' q' x' := by
        field_simp
      rw [he, hq]
      obtain ⟨Em, -, hEm⟩ := (L2 (q' + G0)).2.1 (q' + G0) le_rfl
      exact SyQ_poleBoundCombination X' Em hEm (fun p => h2Lb l f r' k ρ R Ω κ P b S' F' M' τ' X' q' G0 hG0 p) x'
    · rintro ⟨hx, hxs⟩
      obtain ⟨ξ, hξK, rfl⟩ := (hKEm x).1 hx
      refine ⟨ξ, (hmem ξ).2 ⟨hξK, fun σ' hσ'K => ?_⟩, hLc ξ⟩
      have hs' : Si' (GeneratorCombination X' q σ') := (hK' _).2 ⟨σ', hσ'K, rfl⟩
      obtain ⟨q₀, hq₀⟩ := hxs _ hs'
      have hys : GeneratorCombination X' m ξ * GeneratorCombination X' q σ' / GeneratorCombination X' q σ * GeneratorCombination X' q σ = GeneratorCombination X' m ξ * GeneratorCombination X' q σ' := by
        field_simp
      have hy := SyQ_div X' hoq hx (hK'2 _ hs').2 hσo hq₀ hys
      obtain ⟨Em, -, hEm⟩ := (L2 q').2.1 q' le_rfl
      obtain ⟨x', hx'eq, -⟩ := (hEm _).1 hy
      refine ⟨x', fun c => ?_⟩
      have he : GeneratorCombination X' m ξ * GeneratorCombination X' q σ' = GeneratorCombination X' q σ * GeneratorCombination X' q' x' := by
        rw [← hx'eq]
        field_simp
      rw [generatorCombination_mul X' μ hμ, generatorCombination_mul X' μ' hμ'] at he
      exact congrFun (generatorCombination_inj_of_linearIndependent X' (L2 q'').1 he) c
end PadicSections.G.LocalCurveModels.Q
