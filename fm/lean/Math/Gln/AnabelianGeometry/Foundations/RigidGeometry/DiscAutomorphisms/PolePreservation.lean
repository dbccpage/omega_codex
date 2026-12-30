import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.SubstitutionInverse
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section O6K
variable {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S]

theorem fubini_exists_hasSum_rows_and_columns {α β : Type} (G : α × β → S) (hG : Tendsto G cofinite (𝓝 0)) (R : α → S) (Cc : β → S)
    (hR : ∀ a, HasSum (fun b => G (a, b)) (R a)) (hC : ∀ b, HasSum (fun a => G (a, b)) (Cc b)) :
    ∃ s, HasSum R s ∧ HasSum Cc s := by
  have hGs : Summable G := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hG
  refine ⟨∑' q, G q, hGs.hasSum.prod_fiberwise hR, ?_⟩
  have h2 : HasSum (G ∘ Equiv.prodComm β α) (∑' q, G q) := (Equiv.hasSum_iff _).2 hGs.hasSum
  exact h2.prod_fiberwise (fun b => hC b)

theorem tendsto_mul_prod_cofinite_zero {α β : Type} (f : α → S) (hf : Tendsto f cofinite (𝓝 0)) (g : α → β → S)
    (hg : ∀ a, Tendsto (g a) cofinite (𝓝 0)) (hg1 : ∀ a b, ‖g a b‖ ≤ 1) :
    Tendsto (fun q : α × β => f q.1 * g q.1 q.2) cofinite (𝓝 0) := by
  apply fin_tend
  intro ε hε
  have hA : {a | ε ≤ ‖f a‖}.Finite := by
    have := (tendsto_order.1 (tendsto_norm_zero.comp hf)).2 ε (by simpa using hε)
    rw [Filter.eventually_cofinite] at this
    refine this.subset (fun a ha => ?_)
    simp only [Set.mem_setOf_eq, Function.comp, not_lt] at ha ⊢
    exact ha
  have hB : ∀ a, {b | ε / (‖f a‖ + 1) ≤ ‖g a b‖}.Finite := fun a => by
    have := (tendsto_order.1 (tendsto_norm_zero.comp (hg a))).2 (ε / (‖f a‖ + 1)) (by simpa using by positivity)
    rw [Filter.eventually_cofinite] at this
    refine this.subset (fun b hb => ?_)
    simp only [Set.mem_setOf_eq, Function.comp, not_lt] at hb ⊢
    exact hb
  refine (hA.biUnion (fun a _ => (Set.finite_singleton a).prod (hB a))).subset (fun q hq => ?_)
  simp only [Set.mem_setOf_eq, norm_mul] at hq
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_setOf_eq]
  have h1 := hg1 q.1 q.2
  have h0 := norm_nonneg (f q.1)
  have hg0 := norm_nonneg (g q.1 q.2)
  refine ⟨q.1, ?_, rfl, ?_⟩
  · nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem tendsto_cofinite_of_atBot_atTop {h : ℤ → S} (h1 : Tendsto h atBot (𝓝 0)) (h2 : Tendsto h atTop (𝓝 0)) :
    Tendsto h cofinite (𝓝 0) := by
  rw [Int.cofinite_eq]; exact h1.sup h2

end O6K

section O6K2
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr r S K)

theorem tendsto_polarCoeff_cofinite_zero (x : K) : Tendsto (fun p : PolarIndex r => po (L.co x) p) cofinite (𝓝 0) := by
  apply fin_tend
  intro ε hε
  have hev : ∀ᶠ n in atBot, ∀ j, ‖L.co x j n‖ < ε := Filter.eventually_all.2 (fun j =>
    (tendsto_order.1 (tendsto_norm_zero.comp (tendsto_laurentCoeff_atBot₂ L x j))).2 ε (by simpa using hε))
  obtain ⟨N0, hN0⟩ := eventually_atBot.1 hev
  refine ((Set.finite_univ (α := Fin (r + 1))).prod (Set.finite_lt_nat (-N0).toNat)).subset (fun p hp => ?_)
  simp only [Set.mem_setOf_eq, po] at hp
  simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_setOf_eq]
  by_contra h
  push_neg at h
  have := hN0 (-(p.2 + 1 : ℕ) : ℤ) (by omega) p.1
  push_cast at this
  linarith

end O6K2

section O6K3
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem integerEmbedding_eq_coe (hι : C.ι = (IntegerSubring₃ k).subtype) (c : IntegerSubring₃ k) : C.ι c = (c : ℂ_[l]) := by rw [hι]; rfl

theorem coeff_expansion_polarFunction (p : PolarIndex r) : C.co (X.ex (X.fn p)) = fun j n => (D.a p j n : ℂ_[l]) := X.xp.2.1 p

theorem expansion_polarFunction_mem_A (p : PolarIndex r) : X.ex (X.fn p) ∈ C.A := by
  rw [(C.ft _).1]
  intro j n
  rw [coeff_expansion_polarFunction X p]
  by_cases hp : p ∈ D.Γ
  · have h0 := (D.ec p).1 hp
    simp only [h0, Pi.zero_apply, ZeroMemClass.coe_zero, po, zero_mul, sub_zero, ite_self]
    exact hasSum_zero
  · have h00 := (D.ec p).2.1
    simp only [h00, ZeroMemClass.coe_zero, ite_self, sub_zero]
    refine (hasSum_ite_eq p ((D.a p j n : ℂ_[l]))).congr_fun (fun p' => ?_)
    by_cases hp' : p' ∈ D.Γ
    · have : p' ≠ p := fun h => hp (h ▸ hp')
      rw [if_neg this, (D.ec p').1 hp']
      simp
    · have e := (D.ec p).2.2.1 p' hp' hp
      change ((po (D.a p) p' : IntegerSubring₃ k) : ℂ_[l]) * C.ι (D.a p' j n) = _
      rw [e, integerEmbedding_eq_coe X.pl.2.1]
      by_cases h : p' = p
      · subst h; simp
      · simp [h]

theorem expansion_map_mem_A (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (a : F) (ha : X.ex a ∈ C.A) : X.ex (s.σ a) ∈ C.A := by
  rw [((X.xp.2.2 _).1)]
  have h := ((X.xp.2.2 a).1).1 ha
  intro P hP
  have h1 : a ∉ (HPlace.push s.inv P).1 := fun h2 => hP (map_mem_of_mem_push_inv s P a h2)
  obtain ⟨j, hj⟩ := h _ h1
  have := push_place_over_imageDisc X s he j _ hj
  rw [HPlace.push_inv] at this
  exact ⟨_, this⟩

end O6K3
end PadicSections.G.LocalCurveModels
