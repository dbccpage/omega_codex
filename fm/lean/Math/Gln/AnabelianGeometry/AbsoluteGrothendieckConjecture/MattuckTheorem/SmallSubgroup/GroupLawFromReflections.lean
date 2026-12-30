import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.LocalGroupLaw.StrictDerivative

namespace AbsoluteGrothendieck.CurvePlaceCharts
open Metric Filter Topology
section
variable {C : Type} [NontriviallyNormedField C] {G : Type} [AddCommGroup G]

def isLocalUniqueSolution (C : Type) [NontriviallyNormedField C] {E F : Type} [NormedAddCommGroup E] [NormedSpace C E]
    [NormedAddCommGroup F] [NormedSpace C F] (cA : E → G) (cB : F → G) (β : E → F) : Prop :=
  β 0 = 0 ∧ (∃ L : E →L[C] F, HasStrictFDerivAt β L 0) ∧
    ∀ᶠ p : E × F in 𝓝 0, (cA p.1 + cB p.2 = 0 ↔ p.2 = β p.1)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace C E] [NormedAddCommGroup F] [NormedSpace C F]
  {cA : E → G} {cB : F → G} {β : E → F}

theorem co_tend (h : isLocalUniqueSolution C cA cB β) : Tendsto β (𝓝 0) (𝓝 0) := by
  obtain ⟨h0, ⟨L, hL⟩, -⟩ := h
  simpa [h0] using hL.continuousAt.tendsto

theorem co_ev (h : isLocalUniqueSolution C cA cB β) : ∀ᶠ a : E in 𝓝 0, cA a + cB (β a) = 0 := by
  have ht : Tendsto (fun a : E => (a, β a)) (𝓝 0) (𝓝 ((0 : E), (0 : F))) := tendsto_id.prodMk_nhds (co_tend h)
  exact (ht.eventually h.2.2).mono fun a ha => ha.2 rfl

theorem co_fst : Tendsto (fun p : E × F => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto (0 : E × F)
theorem co_snd : Tendsto (fun p : E × F => p.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto (0 : E × F)

theorem co_inj {β' : F → E} (h : isLocalUniqueSolution C cA cB β) (h' : isLocalUniqueSolution C cB cA β') :
    ∀ᶠ p : E × E in 𝓝 0, cA p.1 = cA p.2 → p.1 = p.2 := by
  have t1 : Tendsto (fun p : E × E => (β p.1, p.1)) (𝓝 0) (𝓝 ((0 : F), (0 : E))) :=
    ((co_tend h).comp co_fst).prodMk_nhds co_fst
  have t2 : Tendsto (fun p : E × E => (β p.1, p.2)) (𝓝 0) (𝓝 ((0 : F), (0 : E))) :=
    ((co_tend h).comp co_fst).prodMk_nhds co_snd
  filter_upwards [t1.eventually h'.2.2, t2.eventually h'.2.2, co_fst.eventually (co_ev h)] with p k1 k2 k3 he
  have e1 : p.1 = β' (β p.1) := k1.1 (by rw [add_comm]; exact k3)
  have e2 : p.2 = β' (β p.1) := k2.1 (show cB (β p.1) + cA p.2 = 0 by rw [add_comm, ← he]; exact k3)
  rw [e2]; exact e1
end

theorem co_abs (hG : GroupProperty) {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    {I : Type} [Fintype I] {G : Type} [AddCommGroup G] {c c₁ c₂ : (I → C) → G} {R₁ R₂ R : (I → C) → (I → C)}
    {β : (I ⊕ I → C) → (I → C)} {l : ℕ} (hl : ‖(l : C)‖ = 1) (hc : c 0 = 0) (h1 : isLocalUniqueSolution C c c₁ R₁)
    (h2 : isLocalUniqueSolution C c c₂ R₂) (h3 : isLocalUniqueSolution C c₁ c R)
    (h4 : isLocalUniqueSolution C (fun z : I ⊕ I → C => c₁ (fun i => z (Sum.inl i)) + c₂ (fun i => z (Sum.inr i))) c β) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ U : AddSubgroup G, (U : Set G) = c '' Metric.closedBall 0 r ∧
      (∀ x ∈ U, ∃ z ∈ U, l • z = x) ∧ ∀ x ∈ U, l • x = 0 → x = 0 := by
  obtain ⟨L₁, d1⟩ := h1.2.1
  obtain ⟨L₂, d2⟩ := h2.2.1
  obtain ⟨L, d⟩ := h4.2.1
  let M : (I → C) × (I → C) →L[C] (I ⊕ I → C) := ContinuousLinearMap.pi fun i => Sum.elim
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst C (I → C) (I → C)))
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd C (I → C) (I → C))) i
  have e1 : HasStrictFDerivAt (fun p : (I → C) × (I → C) => R₁ p.1) _ 0 :=
    HasStrictFDerivAt.comp 0 (g := R₁) d1 (ContinuousLinearMap.fst C (I → C) (I → C)).hasStrictFDerivAt
  have e2 : HasStrictFDerivAt (fun p : (I → C) × (I → C) => R₂ p.2) _ 0 :=
    HasStrictFDerivAt.comp 0 (g := R₂) d2 (ContinuousLinearMap.snd C (I → C) (I → C)).hasStrictFDerivAt
  have e3 : HasStrictFDerivAt (fun p : (I → C) × (I → C) => M (R₁ p.1, R₂ p.2)) _ 0 :=
    HasStrictFDerivAt.comp 0 (g := M) M.hasStrictFDerivAt (e1.prodMk e2)
  have z0 : M (R₁ (0 : (I → C) × (I → C)).1, R₂ (0 : (I → C) × (I → C)).2) = 0 := by
    rw [Prod.fst_zero, Prod.snd_zero, h1.1, h2.1]; exact map_zero M
  have e4 : HasStrictFDerivAt (fun p : (I → C) × (I → C) => β (M (R₁ p.1, R₂ p.2))) _ 0 :=
    HasStrictFDerivAt.comp 0 (g := β) (by rw [z0]; exact d) e3
  have t : Tendsto (fun p : (I → C) × (I → C) => M (R₁ p.1, R₂ p.2)) (𝓝 0) (𝓝 0) := by
    have := e3.continuousAt.tendsto
    rwa [z0] at this
  refine hG C I G c _ _ l hl hc (by rw [z0]; exact h4.1) e4 ?_ (co_inj h1 h3)
  filter_upwards [t.eventually (co_ev h4), co_fst.eventually (co_ev h1), co_snd.eventually (co_ev h2)] with p k k1 k2
  have k' : c₁ (R₁ p.1) + c₂ (R₂ p.2) + c (β (M (R₁ p.1, R₂ p.2))) = 0 := k
  rw [eq_neg_of_add_eq_zero_right k', eq_neg_of_add_eq_zero_left k1, eq_neg_of_add_eq_zero_left k2, neg_add]

end AbsoluteGrothendieck.CurvePlaceCharts
