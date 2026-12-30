import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Quotients.Points

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

section
variable {k : Type} [Field k] {X : NodalCurve k} {Γ : Type} [Group Γ] (A : X.Ac Γ) (G : Subgroup Γ)
theorem quo_mid [CharZero k] [IsAlgClosed k] [Finite Γ] (h3 : ComponentStabilizerQuotient) : ∃ (O : Type) (_ : Fintype O) (L : O → CoordinatisedFunctionField k) (π : X.V → O)
    (I : (∀ o, (L o).F) →ₐ[RatFunc k] X.Fn) (Q : X.Pt → Σ o, (L o).FunctionFieldPlace), (π.Surjective ∧ ∀ v w, π v = π w ↔ ∃ γ ∈ G, vertexAction A γ v = w) ∧
    (∀ f v, I f v = 0 ↔ f (π v) = 0) ∧ (∀ f, f ∈ I.range ↔ ∀ γ ∈ G, A.F γ f = f) ∧ (Q.Surjective ∧ ∀ z w, Q z = Q w ↔ ∃ γ ∈ G, A.P γ z = w) ∧
    (∀ z, (Q z).1 = π z.1) ∧ (∀ (f : ∀ o, (L o).F) z, f (Q z).1 ∈ (Q z).2.1 ↔ I f z.1 ∈ z.2.1) ∧
    (∀ v : X.V, X.G.dg v = {γ ∈ G | vertexAction A γ v = v}.ncard * (2 * gen k (L (π v)).F - 2 + {w | w ∈ Set.range (Q ∘ X.nd) ∧ w.1 = π v}.ncard)) ∧
    ∀ p : ℕ, p.Prime → IsElementaryAbelianQuotient p ⊥ G → ∃ x : (Σ o, (L o).FunctionFieldPlace) → G, (∀ z (γ : G), γ ∈ Subgroup.zpowers (x (Q z)) ↔ A.P γ z = z) ∧
      (∀ (χ : G →* Multiplicative (ZMod p)) o, ∏ᶠ w ∈ {w | w ∈ Set.range (Q ∘ X.nd) ∧ w.1 = o}, χ (x w) = 1) ∧
      ∀ v, {γ ∈ G | vertexAction A γ v = v}.ncard ≤ p ^ (2 * gen k (L (π v)).F) * Nat.card (Subgroup.closure (x '' {w | w ∈ Set.range (Q ∘ X.nd) ∧ w.1 = π v})) := by
  obtain ⟨O, _, π, ρ, h1, h2⟩ := quo_orb A G
  choose L i q hi hip hqs hq hu hk using fun o => h3 k X Γ A G (ρ o)
  obtain ⟨I, I0, Iz, Ir⟩ := quo_fn A G π ρ h1 h2 L i hi
  obtain ⟨Q, Q0, Qo, Qv, Qe⟩ := quo_pt A G π ρ h1 h2 (fun o => (L o).FunctionFieldPlace) q hq
  have QG : ∀ γ ∈ G, ∀ z, Q (A.P γ z) = Q z := fun γ hγ z => ((Qo _ _).2 ⟨γ, hγ, rfl⟩).symm
  have hS : ∀ o, {w | w ∈ Set.range (Q ∘ X.nd) ∧ w.1 = o} = Sigma.mk o '' (q o '' {P | (⟨ρ o, P⟩ : X.Pt) ∈ Set.range X.nd}) := by
    intro o
    ext w
    constructor
    · rintro ⟨⟨η, rfl⟩, e⟩
      obtain ⟨γ, hγ, o', P, e'⟩ := Qe (X.nd η)
      have e2 : (Q ∘ X.nd) η = ⟨o', q o' P⟩ := by rw [Function.comp, ← e', QG γ hγ, Q0]
      rw [e2] at e ⊢
      obtain rfl : o' = o := e
      exact ⟨_, ⟨P, ⟨A.H γ⁻¹ η, (A.ph _ η).trans (by rw [← e']; simp)⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨P, ⟨η, e⟩, rfl⟩, rfl⟩
      exact ⟨⟨η, by rw [Function.comp, e, Q0]⟩, rfl⟩
  have hst : ∀ v, {γ ∈ G | vertexAction A γ v = v}.ncard = {γ ∈ G | vertexAction A γ (ρ (π v)) = ρ (π v)}.ncard := fun v => by
    obtain ⟨γ, hγ, e⟩ := (h2 v (ρ (π v))).1 (h1 _).symm
    exact quo_stab A G hγ e
  refine ⟨O, inferInstance, L, π, I, Q, ⟨fun o => ⟨_, h1 o⟩, h2⟩, Iz, Ir, ⟨?_, Qo⟩, Qv, ?_, fun v => ?_, fun p hp hE => ?_⟩
  · rintro ⟨o, R⟩
    obtain ⟨P, rfl⟩ := hqs o R
    exact ⟨_, Q0 o P⟩
  · intro f z
    obtain ⟨γ, hγ, o, P, rfl⟩ := Qe z
    have := A.fp γ (I f) ⟨ρ o, P⟩
    rw [(Ir (I f)).1 ⟨f, rfl⟩ γ hγ] at this
    refine Iff.trans ?_ this.symm
    rw [QG γ hγ, Q0]
    show f o ∈ (q o P).1 ↔ I f (ρ o) ∈ P.1
    rw [I0, hip]
  · obtain ⟨γ, hγ, e⟩ := (h2 v (ρ (π v))).1 (h1 _).symm
    rw [component_degree_eq_of_action A γ e, hst, hS, Set.ncard_image_of_injective _ sigma_mk_injective]
    exact hu _
  · choose x x1 x2 x3 using fun o => hk o p hp hE
    refine ⟨fun w => x w.1 w.2, fun z δ => ?_, fun χ o => ?_, fun v => ?_⟩
    · obtain ⟨γ, hγ, o, P, rfl⟩ := Qe z
      rw [QG γ hγ, Q0]
      refine (x1 o P δ).trans ?_
      have hc : δ * γ = γ * δ := by
        have := Subgroup.mem_bot.1 ((hE _ δ.2).2 γ hγ)
        rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
      rw [← Equiv.Perm.mul_apply, ← map_mul, hc, map_mul, Equiv.Perm.mul_apply]
      exact (A.P γ).injective.eq_iff.symm
    · rw [hS, finprod_mem_image sigma_mk_injective.injOn]
      exact x2 o χ
    · rw [hst, hS, Set.image_image]
      exact x3 _
end
theorem quo_one (h3 : ComponentStabilizerQuotient) : NodalQuotientExists := by
  intro k _ _ _ p X Γ _ _ A G hp hp2 hΓ
  obtain ⟨O, _, L, π, I, Q, hπ, Iz, Ir, hQ, Qv, Ip, hu, hk⟩ := quo_mid A G h3
  have ph : ∀ γ η, X.nd (halfEdgeAction A γ η) = A.P γ (X.nd η) := A.ph
  have hι : ∀ γ η, X.ι (halfEdgeAction A γ η) = halfEdgeAction A γ (X.ι η) := A.ι
  let H : Type := Set.range (Q ∘ X.nd)
  let r : X.H → H := Set.rangeFactorization (Q ∘ X.nd)
  have rs : r.Surjective := Set.rangeFactorization_surjective
  have ro : ∀ η θ, r η = r θ ↔ ∃ γ ∈ G, halfEdgeAction A γ η = θ := by
    intro η θ
    refine Subtype.ext_iff.trans ((hQ.2 _ _).trans ?_)
    simp only [← ph, X.inj.eq_iff]
  let j : H → H := fun w => r (X.ι (rs w).choose)
  have hj : ∀ η, j (r η) = r (X.ι η) := by
    intro η
    obtain ⟨γ, hγ, e⟩ := (ro _ _).1 (rs (r η)).choose_spec
    exact (ro _ _).2 ⟨γ, hγ, by rw [← hι, e]⟩
  have : Finite H := Finite.of_surjective r rs
  let _ : Fintype H := Fintype.ofFinite H
  have hv : ∀ w, j (j w) = w ∧ j w ≠ w := fun w => by
    obtain ⟨η, rfl⟩ := rs w
    rw [hj η, hj (X.ι η), (X.inv η).1]
    refine ⟨rfl, fun e => ?_⟩
    obtain ⟨γ, -, e'⟩ := (ro _ _).1 e.symm
    exact quo_noinv A hp hp2 hΓ γ η e'
  let Z : NodalCurve k := { V := O, H := H, C := L, nd := Subtype.val, inj := Subtype.val_injective, ι := j, inv := hv }
  have hS : ∀ o, {w | w ∈ Set.range (Q ∘ X.nd) ∧ w.1 = o} = Subtype.val '' {θ : H | θ.1.1 = o} := by
    intro o
    ext w
    exact ⟨fun h => ⟨⟨w, h.1⟩, h.2, rfl⟩, fun ⟨θ, h, e⟩ => e ▸ ⟨θ.2, h⟩⟩
  refine ⟨Z, π, r, I, Q, ⟨Iz, Ir, hQ, Qv, fun η => rfl, Ip⟩, ⟨hπ, ⟨rs, ro⟩, fun η => ⟨Qv _, hj η⟩, fun v => ?_⟩, fun hE => ?_⟩
  · have := hu v
    rw [hS, Set.ncard_image_of_injective _ Subtype.val_injective] at this
    exact this
  · obtain ⟨x, x1, x2, x3⟩ := hk p hp hE
    refine ⟨fun θ : H => x θ.1, fun (η : X.H) γ => (x1 (X.nd η) γ).trans ?_, fun χ (o : O) => ?_, fun v => ?_⟩
    · rw [← ph]; exact X.inj.eq_iff
    · have := x2 χ o
      rw [hS, finprod_mem_image Subtype.val_injective.injOn] at this
      refine Eq.trans (finprod_mem_coe_finset _ _).symm (Eq.trans ?_ this)
      refine finprod_mem_congr (Set.ext fun θ => ?_) fun _ _ => rfl
      exact Finset.mem_coe.trans (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    · have := x3 v
      rw [hS, Set.image_image] at this
      exact this

end ProPGrothendieck.NodalCurveReduction
