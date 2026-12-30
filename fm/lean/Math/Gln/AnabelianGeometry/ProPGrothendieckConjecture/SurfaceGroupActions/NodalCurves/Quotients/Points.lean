import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Quotients.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PullbackOfForms

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

section
variable {k : Type} [Field k] {X : NodalCurve k} {Γ : Type} [Group Γ] (A : X.Ac Γ) (G : Subgroup Γ)
theorem quo_gen_le [CharZero k] [IsAlgClosed k] (M N : CoordinatisedFunctionField k) (T : M.F →ₐ[RatFunc k] N.F) : gen k M.F ≤ gen k N.F := by
  let : Algebra M.F N.F := T.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc k) M.F N.F := IsScalarTower.of_algebraMap_eq fun c => (T.commutes c).symm
  have : IsScalarTower k M.F N.F := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) N.F, IsScalarTower.algebraMap_apply k (RatFunc k) M.F]
    exact (T.commutes _).symm
  have : FiniteDimensional M.F N.F := Module.Finite.of_restrictScalars_finite (RatFunc k) _ _
  exact (same N.F).1
theorem component_degree_eq_of_action [CharZero k] [IsAlgClosed k] (γ : Γ) {v w : X.V} (h : A.V γ v = w) : X.G.dg v = X.G.dg w := by
  obtain ⟨T, -⟩ := quo_T A γ h
  have h1 : gen k (X.C v).F = gen k (X.C w).F := le_antisymm (quo_gen_le _ _ T.toAlgHom) (quo_gen_le _ _ T.symm.toAlgHom)
  have h2 : {η | X.G.s η = w} = A.H γ '' {η | X.G.s η = v} := by
    ext η
    obtain ⟨θ, rfl⟩ := (A.H γ).surjective η
    rw [(A.H γ).injective.mem_set_image, Set.mem_ofPred_eq, Set.mem_ofPred_eq, A.s, ← h]
    exact (A.V γ).injective.eq_iff
  unfold GenusWeightedGraph.dg
  rw [h2, Set.ncard_image_of_injective _ (A.H γ).injective]
  show 2 * ((gen k (X.C v).F : ℕ) : ℤ) - 2 + _ = 2 * ((gen k (X.C w).F : ℕ) : ℤ) - 2 + _
  rw [h1]
def vertexAction : Γ →* Equiv.Perm X.V := A.V
def halfEdgeAction : Γ →* Equiv.Perm X.H := A.H
theorem quo_stab {γ : Γ} (hγ : γ ∈ G) {v w : X.V} (h : vertexAction A γ v = w) : {δ ∈ G | vertexAction A δ v = v}.ncard = {δ ∈ G | vertexAction A δ w = w}.ncard := by
  have : {δ ∈ G | vertexAction A δ w = w} = (MulAut.conj γ) '' {δ ∈ G | vertexAction A δ v = v} := by
    ext δ
    obtain ⟨ε, rfl⟩ := (MulAut.conj γ).surjective δ
    rw [(MulAut.conj γ).injective.mem_set_image]
    subst h
    simp only [Set.mem_ofPred_eq, MulAut.conj_apply, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
    rw [G.mul_mem_cancel_right (G.inv_mem hγ), G.mul_mem_cancel_left hγ]
  rw [this, Set.ncard_image_of_injective _ (MulAut.conj γ).injective]
theorem quo_noinv {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hΓ : IsPGroup p Γ) (γ : Γ) (η : X.H) : halfEdgeAction A γ η ≠ X.ι η := by
  intro e
  obtain ⟨n, hn⟩ := hΓ γ
  obtain ⟨j, hj⟩ : Odd (p ^ n) := (hp.odd_of_ne_two h2).pow
  have e2 : halfEdgeAction A γ (X.ι η) = η := by
    have : X.ι (halfEdgeAction A γ η) = halfEdgeAction A γ (X.ι η) := A.ι γ η
    rw [e] at this
    exact this.symm.trans (X.inv η).1
  have : ∀ j, halfEdgeAction A (γ ^ (2 * j + 1)) η = X.ι η := by
    intro j
    induction j with
    | zero => simpa using e
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = 1 + (1 + (2 * j + 1)) by ring, pow_add, pow_add, pow_one, map_mul, map_mul]
      simp only [Equiv.Perm.mul_apply]
      rw [ih, e2, e]
  have h3 := this j
  rw [← hj, hn, map_one] at h3
  exact (X.inv η).2 h3.symm
theorem quo_orb : ∃ (O : Type) (_ : Fintype O) (π : X.V → O) (ρ : O → X.V), (∀ o, π (ρ o) = o) ∧ ∀ v w, π v = π w ↔ ∃ γ ∈ G, vertexAction A γ v = w := by
  let s : Setoid X.V := ⟨fun v w => ∃ γ ∈ G, vertexAction A γ v = w, fun v => ⟨1, G.one_mem, by simp⟩,
    fun ⟨γ, h, e⟩ => ⟨γ⁻¹, G.inv_mem h, by simp [← e]⟩, fun ⟨γ, h, e⟩ ⟨δ, h', e'⟩ => ⟨δ * γ, G.mul_mem h' h, by simp [e, e']⟩⟩
  exact ⟨Quotient s, Fintype.ofFinite _, Quotient.mk s, Quotient.out, Quotient.out_eq, fun v w => Quotient.eq⟩
theorem quo_fn {O : Type} (π : X.V → O) (ρ : O → X.V) (h1 : ∀ o, π (ρ o) = o) (h2 : ∀ v w, π v = π w ↔ ∃ γ ∈ G, vertexAction A γ v = w)
    (L : O → CoordinatisedFunctionField k) (i : ∀ o, (L o).F →ₐ[RatFunc k] (X.C (ρ o)).F)
    (hi : ∀ o (f : X.Fn), f (ρ o) ∈ (i o).range ↔ ∀ γ ∈ G, vertexAction A γ (ρ o) = ρ o → A.F γ f (ρ o) = f (ρ o)) :
    ∃ I : (∀ o, (L o).F) →ₐ[RatFunc k] X.Fn, (∀ f o, I f (ρ o) = i o (f o)) ∧ (∀ f v, I f v = 0 ↔ f (π v) = 0) ∧ ∀ f, f ∈ I.range ↔ ∀ γ ∈ G, A.F γ f = f := by
  choose g hg hv using fun v => (h2 (ρ (π v)) v).1 (h1 _)
  choose T hT using fun v => quo_T A (g v) (hv v)
  let I : (∀ o, (L o).F) →ₐ[RatFunc k] X.Fn := AlgHom.pi fun v => ((T v).toAlgHom.comp (i (π v))).comp (Pi.evalAlgHom _ (fun o => (L o).F) (π v))
  have hI : ∀ f v, I f v = T v (i (π v) (f (π v))) := fun f v => rfl
  have key : ∀ f v o, ∀ γ ∈ G, ∀ b : X.Fn, vertexAction A γ (ρ o) = v → b (ρ o) = i o (f o) → I f v = A.F γ b v := by
    intro f v o γ hγ b e eb
    obtain rfl : o = π v := (h1 o).symm.trans ((h2 _ _).2 ⟨γ, hγ, e⟩)
    have := (hi _ b).1 ⟨_, eb.symm⟩ ((g v)⁻¹ * γ) (G.mul_mem (G.inv_mem (hg v)) hγ) (by
      rw [map_mul, Equiv.Perm.mul_apply, e, map_inv, Equiv.Perm.inv_eq_iff_eq, hv])
    rw [hI, ← eb, ← this, ← hT, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
  have h0 : ∀ f o, I f (ρ o) = i o (f o) := by
    intro f o
    rw [key f (ρ o) o 1 G.one_mem (Function.update 0 (ρ o) (i o (f o))) (by simp) (by simp)]
    simp
  refine ⟨I, h0, fun f v => by rw [hI]; simp, fun b => ⟨?_, fun hb => ?_⟩⟩
  · rintro ⟨f, rfl⟩ γ hγ
    funext v
    obtain ⟨u, rfl⟩ := (vertexAction A γ).surjective v
    show A.F γ (I f) _ = I f _
    rw [key f _ (π u) (γ * g u) (G.mul_mem hγ (hg u)) (I f) (by rw [map_mul, Equiv.Perm.mul_apply, hv]) (h0 _ _), map_mul, AlgEquiv.mul_apply]
    exact quo_loc A γ rfl (key f u (π u) (g u) (hg u) (I f) (hv u) (h0 _ _))
  · choose f hf using fun o => (hi o b).2 fun γ hγ _ => by rw [hb γ hγ]
    refine ⟨f, funext fun v => ?_⟩
    show I f v = b v
    rw [key f v (π v) (g v) (hg v) b (hv v) (hf _).symm, hb _ (hg v)]
theorem quo_pt {O : Type} (π : X.V → O) (ρ : O → X.V) (h1 : ∀ o, π (ρ o) = o) (h2 : ∀ v w, π v = π w ↔ ∃ γ ∈ G, vertexAction A γ v = w)
    (L : O → Type) (q : ∀ o, (X.C (ρ o)).FunctionFieldPlace → L o) (hq : ∀ o P Q, q o P = q o Q ↔ ∃ γ ∈ G, A.P γ ⟨ρ o, P⟩ = ⟨ρ o, Q⟩) :
    ∃ Q : X.Pt → Σ o, L o, (∀ o P, Q ⟨ρ o, P⟩ = ⟨o, q o P⟩) ∧ (∀ z w, Q z = Q w ↔ ∃ γ ∈ G, A.P γ z = w) ∧ (∀ z, (Q z).1 = π z.1) ∧
      ∀ z, ∃ γ ∈ G, ∃ o P, A.P γ ⟨ρ o, P⟩ = z := by
  have hE : ∀ z : X.Pt, ∃ γ ∈ G, ∃ P, A.P γ z = ⟨ρ (π z.1), P⟩ := by
    intro z
    obtain ⟨γ, hγ, e⟩ := (h2 z.1 (ρ (π z.1))).1 (h1 _).symm
    have : (A.P γ z).1 = ρ (π z.1) := (A.pv γ z).trans e
    refine ⟨γ, hγ, ?_⟩
    generalize A.P γ z = y at this
    rw [← this]
    exact ⟨y.2, rfl⟩
  choose g hg R hR using hE
  let Q : X.Pt → Σ o, L o := fun z => ⟨π z.1, q _ (R z)⟩
  have key : ∀ z o P, ∀ γ ∈ G, A.P γ z = ⟨ρ o, P⟩ → Q z = ⟨o, q o P⟩ := by
    intro z o P γ hγ e
    obtain rfl : o = π z.1 := (h1 o).symm.trans ((h2 _ _).2 ⟨γ, hγ, (A.pv γ z).symm.trans (congrArg Sigma.fst e)⟩).symm
    have := (hq _ (R z) P).2 ⟨γ * (g z)⁻¹, G.mul_mem hγ (G.inv_mem (hg z)), by rw [← hR, ← e]; simp⟩
    show (⟨π z.1, q _ (R z)⟩ : Σ o, L o) = _
    rw [this]
  refine ⟨Q, fun o P => key _ o P 1 G.one_mem (by simp), fun z w => ⟨fun e => ?_, ?_⟩, fun z => rfl,
    fun z => ⟨(g z)⁻¹, G.inv_mem (hg z), _, R z, by rw [← hR]; simp⟩⟩
  · have e1 : π z.1 = π w.1 := congrArg Sigma.fst e
    have : ∃ P, A.P (g z) z = ⟨ρ (π w.1), P⟩ := by rw [← e1]; exact ⟨_, hR z⟩
    obtain ⟨P, hP⟩ := this
    rw [key z _ P _ (hg z) hP] at e
    obtain ⟨γ, hγ, e'⟩ := (hq _ _ _).1 (eq_of_heq (Sigma.mk.inj e).2)
    refine ⟨(g w)⁻¹ * (γ * g z), G.mul_mem (G.inv_mem (hg w)) (G.mul_mem hγ (hg z)), ?_⟩
    simp only [map_mul, Equiv.Perm.mul_apply]
    rw [hP, e', ← hR]; simp
  · rintro ⟨γ, hγ, rfl⟩
    exact key z _ _ (g (A.P γ z) * γ) (G.mul_mem (hg _) hγ) (by rw [← hR]; simp)
end
end ProPGrothendieck.NodalCurveReduction
