import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

structure NodalQuotientFunctionsAndPoints {k : Type} [Field k] {X : NodalCurve k} {Γ : Type} [Group Γ] (A : X.Ac Γ) (G : Subgroup Γ) (Z : NodalCurve k) (q : X.V → Z.V) (r : X.H → Z.H)
    (I : Z.Fn →ₐ[RatFunc k] X.Fn) (Q : X.Pt → Z.Pt) : Prop where
  eqZeroIffQuotient : ∀ f v, I f v = 0 ↔ f (q v) = 0
  ir : ∀ f, f ∈ I.range ↔ ∀ γ ∈ G, A.F γ f = f
  sq : Q.Surjective ∧ ∀ z w, Q z = Q w ↔ ∃ γ ∈ G, A.P γ z = w
  quotientFst : ∀ z, (Q z).1 = q z.1
  qn : ∀ η, Z.nd (r η) = Q (X.nd η)
  ip : ∀ (f : Z.Fn) z, f (Q z).1 ∈ (Q z).2.1 ↔ I f z.1 ∈ z.2.1
def NodalQuotientExists : Prop := ForAllBaseFields fun k _ => ∀ (p : ℕ) (X : NodalCurve k) (Γ : Type) [Group Γ] [Finite Γ] (A : X.Ac Γ) (G : Subgroup Γ), p.Prime → p ≠ 2 → IsPGroup p Γ →
  ∃ (Z : NodalCurve k) (q : X.V → Z.V) (r : X.H → Z.H) (I : _) (Q : _), NodalQuotientFunctionsAndPoints A G Z q r I Q ∧ GenusWeightedGraph.IsGraphQuotient A.toAc G Z.G q r ∧ (IsElementaryAbelianQuotient p ⊥ G → GenusWeightedGraph.Km A.toAc G Z.G q r p)
def NodalQuotientProperties : Prop := ∀ (k : Type) [Field k] (X : NodalCurve k) (Γ : Type) [Group Γ] (A : X.Ac Γ) (G : Subgroup Γ) (Z : NodalCurve k) (q : X.V → Z.V) (r : X.H → Z.H) I Q,
  NodalQuotientFunctionsAndPoints A G Z q r I Q → GenusWeightedGraph.IsGraphQuotient A.toAc G Z.G q r → ∀ [G.Normal], Nonempty (Z.Ac (Γ ⧸ G))
def ComponentStabilizerQuotient : Prop := ForAllBaseFields fun k _ => ∀ (X : NodalCurve k) (Γ : Type) [Group Γ] [Finite Γ] (A : X.Ac Γ) (G : Subgroup Γ) (v : X.V),
  ∃ (L : CoordinatisedFunctionField k) (i : L.F →ₐ[RatFunc k] (X.C v).F) (q : (X.C v).FunctionFieldPlace → L.FunctionFieldPlace), (∀ f : X.Fn, f v ∈ i.range ↔ ∀ γ ∈ G, A.V γ v = v → A.F γ f v = f v) ∧ (∀ P f, f ∈ (q P).1 ↔ i f ∈ P.1) ∧
    q.Surjective ∧ (∀ P Q, q P = q Q ↔ ∃ γ ∈ G, A.P γ ⟨v, P⟩ = ⟨v, Q⟩) ∧
    X.G.dg v = {γ ∈ G | A.V γ v = v}.ncard * (2 * gen k L.F - 2 + (q '' {P | (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd}).ncard) ∧ ∀ p : ℕ, p.Prime → IsElementaryAbelianQuotient p ⊥ G →
    ∃ x : L.FunctionFieldPlace → G, (∀ P (γ : G), γ ∈ Subgroup.zpowers (x (q P)) ↔ A.P γ ⟨v, P⟩ = ⟨v, P⟩) ∧
      (∀ χ : G →* Multiplicative (ZMod p), ∏ᶠ R ∈ q '' {P | (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd}, χ (x R) = 1) ∧
      {γ ∈ G | A.V γ v = v}.ncard ≤ p ^ (2 * gen k L.F) * Nat.card (Subgroup.closure (x '' (q '' {P | (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd})))
theorem quo_join (h1 : NodalQuotientExists) (h2 : NodalQuotientProperties) : QuotientStatement := by
  intro k _ _ _ p X Γ _ _ A G hp h2' hΓ
  obtain ⟨Z, q, r, I, Q, hI, hC, hK⟩ := h1 k p X Γ A G hp h2' hΓ
  exact ⟨Z, q, r, hC, hK, h2 k X Γ A G Z q r I Q hI hC⟩
section
variable {k : Type} [Field k] {X : NodalCurve k} {Γ : Type} [Group Γ] (A : X.Ac Γ)
theorem quo_loc (γ : Γ) {v w : X.V} (h : A.V γ v = w) {f g : X.Fn} (e : f v = g v) : A.F γ f w = A.F γ g w := by
  subst h
  have := (A.fv γ (f - g) v).2 (by simp [e])
  rw [map_sub] at this
  exact sub_eq_zero.1 this
theorem quo_T (γ : Γ) {v w : X.V} (h : A.V γ v = w) : ∃ T : (X.C v).F ≃ₐ[RatFunc k] (X.C w).F, ∀ f : X.Fn, A.F γ f w = T (f v) := by
  let s : (X.C v).F → X.Fn := fun a => Function.update 0 v a
  have hs : ∀ a, s a v = a := fun a => by simp [s]
  let T : (X.C v).F →ₐ[RatFunc k] (X.C w).F :=
    { toFun := fun a => A.F γ (s a) w
      map_one' := by rw [quo_loc A γ h (g := 1) (hs 1), map_one]; rfl
      map_mul' := fun a b => by rw [quo_loc A γ h (g := s a * s b) (by simp [hs]), map_mul]; rfl
      map_zero' := by rw [quo_loc A γ h (g := 0) (hs 0), map_zero]; rfl
      map_add' := fun a b => by rw [quo_loc A γ h (g := s a + s b) (by simp [hs]), map_add]; rfl
      commutes' := fun c => by rw [quo_loc A γ h (f := s (algebraMap _ _ c)) (g := algebraMap _ _ c) (hs _), AlgEquiv.commutes]; rfl }
  have hT : ∀ f : X.Fn, A.F γ f w = T (f v) := fun f => quo_loc A γ h (hs _).symm
  refine ⟨AlgEquiv.ofBijective T ⟨T.toRingHom.injective, fun b => ⟨(A.F γ).symm (Function.update 0 w b) v, ?_⟩⟩, hT⟩
  rw [← hT]; simp
theorem quo_P (γ : Γ) {v w : X.V} (h : A.V γ v = w) (P : (X.C v).FunctionFieldPlace) (Q : (X.C w).FunctionFieldPlace) :
    A.P γ ⟨v, P⟩ = ⟨w, Q⟩ ↔ ∀ f : X.Fn, A.F γ f w ∈ Q.1 ↔ f v ∈ P.1 := by
  have h1 := A.pv γ ⟨v, P⟩
  have h2 := fun f => A.fp γ f ⟨v, P⟩
  generalize A.P γ ⟨v, P⟩ = z at h1 h2
  obtain ⟨u, R⟩ := z
  obtain rfl : u = w := h1.trans h
  constructor
  · intro e
    obtain rfl : R = Q := eq_of_heq (Sigma.mk.inj e).2
    exact h2
  · intro e
    have : R = Q := by
      apply Subtype.ext
      ext b
      have e1 := e ((A.F γ).symm (Function.update 0 u b))
      have e2 := h2 ((A.F γ).symm (Function.update 0 u b))
      simp only [AlgEquiv.apply_symm_apply, Function.update_self] at e1 e2
      exact e2.trans e1.symm
    rw [this]
end
end ProPGrothendieck.NodalCurveReduction
