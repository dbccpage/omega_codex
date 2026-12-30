import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Uniqueness.ParameterChange

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {F B J F' B' J' : Type} [Group F] [Group B] [Group F'] [Group B']
  {C : Cv p F B J} {X : MarkedFunctionFieldAction p Γ J} {pr : B →* Γ} {ψ : C.M ≃+* X.M} {C' : Cv p F' B' J'} {X' : MarkedFunctionFieldAction p Γ J'}
  {pr' : B' →* Γ} {ψ' : C'.M ≃+* X'.M} {Ψ : C.M ≃+* C'.M} {φ : X.M ≃+* X'.M}

theorem semilinear_iff_of_related_curves (h : IdentifiesCurve C X pr ψ) (h' : IdentifiesCurve C' X' pr' ψ') (e : ∀ z : C.M, φ (ψ z) = ψ' (Ψ z)) :
    ProPCurveIsomorphisms.Semi p 1 Ψ ↔ ProPCurveIsomorphisms.Semi p 1 φ := by
  refine forall_congr' fun s => ?_
  have q : ψ (algebraMap _ _ s) = algebraMap _ _ s := h.1 s
  have q' : ψ' (algebraMap _ _ s) = algebraMap _ _ s := h'.1 s
  change Ψ (algebraMap _ _ s) = algebraMap _ _ s ↔ φ (algebraMap _ _ s) = algebraMap _ _ s
  rw [← q, e, ← q', ψ'.injective.eq_iff]

theorem equivariant_iff_of_related_curves (h : IdentifiesCurve C X pr ψ) (h' : IdentifiesCurve C' X' pr' ψ') (e : ∀ z : C.M, φ (ψ z) = ψ' (Ψ z))
    (hs : Function.Surjective pr) (hs' : Function.Surjective pr') :
    (∀ (γ : B) (γ' : B'), pr γ = pr' γ' → ∀ z : C.M, Ψ (C.a γ z) = C'.a γ' (Ψ z)) ↔
      ∀ (σ : Γ) (z : X.M), φ (X.a σ z) = X'.a σ (φ z) := by
  refine ⟨fun H σ z => ?_, fun H γ γ' e1 z => ψ'.injective ?_⟩
  · obtain ⟨γ, rfl⟩ := hs σ
    obtain ⟨γ', e1⟩ := hs' (pr γ)
    obtain ⟨z, rfl⟩ := ψ.surjective z
    rw [← h.2.1, e, H γ γ' e1.symm, h'.2.1, e, e1]
  · rw [← e, h.2.1, H, h'.2.1, e, e1]

theorem places_correspond_iff_of_related_curves (h : IdentifiesCurve C X pr ψ) (h' : IdentifiesCurve C' X' pr' ψ') (e : ∀ z : C.M, φ (ψ z) = ψ' (Ψ z)) (c : J) (c' : J') :
    (∀ z : C.M, z ∈ (C.b c).1 ↔ Ψ z ∈ (C'.b c').1) ↔ ∀ z : X.M, z ∈ (X.b c).1 ↔ φ z ∈ (X'.b c').1 := by
  rw [ψ.surjective.forall]
  exact forall_congr' fun z => by rw [e, ← h.2.2, ← h'.2.2]

theorem valuation_parameter_ratio_lt_one_iff (h' : IdentifiesCurve C' X' pr' ψ') (e : ∀ z : C.M, φ (ψ z) = ψ' (Ψ z)) (c' : J') (s : X.M) (s' : X'.M)
    (u : Qb p) : (C'.b c').1.valuation (Ψ (ψ.symm s) / ψ'.symm s' - algebraMap (Qb p) C'.M u) < 1 ↔
      (X'.b c').1.valuation (φ s / s' - algebraMap (Qb p) X'.M u) < 1 := by
  have q' : ψ' (algebraMap _ _ u) = algebraMap _ _ u := h'.1 u
  rw [as_lt ψ' (h'.2.2 c'), map_sub, map_div₀, ← e, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, q']

theorem parameter_map_of_equivariant_of_places_correspond (hs : Function.Surjective pr)
    (H : ∀ (γ : B) (γ' : B'), pr γ = pr' γ' → ∀ z : C.M, Ψ (C.a γ z) = C'.a γ' (Ψ z)) {c : J} {c' : J'}
    (hb : ∀ z : C.M, z ∈ (C.b c).1 ↔ Ψ z ∈ (C'.b c').1) {s : C.M} (a : C.Par c s) : C'.Par c' (Ψ s) :=
  ⟨as_unif Ψ hb a.1, fun γ' => by
    obtain ⟨γ, e⟩ := hs (pr' γ')
    rw [← H γ γ' e, a.2]⟩

theorem valuation_div_sub_lt_one_map (h1 : ProPCurveIsomorphisms.Semi p 1 Ψ) {c : J} {c' : J'} (hb : ∀ z : C.M, z ∈ (C.b c).1 ↔ Ψ z ∈ (C'.b c').1)
    {s s' : C.M} {u : Qb p} (a : (C.b c).1.valuation (s' / s - algebraMap (Qb p) C.M u) < 1) :
    (C'.b c').1.valuation (Ψ s' / Ψ s - algebraMap (Qb p) C'.M u) < 1 := by
  have q : Ψ (algebraMap _ _ u) = algebraMap _ _ u := h1 u
  rwa [as_lt Ψ hb, map_sub, map_div₀, q] at a
end

theorem flagEquiv_inl_eq_inl_of_fix_inr {k k' n : ℕ} {τ : GraphFlag k n ≃ GraphFlag k' n} (h : ∀ j : Fin n, τ (Sum.inr j) = Sum.inr j)
    (a : Fin k × Bool) : ∃ a' : Fin k' × Bool, τ (Sum.inl a) = Sum.inl a' := by
  rcases e : τ (Sum.inl a) with a' | j
  · exact ⟨a', rfl⟩
  · exact absurd (τ.injective (e.trans (h j).symm)) Sum.inl_ne_inr

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {k n : ℕ} {S : NodalGraphShape k n} {δ : Dat p Γ S}

theorem datum_parameter_at_edge_flag (h : δ.IsFieldNodalDatum) {v : Fin (S.r + 1)} (b : S.Fa v) {a : Fin k × Bool} (e : b.1 = Sum.inl a) :
    (δ.X v).Par b (δ.s v b) := by
  obtain ⟨b, rfl⟩ := b
  obtain rfl : b = Sum.inl a := e
  obtain ⟨e, _ | _⟩ := a
  · exact (h.2 e).2.1
  · exact (h.2 e).1

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {A : Grd π.ker S} {ε : ℕ → Qb p} {C : Cvs A.gr}

theorem edge_cocycle_condition_of_datum (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : A.gr.Good p x g)
    (hN : Nodes π x A.gr.c) {ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M}
    (hθ : ∀ e : Fin k, IsThicknessCharacter C ε δ.h (S.ft e) (S.fo e) (A.t e) ((ψ _).symm (δ.s _ (S.ft e)))
      ((ψ _).symm (δ.s _ (S.fo e))) fun γ : E => δ.θ e (π γ))
    {v w : Fin (S.r + 1)} {b1 : S.Fa v} {b2 : S.Fa w} {t : π.ker} (hE : Edge A.gr b1.1 b2.1 t) {e : Fin k}
    {d : Bool} (he : b1.1 = Sum.inl (e, d)) :
    IsThicknessCharacter C ε δ.h b1 b2 t ((ψ _).symm (δ.s _ b1)) ((ψ _).symm (δ.s _ b2)) fun γ : E => δ.θ e (π γ) := by
  obtain ⟨b1, rfl⟩ := b1
  obtain ⟨b2, rfl⟩ := b2
  obtain ⟨e0, ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩⟩ := hE
  all_goals
    obtain rfl : e0 = e := congrArg Prod.fst (Sum.inl.inj (e1.symm.trans he))
    change b1 = _ at e1
    change b2 = _ at e2
    subst e1 e2
  · exact hθ e0
  · exact edge_cocycle_condition_symm hS hp hH hG hN (b1 := S.ft e0) (b2 := S.fo e0) ⟨e0, Or.inl ⟨rfl, rfl, rfl⟩⟩ (hθ e0)

end
end AbsoluteGrothendieck.NodalDataConverse
