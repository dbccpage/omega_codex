import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.CharacterRank

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
noncomputable section

theorem pre_split {X Y : Type} [Fintype X] [Fintype Y] (I : X → Prop) (σ : X → X) (ι : Y → X)
    (hι : Function.Injective ι) (hI : ∀ ω : X, I ω ↔ ∃ v : Y, ι v = ω)
    (hσ : ∀ ω : X, σ (σ ω) = ω ∧ (I (σ ω) ↔ ¬ I ω)) (f : X → ℕ) :
    ∑ ω : X, f ω = ∑ v : Y, f (ι v) + ∑ v : Y, f (σ (ι v)) := by
  have h0 : ∀ v w : Y, ι v ≠ σ (ι w) := fun v w h =>
    (hσ (ι w)).2.1 (h ▸ (hI _).2 ⟨v, rfl⟩) ((hI _).2 ⟨w, rfl⟩)
  have hb : Function.Bijective (Sum.elim ι (fun v => σ (ι v))) := by
    constructor
    · rintro (v | v) (w | w) h
      · exact congrArg _ (hι h)
      · exact absurd h (h0 v w)
      · exact absurd h.symm (h0 w v)
      · have h1 : σ (σ (ι v)) = σ (σ (ι w)) := congrArg σ h
        rw [(hσ _).1, (hσ _).1] at h1
        exact congrArg _ (hι h1)
    · intro ω
      by_cases h : I ω
      · obtain ⟨v, hv⟩ := (hI ω).1 h
        exact ⟨Sum.inl v, hv⟩
      · obtain ⟨v, hv⟩ := (hI _).1 ((hσ ω).2.2 h)
        exact ⟨Sum.inr v, by show σ (ι v) = ω; rw [hv, (hσ ω).1]⟩
  rw [← hb.sum_comp f, Fintype.sum_sum_type]
  rfl

theorem pre_fib {X Y : Type} [Finite X] [Fintype Y] (g : X → Y) (m : Y → ℕ)
    (e : ∀ y : Y, Fin (m y) ≃ {x : X // g x = y}) : ∑ y : Y, m y = Nat.card X := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
  exact Finset.sum_congr rfl fun y _ => by rw [← Nat.card_congr (e y), Nat.card_fin]

theorem pre_ev {X Y Φ Ψ : Type} (ι : Y → X) (hι : Function.Injective ι) (ωs : Φ → X) (fl : Ψ → Φ)
    (hfl : Function.Injective fl) (vx : Ψ → Y) (hvx : ∀ b : Ψ, ι (vx b) = ωs (fl b))
    (hs : ∀ (f : Φ) (v : Y), ωs f = ι v → ∃ b : Ψ, fl b = f) (v : Y) :
    ∃ E : {f : Φ // ωs f = ι v} ≃ {b : Ψ // vx b = v}, ∀ f : {f : Φ // ωs f = ι v}, fl (E f).1 = f.1 := by
  let u : {b : Ψ // vx b = v} → {f : Φ // ωs f = ι v} := fun b => ⟨fl b.1, by rw [← hvx, b.2]⟩
  have hb : Function.Bijective u := by
    refine ⟨fun b b' h => Subtype.ext (hfl (congrArg Subtype.val h)), fun f => ?_⟩
    obtain ⟨b, hb⟩ := hs f.1 v f.2
    exact ⟨⟨b, hι (by rw [hvx, hb, f.2])⟩, Subtype.ext hb⟩
  exact ⟨(Equiv.ofBijective u hb).symm, fun f =>
    congrArg Subtype.val ((Equiv.ofBijective u hb).apply_symm_apply f)⟩

variable (p : ℕ) [Fact p.Prime]

theorem pre_rk {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {S S' : Subgroup F} (m : F)
    (h : ∀ d : F, d ∈ S ↔ m⁻¹ * d * m ∈ S') {g n g' n' : ℕ} {α β : Fin g → S} {y : Fin n → S}
    {α' β' : Fin g' → S'} {y' : Fin n' → S'} (hM : MarkSys p α β y) (hM' : MarkSys p α' β' y') :
    2 * g + n = 2 * g' + n' := by
  let e : S ≃* S' :=
    { toFun := fun d => ⟨m⁻¹ * d * m, (h _).1 d.2⟩
      invFun := fun d => ⟨m * d * m⁻¹, (h _).2 (by simp [mul_assoc])⟩
      left_inv := fun d => Subtype.ext (by simp [mul_assoc])
      right_inv := fun d => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  have h1 := mark_equiv p e
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _) hM
  rw [← pre_rank p _ _ _ _ _ _ h1, pre_rank p _ _ _ _ _ _ hM']
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
