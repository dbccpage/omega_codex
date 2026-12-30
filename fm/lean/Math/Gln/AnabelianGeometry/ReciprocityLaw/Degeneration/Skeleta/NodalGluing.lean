import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Nodal

variable {q : ℕ} [Fact q.Prime] {G V E L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {π : G →* LocalGalois q}

def flagEquiv (vertex : E × Bool ⊕ L → V) (A : V → Type) :
    ((Σ v, A v) ⊕ E) × Bool ⊕ L ≃ Σ v, A v × Bool ⊕ {b // vertex b = v} where
  toFun
    | .inl (.inl a, s) => ⟨a.1, .inl (a.2, s)⟩
    | .inl (.inr e, s) => ⟨_, .inr ⟨.inl (e, s), rfl⟩⟩
    | .inr l => ⟨_, .inr ⟨.inr l, rfl⟩⟩
  invFun b := b.2.elim (fun a => .inl (.inl ⟨b.1, a.1⟩, a.2)) (·.1.map (Prod.map .inr id) id)
  left_inv := by rintro (⟨_ | _, _⟩ | _) <;> rfl
  right_inv := by rintro ⟨_, _ | ⟨_ | _, rfl⟩⟩ <;> rfl

theorem exists_glued [Fintype V] [Nonempty V] [Fintype E] {P : Subgroup G} {D : V → Subgroup G}
    {m : V → ℤ} (vertex : E × Bool ⊕ L → V) (M : E → Subgroup G) (C : L → Subgroup G)
    (t : E × Bool ⊕ L → P) (hP : IsClosed (P : Set G)) (hπ : P ≤ π.ker) (hD : ∀ v, D v ≤ P)
    (hS : ∀ v, ∃ S : Skeleton π (D v) (fun b : {b // vertex b = v} =>
      conjugate (t b : G) (Sum.elim (fun h => M h.1) C b.1)) (m v), S.IsStable)
    (hconn : ∀ φ : V → P → Prop, (∀ v, IsLocallyConstant (φ v)) →
      (∀ v (x d : P), (d : G) ∈ D v → (φ v (x * d) ↔ φ v x)) →
      (∀ e x, φ (vertex (.inl (e, false))) (x * (t (.inl (e, false)))⁻¹) ↔
        φ (vertex (.inl (e, true))) (x * (t (.inl (e, true)))⁻¹)) → ∀ v w x y, φ v x → φ w y) :
    ∃ S : Skeleton π P C (∑ v, m v), S.IsStable ∧ (Nonempty E → Nonempty S.E) := by
  choose S hS using hS
  let flag := flagEquiv vertex fun v => (S v).E
  let ι (v) : D v →* P := Subgroup.inclusion (hD v)
  have base (v) : (S v).V := Classical.arbitrary _
  let end' (b) : Σ v, (S v).V := (flag b).map id fun v => (S v).vertex
  refine ⟨{
    V := Σ v, (S v).V
    E := (Σ v, (S v).E) ⊕ E
    nonempty := ⟨Classical.arbitrary V, base _⟩
    vertex := end'
    N w := (S w.1).N w.2
    M := Sum.elim (fun a => (S a.1).M a.2) M
    t b := (flag b).2.elim (fun a => ι _ ((S _).t (.inl a))) fun c => ι _ ((S _).t (.inr c)) * t c
    weight w := (S w.1).weight w.2
    sum_weight := by simp only [Fintype.sum_sigma, Skeleton.sum_weight]
    isClosed := hP
    le_ker := hπ
    vertex_le w := ((S w.1).vertex_le w.2).trans (hD _)
    component := ?_
    connected := ?_ }, fun w => hS w.1 w.2, Nonempty.map .inr⟩
  · rintro ⟨v, w⟩
    have hend (v b) : end' (flag.symm ⟨v, b⟩) = ⟨v, (S v).vertex b⟩ :=
      congrArg (Sigma.map id _) (flag.apply_symm_apply _)
    let j (b : {b // (S v).vertex b = w}) : {b // end' b = ⟨v, w⟩} :=
      ⟨flag.symm ⟨v, b⟩, by rw [hend, b.2]⟩
    have hj : j.Bijective := by
      refine ⟨fun a b h => Subtype.ext (by simpa [j] using h), fun ⟨b, h⟩ => ?_⟩
      obtain ⟨⟨v', b⟩, rfl⟩ := flag.symm.surjective b
      cases (hend _ _).symm.trans h
      exact ⟨⟨b, rfl⟩, rfl⟩
    refine ((S v).component w).reindex (Equiv.ofBijective j hj).symm (hj.2.forall.2 fun b => ?_)
    rw [Equiv.ofBijective_symm_apply_apply]
    obtain ⟨_ | ⟨_ | _, rfl⟩, _⟩ := b
    · rfl
    all_goals exact (CurveGroupOperations.conjugate_conjugate _ _ _).symm
  · intro φ hφ hN ht
    have exists_opens_agree_mem (v) (x : P) := (S v).connected (fun w d => φ ⟨v, w⟩ (x * ι v d))
      (fun w => (hφ _).comp_continuous ((continuous_const_mul x).comp (continuous_inclusion (hD v))))
      (fun w y d hd => by rw [map_mul, ← mul_assoc]; exact hN _ _ _ hd)
      fun e y => by simp only [map_mul, ← mul_assoc]; exact ht (.inl ⟨v, e⟩) _
    have key (v w x d) : φ ⟨v, w⟩ (x * ι v d) ↔ φ ⟨v, base v⟩ x := by
      simpa using Iff.intro (exists_opens_agree_mem v x w (base v) d 1) (exists_opens_agree_mem v x _ _ _ _)
    have hone (w x) : φ w x ↔ φ ⟨w.1, base _⟩ x := by simpa using key w.1 w.2 x 1
    have hflag (v w x d s) : φ ⟨v, w⟩ (x * (ι v d * s)⁻¹) ↔ φ ⟨v, base v⟩ (x * s⁻¹) := by
      rw [mul_inv_rev, ← mul_assoc, ← map_inv, key]
    exact fun v w x y h => (hone w y).2 <| hconn (fun v => φ ⟨v, base v⟩) (fun _ => hφ _)
      (fun v x d hd => key v _ x ⟨d, hd⟩)
      (fun e x => (hflag _ _ _ _ _).symm.trans ((ht (.inr e) x).trans (hflag _ _ _ _ _)))
      _ _ _ _ ((hone v x).1 h)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Nodal
