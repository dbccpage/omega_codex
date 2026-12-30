import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Splittings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.DeepGroups

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {M M' : Fa p V}
theorem i1_sat (h : ∀ ψ, ∀ c ∈ ContinuousTwistedCocycles ψ, c ∈ M ψ → c ∈ M' ψ) : sat M ≤ sat M' := fun _ => by
  refine sup_le_sup_left (Submodule.span_mono ?_) _
  rintro _ ⟨s, a, b, ⟨φ, m, n, o⟩, e⟩
  exact ⟨s, a, b, ⟨φ, m, n, fun χ u v w => h χ _ (b χ v) (o χ u v w)⟩, e⟩
theorem annihilatorFamily_anti (h : M ≤ M') : pp M' ≤ pp M := by
  refine i1_sat fun ψ _ _ o => (iInf₂_mono fun χ _ => ?_ : (⨅ χ, ⨅ _ : χ * ψ = 1, pq ψ (M' χ)) ≤ ⨅ χ, ⨅ _ : χ * ψ = 1, pq ψ (M χ)) o
  refine Submodule.span_mono ?_
  exact fun _ a => ⟨a.1, fun v m => a.2 v (h χ m)⟩
theorem i1_fd [IsTopologicalGroup V] {n : ℕ} (x : Fin n → V) (d : Dense (Subgroup.closure (Set.range x) : Set V)) (ψ : Pt p V) : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) := by
  refine .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles ψ).subtype) ((injective_iff_map_eq_zero _).2 fun ⟨c, m⟩ o => Subtype.ext ?_)
  have k : Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
    clear o
    induction m using Submodule.span_induction with
    | mem _ a => exact a
    | zero => exact ⟨continuous_const, by simp⟩
    | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
    | smul t _ _ a => exact ⟨a.1.const_smul t, fun u v => by simp only [Pi.smul_apply, a.2, smul_eq_mul]; ring⟩
  have c1 : c 1 = 0 := by simpa using k.2 1 1
  refine k.1.ext_on d continuous_const fun y m => ?_
  induction m using Subgroup.closure_induction with
  | mem _ a => exact a.elim fun i e => e ▸ congrFun o i
  | one => exact c1
  | mul u v _ _ a b => simp [k.2, a, b]
  | inv u _ a => simpa [c1, a] using (k.2 u⁻¹ u).symm
end
theorem i1_of (bf : BoundedFunctionRingProperties) (kf : LayersAndProductsFreeHomology) (ks : SaturatedFamilies₂) (yi : StableFamilyInclusion) (il : SplittingsLinearSymmetric) : I1 := by
  classical
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 h10 U le op
  obtain ⟨rz, rb, il⟩ := il p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 h10 U le op
  replace yi := yi p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op
  obtain ⟨⟨_, _, f3, n, x, χ, f4, f5, f6⟩, -⟩ := kf p Q g a b G₀ h1 h2 h3 h4 h5 U U op op
  obtain ⟨-, -, ⟨ψ, gp⟩, -⟩ := bf p U _ x χ f3 f4 f5 f6
  generalize κ.range = G at *
  let θ : U →* Br p U := ⟨⟨fun y => ⟨fun Ψ => Ψ.1 y, Algebra.subset_adjoin ⟨(· y), Submodule.subset_span ⟨fun _ => .single y 1, fun _ _ => by simp⟩, rfl⟩⟩, Subtype.ext (funext fun Ψ => Ψ.1.map_one)⟩,
    fun u v => Subtype.ext (funext fun Ψ => Ψ.1.map_mul u v)⟩
  have bl : ∀ {M : Fa p U}, IsRationalStableFamily G M → TwistedCoboundaries ≤ M := fun r χ => r.1 ▸ le_sup_left
  replace ks := fun M M' (r : IsRationalStableFamily G M) (r' : IsRationalStableFamily G M') => (ks p Q g a b G₀ h1 h2 h3 h4 h5 U θ M op (fun _ _ => rfl) fun χ _ => bl r χ).2.2.2 M' r.1 r'.1
  have zl : ∀ {M : Fa p U}, IsRationalStableFamily G M → sat TwistedCoboundaries ≤ M ∧ M ≤ sat ContinuousTwistedCocycles := fun r => ⟨(i1_sat fun χ _ _ o => bl r χ o).trans r.1.le, r.1.ge.trans (i1_sat fun _ _ o _ => o)⟩
  have sw : ∀ {A C D}, IsRationalStableFamily G A → IsRationalStableFamily G C → IsRationalStableFamily G D → SplitsOffThinSet G A TwistedCoboundaries C D → SplitsOffThinSet G C TwistedCoboundaries A D ∧ SplitsOffThinSet G A TwistedCoboundaries (pp D) (pp C) := fun a c d s => ((il _ _ _ _ _ a c d c d).2.2.2.2.2 s).imp_right And.left
  have mo : ∀ {A C D C' D'}, IsRationalStableFamily G A → IsRationalStableFamily G C → IsRationalStableFamily G D → IsRationalStableFamily G C' → IsRationalStableFamily G D' → SplitsOffThinSet G A TwistedCoboundaries C D → C' ≤ C → D ≤ D' → SplitsOffThinSet G A TwistedCoboundaries C' D' := fun a c d c' d' s => ((il _ _ _ _ _ a c d c' d').2.2.2.2.2 s).2.2.1
  have rp : ∀ {C}, IsRationalStableFamily G C → IsRationalStableFamily G (pp C) := fun c => (il _ _ _ _ _ c c c c c).1
  have iz : ∀ {C D}, IsRationalStableFamily G C → IsRationalStableFamily G D → (SplitsOffThinSet G ContinuousTwistedCocycles TwistedCoboundaries C D ↔ SplitsOffThinSet G (sat ContinuousTwistedCocycles) TwistedCoboundaries C D) := fun c d => (il _ _ _ _ _ c c d c d).2.2.2.2.1
  have lt : ∀ I I' : Fa p U, IsIdealFamily G I → IsIdealFamily G I' → IsIdealFamily G (pp I) ∧ IsIdealFamily G (sat (I ⊔ I')) ∧ IsIdealFamily G (sat (I ⊓ I')) := fun I I' i i' => by
    obtain ⟨r1, r2, r3, -, e, s⟩ := il _ _ _ _ _ rz i.1 i.1 i'.1 i'.1
    obtain ⟨-, s1, -, s2⟩ := s (e.1 i.2)
    exact ⟨⟨r1, (iz r1 r1).2 s1⟩, (s2 ((iz i'.1 i'.1).1 i'.2)).imp (⟨r2, (iz r2 r2).2 ·⟩) (⟨r3, (iz r3 r3).2 ·⟩)⟩
  refine ⟨lt, by_contra fun inf => ?_⟩
  have ia : ∀ {A I}, IsRationalStableFamily G A → IsIdealFamily G I → SplitsOffThinSet G A TwistedCoboundaries I I := fun a i => (sw i.1 a i.1 (mo i.1 rz i.1 a i.1 (sw rz i.1 i.1 ((iz i.1 i.1).1 i.2)).1 (zl a).2 le_rfl)).1
  have key : ∀ {M N S}, Minimal (fun I => IsIdealFamily G I ∧ I ≠ sat TwistedCoboundaries) M → IsIdealFamily G N → IsIdealFamily G S → ¬ M ≤ S → M ≤ sat (N ⊔ S) → M ≤ N := fun {M N S} m n s ns l => by
    have m1 := m.1.1
    have A := rp n.1
    have e : sat (S ⊓ M) = sat TwistedCoboundaries := by_contra fun o => ns ((m.2 ⟨(lt _ _ s m1).2.2, o⟩ ((i1_sat (M := S ⊓ M) fun _ _ _ c => c.2).trans m1.1.1.le)).trans ((i1_sat (M := S ⊓ M) fun _ _ _ c => c.1).trans s.1.1.le))
    have s1 : SplitsOffThinSet G (pp N) TwistedCoboundaries N S := mo A n.1 (rp rz) n.1 s.1 (sw n.1 A (rp rz) (sw n.1 rz n.1 (sw rz n.1 n.1 ((iz n.1 n.1).1 n.2)).1).2).1 le_rfl ((annihilatorFamily_anti (zl (rp s.1)).2).trans (ks _ _ s.1 s.1).2.2.le)
    have s2 := (((il _ _ _ _ _ A n.1 s.1 s.1 s.1).2.2.2.2.2 s1).2.2.2 (ia A s)).1
    rw [sup_idem, s.1.1] at s2
    have s3 := (((il _ _ _ _ _ A m1.1 s.1 m1.1 m1.1).2.2.2.2.2 (mo A (lt _ _ n s).2.1.1 s.1 m1.1 s.1 s2 l le_rfl)).2.2.2 (ia A m1)).2
    rw [inf_idem, m1.1.1, e] at s3
    have s4 := (sw m1.1 A rb (sw A m1.1 rb s3).1).2
    rw [(ks _ _ n.1 n.1).2.2] at s4
    exact yi M N m1.1 n.1 (il _ _ _ _ _ m1.1 m1.1 m1.1 m1.1 m1.1).2.2.2.1 ((iz m1.1 n.1).2 (sw m1.1 rz n.1 (mo m1.1 (rp rb) n.1 rz n.1 s4 ((ks _ _ rz rz).2.2.ge.trans (annihilatorFamily_anti (zl (rp rz)).1)) le_rfl)).1)
  have := i1_fd x f6 ψ
  have sz : ∀ {S : Fa p U}, IsRationalStableFamily G S → S ψ ≤ ContinuousTwistedCocycles ψ := fun ⟨_, O, d, c, h⟩ => (h O le_rfl d le_rfl c ψ gp.2.1).2.1
  have gr : ∀ k : ℕ, ∃ S, IsIdealFamily G S ∧ k ≤ finrank ℂ_[p] (S ψ) ∧ {M | Minimal (fun I => IsIdealFamily G I ∧ I ≠ sat TwistedCoboundaries) M ∧ M ≤ S}.Finite := fun k => by
    induction k with
    | zero =>
      obtain ⟨M, m⟩ := Set.Infinite.nonempty inf
      exact ⟨M, m.1.1, Nat.zero_le _, (Set.finite_singleton M).subset fun N n => n.2.antisymm (m.2 n.1.1 n.2)⟩
    | succ k ih =>
      obtain ⟨S, s, r, f⟩ := ih
      obtain ⟨N, n, o⟩ := (Set.Infinite.sdiff inf f).nonempty
      have i := (lt _ _ n.1.1 s).2.1
      have : FiniteDimensional ℂ_[p] (sat (N ⊔ S) ψ) := Submodule.finiteDimensional_of_le (sz i.1)
      have e := (gp.2.2 _ (ks _ _ n.1.1.1 s.1).2.1).2.1
      refine ⟨_, i, r.trans_lt (Submodule.finrank_lt_finrank_of_lt (e ▸ right_lt_sup.2 fun l => o ⟨n, (ks _ _ n.1.1.1 s.1).1 ψ gp l⟩)), (f.insert N).subset fun M m => ?_⟩
      exact (em (M ≤ S)).elim (fun l => .inr ⟨m.1, l⟩) fun l => have q := key m.1 n.1.1 s l m.2; .inl (q.antisymm (n.2 m.1.1 q))
  obtain ⟨S, s, r, -⟩ := gr (finrank ℂ_[p] (ContinuousTwistedCocycles ψ) + 1)
  exact (Submodule.finrank_mono (sz s.1)).not_gt r
end ProPGrothendieck.VirtuallySolubleAction
