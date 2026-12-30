import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W}
theorem p4_lc {R : Type} [Monoid R] {ψ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter ψ) : IsLocallyConstant ψ := by
  obtain ⟨n, h⟩ := h
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => (eventually_all.2 fun i => ?_).mono fun y k => by rw [← mul_inv_cancel_left x y, map_mul, h (x⁻¹ * y) k, mul_one]
  have c : Continuous fun y => ‖(L.l (x⁻¹ * y)).toAdd i‖ := by fun_prop
  refine ((c.tendsto x).eventually_le_const (u := (p : ℝ) ^ (-n : ℤ)) ?_).mono fun y k => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 k)
  simpa using pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
theorem character_comp_action_eq_of_mem {R : Type} [Monoid R] {ψ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter ψ) {N : Subgroup E} (f : L.FixesCocycles N 1) {u} (m : u ∈ N) : ψ ∘ L.κ u = ψ := funext fun x => by
  obtain ⟨n, h⟩ := h
  have : L.l (L.κ u x) = L.l x := funext fun i => Subtype.val_injective ((algebraMap ℚ_[p] (PadicAlgCl p)).injective
    (congrFun (f u m (fun y => algebraMap ℚ_[p] _ ((L.l y).toAdd i)) ⟨(continuous_algebraMap _ _).comp (by fun_prop), by simp⟩) x))
  rw [Function.comp, ← mul_inv_cancel_left x (L.κ u x), map_mul, h (x⁻¹ * _) (by simp [this]), mul_one]
theorem p4_int (r0 : R0) {ψ : L.O →* PadicAlgCl p} (h : L.IsFiniteOrderMovingCharacter ψ) {z} (hz : IsContinuousCocycle₃ ψ z) : ∃ (o : Subring (PadicAlgCl p)) (χ : L.O →* o) (m : L.O → o) (n : ℕ), IsIntegersOfFiniteExtension o ∧ up χ = ψ ∧ (↑) ∘ m = (p : PadicAlgCl p) ^ n • z := by
  obtain ⟨o, ho⟩ := r0.1 p
  have f := (p4_lc h).range_finite.union ((((Set.finite_range L.S.a).union (Set.finite_range L.S.b)).union (Set.finite_range fun i => L.S.c i (ofAdd 1))).image z)
  obtain ⟨o, -, ho, n, k⟩ := (r0.2 p o 0 ho).2.2.2.2 f.toFinset
  simp only [f.mem_toFinset] at k
  have a x : ψ x ∈ o := (k _ (.inl ⟨x, rfl⟩)).2 (by
    obtain ⟨r, h⟩ := h
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero r (Fact.out : p.Prime).ne_zero), ← norm_pow, ← map_pow, h _ (by simp), norm_one])
  have z1 : z 1 = 0 := by simpa using hz.2 1 1
  let S : Subgroup L.O :=
    { carrier := (fun x => (p : PadicAlgCl p) ^ n * z x) ⁻¹' o
      mul_mem' := fun {x y} u v => by
        simp only [Set.mem_preimage, hz.2, mul_add, mul_left_comm _ (ψ x)]
        exact o.add_mem u (o.mul_mem (a x) v)
      one_mem' := by simp [z1]
      inv_mem' := fun {x} u => by
        have := hz.2 x⁻¹ x
        rw [inv_mul_cancel, z1, eq_comm, add_eq_zero_iff_eq_neg] at this
        simp only [Set.mem_preimage, this, mul_neg, mul_left_comm _ (ψ x⁻¹)]
        exact o.neg_mem (o.mul_mem (a _) u) }
  have c : IsClosed (S : Set L.O) := (isCompact_iff_compactSpace.2 (r0.2 p o 0 ho).2.1).isClosed.preimage (continuous_const.mul hz.1)
  exact ⟨o, ψ.codRestrict o a, fun x => ⟨_, c.closure_subset_iff.2 ((Subgroup.closure_le S).2 fun y m => (k _ (.inr ⟨y, m, rfl⟩)).1) (L.S.dense x)⟩, n, ho, rfl, rfl⟩
theorem isContinuousCocycle_iff_coe {o : Subring (PadicAlgCl p)} {χ : L.O →* o} {m : L.O → o} : IsContinuousCocycle₃ χ m ↔ IsContinuousCocycle₃ (up χ) ((↑) ∘ m) :=
  and_congr continuous_induced_rng (forall₂_congr fun _ _ => Subtype.ext_iff)
end
theorem p4_of (r0 : R0) (w2 : W2) (fe : UniversalCharacterExists) (_zv : CocyclesFromValues) (sg : SpansForUniversalCharacter) (hs : HS) (dt : LayerDeterminantStatement) (bu : BU) (tt : TT) (ys : WeightsSplitExtension) (gs : ExtensionCocycleStatement) : P4 := by
  intro p _ E _ _ _ W hp ax L T bg ⟨p1, sp⟩ ψ ch
  by_cases h1 : ψ = 1
  · exact h1 ▸ p1
  replace hs := hs p E W hp ax L
  have key {ψ} (ch : L.IsFiniteOrderMovingCharacter ψ) U (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V] (ρ : _ →* Module.End _ V) π (H : L.IsCohomologyOfCharacter ψ U ρ π) (h : HasNoProperStableSubspace ρ ∨ W.WeightsSatisfy ρ (1 ≤ ·)) : L.P1 ψ :=
    ((hs ψ (p4_lc ch)).2.2 U V ρ π H).1.2 ((w2 p E W hp ax U V ρ H.2.1).2 (dt p E W hp ax L ψ U V ρ π p1 ch H) h)
  obtain ⟨N, m⟩ := bg.1
  obtain ⟨N₁, m, -, f1⟩ := (hs 1 (.const 1)).2.1 T bg N m
  obtain ⟨⟨U, V, _, _, ρ, π, H⟩, a, -⟩ := hs ψ (p4_lc ch)
  obtain ⟨N, m, le, f2⟩ := a T bg N₁ m
  replace f1 : L.FixesCocycles N 1 := fun u m => f1 u (le m)
  have no := (bg.2 N m).1
  replace sp := sp N m f1
  have irr {ψ} (ch : L.IsFiniteOrderMovingCharacter ψ) (s : SpansCohomologyEndomorphisms ψ (RingHom.id _) (L.k N)) : L.P1 ψ := by
    obtain ⟨⟨U, V, _, _, ρ, π, H⟩, -, a⟩ := hs ψ (p4_lc ch)
    have := H.2.1.2.1
    exact key ch U V ρ π H (.inl (((bu _ _ Unit (fun _ => V) fun _ => ρ).1 ()).1 (eq_top_mono (Submodule.span_mono (Set.image_subset_range _ _))
      (((a U V ρ π H).2.2.2 N fun u m => (H.1 u).2 (character_comp_action_eq_of_mem ch f1 m)).1 s))).1)
  refine (w2 p E W hp ax U V ρ H.2.1).1.elim (fun h => key ch U V ρ π H (.inr h)) fun ⟨A, w, A0, w1, st, wt⟩ => (A0 (eq_bot_iff.2 fun v vA => ?_)).elim
  obtain ⟨z, hz, rfl⟩ := H.2.2.1 v
  obtain ⟨o, χ, y, n, ho, rfl, hy⟩ := p4_int r0 ch hz
  obtain ⟨ck, fe⟩ := fe p E W hp ax L
  obtain ⟨Φ⟩ := fe o ho
  have c0 : L.IsFiniteOrderMovingCharacter χ := ch.imp fun n h x k => Subtype.ext (h x k)
  have c1 : L.IsFiniteOrderMovingCharacter (1 : L.O →* o) := ⟨0, fun _ _ => rfl⟩
  have e1 : cs (1 : L.O →* o) * Φ.θ = Φ.θ := MonoidHom.ext fun x => by simp
  obtain ⟨f, f0, hf⟩ := (sg p E W hp ax L o Φ N 1 f1 sp c1).2
  obtain ⟨g, g0, hg⟩ := (sg p E W hp ax L o Φ N χ f1 sp c0).2
  have zy : IsContinuousCocycle₃ (up χ) ((↑) ∘ y) := hy ▸ ⟨hz.1.const_smul _, fun a b => by simp only [Pi.smul_apply, hz.2, smul_eq_mul]; ring⟩
  have := (H.2.2.2 _ zy).1.2 (tt p E W hp ax L o Φ N χ 1 {m | IsContinuousCocycle₃ (up χ) ((↑) ∘ m) ∧ π ((↑) ∘ m) ∈ A} ⟨p1, no, f1, sp⟩ f2 c0 c1 (by rintro rfl; exact h1 rfl)
    (mem_of_superset (H.2.1.1.mem_nhds U.one_mem) fun x u m ⟨a, b⟩ => ⟨⟨a.1.comp (ck.comp (.prodMk_right x)), fun s t => by
      simpa only [Function.comp, map_mul, show up χ (L.κ x s) = _ from congrFun ((H.1 x).1 u) s] using a.2 (L.κ x s) (L.κ x t)⟩, by
        have := st (⟨x, u⟩⁻¹) _ b
        rwa [(H.2.2.2 _ a).2] at this⟩)
    (fun m ⟨a, b⟩ => ⟨isContinuousCocycle_iff_coe.2 a, e1.symm ▸ gs p E W hp ax L o Φ N χ m (f * g) f1 f2 c0 (isContinuousCocycle_iff_coe.2 a) (mul_ne_zero f0 g0) fun s t k => by
      rw [map_mul, mul_ne_zero_iff] at k
      obtain ⟨a1, a2, a3⟩ := hf s t k.1 (s.toMonoidHom.comp Φ.θ) (by rw [e1])
      obtain ⟨b1, b2, b3⟩ := hg s t k.2 (up χ * s.toMonoidHom.comp Φ.θ) (MonoidHom.ext fun x => by simp [t.2.1])
      exact ys p E W hp ax L N _ _ U V ρ π A w no f1 f2 ch a1 h1 a2 b2 (irr a1 a3) (irr b1 b3) H w1 st wt _ a b⟩) y ⟨zy, by rw [hy, map_smul]; exact A.smul_mem _ vA⟩)
  rw [hy, map_smul] at this
  exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
end ProPGrothendieck.MarkedExtensions₂.B
