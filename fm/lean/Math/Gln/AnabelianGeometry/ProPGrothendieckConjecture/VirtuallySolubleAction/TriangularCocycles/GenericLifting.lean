import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.FractionFieldSections

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix Submodule Module
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A P U S J : Type} [CommRing A] [TopologicalSpace A] [Group U] [TopologicalSpace U] {ev : P → A →+* ℂ_[p]} [Fintype S] [Fintype J] {r : S → ℕ} {o : S} {N : Set (U → U)}
variable [IsTopologicalRing A] [T2Space A] [IsDomain A] [IsNoetherianRing A] {ρ : U → Matrix S S A} {θ : S → U →* A} {x : J → U} (t : TriangularFamily₂ ev ρ r θ x) {W : Submodule A (U → A)} {M : Submodule A (U → S → A)}
include t
theorem TriangularFamily₂.g2 (z : r o = 0) {ν} {c : Fin ν → U → A} (bw : TwistedCoboundaries (θ o) ≤ span A (Set.range c)) (sw : ∀ k ∈ N, (∀ y ∈ span A (Set.range c), y ∘ k ∈ span A (Set.range c)) ∧ ∀ b ∈ MatrixCocycles₃ ρ, b ∘ k ∈ MatrixCocycles₃ ρ ∧ ρ ∘ k = ρ) (s : Fin ν → MatrixCocycles₃ ρ) {g : A} (w : g ≠ 0)
    (u : ∀ i, ((s i).1 · o) = g • c i) (u' : ∀ k (a a' : _ → A), k ∈ insert id N → rla k a a' _ c ∈ TwistedCoboundaries (θ o) → (∑ i, a i • (s i).1) ∘ k - ∑ i, a' i • (s i).1 ∈ MatrixCoboundaries₂ ρ) : ∃ M, FractionFieldSection ρ N o (span A (Set.range c)) M := by
  have zs := fun a : _ → A => sum_mem fun i (_ : i ∈ Finset.univ) => (MatrixCocycles₃ ρ).smul_mem (a i) (s i).2
  have bk : ∀ k ∈ N, ∀ b ∈ MatrixCoboundaries₂ ρ, b ∘ k ∈ MatrixCoboundaries₂ ρ := fun k h b m => by have := precomp_mem_matrixCoboundaries k m; rwa [((sw k h).2 0 (zero_mem _)).2] at this
  have ub : ∀ a : _ → A, ((∑ i, a i • (s i).1) · o) = g • ∑ i, a i • c i := fun a => funext fun y => by simp [show ∀ i, (s i).1 y o = _ from fun i => congrFun (u i) y, Finset.mul_sum, mul_left_comm]
  refine ⟨⟨⟨⟨{b | b ∈ MatrixCocycles₃ ρ ∧ (b · o) ∈ span _ (Set.range c) ∧ ∃ (e : A) (a : _ → A), e ≠ 0 ∧ e • b - ∑ i, a i • (s i).1 ∈ MatrixCoboundaries₂ ρ}, fun ⟨b1, b2, e, a, b3, b4⟩ ⟨c1, c2, e', a', c3, c4⟩ => ⟨add_mem b1 c1, add_mem b2 c2, e * e', e' • a + e • a',
    mul_ne_zero b3 c3, by convert add_mem (smul_mem _ e' b4) (smul_mem _ e c4) using 1; simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc, Finset.sum_add_distrib, ← Finset.smul_sum]; module⟩⟩, zero_mem _, zero_mem _, 1, 0, by simp⟩,
    fun f b ⟨b1, b2, e, a, b3, b4⟩ => ⟨smul_mem _ f b1, smul_mem _ f b2, e, f • a, b3, by convert smul_mem _ f b4 using 1; simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]; module⟩⟩,
    fun b m => ⟨t.rp.bo m, bw ((mem_coboundaries_iff_entry_matrixCoboundary t.tr z (t.dg · o)).2 ⟨b, m, rfl⟩), 1, 0, by simpa⟩, fun _ => And.left, fun _ m => m.2.1, fun b ⟨b1, _, e, a, b3, b4⟩ h => t.sa (mul_ne_zero w b3) b1 ?_,
    fun b ⟨b1, b2, e, a, b3, b4⟩ k h => ⟨((sw k h).2 b b1).1, (sw k h).1 _ b2, e, ?_⟩, ⟨g, w, fun y m => ((mem_span_range_iff_exists_fun _).1 m).elim fun a e => ⟨_, ⟨zs a, by rw [ub, e]; exact smul_mem _ _ m, 1, a, by simp⟩, e ▸ ub a⟩⟩,
    fun f n b b1 b2 ⟨_, _, e, a, b3, b4⟩ => ⟨b1, b2, e * f, a, mul_ne_zero b3 n, mul_smul e f b ▸ b4⟩⟩
  · convert sub_mem (smul_mem _ g b4) (u' id 0 (g • a) (.inl rfl) ((mem_coboundaries_iff_entry_matrixCoboundary t.tr z (t.dg · o)).2 ⟨_, b4, funext fun y => by
      simpa [relationMap_apply, congrFun h y, Finset.mul_sum, mul_assoc] using congrFun (ub a) y⟩)) using 1
    simp [smul_sub, mul_smul, Finset.smul_sum]
  obtain ⟨a', y⟩ := (mem_span_range_iff_exists_fun _).1 ((sw k h).1 _ ((mem_span_range_iff_exists_fun _).2 ⟨a, rfl⟩))
  exact ⟨a', b3, by convert add_mem (bk k h _ b4) (u' k a a' (.inr h) (by rw [relationMap_apply, y, sub_self]; exact zero_mem _)) using 1; ext; simp⟩
omit [IsTopologicalRing A] [T2Space A] [IsNoetherianRing A] in
theorem TriangularFamily₂.dt (j) : (ρ (x j) - 1).det ≠ 0 := fun h => (exists_mulVec_eq_zero_iff.2 h).elim fun a e => e.1 (funext fun T => by
  induction h : r T using Nat.strong_induction_on generalizing T with
  | _ _ ih => exact (mul_eq_zero.1 (show (θ T (x j) - 1) * a T = 0 by simpa [sub_mulVec, tri_mv t.tr fun L l => ih _ (h ▸ l) L rfl, t.dg, sub_mul] using congrFun e.2 T)).resolve_left fun y => by simpa using t.rq T ∅ j id 1 (by simp [y]))
variable (v : HasCocycleRelationMatrix ev ρ x) (z : r o = 0) [Module.Finite A W] (bw : TwistedCoboundaries (θ o) ≤ W) (sw : ∀ k ∈ N, (∀ c ∈ W, c ∘ k ∈ W) ∧ ∀ b ∈ MatrixCocycles₃ ρ, b ∘ k ∈ MatrixCocycles₃ ρ ∧ ρ ∘ k = ρ)
include v z bw sw
set_option maxHeartbeats 600000 in
theorem TriangularFamily₂.ge : ∃ d ≠ 0, ∀ Ψ, ev Ψ d ≠ 0 → (∃ M, IsInvariantSectionGraph (pv (ev Ψ) ρ) N o (vs (ev Ψ) W) M) → ∃ M, FractionFieldSection ρ N o W M := by
  have := t.fi
  obtain ⟨ν, c, rfl⟩ := fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 ‹Module.Finite _ W›)
  obtain ⟨j⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card J by have := t.cd; omega)
  let K := {q : (U → U) × (Fin ν → A) × (Fin ν → A) // q.1 ∈ insert id N ∧ rla q.1 q.2.1 q.2.2 _ c ∈ TwistedCoboundaries (θ o)}
  let π := Tq ρ (x j) o c (fun q : K => q.1.1) (·.1.2.1) (·.1.2.2) ∘ₗ .prodMap ((MatrixCocycles₃ ρ).subtype.compLeft _) .id
  obtain ⟨d, d0, a⟩ := t.zv v
  obtain ⟨e, e0, b⟩ := finrank_valueSpan_eq_off_hypersurface (C := ℂ_[p]) (f := 0) (by simpa using Ideal.isPrime_bot) (LinearMap.range π) (.inl rfl)
  refine ⟨d * e, mul_ne_zero d0 (by simpa using e0), fun Ψ n ⟨M, m⟩ => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at n
  obtain ⟨⟨s, g⟩, u, w⟩ : ∃ s, π s = 0 ∧ s.2 ≠ 0 := by
    by_contra! h
    choose l l1 l2 using fun i => (m.2.2.1 _).1 (comp_mem_valueSpan (ev Ψ) (subset_span ⟨i, rfl⟩))
    let Φ := (Tq (pv (ev Ψ) ρ) (x j) o (ev Ψ ∘ c ·) (fun q : K => q.1.1) (ev Ψ ∘ ·.1.2.1) (ev Ψ ∘ ·.1.2.2)).prod (.snd _ _ _)
    let y := (ev Ψ).toSemilinearMap.comp (LinearMap.snd A (Fin ν → MatrixCocycles₃ ρ) _)
    have q : ∀ s : (Fin ν → MatrixCocycles₃ ρ) × A, Φ (fun i x => ev Ψ ∘ (s.1 i).1 x, ev Ψ s.2) ∈ span ℂ_[p] (Set.range fun s => (ev Ψ ∘ π s, y s)) := fun s =>
      subset_span ⟨s, Prod.ext (Tq_map_ringHom ρ (x j) (ev Ψ) o c (fun q : K => q.1.1) (·.1.2.1) (·.1.2.2) (fun i => (s.1 i).1, s.2)).symm rfl⟩
    have q1 : ∀ k : K, rla k.1.1 (ev Ψ ∘ k.1.2.1) (ev Ψ ∘ k.1.2.2) _ l ∈ MatrixCoboundaries₂ (pv (ev Ψ) ρ) := fun k => by
      have := fun a : _ → ℂ_[p] => sum_mem fun i (_ : i ∈ Finset.univ) => M.smul_mem (a i) (l1 i)
      refine mem_matrixCoboundaries_of_entry_mem (tri_e t.tr _) z (θ := pc (ev Ψ) (θ o)) (fun y => congrArg (ev Ψ) (t.dg y o)) m.1 (fun b u => (m.2.2.2 b u).1) ?_ ?_
      · rw [relationMap_apply]; exact sub_mem (k.2.1.elim (fun h => by rw [h]; exact this _) ((m.2.2.2 _ (this _)).2 _)) (this _)
      exact (mem_coboundaries_iff_exists_mul_sub_one.1 k.2.2).elim fun a h => mem_coboundaries_iff_exists_mul_sub_one.2 ⟨ev Ψ a, fun y => by simpa [relationMap_apply, fun i y => congrFun (l2 i) y] using congrArg (ev Ψ) (h y)⟩
    refine one_ne_zero (α := ℂ_[p]) (fr_ker (ev Ψ) π y _ _ rfl le_rfl (b _ n.2).ge ⊥ (fun s k => (congrArg (ev Ψ) (h s k)).trans (map_zero _)) (y := Φ (l, 1)) ?_
      ((Tq_eq_zero_iff (pv (ev Ψ) ρ) (x j) (s := (l, 1))).2 ⟨by simpa using l2, fun k => nq_eq_zero_of_mem_matrixCoboundaries _ _ (q1 k)⟩))
    generalize span ℂ_[p] (Set.range fun s => (ev Ψ ∘ π s, y s)) = Γ at q ⊢
    clear_value Φ
    rw [show (l, 1) = ∑ i, (LinearMap.inl _ _ ℂ_[p] ∘ₗ .single ℂ_[p] _ i) (l i) + (0, 1) by ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single], map_add, map_sum]
    refine add_mem (sum_mem fun i _ => map_mem_of_mem_span_of_forall (a Ψ n.1 (m.2.1 (l1 i))) (Φ ∘ₗ .inl _ _ ℂ_[p] ∘ₗ .single ℂ_[p] (fun _ => U → S → ℂ_[p]) i) Γ (Set.forall_mem_image.2 fun b u => ?_)) (by convert q (0, 1) using 2; ext <;> simp)
    convert q (Pi.single i ⟨b, u⟩, 0) using 1
    refine congrArg Φ (Prod.ext (funext fun k => ?_) (by simp))
    obtain rfl | h := eq_or_ne k i <;> simp [*, Pi.zero_def, Function.comp_def]
  obtain ⟨u, u'⟩ := (Tq_eq_zero_iff ρ (x j) (o := o) (c := c) (k := fun q : K => q.1.1) (a := (·.1.2.1)) (a' := (·.1.2.2)) (s := (fun i => (s i).1, g))).1 u
  have zs := fun a : _ → A => sum_mem fun i (_ : i ∈ Finset.univ) => (MatrixCocycles₃ ρ).smul_mem (a i) (s i).2
  refine t.g2 z bw sw s w u fun k a a' h e => t.sa (t.dt j) (sub_mem (h.elim (fun h => by rw [h]; exact zs _) fun h => ((sw _ h).2 _ (zs _)).1) (zs _)) (det_smul_mem_matrixCoboundaries ρ (x j) ?_)
  rw [← relationMap_apply]; exact u' ⟨(k, a, a'), h, e⟩
end ProPGrothendieck.VirtuallySolubleAction
