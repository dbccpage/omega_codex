import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.AdditiveMapsDescent

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {Q G E E₁ : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group E₁] [TopologicalSpace E₁] [IsTopologicalGroup E₁] [T2Space E₁]
  {N : Subgroup Q} {q : N →* G} {R : OpenSubgroup E} {m : R →* E₁}
theorem isOpenMap_of_continuous_surjective (c : Continuous m) (s : Function.Surjective m) : IsOpenMap m :=
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  have : IsTopologicalGroup R := inferInstanceAs (IsTopologicalGroup R.toSubgroup)
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c s)).isOpenMap
theorem sl_dn (c : Continuous m) (s : Function.Surjective m) {P : E → Prop} (h : ∀ᶠ e in 𝓝 1, P e) : ∀ᶠ a in 𝓝 1, ∃ e : R, P e ∧ m e = a :=
  m.map_one ▸ (isOpenMap_of_continuous_surjective c s).image_mem_nhds ((continuous_subtype_val.tendsto' (1 : R) 1 rfl).eventually h)
theorem sl_up (c : Continuous m) {P : E₁ → Prop} (h : ∀ᶠ a in 𝓝 1, P a) : ∀ᶠ e in 𝓝 (1 : E), ∃ d : R, P (m d) ∧ d.1 = e :=
  R.isOpen.isOpenMap_subtype_val.image_mem_nhds (x := (1 : R)) ((c.tendsto' 1 1 m.map_one).eventually h)
open Classical in
variable (q) in
def extendByZeroOfTop : ((⊤ : OpenSubgroup G) → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p] where
  toFun ψ u := if h : u ∈ N then ψ ⟨q ⟨u, h⟩, trivial⟩ else 0
  map_add' a b := funext fun u => by by_cases h : u ∈ N <;> simp [h]
  map_smul' a b := funext fun u => by by_cases h : u ∈ N <;> simp [h]
theorem sl_x1 (ψ : (⊤ : OpenSubgroup G) → ℂ_[p]) (u : N) : extendByZeroOfTop q ψ u = ψ ⟨q u, trivial⟩ := dif_pos u.2
theorem sl_x0 (ψ : (⊤ : OpenSubgroup G) → ℂ_[p]) {u} (h : u ∉ N) : extendByZeroOfTop q ψ u = 0 := dif_neg h
variable {κ : E →* MulAut Q} {κ₁ : E₁ →* MulAut G} {r : E → padicAbsGaloisGroup p} {r₁ : E₁ → padicAbsGaloisGroup p} {S : Set E} {S₁ : Set E₁}
  (o : IsOpen (N : Set Q)) (hq : Up p N q) (c : Continuous m) (s : Function.Surjective m) (hN : ∀ e, ∀ u ∈ N, κ e u ∈ N)
  (hk : ∀ (e : R) (u v : N), v.1 = κ e u → q v = κ₁ (m e) (q u)) (hr : ∀ e : R, r₁ (m e) = r e) (hS : ∀ e : R, m e ∈ S₁ ↔ e.1 ∈ S)
include o hq c s hN hk hr hS
theorem sl_ext {ψ : (⊤ : OpenSubgroup G) → ℂ_[p]} (a : Continuous ψ) (b : ∀ u v, ψ (u * v) = ψ u + ψ v) {z : padicAbsGaloisGroup p → ℂ_[p]}
    (h : ∀ᶠ e in 𝓝 (1 : E₁), e ∈ S₁ → ∀ u v : (⊤ : OpenSubgroup G), (v : G) = κ₁ e u → ψ v = z (r₁ e) * r₁ e • ψ u) :
    IsZeroExtendedHom N (extendByZeroOfTop q ψ) ∧ ∀ᶠ e in 𝓝 (1 : E), e ∈ S → ∀ y, extendByZeroOfTop q ψ (κ e y) = z (r e) * r e • extendByZeroOfTop q ψ y := by
  refine ⟨⟨continuous_iff_continuousAt.2 fun u => ?_, fun _ => sl_x0 ψ, fun x hx y hy => ?_⟩, (sl_up c h).mono ?_⟩
  · by_cases w : u ∈ N
    · exact (continuousOn_iff_continuous_domRestrict.2 ((a.comp (hq.1.subtype_mk fun _ => trivial)).congr fun u => (sl_x1 ψ u).symm)).continuousAt (o.mem_nhds w)
    · exact (continuousOn_const.congr fun _ => sl_x0 ψ).continuousAt ((N.isClosed_of_isOpen o).isOpen_compl.mem_nhds w)
  · refine (sl_x1 ψ (⟨x, hx⟩ * ⟨y, hy⟩)).trans (.trans ?_ (congrArg₂ _ (sl_x1 ψ ⟨x, hx⟩) (sl_x1 ψ ⟨y, hy⟩)).symm)
    exact (congrArg ψ (Subtype.ext (q.map_mul _ _))).trans (b _ _)
  · rintro _ ⟨e, h, rfl⟩ i y
    by_cases w : y ∈ N
    · rw [← hr, sl_x1 ψ ⟨y, w⟩, sl_x1 ψ ⟨_, hN e y w⟩]
      exact h ((hS e).2 i) _ _ (hk e _ _ rfl)
    · rw [sl_x0 ψ w, sl_x0 ψ fun n => w (by simpa using hN e⁻¹ _ n), show r e • (0 : ℂ_[p]) = 0 from (MulSemiringAction.toRingHom _ ℂ_[p] (r e)).map_zero, mul_zero]
theorem sl_res (A : OpenSubgroup G) : ∃ (O : OpenSubgroup Q) (t : O →* A) (s : A → O), Continuous t ∧ (∀ a, t (s a) = a) ∧ (∀ u : N, u.1 ∈ O ↔ q u ∈ A) ∧ (∀ (u : O) (v : N), u.1 = v.1 → (t u).1 = q v) ∧
    ∀ ψ : O → ℂ_[p], Continuous ψ → (∀ u v, ψ (u * v) = ψ u + ψ v) → Continuous (ψ ∘ s) ∧ (∀ u v, ψ (s (u * v)) = ψ (s u) + ψ (s v)) ∧ (∀ u, ψ (s (t u)) = ψ u) ∧ ∀ z : padicAbsGaloisGroup p → ℂ_[p],
      (∀ᶠ e in 𝓝 (1 : E), e ∈ S → ∀ u v : O, (v : Q) = κ e u → ψ v = z (r e) * r e • ψ u) → ∀ᶠ e in 𝓝 (1 : E₁), e ∈ S₁ → ∀ u v : A, (v : G) = κ₁ e u → ψ (s v) = z (r₁ e) * r₁ e • ψ (s u) := by
  obtain ⟨O, t, σ, le, tc, ts, mO, tq, H⟩ := sl_fac o hq A
  refine ⟨O, t, σ, tc, ts, mO, tq, fun ψ a b => ⟨(H ψ a b).1, (H ψ a b).2.1, (H ψ a b).2.2, fun z h => (sl_dn c s h).mono ?_⟩⟩
  rintro _ ⟨e, h, rfl⟩ i u v w
  have k : q ⟨_, hN e _ (le (σ u).2)⟩ = v := by rw [hk e ⟨_, le (σ u).2⟩ _ rfl, ← tq (σ u) _ rfl, ts, w]
  rw [hr, ← h ((hS e).1 i) (σ u) ⟨_, (mO ⟨_, hN e _ (le (σ u).2)⟩).2 (k ▸ v.2)⟩ rfl, ← (H ψ a b).2.2 ⟨κ e _, _⟩]
  exact congrArg (ψ ∘ σ) (Subtype.ext ((tq _ _ rfl).trans k).symm)
theorem weights_level_of_weights (h : HasWeightsZeroOneAlong p (κ ·) r S) : HasWeightsZeroOneAlong p (κ₁ ·) r₁ S₁ := fun A f fc => by
  obtain ⟨O, t, σ, tc, ts, -, -, H⟩ := sl_res o hq c s hN hk hr hS A
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] σ) (h O (f.comp t) (fc.comp tc))
  rw [Submodule.map_span] at this
  convert Submodule.span_mono _ this using 1
  · exact funext fun a => congrArg (fun x => (f x).toAdd) (ts a).symm
  · rintro _ ⟨ψ, ⟨a, b, k, l, h⟩, rfl⟩
    exact ⟨(H ψ a b).1, (H ψ a b).2.1, k, l, (H ψ a b).2.2.2 (fun σ => zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ^ k) h⟩
theorem sl_w1 : W1 p κ r S → W1 p κ₁ r₁ S₁ := fun ⟨ψ, ⟨a, _, b⟩, n, h⟩ => by
  obtain ⟨O, t, σ, -, -, -, -, H⟩ := sl_res o hq c s hN hk hr hS ⊤
  obtain ⟨h1, h2, h3, h4⟩ := H (fun u => ψ u) (a.comp continuous_subtype_val) fun u v => b _ trivial _ trivial
  refine ⟨fun g => ψ (σ ⟨g, trivial⟩), ⟨h1.comp (continuous_id.subtype_mk _), fun _ n => (n trivial).elim, fun x _ y _ => h2 ⟨x, trivial⟩ ⟨y, trivial⟩⟩, fun z => n (funext fun u => ?_),
    (h4 (fun σ => zC p (padicCyclotomicChar σ : ℤ_[p]ˣ)) (h.mono fun e h i u v w => w ▸ h i u)).mono fun e h i u => h i _ _ rfl⟩
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  obtain ⟨k, k0, -, w⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite u
  have e : ψ (u ^ k) = 0 := (h3 ⟨_, w⟩).symm.trans (congrFun z (t ⟨_, w⟩).1)
  rw [show ψ (u ^ k) = k • ψ u from congrArg Multiplicative.toAdd ((MonoidHom.mk' (fun x => Multiplicative.ofAdd (ψ x)) fun u v => b u trivial v trivial).map_pow u k)] at e
  simpa [k0.ne'] using e
theorem mem_span_level_eigenfunctions_weight_le_one (h : HasWeightsZeroOneAlong p (κ₁ ·) r₁ S₁) (F : Q → ℂ_[p]) (f : IsZeroExtendedHom N F) : F ∈ Submodule.span ℂ_[p]
    {ψ | IsZeroExtendedHom N ψ ∧ ∃ k ≤ 1, ∀ᶠ e in 𝓝 (1 : E), e ∈ S → ∀ y, ψ (κ e y) = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ k * r e • ψ y} := by
  obtain ⟨O, t, σ, le, -, -, mO, tq, H⟩ := sl_fac o hq ⊤
  obtain ⟨h1, h2, h3⟩ := H (fun u => F u) (f.1.comp continuous_subtype_val) fun u v => f.2.2 _ (le u.2) _ (le v.2)
  have := Submodule.mem_map_of_mem (f := extendByZeroOfTop q) (h ⊤ (.mk' (fun x => .ofAdd (F (σ x))) h2) (continuous_ofAdd.comp h1))
  rw [Submodule.map_span] at this
  convert Submodule.span_mono _ this using 1
  · funext u
    by_cases w : u ∈ N
    · rw [sl_x1 _ ⟨u, w⟩]
      exact (h3 ⟨u, (mO ⟨u, w⟩).2 trivial⟩).symm.trans (congrArg (fun x => F (σ x)) (Subtype.ext (tq _ _ rfl)))
    · rw [sl_x0 _ w, f.2.1 u w]
  · rintro _ ⟨ψ, ⟨a, b, k, l, h⟩, rfl⟩
    obtain ⟨x, y⟩ := sl_ext o hq c s hN hk hr hS a b (z := fun σ => zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ^ k) h
    exact ⟨x, k, l, y⟩
theorem weightOne_of_weightOne_level_top (e : N = ⊤) : W1 p κ₁ r₁ S₁ → W1 p κ r S := fun ⟨ψ, ⟨a, _, b⟩, n, h⟩ => by
  obtain ⟨x, y⟩ := sl_ext o hq c s hN hk hr hS (ψ := fun u => ψ u) (a.comp continuous_subtype_val) (fun u v => b _ trivial _ trivial)
    (z := fun σ => zC p (padicCyclotomicChar σ : ℤ_[p]ˣ)) (h.mono fun e h i u v w => w ▸ h i u)
  exact ⟨_, (congrArg (IsZeroExtendedHom · _) e).mp x, fun z => n (funext (hq.2.1.forall.2 fun u => ((sl_x1 (q := q) (fun v => ψ v.1) u).symm.trans (congrFun z u.1) :))), y⟩
end ProPGrothendieck.MarkedSurfaceGroups
