import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ScalarCommutant

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
def submoduleSaturation {A V : Type} [CommRing A] [NoZeroDivisors A] [Nontrivial A] [AddCommGroup V] [Module A V] (N : Submodule A V) : Submodule A V where
  carrier := {x | ∃ s : A, s ≠ 0 ∧ s • x ∈ N}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_ne_zero a c, by
    rw [smul_add]; exact N.add_mem (by rw [mul_comm, mul_smul]; exact N.smul_mem _ b) (by rw [mul_smul]; exact N.smul_mem _ d)⟩
  smul_mem' c x := fun ⟨s, a, b⟩ => ⟨s, a, smul_comm c s x ▸ N.smul_mem c b⟩
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : MarkedLineFrame X) {σ n : Type} [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ))
def innerSubmodule : Submodule (PS p σ) (Fin M.k × n × n → PS p σ) where
  carrier := {u | M.In ρ u}
  zero_mem' := ⟨0, .zero_left _, fun _ => (Commute.zero_left _).sub_left (.zero_left _)⟩
  add_mem' := fun ⟨Z, a, b⟩ ⟨W, c, d⟩ => ⟨Z + W, a.add_left c, fun j => (congrArg (Commute · _) (add_sub_add_comm _ _ _ _)).mpr ((b j).add_left (d j))⟩
  smul_mem' r _ := fun ⟨Z, a, b⟩ => ⟨r • Z, a.smul_left r, fun j => by have := (b j).smul_left r; rwa [smul_sub] at this⟩
variable {ρ}
theorem mem_frameMotionDerivationPairs_of_Dz {a b} (h : M.MovesFramesBy ρ a b) : (a, b) ∈ frameMotionDerivationPairs ρ M := h
theorem mem_submoduleSaturation_span (cy : RegularMatrixCommutant) (r : ∀ c, HasIndependentPowers (ρ (M.x c))) {u} (h : M.In ρ u) : u ∈ submoduleSaturation (.span (PS p σ) (Set.range (M.Up ρ))) := by
  obtain ⟨Z, a, b⟩ := h
  have := NoZeroDivisors.to_isDomain (PS p σ)
  obtain ⟨l, hl⟩ : ∃ l : (Fin M.k → Matrix n n (PS p σ)) →ₗ[PS p σ] Fin M.k × n × n → PS p σ, ∀ ζ j, l ζ j = ζ j.1 j.2.1 j.2.2 := ⟨⟨⟨fun ζ j => ζ j.1 j.2.1 j.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have k : ∀ Y W (L : Matrix n n (PS p σ) →ₗ[PS p σ] _) c, HasIndependentPowers Y → Commute W Y → (∀ m, M.Up ρ (c, m) = l (L (Y ^ m))) → l (L W) ∈ submoduleSaturation (.span (PS p σ) (Set.range (M.Up ρ))) := fun Y W L c y w e => by
    obtain ⟨s, s0, h⟩ := ((cy _ n Y).1 y).1 W w
    refine ⟨s, s0, ?_⟩
    rw [← map_smul, ← map_smul]
    exact Submodule.span_mono (by rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨_, e m⟩) (Submodule.apply_mem_span_image_of_mem_span (l ∘ₗ L) h)
  have e : u = l (LinearMap.pi (fun _ => LinearMap.id (R := PS p σ)) Z) + ∑ c, l (LinearMap.single (PS p σ) _ c ((of fun a b => u (c, a, b)) - Z)) := by
    simp only [← map_sum, LinearMap.single_apply, Finset.univ_sum_single]; exact funext fun j => by simp [hl]
  rw [e]
  refine add_mem (k _ Z _ none (r none) a fun m => funext fun j => ?_) (sum_mem fun c _ => k _ _ _ (some c) (Ry_of_Ry_conj (by rw [← x_some_eq_conj_z]; exact r _)) (b c) fun m => funext fun j => ?_)
  · rw [hl, MarkedLineFrame.Up]; rfl
  rw [hl, LinearMap.single_apply, Pi.single_apply, MarkedLineFrame.Up]; split_ifs <;> rfl
theorem goodInCoordinates_of_functionsLinearOnLine : LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → SZ1 → RegularMatrixCommutant → FunctionsLinearOnLine → GoodInCoordinates := by
  intro _ rp sz cy bm p _ X σ n _ _ _ _ ρ f M i
  refine ⟨existsUnique_familyDerivation M f, ?_, fun D db => ?_⟩
  · rintro ⟨_ | c, m⟩
    · exact ⟨_, .pow_self _ m, fun c => (congrArg (Commute · _) (sub_self _)).mpr (.zero_left _)⟩
    refine ⟨0, .zero_left _, fun d => .sub_left ?_ (.zero_left _)⟩
    simp only [MarkedLineFrame.Up]
    split_ifs with e
    exacts [e ▸ .pow_self _ m, .zero_left _]
  obtain ⟨L, hL⟩ : ∃ L : _ →ₗ[PS p σ] _, ∀ u, L u = ∑ j, u j • D j := ⟨Fintype.linearCombination _ D, fun _ => rfl⟩
  have a : ∀ u, M.MovesFramesBy ρ (fun c => of fun a b => u (c, a, b)) (L u) := fun u => by
    have : M.MovesFramesBy ρ _ _ := (frameMotionDerivationPairs ρ M).sum_mem (t := Finset.univ) fun j _ => (frameMotionDerivationPairs ρ M).smul_mem (u j) (mem_frameMotionDerivationPairs_of_Dz M (db j))
    rw [Prod.fst_sum, Prod.snd_sum] at this
    convert this using 1
    · funext c; refine Matrix.ext fun a b => ?_
      rw [Finset.sum_apply, Matrix.sum_apply, Finset.sum_eq_single (c, a, b) _ (by simp)]
      · simp
      rintro ⟨d, x, y⟩ - e
      by_cases h : c = d
      · subst h; simp [single, show ¬ (x = a ∧ y = b) by rintro ⟨rfl, rfl⟩; exact e rfl]
      · simp [h]
    · exact hL u
  have b : ∀ u (w : WordCombination X × WordCombination X), M.dF ρ w.1 w.2 (L u) = M.Fd ρ D w ⬝ᵥ u := fun u w => by
    rw [hL, dotProduct]
    induction (Finset.univ : Finset (Fin M.k × n × n)) using Finset.induction_on with
    | empty => exact (bm p X σ n ρ f M _ _ 0 (derivationsAlongRep₂ ρ).zero_mem).1 ⟨1, 0, one_ne_zero, by simp⟩
    | insert j s h k => rw [Finset.sum_insert h, Finset.sum_insert h, add_comm, ((bm p X σ n ρ f M _ _ _ ((derivationsAlongRep₂ ρ).sum_mem fun j _ => (derivationsAlongRep₂ ρ).smul_mem _ (db j).1)).2 _ _ (db j).1).2, k, add_comm, mul_comm]; rfl
  have c : ∀ u, (∀ a, M.DerivationBasisEntry D a ⬝ᵥ u = 0) ↔ ∀ c, L u (M.x c) = 0 := fun u => by
    rw [Option.forall, and_iff_left (x_some_eq_zero_of_Dz M (a u)), ← Matrix.ext_iff, Prod.forall]
    simp [hL, MarkedLineFrame.DerivationBasisEntry, dotProduct, Matrix.sum_apply, mul_comm]
  have d : ∀ u, M.In ρ u → L u (M.x none) = 0 ∧ ∃ Z, ∀ y, L u (M.f y) = Z * ρ (M.f y) - ρ (M.f y) * Z := fun u ⟨Z, z, h⟩ =>
    have k := (derivation_inner_iff_commute M f (a u) Z).2 h
    ⟨by rw [loop_none_eq_frame_map, k, ← loop_none_eq_frame_map, z.eq, sub_self], Z, k⟩
  have d1 : ∀ u (s : PS p σ), s ≠ 0 → M.In ρ (s • u) → IsInnerUpToScalar₂ (ρ.comp M.f) (L u ∘ M.f) := fun u s s0 h => let ⟨Z, z⟩ := (d _ h).2; ⟨s, Z, s0, by simpa using z⟩
  let V : WordCombination X → Fin M.k × n × n → PS p σ := fun w j => (cw (ev w) ρ (M.z (.inr j.1)) * ρ (M.z (.inr j.1))⁻¹) j.2.1 j.2.2
  have w0 : ∀ w c, cw (ev w) ρ (M.x c) = 0 := fun w c => Matrix.ext fun k l => funext fun I => (sz p X M).1 w c _ ((integralFamily_mem_evM rp f).1 k l I)
  have v : ∀ w, L (V w) = cw (ev w) ρ := fun w => (existsUnique_familyDerivation M f _).unique (a _) (Dz_of_De_of_x_some_eq_zero M ((rp.2 p X σ n ρ f).2.1 w) fun _ => w0 w _)
  have v1 : ∀ u (s : PS p σ) (e : WordCombination X →₀ PS p σ) y, L (s • u - Finsupp.linearCombination _ V e) y = s • L u y - e.sum fun w a => a • cw (ev w) ρ y := fun u s e y => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, v]
  have v2 : ∀ (S : Type) (U : S → _), Submodule.span (PS p σ) (Set.range (Sum.elim U (M.WordFrameCoordinate ρ i))) = .span _ (Set.range U) ⊔ (Finsupp.supported _ _ {w | HasOrderWithLeadingTerm w i 0}).map (Finsupp.linearCombination _ V) := fun S U => by
    rw [Set.Sum.elim_range, Submodule.span_union, ← Finsupp.span_image_eq_map_linearCombination, Set.image_eq_range]; rfl
  simp only [← hL]
  refine ⟨fun u => ⟨a u, b u, fun h => ⟨(c u).2 (Option.forall.2 ⟨(d u h).1, x_some_eq_zero_of_Dz M (a u)⟩), fun w => b u w ▸ (bm p X σ n ρ f M _ _ _ (a u).1).1 (d1 u 1 one_ne_zero (by rwa [one_smul]))⟩⟩,
    fun x w => (c (V w)).2 (v w ▸ w0 w) x, fun g => ?_, fun S U h sc r g => ⟨sc, r, fun E e z => ?_⟩⟩
  · have k : ∀ u, L u (M.x none) = 0 → IsInnerUpToScalar₂ (ρ.comp M.f) (L u ∘ M.f) → u ∈ submoduleSaturation (.span (PS p σ) (Set.range (M.Up ρ))) := fun u h ⟨s, Z, s0, z⟩ => by
      obtain ⟨t, t0, m⟩ := mem_submoduleSaturation_span M cy g.2.1 (u := s • u) ⟨Z, by
        rw [loop_none_eq_frame_map] at h ⊢; exact sub_eq_zero.1 ((z _).symm.trans (by simp [h])), (derivation_inner_iff_commute M f (a _) Z).1 (by simpa using z)⟩
      exact ⟨t * s, mul_ne_zero t0 s0, mul_smul t s u ▸ m⟩
    refine ⟨fun u h => ?_, fun u h => ?_⟩
    · have z := (c u).1 fun x => h (.inl x)
      exact k u (z _) ((g.2.2 _ (a u).1 z).1 fun w w' => (b u (w, w')).trans (h (.inr _)))
    have z := (c u).1 h
    obtain ⟨s, e, s0, m, j⟩ := (g.2.2 _ (a u).1 z).2
    obtain ⟨t, t0, o⟩ := k (s • u - Finsupp.linearCombination _ V e) (by rw [v1]; simp [z, w0]) (by simp only [← v1] at j; exact j)
    refine ⟨t * s, mul_ne_zero t0 s0, ?_⟩
    rw [v2, mul_smul, ← sub_add_cancel (s • u) (Finsupp.linearCombination _ V e), smul_add]
    exact Submodule.add_mem_sup o (Submodule.smul_mem _ _ ⟨e, m, rfl⟩)
  obtain ⟨u, rfl⟩ : ∃ u, L u = E := ⟨fun j => (E (M.z (.inr j.1)) * ρ (M.z (.inr j.1))⁻¹) j.2.1 j.2.2, (existsUnique_familyDerivation M f _).unique (a _) (Dz_of_De_of_x_some_eq_zero M e fun _ => z _)⟩
  have k : Submodule.span _ (Set.range U) ≤ innerSubmodule M ρ := Submodule.span_le.2 (Set.range_subset_iff.2 h)
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨s, s0, m⟩ := g.1 u (Sum.forall.2 ⟨(c u).2 z, fun w => (b u w).symm.trans (j _ _)⟩)
    exact d1 u s s0 (k m)
  obtain ⟨s, s0, m⟩ := g.2 u ((c u).2 z)
  obtain ⟨x, m, _, ⟨e, o, rfl⟩, j⟩ := Submodule.mem_sup.1 (v2 S U ▸ m)
  refine ⟨s, e, s0, o, ?_⟩
  simp only [← v1, ← j, add_sub_cancel_right]
  exact d1 x 1 one_ne_zero (by rw [one_smul]; exact k m)
end ProPGrothendieck.SurfaceGroupOuterActions.K
