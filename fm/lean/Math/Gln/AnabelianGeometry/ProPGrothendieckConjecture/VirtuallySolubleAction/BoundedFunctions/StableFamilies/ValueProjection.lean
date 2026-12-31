import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.PointData

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule LinearMap
open scoped Classical
theorem bilinear_mem_of_mem_span_range {K E F H I J : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] [AddCommGroup H] [Module K H] (B : E →ₗ[K] F →ₗ[K] H) {s : I → E} {t : J → F} {P : Submodule K H} (h : ∀ i j, B (s i) (t j) ∈ P) :
    ∀ v ∈ span K (Set.range s), ∀ c ∈ span K (Set.range t), B v c ∈ P := fun _ m _ n => ((map₂_span_span _ B _ _).le.trans (span_le.2 (by rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact h i j))) (apply_mem_map₂ B m n)
variable {p : ℕ} [Fact p.Prime] {W O Γ I J : Type} [Group W] [TopologicalSpace W] [Group O] [TopologicalSpace O]
def ProjectsOntoValues (x : J → O) (T : Submodule ℂ_[p] (O → ℂ_[p])) (P : Module.End ℂ_[p] (J → ℂ_[p])) : Prop := (∀ w, ∃ c ∈ T, P w = c ∘ x) ∧ ∀ c ∈ T, P (c ∘ x) = c ∘ x
structure PointCoordinates (p : ℕ) [Fact p.Prime] (W O I J : Type) where
  (z : I → W) (x : J → O) (L : (J → ℂ_[p]) →ₗ[ℂ_[p]] O → ℂ_[p]) (Q : (O → ℂ_[p]) →ₗ[ℂ_[p]] (O → ℂ_[p]) →ₗ[ℂ_[p]] O → ℂ_[p]) (μ : (J → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (κ : (O → ℂ_[p]) →ₗ[ℂ_[p]] (O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
  (P1 PA : Module.End ℂ_[p] (I → ℂ_[p])) (P' PC PB PD : Module.End ℂ_[p] (J → ℂ_[p]))
abbrev CoordinateBilinearMap₂ (p : ℕ) [Fact p.Prime] (I J : Type) : Type := (I → ℂ_[p]) →ₗ[ℂ_[p]] (J → ℂ_[p]) →ₗ[ℂ_[p]] J → ℂ_[p]
variable (Y : SplittingPointData p W O Γ) (X : PointCoordinates p W O I J) (σ : CoordinateBilinearMap₂ p I J) (ε : ℂ_[p])
def PointCoordinates.Φ (j : O → W) : CoordinateBilinearMap₂ p W O := (σ.compl₁₂ (funLeft _ _ X.z) (funLeft _ _ X.x)).compr₂ X.L + ε • X.Q ∘ₗ funLeft _ _ j
def PointCoordinates.ProjectedBilinearMap : CoordinateBilinearMap₂ p I J := σ - (σ.compl₁₂ X.PA X.PC).compr₂ (1 - X.PB) + (σ.compl₁₂ ((1 - X.P1) * X.PA) ((1 - X.P') * X.PC)).compr₂ (X.PD - X.PB)
def PointCoordinates.CoordinatesDeterminePrimitives : Prop := (∀ v ∈ ContinuousTwistedCocycles Y.ψ, ∀ c ∈ ContinuousTwistedCocycles Y.χ, (∀ b, IsCupProductPrimitive₂ Y.ψ Y.χ v c b → b = X.L (b ∘ X.x) + X.Q v c) ∧ ∀ w, (∃ b, IsCupProductPrimitive₂ Y.ψ Y.χ v c b ∧ b ∘ X.x = w) ↔ X.μ w = X.κ v c) ∧ (∀ v ∈ ContinuousTwistedCocycles Y.ω, v ∘ X.z = 0 → v = 0) ∧ (∀ c ∈ ContinuousTwistedCocycles Y.χ, c ∘ X.x = 0 → c = 0) ∧
  ProjectsOntoValues X.z (TwistedCoboundaries Y.ω) X.P1 ∧ ProjectsOntoValues X.z Y.A X.PA ∧ ProjectsOntoValues X.x Y.C' X.P' ∧ ProjectsOntoValues X.x Y.C X.PC ∧ ProjectsOntoValues X.x (TwistedCoboundaries (Y.ψ * Y.χ)) X.PB ∧ ProjectsOntoValues X.x Y.D X.PD
def PointCoordinates.Gd : Prop := ∃ S, Y.IsPrimitiveSection ε S ∧ ∀ v ∈ Y.A, ∀ c ∈ Y.C, S v c ∘ X.x = σ (v ∘ X.z) (c ∘ X.x)
def PointCoordinates.IsValueOfSplitting : Prop := ∃ S, Y.RespectsSubspacesAndBoundaries S ∧ ∀ v ∈ Y.A, ∀ c ∈ Y.C, S v c ∘ X.x = σ (v ∘ X.z) (c ∘ X.x)
theorem SplittingPointData.zj {v} (m : v ∈ Y.A) : ε • v ∘ Y.j ∈ ContinuousTwistedCocycles Y.ψ := have h := mem_continuousTwistedCocycles_iff₂.1 (Y.sA.2.1 m); smul_mem _ _ (mem_continuousTwistedCocycles_iff₂.2 ⟨h.1.comp Y.cj, fun a b => by simp [h.2, Y.e]⟩)
theorem SplittingPointData.pk {v c b} (h : IsCupProductPrimitive₂ Y.ψ Y.χ v c b) (g) : IsCupProductPrimitive₂ Y.ψ Y.χ (v ∘ Y.k g) (c ∘ Y.k g) (b ∘ Y.k g) := ⟨h.1.comp (Y.ck g), fun a b => by simp [h.2, Y.kψ]⟩
theorem SplittingPointData.ga {S} (h : Y.RespectsSubspacesAndBoundaries S) : Y.IsPrimitiveSection 0 S := fun v m c n => by
  simp only [zero_smul, add_zero, sub_zero]
  have t := fun g => h _ (Y.sA.2.2 _ ⟨g, rfl⟩ v m) _ (Y.sC.2.2 _ ⟨g, rfl⟩ c n)
  refine ⟨pr_zero_iff_mem_cocycles.2 (Y.sD.2.1 (h v m c n).1), (h _ (Y.sA.1 (sub_one_mem_coboundaries _)) c n).2 (.inr (sub_one_mem_coboundaries _)), (h v m _ (Y.sC.1 (sub_one_mem_coboundaries _))).2 (.inl (Y.s'.1 (sub_one_mem_coboundaries _))), fun g => ⟨sub_mem (t g).1 (Y.sD.2.2 _ ⟨g, rfl⟩ _ (h v m c n).1), ?_⟩⟩
  split_ifs with o
  exacts [sub_mem ((t g).2 (.inl (Y.s'.2.2 _ ⟨g, rfl⟩ c o))) ((Y.bk g ((h v m c n).2 (.inl o))).symm ▸ (h v m c n).2 (.inl o)), trivial]
variable {Y X σ ε} (h : X.CoordinatesDeterminePrimitives Y)
include h
theorem PointCoordinates.lx {b} (m : b ∈ ContinuousTwistedCocycles (Y.ψ * Y.χ)) : X.L (b ∘ X.x) = b := by simpa using ((h.1 0 (zero_mem _) 0 (zero_mem _)).1 b (pr_zero_iff_mem_cocycles.2 m)).symm
theorem PointCoordinates.mm {T P b} (t : ProjectsOntoValues X.x T P) (l : T ≤ ContinuousTwistedCocycles (Y.ψ * Y.χ)) (m : b ∈ ContinuousTwistedCocycles (Y.ψ * Y.χ)) : (1 - P) (b ∘ X.x) = 0 ↔ b ∈ T :=
  ⟨fun o => let ⟨c, n, e⟩ := t.1 (b ∘ X.x); by rwa [← PointCoordinates.lx h m, show b ∘ X.x = _ from (sub_eq_zero.1 o).trans e, PointCoordinates.lx h (l n)], fun o => sub_eq_zero.2 (t.2 b o).symm⟩
theorem PointCoordinates.ex (S : CoordinateBilinearMap₂ p W O) : ∃ σ : CoordinateBilinearMap₂ p I J, ∀ v ∈ Y.A, ∀ c ∈ Y.C, S v c ∘ X.x = σ (v ∘ X.z) (c ∘ X.x) := by
  obtain ⟨a, e⟩ := exists_leftInverse_on_submodule (funLeft ℂ_[p] ℂ_[p] X.z) (ContinuousTwistedCocycles Y.ω) h.2.1
  obtain ⟨b, f⟩ := exists_leftInverse_on_submodule (funLeft ℂ_[p] ℂ_[p] X.x) (ContinuousTwistedCocycles Y.χ) h.2.2.1
  exact ⟨(S.compl₁₂ a b).compr₂ (funLeft _ _ X.x), fun v m c n => congrArg₂ (S · · ∘ X.x) (e v (Y.sA.2.1 m)).symm (f c (Y.sC.2.1 n)).symm⟩
theorem PointCoordinates.p1 (σ) : X.IsValueOfSplitting Y (X.ProjectedBilinearMap σ) := by
  obtain ⟨-, -, -, q1, qA, q', qC, qB, qD⟩ := id h
  have k : ∀ v ∈ Y.A, ∀ c ∈ Y.C, ∃ d ∈ Y.D, (c ∈ Y.C' ∨ v ∈ TwistedCoboundaries Y.ω → d ∈ TwistedCoboundaries (Y.ψ * Y.χ)) ∧ X.ProjectedBilinearMap σ (v ∘ X.z) (c ∘ X.x) = d ∘ X.x := fun v m c n => by
    obtain ⟨b, b1, b2⟩ := qB.1 (σ (v ∘ X.z) (c ∘ X.x))
    by_cases o : c ∈ Y.C' ∨ v ∈ TwistedCoboundaries Y.ω
    · exact ⟨b, Y.sD.1 b1, fun _ => b1, o.elim (fun o => by simp [PointCoordinates.ProjectedBilinearMap, qA.2 v m, qC.2 c n, q'.2 c o, b2]) fun o => by simp [PointCoordinates.ProjectedBilinearMap, qA.2 v m, qC.2 c n, q1.2 v o, b2]⟩
    obtain ⟨d, d1, d2⟩ := qD.1 (σ ((1 - X.P1) (v ∘ X.z)) ((1 - X.P') (c ∘ X.x)))
    obtain ⟨e, e1, e2⟩ := qB.1 (σ ((1 - X.P1) (v ∘ X.z)) ((1 - X.P') (c ∘ X.x)))
    refine ⟨b + (d - e), add_mem (Y.sD.1 b1) (sub_mem d1 (Y.sD.1 e1)), (absurd · o), ?_⟩
    change σ _ _ - (σ (X.PA _) (X.PC _) - X.PB (σ (X.PA _) (X.PC _))) + (X.PD (σ ((1 - X.P1) (X.PA _)) ((1 - X.P') (X.PC _))) - X.PB (σ ((1 - X.P1) (X.PA _)) ((1 - X.P') (X.PC _)))) = _
    rw [qA.2 v m, qC.2 c n, d2, e2, b2, sub_sub_cancel]; rfl
  have t : ∀ v c, X.Φ (X.ProjectedBilinearMap σ) 0 Y.j v c = X.L (X.ProjectedBilinearMap σ (v ∘ X.z) (c ∘ X.x)) := fun v c => by rw [PointCoordinates.Φ, zero_smul, add_zero]; rfl
  refine ⟨X.Φ (X.ProjectedBilinearMap σ) 0 Y.j, fun v m c n => ?_, fun v m c n => ?_⟩ <;> obtain ⟨d, d1, d2, e⟩ := k v m c n <;> rw [t, e, PointCoordinates.lx h (Y.sD.2.1 d1)]
  exact ⟨d1, d2⟩
theorem PointCoordinates.p2 (g : X.IsValueOfSplitting Y σ) : X.ProjectedBilinearMap σ = σ := by
  obtain ⟨-, -, -, q1, qA, q', qC, qB, qD⟩ := h
  obtain ⟨S, s, e⟩ := g
  refine LinearMap.ext₂ fun u w => ?_
  obtain ⟨v, m, e1⟩ := qA.1 u
  obtain ⟨c, n, e2⟩ := qC.1 w
  obtain ⟨v', m', e3⟩ := q1.1 (v ∘ X.z)
  obtain ⟨c', n', e4⟩ := q'.1 (c ∘ X.x)
  have a := Y.sA.1 m'
  have b := Y.le n'
  simp only [PointCoordinates.ProjectedBilinearMap, LinearMap.add_apply, LinearMap.sub_apply, compr₂_apply, compl₁₂_apply, Module.End.mul_apply, Module.End.one_apply, e1, e2, e3, e4, map_sub, ← e v m c n, ← e v m c' b, ← e v' a c n, ← e v' a c' b,
    qD.2 _ (s v m c n).1, qD.2 _ (s v m c' b).1, qD.2 _ (s v' a c n).1, qD.2 _ (s v' a c' b).1, qB.2 _ ((s v m c' b).2 (.inl n')), qB.2 _ ((s v' a c n).2 (.inr m')), qB.2 _ ((s v' a c' b).2 (.inl n'))]
  abel
theorem PointCoordinates.p3 (g : X.Gd Y σ ε) : X.Gd Y (σ - X.ProjectedBilinearMap σ) ε ∧ X.ProjectedBilinearMap (σ - X.ProjectedBilinearMap σ) = 0 := by
  obtain ⟨S, s, e⟩ := g
  obtain ⟨S', s', e'⟩ := PointCoordinates.p1 h σ
  refine ⟨⟨S - S', fun v m c n => ?_, fun v m c n => congrArg₂ (· - ·) (e v m c n) (e' v m c n)⟩, ((show ∀ τ, X.ProjectedBilinearMap (σ - τ) = X.ProjectedBilinearMap σ - X.ProjectedBilinearMap τ from fun τ =>
    LinearMap.ext₂ fun u w => by simp only [PointCoordinates.ProjectedBilinearMap, LinearMap.add_apply, LinearMap.sub_apply, compr₂_apply, compl₁₂_apply]; simp only [map_sub]; abel) _).trans (by rw [PointCoordinates.p2 h (PointCoordinates.p1 h σ), sub_self])⟩
  obtain ⟨a1, a2, a3, a4⟩ := s v m c n
  obtain ⟨b1, b2, b3, b4⟩ := Y.ga s' v m c n
  rw [zero_smul] at b1 b2 b3
  exact ⟨sub_zero (ε • v ∘ Y.j) ▸ pr_sub₂ a1 b1, Set.mem_of_eq_of_mem (by rw [add_zero]; exact sub_add_eq_add_sub _ _ _) (sub_mem a2 b2), Set.mem_of_eq_of_mem (by rw [sub_zero]; exact sub_right_comm _ _ _) (sub_mem a3 b3),
    fun g => Set.mem_of_eq_of_mem (sub_sub_sub_comm _ _ _ _) (sub_mem (a4 g) (b4 g))⟩
theorem PointCoordinates.su : ((∃ S, Y.IsPrimitiveSection 1 S) ↔ ∃ σ, X.Gd Y σ 1 ∧ X.ProjectedBilinearMap σ = 0) ∧ ((∀ S, Y.IsPrimitiveSection 0 S → Y.RespectsSubspacesAndBoundaries S) ↔ ∀ σ, X.Gd Y σ 0 ∧ X.ProjectedBilinearMap σ = 0 → σ = 0) := by
  refine ⟨⟨fun ⟨S, s⟩ => let ⟨σ, e⟩ := PointCoordinates.ex h S; ⟨_, PointCoordinates.p3 h ⟨S, s, e⟩⟩, fun ⟨_, ⟨S, s, _⟩, _⟩ => ⟨S, s⟩⟩, fun u σ ⟨⟨S, s, e⟩, z⟩ => (PointCoordinates.p2 h ⟨S, u S s, e⟩).symm.trans z, fun u S s v m c n => ?_⟩
  obtain ⟨σ, e⟩ := PointCoordinates.ex h S
  obtain ⟨S', s', e'⟩ := PointCoordinates.p1 h σ
  rw [← PointCoordinates.lx h (Y.s0 s m n).1, e v m c n, sub_eq_zero.1 (u _ (PointCoordinates.p3 h ⟨S, s, e⟩)), ← e' v m c n, PointCoordinates.lx h (Y.sD.2.1 (s' v m c n).1)]
  exact s' v m c n
theorem PointCoordinates.gd (cχ : Continuous Y.χ) {T T' T'' : Type} {s : T → W → ℂ_[p]} {t' : T' → O → ℂ_[p]} {t : T'' → O → ℂ_[p]} (hs : Y.A = span _ (Set.range s)) (ht' : Y.C' = span _ (Set.range t')) (ht : Y.C = span _ (Set.range t)) :
    X.Gd Y σ ε ↔ (∀ a b, X.μ (σ (s a ∘ X.z) (t b ∘ X.x)) - ε * X.κ (s a ∘ Y.j) (t b) = 0) ∧ (∀ b, (1 - X.PB) ((X.Φ σ ε Y.j (⇑Y.ω - 1) (t b) + ε • t b) ∘ X.x) = 0) ∧ (∀ a, (1 - X.PB) ((X.Φ σ ε Y.j (s a) (⇑Y.χ - 1) - ε • (s a ∘ Y.j * ⇑Y.χ)) ∘ X.x) = 0) ∧
      (∀ g a b, (1 - X.PD) ((X.Φ σ ε Y.j (s a ∘ Y.a g) (t b ∘ Y.k g) - X.Φ σ ε Y.j (s a) (t b) ∘ Y.k g) ∘ X.x) = 0) ∧ ∀ g a b, (1 - X.PB) ((X.Φ σ ε Y.j (s a ∘ Y.a g) (t' b ∘ Y.k g) - X.Φ σ ε Y.j (s a) (t' b) ∘ Y.k g) ∘ X.x) = 0 := by
  obtain ⟨k, -, -, -, -, -, -, qB, qD⟩ := id h
  have ms := fun a => hs.ge (subset_span ⟨a, rfl⟩)
  have mt := fun a => ht.ge (subset_span ⟨a, rfl⟩)
  have mt' := fun a => ht'.ge (subset_span ⟨a, rfl⟩)
  have b1 := Y.sA.1 (sub_one_mem_coboundaries _)
  have b2 := Y.sC.1 (sub_one_mem_coboundaries _)
  have f : ∀ v ∈ Y.A, ∀ c ∈ Y.C, ∀ b, IsCupProductPrimitive₂ Y.ψ Y.χ (ε • v ∘ Y.j) c b → b ∘ X.x = σ (v ∘ X.z) (c ∘ X.x) → X.Φ σ ε Y.j v c = b := fun v m c n b q e => by
    rw [(k _ (Y.zj ε m) c (Y.sC.2.1 n)).1 b q, e, map_smul]; rfl
  have sa := fun g => Y.sA.2.2 _ ⟨g, rfl⟩
  have sc := fun g => Y.sC.2.2 _ ⟨g, rfl⟩
  refine ⟨fun ⟨S, q, e⟩ => ?_, fun ⟨e1, e2, e3, e4, e5⟩ => ?_⟩
  · replace f := fun v m c n => f v m c n _ (q v m c n).1 (e v m c n)
    refine ⟨fun a b => sub_eq_zero.2 ((((k _ (Y.zj ε (ms a)) _ (Y.sC.2.1 (mt b))).2 _).1 ⟨_, (q _ (ms a) _ (mt b)).1, e _ (ms a) _ (mt b)⟩).trans (by rw [map_smul]; rfl)), fun b => ?_, fun a => ?_, fun g a b => ?_, fun g a b => ?_⟩
    · rw [f _ b1 _ (mt b)]; exact sub_eq_zero.2 (qB.2 _ (q _ b1 _ (mt b)).2.1).symm
    · rw [f _ (ms a) _ b2]; exact sub_eq_zero.2 (qB.2 _ (q _ (ms a) _ b2).2.2.1).symm
    · rw [f _ (ms a) _ (mt b), f _ (sa g _ (ms a)) _ (sc g _ (mt b))]; exact sub_eq_zero.2 (qD.2 _ ((q _ (ms a) _ (mt b)).2.2.2 g).1).symm
    · rw [f _ (ms a) _ (Y.le (mt' b)), f _ (sa g _ (ms a)) _ (sc g _ (Y.le (mt' b)))]; exact sub_eq_zero.2 (qB.2 _ (by simpa [mt' b] using ((q _ (ms a) _ (Y.le (mt' b))).2.2.2 g).2)).symm
  have q : ∀ v ∈ Y.A, ∀ c ∈ Y.C, IsCupProductPrimitive₂ Y.ψ Y.χ (ε • v ∘ Y.j) c (X.Φ σ ε Y.j v c) ∧ X.Φ σ ε Y.j v c ∘ X.x = σ (v ∘ X.z) (c ∘ X.x) := fun v m c n => by
    obtain ⟨b, u, w⟩ := ((k _ (Y.zj ε m) c (Y.sC.2.1 n)).2 (σ (v ∘ X.z) (c ∘ X.x))).2 ((sub_eq_zero.1 (bilinear_mem_of_mem_span_range (P := ⊥) ((σ.compl₁₂ (funLeft _ _ X.z) (funLeft _ _ X.x)).compr₂ X.μ - ε • X.κ ∘ₗ funLeft _ _ Y.j) e1 v (hs.le m) c (ht.le n))).trans (by rw [map_smul]; rfl))
    exact f v m c n b u w ▸ ⟨u, w⟩
  generalize X.Φ σ ε Y.j = S at *
  have lB := Y.sD.1.trans Y.sD.2.1
  have z : ∀ g, ∀ v ∈ Y.A, ∀ c ∈ Y.C, S (v ∘ Y.a g) (c ∘ Y.k g) - S v c ∘ Y.k g ∈ ContinuousTwistedCocycles (Y.ψ * Y.χ) := fun g v m c n => (pr_zero_iff_mem_cocycles (c := c ∘ Y.k g)).1 (by
    have := pr_sub₂ (q _ (sa g v m) _ (sc g c n)).1 (Y.pk (q v m c n).1 g)
    exact (congrArg (IsCupProductPrimitive₂ Y.ψ Y.χ · _ _) (sub_eq_zero.2 (congrArg (ε • ·) (Y.aj v g)))).mp this)
  refine ⟨S, fun v m c n => ⟨(q v m c n).1, (span_le (p := (TwistedCoboundaries (Y.ψ * Y.χ)).comap (S (⇑Y.ω - 1) + ε • (1 : Module.End ℂ_[p] _))) |>.2 ?_ (ht.le n) :), (span_le (p := (TwistedCoboundaries (Y.ψ * Y.χ)).comap (S.flip (⇑Y.χ - 1) - ε • mulRight ℂ_[p] ⇑Y.χ ∘ₗ funLeft ℂ_[p] ℂ_[p] Y.j)) |>.2 ?_ (hs.le m) :), fun g => ?_⟩, fun v m c n => (q v m c n).2⟩
  · rintro _ ⟨b, rfl⟩
    have u := (q _ b1 _ (mt b)).1
    have w := mem_continuousTwistedCocycles_iff₂.1 (Y.sC.2.1 (mt b))
    exact (PointCoordinates.mm h qB lB (mem_continuousTwistedCocycles_iff₂.2 ⟨u.1.add (w.1.const_smul ε), fun x y => by simp [u.2, w.2, Y.e, -map_sub]; ring⟩)).1 (e2 b)
  · rintro _ ⟨a, rfl⟩
    have u := (q _ (ms a) _ b2).1
    have w := mem_continuousTwistedCocycles_iff₂.1 (Y.sA.2.1 (ms a))
    exact (PointCoordinates.mm h qB lB (mem_continuousTwistedCocycles_iff₂.2 ⟨u.1.sub (((w.1.comp Y.cj).mul cχ).const_smul ε), fun x y => by simp [u.2, w.2, Y.e, -map_sub]; ring⟩)).1 (e3 a)
  let B := S.compl₁₂ (funLeft _ _ (Y.a g)) (funLeft _ _ (Y.k g)) - S.compr₂ (funLeft _ _ (Y.k g))
  refine ⟨bilinear_mem_of_mem_span_range B (fun a b => (PointCoordinates.mm h qD Y.sD.2.1 (z g _ (ms a) _ (mt b))).1 (e4 g a b)) v (hs.le m) c (ht.le n), ?_⟩
  split_ifs with o
  exacts [bilinear_mem_of_mem_span_range B (fun a b => (PointCoordinates.mm h qB lB (z g _ (ms a) _ (Y.le (mt' b)))).1 (e5 g a b)) v (hs.le m) c (ht'.le o), trivial]
end ProPGrothendieck.VirtuallySolubleAction
