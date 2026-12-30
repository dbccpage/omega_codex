import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule LinearMap
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {W O Γ : Type} [Group W] [TopologicalSpace W] [Group O] [TopologicalSpace O]
theorem sub_one_mem_coboundaries (ψ : Pt p O) : ⇑ψ - 1 ∈ TwistedCoboundaries ψ := subset_span rfl
theorem pr_zero_iff_mem_cocycles {ψ χ : Pt p O} {c b} : IsCupProductPrimitive₂ ψ χ 0 c b ↔ b ∈ ContinuousTwistedCocycles (ψ * χ) := by simp [mem_continuousTwistedCocycles_iff₂, IsCupProductPrimitive₂]
theorem pr_sub₂ {ψ χ : Pt p O} {v v' c b b'} (h : IsCupProductPrimitive₂ ψ χ v c b) (h' : IsCupProductPrimitive₂ ψ χ v' c b') : IsCupProductPrimitive₂ ψ χ (v - v') c (b - b') := ⟨h.1.sub h'.1, fun x y => by simp only [Pi.sub_apply, h.2, h'.2]; ring⟩
theorem exists_linearMap_sub_one_eq_one {ψ : Pt p O} (h : ψ ≠ 1) : ∃ l : (O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], l (⇑ψ - 1) = 1 := Module.Projective.exists_dual_eq_one _ fun o => h (DFunLike.ext' (sub_eq_zero.1 o))
theorem exists_leftInverse_on_submodule {E F : Type} [AddCommGroup E] [Module ℂ_[p] E] [AddCommGroup F] [Module ℂ_[p] F] (f : E →ₗ[ℂ_[p]] F) (T : Submodule ℂ_[p] E) (h : ∀ v ∈ T, f v = 0 → v = 0) : ∃ r : F →ₗ[ℂ_[p]] E, ∀ v ∈ T, r (f v) = v :=
  let ⟨r, e⟩ := (f ∘ₗ T.subtype).exists_leftInverse_of_injective (ker_eq_bot'.2 fun v o => Subtype.ext (h _ v.2 o)); ⟨T.subtype ∘ₗ r, fun v m => congrArg Subtype.val (LinearMap.congr_fun e ⟨v, m⟩)⟩
structure SplittingPointData (p : ℕ) [Fact p.Prime] (W O Γ : Type) [Group W] [TopologicalSpace W] [Group O] [TopologicalSpace O] where
  (j : O →* W) (a : Γ → W →* W) (k : Γ → O →* O) (ω : Pt p W) (ψ χ : Pt p O) (A : Submodule ℂ_[p] (W → ℂ_[p])) (C' C D : Submodule ℂ_[p] (O → ℂ_[p]))
  (cj : Continuous j) (ck : ∀ g, Continuous (k g)) (ja : ∀ g, a g ∘ j = j ∘ k g) (e : ψ = ω.comp j) (kψ : ∀ g y, ψ (k g y) = ψ y ∧ χ (k g y) = χ y) (n1 : ω ≠ 1) (n2 : χ ≠ 1)
  (sA : IsStableCocycleSubmodule (Set.range (a ·)) ω A) (s' : IsStableCocycleSubmodule (Set.range (k ·)) χ C') (sC : IsStableCocycleSubmodule (Set.range (k ·)) χ C) (sD : IsStableCocycleSubmodule (Set.range (k ·)) (ψ * χ) D) (le : C' ≤ C)
  (inj : ∀ v ∈ ContinuousTwistedCocycles ω, v ∘ j = 0 → v ∈ TwistedCoboundaries ω) (fx : ψ = 1 → ∀ g, ∀ v ∈ ContinuousTwistedCocycles ω, v ∘ a g = v)
namespace SplittingPointData
variable (Y : SplittingPointData p W O Γ) (ε : ℂ_[p]) (S : (W → ℂ_[p]) →ₗ[ℂ_[p]] (O → ℂ_[p]) →ₗ[ℂ_[p]] O → ℂ_[p])
def IsPrimitiveSection : Prop := ∀ v ∈ Y.A, ∀ c ∈ Y.C, IsCupProductPrimitive₂ Y.ψ Y.χ (ε • v ∘ Y.j) c (S v c) ∧ S (⇑Y.ω - 1) c + ε • c ∈ TwistedCoboundaries (Y.ψ * Y.χ) ∧ S v (⇑Y.χ - 1) - ε • (v ∘ Y.j * Y.χ) ∈ TwistedCoboundaries (Y.ψ * Y.χ) ∧
  ∀ g, S (v ∘ Y.a g) (c ∘ Y.k g) - S v c ∘ Y.k g ∈ Y.D ⊓ if c ∈ Y.C' then TwistedCoboundaries (Y.ψ * Y.χ) else ⊤
def RespectsSubspacesAndBoundaries : Prop := ∀ v ∈ Y.A, ∀ c ∈ Y.C, S v c ∈ Y.D ∧ (c ∈ Y.C' ∨ v ∈ TwistedCoboundaries Y.ω → S v c ∈ TwistedCoboundaries (Y.ψ * Y.χ))
theorem bk (g) {b} (m : b ∈ TwistedCoboundaries (Y.ψ * Y.χ)) : b ∘ Y.k g = b := by
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 m
  exact funext fun y => by simp [Y.kψ]
theorem bE (c) : TwistedCoboundaries (Y.ψ * Y.χ) ≤ Y.D ⊓ if c ∈ Y.C' then TwistedCoboundaries (Y.ψ * Y.χ) else ⊤ := le_inf Y.sD.1 (by split_ifs; exacts [le_rfl, le_top])
theorem aj (v : W → ℂ_[p]) (g) : (v ∘ Y.a g) ∘ Y.j = (v ∘ Y.j) ∘ Y.k g := congrArg (v ∘ ·) (Y.ja g)
theorem bj : (⇑Y.ω - 1) ∘ Y.j = ⇑Y.ψ - 1 := Y.e ▸ rfl
theorem rl : ∃ (r : (O → ℂ_[p]) →ₗ[ℂ_[p]] W → ℂ_[p]) (l : (W → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]), (Y.ψ ≠ 1 → l = 0) ∧ (Y.ψ = 1 → l (⇑Y.ω - 1) = 1) ∧ ∀ v ∈ Y.A, r (v ∘ Y.j) = v - l v • (⇑Y.ω - 1) ∧ r (v ∘ Y.j) ∈ Y.A ∧ r (v ∘ Y.j) ∘ Y.j = v ∘ Y.j ∧
    ∀ g, l (v ∘ Y.a g) = l v ∧ r ((v ∘ Y.j) ∘ Y.k g) = r (v ∘ Y.j) ∘ Y.a g := by
  have b := Y.sA.1 (sub_one_mem_coboundaries _)
  by_cases h : Y.ψ = 1
  · obtain ⟨l, e⟩ := exists_linearMap_sub_one_eq_one Y.n1
    obtain ⟨r, q⟩ := exists_leftInverse_on_submodule (funLeft _ _ Y.j) (Y.A ⊓ ker l) fun v m o => by
      obtain ⟨t, rfl⟩ := mem_span_singleton.1 (Y.inj v (Y.sA.2.1 m.1) o)
      rw [show t = 0 from (mul_one t).symm.trans ((congrArg (t * ·) e.symm).trans ((l.map_smul t _).symm.trans m.2)), zero_smul]
    refine ⟨r, l, (absurd h ·), fun _ => e, fun v m => ?_⟩
    have z : (v - l v • (⇑Y.ω - 1)) ∘ Y.j = v ∘ Y.j := funext fun y => by simp [show Y.ω (Y.j y) = 1 from DFunLike.congr_fun (Y.e.symm.trans h) y]
    have m' := sub_mem m (smul_mem _ (l v) b)
    have t : r (v ∘ Y.j) = _ := (congrArg r z.symm).trans (q _ ⟨m', show l (_ - _) = 0 by rw [map_sub, map_smul, e]; simp⟩)
    exact ⟨t, t ▸ m', t ▸ z, fun g => by rw [← aj, Y.fx h g v (Y.sA.2.1 m), Y.fx h g _ (Y.sA.2.1 (t ▸ m'))]; exact ⟨rfl, rfl⟩⟩
  obtain ⟨r, q⟩ := exists_leftInverse_on_submodule (funLeft _ _ Y.j) Y.A fun v m o => by
    obtain ⟨t, rfl⟩ := mem_span_singleton.1 (Y.inj v (Y.sA.2.1 m) o)
    rw [(smul_eq_zero.1 (show t • (⇑Y.ψ - 1) = 0 from Y.bj ▸ o)).resolve_right fun o => h (DFunLike.ext' (sub_eq_zero.1 o)), zero_smul]
  replace q : ∀ v ∈ Y.A, r (v ∘ Y.j) = v := q
  exact ⟨r, 0, fun _ => rfl, (absurd · h), fun v m => by rw [q v m]; exact ⟨by simp, m, rfl, fun g => ⟨rfl, by rw [← aj, q _ (Y.sA.2.2 _ ⟨g, rfl⟩ v m)]⟩⟩⟩
theorem sq : HasInvariantPrimitives (Set.range (Y.k ·)) Y.ψ Y.χ (Y.A.map (funLeft _ _ Y.j)) Y.C' Y.C Y.D ↔ ∃ S, Y.IsPrimitiveSection 1 S := by
  obtain ⟨r, l, l0, l1, h⟩ := Y.rl
  have b := Y.sA.1 (sub_one_mem_coboundaries _)
  refine ⟨fun ⟨S, s⟩ => ⟨S ∘ₗ funLeft _ _ Y.j - l.smulRight .id, fun v m c n => ?_⟩, fun ⟨S, s⟩ => ⟨S ∘ₗ r, ?_⟩⟩
  · have z : ∀ v, ∀ T : Fa p O, ∀ c ∈ T Y.χ, l v • c ∈ T (Y.ψ * Y.χ) := fun v T c n => (em (Y.ψ = 1)).elim (fun e => by rw [e, one_mul]; exact smul_mem _ _ n) fun e => by rw [l0 e, LinearMap.zero_apply, zero_smul]; exact zero_mem _
    obtain ⟨s1, -, -, s4⟩ := s _ ⟨v, m, rfl⟩ c n
    refine ⟨by rw [one_smul, ← sub_zero (v ∘ Y.j)]; exact pr_sub₂ s1 (pr_zero_iff_mem_cocycles.2 (z v (fun ψ => ContinuousTwistedCocycles ψ) c (Y.sC.2.1 n))), ?_, ?_, fun g => ?_⟩
    · change S ((⇑Y.ω - 1) ∘ Y.j) c - l _ • c + _ ∈ _
      rw [bj, one_smul]
      by_cases e : Y.ψ = 1
      · rw [l1 e, show ⇑Y.ψ - 1 = 0 from e ▸ sub_self _]; simp
      simpa [l0 e] using (s _ ⟨_, b, Y.bj⟩ c n).2.1 rfl e
    · rw [one_smul]
      exact Set.mem_of_eq_of_mem (sub_right_comm _ _ _) (sub_mem ((s _ ⟨v, m, rfl⟩ _ (Y.sC.1 (sub_one_mem_coboundaries _))).2.2.1 rfl) (z v (fun ψ => TwistedCoboundaries ψ) _ (sub_one_mem_coboundaries _)))
    refine Set.mem_of_eq_of_mem ?_ (s4 _ ⟨g, rfl⟩)
    change S ((v ∘ Y.a g) ∘ Y.j) _ - l _ • _ - (_ - l v • _) = _
    rw [aj, ((h v m).2.2.2 g).1]; exact sub_sub_sub_cancel_right _ _ _
  rintro _ ⟨v, m, rfl⟩ c n
  obtain ⟨h1, h2, h3, h4⟩ := h v m
  obtain ⟨s1, s2, s3, s4⟩ := s _ h2 c n
  rw [one_smul] at s1 s2 s3
  rw [h3] at s1 s3
  refine ⟨s1, fun e o => ?_, fun e => e ▸ s3, by rintro _ ⟨g, rfl⟩; exact Set.mem_of_eq_of_mem (congrArg (S · _ - _) (h4 g).2) (s4 g)⟩
  rwa [e, comp_apply, ← bj, (h _ b).1, l0 o, LinearMap.zero_apply, zero_smul, sub_zero]
theorem s0 {S} (s : Y.IsPrimitiveSection 0 S) {v c} (m : v ∈ Y.A) (n : c ∈ Y.C) : S v c ∈ ContinuousTwistedCocycles (Y.ψ * Y.χ) ∧ (v ∈ TwistedCoboundaries Y.ω ∨ c ∈ TwistedCoboundaries Y.χ → S v c ∈ TwistedCoboundaries (Y.ψ * Y.χ)) := by
  obtain ⟨s1, s2, s3, -⟩ := s v m c n
  rw [zero_smul] at s1 s2 s3
  refine ⟨pr_zero_iff_mem_cocycles.1 s1, fun o => o.elim (fun o => ?_) fun o => ?_⟩ <;> obtain ⟨t, rfl⟩ := mem_span_singleton.1 o <;> rw [map_smul]
  exacts [smul_mem _ t (Set.mem_of_eq_of_mem (add_zero _).symm s2), smul_mem _ t (Set.mem_of_eq_of_mem (sub_zero _).symm s3)]
theorem uq : HasUniqueSplitting (Set.range (Y.k ·)) Y.ψ Y.χ (Y.A.map (funLeft _ _ Y.j)) Y.C' Y.C Y.D ↔ ∀ S, Y.IsPrimitiveSection 0 S → Y.RespectsSubspacesAndBoundaries S := by
  obtain ⟨r, l, -, -, h⟩ := Y.rl
  have b := Y.sA.1 (sub_one_mem_coboundaries _)
  have b' := Y.sC.1 (sub_one_mem_coboundaries _)
  refine ⟨fun u S s => ?_, fun u S E e s => ?_⟩
  · obtain ⟨l1, e1⟩ := exists_linearMap_sub_one_eq_one Y.n1
    obtain ⟨l2, e2⟩ := exists_linearMap_sub_one_eq_one Y.n2
    let S' := S.compl₁₂ ((.id - l1.smulRight (⇑Y.ω - 1)) ∘ₗ r) (.id - l2.smulRight (⇑Y.χ - 1))
    have f : ∀ v ∈ Y.A, ∀ c, S' (v ∘ Y.j) c = S (v - l1 v • (⇑Y.ω - 1)) (c - l2 c • (⇑Y.χ - 1)) := fun v m c => congrArg (S · _) (by
      change r _ - l1 (r _) • _ = _
      rw [(h v m).1, map_sub, map_smul, e1, smul_eq_mul, mul_one, sub_smul]; abel)
    have k : ∀ v ∈ Y.A, ∀ c ∈ Y.C, S' (v ∘ Y.j) c - S v c ∈ TwistedCoboundaries (Y.ψ * Y.χ) := fun v m c n => by
      rw [f v m, map_sub S v, LinearMap.sub_apply, map_sub (S v) c, sub_right_comm, sub_sub_cancel_left]
      exact sub_mem (neg_mem ((Y.s0 s m (smul_mem _ _ b')).2 (.inr (smul_mem _ _ (sub_one_mem_coboundaries _))))) ((Y.s0 s (smul_mem _ _ b) (sub_mem n (smul_mem _ _ b'))).2 (.inl (smul_mem _ _ (sub_one_mem_coboundaries _))))
    have := u S' _ (fun _ => rfl) (by
      rintro _ ⟨v, m, rfl⟩ c n
      refine ⟨(f v m c).symm ▸ (Y.s0 s (sub_mem m (smul_mem _ _ b)) (sub_mem n (smul_mem _ _ b'))).1, fun o => (f v m c).trans (o.elim (fun o => ?_) fun o => ?_), ?_⟩
      · obtain ⟨t, q⟩ := mem_span_singleton.1 o
        obtain ⟨t', q'⟩ := mem_span_singleton.1 ((sub_mem_iff_left _ (smul_mem _ t (sub_one_mem_coboundaries _))).1 (Y.inj _ (Y.sA.2.1 (sub_mem m (smul_mem _ t b))) (sub_eq_zero.2 (q.symm.trans (congrArg (t • ·) Y.bj.symm)))))
        obtain rfl : t' • (⇑Y.ω - 1) = v := q'
        rw [map_smul l1, e1, smul_eq_mul, mul_one, sub_self, map_zero, LinearMap.zero_apply]
      · obtain ⟨t, q⟩ := mem_span_singleton.1 o
        obtain rfl : t • (⇑Y.χ - 1) = c := q
        rw [map_smul l2, e2, smul_eq_mul, mul_one, sub_self, map_zero]
      rintro _ ⟨g, rfl⟩
      have t := add_mem (Y.bE c (sub_mem (k _ (Y.sA.2.2 _ ⟨g, rfl⟩ v m) _ (Y.sC.2.2 _ ⟨g, rfl⟩ c n)) ((Y.bk g (k v m c n)).symm ▸ k v m c n))) ((s v m c n).2.2.2 g)
      rw [aj] at t
      exact Set.mem_of_eq_of_mem (funext fun y => by simp [funLeft]; ring) t)
    intro v m c n
    have t := (sub_mem_iff_right _ (this _ ⟨v, m, rfl⟩ c n)).1 (Y.bE c (k v m c n))
    exact ⟨t.1, fun o => o.elim (fun o => by simpa [o] using t.2) fun o => (Y.s0 s m n).2 (.inl o)⟩
  rintro _ ⟨v, m, rfl⟩ c n
  have t := u (S ∘ₗ funLeft _ _ Y.j) (fun v m c n => ?_) v m c n
  · rw [e]; exact ⟨t.1, by split_ifs with o; exacts [t.2 (.inl o), trivial]⟩
  obtain ⟨s1, -, s3⟩ := s _ ⟨v, m, rfl⟩ c n
  simp only [zero_smul, add_zero, sub_zero]
  exact ⟨pr_zero_iff_mem_cocycles.2 s1, Set.mem_of_eq_of_mem ((s _ ⟨_, b, rfl⟩ c n).2.1 (.inl (Set.mem_of_eq_of_mem Y.bj (sub_one_mem_coboundaries _)))) (zero_mem _), Set.mem_of_eq_of_mem ((s _ ⟨v, m, rfl⟩ _ b').2.1 (.inr (sub_one_mem_coboundaries _))) (zero_mem _),
    fun g => e c ▸ Set.mem_of_eq_of_mem (congrArg (S · _ - _) (Y.aj v g)) (s3 _ ⟨g, rfl⟩)⟩
end SplittingPointData
end ProPGrothendieck.VirtuallySolubleAction
