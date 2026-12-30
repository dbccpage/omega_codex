import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
section
variable {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] {ψ : V →* R}
theorem gi_uniq {k : V → V} {A B : End R (TwistedFirstCohomology ψ)} (a : IsActionOnCohomology ψ k A) (b : IsActionOnCohomology ψ k B) : A = B := by
  refine LinearMap.ext ((Submodule.Quotient.mk_surjective _).forall.2 fun c => ?_)
  obtain ⟨d, e, f⟩ := a c
  obtain ⟨d', e', f'⟩ := b c
  rw [f, f', Subtype.ext (e.trans e'.symm)]
theorem gi_one : IsActionOnCohomology ψ id 1 := fun c => ⟨c, rfl, rfl⟩
theorem gi_mul {k k' : V → V} {A B : End R (TwistedFirstCohomology ψ)} (a : IsActionOnCohomology ψ k A) (b : IsActionOnCohomology ψ k' B) : IsActionOnCohomology ψ (k ∘ k') (B * A) := fun c => by
  obtain ⟨d, e, f⟩ := a c
  obtain ⟨d', e', f'⟩ := b d
  exact ⟨d', by rw [e', e]; rfl, by rw [End.mul_apply, f, f']⟩
theorem twistedCoboundaries_le_cocycles [IsTopologicalRing R] (h : Continuous ψ) : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := by
  refine Submodule.span_mono ?_
  rintro _ rfl
  exact ⟨h.sub continuous_const, fun u v => by simp only [map_mul]; ring⟩
theorem gi_sub {T : Set (V → V)} (hB : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ) (hT : ∀ k ∈ T, ∃ A, IsActionOnCohomology ψ k A) :
    (∀ W, TwistedCoboundaries ψ ≤ W → W ≤ ContinuousTwistedCocycles ψ → (∀ k ∈ T, ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ) ↔
      ∀ W : Submodule R (TwistedFirstCohomology ψ), (∀ A ∈ {A | ∃ k ∈ T, IsActionOnCohomology ψ k A}, ∀ v ∈ W, A v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  have z : ∀ c : ContinuousTwistedCocycles ψ, (Submodule.Quotient.mk c : TwistedFirstCohomology ψ) = 0 ↔ c.1 ∈ TwistedCoboundaries ψ := fun c => Submodule.Quotient.mk_eq_zero _
  constructor
  · intro h W hW
    rcases h ((W.comap (Submodule.mkQ _)).map (ContinuousTwistedCocycles ψ).subtype) (fun b hb => ⟨⟨b, hB hb⟩, show Submodule.Quotient.mk _ ∈ W from ((z ⟨b, hB hb⟩).2 hb).symm ▸ W.zero_mem, rfl⟩)
      (Submodule.map_subtype_le _ _) (by
        rintro k hk _ ⟨c, hc, rfl⟩
        obtain ⟨A, a⟩ := hT k hk
        obtain ⟨d, e, f⟩ := a c
        exact ⟨d, show Submodule.Quotient.mk _ ∈ W from f ▸ hW A ⟨k, hk, a⟩ _ hc, e⟩) with e | e
    · exact .inl (eq_bot_iff.2 ((Submodule.Quotient.mk_surjective _).forall.2 fun c hc => (z c).2 (e.le ⟨c, hc, rfl⟩)))
    · refine .inr (eq_top_iff.2 ((Submodule.Quotient.mk_surjective _).forall.2 fun c _ => ?_))
      obtain ⟨d, hd, f⟩ := e.ge c.2
      exact Subtype.ext f ▸ hd
  · intro h W h1 h2 hW
    rcases h ((W.comap (ContinuousTwistedCocycles ψ).subtype).map (Submodule.mkQ _)) (by
        rintro A ⟨k, hk, a⟩ _ ⟨c, hc, rfl⟩
        obtain ⟨d, e, f⟩ := a c
        exact ⟨d, show d.1 ∈ W from e ▸ hW k hk _ hc, f.symm⟩) with e | e
    · exact .inl (le_antisymm (fun w hw => (z ⟨w, h2 hw⟩).1 (e.le ⟨_, hw, rfl⟩)) h1)
    · refine .inr (le_antisymm h2 fun c hc => ?_)
      obtain ⟨d, hd, f⟩ := e.ge (Submodule.mem_top (x := Submodule.Quotient.mk ⟨c, hc⟩))
      have : d.1 - c ∈ W := h1 ((Submodule.Quotient.eq ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ))).1 f)
      simpa using W.sub_mem hd this
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G : Subgroup (MulAut Q)} {O : Subgroup Q}
theorem gi_id : id ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O := ⟨⟨_, ⟨1, G.one_mem, rfl⟩, fun _ => rfl⟩, fun _ _ _ => rfl⟩
theorem gi_comp {k k' : O → O} (a : k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O) (b : k' ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O) :
    k ∘ k' ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O := by
  obtain ⟨⟨_, ⟨c, hc, rfl⟩, e⟩, a⟩ := a
  obtain ⟨⟨_, ⟨d, hd, rfl⟩, f⟩, b⟩ := b
  exact ⟨⟨_, ⟨c * d, G.mul_mem hc hd, rfl⟩, fun y => (e _).trans (congrArg c (f y))⟩, fun l hl y => (a l hl _).trans (b l hl y)⟩
end
theorem gi_of (fx : ProPGrothendieck.IR.FX) (jm : ProPGrothendieck.IR.SurfaceCohomologyMatrixStatement) (tp : ProPGrothendieck.IR.SeriesVanishingAtTorsionPoints) : ProPGrothendieck.IR.SurfaceIrreducibleIffGram := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 O h x χ hO hx
  obtain ⟨f1, -, f3, -⟩ := fx p Q g a b G h1 h2 h3 h4 h5 O h x χ hO hx
  replace jm := jm p Q g a b G h1 h2 h3 h4 h5 O h x χ hO hx
  set T := HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O
  have core : ∀ (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]) ψ, Continuous ev → ψ = ev.toMonoidHom.comp χ → (∃ i, IsUnit (ev (X i))) →
      ((∀ W, TwistedCoboundaries ψ ≤ W → W ≤ ContinuousTwistedCocycles ψ → (∀ k ∈ T, ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ) ↔
      ∃ (k : Fin ((2 * h - 2) ^ 2) → O → O) (t : Matrix _ _ (SurfacePowerSeriesRing p h)), (∀ i, k i ∈ T) ∧ (∀ i j, ∃ J δ, IsSurfaceCohomologyMatrix x χ (k i ∘ k j) J (t i j) δ) ∧ ev t.det ≠ 0) := by
    intro ev ψ c e u
    have on : ∀ k ∈ T, ∃ A, IsActionOnCohomology ψ k A := fun k hk => by
      obtain ⟨⟨J, t, δ, j⟩, r⟩ := jm k hk
      exact (r J t δ j _ ev ψ c e u).2.imp fun _ s => s.1
    have tr : ∀ k ∈ T, ∀ J t δ A, IsSurfaceCohomologyMatrix x χ k J t δ → IsActionOnCohomology ψ k A → LinearMap.trace _ _ A = ev t := fun k hk J t δ A j o => by
      obtain ⟨B, o', s, -⟩ := ((jm k hk).2 J t δ j _ ev ψ c e u).2
      rwa [gi_uniq o o']
    obtain ⟨β⟩ : Nonempty (Basis (Fin (2 * h - 2)) ℂ_[p] (TwistedFirstCohomology ψ)) := by
      obtain ⟨⟨J, t, δ, j⟩, r⟩ := jm id gi_id
      exact (r J t δ j _ ev ψ c e u).1
    have := Module.Finite.of_basis β
    have d : finrank ℂ_[p] (TwistedFirstCohomology ψ) = 2 * h - 2 := by rw [finrank_eq_card_basis β, Fintype.card_fin]
    have m : ∀ (k : Fin ((2 * h - 2) ^ 2) → O → O) (t : Matrix _ _ (SurfacePowerSeriesRing p h)) (A : _ → End ℂ_[p] (TwistedFirstCohomology ψ)), (∀ i, k i ∈ T) → (∀ i j, ∃ J δ, IsSurfaceCohomologyMatrix x χ (k i ∘ k j) J (t i j) δ) →
        (∀ i, IsActionOnCohomology ψ (k i) (A i)) → (of fun i j => LinearMap.trace _ _ (A j * A i)).det = ev t.det := fun k t A hk ht o => by
      rw [RingHom.map_det]
      congr 1
      ext i j
      obtain ⟨J, δ, s⟩ := ht i j
      exact tr _ (gi_comp (hk i) (hk j)) J _ δ _ s (gi_mul (o i) (o j))
    rw [gi_sub (twistedCoboundaries_le_cocycles (e ▸ c.comp hx.2.2.1)) on]
    constructor
    · intro s
      obtain ⟨A, hA, h0⟩ := (span_top_iff_trace_gram_det_ne_zero d).1 (span_eq_top_of_irreducible_monoid (S := {A | ∃ k ∈ T, IsActionOnCohomology ψ k A}) ⟨id, gi_id, gi_one⟩ (by
        rintro A ⟨k, hk, o⟩ B ⟨k', hk', o'⟩
        exact ⟨_, gi_comp hk' hk, gi_mul o' o⟩) s)
      choose k hk o using hA
      choose J t δ j using fun i j => (jm _ (gi_comp (hk i) (hk j))).1
      exact ⟨k, of t, hk, fun i i' => ⟨_, _, j i i'⟩, m k (of t) A hk (fun i i' => ⟨_, _, j i i'⟩) o ▸ h0⟩
    · rintro ⟨k, t, hk, ht, h0⟩
      choose A o using fun i => on _ (hk i)
      exact irreducible_of_span_end_eq_top ((span_top_iff_trace_gram_det_ne_zero d).2 ⟨A, fun i => ⟨_, hk i, o i⟩, (m k t A hk ht o).symm ▸ h0⟩)
  constructor
  · rintro ⟨ψ, c, n, s⟩
    obtain ⟨ev, c', e⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ) (TrivSqZeroExt.continuous_inl.comp c)
    have e' : ∀ y, ψ y = ((TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev) (χ y) := fun y =>
      congrArg TrivSqZeroExt.fst (DFunLike.congr_fun e y).symm
    obtain ⟨k, t, hk, ht, h0⟩ := (core ((TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev) ψ (TrivSqZeroExt.continuous_fst.comp c') (MonoidHom.ext e') (by
      by_contra! u
      simp only [isUnit_iff_ne_zero, not_not] at u
      refine n (MonoidHom.ext fun y => ?_)
      obtain ⟨α, -, w⟩ := f1 y
      rw [e', sub_eq_iff_eq_add.1 w.symm, map_add, map_sum, map_one]
      simp only [map_mul, u, mul_zero, Finset.sum_const_zero, zero_add, MonoidHom.one_apply])).1 s
    exact ⟨k, t, hk, ht, fun z => h0 (by rw [z, map_zero])⟩
  · rintro ⟨k, t, hk, ht, h0⟩
    let i : Fin h ⊕ Fin h := .inl ⟨0, zero_lt_two.trans_le hx.2.1.1⟩
    obtain ⟨ev, c, n⟩ : ∃ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev ∧ ev (X i * t.det) ≠ 0 := by
      by_contra! u
      refine mul_ne_zero (a := X i) (fun z => by simpa using congrArg (coeff (R := ℤ_[p]) (Finsupp.single i 1)) z) h0 (MvPowerSeries.ext fun d => ?_)
      have := tp p _ Unit (fun _ => X i * t.det) (fun _ => 1) (fun ev c _ => by simp only [u ev c, mul_zero, Finset.sum_const_zero]) d
      rw [Fintype.sum_unique, one_mul] at this
      exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (this.trans (map_zero _).symm))
    rw [map_mul, mul_ne_zero_iff] at n
    refine ⟨_, c.comp hx.2.2.1, fun z => n.1 ?_, (core ev _ c rfl ⟨i, n.1.isUnit⟩).2 ⟨k, t, hk, ht, n.2⟩⟩
    have : ev (χ (x i)) = 1 := DFunLike.congr_fun z (x i)
    rwa [hx.2.2.2, map_add, map_one, add_eq_left] at this
end ProPGrothendieck.IR
