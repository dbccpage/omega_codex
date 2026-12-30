import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.MarkedLineExtension

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
theorem markedLine_lemma1 (p : ℕ) [Fact p.Prime] {k k' Ω : Type} [Field k] [CharZero k] [Field k'] [CharZero k'] [Field Ω] [IsAlgClosed Ω] [Algebra k k'] [Algebra k' Ω] [Algebra k Ω] [IsScalarTower k k' Ω]
    [Algebra.IsAlgebraic k k'] {M : IntermediateField k Ω} [Algebra.IsAlgebraic M Ω] {N : IntermediateField k' Ω} [Algebra.IsAlgebraic N Ω] {z : M} {w : N} (o : w.1 = z) (g : k'⟮z.1⟯ = N)
    (le : ∀ y ∈ M, y ∈ N) {n : ℕ} (a : Fin n → k) : ∃ ρ : Ge N →* Ge M, Continuous ρ ∧ Function.Surjective ρ ∧ (∀ t y, (ρ t).1 y = t.1 y) ∧
      (MaxProPUnramifiedKernel M {W | ∃ i, W.valuation (z - algebraMap k M (a i)) < 1} p).comap ρ = MaxProPUnramifiedKernel N {W | ∃ i, W.valuation (w - algebraMap k' N (algebraMap k k' (a i))) < 1} p := by
  obtain ⟨f, e⟩ : ∃ f : M →+* N, ∀ y, (f y).1 = y := ⟨(algebraMap M Ω).codRestrict N fun y => le y y.2, fun _ => rfl⟩
  obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := klR (C := {W | ∃ i, W.valuation (z - algebraMap k M (a i)) < 1}) (isAlgebraic_iff_of_constantExtension k k') f e
  have r6 : Function.Surjective ρ := fun s => r5 s fun y m => ringEquiv_fixes_adjoin_of_fixes_generators s.1.toRingEquiv {z.1} (fun c => (hs_mem _).1 s.2 _ (Algebra.IsAlgebraic.isAlgebraic c).algebraMap)
    (by rintro _ rfl; exact s.1.commutes z) y (g.ge m)
  have q : ∀ i, f (z - algebraMap k M (a i)) = w - algebraMap k' N (algebraMap k k' (a i)) := fun i => Subtype.ext (by
    rw [e, AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, o]; exact congrArg (z.1 - ·) (IsScalarTower.algebraMap_apply k k' Ω (a i)))
  simp only [Set.mem_ofPred_eq, cm_lt, q] at r4
  have := compactSpace_Ge M
  have := compactSpace_Ge N
  rw [klP, klP]
  exact ⟨ρ, r1, r6, r3, le_antisymm (fun t => klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r6]; exact isOpen_univ) (fun x _ => r6 x) (fun _ u g => klS g.1 rfl u) r4.le le_rfl) fun t => klA ρ r1 r4.ge⟩
theorem li_bc {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] {ζ : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a)
    (k' : Type) [Field k'] [Algebra k k'] [Algebra k' κ] [IsScalarTower k k' κ] [Algebra.IsAlgebraic k k'] :
    ∃ S : MarkedPuncturedLine p x ζ fun i => algebraMap k k' (a i), ∀ σ c, S.IsGaloisActionOnMarkedLine σ c → T.IsGaloisActionOnMarkedLine (σ.restrictScalars k) c := by
  obtain ⟨_, b⟩ : ∃ _ : Algebra k' T.Ω, ∀ c, T.θ (algebraMap k' κ c) = algebraMap k' T.Ω c := ⟨(T.θ.toRingHom.comp (algebraMap k' κ)).toAlgebra, fun _ => rfl⟩
  have : IsScalarTower k k' T.Ω := .of_algebraMap_eq fun c => by rw [← b, ← IsScalarTower.algebraMap_apply, T.θ.commutes]
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  obtain ⟨N, g⟩ : ∃ N, k'⟮T.z.1⟯ = N := ⟨_, rfl⟩
  have m : T.z.1 ∈ N := g.le (mem_adjoin_simple_self k' _)
  have le : T.M ≤ N.restrictScalars k := T.gen.ge.trans (adjoin_simple_le_iff.2 m)
  have : Algebra.IsAlgebraic N T.Ω := (hs_alg le :)
  obtain ⟨ρ, r1, r6, r3, r4⟩ := markedLine_lemma1 p (z := T.z) (w := ⟨_, m⟩) rfl g le a
  obtain ⟨θ, t⟩ : ∃ θ : κ →ₐ[k'] T.Ω, ∀ y, θ y = T.θ y := ⟨⟨T.θ.toRingHom, b⟩, fun _ => rfl⟩
  have n0 : Transcendental k' (⟨_, m⟩ : N) := fun o => T.tr (isAlgebraic_iff.2 ((isAlgebraic_iff_of_constantExtension k k' _).1 (isAlgebraic_iff.1 o :)))
  have key : ∀ (σ : κ ≃ₐ[k'] κ) (c : Q → Q) (s : T.Ω ≃ₐ[N] T.Ω), (∀ y, θ (σ y) = s (θ y)) → (∀ u v : Ge N, v.1 = s * u.1 * s⁻¹ → T.h (ρ v) = c (T.h (ρ u))) → T.IsGaloisActionOnMarkedLine (σ.restrictScalars k) c := by
    intro σ c s s1 s2
    obtain ⟨s', e⟩ : ∃ s' : T.Ω ≃ₐ[T.M] T.Ω, ∀ y, s' y = s y := ⟨.ofRingEquiv (f := s.toRingEquiv) fun y => s.commutes ⟨y, le y.2⟩, fun _ => rfl⟩
    refine ⟨s', fun y => by rw [e, ← t, ← t]; exact s1 y, r6.forall₂.2 fun u v o => s2 u v (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun y => ?_))⟩
    have := DFunLike.congr_fun (eq_mul_inv_iff_mul_eq.1 o) y
    rwa [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, e, r3, r3] at this
  refine ⟨⟨T.Ω, N, ⟨_, m⟩, θ, T.h.comp ρ, T.ep, (algebraMap k k').injective.comp T.inj, g, n0, T.hc.comp r1, T.hs.comp r6, by rw [← MonoidHom.comap_ker, T.hk, r4], fun i => ?_⟩, fun σ c h => h.elim fun s o => key σ c s o.1 o.2⟩
  · obtain ⟨V, s, v, l, i1, i2, i3⟩ := T.can i
    obtain ⟨s, rfl⟩ := r6 s
    rw [IsScalarTower.algebraMap_apply k k' T.Ω] at l i3
    exact ⟨V, s, ⟨v.1, fun y o => v.2 y ((isAlgebraic_iff_of_constantExtension k k' y).1 o)⟩, l, fun y o => r3 s y ▸ i1 y o, i2, fun m r o => by rw [← r3, t]; exact i3 m r o⟩
end ProPGrothendieck.MarkedLine
