import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.SurfaceSystemIndependence

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {k M Ω : Type} [Field k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω]

theorem exists_continuous_hom_intertwining [Algebra.IsAlgebraic M Ω] (a : RingAut M) (T : Ω ≃+* Ω)
    (hT : ∀ z : M, T (algebraMap M Ω z) = algebraMap M Ω (a z)) :
    ∃ c : (Ω ≃ₐ[M] Ω) →* (Ω ≃ₐ[M] Ω), Continuous c ∧ ∀ γ z, c γ (T z) = T (γ z) := by
  choose c hc using as_conj (M := M) T (fun z => ⟨a.symm z, by rw [hT]; simp⟩)
  refine ⟨MonoidHom.mk' c fun γ δ => AlgEquiv.ext fun z => ?_, continuous_algEquiv_of_eventually_eq _ fun γ z => ?_, hc⟩
  · obtain ⟨z, rfl⟩ := T.surjective z
    rw [hc, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc, hc]
  · obtain ⟨z, rfl⟩ := T.surjective z
    refine Filter.mem_of_superset ((isOpen_setOf_algEquiv_apply_eq z (γ z)).mem_nhds rfl) fun δ hδ => ?_
    show c δ (T z) = c γ (T z)
    rw [hc, hc, show δ z = γ z from hδ]

theorem exists_place_map_ringAut (a : RingAut M) (h : ∀ c : k, ∃ c' : k, a (algebraMap k M c') = algebraMap k M c) (W : Place k M) :
    ∃ W' : Place k M, ∀ z : M, z ∈ W.1 ↔ a z ∈ W'.1 := by
  refine ⟨⟨W.1.comap a.symm.toRingHom, fun c => ?_, fun e => W.2.2 (eq_top_iff.2 fun z _ => ?_)⟩, fun z => ?_⟩
  · obtain ⟨c', hc⟩ := h c
    show a.symm _ ∈ W.1
    rw [← hc, a.symm_apply_apply]
    exact W.2.1 c'
  · have : a z ∈ W.1.comap a.symm.toRingHom := by
      rw [e]; exact ValuationSubring.mem_top _
    have h2 : a.symm (a z) ∈ W.1 := this
    rwa [a.symm_apply_apply] at h2
  · show _ ↔ a.symm (a z) ∈ W.1
    rw [a.symm_apply_apply]

theorem valuation_map_le_iff₃ (A A' : ValuationSubring M) (b : RingAut M) (hb : ∀ z : M, z ∈ A ↔ b z ∈ A')
    (x y : M) : A'.valuation (b x) ≤ A'.valuation (b y) ↔ A.valuation x ≤ A.valuation y := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨b.symm c, ?_⟩, ?_⟩
    · rw [hb, RingEquiv.apply_symm_apply]; exact c.2
    · apply b.injective; rw [map_mul, RingEquiv.apply_symm_apply, hc]
  · rintro ⟨c, hc⟩
    exact ⟨⟨b c, (hb c).1 c.2⟩, by rw [← map_mul, hc]⟩

theorem isUnif_map₂ (V V' : Place k M) (b : RingAut M) (hb : ∀ z : M, z ∈ V.1 ↔ b z ∈ V'.1) {t : M}
    (ht : IsUnif V t) : IsUnif V' (b t) := by
  have hlt : ∀ x, V'.1.valuation (b x) < 1 ↔ V.1.valuation x < 1 := fun x => by
    have h := valuation_map_le_iff₃ V.1 V'.1 b hb 1 x
    simp only [map_one] at h
    rw [← not_le, ← not_le, h]
  refine ⟨fun h => ht.1 (b.injective (by rw [h, map_zero])), (hlt t).2 ht.2.1, fun a ha => ?_⟩
  have h1 : b (b.symm a) = a := b.apply_symm_apply a
  rw [← h1] at ha ⊢
  rw [valuation_map_le_iff₃ V.1 V'.1 b hb]
  exact ht.2.2 _ ((hlt _).1 ha)

theorem inertia_transport_comap (a : RingAut M) (T : Ω ≃+* Ω) (hT : ∀ z : M, T (algebraMap M Ω z) = algebraMap M Ω (a z))
    {W W' : Place k M} (h : ∀ z : M, z ∈ W.1 ↔ a z ∈ W'.1) {O : ValuationSubring Ω} {δ δ' : Ω ≃ₐ[M] Ω}
    (hδ : Ine W O δ) (he : ∀ z, δ' (T z) = T (δ z)) : Ine W' (O.comap T.symm.toRingHom) δ' := by
  have hm : ∀ z, z ∈ O.comap T.symm.toRingHom ↔ T.symm z ∈ O := fun z => Iff.rfl
  refine ⟨?_, fun z => ?_⟩
  · ext z
    obtain ⟨z, rfl⟩ := a.surjective z
    rw [← h, ← hδ.1]
    show T.symm (algebraMap M Ω (a z)) ∈ O ↔ algebraMap M Ω z ∈ O
    rw [← hT, T.symm_apply_apply]
  · obtain ⟨z, rfl⟩ := T.surjective z
    rw [he, hm, hm, T.symm_apply_apply, T.symm_apply_apply]
    exact hδ.2 z
end

variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem isConj_pow_cyclotomicChar {ε : ℕ → Qb p} (hε : Eps p ε) (σ : padicAbsGaloisGroup p) (a : RingAut M)
    (T : AlgebraicClosure M ≃+* AlgebraicClosure M)
    (ha : ∀ c : Qb p, a (algebraMap (Qb p) M c) = algebraMap (Qb p) M (σ c))
    (hT : ∀ z : M, T (algebraMap M _ z) = algebraMap M _ (a z)) {V V' : Place (Qb p) M}
    (h : ∀ z : M, z ∈ V.1 ↔ a z ∈ V'.1) {γ γ' ν : GaM M} (hγ : IsCanonicalGeneratorAt₂ p ε V γ) (hν : IsCanonicalGeneratorAt₂ p ε V' ν)
    (he : ∀ z, γ' (T z) = T (γ z)) {P : Type} [Group P] [Finite P] (φ : GaM M →* P) (hφ : IsLocallyConstant φ)
    (e : ℕ) (hP : Nat.card P ∣ p ^ e) :
    IsConj (φ γ') (φ ν ^ (PadicInt.toZModPow e (padicCyclotomicChar σ : ℤ_[p])).val) := by
  obtain ⟨O, hγ⟩ := hγ
  obtain ⟨O2, hν⟩ := hν
  obtain ⟨-, hconj, hpow⟩ := inertia_image_finite_pGroup_holds p (Qb p) M (AlgebraicClosure M) ε V' hε
  have hI' := inertia_transport_comap a T hT h hγ.1 he
  obtain ⟨g, hg⟩ := hconj _ O2 hI'.1 hν.1.1
  have hI : Ine V' O2 (g * γ' * g⁻¹) := ⟨hν.1.1, fun z => by
    obtain ⟨z, rfl⟩ := g.surjective z
    show _ ↔ g (γ' (g.symm (g z))) ∈ O2
    rw [g.symm_apply_apply, ← hg, ← hg]
    exact hI'.2 z⟩
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif V
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t)
    (pow_pos (Fact.out : p.Prime).pos e)
  have h1 := hpow O2 ν (g * γ' * g⁻¹) (a t) e (PadicInt.toZModPow e (padicCyclotomicChar σ : ℤ_[p])).val (g (T r)) P φ hν hI
    (isUnif_map₂ V V' a h ht) hP hφ (by rw [← map_pow, ← map_pow, hr, hT, AlgEquiv.commutes]) (by
      show g (γ' (g.symm (g (T r)))) = _
      rw [g.symm_apply_apply, he, hγ.2 t e r ht hr, map_mul, hT, ha,
        padicCyclotomicChar_bar e (ε e) (hε e).1.pow_eq_one σ, map_mul, AlgEquiv.commutes, map_pow, map_pow])
  rw [← h1, map_mul, map_mul, map_inv]
  exact isConj_iff.2 ⟨_, rfl⟩

theorem pre_of_quotient_by_punctures {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (q : E →* F) (hq : Continuous q) (hs : Function.Surjective q) {g n : ℕ}
    {α β : Fin g → E} {x : Fin n → E} (h : CurveSurfaceGroup.Pre p α β x) (h1 : ∀ c, q (x c) = 1)
    (h2 : ∀ (P : Type) [Group P] [Finite P] (t : E →* P), IsPGroup p P → IsLocallyConstant t →
      (∀ c, t (x c) = 1) → ∃ t' : F →* P, IsLocallyConstant t' ∧ ∀ y : E, t' (q y) = t y) :
    CurveSurfaceGroup.Pre p (fun i => q (α i)) (fun i => q (β i)) (nil F) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = 0 + r := ⟨n, (Nat.zero_add n).symm⟩
  have := as_pre_cap q hq hs h (fun c => h1 _) fun P _ _ t hP ht k => h2 P t hP ht fun c =>
    Fin.addCases (fun c => c.elim0) k c
  rwa [Subsingleton.elim (fun c : Fin 0 => q (x (Fin.castAdd r c))) (nil F)] at this

theorem eq_of_isConj_central {k : ℕ} {y : heisenbergZModPow₂ p k} {w : ZMod (p ^ k)} (h : IsConj y ⟨0, 0, w⟩) : y = ⟨0, 0, w⟩ := by
  obtain ⟨u, hu⟩ := isConj_iff.1 h.symm
  rw [← hu, UniformWeights.CapQ.heisenberg_conj_central]

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
