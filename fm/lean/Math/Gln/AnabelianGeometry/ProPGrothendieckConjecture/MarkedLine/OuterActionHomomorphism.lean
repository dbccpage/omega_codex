import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.Uniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part18

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
theorem exists_common_quotient_of_homs {G G' H : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
    [Monoid H] (φ : G →* H) (ψ : G' →* H) (a : ∀ s, ∃ t, φ s = ψ t) (b : ∀ t, ∃ s, φ s = ψ t) (c : IsClosed {z : G × G' | φ z.1 = ψ z.2}) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : T2Space E) (i : G →* E) (j : G' →* E), Continuous i ∧ Continuous j ∧
      Function.Surjective i ∧ Function.Surjective j ∧ ∀ s t, i s = j t ↔ φ s = ψ t := by
  choose τ e using a
  have q : ∀ t u : G', (t : G' ⧸ ψ.ker) = u ↔ ψ t = ψ u := fun t u => QuotientGroup.eq.trans
    ⟨fun h => by rw [← mul_inv_cancel_left t u, map_mul, ψ.mem_ker.1 h, mul_one], fun h => by rw [ψ.mem_ker, map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]⟩
  have : IsClosed (ψ.ker : Set G') := by
    convert c.preimage (Continuous.prodMk_right (1 : G)) using 1
    ext t
    simp [eq_comm]
  let i : G →* G' ⧸ ψ.ker := MonoidHom.mk' (fun s => τ s) fun s t => (q _ (τ s * τ t)).2 (by rw [map_mul, ← e, ← e, ← e, map_mul])
  have k : ∀ s t, i s = QuotientGroup.mk' _ t ↔ φ s = ψ t := fun s t => (q _ _).trans (by rw [e])
  have := isCompact_iff_compactSpace.1 c.isCompact
  have f : Continuous fun z : {z : G × G' | φ z.1 = ψ z.2} => z.1.1 := by fun_prop
  refine ⟨G' ⧸ ψ.ker, _, _, inferInstance, inferInstance, i, QuotientGroup.mk' _, (f.isClosedMap.isQuotientMap f fun s => ⟨⟨(s, τ s), e s⟩, rfl⟩).continuous_iff.2
    ((QuotientGroup.continuous_mk.comp (by fun_prop : Continuous fun z : {z : G × G' | φ z.1 = ψ z.2} => z.1.2)).congr fun z => ((k _ _).2 z.2).symm),
    QuotientGroup.continuous_mk, (QuotientGroup.mk'_surjective _).forall.2 fun t => (b t).imp fun s => (k s t).2, QuotientGroup.mk'_surjective _, k⟩
section
variable {k κ Ω Q : Type} [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [Field Ω] [Algebra k Ω] (θ : κ →ₐ[k] Ω) (M : IntermediateField k Ω)
theorem exists_algEquiv_algebraicClosure_coe_eq : ∃ ε : κ ≃ₐ[k] algebraicClosure k Ω, ∀ y, (ε y : Ω) = θ y := by
  have := IsAlgClosure.isAlgClosed k (K := κ)
  let f : κ →ₐ[k] algebraicClosure k Ω := θ.codRestrict (algebraicClosure k Ω).toSubalgebra fun y =>
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)
  exact ⟨.ofBijective f (IsAlgClosed.ringHom_bijective_of_isIntegral f.toRingHom (RingHom.IsIntegral.tower_top (algebraMap k κ) _ (by
    rw [show f.toRingHom.comp _ = _ from f.comp_algebraMap]; exact fun y => Algebra.IsIntegral.isIntegral y))), fun _ => rfl⟩
theorem exists_surjective_restriction_to_constants [CharZero k] [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω] (cv : algebraicClosure k M = ⊥) : ∃ π : (Ω ≃ₐ[M] Ω) →* (κ ≃ₐ[k] κ), (∀ s y, θ (π s y) = s (θ y)) ∧
    Function.Surjective π ∧ (∀ s, π s = 1 ↔ s ∈ Ge M) ∧ ∀ y, IsLocallyConstant fun s => π s y := by
  obtain ⟨ε, e⟩ := exists_algEquiv_algebraicClosure_coe_eq θ
  let π := ε.symm.autCongr.toMonoidHom.comp (restrictToConstants M)
  have p1 : ∀ s y, θ (π s y) = s (θ y) := fun s y => by rw [← e, ← e]; exact congrArg Subtype.val (ε.apply_symm_apply (restrictToConstants M s (ε y)))
  refine ⟨π, p1, ε.symm.autCongr.surjective.comp (restrictToConstants_surjective₂ _ cv), ?_⟩
  clear_value π
  refine ⟨fun s => ⟨fun h => (mem_Ge_iff_fixes_algebraic _ s).2 fun y o => ?_, fun h => AlgEquiv.ext fun y => θ.injective ((p1 s y).trans ((mem_Ge_iff_fixes_algebraic _ s).1 h _ ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)))⟩,
    fun y => (IsLocallyConstant.iff_eventually_eq _).2 fun s => Filter.mem_of_superset (((isOpen_stabilizer_algEquiv M (θ y)).preimage (continuous_const_mul s⁻¹)).mem_nhds (by simp))
      fun t o => θ.injective ((p1 t y).trans (.trans (s.symm_apply_eq.1 o) (p1 s y).symm))⟩
  obtain ⟨w, r⟩ := ε.surjective ⟨y, mem_algebraicClosure_iff.2 o⟩
  rw [← show θ w = y from (e w).symm.trans (congrArg Subtype.val r), ← p1, h]; rfl
theorem exists_conj_action_end_continuous {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G} [N.Normal] [Group Q] [TopologicalSpace Q] (h : N →* Q) (hc : Continuous h) (hs : Function.Surjective h)
    (nu : (h.ker.map N.subtype).Normal) : ∃ ρ : G →* Function.End Q, (∀ s (u v : N), v.1 = s * u.1 * s⁻¹ → h v = ρ s (h u)) ∧ ∀ q, Continuous fun s => ρ s q := by
  obtain ⟨c, e⟩ : ∃ c : G → Q → Q, ∀ s u, c s (h u) = h (MulAut.conjNormal s u) := ⟨fun s q => h (MulAut.conjNormal s (hs q).choose), fun s u => by
    obtain ⟨v, o, r⟩ := nu.1 _ ⟨(hs (h u)).choose * u⁻¹, by simp [(hs (h u)).choose_spec], rfl⟩ s
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← map_inv, ← map_mul, show MulAut.conjNormal s ((hs (h u)).choose * u⁻¹) = v from Subtype.ext r.symm]
    exact o⟩
  exact ⟨⟨⟨c, funext (hs.forall.2 fun u => by rw [e, map_one]; rfl)⟩, fun s t => funext (hs.forall.2 fun u => by
    show c _ _ = c s (c t _)
    rw [e, e, e, map_mul]; rfl)⟩, fun s u v o => ((e s u).trans (congrArg h (Subtype.ext o.symm))).symm, hs.forall.2 fun u =>
    (hc.comp (continuous_induced_rng.2 (by fun_prop : Continuous fun s : G => s * u.1 * s⁻¹))).congr fun s => (e s u).symm⟩
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [Field κ] [Algebra k κ]
  {ζ : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a)
omit [Fact p.Prime] in
theorem cv_marked_line_empty : Cv T.M ∅ := by
  have := T.ag
  rw [← T.gen] at this ⊢
  exact FinitelyGeneratedFields.Cv_adjoin_of_transcendental _ ((transcendental_algebraMap_iff (algebraMap T.M T.Ω).injective).2 T.tr)
theorem exists_outerAction_hom_ker_eq [IsAlgClosure k κ] [CharZero k] (cz : ∀ z : Q, (∀ y, z * y = y * z) → z = 1) : ∃ φ : (T.Ω ≃ₐ[T.M] T.Ω) →* (κ ≃ₐ[k] κ) × Function.End Q,
    (∀ s y, T.θ ((φ s).1 y) = s (T.θ y)) ∧ (∀ s, T.IsGaloisActionOnMarkedLine (φ s).1 (φ s).2) ∧ (∀ σ, ∃ s, (φ s).1 = σ) ∧ (∀ g : Ge T.M, φ g = (1, fun y => T.h g * y * (T.h g)⁻¹)) ∧
    (∀ y, IsLocallyConstant fun s => (φ s).1 y) ∧ (∀ q, Continuous fun s => (φ s).2 q) ∧ φ.ker = T.h.ker.map (Ge T.M).subtype := by
  have := Ge_normal₃ T.M
  obtain ⟨π, p1, ps, p2, pc⟩ := exists_surjective_restriction_to_constants T.θ T.M (cv_marked_line_empty T).2.2.1
  obtain ⟨ρ, r1, rc⟩ := exists_conj_action_end_continuous T.h T.hc T.hs (by rw [T.hk]; exact normal_map_Nu ..)
  have p3 : ∀ (g : Ge T.M) y, ρ g y = T.h g * y * (T.h g)⁻¹ := fun g => T.hs.forall.2 fun u => by rw [← r1 g u (g * u * g⁻¹) rfl, map_mul, map_mul, map_inv]
  refine ⟨π.prod ρ, p1, fun s => ⟨s, p1 s, r1 s⟩, ps, fun g => Prod.ext ((p2 _).2 g.2) (funext (p3 g)), pc, rc, SetLike.ext fun s => ⟨fun h => ?_, ?_⟩⟩
  · have g := (p2 s).1 (congrArg Prod.fst h)
    exact ⟨⟨s, g⟩, cz _ fun y => mul_inv_eq_iff_eq_mul.1 ((p3 ⟨s, g⟩ y).symm.trans (congrFun (congrArg Prod.snd h) y)), rfl⟩
  · rintro ⟨g, o, rfl⟩
    exact Prod.ext ((p2 _).2 g.2) (funext fun y => (p3 g y).trans (by rw [T.h.mem_ker.1 o, one_mul, inv_one, mul_one]; rfl))
end ProPGrothendieck.MarkedLine
