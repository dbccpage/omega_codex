import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.GroupLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.FieldRestriction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.NormalisedCoordinate.DivisorCharacter

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
theorem b0_cm {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover k Q) {t : k} {u : T.KK} (t1 : t ≠ 0) {τ0 κ0 σ τ κ} (o0 : T.LiesOverWithActionFixing id τ0 κ0 ∅)
    (u0 : τ0 u = algebraMap k _ t / u) (ov : T.LiesOverWithActionFixing σ τ κ {u}) (ft : σ t = t) : T.LiesOverWithActionFixing σ (τ0 * τ * τ0⁻¹) (κ0 * κ * κ0⁻¹) {u} := by
  have u2 : τ0 (algebraMap k _ t / u) = u := by
    rw [map_div₀, u0, o0.1]
    exact div_div_cancel₀ ((map_ne_zero _).2 t1)
  refine ⟨fun c => ?_, fun d z => ?_, fun z o => ?_⟩
  · show τ0 (τ (τ0.symm _)) = _
    rw [show τ0.symm (algebraMap k _ c) = algebraMap k _ c from τ0.symm_apply_eq.2 (o0.1 c).symm, ov.1, o0.1]
    rfl
  · obtain ⟨d, rfl⟩ := κ0.surjective d
    obtain ⟨z, rfl⟩ := τ0.surjective z
    show τ0 (τ (τ0.symm _)) = T.af (κ0 (κ (κ0.symm (κ0 d)))) (τ0 (τ (τ0.symm (τ0 z))))
    rw [← o0.2.1, τ0.symm_apply_apply, τ0.symm_apply_apply, κ0.symm_apply_apply, ov.2.1, o0.2.1]
  · show τ0 (τ (τ0.symm _)) = _
    rw [Finset.mem_singleton.1 o, show τ0.symm u = _ from τ0.symm_apply_eq.2 u2.symm, map_div₀, ov.2.2 u (Finset.mem_singleton_self u), ov.1, ft, u2]
theorem b0_end {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] [CharZero Ω] [IsAlgClosed Ω] {t : Ω} {Q G E H D : Type} [Group Q] [TopologicalSpace Q] [Pf Q]
    [Group G] [TopologicalSpace G] [Pf G] [Group E] [TopologicalSpace E] [Pf E] [Group H] [Group D] [TopologicalSpace D] [Pf D]
    (M : Mx (cy p ℚ (algebraicClosure ℚ Ω)) 0 3 G E) (A : AddedCusp M (MonoidHom.id E) Q D) (j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* E) (T : BranchedGaloisCover Ω Q) (u : T.KK) (P) (ln : IsTowerOverFourPuncturedLine A.N.S T t u P)
    (ρ : H →* (Ω ≃ₐ[ℚ⟮t⟯] Ω)) (μ : H →* MulAut Q) (Φ : H →* RingAut T.KK) (m : H →* D) (ms : Function.Surjective m) (mc : ∀ x q, A.N.j (μ x q) = m x * A.N.j q * (m x)⁻¹)
    (mρ : ∀ x, A.N.π (m x) = j (ρ x)) (ov : ∀ e, T.LiesOverWithActionFixing (ρ e) (Φ e) (μ e) {u}) (un : ∀ (s : Ω ≃ₐ[ℚ⟮t⟯] Ω) τ c, T.LiesOverWithActionFixing s τ c {u} → ∃ e, ρ e = s ∧ μ e = c ∧ Φ e = τ)
    (mk : ∀ x l, ∃ w, μ x (A.N.S.c l (ofAdd 1)) = w * A.N.S.c l (ofAdd (cy p ℚ _ (M.π (j (ρ x))) : ℤ_[p])) * w⁻¹)
    {τ0 κ0} (o0 : T.LiesOverWithActionFixing id τ0 κ0 ∅) (u0 : τ0 u = algebraMap Ω _ t / u) (sw : ∀ i, IsConj (A.N.S.c (i + 2) (ofAdd 1)) (κ0 (A.N.S.c i (ofAdd 1))))
    (g : Continuous j ∧ Function.Surjective j ∧ j.ker = ThricePuncturedProPKernel p t ∧ (∀ γ z, (M.π (j γ) z).1 = γ z.1) ∧
      ∀ (i : Fin 3) W, IsPlaceTrivialOnConstants ℚ W → W.valuation (cu t 0 i.castSucc) < 1 → ∃ q, j '' {s | ∀ z ∈ W, W.valuation (s z - z) < 1} = Set.range fun a => M.j (q * M.S.c i a * q⁻¹)) :
    ∃ X j, ArisesFromTower (p := p) (t := t) X j ∧ G5 X j := by
  have ft : ∀ γ : Ω ≃ₐ[ℚ⟮t⟯] Ω, γ t = t := fun γ => γ.commutes (AdjoinSimple.gen ℚ t)
  obtain ⟨F, xy⟩ := exists_generators_eq_cusps_of_three_punctured M.S
  have κc : Continuous κ0 := (towerGaloisCorrespondence_holds Ω Q T).2.2.1 _ _ _ _ o0
  obtain ⟨io, hi⟩ : ∃ io : Q ≃ₜ* Q, ∀ q, κ0 q = io q := ⟨⟨κ0, κc, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ0.toEquiv) κc⟩, fun _ => rfl⟩
  have fx : ∀ d i, ∃ q, d * A.N.j (A.N.S.c i (ofAdd 1)) * d⁻¹ = A.N.j (q * A.N.S.c i (ofAdd (cy p ℚ _ (M.π (A.N.π d)) : ℤ_[p])) * q⁻¹) := fun d l => by
    obtain ⟨x, rfl⟩ := ms d
    obtain ⟨w, c⟩ := mk x l
    exact ⟨w, by rw [← mc, c, mρ]⟩
  have cm : ∀ d, ∃ d', A.N.π d' = A.N.π d ∧ ∀ q q', A.N.j q' = d * A.N.j q * d⁻¹ → A.N.j (io q') = d' * A.N.j (io q) * d'⁻¹ := fun d => by
    obtain ⟨x, rfl⟩ := ms d
    obtain ⟨y, a, b, -⟩ := un _ _ _ (b0_cm T ln.1 o0 u0 (ov x) (ft _))
    refine ⟨m y, by rw [mρ, mρ, a], fun q q' e => ?_⟩
    rw [← mc] at e ⊢
    rw [A.N.inj e, b, ← hi, ← hi]
    exact congrArg (fun z => A.N.j (κ0 (μ x z))) (κ0.symm_apply_apply q).symm
  have lk : ∀ (γ : Ω ≃ₐ[ℚ⟮t⟯] Ω) τ κ, T.LiesOverWithActionFixing γ τ κ {u} → ∃ d, A.N.π d = j γ ∧ ∀ q, A.N.j (κ q) = d * A.N.j q * d⁻¹ := fun γ τ κ v => by
    obtain ⟨y, rfl, rfl, -⟩ := un γ _ _ v
    exact ⟨m y, mρ y, mc y⟩
  exact ⟨⟨G, E, Q, D, M, A, F, xy, fx, io, fun i => hi _ ▸ sw i, cm⟩, j, ⟨T, u, P, ln, lk, τ0, κ0, o0, u0, hi⟩, g⟩
end ProPGrothendieck.FourPuncturedLine.G
