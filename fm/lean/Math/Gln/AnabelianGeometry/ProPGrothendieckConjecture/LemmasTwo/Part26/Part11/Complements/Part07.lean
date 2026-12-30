import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Complements.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part36
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
open Module Multiplicative Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem complements_lemma1 (pw : MotivicMarkedExtensions.X.CompleteCurveWeights) : MultiplierSizeStatement := by
  intro p _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π a b _ x hg pa lm μ hb Tf U hU
  obtain ⟨cμ, hμ⟩ := hb
  have : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  obtain ⟨k, ks, kc⟩ := k_act x
  let O : OpenSubgroup P := ⊤
  obtain ⟨N, Δ, nΔ, H, ϖ, ηH, h1, h2, h3, h4, h5⟩ := k_dat (p := p) x O
  have tN : ∀ e, e ∈ N := fun e => (h1 e).2 fun y => ⟨⟨k e y.1, OpenSubgroup.mem_top _⟩, ks e y.1⟩
  have hH : ∀ l, l ∈ H ↔ Continuous l ∧ ∀ y w, l (y * w) = l y + l w := fun l => by
    rw [← SetLike.mem_coe, h3]
    exact ⟨fun ⟨c, d, _⟩ => ⟨c, d⟩, fun ⟨c, d⟩ => ⟨c, d, fun w hw => by
      obtain rfl : w = 1 := Subtype.ext (by simpa using hw)
      simpa using d 1 1⟩⟩
  let tt : P →* O := { toFun := fun y => ⟨y, OpenSubgroup.mem_top y⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have ct : Continuous tt := continuous_id.subtype_mk _
  have gen : ∀ V : Subgroup O, IsClosed (V : Set O) → (∀ i, (tt ∘ a) i ∈ V) → (∀ i, (tt ∘ b) i ∈ V) → ∀ y, y ∈ V := fun V cV ha hb y =>
    k_gen pa (V.comap tt) (cV.preimage ct) ha hb (fun i => i.elim0) y.1
  have du : ∀ u v : Fin (h + 1) → ℤ_[p], ∃ l : O →* Multiplicative ℤ_[p], Continuous l ∧ (∀ i, l ((tt ∘ a) i) = ofAdd (u i)) ∧ ∀ i, l ((tt ∘ b) i) = ofAdd (v i) := fun u v =>
    let ⟨l, c, l1, l2⟩ := exists_padic_hom_map_generators pa hg u v
    ⟨l.comp (SubgroupClass.subtype O), c.comp continuous_subtype_val, l1, l2⟩
  have H0 : H ≠ ⊥ := (exists_algebraic_eigenvalues_mul_eq_one (tt ∘ a) (tt ∘ b) gen du H hH 1 (.id _) (.id _) continuous_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) 1 (fun l m _ _ => by simp [om])).1
  obtain ⟨D, F, _, _, _, _, _, _, f, r, C, σ, a', ρ, S, cf, of, rS, m1, m2⟩ := lm O
  rw [← m_hc, ← h3] at rS
  rcases r with _ | r
  · exact absurd (eq_bot_iff.2 fun l m => (rS.ge m).elim fun v w => w.symm.trans ((congrArg S (Subsingleton.elim v 0)).trans S.map_zero)) H0
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  have : ∀ i, Module.Finite ℂ_[p] (Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))))) := fun i => by
    obtain ⟨_, z, -, -, b2⟩ := AbsoluteGenusZero.completeCurveMapsFreeValues_holds p κ F (C i) ⟨(IsAlgClosed.lift : κ →ₐ[ℚ] PadicAlgCl p).toRingHom⟩ (m1 i).1
    exact .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] z ∘ₗ Submodule.subtype _) fun u v e => Subtype.ext (b2.injOn (AbsoluteGenusZero.mem_hc_of_mem_span u) (AbsoluteGenusZero.mem_hc_of_mem_span v) e)
  obtain ⟨ι, γ, g1, g2⟩ := pw p K κ F D r C (π.comp f) σ a' ρ Tf (x.2.2.1.comp cf) (m_op x of) m1 (fun e => (m2 e).1) _ (((x.2.2.1.comp cf).tendsto' 1 1 (map_one (π.comp f))).eventually hU)
  refine ⟨ι, γ, g1, fun τ hτ => ?_⟩
  obtain ⟨d, eU, k1, k2⟩ := g2 τ hτ
  refine ⟨π (f d), eU, k1, ?_⟩
  let e : N := ⟨f d, tN _⟩
  obtain ⟨-, α, α', a1, a2, a3⟩ := exists_algebraic_eigenvalues_mul_eq_one (tt ∘ a) (tt ∘ b) gen du H hH (ηH e) (tt.comp ((k e.1).toMonoidHom.comp (SubgroupClass.subtype O))) (tt.comp ((k e.1⁻¹).toMonoidHom.comp (SubgroupClass.subtype O)))
    (ct.comp (kc.comp (continuous_const.prodMk continuous_subtype_val))) (fun y => Subtype.ext (by simp [tt])) (fun y => Subtype.ext (by simp [tt]))
    (fun l y => h5 e l y _ (ks e.1 y.1)) (μ (π e.1)) (fun l m cl cm => hμ e.1 (k e.1) (ks e.1) (l.comp tt) (m.comp tt) (cl.comp ct) (cm.comp ct))
  let S' := S.codRestrict H fun v => rS.le ⟨v, rfl⟩
  have ss : Surjective S' := fun l => (rS.ge l.2).imp fun _ => Subtype.ext
  have := Module.Finite.of_surjective S' ss
  have se : ∀ v, S' (ρ d v) = ηH e (S' v) := fun v => Subtype.ext (funext fun y => by
    obtain ⟨z, u, w⟩ := (m2 d).2 (tt (k (f d)⁻¹ y))
    obtain rfl : z = y := Subtype.ext (x.2.1 (u.trans ((congrArg (_ * · * _) (ks _ _)).trans (by group))))
    exact (w v).trans (h5 e (S' v) _ z u).symm)
  have tr : ∀ ν : ℂ_[p], (ηH e).HasEigenvalue ν → (ρ d).HasEigenvalue ν := fun ν => by
    simp only [End.hasEigenvalue_iff, End.eigenspace_def, Ne, LinearMap.ker_eq_bot, LinearMap.injective_iff_surjective]
    exact mt fun o => ss.forall.2 fun v => (o v).elim fun w q => ⟨S' w, by simpa [se] using congrArg S' q⟩
  have a4 := congrArg (fun w => ‖ι w‖) a3
  simp only [map_mul, norm_mul, map_one, norm_one] at a4
  exact X.le_of_sq_mul_le_one_of_mul_mul_eq_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (k2 α (tr _ a1)) (k2 α' (tr _ a2)) a4
end ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
