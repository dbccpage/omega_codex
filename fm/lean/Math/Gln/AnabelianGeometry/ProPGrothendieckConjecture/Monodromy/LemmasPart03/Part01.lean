import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part36
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Combination

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E.B
open Filter Topology Function Module Polynomial Multiplicative ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
theorem monodromy_lemma_of_complex_embedding (io : ∀ (p : ℕ) [Fact p.Prime], Nonempty (PadicAlgCl p →+* ℂ)) (xa : X.EtaNormClaim) : SecondHomologyCyclotomicVariant := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π p2 x pz wh g a b hg pa
  obtain ⟨μ, ⟨cμ, hμ⟩, hi⟩ := exists_secondHomology_character x p2 hg pa
  refine ⟨μ, ⟨cμ, hμ⟩, xa p K κ μ p2 cμ (hi wh) fun Tf U hU => ?_⟩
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
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  obtain ⟨c, pz⟩ := pz O Tf _ (x.2.2.1.tendsto' 1 1 π.map_one hU)
  obtain ⟨s, hs, ci⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually (c.eventually_all.2 fun z _ => eventually_norm_le_one_of_isAlgebraic (isAlgebraic_int_of_algebraic_closure K z))).exists
  have := Fact.mk hs
  let ι := (IsAlgClosed.lift : κ →ₐ[ℚ] PadicAlgCl s).toRingHom
  obtain ⟨γ, q, q1, -, n, pz⟩ := pz ((CurveTowers.G.abvValuationSubring (NormedField.toAbsoluteValue (PadicAlgCl s)) fun a b => IsUltrametricDist.norm_add_le_max a b).comap ι) (fun o => (show ‖ι (s : κ)⁻¹‖ ≤ 1 from o.ge trivial).not_gt (by
    rw [map_inv₀, map_natCast, ← map_natCast (algebraMap ℚ_[s] _), norm_inv, norm_algebraMap', Padic.norm_p, inv_inv]; exact_mod_cast hs.one_lt)) fun z m => ci z m this ι
  obtain ⟨ι⟩ := io p
  replace n : X.nm ι (cyclotomicCharacter κ p γ) = q := by simp [X.nm, n]
  refine ⟨ι, γ, n ▸ Nat.one_lt_cast.2 q1, fun τ hτ => ?_⟩
  obtain ⟨d, eU, k1, k2⟩ := pz τ hτ
  refine ⟨π d, eU, k1, ?_⟩
  let e : N := ⟨d, tN _⟩
  obtain ⟨-, α, α', a1, a2, a3⟩ := exists_algebraic_eigenvalues_mul_eq_one (tt ∘ a) (tt ∘ b) gen du H hH (ηH e) (tt.comp ((k e.1).toMonoidHom.comp (SubgroupClass.subtype O))) (tt.comp ((k e.1⁻¹).toMonoidHom.comp (SubgroupClass.subtype O)))
    (ct.comp (kc.comp (continuous_const.prodMk continuous_subtype_val))) (fun y => Subtype.ext (by simp [tt])) (fun y => Subtype.ext (by simp [tt]))
    (fun l y => h5 e l y _ (ks e.1 y.1)) (μ (π e.1)) (fun l m cl cm => hμ e.1 (k e.1) (ks e.1) (l.comp tt) (m.comp tt) (cl.comp ct) (cm.comp ct))
  have k3 (β : PadicAlgCl p) (o : (ηH e).HasEigenvalue β) : ‖ι β‖ ^ 2 * X.nm ι (cyclotomicCharacter κ p γ) ≤ 1 := (k2 _ (o.exists_hasEigenvector.elim fun l o => ⟨l, (h3.trans (m_hc O)).le l.2, fun w => o.2 (Subtype.ext w), fun x y w => (h5 e l x y w).symm.trans (congrArg (·.1 y) o.apply_eq_smul)⟩)).elim fun β' o => by
    rw [n, (algebraMap (PadicAlgCl p) ℂ_[p]).injective (a₁ := β) (a₂ := β') o.1]; exact (o.2 ι).le
  have a4 := congrArg (fun w => ‖ι w‖) a3
  simp only [map_mul, norm_mul, map_one, norm_one] at a4
  exact X.le_of_sq_mul_le_one_of_mul_mul_eq_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (k3 α a1) (k3 α' a2) a4
end ProPGrothendieck.MonodromyTensorLemmas.E.B
