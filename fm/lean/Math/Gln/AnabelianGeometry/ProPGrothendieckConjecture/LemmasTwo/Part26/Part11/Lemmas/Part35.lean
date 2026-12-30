import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part36

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Module Multiplicative Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem complements_lemma1 (pw : MotivicMarkedExtensions.X.CompleteCurveWeights) : MultiplierLarge := by
  intro p _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π a b _ x hg pa lm μ hb Tf U hU
  obtain ⟨cμ, hμ⟩ := hb
  have : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  obtain ⟨k, ks, kc⟩ := k_act x
  let O : OpenSubgroup P := ⊤
  obtain ⟨N, Δ, nΔ, H, ϖ, ηH, h1, h2, h3, h4, h5⟩ := k_dat (p := p) x O
  have tN : ∀ e, e ∈ N := fun e => (h1 e).2 fun y => ⟨⟨k e y.1, OpenSubgroup.mem_top _⟩, ks e y.1⟩
  have pN : Pf N := SO.V.profinite_of_isClosed₃ (by rw [show (N : Set E) = Set.univ from Set.eq_univ_of_forall tN]; exact isClosed_univ)
  have cΔ : IsClosed (Δ : Set N) := by
    rw [show (Δ : Set N) = Subtype.val ⁻¹' (j '' (O : Set P)) from Set.ext fun e => (h2 e).trans ⟨fun ⟨y, w⟩ => ⟨y.1, y.2, w⟩, fun ⟨y, m, w⟩ => ⟨⟨y, m⟩, w⟩⟩]
    exact (O.isClosed.isCompact.image x.1).isClosed.preimage continuous_subtype_val
  have pQ : Pf (N ⧸ Δ) := SO.V.profinite_quo Δ cΔ
  obtain ⟨π', hπ⟩ : ∃ π' : N ⧸ Δ →* (κ ≃ₐ[K] κ), ∀ e : N, π' e = π e :=
    ⟨QuotientGroup.lift Δ (π.comp N.subtype) fun d hd => ((h2 d).1 hd).elim fun y w => x.2.2.2.2.ge ⟨y, w⟩, fun _ => rfl⟩
  have cπ : Continuous π' := (QuotientGroup.isQuotientMap_mk Δ).continuous_iff.2 (by
    rw [show π' ∘ QuotientGroup.mk = fun e : N => π e from funext hπ]
    exact x.2.2.1.comp continuous_subtype_val)
  have oπ : IsOpen (π'.range : Set (κ ≃ₐ[K] κ)) := by
    rw [show (π'.range : Set (κ ≃ₐ[K] κ)) = Set.univ from Set.eq_univ_of_forall fun s => let ⟨e, he⟩ := x.2.2.2.1 s; ⟨((⟨e, tN e⟩ : N) : N ⧸ Δ), (hπ _).trans he⟩]
    exact isOpen_univ
  have hϖ : ∀ γ, ϖ γ = π' γ := fun γ => by obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective γ; rw [h4, hπ]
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
  obtain ⟨Ω', _, _, _, r, C, ε, d, T', ⟨σ, a', ρ, m1, m2, -, -, e0, rg⟩, inj⟩ := lm O N Δ H ϖ ηH h1 h2 h3 h4 h5 H0
  rcases r with _ | r
  · exact absurd (LinearMap.ext fun v => funext fun i => i.elim0) e0
  rcases d with _ | d
  · exact absurd (LinearMap.range_eq_bot.1 (rg.trans (iSup₂_eq_bot.2 (by rintro _ ⟨i, -⟩; exact i.elim0)))) e0
  have s1 : ∀ y, ∑ i, T' i ((Pi.single 0 y : Fin (d + 1) → H) i) = T' 0 y := fun y => by
    rw [Finset.sum_eq_single 0 (fun b _ n => by rw [Pi.single_eq_of_ne n, map_zero]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  have ti : Injective (T' 0) := fun y w e => Pi.single_injective 0 (inj (show (∑ i, T' i ((Pi.single 0 y : Fin (d + 1) → H) i)) = ∑ i, T' i ((Pi.single 0 w : Fin (d + 1) → H) i) by rw [s1, s1, e]))
  have im := (QuotientGroup.isOpenMap_coe (N := Δ)).image_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds (x := (1 : N))
    ((Continuous.tendsto' (f := fun e => π e) x.2.2.1 1 1 (map_one π)).eventually hU))
  obtain ⟨ι, γ, g1, g2⟩ := pw p K κ Ω' (N ⧸ Δ) r C π' σ a' ρ Tf cπ oπ m1 (fun e => hϖ e ▸ (m2 e).1) _ im
  refine ⟨ι, γ, g1, fun τ hτ => ?_⟩
  obtain ⟨_, ⟨e, eU, rfl⟩, k1, k2⟩ := g2 τ hτ
  refine ⟨π e.1, eU, by rw [← hπ]; exact k1, ?_⟩
  obtain ⟨-, α, α', a1, a2, a3⟩ := exists_algebraic_eigenvalues_mul_eq_one (tt ∘ a) (tt ∘ b) gen du H hH (ηH e) (tt.comp ((k e.1).toMonoidHom.comp (SubgroupClass.subtype O))) (tt.comp ((k e.1⁻¹).toMonoidHom.comp (SubgroupClass.subtype O)))
    (ct.comp (kc.comp (continuous_const.prodMk continuous_subtype_val))) (fun y => Subtype.ext (by simp [tt])) (fun y => Subtype.ext (by simp [tt]))
    (fun l y => h5 e l y _ (ks e.1 y.1)) (μ (π e.1)) (fun l m cl cm => hμ e.1 (k e.1) (ks e.1) (l.comp tt) (m.comp tt) (cl.comp ct) (cm.comp ct))
  have tr : ∀ ν : ℂ_[p], (ηH e).HasEigenvalue ν → (ρ e).HasEigenvalue ν := fun ν hν => by
    obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
    exact End.hasEigenvalue_of_hasEigenvector (x := T' 0 v) ⟨End.mem_eigenspace_iff.2 (by
      rw [← LinearMap.comp_apply, ← (m2 e).2.2 _ ⟨0, rfl⟩, LinearMap.comp_apply, hv.apply_eq_smul, map_smul]), fun o => hv.2 (ti (o.trans (map_zero _).symm))⟩
  have a4 := congrArg (fun w => ‖ι w‖) a3
  simp only [map_mul, norm_mul, map_one, norm_one] at a4
  exact X.le_of_sq_mul_le_one_of_mul_mul_eq_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (k2 α (tr _ a1)) (k2 α' (tr _ a2)) a4
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
