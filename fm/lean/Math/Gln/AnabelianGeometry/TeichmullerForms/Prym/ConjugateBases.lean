import Gln.AnabelianGeometry.TeichmullerForms.Prym.ZeroSums

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity RiemannSurface TorusMaps Siegel Module

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ τ' : Matrix ι ι ℂ} {F F' : Type} [Field F] [Algebra ℂ F]
  [IsFunctionField ℂ F] [Field F'] [Algebra ℂ F'] [IsFunctionField ℂ F'] {c : ℕ} {x : F} {u : ι → F}
  {φ : Place ℂ F → ι → ℂ} {σ : ℂ ≃+* ℂ} {ε : F ≃+* F'} {Φ : Torus τ ≃+ Torus τ'}

theorem IsNormalised.exists_conj (h : IsNormalised c x u τ) (hφ : IsAbelMap x u τ φ) (hε : IsSemilinear σ ε)
    (hτ' : τ' ∈ upperHalfSpace ι) (hΦ : IsConjugation σ Φ) :
    ∃ (u' : ι → F') (φ' : Place ℂ F' → ι → ℂ), IsNormalised c (ε x) u' τ' ∧ IsAbelMap (ε x) u' τ' φ' ∧
      ∀ v, (φ' (hε.points v) : Torus τ') = Φ (φ v) := by
  classical
  obtain ⟨m, J, _, f, f', hm, hf, hf', hΦ⟩ := hΦ
  obtain ⟨φ', hφ'⟩ : ∃ φ' : Place ℂ F' → ι → ℂ, ∀ v, (φ' (hε.points v) : Torus τ') = Φ (φ v) :=
    ⟨fun w => (Φ (φ (hε.points.symm w))).out, by simp⟩
  choose l hl hu using isAbelMap_iff.1 hφ
  obtain ⟨g, hg⟩ := exists_hasCoordinates hf fun v => ⟨_, hl v⟩
  choose l' hl' using (hg.conj (φ' := fun w => (φ' w : Torus τ')) hε hf hΦ hφ').exists_isLift hτ' hf'
  have hx := hε.transcendental h.transcendental
  obtain ⟨u', hol, hu'⟩ := exists_differentials hτ' hx hl'
  have abel : IsAbelMap (ε x) u' τ' φ' := isAbelMap_iff.2 fun v => ⟨_, hl' v, hu' v⟩
  refine ⟨u', φ', ⟨hτ', hx, hol, ⟨_, abel⟩, ?_⟩, abel, hφ'⟩
  obtain ⟨j, hj⟩ := hf.free 0
  obtain ⟨r, hr⟩ := hΦ 0 0 (by simp)
  obtain ⟨κ, hκ⟩ := (gram_iff_zeroSum h.mem hl hu hm (hf.isThetaFunction j) (fun H => hj (by simp [H])) c).1 h.gram
  refine (gram_iff_zeroSum hτ' hl' hu' hm (hf'.isThetaFunction j) (fun H => hj (by simpa [H] using hr j)) c).2
    ⟨Φ κ, fun a' Z hZ => ?_⟩
  obtain ⟨Z, rfl⟩ := Multiset.map_surjective_of_surjective hε.points.surjective Z
  obtain ⟨a, ha⟩ : ∃ a : ι → ℂ, Φ a = a' := (Φ.surjective.comp QuotientAddGroup.mk_surjective) _
  have := hκ a Z fun v => by
    rw [← order_conj hε hf hΦ (fun v => by rw [map_sub, ha, hφ']) hf' (fun v => ⟨_, (hl v).sub a⟩)
      ((hl v).sub a) ((hl' _).sub a') j, hZ, Multiset.count_map_eq_count' _ _ hε.points.injective]
  simpa only [map_add, map_nsmul, map_multiset_sum, Multiset.map_map, Function.comp_def, hφ', ha] using
    congrArg Φ this

variable {G : Type} [Group G] {Λ : Subgroup G} [MulSemiringAction G F] [SMulCommClass G ℂ F]
  [MulSemiringAction G F'] [SMulCommClass G ℂ F']

theorem IsPrymBasis.exists_conj (h : IsPrymBasis Λ c x u τ) (hc : 0 < c) (hφ : IsAbelMap x u τ φ)
    (hε : IsSemilinear σ ε) (hG : ∀ (γ : G) f, ε (γ • f) = γ • ε f) (hτ' : τ' ∈ upperHalfSpace ι)
    (hΦ : IsConjugation σ Φ) :
    ∃ (u' : ι → F') (φ' : Place ℂ F' → ι → ℂ), IsPrymBasis Λ c (ε x) u' τ' ∧ IsAbelMap (ε x) u' τ' φ' ∧
      ∀ v, (φ' (hε.points v) : Torus τ') = Φ (φ v) := by
  obtain ⟨u', φ', h', abel, hφ'⟩ := h.toIsNormalised.exists_conj hφ hε hτ' hΦ
  have inv (γ : G) : γ • ε x = ε x := by rw [← hG, h.invariant]
  refine ⟨u', φ', ⟨h', inv, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩, abel, hφ'⟩
  · refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
      ⟨h'.holomorphic i, (mem_prymPart Λ).2 fun γ hγ => ?_⟩)
    have comm (γ : G) (v : Place ℂ F) : (hε.points v).comap (MulSemiringAction.toAlgEquiv ℂ F' γ).toAlgHom =
        hε.points (v.comap (MulSemiringAction.toAlgEquiv ℂ F γ).toAlgHom) := by
      refine Place.ext (SetLike.ext (ε.surjective.forall.2 fun f => ?_))
      change γ • ε f ∈ (hε.points v).ring ↔ _
      rw [← hG, hε.mem_points, hε.mem_points]
      rfl
    have := (sum_eq_zero_iff h.mem h.transcendental hφ h.holomorphic (.range (Nat.card G))
      (fun j => MulSemiringAction.toAlgEquiv ℂ F (γ ^ j)) fun j => h.invariant _).1
      fun i => (mem_prymPart Λ).1 (h.span_eq.le (Submodule.subset_span ⟨i, rfl⟩)).2 γ hγ
    refine (sum_eq_zero_iff hτ' h'.transcendental abel h'.holomorphic (.range (Nat.card G))
      (fun j => MulSemiringAction.toAlgEquiv ℂ F' (γ ^ j)) fun j => inv _).2
      (hε.points.surjective.forall₂.2 fun v w => ?_) i
    simp only [comm, hφ', ← map_sum, this v w]
  · have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i => ε (u i))
    rw [finrank_span_eq_card (h'.linearIndependent hc)]
    refine le_trans (Submodule.finrank_mono ?_) (finrank_range_le_card (R := ℂ) fun i => ε (u i))
    rintro f ⟨h₁, h₂⟩
    obtain ⟨f, rfl⟩ := ε.surjective f
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 <| h.span_eq.ge
      ⟨(hε.mem_sections x f).1 h₁, (mem_prymPart Λ).2 fun γ hγ =>
        ε.injective (by simpa only [map_sum, hG, map_zero] using (mem_prymPart Λ).1 h₂ γ hγ)⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun i => σ (a i), by simp [hε.map_smul]⟩

end MainClauses.AnabelianReciprocity.Forms.Prym
