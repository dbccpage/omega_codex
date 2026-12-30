import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part22.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
theorem markedExtension_of_curve_over_closed_constants {p : ℕ} [Fact p.Prime] {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [CharZero K] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    (j : P →ₜ* E) (π : E →ₜ* (Ω ≃ₐ[K] Ω)) (ji : Function.Injective j) (πs : Function.Surjective π) (kr : π.toMonoidHom.ker = j.toMonoidHom.range)
    (D : FunctionFieldGaloisData) [Algebra K D.Ω] {A : IntermediateField K D.Ω} [Algebra.IsAlgebraic A D.Ω] {C : Set (ValuationSubring A)} (θ : Ω →ₐ[K] D.Ω) (h : ProPGrothendieck.Ge A →* P) (i : (D.Ω ≃ₐ[A] D.Ω) →* E)
    (hA : ∀ z, z ∈ A ↔ ∃ y, algebraMap D.L D.Ω y = z) (al : ∀ z, IsAlgebraic K z ↔ ∃ c, algebraMap D.M D.Ω (algebraMap D.k D.M c) = z)
    (ψ : D.H ≃* ProPGrothendieck.Ge A) (ψc : Continuous ψ) (ψ1 : ∀ γ x, (ψ γ).1 x = γ x) (S : Finset (Place D.k D.M))
    (hS : ∀ (O : ValuationSubring D.Ω) (V : Place D.k D.M), O.comap (algebraMap D.M D.Ω) = V.1 → (O.comap (algebraMap A D.Ω) ∈ C ↔ V ∈ S))
    (nu : ∀ γ, ψ γ ∈ ProPGrothendieck.MaxProPUnramifiedKernel A C p ↔ FixesMaxProPUnramifiedExtension p S γ) (hin : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → ∀ s : ProPGrothendieck.Ge A, (∀ z, z ∈ V ↔ s.1 z ∈ V) ↔ ∀ x ∈ V, V.valuation (s.1 x - x) < 1)
    (hc : Continuous h) (hs : Function.Surjective h) (hk : h.ker = ProPGrothendieck.NuS A C {p}) (nc : ∃ x y : ProPGrothendieck.Ge A, x * y * x⁻¹ * y⁻¹ ∉ ProPGrothendieck.NuS A C {p})
    (is : Function.Surjective i) (ij : ∀ s, j (h s) = i s.1) (iθ : ∀ s y, θ (π (i s) y) = s (θ y))
    (n1 : {H | ∃ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V ∧ H = h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1}} ≠ {{1}}) :
    ∃ (g n : ℕ) (X : Mx (cy p K Ω) g (n + 1) P E), 2 ≤ 2 * g + n ∧ X.j = j ∧ X.π = π ∧
      CuspGroups₄ X.S = {H | ∃ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V ∧ H = h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1}} := by
  classical
  have : IsAlgClosed D.Ω := IsAlgClosure.isAlgClosed (R := D.M)
  have : Infinite (Place D.k D.M) := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.infinite_places
  have tw := IsScalarTower.algebraMap_apply D.L D.M D.Ω
  set π' : D.H →* P := h.comp ψ.toMonoidHom with hπ'
  have hπ : Grp p S π' := ⟨hc.comp ψc, hs.comp ψ.surjective, fun γ => by
    rw [← nu, ← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out, ← hk]
    rfl⟩
  obtain ⟨⟨ε, hε⟩, -, gx⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p D.k D.M D.Ω S
  replace gx := (gx P π' hπ).2 ε hε
  have ov := fun V => (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p D.k D.M D.Ω ε V hε).1
  have iv : ∀ (O : ValuationSubring D.Ω) (V : Place D.k D.M), O.comap (algebraMap D.M D.Ω) = V.1 → ∀ δ : D.H,
      (∀ x ∈ O, O.valuation ((ψ δ).1 x - x) < 1) ↔ Ine V O δ := fun O V e δ => by
    rw [← hin O ((AbsoluteGenusZero.pl_iff_exists_place_comap_eq al O).2 ⟨V, e⟩)]
    simp only [ψ1]
    exact (and_iff_right e).symm
  have im : ∀ (O : ValuationSubring D.Ω) (V : Place D.k D.M), O.comap (algebraMap D.M D.Ω) = V.1 →
      h '' {s | ∀ x ∈ O, O.valuation (s.1 x - x) < 1} = π' '' {δ | Ine V O δ} := fun O V e => Set.ext fun q => ⟨by
      rintro ⟨s, m, rfl⟩
      exact ⟨ψ.symm s, (iv O V e _).1 (by rwa [ψ.apply_symm_apply]), congrArg h (ψ.apply_symm_apply s)⟩, by
      rintro ⟨δ, m, rfl⟩
      exact ⟨ψ δ, (iv O V e δ).2 m, rfl⟩⟩
  have i1 : ∀ (O : ValuationSubring D.Ω) (V : Place D.k D.M), O.comap (algebraMap D.M D.Ω) = V.1 → V ∉ S → π' '' {δ | Ine V O δ} = {1} := fun O V e hV =>
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, ⟨e, fun _ => Iff.rfl⟩, map_one _⟩, by
      rintro _ ⟨δ, hδ, rfl⟩
      exact (hπ.2.2 _).2 fun U _ _ _ hU => hU V O δ hV hδ⟩
  have Sne : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    refine n1 (Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩)
    · obtain ⟨V, -⟩ := Infinite.exists_notMem_finset S
      obtain ⟨O, e⟩ := ov V
      exact ⟨O, (AbsoluteGenusZero.pl_iff_exists_place_comap_eq al O).2 ⟨V, e⟩, ((im O V e).trans (i1 O V e (by simp [h0]))).symm⟩
    · rintro _ ⟨O, hO, rfl⟩
      obtain ⟨V, e⟩ := (AbsoluteGenusZero.pl_iff_exists_place_comap_eq al O).1 hO
      exact (im O V e).trans (i1 O V e (by simp [h0]))
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by have := Sne.card_pos; omega⟩
  let b : Fin (n + 1) → Place D.k D.M := fun a => ((Finset.equivFinOfCardEq hn).symm a).1
  have bi : Function.Injective b := Subtype.val_injective.comp (Equiv.injective _)
  have mS : ∀ V, V ∈ S ↔ ∃ a, b a = V := fun V => ⟨fun m => ⟨Finset.equivFinOfCardEq hn ⟨V, m⟩, by simp [b]⟩, by
    rintro ⟨a, rfl⟩
    exact ((Finset.equivFinOfCardEq hn).symm a).2⟩
  have : ∀ a, ∃ ν, AbsoluteGrothendieck.CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε (b a) ν := fun a => by
    obtain ⟨O, o⟩ := ov (b a)
    obtain ⟨ν, hν⟩ := gx _ O o
    exact ⟨ν, O, hν⟩
  choose ν ν1 using this
  obtain ⟨g, T, -, t2, -⟩ := exists_system_cusps_isConj_and_eq (x := fun a => π' (ν a)) hε hπ ⟨bi, mS, fun a => ⟨_, ν1 a, .refl _⟩⟩ 0
  have st : ∀ (γ : D.G) V V', carriesPlace₅ γ V V' → V ∈ S → V' ∈ S := fun γ V V' t m => by
    obtain ⟨O, e⟩ := ov V
    obtain ⟨O', e'⟩ := ov V'
    refine (hS O' V' e').1 ?_
    have : O'.comap (algebraMap A D.Ω) = O.comap (algebraMap A D.Ω) := by
      ext z
      obtain ⟨y, hy⟩ := (hA _).1 z.2
      show z.1 ∈ O' ↔ z.1 ∈ O
      rw [← hy, tw]
      exact (SetLike.ext_iff.1 e' _).trans ((t _ _ (by rw [← tw, γ.commutes])).symm.trans (SetLike.ext_iff.1 e _).symm)
    rw [this]
    exact (hS O V e).2 m
  have i2 : ∀ {V O μ} a q, NuO p ε V O μ → q * T.c a (ofAdd 1) * q⁻¹ = π' μ → π' '' {δ | Ine V O δ} = Set.range fun t => q * T.c a t * q⁻¹ := fun a q hμ e =>
    AbsoluteGenusZero.image_inertia_eq_range_oneParameter T.pro hπ.1 hε hμ ((MulAut.conj q).toMonoidHom.comp (T.c a).toMonoidHom) (show Continuous fun t => q * T.c a t * q⁻¹ by fun_prop) e
  refine ⟨g, n, ⟨T, j, π, ji, πs, fun e => SetLike.ext_iff.1 kr e, is.forall.2 fun s σ hh =>
    conj_cusps_cupForm_cyclotomicCharacter (j := j.toMonoidHom) (π := π.toMonoidHom) ji θ hA ψ1 hε hπ ⟨bi, mS, fun a => ⟨_, ν1 a, t2 a⟩⟩ st ij iθ s σ hh⟩, ?_, rfl, rfl, Set.ext fun H => ⟨?_, ?_⟩⟩
  · obtain ⟨x, y, o⟩ := nc
    have := MarkedSurfaceGroups.three_le_two_mul_genus_add_of_noncomm T (u := h x) (v := h y) fun e => o (by
      rw [← hk, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
      exact e)
    omega
  · rintro (rfl | ⟨a, q, rfl⟩)
    · obtain ⟨V, hV⟩ := Infinite.exists_notMem_finset S
      obtain ⟨O, e⟩ := ov V
      exact ⟨O, (AbsoluteGenusZero.pl_iff_exists_place_comap_eq al O).2 ⟨_, e⟩, ((im O _ e).trans (i1 O _ e hV)).symm⟩
    · obtain ⟨O, hO⟩ := ν1 a
      obtain ⟨w, hw⟩ := isConj_iff.1 (t2 a)
      obtain ⟨d, hd⟩ := hπ.2.1 (q * w)
      obtain ⟨O', hO'⟩ := AbsoluteGenusZero.exists_nuO_conj hO d
      refine ⟨O', (AbsoluteGenusZero.pl_iff_exists_place_comap_eq al O').2 ⟨_, hO'.1.1⟩, ((im O' _ hO'.1.1).trans (i2 a q hO' ?_)).symm⟩
      rw [map_mul, map_mul, map_inv, hd, ← hw]
      group
  · rintro ⟨O, hO, rfl⟩
    obtain ⟨V, e⟩ := (AbsoluteGenusZero.pl_iff_exists_place_comap_eq al O).1 hO
    rw [im O V e]
    by_cases hV : V ∈ S
    · obtain ⟨a, rfl⟩ := (mS _).1 hV
      obtain ⟨μ, hμ⟩ := gx _ O e
      have := isConj_cyclotomic_map_conj_inertia_generator (γ := 1) (δ := μ) T.pro hπ.1 hε ⟨O, hμ⟩ (ν1 a) (fun z z' e => by rw [(algebraMap D.M D.Ω).injective e]) (by simp) _ (t2 a)
      rw [map_one] at this
      obtain ⟨q, hq⟩ := isConj_iff.1 this
      exact .inr ⟨a, q, i2 a q hμ hq⟩
    · exact .inl (i1 O V e hV)
end ProPGrothendieck.MotivicMarkedExtensions
