import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part23

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem pi_of (rc : IR.SingleIrreducibleLayer.WeightedBaseCurveCase) : PI := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 _ lx O
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  obtain ⟨N, oN, hN⟩ := exists_isOpen_normalizer_of_layer X.j X.inj (fun e q => (X.ex _).1 (by simp [(X.ex _).2 ⟨q, rfl⟩])) O
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Subgroup N, ∀ e, e ∈ Δ ↔ ∃ x : O, X.j x = e.1 :=
    ⟨(O.toSubgroup.map X.j.toMonoidHom).subgroupOf N, fun e => ⟨fun ⟨x, m, k⟩ => ⟨⟨x, m⟩, k⟩, fun ⟨x, k⟩ => ⟨x.1, x.2, k⟩⟩⟩
  have nΔ : Δ.Normal := ⟨fun d hd e => by
    obtain ⟨x, k⟩ := (hΔ d).1 hd
    obtain ⟨x', k'⟩ := (hN e).1 e.2 x
    exact (hΔ _).2 ⟨x', by rw [k', k]; rfl⟩⟩
  have cΔ : IsClosed (Δ : Set N) := by
    rw [show (Δ : Set N) = Subtype.val ⁻¹' (X.j '' (O : Set P)) from Set.ext fun e => (hΔ e).trans ⟨fun ⟨x, k⟩ => ⟨x.1, x.2, k⟩, fun ⟨x, m, k⟩ => ⟨⟨x, m⟩, k⟩⟩]
    exact (O.isClosed.isCompact.image X.j.continuous).isClosed.preimage continuous_subtype_val
  have pN : Pf N := SO.V.profinite_of_isClosed₃ (Subgroup.isClosed_of_isOpen N oN)
  have pQ : Pf (N ⧸ Δ) := SO.V.profinite_quo Δ cΔ
  obtain ⟨η, hη⟩ := exists_normalizer_quotient_action_on_layer_maps X O N hN Δ hΔ
  obtain ⟨π', hπ⟩ : ∃ π' : N ⧸ Δ →* (Ω ≃ₐ[K] Ω), ∀ e : N, π' e = X.π e :=
    ⟨QuotientGroup.lift Δ (X.π.toMonoidHom.comp N.subtype) fun d hd => ((hΔ d).1 hd).elim fun x k => (X.ex _).2 ⟨x, k⟩, fun _ => rfl⟩
  have cπ : Continuous π' := (QuotientGroup.isQuotientMap_mk Δ).continuous_iff.2 (by
    rw [show π' ∘ QuotientGroup.mk = fun e : N => X.π e from funext hπ]
    exact X.π.continuous.comp continuous_subtype_val)
  have oπ : IsOpen (π'.range : Set (Ω ≃ₐ[K] Ω)) := by
    rw [show (π'.range : Set (Ω ≃ₐ[K] Ω)) = X.π '' (N : Set E) from Set.ext fun s => ⟨by
      rintro ⟨γ, rfl⟩
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective γ
      exact ⟨e, e.2, (hπ e).symm⟩, fun ⟨e, m, k⟩ => ⟨((⟨e, m⟩ : N) : N ⧸ Δ), (hπ _).trans k⟩⟩]
    exact (MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := X.π) (X.π.continuous.isClosedMap.isQuotientMap X.π.continuous X.surj)).isOpenMap _ oN
  have hH : ((Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S}) : Submodule ℂ_[p] (O → ℂ_[p])) : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S} :=
    Set.Subset.antisymm (fun l m => AbsoluteGenusZero.mem_hc_of_mem_span ⟨l, m⟩) Submodule.subset_span
  have key := lx O N Δ _ (fun γ => π' γ) η hN hΔ hH (fun e => congrArg DFunLike.coe (hπ e)) hη
  have nbq : ∀ {R : E → Prop}, (∀ᶠ e in 𝓝 1, R e) → ∀ᶠ γ : N ⧸ Δ in 𝓝 1, ∃ e : N, (e : N ⧸ Δ) = γ ∧ R e.1 := fun {R} nb =>
    mem_of_superset ((QuotientGroup.isOpenMap_coe (N := Δ)).image_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds (x := (1 : N)) nb)) (by
      rintro _ ⟨e, he, rfl⟩
      exact ⟨e, rfl, he⟩)
  have ne : ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S}, l ≠ 0 → Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S}) ≠ ⊥ := fun l hl l0 c =>
    l0 ((Submodule.mem_bot _).1 (c ▸ Submodule.subset_span hl))
  have bk : ∀ (e : N) (y : O), ∃ x : O, X.j y = e * X.j x * e.1⁻¹ ∧ X.j x = e.1⁻¹ * X.j y * e.1⁻¹⁻¹ := fun e y => by
    obtain ⟨x, hx⟩ := (hN (e⁻¹ : N).1).1 (e⁻¹ : N).2 y
    rw [InvMemClass.coe_inv] at hx
    exact ⟨x, by rw [hx]; group, hx⟩
  refine ⟨fun l hl k => ?_, fun x k l hl => ?_⟩
  · by_contra l0
    obtain ⟨Ω', _, _, _, r, C, ε, d, T, ⟨σ, a, ρ, h1, h2, -, ee, e0, rg⟩, inj⟩ := key (ne l hl l0)
    obtain ⟨-, i, -, -⟩ := exists_functional_through_spanning_map ε ee e0 T rg inj 0
    have fx : ∀ᶠ γ : N ⧸ Δ in 𝓝 1, η γ ⟨l, Submodule.subset_span hl⟩ = ⟨l, Submodule.subset_span hl⟩ := (nbq k).mono (by
      rintro _ ⟨e, rfl, he⟩
      refine Subtype.ext (funext fun y => ?_)
      obtain ⟨x, c, -⟩ := bk e y
      exact (hη e _ x y c).trans (he x y c).symm)
    have t0 : T i ⟨l, Submodule.subset_span hl⟩ = 0 := eq_zero_of_eventually_fixed_near_one cπ oπ h1 (fun e => (h2 e).1) rc (fx.mono fun γ hγ =>
      (LinearMap.congr_fun ((h2 γ).2.2 (T i) ⟨i, rfl⟩) _).symm.trans (congrArg (T i) hγ))
    have := inj (a₁ := Pi.single i ⟨l, Submodule.subset_span hl⟩) (a₂ := 0) (by
      show ∑ j, T j ((Pi.single i ⟨l, Submodule.subset_span hl⟩ : Fin d → _) j) = ∑ j, T j ((0 : Fin d → _) j)
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, t0]
      simp)
    have := congrFun this i
    rw [Pi.single_eq_same] at this
    exact l0 (congrArg Subtype.val this)
  · by_contra lx0
    obtain ⟨Ω', _, _, _, r, C, ε, d, T, ⟨σ, a, ρ, h1, h2, -, ee, e0, rg⟩, inj⟩ := key (ne l hl fun c => lx0 (by rw [c]; rfl))
    obtain ⟨L, i, hL, hA⟩ := exists_functional_through_spanning_map ε ee e0 T rg inj ((LinearMap.proj (R := ℂ_[p]) (φ := fun _ : O => ℂ_[p]) x).comp (Submodule.subtype _))
    have L0 : L = 0 := noWeightTwoQuotient_of rc p K Ω Ω' (N ⧸ Δ) r C π' σ a ρ L p2 cπ oπ h1 (fun e => (h2 e).1) ((nbq ((continuous_inv.tendsto' 1 1 inv_one).eventually k)).mono (by
      rintro _ ⟨e, rfl, he⟩ v
      obtain ⟨w, a1, a2⟩ := hA (ρ e) (η e) (h2 e).2.1 (fun i => (h2 e).2.2 (T i) ⟨i, rfl⟩) v
      rw [a1, a2]
      obtain ⟨x', c, c'⟩ := bk e x
      have ev := hη e w x' x c
      have hw := he x' c' w.1 (AbsoluteGenusZero.mem_hc_of_mem_span w)
      show algebraMap ℚ_[p] ℂ_[p] _ * (η e w).1 x = w.1 x
      rw [ev, hw, hπ, ← mul_assoc, ← map_mul, ← PadicInt.coe_mul, map_inv, map_inv, Units.mul_inv]
      simp))
    have := hL ⟨l, Submodule.subset_span hl⟩
    rw [L0] at this
    exact lx0 this.symm
end ProPGrothendieck.MotivicMarkedExtensions.G
