import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical Cardinal
open Filter Module NumberField IsDedekindDomain

section constants
variable {k L : Type} [Field k] [Field L] [Algebra k L] (ι : AlgebraicClosure k →ₐ[k] L)

theorem FiniteRamification₄.mem_range {x : L} (hx : IsAlgebraic k x) : ∃ a, ι a = x := by
  let _ := ι.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) L := .of_algebraMap_eq fun a => (ι.commutes a).symm
  have h : IsIntegral (AlgebraicClosure k) x := hx.isIntegral.tower_top
  exact minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h))

theorem FiniteRamification₄.restrict (γ : L ≃ₐ[k] L) : ∃ σ : Gal k, ∀ a, γ (ι a) = ι (σ a) := by
  let _ := ι.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) L := .of_algebraMap_eq fun a => (ι.commutes a).symm
  exact ⟨γ.restrictNormal _, fun a => (γ.restrictNormal_commutes (AlgebraicClosure k) a).symm⟩

theorem FiniteRamification₄.mem_geo {F : Type} [Field F] [Algebra F L] (γ : L ≃ₐ[F] L) : γ ∈ geo k F L ↔ ∀ a, γ (ι a) = ι a := by
  rw [geo, mem_fixingSubgroup_iff]
  constructor
  · exact fun h a => h _ ((Algebra.IsAlgebraic.isAlgebraic a).algHom ι)
  · intro h x hx
    obtain ⟨a, rfl⟩ := FiniteRamification₄.mem_range ι hx
    exact h a
end constants

section realise
variable {K k F : Type} [Field K] [Field k] [Field F] [Algebra k F] {S : Set (ValuationSubring F)} {X : Ext K}
  {res : Gal k →ₜ* Gal K} (ι : AlgebraicClosure k →ₐ[k] unr k F S) {α : FundamentalGroupOutside k F S →ₜ* X.E}

theorem FiniteRamification₄.over (inj : Function.Injective res) (h : ∀ γ σ, (∀ a, γ (ι a) = ι (σ a)) → X.pr (α γ) = res σ)
    {γ : FundamentalGroupOutside k F S} {τ : Gal k} (hγ : X.pr (α γ) = res τ) (a : AlgebraicClosure k) : γ (ι a) = ι (τ a) := by
  obtain ⟨σ, hσ⟩ := FiniteRamification₄.restrict ι (γ.restrictScalars k)
  obtain rfl : σ = τ := inj ((h γ σ hσ).symm.trans hγ)
  exact hσ a

theorem FiniteRamification₄.geo_onto (inj : Function.Injective res) (hr : ∀ γ, γ ∈ Set.range α ↔ X.pr γ ∈ Set.range res)
    (h : ∀ γ σ, (∀ a, γ (ι a) = ι (σ a)) → X.pr (α γ) = res σ) :
    ∃ f : geo k F (unr k F S) →* X.pr.toMonoidHom.ker, Continuous f ∧ Function.Surjective f ∧ ∀ x, (f x).1 = α x.1 := by
  have hm : ∀ x : geo k F (unr k F S), (α.toMonoidHom.comp (Subgroup.subtype _)) x ∈ X.pr.toMonoidHom.ker := fun x =>
    (h x.1 1 ((FiniteRamification₄.mem_geo ι x.1).1 x.2)).trans (map_one res)
  refine ⟨MonoidHom.codRestrict _ _ hm, (α.continuous.comp continuous_subtype_val).subtype_mk _, ?_, fun _ => rfl⟩
  rintro ⟨y, hy⟩
  have hy' : X.pr y = res 1 := (MonoidHom.mem_ker.1 hy).trans (map_one res).symm
  obtain ⟨x, rfl⟩ := (hr y).2 ⟨1, hy'.symm⟩
  exact ⟨⟨x, (FiniteRamification₄.mem_geo ι x).2 (FiniteRamification₄.over ι inj h hy')⟩, rfl⟩
end realise

theorem FiniteRamification₄.innerOff {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] {Δ : Subgroup A} {Δ' : Subgroup B}
    (α : A →* B) (inj : Function.Injective α) (f : Δ →* Δ') (hc : Continuous f) (hs : Function.Surjective f)
    (hf : ∀ x, (f x).1 = α x.1) {p : ℕ} {γ : A} (h : InnerOff p Δ γ) : InnerOff p Δ' (α γ) := by
  obtain ⟨δ, hδ⟩ := h
  refine ⟨f δ, fun N hN ho hp x y hxy => ?_⟩
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  have := hδ (N.comap f) (hN.comap f) (ho.preimage hc) (by rwa [Subgroup.index_comap_of_surjective _ hs]) x y
    (inj (by rw [map_mul, map_mul, map_inv, ← hf, ← hf, hxy]))
  simpa using this

theorem fr_of (hPt : SectionHasLocalPoints) (hCu : InertiaActsInnerly) (hQ : Q) (hD : D) (hC : ConstExt) : ExtensionFinitelyRamified := by
  intro K F _ _ _ _ ι s hF hg hs X β hX ℓ U hℓ hU
  obtain ⟨g, -, a, b, c, hT, -⟩ := hX.type
  have hcl : IsClosed (X.pr.toMonoidHom.ker : Set X.E) := isClosed_singleton.preimage X.pr.continuous
  obtain ⟨U₀, n, hU₀, hle, hun⟩ := hQ.unram X.E _ g 1 ℓ a b c U hcl hT hℓ hU
  obtain ⟨A, hA, hcu⟩ := hCu K F hF
  have hpre : (U₀.map X.pr.toMonoidHom).comap X.pr.toMonoidHom = U₀ := Subgroup.comap_map_eq_self hle
  have ho : IsOpen (U₀.map X.pr.toMonoidHom : Set (Gal K)) := by
    rw [← (X.pr.continuous.isClosedMap.isQuotientMap X.pr.continuous X.onto).isOpen_preimage]
    rwa [← hpre] at hU₀
  have ho' : IsOpen ((U₀.map X.pr.toMonoidHom ⊓ ⨅ a ∈ A, MulAction.stabilizer (Gal K) a : Subgroup (Gal K)) : Set (Gal K)) := by
    simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact ho.inter (isOpen_biInter_finset fun a _ => stabilizer_isOpen_of_isIntegral a)
  filter_upwards [hD.finite K _ A ho' hA, eventually_gt_atTop n] with p hfin hn hp O hO γ hγ hI
  obtain ⟨hAO, hH⟩ := hfin hp O hO
  obtain ⟨h₁, h₂⟩ := Subgroup.mem_inf.1 (hH _ hI)
  simp only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at h₂
  refine hun p hn hp γ ⟨hγ, by rw [← hpre]; exact h₁⟩ ?_
  have hp0 : (p : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hpO : (p : AlgebraicClosure K)⁻¹ ∉ O := (O.mem_nonunits_iff_or.1 hO).resolve_left hp0
  obtain ⟨v, j, O', hAr, rfl, hin⟩ := hD.inertia K O (by rintro rfl; exact hpO trivial)
  obtain ⟨τ, hτ, hj⟩ := hin _ hI
  obtain ⟨res, hres⟩ := hD.res K v j
  obtain ⟨F', _, _, i, hi⟩ := hC.ex K F (v.adicCompletion K) hF
  obtain ⟨⟨z, hz⟩, -⟩ := hPt K F ι s hF hg hs v j res hres
  obtain ⟨x, hx, -, -, -, ι', α, inj, hr, hpr, -⟩ := hX.loc _ F' i j res z (hD.padic K v).1 hres hi hz
  have hτγ : X.pr γ = res τ := AlgEquiv.ext fun a => j.toRingHom.injective ((hj a).trans (hres.comm τ a).symm)
  obtain ⟨γ, rfl⟩ := (hr γ).2 ⟨τ, hτγ.symm⟩
  obtain ⟨f, hf, hf', hf''⟩ := FiniteRamification₄.geo_onto ι' hres.inj hr hpr
  refine FiniteRamification₄.innerOff α.toMonoidHom inj f hf hf' hf''
    (hcu _ F' i j O' p x ι' γ τ hi hp ?_ hAr (fun a ha => ⟨(hAO a ha).1, ?_, ?_⟩) hx hτ (FiniteRamification₄.over ι' hres.inj hpr hτγ))
  · refine O'.mem_nonunits_iff_or.2 (Or.inr fun h => hpO ?_)
    rw [ValuationSubring.mem_comap, map_inv₀, map_natCast]
    exact h
  · rw [← map_inv₀]
    exact (hAO a ha).2
  · rw [← hj, h₂ a ha]

end SectionsAndComplements.FunctionField₂
