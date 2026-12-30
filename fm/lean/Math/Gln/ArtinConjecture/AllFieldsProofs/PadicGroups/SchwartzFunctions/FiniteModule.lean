import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.SchwartzFunctions.FiniteModuleStatement
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter
noncomputable section
namespace ArtinAllFieldsLemmas.SchwartzFiniteModule
open ArtinAllFieldsProofs.P3_11

variable {G : Type} [Group G] [TopologicalSpace G] {O V M : Type} [CommRing O] [AddCommGroup V] [Module O V]
  [AddCommGroup M] [Module O M]

variable (M) in
def sLin (J : Subgroup G) (σ : Representation O J V) (v : V) (t : G) (l : ℕ) (Ω : Set G) :
    (G → M) →ₗ[O] (G → V ⊗[O] M) where
  toFun φ := SchwartzLifting.s J σ v t l Ω φ
  map_add' φ ψ := by
    funext x
    simp only [SchwartzLifting.s, Pi.add_apply]
    split_ifs with h
    · rw [TensorProduct.tmul_add, map_add]
    · rw [add_zero]
  map_smul' c φ := by
    funext x
    simp only [SchwartzLifting.s, Pi.smul_apply, RingHom.id_apply]
    split_ifs with h
    · rw [TensorProduct.tmul_smul, map_smul]
    · rw [smul_zero]

theorem lift_ev [IsTopologicalGroup G] [T2Space G] (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] O]
    (hs : LiftWellDefinedSection) (hOm : LiftIndepOfCompactSet) (heq : LiftTranslationEquivariant) (hcls : HomLiftCls)
    (N J Jm J0 : Subgroup G) (t : G) (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J) (lam : J0 →* Oˣ)
    (v : V) (ell : V →ₗ[O] O) (hyp : SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell) [Finite M]
    {Γ : Type} [Group Γ] (ι : Γ →* G) (k : ℕ) (x : groupHomology (Rep.of (SchwartzModule.rho M N J0 lam ι)) k) :
    ∀ᶠ l in atTop, ∀ E : Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) ⟶ Rep.of (SchwartzModule.rho M N J0 lam ι),
      (∀ F g, (E.hom F).1 g = SchwartzLifting.e N J t l ell F.1 g) →
      ∃ y, (groupHomology.map (MonoidHom.id Γ) E k).hom y = x := by
  classical
  obtain ⟨S, Γ₀, hlift⟩ := hcls (Rep.of (SchwartzModule.rho M N J0 lam ι)) k x
  let T : Set (SchwartzModule.sub M N J0 lam) :=
    (↑S : Set (SchwartzModule.sub M N J0 lam)) ∪ Set.image2 (fun γ b => SchwartzModule.rho M N J0 lam ι γ b) (↑Γ₀) (↑S)
  have hT : T.Finite := S.finite_toSet.union (Set.Finite.image2 _ Γ₀.finite_toSet S.finite_toSet)
  choose C hC hCs using fun b : SchwartzModule.sub M N J0 lam => b.2.2.2.2
  let Ω : Set G := ⋃ b ∈ T, C b
  have hΩ : IsCompact Ω := hT.isCompact_biUnion fun b _ => hC b
  have hsupp : ∀ b ∈ T, ∀ g, b.1 g ≠ 0 → g ∈ Ω * (N : Set G) := fun b hb g hg =>
    Set.mul_subset_mul_right (Set.subset_biUnion_of_mem hb) (hCs b g hg)
  have h1 : ∀ᶠ l in atTop, ∀ b ∈ T, SchwartzLifting.s J σ v t l Ω b.1 ∈ SchwartzLifting.A M J σ ∧
      SchwartzLifting.e N J t l ell (SchwartzLifting.s J σ v t l Ω b.1) = b.1 :=
    (eventually_all_finite hT).2 fun b hb =>
      (hs p N J Jm J0 t σ hJm hJ0 lam v ell hyp Ω hΩ b.1 b.2 (hsupp b hb)).mono fun _ h => h.2
  have h2 : ∀ᶠ l in atTop, ∀ b ∈ S, ∀ γ ∈ Γ₀,
      SchwartzLifting.s J σ v t l Ω (fun y => b.1 ((ι γ)⁻¹ * y)) = fun y => SchwartzLifting.s J σ v t l Ω b.1 ((ι γ)⁻¹ * y) := by
    refine (eventually_all_finset S).2 fun b hb => (eventually_all_finset Γ₀).2 fun γ hγ => ?_
    have hgb : SchwartzModule.rho M N J0 lam ι γ b ∈ T := Or.inr (Set.mem_image2_of_mem hγ hb)
    have hbT : b ∈ T := Or.inl hb
    have hsb : ∀ y, b.1 ((ι γ)⁻¹ * y) ≠ 0 → y ∈ Ω * (N : Set G) := hsupp _ hgb
    let gΩ : Set G := (fun y => ι γ * y) '' Ω
    have hgΩ : IsCompact gΩ := hΩ.image (continuous_const.mul continuous_id)
    have hsb' : ∀ y, b.1 ((ι γ)⁻¹ * y) ≠ 0 → y ∈ gΩ * (N : Set G) := fun y hy => by
      obtain ⟨c, hc, n, hn, hcn⟩ := Set.mem_mul.1 (hsupp b hbT _ hy)
      refine Set.mem_mul.2 ⟨ι γ * c, Set.mem_image_of_mem _ hc, n, hn, ?_⟩
      rw [mul_assoc, hcn, mul_inv_cancel_left]
    have hm : (fun y => b.1 ((ι γ)⁻¹ * y)) ∈ SchwartzModule.sub M N J0 lam := (SchwartzModule.rho M N J0 lam ι γ b).2
    filter_upwards [hOm hs p N J Jm J0 t σ hJm hJ0 lam v ell hyp Ω (Ω ∪ gΩ) hΩ (hΩ.union hgΩ)
        Set.subset_union_left _ hm hsb,
      hOm hs p N J Jm J0 t σ hJm hJ0 lam v ell hyp gΩ (Ω ∪ gΩ) hgΩ (hΩ.union hgΩ)
        Set.subset_union_right _ hm hsb',
      heq hs p N J Jm J0 t σ hJm hJ0 lam v ell hyp (ι γ) Ω hΩ b.1 b.2 (hsupp b hbT)] with l e1 e2 e3
    rw [e1, ← e2, e3]
  filter_upwards [h1, h2] with l hl1 hl2
  intro E hE
  let B₀ : Submodule O (SchwartzModule.sub M N J0 lam) := Submodule.span O T
  let f : B₀ →ₗ[O] (G → V ⊗[O] M) :=
    sLin M J σ v t l Ω ∘ₗ (SchwartzModule.sub M N J0 lam).subtype ∘ₗ B₀.subtype
  have hA : ∀ b : B₀, f b ∈ SchwartzLifting.A M J σ := by
    intro b
    have : B₀ ≤ (SchwartzLifting.A M J σ).comap (sLin M J σ v t l Ω ∘ₗ (SchwartzModule.sub M N J0 lam).subtype) :=
      Submodule.span_le.2 fun c hc => (hl1 c hc).1
    exact this b.2
  let s : B₀ →ₗ[O] SchwartzLifting.A M J σ := f.codRestrict _ hA
  refine hlift (Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι)) E B₀ s
    (fun b hb => Submodule.subset_span (Or.inl hb))
    (fun b hb γ hγ => Submodule.subset_span (Or.inr (Set.mem_image2_of_mem hγ hb))) ?_ ?_
  · let eL : SchwartzLifting.A M J σ →ₗ[O] SchwartzModule.sub M N J0 lam := E.hom.toLinearMap
    have key : eL ∘ₗ s = B₀.subtype := by
      refine LinearMap.ext_on (Submodule.span_span_coe_preimage (R := O) (s := T)) ?_
      rintro ⟨c, hcB⟩ hc
      exact Subtype.ext (funext fun g => (hE _ g).trans (congrFun (hl1 c hc).2 g))
    exact fun b => LinearMap.congr_fun key b
  · intro b hb γ hγ h₁ h₂
    exact Subtype.ext (hl2 b hb γ hγ)

end ArtinAllFieldsLemmas.SchwartzFiniteModule

theorem ArtinAllFieldsProofs.P3_11.l1Join2_holds : ArtinAllFieldsProofs.P3_11.L1Join2 := by
  unfold ArtinAllFieldsProofs.P3_11.L1Join2
  intro he hs hOm heq hcls G _ _ _ _ p _ O V M _ _ _ _ _ _ N J Jm J0 t σ hJm hJ0 lam v ell hyp hfin Γ _ ι k
  exact ⟨he p N J Jm J0 t σ hJm hJ0 lam v ell hyp hfin,
    ArtinAllFieldsLemmas.SchwartzFiniteModule.lift_ev p hs hOm heq hcls N J Jm J0 t σ hJm hJ0 lam v ell hyp ι k⟩
