import Gln.AnabelianGeometry.SectionConjecture.CuspInertia.PrimeToPCover

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.BCu
open scoped IntermediateField
open Module

section core
variable {k F Ω F₁ L : Type} [Field k] [Field F] [Field Ω] [Field F₁] [Field L] [Algebra k F] [Algebra k Ω] [Algebra Ω F₁] [Algebra F F₁]
  [Algebra k F₁] [IsScalarTower k F F₁] [IsScalarTower k Ω F₁] [Algebra F L] [Algebra F₁ L] [IsScalarTower F F₁ L]
  [Algebra k L] [IsScalarTower k F L] [Algebra Ω L] [IsScalarTower Ω F₁ L] [IsScalarTower k Ω L] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]

theorem geo_normal : (geo k F L).Normal := ⟨fun n hn g => (mem_fixingSubgroup_iff _).2 fun y hy => by
  have := (mem_fixingSubgroup_iff _).1 hn (g.symm y) (IsAlgebraic.algHom (g.symm.restrictScalars k).toAlgHom hy)
  change g (n (g.symm y)) = y
  rw [show n (g.symm y) = g.symm y from this, g.apply_symm_apply]⟩

variable (hs : Submodule.span F (Set.range (algebraMap Ω F₁)) = ⊤)
include hs

theorem mem_geo (τ : L ≃ₐ[F] L) : τ ∈ geo k F L ↔ ∀ f : F₁, τ (algebraMap F₁ L f) = algebraMap F₁ L f := by
  refine ⟨fun h f => ?_, fun h => (mem_fixingSubgroup_iff _).2 fun y hy => ?_⟩
  · induction (hs ▸ Submodule.mem_top : f ∈ Submodule.span F (Set.range (algebraMap Ω F₁))) using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [← IsScalarTower.algebraMap_apply]
      exact (mem_fixingSubgroup_iff _).1 h _ (Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, map_add, a, b]
    | smul c _ _ a => rw [Algebra.smul_def, map_mul, map_mul, a, ← IsScalarTower.algebraMap_apply, τ.commutes]
  · have hi : IsIntegral Ω y := (IsAlgebraic.isIntegral hy).tower_top
    obtain ⟨a, rfl⟩ := minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hi))
    rw [IsScalarTower.algebraMap_apply Ω F₁ L]
    exact h _

theorem exists_restrict (γ : L ≃ₐ[F] L) (σ : Ω ≃ Ω) (h : ∀ a, γ (algebraMap Ω L a) = algebraMap Ω L (σ a)) :
    ∃ g : F₁ ≃+* F₁, ∀ f, algebraMap F₁ L (g f) = γ (algebraMap F₁ L f) := by
  have key : ∀ (γ : L ≃ₐ[F] L) (σ : Ω → Ω), (∀ a, γ (algebraMap Ω L a) = algebraMap Ω L (σ a)) →
      ∀ f, ∃ f', algebraMap F₁ L f' = γ (algebraMap F₁ L f) := fun γ σ h f => by
    induction (hs ▸ Submodule.mem_top : f ∈ Submodule.span F (Set.range (algebraMap Ω F₁))) using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨algebraMap Ω F₁ (σ a), by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, h]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      exact ⟨a + b, by rw [map_add, map_add, map_add, ha, hb]⟩
    | smul c _ _ a =>
      obtain ⟨a, ha⟩ := a
      exact ⟨c • a, by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul, ha, ← IsScalarTower.algebraMap_apply, γ.commutes]⟩
  choose g hg using key γ σ h
  choose g' hg' using key γ.symm σ.symm fun a => by rw [γ.symm_apply_eq, h, σ.apply_symm_apply]
  have inj := (algebraMap F₁ L).injective
  exact ⟨{
    toFun := g
    invFun := g'
    left_inv := fun f => inj (by rw [hg', hg, γ.symm_apply_apply])
    right_inv := fun f => inj (by rw [hg, hg', γ.apply_symm_apply])
    map_mul' := fun a b => inj (by simp only [hg, map_mul])
    map_add' := fun a b => inj (by simp only [hg, map_add]) }, hg⟩

theorem core [CharZero k] (h3 : R3) (hU : U) (h0 : I0) (h1 : I1) {κ F' : Type} [Field κ] [IsAlgClosed κ] [Field F'] [Algebra κ F']
    {ρ : Red Ω κ} {R : Red F₁ F'} {t y : F₁} {t' y' : F'} (hR : R.Good ρ t t') (hy : R.Sends y y') (htop : κ⟮t', y'⟯ = ⊤) (hA : Arch ρ.W)
    {p : ℕ} (hp : p.Prime) (hpκ : (p : κ) = 0) (x : Place k F) (hx : ∀ a ∈ x.1, ∃ b : k, a - algebraMap k F b ∈ x.1.nonunits)
    (hL : IsUnr k F {x.1} L) (γ : L ≃ₐ[F] L) (σ : Ω ≃ₐ[k] Ω) (hσ : Inertial ρ.W σ)
    (hγ : ∀ a, γ (algebraMap Ω L a) = algebraMap Ω L (σ a)) (γt : γ (algebraMap F₁ L t) = algebraMap F₁ L t)
    (γy : γ (algebraMap F₁ L y) = algebraMap F₁ L y) : InnerOff p (geo k F L) γ := by
  have := hU.galois k F L _ hL
  have := geo_normal (k := k) (F := F) (L := L)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : CharP κ p := (CharP.charP_iff_prime_eq_zero hp).2 hpκ
  have hΔ := mem_geo (k := k) (L := L) hs
  have := tame_galois _ hΔ hp
  have hc : ∀ a : k, algebraMap F F₁ (algebraMap k F a) = algebraMap Ω F₁ (algebraMap k Ω a) := fun a => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have inj := (algebraMap F₁ L).injective
  obtain ⟨g, hg⟩ := exists_restrict hs γ σ.toEquiv hγ
  obtain ⟨hW, hi⟩ := inertial_of_good h0 hR hy htop g σ (fun a => inj (by
    rw [hg, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hγ])) hσ.1 hσ.2 (inj (by rw [hg, γt])) (inj (by rw [hg, γy]))
  obtain ⟨η, hηx⟩ := exists_comap (algebraMap F F₁) x.1
  have hη : IsPlace Ω η := ⟨fun e => x.2.ne (by rw [← hηx, e]; rfl), fun a => by
    have hk : ∀ b : k, algebraMap k F₁ b ∈ η := fun b => by
      rw [IsScalarTower.algebraMap_apply k F F₁]; exact hηx.ge (x.2.mem b)
    let : Algebra k η := ((algebraMap k F₁).codRestrict η hk).toAlgebra
    have : IsScalarTower k η F₁ := .of_algebraMap_eq fun _ => rfl
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (((Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap (A := F₁)).isIntegral.tower_top (A := η))
    exact hz ▸ z.2⟩
  obtain ⟨e₀⟩ := hU.tower k F Ω F₁ L _ hL
  have hun : UnramifiedOff Ω (tame _ hΔ hp) {η} := fun w hw hn =>
    (hU.off Ω F₁ (tame _ hΔ hp) _ hR.curve).2 ⟨e₀.toAlgHom.comp (IntermediateField.val _)⟩ w hw fun hm =>
      hn (place_unique hc hs hx hw hη hm hηx)
  obtain ⟨s, s', hG, a, ha, hsa⟩ : ∃ s s', R.Good ρ s s' ∧ ∃ a ∈ ρ.W, s - algebraMap Ω F₁ a ∈ η.nonunits :=
    (value_or_inv hc hs hx hη hηx ρ.W t).elim (fun h => ⟨t, t', hR, h⟩) fun h => ⟨t⁻¹, t'⁻¹, good_inv hR, h⟩
  obtain ⟨x', hx', -⟩ := h1.sp Ω κ F₁ F' ρ R s s' ⟨η, hη⟩ hG ⟨a, ha, hsa⟩
  obtain ⟨L', _, _, S, e, hl, -⟩ := h3 Ω κ F₁ F' (tame _ hΔ hp) ρ R s s' ⟨η, hη⟩ x' trivial hA hG
    (by simpa using η.add_mem _ _ (ValuationSubring.nonunits_subset hsa) (hη.mem a)) hx'
    (fun M _ h => tame_degree _ hΔ hp M ((CharP.cast_eq_zero_iff κ p _).1 h)) hun
  obtain ⟨δ, hδ⟩ := inner_of_lifts hl hR.onto (g : F₁ →+* F₁) (tameRes _ hΔ hp γ) (tameRes_surjective _ hΔ hp γ)
    (fun a => Subtype.ext (hg a).symm) hW hi
  exact innerOff_of _ hΔ hp γ δ hδ
end core

theorem exists_compositum (k F Ω L : Type) [Field k] [Field F] [Field Ω] [Field L] [Algebra k F] [Algebra k Ω] [Algebra F L]
    [Algebra k L] [IsScalarTower k F L] [Algebra Ω L] [IsScalarTower k Ω L] [Algebra.IsAlgebraic k Ω] :
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra Ω F₁) (_ : Algebra F F₁) (_ : Algebra k F₁) (_ : Algebra F₁ L),
      IsScalarTower k F F₁ ∧ IsScalarTower k Ω F₁ ∧ IsScalarTower F F₁ L ∧ IsScalarTower Ω F₁ L ∧
      Submodule.span F (Set.range (algebraMap Ω F₁)) = ⊤ := by
  let F₁ := IntermediateField.adjoin F (Set.range (algebraMap Ω L))
  let : Algebra Ω F₁ := ((algebraMap Ω L).codRestrict F₁ fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩).toAlgebra
  refine ⟨F₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    .of_algebraMap_eq fun a => Subtype.ext (IsScalarTower.algebraMap_apply k Ω L a), inferInstance, .of_algebraMap_eq fun _ => rfl,
    eq_top_iff.2 fun y _ => ?_⟩
  have h1 : y.1 ∈ F₁.toSubalgebra.toSubmodule := y.2
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (by
    rintro _ ⟨a, rfl⟩
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap (A := L)).tower_top F), Algebra.adjoin_eq_span,
    show Set.range (algebraMap Ω L) = MonoidHom.mrange (algebraMap Ω L) from rfl, Submonoid.closure_eq] at h1
  rw [← Submodule.apply_mem_span_image_iff_mem_span (f := F₁.val.toLinearMap) Subtype.val_injective, ← Set.range_comp]
  exact h1

theorem exists_finset {F k' F' : Type} [Field k'] [Field F'] [Algebra k' F'] (i : F → F') {t : F'}
    (ht : t ∈ IntermediateField.adjoin k' (Set.range i)) : ∃ A : Finset k', 0 ∉ A ∧ ∀ (T : Type) [Field T] (u v : F' →+* T),
      (∀ f, u (i f) = v (i f)) → (∀ a ∈ A, u (algebraMap k' F' a) = v (algebraMap k' F' a)) → u t = v t := by
  classical
  induction ht using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    exact ⟨∅, by simp, fun _ _ _ _ h _ => h f⟩
  | algebraMap a =>
    by_cases h : a = 0
    · exact ⟨∅, by simp, fun _ _ _ _ _ _ => by simp [h]⟩
    · exact ⟨{a}, by simpa using Ne.symm h, fun _ _ _ _ _ h => h a (by simp)⟩
  | add _ _ _ _ a b =>
    obtain ⟨A, hA, a⟩ := a
    obtain ⟨B, hB, b⟩ := b
    exact ⟨A ∪ B, by simp [hA, hB], fun T _ u v h h' => by
      rw [map_add, map_add, a T u v h fun c hc => h' c (by simp [hc]), b T u v h fun c hc => h' c (by simp [hc])]⟩
  | inv _ _ a =>
    obtain ⟨A, hA, a⟩ := a
    exact ⟨A, hA, fun T _ u v h h' => by rw [map_inv₀, map_inv₀, a T u v h h']⟩
  | mul _ _ _ _ a b =>
    obtain ⟨A, hA, a⟩ := a
    obtain ⟨B, hB, b⟩ := b
    exact ⟨A ∪ B, by simp [hA, hB], fun T _ u v h h' => by
      rw [map_mul, map_mul, a T u v h fun c hc => h' c (by simp [hc]), b T u v h fun c hc => h' c (by simp [hc])]⟩

theorem trdeg_curve {k F : Type} [Field k] [Field F] [Algebra k F] (h : IsCurve k F) : Algebra.trdeg k F = 1 := by
  obtain ⟨t, ht, hf⟩ := h.finite
  have h1 : AlgebraicIndependent k fun _ : Unit => t := algebraicIndependent_unique_type_iff.2 ht
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) F := by
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  simpa using (h1.isTranscendenceBasis_iff_isAlgebraic.2 h2).cardinalMk_eq_trdeg.symm

theorem exists_square (hC : ConstExt) {K F K' F₀ k F' Ω F₁ : Type} [Field K] [CharZero K] [Field F] [Field K'] [Field F₀] [Field k] [Field F']
    [Field Ω] [Field F₁] [Algebra K F] [Algebra K K'] [Algebra K' F₀] [Algebra K k] [Algebra k F'] [Algebra k Ω] [Algebra K' Ω]
    [Algebra Ω F₁] [Algebra F' F₁] [Algebra k F₁] [IsScalarTower k F' F₁] [IsScalarTower k Ω F₁] [Algebra.IsAlgebraic k Ω]
    (hj : ∀ a : K, algebraMap K' Ω (algebraMap K K' a) = algebraMap k Ω (algebraMap K k a))
    (hs : Submodule.span F' (Set.range (algebraMap Ω F₁)) = ⊤) (hF : IsCurve K F) {i₀ : F →+* F₀} {i : F →+* F'}
    (h₀ : IsConstExt K F K' F₀ i₀) (h : IsConstExt K F k F' i) :
    ∃ i₁ : F₀ →+* F₁, IsConstExt K' F₀ Ω F₁ i₁ ∧ ∀ f, i₁ (i₀ f) = algebraMap F' F₁ (i f) := by
  obtain ⟨t, ht⟩ := h.free
  have ht' : Transcendental Ω (algebraMap F' F₁ (i t)) := fun ha =>
    ht ((isAlgebraic_algebraMap_iff (algebraMap F' F₁).injective).1 (ha.restrictScalars k))
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := (hC.disjoint K F K' F₀ i₀ (trdeg_curve hF) hF.const h₀).2.1 F₁ ((algebraMap F' F₁).comp i)
    ((algebraMap Ω F₁).comp (algebraMap K' Ω)) (fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply, h.comm, hj, ← IsScalarTower.algebraMap_apply k F' F₁,
        ← IsScalarTower.algebraMap_apply k Ω F₁])
    ⟨t, fun ha => ht' (by
      let e := ((algebraMap Ω F₁).comp (algebraMap K' Ω)).rangeRestrictFieldEquiv
      refine ha.ringHom_of_comp_eq ((algebraMap K' Ω).comp e.symm.toRingHom) (RingHom.id F₁) (RingHom.injective _) ?_
      ext z
      obtain ⟨z, rfl⟩ := e.surjective z
      simp [e]
      rfl)⟩
  have hu1 : ∀ f, u (i₀ f) = algebraMap F' F₁ (i f) := RingHom.congr_fun hu
  refine ⟨u, ⟨RingHom.congr_fun hu', ⟨i₀ t, by rwa [hu1]⟩, eq_top_iff.2 fun y _ => ?_⟩, hu1⟩
  have h1 : ∀ c : F', algebraMap F' F₁ c ∈ IntermediateField.adjoin Ω (Set.range u) := fun c => by
    induction (h.top ▸ IntermediateField.mem_top : c ∈ IntermediateField.adjoin k (Set.range i)) using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ ⟨_, hu1 f⟩
    | algebraMap a =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k Ω F₁]
      exact IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | inv _ _ a => rw [map_inv₀]; exact inv_mem a
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  induction (hs ▸ Submodule.mem_top : y ∈ Submodule.span F' (Set.range (algebraMap Ω F₁))) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact IntermediateField.algebraMap_mem _ _
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem (a trivial) (b trivial)
  | smul c _ _ a => rw [Algebra.smul_def]; exact mul_mem (h1 c) (a trivial)

end BCu
open BCu

theorem cu (h3 : R3) (hG : G) (hU : U) (hC : ConstExt) (h0 : I0) (h1 : I1) : InertiaActsInnerly := by
  classical
  intro K F _ _ _ _ hF
  obtain ⟨F₀, _, _, i₀, h₀⟩ := hC.ex K F (AlgebraicClosure K) hF
  obtain ⟨t, y, A, hA, H⟩ := hG (AlgebraicClosure K) F₀ (hC.curve K F _ F₀ i₀ hF h₀).1
  obtain ⟨A₁, hA₁, H₁⟩ := exists_finset i₀ (t := t) (h₀.top ▸ IntermediateField.mem_top)
  obtain ⟨A₂, hA₂, H₂⟩ := exists_finset i₀ (t := y) (h₀.top ▸ IntermediateField.mem_top)
  refine ⟨A ∪ A₁ ∪ A₂, by simp [hA, hA₁, hA₂], ?_⟩
  intro k F' _ _ _ _ i j O p x ι γ σ hi hp hpO hO hunit hx hσ hγ
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  let : Algebra (AlgebraicClosure k) (unr k F' {x.1}) := ι.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (unr k F' {x.1}) := .of_algebraMap_eq fun a => (ι.commutes a).symm
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure k) := j.toRingHom.toAlgebra
  obtain ⟨F₁, _, _, _, _, _, _, _, _, _, hs⟩ := exists_compositum k F' (AlgebraicClosure k) (unr k F' {x.1})
  obtain ⟨i₁, h₁, hi₁⟩ := exists_square hC (fun a => (j.commutes a).trans (IsScalarTower.algebraMap_apply K k _ a)) hs hF h₀ hi
  have := isAlgClosed_residue O
  obtain ⟨-, F₂, _, _, R, t', y', hR, hy, htop⟩ := H _ _ F₁ i₁ (resRed O) h₁ (resRed_onto O) fun a ha => by
    obtain ⟨m, m', -⟩ := hunit a (by simp [ha])
    refine ⟨_, fun e => ?_, m, rfl⟩
    rcases O.mem_nonunits_iff_or.1 (((resRed O).ker _).1 e) with e | e
    · exact hA ((map_eq_zero j).1 e ▸ ha)
    · exact e m'
  let u := (algebraMap F₁ (unr k F' {x.1})).comp i₁
  have e₁ : ∀ f, ((γ : _ →+* _).comp u) (i₀ f) = u (i₀ f) := fun f => by
    change γ (algebraMap F₁ _ (i₁ (i₀ f))) = algebraMap F₁ _ (i₁ (i₀ f))
    rw [hi₁, ← IsScalarTower.algebraMap_apply, γ.commutes]
  have e₂ : ∀ a ∈ A ∪ A₁ ∪ A₂, ((γ : _ →+* _).comp u) (algebraMap _ F₀ a) = u (algebraMap _ F₀ a) := fun a ha => by
    change γ (algebraMap F₁ _ (i₁ (algebraMap _ F₀ a))) = algebraMap F₁ _ (i₁ (algebraMap _ F₀ a))
    rw [h₁.comm, ← IsScalarTower.algebraMap_apply]
    exact (hγ (j a)).trans (congrArg ι (hunit a ha).2.2)
  refine core hs h3 hU h0 h1 hR hy htop hO hp ?_ x hx ⟨.refl⟩ γ σ hσ hγ (H₁ _ _ _ e₁ fun a ha => e₂ a (by simp [ha]))
    (H₂ _ _ _ e₁ fun a ha => e₂ a (by simp [ha]))
  rw [← map_natCast (resRed O).r]
  exact ((resRed O).ker _).2 hpO

end SectionsAndComplements.FunctionField₂
