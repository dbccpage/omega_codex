import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open CategoryTheory
namespace ArtinAllFieldsProofs.LefschetzFiniteModelHomology
variable {R : Type} [CommRing R]

namespace ShortComplexElementwise
variable {S₁ S₂ : ShortComplex (ModuleCat.{0} R)} (φ : S₁ ⟶ S₂)

def cycMap : LinearMap.ker S₁.g.hom →ₗ[R] LinearMap.ker S₂.g.hom :=
  φ.τ₂.hom.restrict (fun x hx => by
    simp only [LinearMap.mem_ker] at hx ⊢
    have := congrArg (fun f => f.hom x) φ.comm₂₃
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, hx, map_zero])

theorem cycMap_le : LinearMap.range S₁.moduleCatToCycles ≤ (LinearMap.range S₂.moduleCatToCycles).comap (cycMap φ) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨φ.τ₁ y, ?_⟩
  apply Subtype.ext
  have := congrArg (fun f => f.hom y) φ.comm₁₂
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

def moduleCatLeftHomologyMapData : ShortComplex.LeftHomologyMapData φ S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom (cycMap φ)
  φH := ModuleCat.ofHom (Submodule.mapQ _ _ (cycMap φ) (cycMap_le φ))
  commi := by ext x; rfl
  commf' := by
    ext x; apply Subtype.ext; have := congrArg (fun f => f.hom x) φ.comm₁₂
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    exact this.symm
  commπ := by ext x; rfl

theorem homologyMap_eq : ShortComplex.homologyMap φ = S₁.moduleCatHomologyIso.hom ≫
    ModuleCat.ofHom (Submodule.mapQ _ _ (cycMap φ) (cycMap_le φ)) ≫ S₂.moduleCatHomologyIso.inv :=
  (moduleCatLeftHomologyMapData φ).homologyMap_eq


variable (S : ShortComplex (ModuleCat.{0} R))

theorem mem_range_toCycles (z : LinearMap.ker S.g.hom) :
    z ∈ LinearMap.range S.moduleCatToCycles ↔ ∃ y, S.f.hom y = z := by
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩; exact ⟨y, Subtype.ext hy⟩

theorem subsingleton_iff : Subsingleton S.homology ↔ ∀ x, S.g.hom x = 0 → ∃ y, S.f.hom y = x := by
  rw [← ModuleCat.isZero_iff_subsingleton, ← S.exact_iff_isZero_homology, S.exact_iff_surjective_moduleCatToCycles]
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := h ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · intro h z
    obtain ⟨y, hy⟩ := h z.1 z.2
    exact ⟨y, Subtype.ext hy⟩

noncomputable def hE : S.homology ≃ₗ[R] (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
  S.moduleCatHomologyIso.toLinearEquiv

theorem finite_iff : Module.Finite R S.homology ↔
    Module.Finite R (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
  ⟨fun _ => Module.Finite.equiv (hE S), fun _ => Module.Finite.equiv (hE S).symm⟩

theorem isIso_iff : IsIso (ShortComplex.homologyMap φ) ↔
    (∀ z, S₂.g.hom z = 0 → ∃ x, S₁.g.hom x = 0 ∧ ∃ y, S₂.f.hom y = φ.τ₂.hom x - z) ∧
    (∀ x, S₁.g.hom x = 0 → ∀ y, S₂.f.hom y = φ.τ₂.hom x → ∃ w, S₁.f.hom w = x) := by
  have e : ⇑(ConcreteCategory.hom (ShortComplex.homologyMap φ)) =
      (hE S₂).symm ∘ (Submodule.mapQ _ _ (cycMap φ) (cycMap_le φ)) ∘ (hE S₁) := by
    rw [homologyMap_eq]; rfl
  rw [ConcreteCategory.isIso_iff_bijective, e, EquivLike.comp_bijective, EquivLike.bijective_comp]
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun z hz => ?_, fun x hx y hy => ?_⟩
    · obtain ⟨q, hq⟩ := hs (Submodule.Quotient.mk ⟨z, hz⟩)
      induction q using Submodule.Quotient.induction_on with | H x => ?_
      refine ⟨x.1, x.2, ?_⟩
      have hq' : Submodule.Quotient.mk (cycMap φ x) = (Submodule.Quotient.mk ⟨z, hz⟩ : LinearMap.ker S₂.g.hom ⧸ LinearMap.range S₂.moduleCatToCycles) := hq
      rw [Submodule.Quotient.eq, mem_range_toCycles] at hq'
      obtain ⟨y, hy⟩ := hq'
      exact ⟨y, hy⟩
    · have h0 : (Submodule.mapQ _ _ (cycMap φ) (cycMap_le φ)) (Submodule.Quotient.mk ⟨x, hx⟩) = 0 := by
        show Submodule.Quotient.mk (cycMap φ ⟨x, hx⟩) = 0
        rw [Submodule.Quotient.mk_eq_zero, mem_range_toCycles]
        exact ⟨y, hy⟩
      have := hi (h0.trans (map_zero _).symm)
      rw [Submodule.Quotient.mk_eq_zero, mem_range_toCycles] at this
      exact this
  · rintro ⟨hs, hi⟩
    refine ⟨fun a b hab => ?_, fun q => ?_⟩
    · induction a using Submodule.Quotient.induction_on with | H a => ?_
      induction b using Submodule.Quotient.induction_on with | H b => ?_
      have hab' : Submodule.Quotient.mk (cycMap φ a) = (Submodule.Quotient.mk (cycMap φ b) : LinearMap.ker S₂.g.hom ⧸ LinearMap.range S₂.moduleCatToCycles) := hab
      rw [Submodule.Quotient.eq, mem_range_toCycles] at hab'
      obtain ⟨y, hy⟩ := hab'
      rw [Submodule.Quotient.eq, mem_range_toCycles]
      have hx : S₁.g.hom (a.1 - b.1) = 0 := by rw [map_sub, a.2, b.2, sub_zero]
      refine hi _ hx y ?_
      rw [hy]; simp [cycMap]
    · induction q using Submodule.Quotient.induction_on with | H z => ?_
      obtain ⟨x, hx, y, hy⟩ := hs z.1 z.2
      refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
      show Submodule.Quotient.mk (cycMap φ ⟨x, hx⟩) = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq, mem_range_toCycles]
      exact ⟨y, hy⟩

end ShortComplexElementwise

namespace HomologicalComplexElementwise
variable {ι : Type} {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat.{0} R) c}

theorem subsingleton_iff (h i j : ι) (hh : c.prev i = h) (hj : c.next i = j) : Subsingleton (K.homology i) ↔
    ∀ x, (K.d i j).hom x = 0 → ∃ y, (K.d h i).hom y = x := by
  subst hh hj; exact ShortComplexElementwise.subsingleton_iff (K.sc i)

theorem isIso_iff (φ : K ⟶ L) (h i j : ι) (hh : c.prev i = h) (hj : c.next i = j) :
    IsIso (HomologicalComplex.homologyMap φ i) ↔
    (∀ z, (L.d i j).hom z = 0 → ∃ x, (K.d i j).hom x = 0 ∧
      ∃ y, (L.d h i).hom y = (φ.f i).hom x - z) ∧
    (∀ x, (K.d i j).hom x = 0 → ∀ y, (L.d h i).hom y = (φ.f i).hom x →
      ∃ w, (K.d h i).hom w = x) := by
  subst hh hj; exact ShortComplexElementwise.isIso_iff ((HomologicalComplex.shortComplexFunctor _ c i).map φ)

variable [IsDomain R] [IsPrincipalIdealRing R]

theorem exists_pres' (K : HomologicalComplex (ModuleCat.{0} R) c) (i : ι) [Module.Finite R (K.homology i)] :
    ∃ (m : ℕ) (z : Fin m → K.X i) (r : ℕ) (b : Fin r → Fin m → R),
      (∀ j, (K.d i (c.next i)).hom (z j) = 0) ∧
      (∀ x, (K.d i (c.next i)).hom x = 0 → ∃ a : Fin m → R, ∃ w, (K.d (c.prev i) i).hom w = ∑ j, a j • z j - x) ∧
      (∀ a : Fin m → R, ∀ w, (K.d (c.prev i) i).hom w = ∑ j, a j • z j → ∃ β : Fin r → R, a = ∑ k, β k • b k) ∧
      (∀ k, ∃ w, (K.d (c.prev i) i).hom w = ∑ j, b k j • z j) ∧
      (∀ β : Fin r → R, ∑ k, β k • b k = 0 → β = 0) ∧
      (Subsingleton (K.homology i) → m = 0 ∧ r = 0) ∧
      ((∀ w, (K.d (c.prev i) i).hom w = 0) → (∀ (x : K.X i) (a : R), a • x = 0 → a = 0 ∨ x = 0) → r = 0) := by
  classical
  let S := K.sc i
  let H := LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles
  haveI : Module.Finite R H := (ShortComplexElementwise.finite_iff S).1 ‹Module.Finite R (K.homology i)›
  obtain ⟨m, s, hs, hsub, hli⟩ : ∃ (m : ℕ) (s : Fin m → H), Submodule.span R (Set.range s) = ⊤ ∧
      (Subsingleton (K.homology i) → m = 0) ∧
      ((∀ w, (K.d (c.prev i) i).hom w = 0) → (∀ (x : K.X i) (a : R), a • x = 0 → a = 0 ∨ x = 0) →
        LinearIndependent R s) := by
    by_cases htf : (∀ w, (K.d (c.prev i) i).hom w = 0) ∧ (∀ (x : K.X i) (a : R), a • x = 0 → a = 0 ∨ x = 0)
    · haveI : Module.IsTorsionFree R H := by
        rw [Module.isTorsionFree_iff_smul_eq_zero]
        intro a q hq
        induction q using Submodule.Quotient.induction_on with | H z => ?_
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ShortComplexElementwise.mem_range_toCycles] at hq
        obtain ⟨y, hy⟩ := hq
        have h0 : a • z.1 = 0 := by rw [← Submodule.coe_smul, ← hy]; exact htf.1 y
        rcases htf.2 _ _ h0 with h | h
        · exact Or.inl h
        · right; rw [Submodule.Quotient.mk_eq_zero]; rw [show z = 0 from Subtype.ext h]; exact zero_mem _
      haveI : Module.Free R H := Module.free_of_finite_type_torsion_free'
      let bH := (Module.Free.chooseBasis R H).reindex (Fintype.equivFin _)
      refine ⟨_, bH, bH.span_eq, fun hsub => ?_, fun _ _ => bH.linearIndependent⟩
      haveI : Subsingleton H := (ShortComplexElementwise.hE S).toEquiv.subsingleton_congr.1 (show Subsingleton S.homology from hsub)
      by_contra hne
      exact bH.ne_zero ⟨0, Nat.pos_of_ne_zero hne⟩ (Subsingleton.elim _ _)
    · by_cases hsub : Subsingleton (K.homology i)
      · haveI : Subsingleton H := (ShortComplexElementwise.hE S).toEquiv.subsingleton_congr.1 (show Subsingleton S.homology from hsub)
        refine ⟨0, Fin.elim0, Subsingleton.elim _ _, fun _ => rfl, fun h1 h2 => (htf ⟨h1, h2⟩).elim⟩
      · obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := H)
        exact ⟨m, s, hs, fun h => (hsub h).elim, fun h1 h2 => (htf ⟨h1, h2⟩).elim⟩
  choose zq hzq using fun j => Submodule.Quotient.mk_surjective _ (s j)
  let N := LinearMap.ker (Fintype.linearCombination R s)
  obtain ⟨r, bN⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin m)) N
  have hmk : ∀ a : Fin m → R, (Submodule.Quotient.mk (∑ j, a j • zq j) : H) = ∑ j, a j • s j := by
    intro a
    show Submodule.mkQ _ (∑ j, a j • zq j) = _
    rw [map_sum]; simp [hzq]
  have hcoe : ∀ a : Fin m → R, (∑ j, a j • zq j).1 = ∑ j, a j • (zq j).1 := by
    intro a; rw [Submodule.coe_sum]; rfl
  refine ⟨m, fun j => (zq j).1, r, fun k => (bN k).1, fun j => (zq j).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hq : (Submodule.Quotient.mk ⟨x, hx⟩ : H) ∈ Submodule.span R (Set.range s) := by rw [hs]; trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hq
    refine ⟨a, ?_⟩
    have : (Submodule.Quotient.mk (∑ j, a j • zq j) : H) = Submodule.Quotient.mk ⟨x, hx⟩ := by rw [hmk, ha]
    rw [Submodule.Quotient.eq, ShortComplexElementwise.mem_range_toCycles] at this
    obtain ⟨y, hy⟩ := this
    refine ⟨y, ?_⟩
    show S.f.hom y = _
    rw [hy, Submodule.coe_sub, hcoe]
    rfl
  · intro a w hw
    have ha : a ∈ N := by
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply, ← hmk, Submodule.Quotient.mk_eq_zero,
        ShortComplexElementwise.mem_range_toCycles]
      refine ⟨w, ?_⟩
      show S.f.hom w = _
      rw [hcoe]; exact hw
    refine ⟨bN.repr ⟨a, ha⟩, ?_⟩
    have := congrArg Subtype.val (bN.sum_repr ⟨a, ha⟩)
    calc a = (⟨a, ha⟩ : N).1 := rfl
      _ = _ := by rw [← this, Submodule.coe_sum]; simp
  · intro k
    have hmem := (bN k).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, ← hmk, Submodule.Quotient.mk_eq_zero,
      ShortComplexElementwise.mem_range_toCycles] at hmem
    obtain ⟨w, hw⟩ := hmem
    refine ⟨w, ?_⟩
    show S.f.hom w = _
    rw [hw, hcoe]
    rfl
  · intro β hβ
    have h0 : ∑ k, β k • bN k = 0 := Subtype.ext (by rw [Submodule.coe_sum]; simpa using hβ)
    funext k
    exact Fintype.linearIndependent_iff.1 bN.linearIndependent β h0 k
  · intro hsub'
    have hm := hsub hsub'
    refine ⟨hm, ?_⟩
    subst hm
    by_contra hne
    apply bN.ne_zero ⟨0, Nat.pos_of_ne_zero hne⟩
    apply Subtype.ext; funext j; exact j.elim0
  · intro h1 h2
    have hl := hli h1 h2
    by_contra hne
    apply bN.ne_zero ⟨0, Nat.pos_of_ne_zero hne⟩
    apply Subtype.ext
    have hmem := (bN ⟨0, Nat.pos_of_ne_zero hne⟩).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hmem
    funext j
    exact Fintype.linearIndependent_iff.1 hl _ hmem j
theorem exists_pres (K : HomologicalComplex (ModuleCat.{0} R) c) (h i j : ι) (hh : c.prev i = h) (hj : c.next i = j)
    [Module.Finite R (K.homology i)] :
    ∃ (m : ℕ) (z : Fin m → K.X i) (r : ℕ) (b : Fin r → Fin m → R),
      (∀ l, (K.d i j).hom (z l) = 0) ∧
      (∀ x, (K.d i j).hom x = 0 → ∃ a : Fin m → R, ∃ w, (K.d h i).hom w = ∑ l, a l • z l - x) ∧
      (∀ a : Fin m → R, ∀ w, (K.d h i).hom w = ∑ l, a l • z l → ∃ β : Fin r → R, a = ∑ k, β k • b k) ∧
      (∀ k, ∃ w, (K.d h i).hom w = ∑ l, b k l • z l) ∧
      (∀ β : Fin r → R, ∑ k, β k • b k = 0 → β = 0) ∧
      (Subsingleton (K.homology i) → m = 0 ∧ r = 0) ∧
      ((∀ w, (K.d h i).hom w = 0) → (∀ (x : K.X i) (a : R), a • x = 0 → a = 0 ∨ x = 0) → r = 0) := by
  subst hh hj; exact exists_pres' K i
end HomologicalComplexElementwise
end ArtinAllFieldsProofs.LefschetzFiniteModelHomology
