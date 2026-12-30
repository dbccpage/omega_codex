import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Places

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField

namespace BU

theorem nonunits_comap {A A' : Type} [Field A] [Field A'] (J : A →+* A') (w : ValuationSubring A') (x : A) :
    x ∈ (w.comap J).nonunits ↔ J x ∈ w.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or]

theorem inertial_comap {F F' A A' : Type} [Field F] [Field F'] [Field A] [Field A'] [Algebra F A] [Algebra F' A'] (J : A →+* A')
    {σ : A ≃ₐ[F] A} {σ' : A' ≃ₐ[F'] A'} (h : ∀ x, J (σ x) = σ' (J x)) {w : ValuationSubring A'} (hw : Inertial w σ') :
    Inertial (w.comap J) σ :=
  ⟨fun x => by simpa [h] using hw.1 (J x), fun x hx => by
    rw [nonunits_comap, map_sub, h]; exact hw.2 _ hx⟩

theorem exists_restrict {F F' A A' : Type} [Field F] [Field F'] [Field A] [Field A'] [Algebra F A] [Algebra F' A'] [Normal F A]
    (i : F →+* F') (J : A →+* A') (hJ : ∀ a, J (algebraMap F A a) = algebraMap F' A' (i a)) (σ' : A' ≃ₐ[F'] A') :
    ∃ σ : A ≃ₐ[F] A, ∀ x, J (σ x) = σ' (J x) := by
  letI : Algebra F F' := i.toAlgebra
  letI : Algebra A A' := J.toAlgebra
  letI : Algebra F A' := ((algebraMap F' A').comp i).toAlgebra
  haveI : IsScalarTower F F' A' := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower F A A' := .of_algebraMap_eq fun a => (hJ a).symm
  exact ⟨(σ'.restrictScalars F).restrictNormal A, fun x => AlgEquiv.restrictNormal_commutes _ A x⟩

theorem map_mem {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k' F']
    {S : Set (ValuationSubring F)} {S' : Set (ValuationSubring F')} (i : F →+* F')
    (h : ∀ w, IsPlace k' w → w ∉ S' → w.comap i = ⊤ ∨ IsPlace k (w.comap i) ∧ w.comap i ∉ S)
    (J : AlgebraicClosure F →+* AlgebraicClosure F') (hJ : ∀ a, J (algebraMap F _ a) = algebraMap F' _ (i a))
    {x : AlgebraicClosure F} (hx : x ∈ unr k F S) : J x ∈ unr k' F' S' := by
  rw [mem_unr_iff] at hx ⊢
  intro w σ' hw hS hσ'
  obtain ⟨σ, hσ⟩ := exists_restrict i J hJ σ'
  have hi := inertial_comap J hσ hσ'
  have hc : (w.comap J).comap (algebraMap F _) = (w.comap (algebraMap F' _)).comap i := by
    ext a; simp [hJ]
  rw [← hσ]
  congr 1
  rcases h _ ((isPlace_comap_iff w).2 hw) hS with h | h
  · rw [← hc] at h
    have ht : w.comap J = ⊤ := by
      by_contra hne
      have hp : IsPlace F (w.comap J) := ⟨hne, fun a => by
        have : a ∈ (w.comap J).comap (algebraMap F (AlgebraicClosure F)) := h ▸ ValuationSubring.mem_top a
        exact this⟩
      exact ((isPlace_comap_iff (k := F) (F := F) _).2 hp).ne h
    have := hi.2 x (ht ▸ ValuationSubring.mem_top x)
    rw [ht, ValuationSubring.mem_nonunits_iff_or] at this
    exact sub_eq_zero.1 (this.resolve_right fun hn => hn (ValuationSubring.mem_top _))
  · rw [← hc] at h
    exact hx _ _ ((isPlace_comap_iff _).1 h.1) h.2 hi

theorem map (k F L k' F' L' : Type) [Field k] [Field F] [Field L] [Field k'] [Field F'] [Field L'] [Algebra k F] [Algebra F L]
    [Algebra k' F'] [Algebra F' L'] (S : Set (ValuationSubring F)) (S' : Set (ValuationSubring F')) (i : F →+* F')
    (hL : IsUnr k F S L) (hL' : IsUnr k' F' S' L')
    (h : ∀ w, IsPlace k' w → w ∉ S' → w.comap i = ⊤ ∨ IsPlace k (w.comap i) ∧ w.comap i ∉ S) :
    ∃ u : L →+* L', u.comp (algebraMap F L) = (algebraMap F' L').comp i := by
  obtain ⟨e⟩ := hL
  obtain ⟨e'⟩ := hL'
  obtain ⟨J, hJ⟩ : ∃ J : AlgebraicClosure F →+* AlgebraicClosure F', ∀ a, J (algebraMap F _ a) = algebraMap F' _ (i a) := by
    letI : Algebra F (AlgebraicClosure F') := ((algebraMap F' _).comp i).toAlgebra
    let J : AlgebraicClosure F →ₐ[F] AlgebraicClosure F' := IsAlgClosed.lift
    exact ⟨J, J.commutes⟩
  let J₀ : unr k F S →+* unr k' F' S' :=
    (J.comp (unr k F S).val.toRingHom).codRestrict (unr k' F' S') fun x => map_mem i h J hJ x.2
  refine ⟨(e'.symm : unr k' F' S' →+* L').comp (J₀.comp (e : L →+* unr k F S)), RingHom.ext fun a => ?_⟩
  have : J₀ (algebraMap F _ a) = algebraMap F' _ (i a) := Subtype.ext (hJ a)
  simp [this]

theorem tower (k F k₁ F₁ L : Type) [Field k] [Field F] [Field k₁] [Field F₁] [Field L] [Algebra k F] [Algebra k k₁] [Algebra k₁ F₁]
    [Algebra F F₁] [Algebra k F₁] [IsScalarTower k F F₁] [IsScalarTower k k₁ F₁] [Algebra.IsAlgebraic k k₁] [Algebra F L] [Algebra F₁ L]
    [IsScalarTower F F₁ L] (S : Set (ValuationSubring F)) (hL : IsUnr k F S L) :
    IsUnr k₁ F₁ {v | v.comap (algebraMap F F₁) ∈ S} L := by
  obtain ⟨e⟩ := hL
  let j : L →ₐ[F] AlgebraicClosure F := (unr k F S).val.comp e
  letI : Algebra F₁ (AlgebraicClosure F) := ((j : L →+* _).comp (algebraMap F₁ L)).toAlgebra
  have hj (a : F₁) : algebraMap F₁ (AlgebraicClosure F) a = j (algebraMap F₁ L a) := rfl
  haveI : IsScalarTower F F₁ (AlgebraicClosure F) := .of_algebraMap_eq fun a => by
    rw [hj, ← IsScalarTower.algebraMap_apply, j.commutes]
  haveI : Algebra.IsAlgebraic F₁ (AlgebraicClosure F) := .tower_top (K := F) F₁
  haveI : Algebra.IsAlgebraic F F₁ := .tower_bot F F₁ (AlgebraicClosure F)
  haveI : IsAlgClosure F₁ (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  let J : AlgebraicClosure F ≃ₐ[F₁] AlgebraicClosure F₁ := IsAlgClosure.equiv F₁ _ _
  have hJ (a : F) : J (algebraMap F _ a) = algebraMap F₁ _ (algebraMap F F₁ a) := by
    rw [IsScalarTower.algebraMap_apply F F₁ (AlgebraicClosure F), J.commutes]
  have hpl (v : ValuationSubring F₁) : IsPlace k₁ v ↔ IsPlace k v :=
    ⟨fun h => ⟨h.ne, fun a => by rw [IsScalarTower.algebraMap_apply k k₁ F₁]; exact h.mem _⟩,
     fun h => ⟨h.ne, fun a => h.mem_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a).algebraMap⟩⟩
  have h1 (x : L) : J (j x) ∈ unr k₁ F₁ {v | v.comap (algebraMap F F₁) ∈ S} :=
    map_mem (k := k) (S := S) (algebraMap F F₁) (fun w hw hS => .inr ⟨(isPlace_comap_iff w).2 ((hpl w).1 hw), hS⟩)
      (J : AlgebraicClosure F →+* AlgebraicClosure F₁) hJ (e x).2
  have h2 (y : AlgebraicClosure F₁) (hy : y ∈ unr k₁ F₁ {v | v.comap (algebraMap F F₁) ∈ S}) : J.symm y ∈ unr k F S := by
    rw [mem_unr_iff] at hy ⊢
    intro w σ hw hS hσ
    let σ₁ : AlgebraicClosure F ≃ₐ[F₁] AlgebraicClosure F :=
      { σ.toRingEquiv with commutes' := fun a => (mem_unr_iff k F S _).1 (e (algebraMap F₁ L a)).2 w σ hw hS hσ }
    let K : AlgebraicClosure F₁ →+* AlgebraicClosure F := J.symm
    obtain ⟨τ, hτ⟩ := exists_restrict (RingHom.id F₁) K J.symm.commutes σ₁
    have hi := inertial_comap K (σ' := σ) hτ hσ
    have hc : ((w.comap K).comap (algebraMap F₁ _)).comap (algebraMap F F₁) = w.comap (algebraMap F _) := by
      ext a
      simp only [ValuationSubring.mem_comap]
      rw [← hJ]
      exact iff_of_eq (congrArg (· ∈ w) (J.symm_apply_apply _))
    have hp : IsPlace k₁ (w.comap K) := (isPlace_comap_iff (F := F₁) _).1 <| (hpl _).2 <|
      (isPlace_comap_iff (F := F) _).1 (hc ▸ (isPlace_comap_iff w).2 hw)
    have := hy _ τ hp (fun h => hS (hc ▸ h)) hi
    exact (hτ y).symm.trans (congrArg K this)
  let j₁ : L →ₐ[F₁] AlgebraicClosure F := { (j : L →+* _) with commutes' := fun _ => rfl }
  let u : L →ₐ[F₁] unr k₁ F₁ {v | v.comap (algebraMap F F₁) ∈ S} :=
    ((J : AlgebraicClosure F →ₐ[F₁] AlgebraicClosure F₁).comp j₁).codRestrict
      (unr k₁ F₁ {v | v.comap (algebraMap F F₁) ∈ S}).toSubalgebra h1
  refine ⟨.ofBijective u ⟨u.toRingHom.injective, fun y => ⟨e.symm ⟨_, h2 y y.2⟩, Subtype.ext ?_⟩⟩⟩
  change J (e (e.symm _) : unr k F S) = _
  rw [e.apply_symm_apply]
  exact J.apply_symm_apply _

theorem inertial_of_carries {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E]
    [IsScalarTower k F E] [Algebra.IsAlgebraic F E] (hF : IsCurve k F) {w : ValuationSubring E} (hw : IsPlace k w)
    {σ : E ≃ₐ[F] E} (h : Carries σ w w) : Inertial w σ := by
  refine ⟨h, fun x hx => ?_⟩
  let r : AlgebraicClosure k →ₐ[k] k := IsAlgClosed.lift
  obtain ⟨φ, hφ⟩ := exists_red hF ((Algebra.ofId k E).comp r) hw
  have h1 : x - algebraMap k E (r (φ ⟨x, hx⟩)) ∈ w.nonunits := (hφ ⟨x, hx⟩ _).1 rfl
  have h2 := (h.nonunits _).2 h1
  rw [map_sub, IsScalarTower.algebraMap_apply k F E, σ.commutes, ← IsScalarTower.algebraMap_apply] at h2
  rw [ValuationSubring.mem_nonunits_iff] at h1 h2 ⊢
  simpa using Valuation.map_sub_lt _ h2 h1

theorem off (k F L : Type) [Field k] [IsAlgClosed k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Normal F L]
    (S : Set (ValuationSubring F)) (hF : IsCurve k F) : UnramifiedOff k L S ↔ Nonempty (L →ₐ[F] unr k F S) := by
  constructor
  · intro h
    let j : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
    refine ⟨j.codRestrict (unr k F S).toSubalgebra fun x => (mem_unr_iff k F S _).2 fun w σ hw hS hσ => ?_⟩
    obtain ⟨τ, hτ⟩ := exists_restrict (RingHom.id F) (j : L →+* _) j.commutes σ
    have hc : (w.comap (j : L →+* _)).comap (algebraMap F L) = w.comap (algebraMap F _) := by
      ext a; simp
    have h1 : τ ∈ stab F (w.comap (j : L →+* _)) := (inertial_comap _ hτ hσ).1
    rw [h _ (hc ▸ (isPlace_comap_iff w).2 hw) (hc ▸ hS), Subgroup.mem_bot] at h1
    subst h1
    exact (hτ x).symm
  · rintro ⟨e⟩ w hw hS
    let j : L →ₐ[F] AlgebraicClosure F := (unr k F S).val.comp e
    letI : Algebra L (AlgebraicClosure F) := (j : L →+* _).toAlgebra
    haveI : IsScalarTower F L (AlgebraicClosure F) := .of_algebraMap_eq fun a => (j.commutes a).symm
    haveI : Normal L (AlgebraicClosure F) := .tower_top_of_normal F L _
    obtain ⟨W, rfl⟩ := exists_comap_eq (E := AlgebraicClosure F) w
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq] at hw hS
    refine (Subgroup.eq_bot_iff_forall _).2 fun τ hτ => ?_
    let τ' := τ.liftNormal (AlgebraicClosure F)
    have hτ' (x : L) : τ' (algebraMap L _ x) = algebraMap L _ (τ x) := AlgEquiv.liftNormal_commutes τ _ x
    obtain ⟨g, hg⟩ := exists_conj (F := L) (w := W) (w' := W.comap (τ' : AlgebraicClosure F →+* AlgebraicClosure F)) fun a => by
      have := hτ a
      simp only [ValuationSubring.mem_comap] at this ⊢
      rw [← this, ← hτ']; rfl
    have hW := (isPlace_comap_iff W).1 hw
    have hi : Inertial W ((g.restrictScalars F).trans τ') := inertial_of_carries hF hW hg
    ext x
    have h1 : τ' (g (algebraMap L _ x)) = algebraMap L _ x := (mem_unr_iff k F S _).1 (e x).2 W _ hW hS hi
    rw [g.commutes, hτ'] at h1
    exact (algebraMap L (AlgebraicClosure F)).injective h1

end BU

theorem maximal_unramified_outside_properties : U where
  galois _ _ _ _ _ _ _ _ _ _ h := h.elim fun e => IsGalois.of_algEquiv e.symm
  tower k F k₁ F₁ L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S := BU.tower k F k₁ F₁ L S
  off k F L _ _ _ _ _ _ _ _ S := BU.off k F L S
  map k F L k' F' L' _ _ _ _ _ _ _ _ _ _ _ _ S S' i := BU.map k F L k' F' L' S S' i

end SectionsAndComplements.FunctionField₂
