import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Norm.NormOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.PrincipalDivisors
import Mathlib.FieldTheory.Galois.Basic

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
variable {X Z : Cv k}

theorem ps_gal {F F' : Type} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F'] {H : Type} [Group H]
    [Fintype H] (s : H →* RingAut F') (hs : Function.Injective s)
    (hf : ∀ z : F', (∀ h : H, s h z = z) ↔ z ∈ Set.range (algebraMap F F')) (f : F') :
    algebraMap F F' (Algebra.norm F f) = ∏ h : H, s h f := by
  let u : H →* (F' ≃ₐ[F] F') :=
    { toFun := fun h => AlgEquiv.ofRingEquiv (f := s h) fun x => (hf _).2 ⟨x, rfl⟩ h
      map_one' := by ext z; simp
      map_mul' := fun g h => by ext z; simp }
  have hu : ∀ (h : H) (z : F'), u h z = s h z := fun _ _ => rfl
  have h1 : IntermediateField.fixedField u.range = ⊥ := by
    refine eq_bot_iff.2 fun z hz => ?_
    rw [IntermediateField.mem_fixedField_iff] at hz
    exact IntermediateField.mem_bot.2 ((hf z).1 fun h => hz (u h) ⟨h, rfl⟩)
  have h2 : u.range = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField u.range, h1, IntermediateField.fixingSubgroup_bot]
  have : IsGalois F F' := IsGalois.of_fixedField_eq_bot F F' (h2 ▸ h1)
  rw [Algebra.norm_eq_prod_automorphisms]
  refine (Fintype.prod_bijective u ⟨fun g h e => hs (RingEquiv.ext fun z => ?_), MonoidHom.range_eq_top.1 h2⟩ _ _
    fun h => rfl).symm
  rw [← hu, ← hu, e]

def ps_b (a : X.F →ₐ[k] Z.F) (W : Place k Z.F) : Place k X.F :=
  letI : Algebra X.F Z.F := a.toRingHom.toAlgebra
  haveI : IsScalarTower k X.F Z.F := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  placeBelowExtension X.F W

theorem ps_b_spec (a : X.F →ₐ[k] Z.F) (W : Place k Z.F) : W.1.comap a.toRingHom = (ps_b a W).1 := rfl

theorem ps_b_mem (a : X.F →ₐ[k] Z.F) (W : Place k Z.F) (y : X.F) : y ∈ (ps_b a W).1 ↔ a y ∈ W.1 := Iff.rfl

theorem ps_b_iff {a : X.F →ₐ[k] Z.F} {W : Place k Z.F} {V : Place k X.F} :
    W.1.comap a.toRingHom = V.1 ↔ ps_b a W = V :=
  ⟨fun h => Subtype.ext h, fun h => by rw [← h]; rfl⟩

theorem ps_fib (a : X.F →ₐ[k] Z.F) (V : Place k X.F) : ∃ S : Finset (Place k Z.F),
    (∀ W : Place k Z.F, W ∈ S ↔ ps_b a W = V) ∧
    ∀ f : X.F, ∑ W ∈ S, ord W (a f) = Module.finrank a.fieldRange Z.F * ord V f := by
  letI : Algebra X.F Z.F := a.toRingHom.toAlgebra
  haveI : IsScalarTower k X.F Z.F := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  have e : Module.finrank X.F Z.F = Module.finrank a.fieldRange Z.F :=
    Algebra.finrank_eq_of_equiv_equiv (AlgEquiv.ofInjectiveField a).toRingEquiv (RingEquiv.refl Z.F) (by ext x; rfl)
  rw [← e]
  exact ps_fund Z.F V

theorem ps_norm (a : X.F →ₐ[k] Z.F) {f : Z.F} (hf : f ≠ 0) : ∃ g : X.F, g ≠ 0 ∧
    (∀ (V : Place k X.F) (S : Finset (Place k Z.F)), (∀ W : Place k Z.F, W ∈ S ↔ ps_b a W = V) →
      ord V g = ∑ W ∈ S, ord W f) ∧
    ∀ (H : Type) [Group H] [Fintype H] (s : H →* RingAut Z.F), Function.Injective s →
      (∀ z : Z.F, (∀ h : H, s h z = z) ↔ z ∈ Set.range a) → a g = ∏ h : H, s h f := by
  letI : Algebra X.F Z.F := a.toRingHom.toAlgebra
  haveI : IsScalarTower k X.F Z.F := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  have := ps_findim (k := k) (F := X.F) (F' := Z.F)
  exact ⟨Algebra.norm X.F f, ps_norm_ne (k := k) hf, fun V S hS => ps_norm_ord hS hf,
    fun H _ _ s hs hfix => ps_gal s hs hfix f⟩

theorem ps_map_sum {α β : Type} (b : α → β) (D : α →₀ ℤ) (V : β) (S : Finset α) (hS : ∀ W : α, W ∈ S ↔ b W = V) :
    Finsupp.mapDomain b D V = ∑ W ∈ S, D W := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, Finsupp.add_apply, hf, hg, ← Finset.sum_add_distrib]; rfl
  | single W n =>
    rw [Finsupp.mapDomain_single, Finsupp.single_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq, hS]

theorem ps_push_iff (a : X.F →ₐ[k] Z.F) (D : Dv k Z.F) (E : Dv k X.F) :
    Push a.toRingHom D E ↔ E = Finsupp.mapDomain (ps_b a) D := by
  classical
  unfold Push
  rw [Finsupp.ext_iff]
  refine forall_congr' fun V => ?_
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  refine Eq.congr_right (Finsupp.sum_congr fun W _ => ?_)
  rw [Finsupp.single_apply]
  by_cases h : ps_b a W = V
  · rw [if_pos h, if_pos (ps_b_iff.2 h)]
  · rw [if_neg h, if_neg fun e => h (ps_b_iff.1 e)]

theorem ps_deg_map {k' : Type} [Field k'] {Y : Cv k'} (b : Place k Z.F → Place k' Y.F) (D : Dv k Z.F) :
    deg (Finsupp.mapDomain b D) = deg D :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl

theorem ps_div (a : X.F →ₐ[k] Z.F) {f : Z.F} {D : Dv k Z.F} (h : IsDiv Z f D) :
    ∃ g : X.F, IsDiv X g (Finsupp.mapDomain (ps_b a) D) := by
  obtain ⟨g, hg0, hg, -⟩ := ps_norm a h.1
  refine ⟨g, hg0, fun V => ?_⟩
  obtain ⟨S, hS, -⟩ := ps_fib a V
  rw [ps_map_sum _ _ V S hS, hg V S hS]
  exact Finset.sum_congr rfl fun W _ => h.2 W

theorem ps_isPush (a : X.F →ₐ[k] Z.F) : IsPush a.toRingHom (push a.toRingHom) := by
  have hex : ∃ φ : J Z →+ J X, IsPush a.toRingHom φ := by
    have hm : ∀ D : DegreeZeroDivisors₂ Z, Finsupp.mapDomain (ps_b a) D.1 ∈ DegreeZeroDivisors₂ X := fun D => by
      rw [mem_Dz_iff_deg_eq_zero, ps_deg_map]; exact (mem_Dz_iff_deg_eq_zero _).1 D.2
    let ψ : DegreeZeroDivisors₂ Z →+ DegreeZeroDivisors₂ X :=
      ((Finsupp.mapDomain.addMonoidHom (ps_b a)).comp (DegreeZeroDivisors₂ Z).subtype).codRestrict (DegreeZeroDivisors₂ X) hm
    refine ⟨QuotientAddGroup.map ((PrincipalDivisors₂ Z).addSubgroupOf (DegreeZeroDivisors₂ Z)) ((PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X)) ψ fun D hD => ?_, ?_⟩
    · obtain ⟨f, hf⟩ := (mem_Pr_iff_exists_isDiv _).1 (AddSubgroup.mem_addSubgroupOf.1 hD)
      exact AddSubgroup.mem_comap.2 (AddSubgroup.mem_addSubgroupOf.2 ((mem_Pr_iff_exists_isDiv _).2 (ps_div a hf)))
    · rintro x D E ⟨hD, rfl⟩ hE
      rw [ps_push_iff] at hE
      subst hE
      exact ⟨hm ⟨D, hD⟩, rfl⟩
  unfold push
  rw [dif_pos hex]
  exact hex.choose_spec

theorem ps_rep_push (a : X.F →ₐ[k] Z.F) {x : J Z} {D : Dv k Z.F} (h : Rep x D) :
    Rep (push a.toRingHom x) (Finsupp.mapDomain (ps_b a) D) :=
  ps_isPush a x D _ h ((ps_push_iff a D _).2 rfl)

omit [IsAlgClosed k] in
theorem ps_rep_eq {x y : J X} {D E : Dv k X.F} (hx : Rep x D) (hy : Rep y E) (e : D = E) : x = y := by
  subst e
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  rfl

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
