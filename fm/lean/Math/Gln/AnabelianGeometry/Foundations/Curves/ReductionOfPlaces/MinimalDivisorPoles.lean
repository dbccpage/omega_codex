import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorDefs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesOfFiniteExtension

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

theorem exists_isUnif_and_exists_isDivOf {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) :
    (∀ W : HPlace k F, ∃ t : F, IsUnif W t) ∧
      (∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) := by
  obtain ⟨x, hx, halg⟩ := hF.2.1
  let _ : Algebra (RatFunc k) F := (CPBase_lift hx).toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) F :=
    IsScalarTower.of_algebraMap_eq (fun c => ((CPBase_lift hx).commutes c).symm)
  have : FiniteDimensional (RatFunc k) F := CPBase_findim hF (CPBase_lift_X hx) halg
  exact ⟨CPBase_unif, CPBase_div⟩

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem red_addG (G : GoodRed E O F Fb) {f g : F} (hf : f ∈ G.A) (hg : g ∈ G.A) :
    G.red (f + g) = G.red f + G.red g := by
  rw [Defs_red_mem G hf, Defs_red_mem G hg, Defs_red_mem G (G.A.add_mem _ _ hf hg), ← map_add]
  rfl

theorem red_smulG (G : GoodRed E O F Fb) (a : E) (ha : a ∈ O) {f : F} (hf : f ∈ G.A) :
    G.red (algebraMap E F a * f) = IsLocalRing.residue O ⟨a, ha⟩ • G.red f := by
  have ha' := (G.int_iff a).2 ha
  rw [Defs_red_mem G hf, Defs_red_mem G (G.A.mul_mem _ _ ha' hf), Algebra.smul_def,
    ← G.res_const a ha, ← map_mul]
  rfl

theorem red_oneG (G : GoodRed E O F Fb) : G.red 1 = 1 := by
  rw [Defs_red_mem G G.A.one_mem]
  exact map_one G.res

theorem exists_mem_red_eq_of_mem_reductionSpan (G : GoodRed E O F Fb) (L : Submodule E F) {g : Fb}
    (hg : g ∈ ReductionSpan G L) : ∃ f ∈ L, f ∈ G.A ∧ G.red f = g := by
  unfold ReductionSpan at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, ⟨hfL, hfA⟩, rfl⟩ := hx
    exact ⟨f, hfL, hfA, rfl⟩
  | zero =>
    refine ⟨0, L.zero_mem, G.A.zero_mem, ?_⟩
    rw [Defs_red_mem G G.A.zero_mem]
    exact map_zero G.res
  | add x y _ _ hx hy =>
    obtain ⟨f1, h1L, h1A, rfl⟩ := hx
    obtain ⟨f2, h2L, h2A, rfl⟩ := hy
    exact ⟨f1 + f2, L.add_mem h1L h2L, G.A.add_mem _ _ h1A h2A, red_addG G h1A h2A⟩
  | smul c x _ hx =>
    obtain ⟨f, hL, hA, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨algebraMap E F (a : E) * f, ?_, G.A.mul_mem _ _ ((G.int_iff (a : E)).2 a.2) hA, ?_⟩
    · rw [← Algebra.smul_def]
      exact L.smul_mem _ hL
    · exact red_smulG G (a : E) a.2 hA

end

theorem minimalDivisorIsPoleDivisor_holds : MinimalDivisorIsPoleDivisor := by
  intro E _ O F _ _ Fb _ _ hC G _ V N X hX
  classical
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  obtain ⟨hu, hdiv⟩ := exists_isUnif_and_exists_isDivOf G.isFunField_reduction
  let RS := ReducedRiemannRochSpan G V N
  let p : Option X.support → Submodule (IsLocalRing.ResidueField O) RS := fun o =>
    o.elim ⊥ (fun W => (LSp (X - Finsupp.single W.1 1)).comap RS.subtype)
  have h1 : (1 : Fb) ∈ RS := by
    apply Submodule.subset_span
    refine ⟨1, ⟨?_, G.A.one_mem⟩, red_oneG G⟩
    apply mem_of_InL
    apply one_InL
    intro W
    simp only [PlaceMultipleDivisor₂, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  have hp : ∀ o, p o ≠ ⊤ := by
    rintro (_ | ⟨W, hW⟩)
    · intro h
      have hm : (⟨1, h1⟩ : RS) ∈ p none := by rw [h]; exact Submodule.mem_top
      have h0 : (⟨1, h1⟩ : RS) = 0 := (Submodule.mem_bot _).1 hm
      exact one_ne_zero (congrArg Subtype.val h0)
    · intro h
      apply hX.2.2 W hW
      intro g hg
      have hm : (⟨g, hg⟩ : RS) ∈ p (some ⟨W, hW⟩) := by rw [h]; exact Submodule.mem_top
      exact hm
  obtain ⟨g, hg⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  obtain ⟨f, hfL, hfA, hfg⟩ := exists_mem_red_eq_of_mem_reductionSpan G _ g.2
  have hg0 : (g : Fb) ≠ 0 := by
    intro h0
    apply hg none
    show g ∈ (⊥ : Submodule (IsLocalRing.ResidueField O) RS)
    rw [Submodule.mem_bot]
    exact Subtype.ext h0
  obtain ⟨Dr, hDr⟩ := hdiv _ hg0
  have hgX : InL X (g : Fb) := inL_of_mem_LSp₂ (hX.2.1 g.2)
  have hle : 0 ≤ Dr + X := le_of_InL hu hDr hgX
  refine ⟨f, hfL, hfA, Dr, by rw [hfg]; exact hDr, fun W => ⟨fun hW => ?_, ?_⟩⟩
  · by_contra hne
    apply hg (some ⟨W, hW⟩)
    show (g : Fb) ∈ LSp (X - Finsupp.single W 1)
    apply mem_of_InL
    apply InL_of_le hDr
    intro W'
    have h := hle W'
    have h2 := hle W
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub,
      Pi.sub_apply, Finsupp.single_apply] at h h2 ⊢
    split_ifs with hWW
    · subst hWW
      omega
    · omega
  · have h := hle W
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h
    omega

end K
end G
end PadicSections
