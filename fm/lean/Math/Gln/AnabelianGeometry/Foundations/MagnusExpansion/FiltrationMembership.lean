import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FiltrationMembershipStatement

namespace PadicSections
namespace MagnusFiltration

noncomputable def StepIff.proj (p : ℕ) {X : Type} (wt : X → ℕ) {n k : ℕ} (hk : k ≤ n) :
    Trunc p wt n →+* Trunc p wt k :=
  RingQuot.lift ⟨RingQuot.mkRingHom (TruncRel p wt k), fun a b h => by
    obtain ⟨hb, j, l, hl, ha⟩ := h
    exact RingQuot.mkRingHom_rel ⟨hb, j, l, le_trans hk hl, ha⟩⟩

theorem StepIff.proj_mk (p : ℕ) {X : Type} (wt : X → ℕ) {n k : ℕ} (hk : k ≤ n)
    (P : FreeAlgebra ℤ X) :
    StepIff.proj p wt hk (RingQuot.mkRingHom (TruncRel p wt n) P) =
      RingQuot.mkRingHom (TruncRel p wt k) P := by
  unfold StepIff.proj
  exact RingQuot.lift_mkRingHom_apply _ _ _

theorem StepIff.proj_X (p : ℕ) {X : Type} (wt : X → ℕ) {n k : ℕ} (hk : k ≤ n) (i : X) :
    StepIff.proj p wt hk (Trunc.X p wt n i) = Trunc.X p wt k i :=
  StepIff.proj_mk p wt hk _

theorem StepIff.isMagnusMap_comp (p : ℕ) {X : Type} (wt : X → ℕ) {F : Type} [Group F]
    [TopologicalSpace F] (x : X → F) (hF : IsPresented p F x ∅) {n k : ℕ} (hk : k ≤ n)
    (φ : F →* (Trunc p wt n)ˣ) (hφ : IsMagnusMap p wt x n φ) :
    IsMagnusMap p wt x k ((Units.map (StepIff.proj p wt hk).toMonoidHom).comp φ) := by
  have := hF.prop.grp
  refine ⟨?_, fun i => ?_⟩
  · refine Subgroup.isOpen_mono (fun f hf => ?_) hφ.1
    rw [MonoidHom.mem_ker] at hf ⊢
    rw [MonoidHom.comp_apply, hf, map_one]
  · rw [MonoidHom.comp_apply, Units.coe_map, hφ.2 i]
    change StepIff.proj p wt hk (1 + Trunc.X p wt n i) = _
    rw [map_add, map_one, StepIff.proj_X]

theorem step_eq_ker (hE : MagnusMapExistsUnique) (p : ℕ) [Fact p.Prime] {X : Type} [Finite X]
    (wt : X → ℕ) (hwt : ∀ i, 1 ≤ wt i) {F : Type} [Group F] [TopologicalSpace F] (x : X → F)
    (hF : IsPresented p F x ∅) (n : ℕ) (φ : F →* (Trunc p wt n)ˣ) (hφ : IsMagnusMap p wt x n φ) :
    Step p wt x n = φ.ker := by
  obtain ⟨φ0, -, hu⟩ := hE p X wt hwt F x hF n
  apply le_antisymm
  · exact iInf_le_of_le φ (iInf_le_of_le hφ.1 (iInf_le_of_le hφ.2 le_rfl))
  · refine le_iInf fun ψ => le_iInf fun h1 => le_iInf fun h2 => ?_
    rw [hu ψ ⟨h1, h2⟩, ← hu φ hφ]

theorem step_iff_proj (hE : MagnusMapExistsUnique) (p : ℕ) [Fact p.Prime] {X : Type} [Finite X]
    (wt : X → ℕ) (hwt : ∀ i, 1 ≤ wt i) {F : Type} [Group F] [TopologicalSpace F] (x : X → F)
    (hF : IsPresented p F x ∅) {n : ℕ} (φ : F →* (Trunc p wt n)ˣ) (hφ : IsMagnusMap p wt x n φ)
    {k : ℕ} (hk : k ≤ n) (f : F) :
    f ∈ Step p wt x k ↔ StepIff.proj p wt hk ((φ f : (Trunc p wt n)ˣ) : Trunc p wt n) = 1 := by
  rw [step_eq_ker hE p wt hwt x hF k _ (StepIff.isMagnusMap_comp p wt x hF hk φ hφ),
    MonoidHom.mem_ker, MonoidHom.comp_apply, Units.ext_iff, Units.coe_map, Units.val_one]
  rfl

private theorem StepIff.aux (hT : TruncatedEqIffDvd) (p : ℕ) [Fact p.Prime] {X : Type} (wt : X → ℕ)
    {n k : ℕ} (hk : k ≤ n) (u : Trunc p wt n) (P : FreeAlgebra ℤ X)
    (hP : RingQuot.mkRingHom (TruncRel p wt n) P = u - 1) :
    StepIff.proj p wt hk u = 1 ↔ ∀ w, (p : ℤ) ^ (k - freeMonoidWordWeight wt w) ∣ coef P w := by
  have hu : u = RingQuot.mkRingHom (TruncRel p wt n) P + 1 := (sub_eq_iff_eq_add.mp hP.symm)
  rw [hu, map_add, map_one, StepIff.proj_mk, add_eq_right, ← map_zero
    (RingQuot.mkRingHom (TruncRel p wt k)), hT p X wt k P 0]
  simp only [sub_zero]

theorem step_iff (hT : TruncatedEqIffDvd) (hE : MagnusMapExistsUnique) (p : ℕ) [Fact p.Prime] {X : Type} [Finite X]
    (wt : X → ℕ) (hwt : ∀ i, 1 ≤ wt i) {F : Type} [Group F] [TopologicalSpace F] (x : X → F)
    (hF : IsPresented p F x ∅) {n : ℕ} (φ : F →* (Trunc p wt n)ˣ) (hφ : IsMagnusMap p wt x n φ)
    {k : ℕ} (hk : k ≤ n) (f : F) :
    f ∈ Step p wt x k ↔ ∀ P : FreeAlgebra ℤ X,
      RingQuot.mkRingHom (TruncRel p wt n) P = ((φ f : (Trunc p wt n)ˣ) : Trunc p wt n) - 1 →
        ∀ w, (p : ℤ) ^ (k - freeMonoidWordWeight wt w) ∣ coef P w := by
  rw [step_iff_proj hE p wt hwt x hF φ hφ hk f]
  constructor
  · intro h P hP
    exact (StepIff.aux hT p wt hk _ P hP).1 h
  · intro h
    obtain ⟨P, hP⟩ := RingQuot.mkRingHom_surjective (TruncRel p wt n)
      (((φ f : (Trunc p wt n)ˣ) : Trunc p wt n) - 1)
    exact (StepIff.aux hT p wt hk _ P hP).2 (h P hP)

theorem step_iff' (hT : TruncatedEqIffDvd) (hE : MagnusMapExistsUnique) (p : ℕ) [Fact p.Prime] {X : Type}
    [Finite X] (wt : X → ℕ) (hwt : ∀ i, 1 ≤ wt i) {F : Type} [Group F] [TopologicalSpace F]
    (x : X → F) (hF : IsPresented p F x ∅) {n : ℕ} (φ : F →* (Trunc p wt n)ˣ)
    (hφ : IsMagnusMap p wt x n φ) {k : ℕ} (hk : k ≤ n) (f : F) :
    f ∈ Step p wt x k ↔ ∃ P : FreeAlgebra ℤ X,
      RingQuot.mkRingHom (TruncRel p wt n) P = ((φ f : (Trunc p wt n)ˣ) : Trunc p wt n) - 1 ∧
        ∀ w, (p : ℤ) ^ (k - freeMonoidWordWeight wt w) ∣ coef P w := by
  rw [step_iff_proj hE p wt hwt x hF φ hφ hk f]
  constructor
  · intro h
    obtain ⟨P, hP⟩ := RingQuot.mkRingHom_surjective (TruncRel p wt n)
      (((φ f : (Trunc p wt n)ˣ) : Trunc p wt n) - 1)
    exact ⟨P, hP, (StepIff.aux hT p wt hk _ P hP).1 h⟩
  · rintro ⟨P, hP, h⟩
    exact (StepIff.aux hT p wt hk _ P hP).2 h

theorem stepIff_thm : TruncatedEqIffDvd → MagnusMapExistsUnique → MemStepIffCoeffDvd := by
  intro hT hE p _ X _ wt hwt F _ _ x hF k n hk φ hφ f P hP
  rw [step_iff_proj hE p wt hwt x hF φ hφ hk f]
  exact StepIff.aux hT p wt hk _ P hP

end MagnusFiltration
end PadicSections
