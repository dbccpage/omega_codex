import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Defs
open CategoryTheory Limits Pretriangulated Filter
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension

variable {A : Type 1} [Category.{0} A] [Abelian A] [HasDerivedCategory.{1} A] {X Y Z X' Y' W W' : DerivedCategory A} {φ : X ⟶ Y} {ψ : Y ⟶ Z}
  {T T' : Triangle (DerivedCategory A)}

abbrev sg (j : ℤ) (M : A) : DerivedCategory A := (DerivedCategory.singleFunctor A j).obj M

def singleShiftIso (n a a' : ℤ) (h : n + a = a') (M : A) : (sg a' M)⟦n⟧ ≅ sg a M := ((DerivedCategory.singleFunctors A).shiftIso n a a' h).app M

def Orth (X W : DerivedCategory A) : Prop := ∀ g : X ⟶ W, g = 0
def Bij (φ : X ⟶ Y) (W : DerivedCategory A) : Prop := Function.Bijective fun g : Y ⟶ W => φ ≫ g

lemma orth_iff : Orth X W ↔ Subsingleton (X ⟶ W) := (subsingleton_iff_forall_eq 0).symm

lemma orth_congr (a : X ≅ X') (b : W ≅ W') : Orth X W ↔ Orth X' W' := by
  rw [orth_iff, orth_iff, (a.homCongr b).subsingleton_congr]

def homShift {n : ℤ} (e : W⟦n⟧ ≅ W') (X : DerivedCategory A) : (X ⟶ W) ≃ (X⟦n⟧ ⟶ W') :=
  (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ n)).homEquiv.trans e.homToEquiv

lemma orth_shift {n : ℤ} (e : W⟦n⟧ ≅ W') : Orth (X⟦n⟧) W' ↔ Orth X W := by rw [orth_iff, orth_iff, (homShift e X).subsingleton_congr]

lemma bij_shift {n : ℤ} (e : W⟦n⟧ ≅ W') : Bij (φ⟦n⟧') W' ↔ Bij φ W := by
  rw [Bij, Bij, ← (homShift e Y).bijective_comp, ← (homShift e X).comp_bijective]
  refine iff_of_eq (congrArg _ (funext fun g => ?_))
  exact ((shiftFunctor _ n).map_comp_assoc φ g e.hom).symm

lemma Bij.zero (h : Bij φ W) {g : Y ⟶ W} (e : φ ≫ g = 0) : g = 0 := h.1 (e.trans comp_zero.symm)
lemma Bij.lift (h : Bij φ W) (g : X ⟶ W) : ∃ u, φ ≫ u = g := h.2 g
lemma Bij.mk (h : ∀ g : Y ⟶ W, φ ≫ g = 0 → g = 0) (h' : ∀ g : X ⟶ W, ∃ u, φ ≫ u = g) : Bij φ W :=
  ⟨(injective_iff_map_eq_zero (Preadditive.leftComp W φ)).2 h, h'⟩

lemma derivedConeFiniteProjDim_iff : DerivedConeFiniteProjDim φ ↔ ∀ᶠ j in atBot, ∀ M, Bij φ (sg j M) := eventually_atBot.symm

lemma ev_add {P : ℤ → Prop} (n : ℤ) : (∀ᶠ j in atBot, P (n + j)) ↔ ∀ᶠ j in atBot, P j := by
  conv_rhs => rw [← (OrderIso.addLeft n).map_atBot]
  rfl

theorem derivedConeFiniteProjDim_of_isIso (φ : X ⟶ Y) [IsIso φ] : DerivedConeFiniteProjDim φ := ⟨0, fun _ _ _ => (asIso φ).symm.homFromEquiv.bijective⟩

lemma comp_eq (φ : X ⟶ Y) (ψ : Y ⟶ Z) : (fun g : Z ⟶ W => (φ ≫ ψ) ≫ g) = (φ ≫ ·) ∘ (ψ ≫ ·) := funext fun _ => Category.assoc _ _ _

theorem comp_iff_right (h : DerivedConeFiniteProjDim φ) : DerivedConeFiniteProjDim (φ ≫ ψ) ↔ DerivedConeFiniteProjDim ψ := by
  simp only [derivedConeFiniteProjDim_iff] at h ⊢
  exact eventually_congr (h.mono fun j h => forall_congr' fun M => by rw [Bij, comp_eq]; exact Function.Bijective.of_comp_iff' (h M) _)

theorem comp_iff_left (h : DerivedConeFiniteProjDim ψ) : DerivedConeFiniteProjDim (φ ≫ ψ) ↔ DerivedConeFiniteProjDim φ := by
  simp only [derivedConeFiniteProjDim_iff] at h ⊢
  exact eventually_congr (h.mono fun j h => forall_congr' fun M => by rw [Bij, comp_eq]; exact Function.Bijective.of_comp_iff _ (h M))

theorem derivedConeFiniteProjDim_congr {φ' : X' ⟶ Y'} (a : X ≅ X') (b : Y ≅ Y') (w : φ ≫ b.hom = a.hom ≫ φ') : DerivedConeFiniteProjDim φ ↔ DerivedConeFiniteProjDim φ' := by
  rw [← comp_iff_left (derivedConeFiniteProjDim_of_isIso b.hom), w, comp_iff_right (derivedConeFiniteProjDim_of_isIso a.hom)]

theorem derivedConeFiniteProjDim_shift (φ : X ⟶ Y) (n : ℤ) : DerivedConeFiniteProjDim (φ⟦n⟧') ↔ DerivedConeFiniteProjDim φ := by
  simp only [derivedConeFiniteProjDim_iff, bij_shift (singleShiftIso n _ _ rfl _)]
  exact ev_add (P := fun j => ∀ M, Bij φ (sg j M)) n

lemma orth_of_bij (hT : T ∈ distTriang _) {j : ℤ} {M : A} (h : Bij T.mor₁ (sg j M)) (h' : Bij T.mor₁ (sg (1 + j) M)) :
    Orth T.obj₃ (sg j M) := fun g => by
  obtain ⟨u, rfl⟩ := T.yoneda_exact₃ hT g (h.zero (by rw [comp_distTriang_mor_zero₁₂_assoc _ hT, zero_comp]))
  obtain ⟨u, rfl⟩ := ((bij_shift (singleShiftIso 1 j _ rfl M)).2 h').lift u
  rw [comp_distTriang_mor_zero₃₁_assoc _ hT, zero_comp]

theorem derivedConeFiniteProjDim_iff_orth (hT : T ∈ distTriang _) : DerivedConeFiniteProjDim T.mor₁ ↔ ∀ᶠ j in atBot, ∀ M, Orth T.obj₃ (sg j M) := by
  rw [derivedConeFiniteProjDim_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, (ev_add 1).2 h] with j h h' M using orth_of_bij hT (h M) (h' M)
  · filter_upwards [h, (ev_add (-1)).2 h] with j h h' M
    refine .mk (fun g e => ?_) fun g => ?_
    · obtain ⟨u, rfl⟩ := T.yoneda_exact₂ hT g e
      rw [h M u, comp_zero]
    · obtain ⟨u, e⟩ := T.invRotate.yoneda_exact₂ (inv_rot_of_distTriang _ hT) g ((orth_shift (singleShiftIso (-1) j _ rfl M)).2 (h' M) _)
      exact ⟨u, e.symm⟩

theorem derivedConeFiniteProjDim_iff_orth' (hT : T ∈ distTriang _) : DerivedConeFiniteProjDim T.mor₂ ↔ ∀ᶠ j in atBot, ∀ M, Orth T.obj₁ (sg j M) :=
  (derivedConeFiniteProjDim_iff_orth (rot_of_distTriang _ hT)).trans <|
    (eventually_congr (.of_forall fun j => forall_congr' fun M => orth_shift (singleShiftIso 1 j _ rfl M))).trans
      (ev_add (P := fun j => ∀ M, Orth T.obj₁ (sg j M)) 1)

lemma five (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _) (u : T ⟶ T') (h1 : DerivedConeFiniteProjDim u.hom₁) (h2 : DerivedConeFiniteProjDim u.hom₂) : DerivedConeFiniteProjDim u.hom₃ := by
  have h3 := (derivedConeFiniteProjDim_shift _ 1).2 h1
  have h4 := (derivedConeFiniteProjDim_shift _ 1).2 h2
  rw [derivedConeFiniteProjDim_iff] at *
  filter_upwards [h1, h2, h3, h4] with j h1 h2 h3 h4 M
  let c {X Y : DerivedCategory A} (f : X ⟶ Y) := Preadditive.leftComp (sg j M) f
  have ex {T : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) : Function.Exact (c T.mor₂) (c T.mor₁) := fun g =>
    ⟨fun e => (T.yoneda_exact₂ hT g e).imp fun _ e => e.symm, by
      rintro ⟨g, rfl⟩; exact (comp_distTriang_mor_zero₁₂_assoc _ hT g).trans zero_comp⟩
  have sq {T T' : Triangle (DerivedCategory A)} (u : T ⟶ T') : (c T.mor₁).comp (c u.hom₂) = (c u.hom₁).comp (c T'.mor₁) :=
    AddMonoidHom.ext fun g => u.comm₁_assoc g
  let r := rotate (DerivedCategory A)
  have rr {T : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) := rot_of_distTriang _ hT
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _
    (sq (r.map (r.map (r.map u)))) (sq (r.map (r.map u))) (sq (r.map u)) (sq u) (ex (rr (rr hT'))) (ex (rr hT')) (ex hT')
    (ex (rr (rr hT))) (ex (rr hT)) (ex hT) (h4 M).2 (h3 M) (h2 M) (h1 M).1

theorem derivedConeFiniteProjDim_triangle (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _) (u : T ⟶ T') :
    (DerivedConeFiniteProjDim u.hom₂ → DerivedConeFiniteProjDim u.hom₃ → DerivedConeFiniteProjDim u.hom₁) ∧ (DerivedConeFiniteProjDim u.hom₁ → DerivedConeFiniteProjDim u.hom₃ → DerivedConeFiniteProjDim u.hom₂) ∧
      (DerivedConeFiniteProjDim u.hom₁ → DerivedConeFiniteProjDim u.hom₂ → DerivedConeFiniteProjDim u.hom₃) :=
  ⟨fun a b => (derivedConeFiniteProjDim_shift _ 1).1 (five (rot_of_distTriang _ hT) (rot_of_distTriang _ hT') ((rotate _).map u) a b),
    fun a b => five (inv_rot_of_distTriang _ hT) (inv_rot_of_distTriang _ hT') ((invRotate _).map u) ((derivedConeFiniteProjDim_shift _ (-1)).2 b) a,
    five hT hT' u⟩

end ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
