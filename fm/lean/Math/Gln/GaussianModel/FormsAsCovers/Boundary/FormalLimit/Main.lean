import Gln.GaussianModel.FormsAsCovers.Boundary.FormalLimit.TelescopeCone
import Gln.GaussianModel.FormsAsCovers.Boundary.FormalLimit.CokernelStep
import Gln.GaussianModel.FormsAsCovers.Boundary.FormalLimit.LimitTransfer

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Tower
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit FormsAsCovers.Boundary.Big
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp)
open HomotopyCategory (quotient)
open CochainComplex (mappingCone)
open Filter Topology Pretriangulated
open scoped NNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {y : Form 𝒜}

def onShift {R : Type} [Ring R] [BigLength R] (y : Form 𝒜) (E : 𝔸.Large R) (n : ℤ) : on y (E⟦n⟧) ≅ (on y E)⟦n⟧ :=
  have t : IsTri ((E⟦n⟧).times y.cen y.g) (((𝔸.twist R y.g).commShiftIso n).hom.app E ≫ (toCone (E.times y.cen y.g))⟦n⟧') :=
    ((tri_cone _).shift n).of_iso (.refl _) (((𝔸.twist R y.g).commShiftIso n).app E).symm (.refl _) (by rw [times_shift]; simp)
  (t.cone_unique (tri_cone _)).choose.symm

theorem transport {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {T : ℕ → Triangle D} (ψ : ∀ k, T k ⟶ T (k + 1)) (t : ∀ k, T k ∈ distTriang _) {Q Q' F : ℕ → D} {y : ∀ k, Q k ⟶ Q' k} {ι : ∀ k, Q k ⟶ Q (k + 1)}
    {ι' : ∀ k, Q' k ⟶ Q' (k + 1)} {φ : ∀ k, F k ⟶ F (k + 1)} (a : ∀ k, Q k ≅ (T k).obj₁) (b : ∀ k, Q' k ≅ (T k).obj₂) (c : ∀ k, F k ≅ (T k).obj₃)
    (x : ∀ k, y k ≫ (b k).hom = (a k).hom ≫ (T k).mor₁) (u : ∀ k, ι k ≫ (a (k + 1)).hom = (a k).hom ≫ (ψ k).hom₁)
    (v : ∀ k, ι' k ≫ (b (k + 1)).hom = (b k).hom ≫ (ψ k).hom₂) (w : ∀ k, φ k ≫ (c (k + 1)).hom = (c k).hom ≫ (ψ k).hom₃) :
    ∃ (g : ∀ k, Q' k ⟶ F k) (δ : ∀ k, F k ⟶ (Q k)⟦(1 : ℤ)⟧), (∀ k, Triangle.mk (y k) (g k) (δ k) ∈ distTriang _) ∧
      ∀ k, g k ≫ φ k = ι' k ≫ g (k + 1) ∧ φ k ≫ δ (k + 1) = δ k ≫ (ι k)⟦1⟧' := by
  refine ⟨fun k => (b k).hom ≫ (T k).mor₂ ≫ (c k).inv, fun k => (c k).hom ≫ (T k).mor₃ ≫ (a k).inv⟦1⟧',
    fun k => isomorphic_distinguished _ (t k) _ (Triangle.isoMk _ _ (a k) (b k) (c k) (x k) (by simp) (by simp)), fun k => ⟨?_, ?_⟩⟩
  · simp [reassoc_of% v, (Iso.eq_comp_inv _).2 (w k)]
  · simp only [reassoc_of% w, ← (ψ k).comm₃_assoc, Category.assoc, ← Functor.map_comp, (Iso.eq_comp_inv _).2 (u k), Iso.inv_hom_id_assoc]

theorem exists_triangles {R : Type} [Ring R] [BigLength R] (y : Form 𝒜) {Q F : ℕ → 𝔸.Large R} {K : ℕ → GradedComplex 𝒜 R} {ι : ∀ k, Q k ⟶ Q (k + 1)}
    {f : ∀ k, K k ⟶ K (k + 1)} {e : ∀ k, Q k ≅ (𝔸.Q R).obj (K k)} (h : ∀ k, Strict (e k) (e (k + 1)) (ι k) (f k)) (φ : ∀ k, F k ⟶ F (k + 1))
    (c : ∀ k, F k ≅ (formConeFunctor y ⋙ 𝔸.Q R).obj (K k)) (w : ∀ k, φ k ≫ (c (k + 1)).hom = (c k).hom ≫ (formConeFunctor y ⋙ 𝔸.Q R).map (f k)) :
    ∃ (g : ∀ k, (𝔸.twist R y.g).obj (Q k) ⟶ F k) (δ : ∀ k, F k ⟶ (Q k)⟦(1 : ℤ)⟧), (∀ k, Triangle.mk ((Q k).times y.cen y.g) (g k) (δ k) ∈ distTriang _) ∧
      ∀ k, g k ≫ φ k = (𝔸.twist R y.g).map (ι k) ≫ g (k + 1) ∧ φ k ≫ δ (k + 1) = δ k ≫ (ι k)⟦1⟧' :=
  transport (T := fun k => (𝔸.LargeLocalisation R).mapTriangle.obj (mappingCone.triangleh (timesOn y (K k))))
    (fun k => (𝔸.LargeLocalisation R).mapTriangle.map ((quotient ..).mapTriangle.map (mappingCone.triangleMap _ _ _ _ (timesOn_comm y (f k)))))
    (fun _ => (𝔸.LargeLocalisation R).map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished _)) e (fun k => (Model.twist y.g).on (e k)) c
    (fun k => Strict.toTwist (e k)) h (fun k => (h k).map (Model.twist y.g)) w

variable {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {U : Ultrafilter I} {c : I → ℝ≥0}

abbrev homotopyConeFunctor (y : Form 𝒜) : FamCochainComplex 𝒜 R ⥤ FamHomotopyCategory 𝒜 R := formConeFunctor y ⋙ quotient ..

section
variable {X : FamCochainComplex 𝒜 R} (l : IsLocal 𝔸 ((quotient ..).obj X)) {E : ∀ i, 𝔸.Large (R i)} (e : ∀ i, E i ≅ (𝔸.Q _).obj ((mapFamCochainComplex (ev R i)).obj X))
include l

omit [∀ i, BigLength (R i)] in
theorem local_twist (g) : IsLocal 𝔸 ((quotient ..).obj ((twistOn g).obj X)) := fun F _ _ => (saturated_twist (K := (mapFamCochainComplex F).obj X)).2 (l F _)

omit [∀ i, BigLength (R i)] in
theorem local_cone (y) : IsLocal 𝔸 ((homotopyConeFunctor y).obj X) :=
  localClass.ext₃ (isTri_of_mem (HomotopyCategory.mappingCone_triangleh_distinguished (timesOn y X))).isExt l (local_twist l y.g)

include e

open Classical ZeroObject in
theorem eventually_kills (h : ∀ᶠ i in U, Kills y (𝟙 (E i))) : ∀ᶠ L in big R U c, Kills y (𝟙 ((𝔸.Q _).obj ((mapFamCochainComplex L.Φ).obj X))) := by
  refine ((HasZeroLimit.of_zero (E := fun i => if Kills y (𝟙 (E i)) then 0 else E i) (h.mono fun _ k => by simpa [k] using isZero_zero _)).map_zero
    (local_twist l y.g) (f := (quotient ..).map (timesOn y X)) fun i => ?_).mono fun L z => kills_id.2 ((times_eq_zero_iff (.refl _)).2 z)
  by_cases k : Kills y (𝟙 (E i))
  · exact ⟨0, 0, zero_comp.trans ((times_eq_zero_iff (e i)).1 (kills_id.1 k)).symm⟩
  · rw [ite_eq_right k]; exact ⟨(e i).inv, _, Iso.inv_hom_id_assoc ..⟩

theorem eventually_avoids (h : HasZeroLimit U c fun i => on y (E i)) : ∀ᶠ L in big R U c, IsZero ((formConeFunctor y ⋙ 𝔸.Q _).obj ((mapFamCochainComplex L.Φ).obj X)) :=
  (h.isZero (local_cone l y) fun i => (𝔸.Q _).mapIso ((coneIso y (ev R i)).app X) ≪≫ (timesCone y (e i)).symm).mono
    fun L z => z.of_iso ((𝔸.Q _).mapIso ((coneIso y L.Φ).app X)).symm

end

omit [∀ i, BigLength (R i)] in
variable (𝔸 y) in
theorem exists_values {S : Type} [Ring S] [BigLength S] (F : Fam R ⥤ ModuleCat.{0} S) [F.Additive] {X : ℕ → FamCochainComplex 𝒜 R} (f : ∀ k, X k ⟶ X (k + 1)) :
    ∃ c : ∀ k, (value 𝔸 F).obj ((homotopyConeFunctor y).obj (X k)) ≅ (formConeFunctor y ⋙ 𝔸.Q S).obj ((mapFamCochainComplex F).obj (X k)),
      ∀ k, (value 𝔸 F).map ((homotopyConeFunctor y).map (f k)) ≫ (c (k + 1)).hom = (c k).hom ≫ (formConeFunctor y ⋙ 𝔸.Q S).map ((mapFamCochainComplex F).map (f k)) :=
  have {D : Type 1} [Category.{1} D] (Q : GradedHomotopyCategory 𝒜 S ⥤ D) {C : FamCochainComplex 𝒜 R ⥤ FamCochainComplex 𝒜 R} {C'} (e : C ⋙ mapFamCochainComplex F ≅ mapFamCochainComplex F ⋙ C') :
      ∃ c : ∀ k, (mapFamHomotopyCategory F ⋙ Q).obj ((C ⋙ quotient ..).obj (X k)) ≅ (C' ⋙ quotient .. ⋙ Q).obj ((mapFamCochainComplex F).obj (X k)),
        ∀ k, (mapFamHomotopyCategory F ⋙ Q).map ((C ⋙ quotient ..).map (f k)) ≫ (c (k + 1)).hom = (c k).hom ≫ (C' ⋙ quotient .. ⋙ Q).map ((mapFamCochainComplex F).map (f k)) :=
    ⟨fun k => (Functor.isoWhiskerRight e (quotient .. ⋙ Q)).app (X k), fun k => (Functor.isoWhiskerRight e (quotient .. ⋙ Q)).hom.naturality (f k)⟩
  this (𝔸.LargeLocalisation S) (coneIso y F)

variable {σ : ∀ i, Slicing (𝔸.Mod (R i))} {θ : I → ℝ} (A : ∀ i, Ladder y (σ i) (θ i)) (flat : ∀ k, HasZeroLimit U c fun i => (cone ((A i).e k)).obj)
include flat

theorem exists_constant {F : ℕ → FamHomotopyCategory 𝒜 R} (φ : ∀ k, F k ⟶ F (k + 1)) (l : ∀ k, IsLocal 𝔸 (F k)) {g : ∀ i k, _ ⟶ (value 𝔸 (ev R i)).obj (F k)} {δ : ∀ i k, _}
    (t : ∀ i k, Triangle.mk (((A i).Q k).obj.times y.cen y.g) (g i k) (δ i k) ∈ distTriang _)
    (comm : ∀ i k, g i k ≫ (value 𝔸 (ev R i)).map (φ k) = (𝔸.twist _ y.g).map ((A i).ι k).hom ≫ g i (k + 1) ∧
      (value 𝔸 (ev R i)).map (φ k) ≫ δ i (k + 1) = δ i k ≫ ((A i).ι k).hom⟦1⟧') :
    ∃ W, IsLocal 𝔸 W ∧ (∀ i, Nonempty (((A i).Q 0).obj⟦(1 : ℤ)⟧ ≅ (value 𝔸 (ev R i)).obj W)) ∧ ∀ᶠ L in big R U c,
      ∀ C (j : ∀ k, (value 𝔸 L.Φ).obj (F k) ⟶ C), IsHocolim (fun k => (value 𝔸 L.Φ).map (φ k)) j → Nonempty ((value 𝔸 L.Φ).obj W ≅ C) := by
  choose v one using fun i => Triangle.coyoneda_exact₁ _ (t i 0) (𝟙 _) (by simp [kills_id.1 (A i).kills])
  obtain ⟨P, u, p, e⟩ := exists_map (X := F 0) fun i => toCone (v i)
  choose j e using e
  obtain ⟨W, w₀, s⟩ := IsTri.cocone u
  choose a start using fun i => ((tri_cone (v i)).comp_iso (j i).hom).cocone_unique (e i ▸ s.map (value 𝔸 (ev R i)))
  obtain ⟨w, rfl, next⟩ : ∃ w : ∀ k, W ⟶ F k, w 0 = w₀ ∧ ∀ k, w k ≫ φ k = w (k + 1) := ⟨Nat.rec w₀ fun k w => w ≫ φ k, rfl, fun _ => rfl⟩
  have lw : IsLocal 𝔸 W := localClass.ext₁ s.isExt (l 0) p
  have incl (i k) : ((a i).hom ≫ (value 𝔸 (ev R i)).map (w k)) ≫ δ i k = ((A i).j k).hom⟦1⟧' := by
    induction k with
    | zero => rw [start, (A i).j_zero]; exact (one i).symm.trans (CategoryTheory.Functor.map_id ..).symm
    | succ k h => rw [← next, Functor.map_comp, Category.assoc, Category.assoc, (comm i k).2, ← Category.assoc, ← Category.assoc, h, ← Functor.map_comp, ← (A i).j_succ]; rfl
  choose d tri using fun k => tri_cone (w k)
  choose b two three using fun k => complete_distinguished_triangle_morphism _ _ (tri k) (tri (k + 1)) (𝟙 _) (φ k) ((next k).trans (Category.id_comp _).symm)
  refine ⟨W, lw, fun i => ⟨a i⟩, ?_⟩
  filter_upwards [eventually_big fun k => (flat k).map_zero (f := b k) (localClass.ext₃ (ext_cone (w (k + 1))) lw (l _)) fun i =>
    have x : ((a i).hom ≫ (value 𝔸 (ev R i)).map (w k)) ≫ (value 𝔸 (ev R i)).map (φ k) = (a i).hom ≫ (value 𝔸 (ev R i)).map (w (k + 1)) := by
      rw [Category.assoc, ← Functor.map_comp, next]
    Ladder.factors (t i (k + 1)) (isTri_of_mem (t i k)) (comm i k).1 (((tri_cone (w k)).map _).iso_comp (a i).hom)
      (x ▸ ((tri_cone (w (k + 1))).map _).iso_comp (a i).hom) (x ▸ incl i (k + 1))
      ((Functor.map_comp ..).symm.trans ((congrArg (value 𝔸 (ev R i)).map (two k)).trans (Functor.map_comp ..)))] with L z C j h
  refine ⟨@asIso _ _ _ _ _ (isIso_of_constant h (fun k => (value 𝔸 L.Φ).map (w k))
    (fun k => Triangle.mono₁ _ ((value 𝔸 L.Φ).map_distinguished _ (tri k)) ?_) (fun k => by rw [← Functor.map_comp, next])
    fun k => ((tri_cone (w (k + 1))).map _).lift _ ?_)⟩
  · change (value 𝔸 L.Φ).map (d k) ≫ _ = 0
    rw [show d k = b k ≫ d (k + 1) by simpa using three k, Functor.map_comp, z, zero_comp, zero_comp]
  · rw [← Functor.map_comp, show φ k ≫ toCone _ = _ from (two k).symm, Functor.map_comp, z, comp_zero]

theorem exists_formal : ∃ T : ∀ L : Lim R U c, 𝔸.Large L.S, (Tends (fun i => ((A i).Q 0).obj) fun L => on y (T L)) ∧
    (∀ b, (∀ k, ∀ᶠ i in U, Kills b (𝟙 ((A i).Q k).obj)) → ∀ᶠ L in big R U c, Kills (b * b) (𝟙 (T L))) ∧
    ∀ z, (HasZeroLimit U c fun i => on z ((A i).Q 0).obj) → ∀ᶠ L in big R U c, Avoids z (T L) := by
  obtain ⟨X, f, e, l, strict⟩ := exists_tower (Q := fun k i => ((A i).Q k).obj) fun k i => ((A i).ι k).hom
  choose g δ t comm using fun i => (exists_values 𝔸 y (ev R i) f).elim <|
    exists_triangles y (Q := fun k => ((A i).Q k).obj) (F := fun k => (value 𝔸 (ev R i)).obj ((homotopyConeFunctor y).obj (X k))) (K := fun k => (mapFamCochainComplex (ev R i)).obj (X k))
      (e := (e · i)) (strict · i) fun k => (value 𝔸 (ev R i)).map ((homotopyConeFunctor y).map (f k))
  obtain ⟨W, lw, a, lim⟩ := exists_constant A flat (F := fun k => (homotopyConeFunctor y).obj (X k)) (fun k => (homotopyConeFunctor y).map (f k)) (fun k => local_cone (l k) y) t comm
  refine ⟨fun L => (scope 𝔸 (K := fun k => (mapFamCochainComplex L.Φ).obj (X k)) fun k => (mapFamCochainComplex L.Φ).map (f k))⟦(-1 : ℤ)⟧,
    ⟨W⟦(-1 : ℤ)⟧, localClass.shift _ lw, fun i => ⟨?_⟩, lim.mono fun L h => ?_⟩, fun b h => ?_, fun z h => ?_⟩
  · exact ((value 𝔸 (ev R i)).commShiftIso _).app W ≪≫ (shiftFunctor _ _).mapIso (a i).some.symm ≪≫ shiftShiftNeg _ (1 : ℤ)
  · obtain ⟨u, comm⟩ := exists_values 𝔸 y L.Φ f
    obtain ⟨j, t⟩ := scope_cone y (K := fun k => (mapFamCochainComplex L.Φ).obj (X k)) (fun k => (mapFamCochainComplex L.Φ).map (f k)) u comm
    exact ⟨((value 𝔸 L.Φ).commShiftIso _).app W ≪≫ (shiftFunctor _ _).mapIso (h _ j t).some ≪≫ (onShift ..).symm⟩
  · exact (eventually_big fun k => eventually_kills (l k) (e k) (h k)).mono fun L k => (kills_shift _).2 (scope_kills _ k)
  refine (eventually_big fun k => eventually_avoids (l k) (e k) ?_).mono fun L k => (avoidsClass z).shift _ (scope_avoids z _ k)
  induction k with
  | zero => exact h
  | succ k ih =>
    exact h.ext₂ (fun i => ext_times z (FinPart.isExt_iff.1 ((A i).tri k).isExt)) <|
      .ext₁ (fun i => ext_times z (FinPart.isExt_iff.1 (ext_cone ((A i).e k)))) ((ih.twist y.g).iso fun _ => (coneTwist ..).symm) ((flat k).cone z)

end FormsAsCovers.Boundary.Tower
