import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀) (Λ : Type) [CommRing Λ]

instance (c : TestObjectOverScheme ι f) : PreservesFiniteLimits ((SheafValueAtTestObject f J Λ).obj c) := by
  dsimp only [SheafValueAtTestObject]; infer_instance
instance : PreservesFiniteLimits (Phi f J Λ) := by
  apply preservesFiniteLimits_of_evaluation
  intro c
  change PreservesFiniteLimits ((SheafValueAtTestObject f J Λ).obj c)
  infer_instance

section sheaf
variable {Λ} {Y : Scheme.{0}} (F : Sheaf Y.smallEtaleTopology (ModuleCat.{0} Λ))
def el {M : ModuleCat.{0} Λ} (x : M) : ModuleCat.of Λ Λ ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M x)
@[simp] theorem elementHom_comp {M N : ModuleCat.{0} Λ} (x : M) (g : M ⟶ N) : el x ≫ g = el (g x) := by
  ext; simp [el]
theorem elementHom_one {M : ModuleCat.{0} Λ} (x : M) : (el x) (1 : Λ) = x := by simp [el]
theorem sec_ext {I : Type} {S : Y.Etale} {V : I → Y.Etale} (g : ∀ i, V i ⟶ S)
    (hg : Sieve.ofArrows _ g ∈ Y.smallEtaleTopology S) (x y : F.obj.obj (op S))
    (h : ∀ i, F.obj.map (g i).op x = F.obj.map (g i).op y) : x = y := by
  have hx := (F.property.existsUnique_amalgamation_ofArrows g hg (fun i => el (F.obj.map (g i).op x))
    (fun W i j a b w => by
      rw [elementHom_comp, elementHom_comp, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, w]))
  have e : el x = el y := hx.unique (fun i => by rw [elementHom_comp]) (fun i => by rw [elementHom_comp, h i])
  rw [← elementHom_one x, e, elementHom_one]
theorem sec_glue {I : Type} {S : Y.Etale} {V : I → Y.Etale} (g : ∀ i, V i ⟶ S)
    (hg : Sieve.ofArrows _ g ∈ Y.smallEtaleTopology S) (t : ∀ i, F.obj.obj (op (V i)))
    (ht : ∀ (W : Y.Etale) i j (a : W ⟶ V i) (b : W ⟶ V j), a ≫ g i = b ≫ g j →
      F.obj.map a.op (t i) = F.obj.map b.op (t j)) :
    ∃ x : F.obj.obj (op S), ∀ i, F.obj.map (g i).op x = t i := by
  obtain ⟨x, hx, -⟩ := F.property.existsUnique_amalgamation_ofArrows g hg (fun i => el (t i))
    (fun W i j a b w => by rw [elementHom_comp, elementHom_comp, ht W i j a b w])
  refine ⟨x (1 : Λ), fun i => ?_⟩
  rw [← ConcreteCategory.comp_apply, hx i, elementHom_one]
theorem sec_empty {Z : Y.Etale} (hZ : IsEmpty Z.left) : Subsingleton (F.obj.obj (op Z)) := by
  refine ⟨fun x y => sec_ext F (I := PEmpty) (V := PEmpty.elim) (fun i => i.elim) ?_ x y (fun i => i.elim)⟩
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  ext z; exact hZ.elim z
end sheaf
end EtaleSheafToFunctor
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor

theorem liftSplit {R : Type} [CommRing R] (hR : T.Split R) {U : Scheme.{0}} (s : Spec (.of R) ⟶ U)
    {I : Type} (V : I → Scheme.{0}) (g : ∀ i, V i ⟶ U) (hg : ∀ i, Etale (g i))
    (hcov : ∀ q, ∃ i v, g i v = s q) :
    ∃ (n : ℕ) (k : Fin n → I) (s' : Spec (.of R) ⟶ ∐ (fun j => V (k j))),
      s' ≫ Sigma.desc (fun j => g (k j)) = s := by
  obtain ⟨n, e, k, he, hl⟩ := hR.fam I (fun i => pullback (g i) s) (fun i => pullback.snd (g i) s)
    (fun i => by have := hg i; infer_instance) (fun q => by
      obtain ⟨i, v, hv⟩ := hcov q
      obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback v q hv
      exact ⟨i, z, hz2⟩)
  let Rj : Fin n → CommRingCat.{0} := fun j => .of (R ⧸ Ideal.span {1 - e j})
  let ψ : R →+* ((j : Fin n) → Rj j) := Pi.ringHom fun j => Ideal.Quotient.mk _
  have hψ : Function.Bijective ψ := he.bijective_pi
  have hu : ∀ j, IsUnit ((CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {1 - e j})) :
      CommRingCat.of R ⟶ Rj j) (e j)) := fun j => by
    have : (Ideal.Quotient.mk (Ideal.span {1 - e j})) (e j) = 1 := by
      rw [← map_one (Ideal.Quotient.mk (Ideal.span {1 - e j})), Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton'.2 ⟨-1, by ring⟩
    change IsUnit ((Ideal.Quotient.mk (Ideal.span {1 - e j})) (e j))
    rw [this]; exact isUnit_one
  choose l hl using fun j => hl j (Rj j) (CommRingCat.ofHom (Ideal.Quotient.mk _)) (hu j)
  let D : (∐ fun j => Spec (Rj j)) ⟶ ∐ (fun j => V (k j)) :=
    Sigma.desc fun j => l j ≫ pullback.fst _ _ ≫ Sigma.ι (fun j => V (k j)) j
  let E : (∐ fun j => Spec (Rj j)) ⟶ Spec (.of R) :=
    sigmaSpec Rj ≫ Spec.map (CommRingCat.ofHom ψ)
  have : IsIso (CommRingCat.ofHom ψ) := (ConcreteCategory.isIso_iff_bijective _).2 hψ
  have : IsIso E := by dsimp only [E]; infer_instance
  refine ⟨n, k, inv E ≫ D, ?_⟩
  rw [Category.assoc, IsIso.inv_comp_eq]
  apply Sigma.hom_ext
  intro j
  simp only [D, E, Sigma.ι_desc_assoc, Category.assoc, ι_sigmaSpec_assoc, Sigma.ι_desc]
  rw [pullback.condition, ← Category.assoc, hl j, ← Spec.map_comp_assoc]
  rfl

theorem etL {Y : Scheme.{0}} {V U : Y.Etale} (g : V ⟶ U) : Etale g.left := by
  have : Etale (g.left ≫ EtaleCohomologyTheory.eh U) := by rw [EtaleCohomologyTheory.e_w]; infer_instance
  exact Etale.of_comp g.left (EtaleCohomologyTheory.eh U)
set_option backward.isDefEq.respectTransparency.types false in
theorem cov_pts {Y : Scheme.{0}} {U : Y.Etale} {R : Sieve U} (hR : R ∈ Y.smallEtaleTopology U)
    (x : U.left) : ∃ (V : Y.Etale) (g : V ⟶ U), R g ∧ x ∈ Set.range g.left := by
  have e : R = Sieve.ofArrows (fun a : Σ V : Y.Etale, {g : V ⟶ U // R g} => a.1) (fun a => a.2.1) := by
    ext V h
    constructor
    · intro hh
      exact Sieve.ofArrows_mk (fun a : Σ V : Y.Etale, {g : V ⟶ U // R g} => a.1) (fun a => a.2.1) ⟨V, h, hh⟩
    · rintro ⟨W, a, b, ⟨⟨V', g, hg⟩⟩, rfl⟩; exact R.downward_closed hg a
  rw [e, Scheme.ofArrows_mem_smallEtaleTopology_iff] at hR
  have hx : x ∈ ⋃ a : Σ V : Y.Etale, {g : V ⟶ U // R g}, Set.range a.2.1.left := by rw [hR]; trivial
  simp only [Set.mem_iUnion] at hx
  obtain ⟨⟨V, g, hg⟩, hx⟩ := hx
  exact ⟨V, g, hg, hx⟩

variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀)

set_option backward.isDefEq.respectTransparency.types false in
theorem exists_lift_disjoint_union_of_family (c : TestObjectOverScheme ι f) {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J c).obj U) {I : Type} (V : I → (GeometricFibre₂ f φ₀).Etale)
    (g : ∀ i, V i ⟶ U) (hcov : ∀ q, ∃ i v, (g i).left v = s.down.left q) :
    ∃ (W : (GeometricFibre₂ f φ₀).Etale) (π : W ⟶ U) (s' : (fb J c).obj W) (n : ℕ) (k : Fin n → I)
      (ιj : ∀ j, V (k j) ⟶ W), (fb J c).map π s' = s ∧ (∀ j, ιj j ≫ π = g (k j)) ∧
      Sieve.ofArrows _ ιj ∈ (GeometricFibre₂ f φ₀).smallEtaleTopology W ∧ (∀ j, Mono (ιj j)) ∧
      (∀ (Z : (GeometricFibre₂ f φ₀).Etale) j l (a : Z ⟶ V (k j)) (b : Z ⟶ V (k l)), a ≫ ιj j = b ≫ ιj l → j ≠ l →
        IsEmpty Z.left) := by
  obtain ⟨n, k, s', hs'⟩ := liftSplit (PerfectTestObject.splitP c.1 (TestRingInvertP c.1)) s.down.left (fun x => (V x).left)
    (fun x => (g x).left) (fun x => etL (g x)) hcov
  let π : (∐ fun j => (V (k j)).left) ⟶ U.left := Sigma.desc fun j => (g (k j)).left
  have hπ : Etale π := IsZariskiLocalAtSource.sigmaDesc (fun j => etL (g (k j)))
  let W : (GeometricFibre₂ f φ₀).Etale := Scheme.Etale.mk (π ≫ EtaleCohomologyTheory.eh U)
  let πE : W ⟶ U := EtaleCohomologyTheory.etaleHomMk π rfl
  let ιj : ∀ j, V (k j) ⟶ W := fun j => EtaleCohomologyTheory.etaleHomMk (Sigma.ι (fun j => (V (k j)).left) j) (by
    change Sigma.ι _ j ≫ π ≫ EtaleCohomologyTheory.eh U = _
    rw [Sigma.ι_desc_assoc, EtaleCohomologyTheory.e_w])
  let s'' : (fb J c).obj W := ULift.up (Over.homMk s' (by
    change s' ≫ π ≫ EtaleCohomologyTheory.eh U = y J c
    rw [← Category.assoc]
    exact (congrArg (· ≫ EtaleCohomologyTheory.eh U) hs').trans (Over.w s.down)))
  refine ⟨W, πE, s'', n, k, ιj, ?_, fun j => EtaleCohomologyTheory.e_ext (Sigma.ι_desc _ _), ?_, fun j => ?_, ?_⟩
  · apply ULift.ext
    apply Over.OverMorphism.ext
    exact hs'
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext z
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨j, w, hw⟩ := (sigmaOpenCover (fun j => (V (k j)).left)).exists_eq z
    exact ⟨j, w, hw⟩
  · constructor
    intro Z a b h
    apply EtaleCohomologyTheory.e_ext
    have h' := congrArg (fun t => t.left) h
    simp only [EtaleCohomologyTheory.e_comp_left] at h'
    exact (cancel_mono (Sigma.ι (fun j => (V (k j)).left) j)).1 h'
  · intro Z j l a b w hjl
    have w' := congrArg (fun t => t.left) w
    simp only [EtaleCohomologyTheory.e_comp_left] at w'
    exact isEmpty_of_commSq_sigmaι_of_ne ⟨w'⟩ hjl

theorem exists_lift_disjoint_union_of_covering_sieve (c : TestObjectOverScheme ι f) {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J c).obj U) {R : Sieve U}
    (hR : R ∈ (GeometricFibre₂ f φ₀).smallEtaleTopology U) :
    ∃ (W : (GeometricFibre₂ f φ₀).Etale) (π : W ⟶ U) (s' : (fb J c).obj W) (n : ℕ) (V : Fin n → (GeometricFibre₂ f φ₀).Etale)
      (ιj : ∀ j, V j ⟶ W), (fb J c).map π s' = s ∧ (∀ j, R (ιj j ≫ π)) ∧
      Sieve.ofArrows _ ιj ∈ (GeometricFibre₂ f φ₀).smallEtaleTopology W ∧ (∀ j, Mono (ιj j)) ∧
      (∀ (Z : (GeometricFibre₂ f φ₀).Etale) j l (a : Z ⟶ V j) (b : Z ⟶ V l), a ≫ ιj j = b ≫ ιj l → j ≠ l →
        IsEmpty Z.left) := by
  choose V g hRg hx using cov_pts hR
  obtain ⟨W, π, s', n, k, ιj, h1, h2, h3, h4, h5⟩ := exists_lift_disjoint_union_of_family J c s V g (fun q => by
    obtain ⟨v, hv⟩ := hx (s.down.left q); exact ⟨_, v, hv⟩)
  exact ⟨W, π, s', n, fun j => V (k j), ιj, h1, fun j => by rw [h2]; exact hRg _, h3, h4, h5⟩
end EtaleSheafToFunctor
end
end PerfectRingCohomology
end
