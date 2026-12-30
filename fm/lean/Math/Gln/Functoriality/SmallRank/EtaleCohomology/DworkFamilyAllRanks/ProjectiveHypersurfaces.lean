import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R]

def Frm (M m : ℕ) (F : MvPolynomial (Fin (M + 1)) R) : Prop :=
  ∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B) (u : B),
    eval₂Hom φ (fun l => u * a l) F = u ^ m * eval₂Hom φ a F
def Hyp (M : ℕ) (F : MvPolynomial (Fin (M + 1)) R) {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) : Prop :=
  IsClosedImmersion i ∧ ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ _) a (φ : .of R ⟶ B), IsHomogeneousCoords g a →
    g ≫ ProjSpace.π R M = Spec.map φ → ((∃ z, z ≫ i = g) ↔ eval₂Hom φ.hom a F = 0)
def JacobianCriterion₃ (M : ℕ) (F : MvPolynomial (Fin (M + 1)) R) : Prop :=
  ∀ j : Fin (M + 1), Ideal.span ({F, X j - 1} ∪ {p | ∃ k ≠ j, p = pderiv k F}) = ⊤
def dwF (M : ℕ) (c τ : R) : MvPolynomial (Fin (M + 1)) R :=
  ∑ k : Fin (M + 1), C (if k = 0 then c else 1) * X k ^ (M + 1) - C (((M + 1 : ℕ) : R) * τ) * ∏ k, X k
def fermatDiagonalForm (M m : ℕ) (a : Fin (M + 1) → R) : MvPolynomial (Fin (M + 1)) R :=
  ∑ k : Fin (M + 1), C (a k) * X k ^ m

namespace T
def HypersurfaceExists₂ : Prop := ∀ (R : Type) [CommRing R] (M m : ℕ) (F : MvPolynomial (Fin (M + 1)) R), 0 < m →
  Frm M m F → ∃ (X : Scheme.{0}) (i : X ⟶ Proj (HomogeneousGrading₂ R M)), Hyp M F i
def HypersurfaceSmoothProjective₂ : Prop := ∀ (R : Type) [CommRing R] (M m : ℕ) (F : MvPolynomial (Fin (M + 1)) R) (X : Scheme.{0})
  (i : X ⟶ Proj (HomogeneousGrading₂ R M)), 1 ≤ M → 0 < m → Frm M m F → Hyp M F i → JacobianCriterion₃ M F →
  SmoothOfRelativeDimension (M - 1) (i ≫ ProjSpace.π R M) ∧ UnitarySimilitudeShimura.IsProj (i ≫ ProjSpace.π R M)
def DworkFormJacobianCriterion₂ : Prop := ∀ (R : Type) [CommRing R] (M : ℕ), 1 ≤ M →
  (∀ c τ : R, Frm M (M + 1) (dwF M c τ) ∧ (IsUnit ((M + 1 : ℕ) : R) → IsUnit c →
    IsUnit (τ ^ (M + 1) - c) → JacobianCriterion₃ M (dwF M c τ))) ∧
  ∀ (m : ℕ) (a : Fin (M + 1) → R), 0 < m → Frm M m (fermatDiagonalForm M m a) ∧ (IsUnit (m : R) → (∀ k, IsUnit (a k)) →
    JacobianCriterion₃ M (fermatDiagonalForm M m a))
def HypersurfaceFieldPoints₂ : Prop := ∀ (R : Type) [CommRing R] (M : ℕ) (F : MvPolynomial (Fin (M + 1)) R) (X : Scheme.{0})
  (i : X ⟶ Proj (HomogeneousGrading₂ R M)), Hyp M F i → ∀ (K : Type) [Field K] (φ : R →+* K),
  (∀ z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π R M) φ, ∃ a, IsHomogeneousCoords (B := .of K) (z.1 ≫ i) a ∧ a ≠ 0 ∧ eval₂Hom φ a F = 0) ∧
  (∀ a : Fin (M + 1) → K, a ≠ 0 → eval₂Hom φ a F = 0 → ∃ z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π R M) φ,
    IsHomogeneousCoords (B := .of K) (z.1 ≫ i) a) ∧
  ∀ (z z' : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π R M) φ) a a', IsHomogeneousCoords (B := .of K) (z.1 ≫ i) a →
    IsHomogeneousCoords (B := .of K) (z'.1 ≫ i) a' → (z = z' ↔ ∃ u : K, u ≠ 0 ∧ a' = fun k => u * a k)
def HypersurfaceBaseChangeAllRanks : Prop := ∀ (R A : Type) [CommRing R] [CommRing A] (M : ℕ) (F : MvPolynomial (Fin (M + 1)) R)
  (X : Scheme.{0}) (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (φ : R →+* A), Hyp M F i →
  ∃ i' : UnitarySimilitudeShimura.bc (i ≫ ProjSpace.π R M) φ ⟶ Proj (HomogeneousGrading₂ A M), Hyp M (MvPolynomial.map φ F) i' ∧
    i' ≫ ProjSpace.π A M = pullback.snd _ _ ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ UnitarySimilitudeShimura.bc (i ≫ ProjSpace.π R M) φ) a, IsHomogeneousCoords (g ≫ i') a →
      IsHomogeneousCoords (g ≫ pullback.fst _ _ ≫ i) a
def HypersurfaceSubstitutionAut : Prop := ∀ (R : Type) [CommRing R] (M : ℕ) (F : MvPolynomial (Fin (M + 1)) R) (X : Scheme.{0})
  (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (ξ : Fin (M + 1) → Rˣ) (p : Equiv.Perm (Fin (M + 1))) (v : Rˣ), Hyp M F i →
  (∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B),
    eval₂Hom φ (fun k => φ (ξ k) * a (p k)) F = φ v * eval₂Hom φ a F) →
  ∃ α : X ⟶ X, IsIso α ∧ α ≫ i ≫ ProjSpace.π R M = i ≫ ProjSpace.π R M ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) a (φ : .of R ⟶ B), IsHomogeneousCoords (g ≫ i) a →
      g ≫ i ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ α ≫ i) (fun k => φ.hom (ξ k) * a (p k))
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace T
def SemilinearAutExists : Prop := ∀ (R : Type) [CommRing R] (M : ℕ) (F : MvPolynomial (Fin (M + 1)) R) (X : Scheme.{0})
  (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (θ : R ≃+* R) (ξ : Fin (M + 1) → Rˣ) (p : Equiv.Perm (Fin (M + 1))) (v : Rˣ), Hyp M F i →
  (∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B),
    eval₂Hom (φ.comp θ.toRingHom) (fun k => φ (ξ k) * a (p k)) F = φ v * eval₂Hom φ a F) →
  ∃ α : X ⟶ X, IsIso α ∧
    α ≫ i ≫ ProjSpace.π R M = i ≫ ProjSpace.π R M ≫ Spec.map (CommRingCat.ofHom θ.toRingHom) ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) a (φ : .of R ⟶ B), IsHomogeneousCoords (g ≫ i) a →
      g ≫ i ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ α ≫ i) (fun k => φ.hom (ξ k) * a (p k))
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.HypersurfaceAutomorphismAnyRank
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R A : Type} [CommRing R] [CommRing A] {N : ℕ}

theorem nb {T : Scheme.{0}} (f : T ⟶ Proj (HomogeneousGrading₂ R N)) (x : T) :
    ∃ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (a : Fin (N + 1) → B),
      IsOpenImmersion g ∧ x ∈ Set.range g ∧ IsHomogeneousCoords (g ≫ f) a := by
  obtain ⟨i, hi⟩ := exists_mem_range_ch (f x)
  obtain ⟨W, hW, hx, hle⟩ := exists_isAffineOpen_mem_and_subset (X := T) (x := x)
    (U := f ⁻¹ᵁ (ch R N i).opensRange) hi
  obtain ⟨a, ha⟩ := co_of_range (hW.fromSpec ≫ f) i (by
    rintro _ ⟨z, rfl⟩
    have h1 : hW.fromSpec z ∈ (W : Set T) := hW.range_fromSpec ▸ ⟨z, rfl⟩
    have h2 := hle h1
    rw [Scheme.Hom.comp_apply]
    exact h2)
  exact ⟨_, hW.fromSpec, a, inferInstance, by rw [hW.range_fromSpec]; exact hx, ha⟩

theorem gl {T : Scheme.{0}} (f : T ⟶ Proj (HomogeneousGrading₂ R N)) (s : T ⟶ Spec (.of A))
    (W : ∀ B : CommRingCat.{0}, (CommRingCat.of A ⟶ B) → (Fin (N + 1) → B) → Fin (N + 1) → B)
    (wn : ∀ (B C : CommRingCat.{0}) (ψ : .of A ⟶ B) (θ : B ⟶ C) a,
      W C (ψ ≫ θ) (fun l => θ.hom (a l)) = fun l => θ.hom (W B ψ a l))
    (wu : ∀ B ψ a, (∃ i, IsUnit (a i)) → ∃ i, IsUnit (W B ψ a i))
    (ws : ∀ (B : CommRingCat.{0}) ψ a (u : B), IsUnit u → W B ψ (fun l => u * a l) = fun l => u * W B ψ a l) :
    ∃ μ : T ⟶ Proj (HomogeneousGrading₂ A N), μ ≫ ProjSpace.π A N = s ∧
      ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) a (ψ : .of A ⟶ B), IsHomogeneousCoords (g ≫ f) a → g ≫ s = Spec.map ψ →
        IsHomogeneousCoords (g ≫ μ) (W B ψ a) := by
  let Rel : ∀ B : CommRingCat.{0}, (Spec B ⟶ T) → (Spec B ⟶ Proj (HomogeneousGrading₂ A N)) → Prop := fun B g h =>
    ∃ a, ∃ ψ : .of A ⟶ B, IsHomogeneousCoords (g ≫ f) a ∧ g ≫ s = Spec.map ψ ∧ h ≫ ProjSpace.π A N = Spec.map ψ ∧
      IsHomogeneousCoords h (W B ψ a)
  have ex : ∀ (B : CommRingCat.{0}) (a : Fin (N + 1) → B) (ψ : .of A ⟶ B), (∃ i, IsUnit (a i)) →
      ∃ k : Spec B ⟶ Proj (HomogeneousGrading₂ A N), k ≫ ProjSpace.π A N = Spec.map ψ ∧ IsHomogeneousCoords k (W B ψ a) := by
    intro B a ψ h
    obtain ⟨i, hi⟩ := wu B ψ a h
    obtain ⟨k, h1, h2⟩ := exists_isHomogeneousCoordsInChart (N := N) (Spec.map ψ) (W B ψ a) i hi
    exact ⟨k, h2, i, h1⟩
  have tot : ∀ x, ∃ B g h, IsOpenImmersion g ∧ x ∈ Set.range g ∧ Rel B g h := fun x => by
    obtain ⟨B, g, a, h1, h2, h3⟩ := nb f x
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (g ≫ s)
    obtain ⟨k, e1, e2⟩ := ex B a ψ h3.unit
    exact ⟨B, g, k, h1, h2, a, ψ, h3, hψ.symm, e1, e2⟩
  have fnc : ∀ B g h h', Rel B g h → Rel B g h' → h = h' := by
    rintro B g h h' ⟨a, φ, h1, h2, h3, h4⟩ ⟨a', φ', h1', h2', h3', h4'⟩
    obtain rfl := Spec.map_injective (h2.symm.trans h2')
    obtain ⟨u, hu, e⟩ := h1.conv h1'
    obtain rfl : a' = _ := funext e
    refine (h4.scale hu).uniq ?_ (h3.trans h3'.symm)
    rw [← ws _ _ _ _ hu]; exact h4'
  have nat : ∀ B C (θ : B ⟶ C) g h, Rel B g h → Rel C (Spec.map θ ≫ g) (Spec.map θ ≫ h) := by
    rintro B C θ g h ⟨a, ψ, h1, h2, h3, h4⟩
    refine ⟨fun l => θ.hom (a l), ψ ≫ θ, ?_, ?_, ?_, ?_⟩
    · rw [Category.assoc]; exact h1.nat θ
    · simp [h2]
    · simp [h3]
    · rw [wn]; exact h4.nat θ
  obtain ⟨μ, hμ⟩ := glue_rel Rel nat fnc tot
  refine ⟨μ, ext_loc _ _ fun x => ?_, fun B g a ψ h e => ?_⟩
  · obtain ⟨B, g, h, h1, h2, a, ψ, r1, r2, r3, r4⟩ := tot x
    refine ⟨_, g, h1, h2, ?_⟩
    rw [← Category.assoc, hμ _ _ _ ⟨a, ψ, r1, r2, r3, r4⟩, r3, r2]
  · obtain ⟨k, h1, h2⟩ := ex B a ψ h.unit
    rwa [hμ _ _ _ ⟨a, ψ, h, e, h1, h2⟩]

theorem sub_ex (ξ : Fin (N + 1) → Rˣ) (p : Equiv.Perm (Fin (N + 1))) :
    ∃ β : Proj (HomogeneousGrading₂ R N) ⟶ Proj (HomogeneousGrading₂ R N), β ≫ ProjSpace.π R N = ProjSpace.π R N ∧
      ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ _) a (φ : .of R ⟶ B), IsHomogeneousCoords g a → g ≫ ProjSpace.π R N = Spec.map φ →
        IsHomogeneousCoords (g ≫ β) (fun k => φ.hom (ξ k) * a (p k)) := by
  obtain ⟨β, h1, h2⟩ := gl (A := R) (𝟙 (Proj (HomogeneousGrading₂ R N))) (ProjSpace.π R N)
    (fun B φ a k => φ.hom (ξ k) * a (p k))
    (fun B C ψ θ a => by funext k; simp [map_mul])
    (fun B ψ a ⟨i, hi⟩ => ⟨p.symm i, ((ξ _).isUnit.map ψ.hom).mul (by simpa using hi)⟩)
    (fun B ψ a u hu => by funext k; ring)
  exact ⟨β, h1, fun B g a φ h e => h2 B g a φ (by simpa using h) e⟩

theorem base (φ : R →+* A) : ∃ b : Proj (HomogeneousGrading₂ A N) ⟶ Proj (HomogeneousGrading₂ R N),
    IsPullback b (ProjSpace.π A N) (ProjSpace.π R N) (Spec.map (CommRingCat.ofHom φ)) ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ Proj (HomogeneousGrading₂ A N)) a, IsHomogeneousCoords g a → IsHomogeneousCoords (g ≫ b) a := by
  obtain ⟨b, b1, b2⟩ := gl (A := R) (𝟙 (Proj (HomogeneousGrading₂ A N)))
    (ProjSpace.π A N ≫ Spec.map (CommRingCat.ofHom φ)) (fun B _ a => a)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ h => h) (fun _ _ _ _ _ => rfl)
  have b3 : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ Proj (HomogeneousGrading₂ A N)) a, IsHomogeneousCoords g a → IsHomogeneousCoords (g ≫ b) a := fun B g a h => by
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (g ≫ ProjSpace.π A N ≫ Spec.map (CommRingCat.ofHom φ))
    exact b2 B g a ψ (by simpa using h) hψ.symm
  obtain ⟨d, d1, d2⟩ := gl (A := A) (pullback.fst (ProjSpace.π R N) (Spec.map (CommRingCat.ofHom φ)))
    (pullback.snd _ _) (fun B _ a => a)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ h => h) (fun _ _ _ _ _ => rfl)
  let c : Proj (HomogeneousGrading₂ A N) ⟶ pullback (ProjSpace.π R N) (Spec.map (CommRingCat.ofHom φ)) :=
    pullback.lift b (ProjSpace.π A N) b1
  have c1 : c ≫ pullback.fst _ _ = b := pullback.lift_fst _ _ _
  have c2 : c ≫ pullback.snd _ _ = ProjSpace.π A N := pullback.lift_snd _ _ _
  have cd : c ≫ d = 𝟙 _ := ext_loc _ _ fun x => by
    obtain ⟨B, g, a, h1, h2, h3⟩ := nb (𝟙 (Proj (HomogeneousGrading₂ A N))) x
    rw [Category.comp_id] at h3
    refine ⟨_, g, h1, h2, ?_⟩
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (g ≫ ProjSpace.π A N)
    have := d2 B (g ≫ c) a ψ (by rw [Category.assoc, c1]; exact b3 B g a h3)
      (by rw [Category.assoc, c2, hψ])
    rw [Category.comp_id]
    rw [← Category.assoc]
    refine this.uniq h3 ?_
    simp only [Category.assoc, d1, c2]
  have db : d ≫ b = pullback.fst _ _ := ext_loc _ _ fun x => by
    obtain ⟨B, g, a, h1, h2, h3⟩ := nb (pullback.fst (ProjSpace.π R N) (Spec.map (CommRingCat.ofHom φ))) x
    refine ⟨_, g, h1, h2, ?_⟩
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (g ≫ pullback.snd _ _)
    have := b3 B _ a (d2 B g a ψ h3 hψ.symm)
    rw [← Category.assoc]
    refine this.uniq h3 ?_
    simp only [Category.assoc, b1]
    rw [← Category.assoc d, d1, pullback.condition]
  refine ⟨b, IsPullback.of_iso_pullback ⟨b1⟩ ⟨c, d, cd, ?_⟩ c1 c2, b3⟩
  apply pullback.hom_ext
  · rw [Category.assoc, c1, db, Category.id_comp]
  · rw [Category.assoc, c2, d1, Category.id_comp]
end DworkFamily.DworkGeometryAllRanks.HypersurfaceAutomorphismAnyRank
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.HypersurfaceAutomorphismAnyRank
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] {M : ℕ}

theorem lift_ex {F : MvPolynomial (Fin (M + 1)) R} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} (h : Hyp M F i)
    (ξ : Fin (M + 1) → Rˣ) (p : Equiv.Perm (Fin (M + 1))) (v : Rˣ)
    (hv : ∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B),
      eval₂Hom φ (fun k => φ (ξ k) * a (p k)) F = φ v * eval₂Hom φ a F)
    {β : Proj (HomogeneousGrading₂ R M) ⟶ Proj (HomogeneousGrading₂ R M)} (b1 : β ≫ ProjSpace.π R M = ProjSpace.π R M)
    (b2 : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ _) a (φ : .of R ⟶ B), IsHomogeneousCoords g a →
      g ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ β) (fun k => φ.hom (ξ k) * a (p k))) :
    ∃ α : X ⟶ X, α ≫ i = i ≫ β := by
  have := h.1
  have tot : ∀ x, ∃ (B : CommRingCat.{0}) (g : Spec B ⟶ X) (k : Spec B ⟶ X), IsOpenImmersion g ∧
      x ∈ Set.range g ∧ k ≫ i = g ≫ i ≫ β := fun x => by
    obtain ⟨B, g, a, h1, h2, h3⟩ := nb i x
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ i ≫ ProjSpace.π R M)
    have e0 : g ≫ i ≫ ProjSpace.π R M = Spec.map φ := hφ.symm
    have z := ((h.2 B (g ≫ i) a φ h3 (by rw [Category.assoc, e0])).1 ⟨g, rfl⟩)
    obtain ⟨k, hk⟩ := (h.2 B ((g ≫ i) ≫ β) _ φ (b2 B _ a φ h3 (by rw [Category.assoc, e0]))
      (by rw [Category.assoc, b1, Category.assoc, e0])).2 (by rw [hv, z, mul_zero])
    exact ⟨B, g, k, h1, h2, by rw [hk, Category.assoc]⟩
  obtain ⟨α, hα⟩ := glue_rel (fun B g k => k ≫ i = g ≫ i ≫ β)
    (fun B C θ g k r => by simp only [Category.assoc, r])
    (fun B g k k' r r' => (cancel_mono i).1 (r.trans r'.symm)) tot
  refine ⟨α, ext_loc _ _ fun x => ?_⟩
  obtain ⟨B, g, k, h1, h2, r⟩ := tot x
  refine ⟨_, g, h1, h2, ?_⟩
  rw [← Category.assoc, hα _ _ _ r, r]

theorem comp_eq {ξ ξ' : Fin (M + 1) → Rˣ} {p p' : Equiv.Perm (Fin (M + 1))}
    {β β' : Proj (HomogeneousGrading₂ R M) ⟶ Proj (HomogeneousGrading₂ R M)} (b1 : β ≫ ProjSpace.π R M = ProjSpace.π R M)
    (c1 : β' ≫ ProjSpace.π R M = ProjSpace.π R M)
    (b2 : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ _) a (φ : .of R ⟶ B), IsHomogeneousCoords g a →
      g ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ β) (fun k => φ.hom (ξ k) * a (p k)))
    (c2 : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ _) a (φ : .of R ⟶ B), IsHomogeneousCoords g a →
      g ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ β') (fun k => φ.hom (ξ' k) * a (p' k)))
    (e : ∀ k, ξ' k * ξ (p' k) = 1 ∧ p (p' k) = k) : β ≫ β' = 𝟙 _ := ext_loc _ _ fun x => by
  obtain ⟨B, g, a, h1, h2, h3⟩ := nb (𝟙 (Proj (HomogeneousGrading₂ R M))) x
  rw [Category.comp_id] at h3
  refine ⟨_, g, h1, h2, ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ ProjSpace.π R M)
  have h4 := c2 B (g ≫ β) _ φ (b2 B g a φ h3 hφ.symm) (by rw [Category.assoc, b1, hφ])
  have e2 : (fun k => φ.hom (ξ' k) * (φ.hom (ξ (p' k)) * a (p (p' k)))) = a := by
    funext k
    obtain ⟨e1, e3⟩ := e k
    rw [e3, ← mul_assoc, ← map_mul, ← Units.val_mul, e1]
    simp
  rw [e2] at h4
  rw [Category.comp_id, ← Category.assoc]
  exact h4.uniq h3 (by simp only [Category.assoc, c1, b1])
end DworkFamily.DworkGeometryAllRanks.HypersurfaceAutomorphismAnyRank

namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
open HypersurfaceAutomorphismAnyRank

theorem aut : T.HypersurfaceSubstitutionAut := by
  intro R _ M F X i ξ p v h hv
  have := h.1
  obtain ⟨β, b1, b2⟩ := sub_ex ξ p
  let ξ' : Fin (M + 1) → Rˣ := fun k => (ξ (p.symm k))⁻¹
  obtain ⟨β', c1, c2⟩ := sub_ex ξ' p.symm
  have hv' : ∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B),
      eval₂Hom φ (fun k => φ (ξ' k) * a (p.symm k)) F = φ (v⁻¹ : Rˣ) * eval₂Hom φ a F := by
    intro B _ φ a
    have h1 := hv B φ (fun k => φ (ξ' k) * a (p.symm k))
    have e : (fun k => φ (ξ k) * (φ (ξ' (p k)) * a (p.symm (p k)))) = a := by
      funext k
      rw [← mul_assoc, ← map_mul, ← Units.val_mul]
      simp [ξ']
    rw [e] at h1
    rw [h1, ← mul_assoc, ← map_mul, ← Units.val_mul]
    simp
  obtain ⟨α, hα⟩ := lift_ex h ξ p v hv b1 b2
  obtain ⟨α', hα'⟩ := lift_ex h ξ' p.symm v⁻¹ hv' c1 c2
  have bb : β ≫ β' = 𝟙 _ := comp_eq b1 c1 b2 c2 fun k => ⟨by simp [ξ'], by simp⟩
  have bb' : β' ≫ β = 𝟙 _ := comp_eq c1 b1 c2 b2 fun k => ⟨by simp [ξ'], by simp⟩
  refine ⟨α, ⟨α', ?_, ?_⟩, ?_, fun B g a φ hg e => ?_⟩
  · rw [← cancel_mono i, Category.assoc, hα', reassoc_of% hα, bb]; simp
  · rw [← cancel_mono i, Category.assoc, hα, reassoc_of% hα', bb']; simp
  · rw [reassoc_of% hα, b1]
  · rw [hα, ← Category.assoc]
    exact b2 B _ a φ hg (by rw [Category.assoc, e])

theorem bc : T.HypersurfaceBaseChangeAllRanks := by
  intro R A _ _ M F X i φ h
  have := h.1
  obtain ⟨b, hb, hc⟩ := base (N := M) φ
  have w : pullback.fst (i ≫ ProjSpace.π R M) (UnitarySimilitudeShimura.spectrumMap₂ φ) ≫ i ≫ ProjSpace.π R M =
      pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ φ := pullback.condition
  let i' : UnitarySimilitudeShimura.bc (i ≫ ProjSpace.π R M) φ ⟶ Proj (HomogeneousGrading₂ A M) :=
    hb.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _) (by rw [Category.assoc]; exact w)
  have i1 : i' ≫ b = pullback.fst _ _ ≫ i := hb.lift_fst _ _ _
  have i2 : i' ≫ ProjSpace.π A M = pullback.snd _ _ := hb.lift_snd _ _ _
  have sq : IsPullback i' (pullback.fst _ _) b i := IsPullback.of_right
    (by rw [i2]; exact (IsPullback.of_hasPullback (i ≫ ProjSpace.π R M) (UnitarySimilitudeShimura.spectrumMap₂ φ)).flip) i1 hb.flip
  have ci : IsClosedImmersion i' :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip h.1
  refine ⟨i', ⟨ci, fun B g a ψ hg eg => ?_⟩, i2, fun B g a hg => ?_⟩
  · have hg' := hc B g a hg
    have e' : (g ≫ b) ≫ ProjSpace.π R M = Spec.map (CommRingCat.ofHom φ ≫ ψ) := by
      rw [Category.assoc, hb.w, ← Category.assoc, eg, Spec.map_comp]
    have key := h.2 B (g ≫ b) a (CommRingCat.ofHom φ ≫ ψ) hg' e'
    have ev : eval₂Hom ψ.hom a (MvPolynomial.map φ F) = eval₂Hom (CommRingCat.ofHom φ ≫ ψ).hom a F :=
      eval₂_map _ _ _ _
    rw [ev, ← key]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z ≫ pullback.fst _ _, by rw [Category.assoc, ← i1, Category.assoc]⟩
    · rintro ⟨z₀, hz⟩
      refine ⟨pullback.lift z₀ (g ≫ ProjSpace.π A M) ?_, ?_⟩
      · rw [← Category.assoc, hz, Category.assoc, Category.assoc, hb.w]
      · apply hb.hom_ext
        · rw [Category.assoc, i1, pullback.lift_fst_assoc, hz]
        · rw [Category.assoc, i2, pullback.lift_snd]
  · have := hc B _ a hg
    rwa [Category.assoc, i1] at this
end DworkFamily.DworkGeometryAllRanks

end
end
section
open MvPolynomial
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace DworkJacobianCriterionAnyRank
variable {R : Type} [CommRing R]

theorem isForm_diagonalForm₂_for_fermat (M m : ℕ) (a : Fin (M + 1) → R) : Frm M m (fermatDiagonalForm M m a) := by
  intro B _ φ b u
  unfold fermatDiagonalForm
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_pow]
  ring

theorem isForm_dworkForm₂ (M : ℕ) (c τ : R) : Frm M (M + 1) (dwF M c τ) := by
  intro B _ φ b u
  unfold dwF
  have h1 : ∀ a : Fin (M + 1) → B, eval₂Hom φ a (∑ k : Fin (M + 1), C (if k = 0 then c else 1) * X k ^ (M + 1)) =
      ∑ k : Fin (M + 1), φ (if k = 0 then c else 1) * a k ^ (M + 1) := fun a => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, eval₂Hom_C, eval₂Hom_X']
  have h2 : ∀ (e : R) (a : Fin (M + 1) → B),
      eval₂Hom φ a (C e * ∏ k : Fin (M + 1), (X k : MvPolynomial (Fin (M + 1)) R)) = φ e * ∏ k, a k := fun e a => by
    rw [map_mul, eval₂Hom_C, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun k _ => eval₂Hom_X' _ _ _
  rw [map_sub, map_sub, h1, h1, h2, h2, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]; ring
  · ring

theorem X_mul_pderiv_sum_C_mul_X_pow (M m : ℕ) (b : Fin (M + 1) → R) (k : Fin (M + 1)) :
    X k * pderiv k (∑ l : Fin (M + 1), C (b l) * X l ^ m) =
      (m : MvPolynomial (Fin (M + 1)) R) * (C (b k) * X k ^ m) := by
  rw [map_sum, Finset.mul_sum, Finset.sum_eq_single k]
  · rw [pderiv_C_mul, pderiv_pow, pderiv_X_self]
    cases m with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring
  · intro l _ hl
    rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne hl]
    simp
  · simp

theorem X_mul_pderiv_prod_X_finset {M : ℕ} (k : Fin (M + 1)) (s : Finset (Fin (M + 1))) :
    X k * pderiv k (∏ l ∈ s, (X l : MvPolynomial (Fin (M + 1)) R)) =
      if k ∈ s then ∏ l ∈ s, X l else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.prod_insert hl, pderiv_mul]
    by_cases e : l = k
    · subst e
      have h0 : X l * pderiv l (∏ l ∈ s, (X l : MvPolynomial (Fin (M + 1)) R)) = 0 := by
        rw [ih, if_neg hl]
      simp only [Finset.mem_insert, true_or, if_true, pderiv_X_self]
      linear_combination X l * h0
    · rw [pderiv_X_of_ne e]
      by_cases hk : k ∈ s
      · rw [if_pos (Finset.mem_insert_of_mem hk)]
        rw [if_pos hk] at ih
        linear_combination X l * ih
      · rw [if_neg (by simp [hk, Ne.symm e])]
        rw [if_neg hk] at ih
        linear_combination X l * ih

theorem X_mul_pderiv_prod_X {M : ℕ} (k : Fin (M + 1)) :
    X k * pderiv k (∏ l : Fin (M + 1), (X l : MvPolynomial (Fin (M + 1)) R)) = ∏ l, X l := by
  rw [X_mul_pderiv_prod_X_finset, if_pos (Finset.mem_univ k)]

theorem fermat_one_eq_zero_of_diagonalForm_singular {Q : Type} [CommRing Q] (M m : ℕ) (j : Fin (M + 1)) (x co : Fin (M + 1) → Q)
    (hm : IsUnit (m : Q)) (hcj : IsUnit (co j)) (hF : ∑ k, co k * x k ^ m = 0) (hj : x j = 1)
    (hd : ∀ k, k ≠ j → (m : Q) * (co k * x k ^ m) = 0) : (1 : Q) = 0 := by
  have hy : ∀ k, k ≠ j → co k * x k ^ m = 0 := fun k hk => by
    have := hd k hk
    exact hm.mul_left_cancel (by rw [this, mul_zero])
  rw [Finset.sum_eq_single j (fun k _ hk => hy k hk) (by simp), hj, one_pow, mul_one] at hF
  rw [hF] at hcj
  exact (isUnit_zero_iff.1 hcj).symm

theorem one_eq_zero_of_dworkForm_singular {Q : Type} [CommRing Q] (M : ℕ) (j : Fin (M + 1)) (x co : Fin (M + 1) → Q) (c τ : Q)
    (hn : IsUnit ((M + 1 : ℕ) : Q)) (hco : ∏ k, co k = c) (hcj : IsUnit (co j))
    (ht : IsUnit (τ ^ (M + 1) - c))
    (hF : ∑ k, co k * x k ^ (M + 1) - ((M + 1 : ℕ) : Q) * τ * ∏ k, x k = 0) (hj : x j = 1)
    (hd : ∀ k, k ≠ j → ((M + 1 : ℕ) : Q) * (co k * x k ^ (M + 1)) - ((M + 1 : ℕ) : Q) * τ * ∏ k, x k = 0) :
    (1 : Q) = 0 := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ k, x k := ⟨_, rfl⟩
  rw [← hP] at hF hd
  have hy : ∀ k, k ≠ j → co k * x k ^ (M + 1) = τ * P := fun k hk =>
    hn.mul_left_cancel (by linear_combination hd k hk)
  have hs : ∑ k, (co k * x k ^ (M + 1) - τ * P) = co j - τ * P := by
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [hy k hk, sub_self]) (by simp), hj, one_pow, mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hw : τ * P = co j := by linear_combination hs - hF
  have hall : ∀ k, co k * x k ^ (M + 1) = co j := fun k => by
    by_cases e : k = j
    · rw [e, hj, one_pow, mul_one]
    · rw [hy k e, hw]
  have hp : c * P ^ (M + 1) = co j ^ (M + 1) := by
    have h1 : ∏ k, (co k * x k ^ (M + 1)) = co j ^ (M + 1) := by
      rw [Finset.prod_congr rfl fun k _ => hall k, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, hco, ← hP] at h1
    exact h1
  have hw2 : τ ^ (M + 1) * P ^ (M + 1) = co j ^ (M + 1) := by rw [← mul_pow, hw]
  have h0 : co j ^ (M + 1) * (τ ^ (M + 1) - c) = 0 := by
    linear_combination (-τ ^ (M + 1)) * hp + c * hw2
  have hu := (hcj.pow (M + 1)).mul ht
  rw [h0] at hu
  exact (isUnit_zero_iff.1 hu).symm

theorem fermat_jacobianCriterion_diagonalForm (M m : ℕ) (a : Fin (M + 1) → R) (hm : IsUnit (m : R)) (ha : ∀ k, IsUnit (a k)) :
    JacobianCriterion₃ M (fermatDiagonalForm M m a) := by
  intro j
  set I := Ideal.span ({fermatDiagonalForm M m a, X j - 1} ∪ {p | ∃ k ≠ j, p = pderiv k (fermatDiagonalForm M m a)}) with hI
  let π := Ideal.Quotient.mk I
  have mem : ∀ p ∈ ({fermatDiagonalForm M m a, X j - 1} ∪ {p | ∃ k ≠ j, p = pderiv k (fermatDiagonalForm M m a)} :
      Set (MvPolynomial (Fin (M + 1)) R)), π p = 0 := fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hp)
  have h1 : (1 : MvPolynomial (Fin (M + 1)) R ⧸ I) = 0 := by
    refine fermat_one_eq_zero_of_diagonalForm_singular M m j (fun k => π (X k)) (fun k => π (C (a k))) ?_ ((ha j).map (π.comp C)) ?_ ?_ ?_
    · rw [← map_natCast (π.comp C)]; exact hm.map _
    · have := mem _ (Or.inl (Or.inl rfl))
      unfold fermatDiagonalForm at this
      simpa only [map_sum, map_mul, map_pow] using this
    · have := mem (X j - 1) (Or.inl (Or.inr rfl))
      rw [map_sub, map_one, sub_eq_zero] at this
      exact this
    · intro k hk
      have h2 := congrArg (π (X k) * ·) (mem _ (Or.inr ⟨k, hk, rfl⟩))
      simp only [mul_zero, ← map_mul] at h2
      unfold fermatDiagonalForm at h2
      rw [X_mul_pderiv_sum_C_mul_X_pow] at h2
      simpa only [map_mul, map_pow, map_natCast] using h2
  exact (Ideal.eq_top_iff_one _).2 (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_one]; exact h1))

theorem X_mul_pderiv_dworkForm₃ (M : ℕ) (c τ : R) (k : Fin (M + 1)) :
    X k * pderiv k (dwF M c τ) = ((M + 1 : ℕ) : MvPolynomial (Fin (M + 1)) R) *
      (C (if k = 0 then c else 1) * X k ^ (M + 1)) - C (((M + 1 : ℕ) : R) * τ) * ∏ l, X l := by
  unfold dwF
  rw [map_sub, mul_sub, X_mul_pderiv_sum_C_mul_X_pow, pderiv_C_mul, mul_left_comm (X k), X_mul_pderiv_prod_X]

theorem jacobianCriterion_dworkForm₂ (M : ℕ) (c τ : R) (hn : IsUnit ((M + 1 : ℕ) : R)) (hc : IsUnit c)
    (ht : IsUnit (τ ^ (M + 1) - c)) : JacobianCriterion₃ M (dwF M c τ) := by
  intro j
  set I := Ideal.span ({dwF M c τ, X j - 1} ∪ {p | ∃ k ≠ j, p = pderiv k (dwF M c τ)}) with hI
  let π := Ideal.Quotient.mk I
  have mem : ∀ p ∈ ({dwF M c τ, X j - 1} ∪ {p | ∃ k ≠ j, p = pderiv k (dwF M c τ)} :
      Set (MvPolynomial (Fin (M + 1)) R)), π p = 0 := fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hp)
  have hcj : IsUnit (if j = 0 then c else 1 : R) := by split_ifs <;> simp [hc]
  have hpr : ∏ k : Fin (M + 1), (if k = 0 then c else 1 : R) = c := by simp
  have h1 : (1 : MvPolynomial (Fin (M + 1)) R ⧸ I) = 0 := by
    refine one_eq_zero_of_dworkForm_singular M j (fun k => π (X k)) (fun k => π (C (if k = 0 then c else 1))) (π (C c)) (π (C τ))
      ?_ ?_ (hcj.map (π.comp C)) (?_) ?_ ?_ ?_
    · rw [← map_natCast (π.comp C)]; exact hn.map _
    · calc ∏ k, π (C (if k = 0 then c else 1)) = (π.comp C) (∏ k : Fin (M + 1), (if k = 0 then c else 1 : R)) :=
            (map_prod (π.comp C) _ _).symm
        _ = _ := by rw [hpr]; rfl
    · have := ht.map (π.comp C)
      simpa only [map_sub, map_pow, RingHom.comp_apply] using this
    · have := mem _ (Or.inl (Or.inl rfl))
      unfold dwF at this
      simpa only [map_sub, map_sum, map_mul, map_pow, map_prod, map_natCast] using this
    · have := mem (X j - 1) (Or.inl (Or.inr rfl))
      rw [map_sub, map_one, sub_eq_zero] at this
      exact this
    · intro k hk
      have h2 := congrArg (π (X k) * ·) (mem _ (Or.inr ⟨k, hk, rfl⟩))
      simp only [mul_zero, ← map_mul] at h2
      rw [X_mul_pderiv_dworkForm₃] at h2
      simpa only [map_sub, map_mul, map_pow, map_prod, map_natCast] using h2
  exact (Ideal.eq_top_iff_one _).2 (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_one]; exact h1))

end DworkJacobianCriterionAnyRank
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra

theorem dworkFormJacobianCriterion_holds₂ : T.DworkFormJacobianCriterion₂ := fun _ _ M _ =>
  ⟨fun c τ => ⟨DworkJacobianCriterionAnyRank.isForm_dworkForm₂ M c τ, fun hn hc ht => DworkJacobianCriterionAnyRank.jacobianCriterion_dworkForm₂ M c τ hn hc ht⟩,
    fun m a _ => ⟨DworkJacobianCriterionAnyRank.isForm_diagonalForm₂_for_fermat M m a, fun hm ha => DworkJacobianCriterionAnyRank.fermat_jacobianCriterion_diagonalForm M m a hm ha⟩⟩

theorem pts : T.HypersurfaceFieldPoints₂ := by
  intro R _ M F X i h K _ φ
  refine ⟨fun z => ?_, fun a ha e => ?_, fun z z' a a' c c' => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := co_field (z.1 ≫ i)
    obtain ⟨j, hj⟩ := ha.unit
    exact ⟨a, ha, fun e => hj.ne_zero (by simp [e]),
      (h.2 _ _ a (CommRingCat.ofHom φ) ha ((Category.assoc _ _ _).trans z.2)).1 ⟨_, rfl⟩⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
    obtain ⟨f, hf, ef⟩ := exists_isHomogeneousCoordsInChart (B := .of K) (UnitarySimilitudeShimura.spectrumMap₂ φ) a j (isUnit_iff_ne_zero.2 hj)
    obtain ⟨z, rfl⟩ := (h.2 _ f a (CommRingCat.ofHom φ) ⟨j, hf⟩ ef).2 e
    exact ⟨⟨z, by simpa using ef⟩, j, hf⟩
  · subst e
    obtain ⟨u, hu, e⟩ := c.conv c'
    exact ⟨u, hu.ne_zero, funext e⟩
  · rintro ⟨u, hu, rfl⟩
    have := h.1
    exact Subtype.ext ((cancel_mono i).1 ((c.scale (isUnit_iff_ne_zero.2 hu)).uniq c'
      (by rw [Category.assoc, Category.assoc, z.2, z'.2])))
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace HypersurfaceSmoothnessAnyRank
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] {M : ℕ} (m : ℕ) (F : MvPolynomial (Fin (M + 1)) R) {B : CommRingCat.{0}}

def V (c : ℕ) (φ : R →+* B) (a : Fin (M + 1) → B) : Fin (M + 1 + 1) → B :=
  Fin.cons (c * eval₂Hom φ a F) fun l => a l ^ m
def Rel (c : ℕ) (B : CommRingCat.{0}) (g : Spec B ⟶ Proj (HomogeneousGrading₂ R M)) (h : Spec B ⟶ Proj (HomogeneousGrading₂ R (M + 1))) : Prop :=
  ∃ a, ∃ φ : .of R ⟶ B, IsHomogeneousCoords g a ∧ g ≫ ProjSpace.π R M = Spec.map φ ∧ h ≫ ProjSpace.π R (M + 1) = Spec.map φ ∧
    IsHomogeneousCoords h (V m F c φ.hom a)

theorem rel_ex (c) {g : Spec B ⟶ Proj (HomogeneousGrading₂ R M)} {a} {φ : .of R ⟶ B} (h : IsHomogeneousCoords g a) :
    ∃ k, k ≫ ProjSpace.π R (M + 1) = Spec.map φ ∧ IsHomogeneousCoords k (V m F c φ.hom a) := by
  obtain ⟨i, hi⟩ := h.unit
  obtain ⟨k, h1, h2⟩ := exists_isHomogeneousCoordsInChart (N := M + 1) (Spec.map φ) (V m F c φ.hom a) i.succ (hi.pow m)
  exact ⟨k, h2, _, h1⟩

theorem mu_ex (hF : Frm M m F) (c) : ∃ μ : Proj (HomogeneousGrading₂ R M) ⟶ Proj (HomogeneousGrading₂ R (M + 1)), μ ≫ ProjSpace.π R (M + 1) = ProjSpace.π R M ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ _) a (φ : .of R ⟶ B), IsHomogeneousCoords g a → g ≫ ProjSpace.π R M = Spec.map φ →
      IsHomogeneousCoords (g ≫ μ) (V m F c φ.hom a) := by
  have tot : ∀ x, ∃ B g h, IsOpenImmersion g ∧ x ∈ Set.range g ∧ Rel m F c B g h := fun x => by
    obtain ⟨i, hi⟩ := exists_mem_range_ch x
    obtain ⟨a, ha⟩ := co_of_range (ch R M i) i le_rfl
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (ch R M i ≫ ProjSpace.π R M)
    obtain ⟨k, h1, h2⟩ := rel_ex m F c (φ := φ) ha
    exact ⟨_, _, k, inferInstance, hi, a, φ, ha, hφ.symm, h1, h2⟩
  refine (glue_rel (Rel m F c) ?_ ?_ tot).elim fun μ hμ => ?_
  rotate_right
  · refine ⟨μ, ext_loc _ _ fun x => ?_, fun B g a φ h e => ?_⟩
    · obtain ⟨B, g, h, h1, h2, r⟩ := tot x
      refine ⟨_, g, h1, h2, ?_⟩
      obtain ⟨a, φ, -, e, e', -⟩ := id r
      rw [← Category.assoc, hμ _ _ _ r, e, e']
    · obtain ⟨k, h1, h2⟩ := rel_ex m F c (φ := φ) h
      rwa [hμ _ _ _ ⟨a, φ, h, e, h1, h2⟩]
  · rintro B C ψ g h ⟨a, φ, h1, h2, h3, h4⟩
    refine ⟨_, φ ≫ ψ, h1.nat ψ, by simp [h2], by simp [h3], ?_⟩
    convert h4.nat ψ using 1
    ext l
    cases l using Fin.cases <;> simp [V, eval₂_comp_left, Function.comp_def]
  · rintro B g h h' ⟨a, φ, h1, h2, h3, h4⟩ ⟨a', φ', h1', h2', h3', h4'⟩
    obtain rfl := Spec.map_injective (h2.symm.trans h2')
    obtain ⟨u, hu, e⟩ := h1.conv h1'
    obtain rfl : a' = _ := funext e
    refine (h4.scale (hu.pow m)).uniq ?_ (h3.trans h3'.symm)
    convert h4' using 1
    ext l
    cases l using Fin.cases
    · simp only [V, Fin.cons_zero, hF _ _ a u]; ring
    · simp [V, mul_pow]

theorem hyp_ex (hF : Frm M m F) : ∃ (X : Scheme.{0}) (i : X ⟶ Proj (HomogeneousGrading₂ R M)), Hyp M F i := by
  obtain ⟨μ, e, h⟩ := mu_ex m F hF 0
  obtain ⟨ν, e', h'⟩ := mu_ex m F hF 1
  refine ⟨_, pullback.fst (pullback.lift μ ν (e.trans e'.symm)) (pullback.diagonal (ProjSpace.π R (M + 1))),
    inferInstance, fun B g a φ hg eg => ⟨?_, fun h0 => ?_⟩⟩
  · rintro ⟨z, hz⟩
    have c := z ≫= pullback.condition (f := pullback.lift μ ν (e.trans e'.symm))
      (g := pullback.diagonal (ProjSpace.π R (M + 1)))
    rw [← Category.assoc, hz] at c
    have c1 := c =≫ pullback.fst _ _
    have c2 := c =≫ pullback.snd _ _
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
      pullback.diagonal_snd] at c1 c2
    obtain ⟨u, -, hu⟩ := (h B g a φ hg eg).conv ((c1.trans c2.symm) ▸ h' B g a φ hg eg)
    simpa [V] using hu 0
  · have : g ≫ μ = g ≫ ν := (h B g a φ hg eg).uniq (by
      convert h' B g a φ hg eg using 1; simp only [V, h0, mul_zero]) (by simp [e, e'])
    exact ⟨pullback.lift g (g ≫ μ) (by
      ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
        pullback.diagonal_snd, Category.comp_id, this]), pullback.lift_fst _ _ _⟩

abbrev Ch (j : Fin (M + 1)) : Type :=
  MvPolynomial (Fin (M + 1)) R ⧸ Ideal.span (Set.range ![F, X j - 1])

theorem mk_chart_generator_eq_zero (j k) : Ideal.Quotient.mk (Ideal.span (Set.range ![F, X j - 1])) (![F, X j - 1] k) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨k, rfl⟩)
theorem eval_chartRing_eq_mk (j) (p) : eval₂Hom (algebraMap R (Ch F j)) (fun l => Ideal.Quotient.mk _ (X l)) p =
    Ideal.Quotient.mk _ p := by
  refine DFunLike.congr_fun (?_ : _ = Ideal.Quotient.mk _) p
  ext <;> simp
  rfl

theorem chart {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} (h : Hyp M F i) (j) :
    ∃ g : Spec (.of (Ch F j)) ⟶ X, IsOpenImmersion g ∧ (∀ x, i x ∈ Set.range (ch R M j) → x ∈ Set.range g) ∧
      g ≫ i ≫ ProjSpace.π R M = Spec.map (CommRingCat.ofHom (algebraMap R (Ch F j))) := by
  have := h.1
  have one : (Ideal.Quotient.mk _ (MvPolynomial.X j) : Ch F j) = 1 := sub_eq_zero.1 (mk_chart_generator_eq_zero F j 1)
  obtain ⟨f, hf, ef⟩ := exists_isHomogeneousCoordsInChart (B := .of (Ch F j)) (Spec.map (CommRingCat.ofHom (algebraMap R (Ch F j))))
    (fun l => Ideal.Quotient.mk _ (MvPolynomial.X l)) j (one ▸ isUnit_one)
  obtain ⟨g, hg⟩ := (h.2 _ f _ _ ⟨j, hf⟩ ef).2 ((eval_chartRing_eq_mk F j F).trans (mk_chart_generator_eq_zero F j 0))
  obtain ⟨ψ, eψ, -, hψ⟩ := id hf
  simp only [one, mul_one] at hψ
  rw [eψ, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp] at ef
  have hR := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective ef)) r
  let E := eval₂Hom (algebraMap R _) (ProjSpace.ratio R M j)
  have hE : ψ.comp E = Ideal.Quotient.mk _ := by
    ext r
    · exact (congrArg ψ (eval₂Hom_C _ _ r)).trans (hR r)
    · simp [E, hψ]
  have hs : Function.Surjective ψ := .of_comp (g := E) (by
    rw [← RingHom.coe_comp, hE]; exact Ideal.Quotient.mk_surjective)
  have sE : Function.Surjective E := fun x => by
    have : x ∈ Algebra.adjoin R (Set.range (ProjSpace.ratio R M j)) := by simp [ProjSpace.adjoin_range_ratio]
    rwa [Algebra.adjoin_range_eq_range_aeval] at this
  let k := pullback.lift g _ (hg.trans eψ)
  have : IsAffine (pullback i (ch R M j)) := isAffine_of_isAffineHom (pullback.snd _ _)
  let t := (pullback i (ch R M j)).isoSpec
  obtain ⟨χ, hχ⟩ := Spec.map_surjective (t.inv ≫ pullback.snd i (ch R M j))
  have h0 := (h.2 _ (Spec.map χ ≫ ch R M j) (fun l => χ.hom (ProjSpace.ratio R M j l))
    (CommRingCat.ofHom (algebraMap R _) ≫ χ)
    ⟨j, χ.hom, rfl, by simp [ProjSpace.ratio_self], by simp [ProjSpace.ratio_self]⟩
    (by simp [ProjSpace.awayι_comp_π])).1 ⟨t.inv ≫ pullback.fst _ _, by simp [hχ, pullback.condition]⟩
  replace h0 : χ.hom (E F) = 0 := (map_eval₂Hom _ _ _ _).trans h0
  let κ : Ch F j →+* _ := Ideal.Quotient.lift _ (χ.hom.comp E) fun p hp =>
    (Ideal.span_le (I := RingHom.ker (χ.hom.comp E))).2 (by
      rintro _ ⟨l, rfl⟩
      fin_cases l
      · exact h0
      · simp [E, ProjSpace.ratio_self]) hp
  have hκ : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom κ = χ := by
    ext x
    obtain ⟨p, rfl⟩ := sE x
    exact congrArg κ (DFunLike.congr_fun hE p)
  have e1 : k ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  have e2 : (t.hom ≫ Spec.map (CommRingCat.ofHom κ)) ≫ Spec.map (CommRingCat.ofHom ψ) = pullback.snd _ _ := by
    rw [Category.assoc, ← Spec.map_comp, hκ, hχ, t.hom_inv_id_assoc]
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom ψ) hs
  have : IsIso k := ⟨t.hom ≫ Spec.map (CommRingCat.ofHom κ), by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom ψ)), Category.assoc, e2, e1, Category.id_comp], by
    rw [← cancel_mono (pullback.snd _ _), Category.assoc, e1, e2, Category.id_comp]⟩
  have e3 : k ≫ pullback.fst _ _ = g := pullback.lift_fst _ _ _
  refine ⟨g, e3 ▸ inferInstance, fun x hx => ?_, by
    rw [← Category.assoc, hg, eψ, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp, ef]⟩
  obtain ⟨y, rfl⟩ : x ∈ Set.range (pullback.fst i (ch R M j)) := by rwa [Scheme.Pullback.range_fst]
  exact ⟨inv k y, by rw [← e3, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc]⟩
end HypersurfaceSmoothnessAnyRank
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HypersurfaceSmoothnessAnyRank
variable {R : Type} [CommRing R] {M : ℕ} (F : MvPolynomial (Fin (M + 1)) R)

theorem std (j k : Fin (M + 1)) (h : k ≠ j) : RingHom.IsStandardSmoothOfRelativeDimension (M - 1)
    ((algebraMap (Ch F j) (Localization.Away (Ideal.Quotient.mk _ (pderiv k F) : Ch F j))).comp
      (algebraMap R (Ch F j))) := by
  let d : Ch F j := Ideal.Quotient.mk _ (pderiv k F)
  let P := Algebra.PreSubmersivePresentation.naive (v := ![F, X j - 1]) ![k, j] (by
    intro a b; fin_cases a <;> fin_cases b <;> simp [h, h.symm])
  let Q := Algebra.PreSubmersivePresentation.localizationAway (Localization.Away d) d
  have hP : P.jacobian = d := by
    rw [P.jacobian_eq_jacobiMatrix_det, Matrix.det_fin_two]
    simp only [P.jacobiMatrix_apply]
    change Ideal.Quotient.mk _ (pderiv k F * pderiv j (X j - 1) - pderiv k (X j - 1) * pderiv j F) = _
    simp [h.symm, d]
  have hM : 1 ≤ M := by
    by_contra hn
    obtain rfl : M = 0 := by omega
    exact h (Fin.ext (by have := k.2; have := j.2; omega))
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  refine Algebra.SubmersivePresentation.isStandardSmoothOfRelativeDimension ⟨Q.comp P, ?_⟩ ?_
  · rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, hP, Algebra.smul_def,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian]
    exact (IsLocalization.Away.algebraMap_isUnit d).mul (IsLocalization.Away.algebraMap_isUnit d)
  · simp [Algebra.Presentation.dimension]
    omega

theorem loc (hJ : JacobianCriterion₃ M F) (j) : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (M - 1))
    (algebraMap R (Ch F j)) := by
  refine ⟨{d | ∃ k ≠ j, Ideal.Quotient.mk _ (pderiv k F) = d}, ?_, by
    rintro _ ⟨k, hk, rfl⟩; exact std _ j k hk⟩
  rw [eq_top_iff]
  have h := congrArg (Ideal.map (Ideal.Quotient.mk (Ideal.span (Set.range ![F, X j - 1])))) (hJ j)
  rw [Ideal.map_top, Ideal.map_span] at h
  · rw [← h]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨p, (hp | ⟨k, hk, rfl⟩), rfl⟩
    · have e : Ideal.Quotient.mk (Ideal.span (Set.range ![F, X j - 1])) p = 0 := by
        rcases hp with hp | hp
        · rw [hp]; exact mk_chart_generator_eq_zero F j 0
        · rw [Set.mem_singleton_iff.1 hp]; exact mk_chart_generator_eq_zero F j 1
      rw [e]; exact Ideal.zero_mem _
    · exact Ideal.subset_span ⟨k, hk, rfl⟩

theorem smooth {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} (h : Hyp M F i) (hJ : JacobianCriterion₃ M F) :
    SmoothOfRelativeDimension (M - 1) (i ≫ ProjSpace.π R M) := by
  choose g h1 h2 h3 using chart F h
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension (M - 1)) := HasRingHomProperty.instIsZariskiLocalAtSource
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (M - 1)))
  refine IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) _ _ g (fun x => by
    obtain ⟨j, hj⟩ := exists_mem_range_ch (i x); obtain ⟨y, hy⟩ := h2 j x hj; exact ⟨j, y, hy⟩) h1) fun j => ?_
  exact (h3 j).symm ▸ (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (M - 1))).2 (loc F hJ j)
end HypersurfaceSmoothnessAnyRank

theorem hyp : T.HypersurfaceExists₂ := fun _ _ _ m F _ hF => HypersurfaceSmoothnessAnyRank.hyp_ex m F hF

theorem hypersurfaceSmoothProjective_holds₂ : T.HypersurfaceSmoothProjective₂ := fun R _ M m F X i _ _ _ h hJ => by
  have := h.1
  exact ⟨HypersurfaceSmoothnessAnyRank.smooth F h hJ, M, i, inferInstance, rfl⟩
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open HypersurfaceAutomorphismAnyRank
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {M : ℕ}

def Eff {X X' : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)) (ξ : Fin (M + 1) → R')
    (p : Equiv.Perm (Fin (M + 1))) (α : X' ⟶ X) : Prop :=
  ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X') a (φ : .of R' ⟶ B), IsHomogeneousCoords (g ≫ i') a →
    g ≫ i' ≫ ProjSpace.π R' M = Spec.map φ → IsHomogeneousCoords (g ≫ α ≫ i) (fun k => φ.hom (ξ k) * a (p k))

def LiesOverSpecMap₂ {X X' : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)) (θ : R →+* R') (α : X' ⟶ X) : Prop :=
  α ≫ i ≫ ProjSpace.π R M = i' ≫ ProjSpace.π R' M ≫ Spec.map (CommRingCat.ofHom θ)

theorem smap {X X' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)}
    {F : MvPolynomial (Fin (M + 1)) R} {F' : MvPolynomial (Fin (M + 1)) R'} (θ : R →+* R')
    (h : Hyp M F i) (h' : Hyp M F' i') (ξ : Fin (M + 1) → R'ˣ) (p : Equiv.Perm (Fin (M + 1)))
    (hz : ∀ (B : Type) [CommRing B] (φ : R' →+* B) (a : Fin (M + 1) → B), eval₂Hom φ a F' = 0 →
      eval₂Hom (φ.comp θ) (fun k => φ (ξ k) * a (p k)) F = 0) :
    ∃ α : X' ⟶ X, LiesOverSpecMap₂ i i' θ α ∧ Eff i i' (fun k => (ξ k : R')) p α := by
  have := h.1
  obtain ⟨β, b1, b2⟩ := sub_ex ξ p
  obtain ⟨b, b3, b4⟩ := base (N := M) θ
  have key : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X') a (φ : .of R' ⟶ B), IsHomogeneousCoords (g ≫ i') a →
      g ≫ i' ≫ ProjSpace.π R' M = Spec.map φ →
      IsHomogeneousCoords (g ≫ i' ≫ β ≫ b) (fun k => φ.hom (ξ k) * a (p k)) := fun B g a φ hc he => by
    have := b4 B _ _ (b2 B (g ≫ i') a φ hc (by rw [Category.assoc, he]))
    simpa only [Category.assoc] using this
  have hbase : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X') (φ : .of R' ⟶ B),
      g ≫ i' ≫ ProjSpace.π R' M = Spec.map φ →
      (g ≫ i' ≫ β ≫ b) ≫ ProjSpace.π R M = Spec.map (CommRingCat.ofHom θ ≫ φ) := fun B g φ he => by
    have c : b ≫ ProjSpace.π R M = ProjSpace.π R' M ≫ Spec.map (CommRingCat.ofHom θ) := b3.w
    simp only [Category.assoc]
    rw [c, ← Category.assoc β, b1, ← Category.assoc, ← Category.assoc, Category.assoc g, he, Spec.map_comp]
  have tot : ∀ x, ∃ (B : CommRingCat.{0}) (g : Spec B ⟶ X') (k : Spec B ⟶ X), IsOpenImmersion g ∧
      x ∈ Set.range g ∧ k ≫ i = g ≫ i' ≫ β ≫ b := fun x => by
    obtain ⟨B, g, a, h1, h2, h3⟩ := nb i' x
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ i' ≫ ProjSpace.π R' M)
    have e0 : g ≫ i' ≫ ProjSpace.π R' M = Spec.map φ := hφ.symm
    have z := (h'.2 B (g ≫ i') a φ h3 (by rw [Category.assoc, e0])).1 ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := (h.2 B (g ≫ i' ≫ β ≫ b) _ (CommRingCat.ofHom θ ≫ φ) (key B g a φ h3 e0)
      (hbase B g φ e0)).2 (hz B φ.hom a z)
    exact ⟨B, g, k, h1, h2, hk⟩
  obtain ⟨α, hα⟩ := glue_rel (fun B g k => k ≫ i = g ≫ i' ≫ β ≫ b)
    (fun B C θ g k r => by simp only [Category.assoc, r])
    (fun B g k k' r r' => (cancel_mono i).1 (r.trans r'.symm)) tot
  have hαi : α ≫ i = i' ≫ β ≫ b := ext_loc _ _ fun x => by
    obtain ⟨B, g, k, h1, h2, r⟩ := tot x
    refine ⟨_, g, h1, h2, ?_⟩
    rw [← Category.assoc, hα _ _ _ r, r]
  refine ⟨α, ?_, fun B g a φ hc he => ?_⟩
  · have c : b ≫ ProjSpace.π R M = ProjSpace.π R' M ≫ Spec.map (CommRingCat.ofHom θ) := b3.w
    rw [LiesOverSpecMap₂, ← Category.assoc, hαi]
    simp only [Category.assoc]
    rw [c, ← Category.assoc β, b1]
  · rw [hαi]; exact key B g a φ hc he

theorem eff_uniq {X X' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)} [Mono i]
    {ξ : Fin (M + 1) → R'} {p : Equiv.Perm (Fin (M + 1))} {α α' : X' ⟶ X}
    (e : α ≫ i ≫ ProjSpace.π R M = α' ≫ i ≫ ProjSpace.π R M)
    (E : Eff i i' ξ p α) (E' : Eff i i' ξ p α') : α = α' := by
  refine ext_loc _ _ fun x => ?_
  obtain ⟨B, g, a, h1, h2, h3⟩ := nb i' x
  refine ⟨_, g, h1, h2, ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ i' ≫ ProjSpace.π R' M)
  have c1 := E B g a φ (by simpa using h3) hφ.symm
  have c2 := E' B g a φ (by simpa using h3) hφ.symm
  rw [← cancel_mono i]
  simp only [Category.assoc]
  exact c1.uniq c2 (by simp only [Category.assoc, e])

theorem eff_id {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) : Eff i i (fun _ => 1) (Equiv.refl _) (𝟙 X) := by
  intro B g a φ hc _
  simpa using hc

theorem liesOverSpecMap_id₂ {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) : LiesOverSpecMap₂ i i (RingHom.id R) (𝟙 X) := by
  simp [LiesOverSpecMap₂]

theorem eff_comp {X X' X'' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)}
    {i'' : X'' ⟶ Proj (HomogeneousGrading₂ R'' M)} {θ' : R' →+* R''} {ξ : Fin (M + 1) → R'} {ξ' : Fin (M + 1) → R''}
    {p p' : Equiv.Perm (Fin (M + 1))} {α : X' ⟶ X} {α' : X'' ⟶ X'} (E : Eff i i' ξ p α) (E' : Eff i' i'' ξ' p' α')
    (O' : LiesOverSpecMap₂ i' i'' θ' α') (ξ'' : Fin (M + 1) → R'') (p'' : Equiv.Perm (Fin (M + 1)))
    (h1 : ∀ k, ξ'' k = θ' (ξ k) * ξ' (p k)) (h2 : ∀ k, p'' k = p' (p k)) :
    Eff i i'' ξ'' p'' (α' ≫ α) := by
  intro B g a φ hc he
  have e1 := E' B g a φ hc he
  have e2 := E B (g ≫ α') _ (CommRingCat.ofHom θ' ≫ φ) (by simpa only [Category.assoc] using e1) (by
    rw [Category.assoc, O', ← Category.assoc, ← Category.assoc, Category.assoc g, he, Spec.map_comp])
  have e3 : (fun k => (CommRingCat.ofHom θ' ≫ φ).hom (ξ k) * (φ.hom (ξ' (p k)) * a (p' (p k)))) =
      fun k => φ.hom (ξ'' k) * a (p'' k) := by
    funext k
    rw [h1, h2, map_mul, mul_assoc]
    rfl
  rw [e3] at e2
  simpa only [Category.assoc] using e2

theorem liesOverSpecMap_comp₂ {X X' X'' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)}
    {i'' : X'' ⟶ Proj (HomogeneousGrading₂ R'' M)} {θ : R →+* R'} {θ' : R' →+* R''} {α : X' ⟶ X} {α' : X'' ⟶ X'}
    (O : LiesOverSpecMap₂ i i' θ α) (O' : LiesOverSpecMap₂ i' i'' θ' α') : LiesOverSpecMap₂ i i'' (θ'.comp θ) (α' ≫ α) := by
  calc _ = α' ≫ (α ≫ i ≫ ProjSpace.π R M) := by simp only [Category.assoc]
    _ = (α' ≫ i' ≫ ProjSpace.π R' M) ≫ Spec.map (CommRingCat.ofHom θ) := by rw [O]; simp only [Category.assoc]
    _ = _ := by
      rw [O', CommRingCat.ofHom_comp, Spec.map_comp]; simp only [Category.assoc]

theorem iso_of {X X' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)} [Mono i] [Mono i']
    (θ : R ≃+* R') {ξ : Fin (M + 1) → R'} {ξ' : Fin (M + 1) → R} {p p' : Equiv.Perm (Fin (M + 1))}
    {α : X' ⟶ X} {α' : X ⟶ X'} (O : LiesOverSpecMap₂ i i' θ.toRingHom α) (O' : LiesOverSpecMap₂ i' i θ.symm.toRingHom α')
    (E : Eff i i' ξ p α) (E' : Eff i' i ξ' p' α')
    (h1 : ∀ k, θ.symm (ξ k) * ξ' (p k) = 1) (h2 : ∀ k, p' (p k) = k)
    (h3 : ∀ k, θ (ξ' k) * ξ (p' k) = 1) :
    α' ≫ α = 𝟙 X ∧ α ≫ α' = 𝟙 X' := by
  have h2' : ∀ k, p (p' k) = k := fun k => by
    have := h2 (p' k)
    exact (p'.injective this)
  constructor
  · refine eff_uniq (i' := i) (ξ := fun _ => 1) (p := Equiv.refl _) ?_ (eff_comp E E' O' _ _ (fun k => ?_) (fun k => ?_))
      (eff_id i)
    · have := liesOverSpecMap_comp₂ O O'
      rw [LiesOverSpecMap₂] at this
      rw [this, Category.id_comp]
      have e : θ.symm.toRingHom.comp θ.toRingHom = RingHom.id R := by ext x; simp
      rw [e]
      simp
    · exact (h1 k).symm
    · exact (h2 k).symm
  · refine eff_uniq (i' := i') (ξ := fun _ => 1) (p := Equiv.refl _) ?_ (eff_comp E' E O _ _ (fun k => ?_) (fun k => ?_))
      (eff_id i')
    · have := liesOverSpecMap_comp₂ O' O
      rw [LiesOverSpecMap₂] at this
      rw [this, Category.id_comp]
      have e : θ.toRingHom.comp θ.symm.toRingHom = RingHom.id R' := by ext x; simp
      rw [e]
      simp
    · exact (h3 k).symm
    · exact (h2' k).symm
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.HypersurfaceSubstitutionAnyRank
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] {M : ℕ}

abbrev sp (θ : R ≃+* R) : Spec (.of R) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom θ.toRingHom)

def Sub (θ : R ≃+* R) (ξ : Fin (M + 1) → Rˣ) (p : Equiv.Perm (Fin (M + 1)))
    (β : Proj (HomogeneousGrading₂ R M) ⟶ Proj (HomogeneousGrading₂ R M)) : Prop :=
  β ≫ ProjSpace.π R M = ProjSpace.π R M ≫ sp θ ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ _) a (φ : .of R ⟶ B), IsHomogeneousCoords g a → g ≫ ProjSpace.π R M = Spec.map φ →
      IsHomogeneousCoords (g ≫ β) (fun k => φ.hom (ξ k) * a (p k))

theorem sub_ex (θ : R ≃+* R) (ξ : Fin (M + 1) → Rˣ) (p : Equiv.Perm (Fin (M + 1))) :
    ∃ β, Sub θ ξ p β := by
  obtain ⟨β, h1, h2⟩ := HypersurfaceAutomorphismAnyRank.gl (A := R) (𝟙 (Proj (HomogeneousGrading₂ R M))) (ProjSpace.π R M ≫ sp θ)
    (fun B ψ a k => ψ.hom (θ.symm (ξ k)) * a (p k))
    (fun B C ψ t a => by funext k; simp [map_mul])
    (fun B ψ a ⟨i, hi⟩ => ⟨p.symm i, (((ξ _).isUnit.map θ.symm).map ψ.hom).mul (by simpa using hi)⟩)
    (fun B ψ a u hu => by funext k; ring)
  refine ⟨β, h1, fun B g a φ h e => ?_⟩
  have h3 := h2 B g a (CommRingCat.ofHom θ.toRingHom ≫ φ) (by simpa using h)
    (by rw [← Category.assoc, e, ← Spec.map_comp])
  have e2 : (fun k => (CommRingCat.ofHom θ.toRingHom ≫ φ).hom (θ.symm (ξ k)) * a (p k)) =
      fun k => φ.hom (ξ k) * a (p k) := by
    funext k
    simp
  rwa [e2] at h3

theorem lift_ex {F : MvPolynomial (Fin (M + 1)) R} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} (h : Hyp M F i)
    (θ : R ≃+* R) (ξ : Fin (M + 1) → Rˣ) (p : Equiv.Perm (Fin (M + 1))) (v : Rˣ)
    (hv : ∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B),
      eval₂Hom (φ.comp θ.toRingHom) (fun k => φ (ξ k) * a (p k)) F = φ v * eval₂Hom φ a F)
    {β : Proj (HomogeneousGrading₂ R M) ⟶ Proj (HomogeneousGrading₂ R M)} (hβ : Sub θ ξ p β) :
    ∃ α : X ⟶ X, α ≫ i = i ≫ β := by
  have := h.1
  obtain ⟨b1, b2⟩ := hβ
  have tot : ∀ x, ∃ (B : CommRingCat.{0}) (g : Spec B ⟶ X) (k : Spec B ⟶ X), IsOpenImmersion g ∧
      x ∈ Set.range g ∧ k ≫ i = g ≫ i ≫ β := fun x => by
    obtain ⟨B, g, a, h1, h2, h3⟩ := HypersurfaceAutomorphismAnyRank.nb i x
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ i ≫ ProjSpace.π R M)
    have e0 : g ≫ i ≫ ProjSpace.π R M = Spec.map φ := hφ.symm
    have z := ((h.2 B (g ≫ i) a φ h3 (by rw [Category.assoc, e0])).1 ⟨g, rfl⟩)
    obtain ⟨k, hk⟩ := (h.2 B ((g ≫ i) ≫ β) _ (CommRingCat.ofHom θ.toRingHom ≫ φ)
      (b2 B _ a φ h3 (by rw [Category.assoc, e0]))
      (by
        have e1 : ((g ≫ i) ≫ β) ≫ ProjSpace.π R M = (g ≫ i ≫ ProjSpace.π R M) ≫ sp θ := by
          simp only [Category.assoc, b1]
        rw [e1, e0, ← Spec.map_comp])).2 (by
        have := hv B φ.hom a
        rw [z, mul_zero] at this
        exact this)
    exact ⟨B, g, k, h1, h2, by rw [hk, Category.assoc]⟩
  obtain ⟨α, hα⟩ := glue_rel (fun B g k => k ≫ i = g ≫ i ≫ β)
    (fun B C t g k r => by simp only [Category.assoc, r])
    (fun B g k k' r r' => (cancel_mono i).1 (r.trans r'.symm)) tot
  refine ⟨α, ext_loc _ _ fun x => ?_⟩
  obtain ⟨B, g, k, h1, h2, r⟩ := tot x
  refine ⟨_, g, h1, h2, ?_⟩
  rw [← Category.assoc, hα _ _ _ r, r]

theorem comp_eq {θ θ' : R ≃+* R} {ξ ξ' : Fin (M + 1) → Rˣ} {p p' : Equiv.Perm (Fin (M + 1))}
    {β β' : Proj (HomogeneousGrading₂ R M) ⟶ Proj (HomogeneousGrading₂ R M)} (hβ : Sub θ ξ p β) (hβ' : Sub θ' ξ' p' β')
    (t : ∀ r, θ (θ' r) = r) (e : ∀ k, θ (ξ' k) * ξ (p' k) = 1 ∧ p (p' k) = k) : β ≫ β' = 𝟙 _ :=
  ext_loc _ _ fun x => by
  obtain ⟨b1, b2⟩ := hβ
  obtain ⟨c1, c2⟩ := hβ'
  obtain ⟨B, g, a, h1, h2, h3⟩ := HypersurfaceAutomorphismAnyRank.nb (𝟙 (Proj (HomogeneousGrading₂ R M))) x
  rw [Category.comp_id] at h3
  refine ⟨_, g, h1, h2, ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ ProjSpace.π R M)
  have e0 : g ≫ ProjSpace.π R M = Spec.map φ := hφ.symm
  have ts : sp θ ≫ sp θ' = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext r
    exact t r
  have h4 := c2 B (g ≫ β) _ (CommRingCat.ofHom θ.toRingHom ≫ φ) (b2 B g a φ h3 e0)
    (by rw [Category.assoc, b1, ← Category.assoc, e0, ← Spec.map_comp])
  have e2 : (fun k => (CommRingCat.ofHom θ.toRingHom ≫ φ).hom (ξ' k) * (φ.hom (ξ (p' k)) * a (p (p' k)))) = a := by
    funext k
    obtain ⟨e1, e3⟩ := e k
    have e4 : (CommRingCat.ofHom θ.toRingHom ≫ φ).hom (ξ' k) = φ.hom (θ (ξ' k)) := rfl
    rw [e3, ← mul_assoc, e4, ← map_mul, e1]
    simp
  rw [e2] at h4
  rw [Category.comp_id, ← Category.assoc]
  refine h4.uniq h3 ?_
  simp only [Category.assoc, c1]
  rw [reassoc_of% b1, ts, Category.comp_id]
end DworkFamily.DworkGeometryAllRanks.HypersurfaceSubstitutionAnyRank

namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
open HypersurfaceSubstitutionAnyRank

theorem exists_semilinear_aut : T.SemilinearAutExists := by
  intro R _ M F X i θ ξ p v h hv
  have := h.1
  obtain ⟨β, hβ⟩ := HypersurfaceSubstitutionAnyRank.sub_ex θ ξ p
  have un : ∀ w : Rˣ, θ.symm (w : R) * θ.symm ((w⁻¹ : Rˣ) : R) = 1 := fun w => by
    rw [← map_mul, Units.mul_inv, map_one]
  let ξ' : Fin (M + 1) → Rˣ := fun k => (Units.map (θ.symm : R →* R) (ξ (p.symm k)))⁻¹
  let v' : Rˣ := (Units.map (θ.symm : R →* R) v)⁻¹
  obtain ⟨β', hβ'⟩ := HypersurfaceSubstitutionAnyRank.sub_ex θ.symm ξ' p.symm
  have hv' : ∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B),
      eval₂Hom (φ.comp θ.symm.toRingHom) (fun k => φ (ξ' k) * a (p.symm k)) F =
        φ v' * eval₂Hom φ a F := by
    intro B _ φ a
    have h1 := hv B (φ.comp θ.symm.toRingHom) (fun k => φ (ξ' k) * a (p.symm k))
    have e0 : (φ.comp θ.symm.toRingHom).comp θ.toRingHom = φ := by
      ext r
      simp
    have e : (fun k => (φ.comp θ.symm.toRingHom) (ξ k) * (φ (ξ' (p k)) * a (p.symm (p k)))) = a := by
      funext k
      have e1 : θ.symm (ξ k) * (ξ' (p k) : R) = 1 := by
        simp [ξ']
        exact un _
      simp only [RingHom.comp_apply, Equiv.symm_apply_apply]
      rw [← mul_assoc]
      have e2 : φ (θ.symm.toRingHom (ξ k)) * φ (ξ' (p k)) = 1 := by
        rw [← map_mul]
        change φ (θ.symm (ξ k) * (ξ' (p k) : R)) = 1
        rw [e1, map_one]
      rw [e2, one_mul]
    rw [e0, e] at h1
    rw [h1, ← mul_assoc]
    have e3 : φ (v' : R) * (φ.comp θ.symm.toRingHom) (v : R) = 1 := by
      rw [RingHom.comp_apply, ← map_mul]
      have : (v' : R) * θ.symm.toRingHom (v : R) = 1 := by
        change (v' : R) * θ.symm (v : R) = 1
        simp [v']
        rw [mul_comm]
        exact un _
      rw [this, map_one]
    rw [e3, one_mul]
  obtain ⟨α, hα⟩ := HypersurfaceSubstitutionAnyRank.lift_ex h θ ξ p v hv hβ
  obtain ⟨α', hα'⟩ := HypersurfaceSubstitutionAnyRank.lift_ex h θ.symm ξ' p.symm v' hv' hβ'
  have bb : β ≫ β' = 𝟙 _ := HypersurfaceSubstitutionAnyRank.comp_eq hβ hβ' (fun r => by simp) fun k => ⟨by simp [ξ'], by simp⟩
  have bb' : β' ≫ β = 𝟙 _ := HypersurfaceSubstitutionAnyRank.comp_eq hβ' hβ (fun r => by simp) fun k =>
    ⟨by simp [ξ']; exact un _, by simp⟩
  refine ⟨α, ⟨α', ?_, ?_⟩, ?_, fun B g a φ hg e => ?_⟩
  · rw [← cancel_mono i, Category.assoc, hα', reassoc_of% hα, bb]; simp
  · rw [← cancel_mono i, Category.assoc, hα, reassoc_of% hα', bb']; simp
  · rw [reassoc_of% hα, hβ.1]
  · rw [hα, ← Category.assoc]
    exact hβ.2 B _ a φ hg (by rw [Category.assoc, e])
end DworkFamily.DworkGeometryAllRanks

end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions IsDedekindDomain
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DiagonalVanishingAnyRank
attribute [local instance] MvPolynomial.gradedAlgebra

section coh
variable {l : ℕ} [Fact l.Prime] {W : UnitarySimilitudeShimura.Coh l}

theorem card_iso {X Y : Scheme.{0}} (c : X ⟶ Y) [IsIso c] (p : UnitarySimilitudeShimura.Sp Qb ⟶ Y) :
    Nat.card {x : UnitarySimilitudeShimura.Sp Qb ⟶ X // x ≫ c = p} = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext ((cancel_mono c).1 (a.2.trans b.2.symm))⟩,
    ⟨⟨p ≫ inv c, by simp⟩⟩⟩

theorem finiteEtale_of_isIso₃ {X Y : Scheme.{0}} (c : X ⟶ Y) [IsIso c] : UnitarySimilitudeShimura.IsFiniteEtale c := ⟨inferInstance, inferInstance⟩

theorem tr_id (hW : UnitarySimilitudeShimura.WeilCoh W) {Y : Scheme.{0}} (y : Y ⟶ UnitarySimilitudeShimura.Sp Qb) (d : ℕ) (hy : UnitarySimilitudeShimura.SP d y) (i : ℕ) :
    W.tr (𝟙 Y) i = LinearMap.id := by
  have h := hW.tr_pull y (𝟙 Y) d 1 hy (finiteEtale_of_isIso₃ _) (fun p _ => card_iso _ p) i
  rw [hW.pull_id] at h
  simpa using h

theorem pull_eq_id_of_dual_degree₂ (hW : UnitarySimilitudeShimura.WeilCoh W) {Y : Scheme.{0}} (y : Y ⟶ UnitarySimilitudeShimura.Sp Qb) (c : Y ⟶ Y) [IsIso c] (hc : c ≫ y = y)
    (d : ℕ) (hy : UnitarySimilitudeShimura.SP d y) (r j : ℕ) (hrj : r + j = 2 * d) (hj : W.pull c j = LinearMap.id) :
    W.pull c r = LinearMap.id := by
  obtain ⟨b, nd, cmp⟩ := hW.pd d
  have h1 : W.tr c r = LinearMap.id := by
    refine LinearMap.ext fun x => sub_eq_zero.1 (nd y r j hy hrj _ fun t => ?_)
    have h := (cmp y c r j hy (finiteEtale_of_isIso₃ c) hrj).1 x t
    rw [hc, hj] at h
    simp [h]
  have h2 := hW.tr_pull y c d 1 hy (finiteEtale_of_isIso₃ c) (fun p _ => card_iso c p) r
  rw [h1] at h2
  simpa using h2
end coh

section corr
variable {k : Fld} {w : HeightOneSpectrum (NumberField.RingOfIntegers k)} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)}

theorem bcMap_id {R A : Type} [CommRing R] [CommRing A] {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R} (φ : R →+* A)
    (h : 𝟙 X ≫ f = f) : UnitarySimilitudeShimura.bcMap φ (𝟙 X) h = 𝟙 _ := by
  unfold UnitarySimilitudeShimura.bcMap
  apply pullback.hom_ext <;> simp

def gr (β : X ⟶ X) (h : β ≫ f = f) : UnitarySimilitudeShimura.IntegralCorrespondence f where
  C := X
  g := f
  c₁ := β
  c₂ := 𝟙 X
  h₁ := h
  h₂ := Category.id_comp f
  fin := inferInstance
  fe := by
    rw [bcMap_id]
    exact finiteEtale_of_isIso₃ _

theorem map_id (x : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (h : 𝟙 X ≫ f = f) : x.map (𝟙 X) h = x :=
  Subtype.ext (Category.comp_id _)

open scoped Classical in
theorem cnt_gr (hp : UnitarySimilitudeShimura.IsProj f) (v : UnitarySimilitudeShimura.Over k w) (β : X ⟶ X) (h : β ≫ f = f) (x : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))
    (z z' : UnitarySimilitudeShimura.Pts f v.toRes) (hz : v.Red (x.map β h) z) :
    (gr β h).cnt v x (· = z') = if z = z' then 1 else 0 := by
  have key : ∀ y : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w), (y.map (𝟙 X) (Category.id_comp f) = x ∧
      ∃ t, v.Red (y.map β h) t ∧ t = z') ↔ (y = x ∧ z = z') := fun y => by
    rw [map_id]
    constructor
    · rintro ⟨rfl, t, ht, rfl⟩
      exact ⟨rfl, UnitarySimilitudeShimura.ShimuraTowerCohomology.red_unique v hp hz ht⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, z, hz, rfl⟩
  change Nat.card {y : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) // y.map (𝟙 X) (Category.id_comp f) = x ∧
    ∃ t, v.Red (y.map β h) t ∧ t = z'} = _
  simp only [key]
  split_ifs with e
  · exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (a.2.1.trans b.2.1.symm)⟩, ⟨⟨x, rfl, e⟩⟩⟩
  · have : IsEmpty {y : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) // y = x ∧ z = z'} := ⟨fun a => e a.2.2⟩
    exact Nat.card_of_isEmpty

theorem op_gr {l : ℕ} [Fact l.Prime] {W : UnitarySimilitudeShimura.Coh l} (hW : UnitarySimilitudeShimura.WeilCoh W) (d : ℕ)
    (hy : UnitarySimilitudeShimura.SP d (pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)))) (β : X ⟶ X) (h : β ≫ f = f) (r : ℕ) :
    W.op (gr β h) r = W.pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) β h) r := by
  change W.tr (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (𝟙 X) (Category.id_comp f)) r ∘ₗ
    W.pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) β h) r = _
  rw [bcMap_id, tr_id hW _ d hy]
  rfl

theorem pull_baseChangeMap_eq_id_of_lt {l : ℕ} [Fact l.Prime] {W : UnitarySimilitudeShimura.Coh l} (hW : UnitarySimilitudeShimura.WeilCoh W) [FiniteDimensional ℚ k]
    (v : UnitarySimilitudeShimura.Over k w) (d : ℕ) (hf : UnitarySimilitudeShimura.SP d f) (hy : UnitarySimilitudeShimura.SP d (pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))))
    (hl : (l : Zb) ∉ v.P) (U : X.Opens) (hU : IsAffine (UnitarySimilitudeShimura.bc (U.ι ≫ f) v.toRes)) (β : X ⟶ X) (h : β ≫ f = f)
    (H : ∀ (x : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (z : UnitarySimilitudeShimura.Pts f v.toRes), v.Red x z → ¬ (⊤ ≤ z.1 ⁻¹ᵁ U) →
      v.Red (x.map β h) z) (r : ℕ) (hr : r < d) :
    W.pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) β h) r = LinearMap.id := by
  have e := hW.conc k w v f d U Bool (fun b => cond b (gr β h) (gr (𝟙 X) (Category.id_comp f)))
    (fun b => cond b 1 (-1)) hf hl hU (fun x z z' hz hn => by
      have h1 := cnt_gr hf.2 v β h x z z' (H x z hz hn)
      have h2 := cnt_gr hf.2 v (𝟙 X) (Category.id_comp f) x z z' (by rwa [map_id])
      simp only [Fintype.sum_bool, cond_true, cond_false, h1, h2]
      split_ifs <;> simp) r hr
  simp only [Fintype.sum_bool, cond_true, cond_false, op_gr hW d hy, bcMap_id, hW.pull_id] at e
  simp at e
  exact add_neg_eq_zero.1 e
end corr

section geo
variable {R : Type} [CommRing R] {M : ℕ} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} (α : X ⟶ X)
  (ξ : Fin (M + 1) → R)

def ScalesCoordinates₂ (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (α : X ⟶ X) (ξ : Fin (M + 1) → R) : Prop :=
  ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) b (φ : .of R ⟶ B), IsHomogeneousCoords (g ≫ i) b →
    g ≫ i ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ α ≫ i) (fun k => φ.hom (ξ k) * b k)

def pw : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => α ≫ pw n

theorem iterateEnd_comm (n : ℕ) : pw α n ≫ α = α ≫ pw α n := by
  induction n with
  | zero => simp [pw]
  | succ n ih => simp only [pw, Category.assoc, ih]

variable {α ξ}
theorem iterateEnd_coordinates (hS : ScalesCoordinates₂ i α ξ) (hα : α ≫ i ≫ ProjSpace.π R M = i ≫ ProjSpace.π R M) (n : ℕ) :
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) b (φ : .of R ⟶ B), IsHomogeneousCoords (g ≫ i) b →
      g ≫ i ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ pw α n ≫ i) (fun k => φ.hom (ξ k ^ n) * b k) := by
  induction n with
  | zero =>
    intro B g b φ h _
    simpa [pw] using h
  | succ n ih =>
    intro B g b φ h e
    have h1 := ih B (g ≫ α) _ φ (by simpa using hS B g b φ h e) (by rw [Category.assoc, hα, e])
    simp only [pw, Category.assoc] at h1 ⊢
    convert h1 using 2 with k
    rw [pow_succ, map_mul]
    ring

theorem iterateEnd_eq_id (hS : ScalesCoordinates₂ i α ξ) (hα : α ≫ i ≫ ProjSpace.π R M = i ≫ ProjSpace.π R M) [Mono i] {m : ℕ}
    (hξ : ∀ k, ξ k ^ m = 1) : pw α m = 𝟙 X := ext_loc _ _ fun x => by
  obtain ⟨B, g, a, h1, h2, h3⟩ := HypersurfaceAutomorphismAnyRank.nb i x
  refine ⟨_, g, h1, h2, ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ i ≫ ProjSpace.π R M)
  have h4 := iterateEnd_coordinates hS hα m B g a φ h3 hφ.symm
  simp only [hξ, map_one, one_mul] at h4
  rw [Category.comp_id]
  refine (cancel_mono i).1 ?_
  rw [Category.assoc]
  refine h4.uniq h3 ?_
  have : ∀ n, pw α n ≫ i ≫ ProjSpace.π R M = i ≫ ProjSpace.π R M := fun n => by
    induction n with
    | zero => simp [pw]
    | succ n ih => simp only [pw, Category.assoc, ih, hα]
  simp only [Category.assoc, this]

theorem isIso_of (hS : ScalesCoordinates₂ i α ξ) (hα : α ≫ i ≫ ProjSpace.π R M = i ≫ ProjSpace.π R M) [Mono i] {m : ℕ}
    (hm : 0 < m) (hξ : ∀ k, ξ k ^ m = 1) : IsIso α := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have e : α ≫ pw α n = 𝟙 X := iterateEnd_eq_id hS hα hξ
  exact ⟨pw α n, e, (iterateEnd_comm α n).trans e⟩

theorem co_zero {F : MvPolynomial (Fin (M + 1)) R} {K : Type} [Field K] (j : Fin (M + 1))
    (g : Spec (.of (HypersurfaceSmoothnessAnyRank.Ch F j)) ⟶ X) [IsOpenImmersion g] (hg : ∀ x, i x ∈ Set.range (ch R M j) → x ∈ Set.range g)
    (z : Spec (.of K) ⟶ X) (a : Fin (M + 1) → K) (hz : IsHomogeneousCoords (z ≫ i) a) (hn : ¬ (⊤ ≤ z ⁻¹ᵁ g.opensRange)) :
    a j = 0 := by
  by_contra ha
  refine hn fun p _ => ?_
  obtain ⟨f', h1, h2⟩ := exists_isHomogeneousCoordsInChart (z ≫ i ≫ ProjSpace.π R M) a j (isUnit_iff_ne_zero.2 ha)
  have e : f' = z ≫ i := IsHomogeneousCoords.uniq ⟨j, h1⟩ hz (by simpa using h2)
  obtain ⟨ψ, h3, -⟩ := h1
  refine hg _ ⟨Spec.map (CommRingCat.ofHom ψ) p, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← h3, e, Scheme.Hom.comp_apply]

theorem fix {K : Type} [Field K] (hS : ScalesCoordinates₂ i α ξ) [Mono i] (j : Fin (M + 1)) (h1 : ∀ k, k ≠ j → ξ k = 1)
    (z : Spec (.of K) ⟶ X) (a : Fin (M + 1) → K) (hz : IsHomogeneousCoords (z ≫ i) a) (φ : .of R ⟶ .of K)
    (e : z ≫ i ≫ ProjSpace.π R M = Spec.map φ) (hα : α ≫ i ≫ ProjSpace.π R M = i ≫ ProjSpace.π R M)
    (ha : a j = 0) : z ≫ α = z := by
  have h := hS (.of K) z a φ hz e
  have e2 : (fun k => φ.hom (ξ k) * a k) = a := by
    funext k
    by_cases hk : k = j
    · simp [hk, ha]
    · simp [h1 k hk]
  rw [e2] at h
  refine (cancel_mono i).1 ?_
  rw [Category.assoc]
  exact h.uniq hz (by simp only [Category.assoc, hα])
end geo
end DworkFamily.DworkGeometryAllRanks.DiagonalVanishingAnyRank
end
end
