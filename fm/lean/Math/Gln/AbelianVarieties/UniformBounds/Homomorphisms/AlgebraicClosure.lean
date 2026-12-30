import Gln.AbelianVarieties.UniformBounds.VarietiesToLattices
import Gln.AbelianVarieties.UniformBounds.Homomorphisms.GroupObjects

set_option autoImplicit false
namespace AbelianUniformBounds.P.HomOverAlgebraicClosure
open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative Limits MonoidalCategory
open ThetaBound (PeriodFrame Rank IsAlgebraicMap)
variable {K : Ground} {A B : AbelianVariety K} {e : Algebraic →+* ℂ} {g g' : ℕ} {F : PeriodFrame (av A) e g} {F' : PeriodFrame (av B) e g'}
  {φ : AbelianVarietyPoints.Geo (av A) →+ AbelianVarietyPoints.Geo (av B)} {a : Matrix (Rank g') (Rank g) ℤ}

theorem inj (A : AbelianVariety K) (e : Algebraic →+* ℂ) : Function.Injective (AbelianVarietyPoints.AdditivePoints₂.map (av A) e rfl : AbelianVarietyPoints.Geo (av A) →+ _) :=
  ThetaGeometricPoints.ptMap_injective ⟨A.X, A.grp, A.proper, A.integral⟩ e rfl
theorem tor (h : IsRationalRepresentationMatrix F F' φ a) (n : ℕ+) (m : Rank g → ℤ) : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n :=
  inj B e (by
    rw [h _ (fun i => m i / n) ((F.map_torsion _).trans (by simp)), F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc])
theorem ker (h : IsRationalRepresentationMatrix F F' φ a) {n : ℕ} (i : Inj a n) {P : AbelianVarietyPoints.Geo (av A)} (z : φ P = 0) : n • P = 0 := by
  obtain ⟨-, b, hb⟩ := i
  obtain ⟨w, hw⟩ := F.isExp.surj (AbelianVarietyPoints.AdditivePoints₂.map (av A) e rfl P)
  obtain ⟨x, rfl⟩ := F.isPeriod.2.2 w
  obtain ⟨m, hm⟩ := (F'.kernel _).1 ((h P x hw.symm).symm.trans (by rw [z, _root_.map_zero]))
  have e1 : zc ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.isPeriod.2.1 (hm.trans (by simp))
  have e2 : zc ℝ b * zc ℝ a = n • 1 := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix hb
    rw [map_nsmul, _root_.map_one] at this
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans this
  have e3 := congrArg (zc ℝ b *ᵥ ·) e1
  simp only [mulVec_mulVec, e2, smul_mulVec, one_mulVec] at e3
  refine inj A e ?_
  rw [map_nsmul, ← hw, ← map_nsmul, _root_.map_zero, F.kernel]
  refine ⟨b *ᵥ m, (mulVec_smul _ n _).symm.trans (congrArg _ (funext fun i => ?_))⟩
  simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun e3 i)
theorem specMap_id_algebraic : specMap (RingHom.id Algebraic) = 𝟙 _ := by simp [specMap]
theorem hom_ext_of_geometric_points {X : CategoryTheory.Over (Spec (.of Algebraic))} (h1 : LocallyOfFiniteType X.hom) (h2 : AlgebraicGeometry.IsReduced X.left) (f f' : X ⟶ (bar B).X)
    (h : ∀ P : CategoryTheory.Over.mk (specMap (RingHom.id Algebraic)) ⟶ X, P ≫ f = P ≫ f') : f = f' := by
  have := B.proper
  have : IsSeparated (bar B).X.hom := (inferInstance : IsSeparated (pullback.snd B.X.hom (specMap (algebraMap K Algebraic))))
  exact CategoryTheory.Over.OverMorphism.ext (ThetaGeometricPoints.GeometricBaseChange.ext_of_sections X.hom (bar B).X.hom ((CategoryTheory.Over.w f).trans (CategoryTheory.Over.w f').symm) fun s hs =>
    congrArg (fun z : CategoryTheory.Over.mk (specMap (RingHom.id Algebraic)) ⟶ (bar B).X => z.left) (h (CategoryTheory.Over.homMk s (hs.trans specMap_id_algebraic.symm))))
theorem pullback_self_isReduced {X S : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ S) (s : Spec (.of k) ⟶ S) (h1 : IsProper f) (h2 : GeometricallyIntegral f) :
    (LocallyOfFiniteType (pullback.snd f s) ∧ AlgebraicGeometry.IsReduced (pullback f s)) ∧
      LocallyOfFiniteType (pullback.fst (pullback.snd f s) (pullback.snd f s) ≫ pullback.snd f s) ∧
        AlgebraicGeometry.IsReduced (pullback (pullback.snd f s) (pullback.snd f s)) := by
  have : AlgebraicGeometry.IsIntegral (pullback f s) := GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have : AlgebraicGeometry.IsIntegral (pullback (pullback.snd f s) (pullback.snd f s)) := inferInstance
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩
theorem red (A : AbelianVariety K) : (LocallyOfFiniteType (bar A).X.hom ∧ AlgebraicGeometry.IsReduced (bar A).X.left) ∧
    LocallyOfFiniteType ((bar A).X ⊗ (bar A).X).hom ∧ AlgebraicGeometry.IsReduced ((bar A).X ⊗ (bar A).X).left :=
  pullback_self_isReduced A.X.hom (specMap (algebraMap K Algebraic)) A.proper A.integral
section
variable (u : Geo A ≃* Pts (RingHom.id _) (bar A))
noncomputable def pu (P : AbelianVarietyPoints.Geo (av A)) : Pts (RingHom.id _) (bar A) := u P.hom
theorem pointPullback_add (P Q : AbelianVarietyPoints.Geo (av A)) : pu u (P + Q) = pu u P * pu u Q := _root_.map_mul u P.hom Q.hom
theorem pointPullback_nsmul (n : ℕ) (P : AbelianVarietyPoints.Geo (av A)) : pu u (n • P) = pu u P ^ n := _root_.map_pow u P.hom n
theorem pointPullback_zero : pu u 0 = 1 := _root_.map_one u
theorem pu_bijective : Function.Bijective (pu u) := u.bijective
theorem pu_left_comp_snd_eq_id (P : AbelianVarietyPoints.Geo (av A)) : (pu u P).left ≫ pullback.snd A.X.hom (specMap (algebraMap K Algebraic)) = 𝟙 _ :=
  (CategoryTheory.Over.w (pu u P)).trans specMap_id_algebraic
end
variable {u : Geo A ≃* Pts (RingHom.id _) (bar A)} {u' : Geo B ≃* Pts (RingHom.id _) (bar B)} (hu : IsUp u) (hu' : IsUp u')
include hu hu'
theorem mor (h : IsAlgebraicMap φ) : ∃ f : bar A ⟶ bar B, ∀ P, pu u P ≫ f.hom.hom = pu u' (φ P) := by
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : (bar A).X ⟶ (bar B).X, f.left ≫ pullback.fst B.X.hom (specMap (algebraMap K Algebraic)) = m :=
    ⟨CategoryTheory.Over.homMk (pullback.lift m (pullback.snd _ _) h1) (pullback.lift_snd _ _ _), pullback.lift_fst _ _ _⟩
  subst hf
  have k : ∀ P, pu u P ≫ f = pu u' (φ P) := fun P => CategoryTheory.Over.OverMorphism.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((h2 P (pu u P).left (hu P.hom) (pu_left_comp_snd_eq_id u P)).symm.trans (hu' (φ P).hom).symm))
    ((CategoryTheory.Over.w (pu u P ≫ f)).trans (CategoryTheory.Over.w (pu u' (φ P))).symm))
  obtain ⟨f', rfl⟩ := mon (CategoryTheory.Over.mk (specMap (RingHom.id Algebraic))) f
    (hom_ext_of_geometric_points (inferInstance : LocallyOfFiniteType (𝟙 (Spec (.of Algebraic)))) (inferInstance : AlgebraicGeometry.IsReduced (Spec (.of Algebraic))))
    (hom_ext_of_geometric_points (red A).2.1 (red A).2.2) fun P Q => by
      obtain ⟨P, rfl⟩ := (pu_bijective u).2 P
      obtain ⟨Q, rfl⟩ := (pu_bijective u).2 Q
      rw [← pointPullback_add, k, k, k, _root_.map_add, pointPullback_add]
  exact ⟨f', k⟩
theorem alg (f : bar A ⟶ bar B) : ∃ φ : AbelianVarietyPoints.Geo (av A) →+ AbelianVarietyPoints.Geo (av B), IsAlgebraicMap φ ∧ ∀ P, pu u P ≫ f.hom.hom = pu u' (φ P) := by
  choose ψ k using fun P => (pu_bijective u').2 (pu u P ≫ f.hom.hom)
  refine ⟨AddMonoidHom.mk' ψ fun P Q => (pu_bijective u').1 (by rw [pointPullback_add, k, k, k, pointPullback_add, hmul]),
    ⟨f.hom.hom.left ≫ pullback.fst B.X.hom (specMap (algebraMap K Algebraic)), ?_, fun P s s1 s2 => ?_⟩, fun P => (k P).symm⟩
  · have w : f.hom.hom.left ≫ pullback.snd B.X.hom (specMap (algebraMap K Algebraic)) =
        pullback.snd A.X.hom (specMap (algebraMap K Algebraic)) := CategoryTheory.Over.w f.hom.hom
    exact (Category.assoc _ _ _).trans ((whisker_eq _ pullback.condition).trans ((Category.assoc _ _ _).symm.trans (eq_whisker w _)))
  · obtain rfl : s = (pu u P).left := pullback.hom_ext (s1.trans (hu (AbelianVarietyPoints.AdditivePoints₂.hom (A := av A) P)).symm) (s2.trans (pu_left_comp_snd_eq_id u P).symm)
    exact (hu' (ψ P).hom).symm.trans ((eq_whisker (congrArg (fun z : Pts (RingHom.id _) (bar B) => z.left) (k P)) _).trans
      (Category.assoc _ _ _))
end AbelianUniformBounds.P.HomOverAlgebraicClosure

open CategoryTheory MonObj Matrix Multiplicative AbelianUniformBounds.P.HomOverAlgebraicClosure in
theorem AbelianUniformBounds.P.homOverClosureDual_holds₂ (lin : AbelianUniformBounds.ComplexLinearityOfHoms) : AbelianUniformBounds.HomOverClosureDual := by
  rintro K _ A B e g g' Φ Φ' u u' ⟨F, j, -, t⟩ ⟨F', j', -, t'⟩ hu hu'
  obtain ⟨l1, l2⟩ := lin K A B e g g' F F'
  have mx : ∀ {f : bar A ⟶ bar B} {φ : AbelianVarietyPoints.Geo (av A) →+ AbelianVarietyPoints.Geo (av B)} {a}, (∀ P, pu u P ≫ f.hom.hom = pu u' (φ P)) →
      IsRationalRepresentationMatrix F F' φ a → Mx (Φ.up u) (Φ'.up u') f a := fun {f φ a} h r n p => by
    obtain ⟨m, rfl⟩ := (ZMod.intCast_surjective (n := n)).comp_left p
    have : zc (ZMod n) a *ᵥ (fun i => (m i : ZMod n)) = fun i => ((a *ᵥ m) i : ZMod n) := funext fun i => by simp [mulVec, dotProduct]
    show u (Φ.t n (ofAdd fun i => (m i : ZMod n))) ≫ f.hom.hom = u' (Φ'.t n (ofAdd (zc (ZMod n) a *ᵥ fun i => (m i : ZMod n))))
    rw [this, t, t', ← tor r]
    exact h _
  refine ⟨fun f => ?_, fun a m => ?_, fun f f' a h h' => ?_, fun f f' => ?_⟩
  · obtain ⟨φ, p, h⟩ := alg hu hu' f
    obtain ⟨a, c, r⟩ := l2 φ p
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s m => by
      rw [Subgroup.mem_bot.1 m, _root_.map_one, _root_.map_one, Matrix.mul_one, Matrix.one_mul]⟩, mx h r, fun n i P z => ?_⟩
    obtain ⟨P, rfl⟩ := (pu_bijective u).2 P
    rw [← pointPullback_nsmul, ker r i ((pu_bijective u').1 (((h P).symm.trans z).trans (pointPullback_zero u').symm)), pointPullback_zero]
  · obtain ⟨φ, p, r⟩ := l1 a (by rw [← j, ← j']; exact m.1)
    obtain ⟨f, h⟩ := mor hu hu' p
    exact ⟨f, mx h r⟩
  · obtain ⟨φ, p, k⟩ := alg hu hu' f
    obtain ⟨φ', p', k'⟩ := alg hu hu' f'
    have q : ∀ P : AbelianVarietyPoints.Geo (av A), IsOfFinAddOrder P → φ P = φ' P := fun P o => by
      obtain ⟨n, n0, z⟩ := o.exists_nsmul_eq_zero
      obtain ⟨x, hx⟩ := ((Φ.tors ⟨n, n0⟩).2 P.hom).2 z
      have : u (Φ.t ⟨n, n0⟩ x) ≫ f.hom.hom = u (Φ.t ⟨n, n0⟩ x) ≫ f'.hom.hom := (h ⟨n, n0⟩ x.toAdd).trans (h' ⟨n, n0⟩ x.toAdd).symm
      rw [hx] at this
      exact (pu_bijective u').1 ((k P).symm.trans (this.trans (k' P)))
    obtain rfl : φ = φ' := ThetaBound.ext_of_isAlg p p' q
    refine hext (hom_ext_of_geometric_points (red A).1.1 (red A).1.2 _ _ fun P => ?_)
    obtain ⟨P, rfl⟩ := (pu_bijective u).2 P
    exact (k P).trans (k' P).symm
  · obtain ⟨φ, p, k⟩ := alg hu hu' f
    obtain ⟨φ', p', k'⟩ := alg hu hu' f'
    obtain ⟨f'', h⟩ := mor hu hu' (φ := φ + φ') (ThetaGeometricPoints.IsAlg.add p p')
    refine ⟨f'', hom_ext_of_geometric_points (red A).1.1 (red A).1.2 _ _ fun P => ?_⟩
    obtain ⟨P, rfl⟩ := (pu_bijective u).2 P
    rw [MonObj.comp_mul, h, k, k', AddMonoidHom.add_apply, pointPullback_add]
