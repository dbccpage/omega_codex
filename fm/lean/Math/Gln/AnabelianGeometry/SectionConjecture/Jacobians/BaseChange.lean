import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative

theorem spec_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) : spec g ≫ spec f = spec (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

theorem spec_id (R : Type) [CommRing R] : spec (RingHom.id R) = 𝟙 _ := Spec.map_id _

theorem spec_tower (K L M : Type) [Field K] [Field L] [Field M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] :
    spec (algebraMap L M) ≫ spec (algebraMap K L) = spec (algebraMap K M) := by
  rw [spec_comp, ← IsScalarTower.algebraMap_eq]

section
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem Value.comp {X Y : Scheme.{0}} {x : Spec (.of F) ⟶ X} {V : Pl κ F} {y : Spec (.of κ) ⟶ X} (h : Value x V y) (f : X ⟶ Y) :
    Value (x ≫ f) V (y ≫ f) := by
  obtain ⟨z, ev, h1, h2, h3⟩ := h
  exact ⟨z ≫ f, ev, h1, by rw [← Category.assoc, h2], by rw [← Category.assoc, h3]⟩

theorem deg_mapDomain {κ' F' : Type} [Field κ'] [Field F'] [Algebra κ' F'] (r : Pl κ F → Pl κ' F') (D : Div κ F) : deg (D.mapDomain r) = deg D :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl

variable {K : Type} [Field K] [Algebra K κ]

theorem Lifts.places {J : Finset F} {σ : Gal(κ/K)} {t : RingAut F} (h : Lifts J σ t) :
    ∃ r : Pl κ F → Pl κ F, ∀ W, (r W).1 = W.1.comap t.symm.toRingHom := by
  refine ⟨fun W => ⟨W.1.comap t.symm.toRingHom, fun c => ?_, fun e => W.2.2 (top_unique fun a _ => ?_)⟩, fun _ => rfl⟩
  · have : t.symm (algebraMap κ F c) = algebraMap κ F (σ.symm c) := by
      rw [RingEquiv.symm_apply_eq, h.1, AlgEquiv.apply_symm_apply]
    change t.symm (algebraMap κ F c) ∈ W.1
    rw [this]
    exact W.2.1 _
  · have : t a ∈ W.1.comap t.symm.toRingHom := e.ge (ValuationSubring.mem_top _)
    change t.symm (t a) ∈ W.1 at this
    rwa [RingEquiv.symm_apply_apply] at this

variable [Algebra K F]

theorem IsSum.comp {A B : AbelianVariety K} {x : specOver K F ⟶ A.X} {s : DivHom κ F A} (h : IsSum x s) (φ : A.X ⟶ B.X) [IsMonHom φ] :
    IsSum (κ := κ) (x ≫ φ) ((IsMonHom.monoidHom φ (specOver K κ)).comp s) := fun V => (h V).comp φ.left

variable {L : Type} [Field L] [Algebra K L] [Algebra L κ] [Algebra L F] [IsScalarTower L κ F] [IsScalarTower K L F]

omit [Algebra K κ] in
theorem Value.of_isPullback {X : Over (Spec (.of K))} {X' : Over (Spec (.of L))} {pr : X'.left ⟶ X.left}
    (hp : IsPullback pr X'.hom X.hom (spec (algebraMap K L))) (x : specOver L F ⟶ X') (V : Pl κ F) (y : specOver L κ ⟶ X')
    (h : Value (x.left ≫ pr) V (y.left ≫ pr)) : Value x.left V y.left := by
  obtain ⟨z, ev, h1, h2, h3⟩ := h
  let j : L →+* V.1 := ((algebraMap κ F).codRestrict V.1 V.2.1).comp (algebraMap L κ)
  have j1 : V.1.subtype.comp j = algebraMap L F := RingHom.ext fun a => (IsScalarTower.algebraMap_apply L κ F a).symm
  have j2 : ev.comp j = algebraMap L κ := RingHom.ext fun a => h1 _
  have hx : x.left ≫ X'.hom = spec (algebraMap L F) := Over.w x
  have hy : y.left ≫ X'.hom = spec (algebraMap L κ) := Over.w y
  have hz : z ≫ X.hom = spec j ≫ spec (algebraMap K L) := by
    obtain ⟨a, ha⟩ := Spec.map_surjective (z ≫ X.hom)
    have e : Spec.map (a ≫ CommRingCat.ofHom V.1.subtype) = spec (algebraMap K F) := by
      rw [Spec.map_comp, ha, ← spec_tower K L F, ← hx]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom) h2)).trans
        (((Category.assoc _ _ _).trans (congrArg (x.left ≫ ·) hp.w)).trans (Category.assoc _ _ _).symm)
    have e' := Spec.map_injective e
    rw [← ha, spec_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c => Subtype.ext ?_)
    exact (congrArg (fun u : CommRingCat.of K ⟶ CommRingCat.of F => u.hom c) e').trans
      ((IsScalarTower.algebraMap_apply K L F c).trans (IsScalarTower.algebraMap_apply L κ F _))
  refine ⟨hp.lift z (spec j) hz, ev, h1, hp.hom_ext ?_ ?_, hp.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hp.lift_fst]; exact h2
  · rw [Category.assoc, hp.lift_snd, spec_comp, j1]; exact hx.symm
  · rw [Category.assoc, hp.lift_fst]; exact h3
  · rw [Category.assoc, hp.lift_snd, spec_comp, j2]; exact hy.symm
end

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K} {A' : AbelianVariety L} {pr : A'.X.left ⟶ A.X.left}

theorem base_points (h : IsBaseChange (algebraMap K L) A.X A'.X pr) (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] :
    ∃ e : (specOver L Ω ⟶ A'.X) ≃* (specOver K Ω ⟶ A.X), ∀ y, (e y).left = y.left ≫ pr :=
  h.points (specOver L Ω) (spec (algebraMap K Ω)) (spec_tower K L Ω).symm

variable {κ F : Type} [Field κ] [Field F] [Algebra κ F] [Algebra K κ] [Algebra K F] [Algebra L κ] [Algebra L F]
  [IsScalarTower K L κ] [IsScalarTower L κ F] [IsScalarTower K L F]

structure Above (pr : A'.X.left ⟶ A.X.left) (x' : specOver L F ⟶ A'.X) (s' : DivHom κ F A') (x : specOver K F ⟶ A.X) (s : DivHom κ F A) : Prop where
  point : x.left = x'.left ≫ pr
  sum (D) : (s D).left = (s' D).left ≫ pr

omit [IsScalarTower L κ F] in
theorem exists_above (h : IsBaseChange (algebraMap K L) A.X A'.X pr) (x : specOver K F ⟶ A.X) (s : DivHom κ F A) :
    ∃ (x' : specOver L F ⟶ A'.X) (s' : DivHom κ F A'), Above pr x' s' x s := by
  obtain ⟨e, he⟩ := base_points h F
  obtain ⟨d, hd⟩ := base_points h κ
  refine ⟨e.symm x, d.symm.toMonoidHom.comp s, ?_, fun D => ?_⟩
  · rw [← he, e.apply_symm_apply]
  · rw [← hd]; exact congrArg (·.left) (d.apply_symm_apply _).symm

omit [IsScalarTower L κ F] in
theorem exists_below (h : IsBaseChange (algebraMap K L) A.X A'.X pr) (x' : specOver L F ⟶ A'.X) (s' : DivHom κ F A') :
    ∃ (x : specOver K F ⟶ A.X) (s : DivHom κ F A), Above pr x' s' x s := by
  obtain ⟨e, he⟩ := base_points h F
  obtain ⟨d, hd⟩ := base_points h κ
  exact ⟨e x', d.toMonoidHom.comp s', he _, fun D => hd _⟩

variable {x' : specOver L F ⟶ A'.X} {s' : DivHom κ F A'} {x : specOver K F ⟶ A.X} {s : DivHom κ F A}

omit [IsScalarTower K L κ] in
theorem Above.isSum (a : Above pr x' s' x s) (h : IsBaseChange (algebraMap K L) A.X A'.X pr) : IsSum x' s' ↔ IsSum x s := by
  refine forall_congr' fun V => ?_
  rw [a.point, a.sum]
  exact ⟨fun v => v.comp pr, Value.of_isPullback h.isPullback _ _ _⟩

theorem Above.isJacobian (a : Above pr x' s' x s) (h : IsBaseChange (algebraMap K L) A.X A'.X pr) : IsJacobian x' s' ↔ IsJacobian x s := by
  obtain ⟨d, hd⟩ := base_points h κ
  have e : ∀ D, s D = d (s' D) := fun D => Over.OverMorphism.ext ((a.sum D).trans (hd _).symm)
  refine ⟨fun j => ⟨(a.isSum h).1 j.sum, fun y => ?_, fun D hD => ?_⟩, fun j => ⟨(a.isSum h).2 j.sum, fun y => ?_, fun D hD => ?_⟩⟩
  · obtain ⟨D, h1, h2⟩ := j.onto (d.symm y)
    exact ⟨D, h1, by rw [e, h2, d.apply_symm_apply]⟩
  · rw [e, d.map_eq_one_iff, j.ker D hD]
  · obtain ⟨D, h1, h2⟩ := j.onto (d y)
    exact ⟨D, h1, d.injective (by rw [← e, h2])⟩
  · rw [← j.ker D hD, e, d.map_eq_one_iff]

omit [IsScalarTower L κ F] [IsScalarTower K L F] in
theorem Above.commutes (a : Above pr x' s' x s) (h : IsBaseChange (algebraMap K L) A.X A'.X pr) (J : Finset F) (σ : Gal(κ/L)) :
    Commutes J s' σ ↔ Commutes J s (σ.restrictScalars K) := by
  refine forall_congr' fun t => forall_congr' fun r => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun D => forall_congr' fun _ => ?_
  have e : (specAut (σ.restrictScalars K) ≫ s (ofAdd D)).left = (specAut σ ≫ s' (ofAdd D)).left ≫ pr :=
    (congrArg (spec (σ : κ →+* κ) ≫ ·) (a.sum _)).trans (Category.assoc _ _ _).symm
  refine ⟨fun c => Over.OverMorphism.ext ?_, fun c => h.hom_ext ?_⟩
  · rw [a.sum, c, e]
  · rw [← a.sum, c, e]
end

end SectionsAndComplements.Jac
