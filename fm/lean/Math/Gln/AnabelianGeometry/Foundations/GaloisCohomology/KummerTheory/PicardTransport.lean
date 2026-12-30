import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G
namespace ConstantFieldTransport

open B

variable {k1 k2 F : Type} [Field k1] [Field k2] [Field F] [Algebra k1 F] [Algebra k2 F]

def plE (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a) :
    HPlace k1 F ≃ HPlace k2 F where
  toFun V := ⟨V.1, fun c => by rw [← ψ.apply_symm_apply c, hψ]; exact V.2.1 _, V.2.2⟩
  invFun V := ⟨V.1, fun c => by rw [← hψ]; exact V.2.1 _, V.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a)

theorem plE_val (V : HPlace k1 F) : (plE ψ hψ V).1 = V.1 := rfl
theorem plE_symm_val (V : HPlace k2 F) : ((plE ψ hψ).symm V).1 = V.1 := rfl

def fwd (V : HPlace k1 F) : V.ring →ₛₗ[(ψ : k1 →+* k2)] (plE ψ hψ V).ring where
  toFun a := ⟨(a : F), a.2⟩
  map_add' _ _ := rfl
  map_smul' c a := Subtype.ext (by
    show c • (a : F) = ψ c • (a : F)
    rw [Algebra.smul_def, Algebra.smul_def, hψ])

def bwd (V : HPlace k1 F) : (plE ψ hψ V).ring →ₛₗ[(ψ.symm : k2 →+* k1)] V.ring where
  toFun a := ⟨(a : F), a.2⟩
  map_add' _ _ := rfl
  map_smul' c a := Subtype.ext (by
    show c • (a : F) = ψ.symm c • (a : F)
    rw [Algebra.smul_def, Algebra.smul_def, ← hψ, RingEquiv.apply_symm_apply])

theorem fwd_max (V : HPlace k1 F) :
    (V.max).comap V.ring.subtype ≤
      ((((plE ψ hψ V).max).comap (plE ψ hψ V).ring.subtype).comap (fwd ψ hψ V)) :=
  fun _ ha => ha

theorem comap_max_le_comap_bwd (V : HPlace k1 F) :
    ((plE ψ hψ V).max).comap (plE ψ hψ V).ring.subtype ≤
      ((V.max).comap V.ring.subtype).comap (bwd ψ hψ V) :=
  fun _ ha => ha

def resE (V : HPlace k1 F) :
    (V.ring ⧸ (V.max).comap V.ring.subtype) ≃+
      ((plE ψ hψ V).ring ⧸ ((plE ψ hψ V).max).comap (plE ψ hψ V).ring.subtype) where
  toFun := Submodule.mapQ _ _ (fwd ψ hψ V) (fwd_max ψ hψ V)
  invFun := Submodule.mapQ _ _ (bwd ψ hψ V) (comap_max_le_comap_bwd ψ hψ V)
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H a => rw [Submodule.mapQ_apply, Submodule.mapQ_apply]; rfl
  right_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H a => rw [Submodule.mapQ_apply, Submodule.mapQ_apply]; rfl
  map_add' x y := map_add _ x y

theorem deg_plE (V : HPlace k1 F) : (plE ψ hψ V).deg = V.deg := by
  have hr := rank_eq_of_equiv_equiv (ψ : k1 → k2) (resE ψ hψ V) ψ.bijective
    (fun r m => map_smulₛₗ (Submodule.mapQ _ _ (fwd ψ hψ V) (fwd_max ψ hψ V)) r m)
  unfold HPlace.deg Module.finrank
  exact congrArg Cardinal.toNat hr.symm

def divisorTransportEquiv₂ : HDiv k1 F ≃+ HDiv k2 F := Finsupp.domCongr (plE ψ hψ)

theorem divisorTransportEquiv_apply (D : HDiv k1 F) (V : HPlace k2 F) :
    divisorTransportEquiv₂ ψ hψ D V = D ((plE ψ hψ).symm V) := by
  simp [divisorTransportEquiv₂, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

theorem isDivOf_iff (f : F) (D : HDiv k1 F) :
    IsDivOf k2 F f (divisorTransportEquiv₂ ψ hψ D) ↔ IsDivOf k1 F f D := by
  constructor
  · intro h V t ht
    have := h (plE ψ hψ V) t ht
    rwa [divisorTransportEquiv_apply, Equiv.symm_apply_apply] at this
  · intro h V t ht
    rw [divisorTransportEquiv_apply]
    exact h ((plE ψ hψ).symm V) t ht

theorem deg_divisorTransportEquiv (D : HDiv k1 F) : HDiv.deg (divisorTransportEquiv₂ ψ hψ D) = HDiv.deg D := by
  unfold HDiv.deg
  rw [divisorTransportEquiv₂, Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain]
  simp only [deg_plE]

end ConstantFieldTransport
end G
end PadicSections

namespace PadicSections
namespace G
namespace ConstantFieldTransport
open B
variable {k1 k2 F : Type} [Field k1] [Field k2] [Field F] [Algebra k1 F] [Algebra k2 F]
variable (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a)

include hψ in
theorem hψs : ∀ a, algebraMap k1 F (ψ.symm a) = algebraMap k2 F a := fun a => by
  rw [← hψ, RingEquiv.apply_symm_apply]

theorem divisorTransportEquiv_symm_eq (D : HDiv k2 F) : (divisorTransportEquiv₂ ψ hψ).symm D = divisorTransportEquiv₂ ψ.symm (hψs ψ hψ) D := by
  ext V; rw [divisorTransportEquiv_apply]
  obtain ⟨D', rfl⟩ := (divisorTransportEquiv₂ ψ hψ).surjective D
  rw [AddEquiv.symm_apply_apply, divisorTransportEquiv_apply]; rfl

theorem divisorTransportEquiv_mem_prin_iff (D : HDiv k1 F) : divisorTransportEquiv₂ ψ hψ D ∈ Prin k2 F ↔ D ∈ Prin k1 F := by
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, (isDivOf_iff ψ hψ f D).1 h⟩
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, (isDivOf_iff ψ hψ f D).2 h⟩

theorem divisorTransportEquiv_mem_div0_iff (D : HDiv k1 F) : divisorTransportEquiv₂ ψ hψ D ∈ DegreeZeroDivisors k2 F ↔ D ∈ DegreeZeroDivisors k1 F := by
  show HDiv.deg (divisorTransportEquiv₂ ψ hψ D) = 0 ↔ HDiv.deg D = 0
  rw [deg_divisorTransportEquiv]

def degreeZeroDivisorTransportHom : DegreeZeroDivisors k1 F →+ DegreeZeroDivisors k2 F :=
  ((divisorTransportEquiv₂ ψ hψ).toAddMonoidHom.comp (DegreeZeroDivisors k1 F).subtype).codRestrict _ fun D =>
    (divisorTransportEquiv_mem_div0_iff ψ hψ D).2 D.2

theorem degreeZeroDivisorTransportHom_val (D : DegreeZeroDivisors k1 F) : (degreeZeroDivisorTransportHom ψ hψ D : HDiv k2 F) = divisorTransportEquiv₂ ψ hψ D := rfl

def picardTransportHom : PicardZero k1 F →+ PicardZero k2 F :=
  QuotientAddGroup.map _ _ (degreeZeroDivisorTransportHom ψ hψ) fun D hD => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact (divisorTransportEquiv_mem_prin_iff ψ hψ D).2 hD

theorem picardTransportHom_mk (D : DegreeZeroDivisors k1 F) :
    picardTransportHom ψ hψ (QuotientAddGroup.mk D) = QuotientAddGroup.mk (degreeZeroDivisorTransportHom ψ hψ D) := rfl

def picardTransportEquiv : PicardZero k1 F ≃+ PicardZero k2 F where
  toFun := picardTransportHom ψ hψ
  invFun := picardTransportHom ψ.symm (hψs ψ hψ)
  left_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H D =>
      rw [picardTransportHom_mk, picardTransportHom_mk]; congr 1; apply Subtype.ext
      rw [degreeZeroDivisorTransportHom_val, degreeZeroDivisorTransportHom_val, ← divisorTransportEquiv_symm_eq ψ hψ, AddEquiv.symm_apply_apply]
  right_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H D =>
      rw [picardTransportHom_mk, picardTransportHom_mk]; congr 1; apply Subtype.ext
      rw [degreeZeroDivisorTransportHom_val, degreeZeroDivisorTransportHom_val, ← divisorTransportEquiv_symm_eq ψ hψ, AddEquiv.apply_symm_apply]
  map_add' := map_add _

theorem picardTransportEquiv_apply (x : PicardZero k1 F) : picardTransportEquiv ψ hψ x = picardTransportHom ψ hψ x := rfl

include hψ in
theorem keeps (σ : F ≃+* F) (h : KeepsK (K := k1) σ) : KeepsK (K := k2) σ := by
  intro c
  obtain ⟨c', hc'⟩ := h (ψ.symm c)
  refine ⟨ψ c', ?_⟩
  rw [hψ, ← hc', hψs ψ hψ]

def kautTransport (s : ConstantPreservingAut₃ k1 F) : ConstantPreservingAut₃ k2 F :=
  ⟨s.σ, keeps ψ hψ s.σ s.keep, keeps ψ hψ s.σ.symm s.keep_symm⟩

theorem kautTransport_σ (s : ConstantPreservingAut₃ k1 F) : (kautTransport ψ hψ s).σ = s.σ := rfl

theorem plE_push (s : ConstantPreservingAut₃ k1 F) (V : HPlace k1 F) :
    plE ψ hψ (HPlace.push s V) = HPlace.push (kautTransport ψ hψ s) (plE ψ hψ V) := rfl

theorem divisorTransportEquiv_push (s : ConstantPreservingAut₃ k1 F) (D : HDiv k1 F) :
    divisorTransportEquiv₂ ψ hψ (HDiv.push s D) = HDiv.push (kautTransport ψ hψ s) (divisorTransportEquiv₂ ψ hψ D) := by
  simp only [divisorTransportEquiv₂, Finsupp.domCongr_apply, HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

theorem picardTransportEquiv_push (hd : PlaceDegreeAutInvariant.{0}) (s : ConstantPreservingAut₃ k1 F) (x : PicardZero k1 F) :
    picardTransportEquiv ψ hψ (PicardZero.push hd s x) = PicardZero.push hd (kautTransport ψ hψ s) (picardTransportEquiv ψ hψ x) := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [picardTransportEquiv_apply, picardTransportEquiv_apply, picardTransportHom_mk]
    show picardTransportHom ψ hψ (QuotientAddGroup.mk (DegreeZeroDivisors.push hd s D)) =
      QuotientAddGroup.mk (DegreeZeroDivisors.push hd (kautTransport ψ hψ s) (degreeZeroDivisorTransportHom ψ hψ D))
    rw [picardTransportHom_mk]; congr 1; apply Subtype.ext
    rw [degreeZeroDivisorTransportHom_val]
    show divisorTransportEquiv₂ ψ hψ (HDiv.push s D) = HDiv.push (kautTransport ψ hψ s) (divisorTransportEquiv₂ ψ hψ D)
    exact divisorTransportEquiv_push ψ hψ s D

end ConstantFieldTransport
end G
end PadicSections

namespace PadicSections
namespace G
namespace ConstantFieldTransport
open B
variable {k1 k2 F : Type} [Field k1] [Field k2] [Field F] [Algebra k1 F] [Algebra k2 F]

theorem range_eq (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a) :
    Set.range (algebraMap k1 F) = Set.range (algebraMap k2 F) := by
  ext x; constructor
  · rintro ⟨a, rfl⟩; exact ⟨ψ a, hψ a⟩
  · rintro ⟨a, rfl⟩; exact ⟨ψ.symm a, hψs ψ hψ a⟩

theorem mem_adjoin_iff (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a)
    (S : Set F) (x : F) :
    x ∈ IntermediateField.adjoin k1 S ↔ x ∈ IntermediateField.adjoin k2 S := by
  rw [← IntermediateField.mem_toSubfield, ← IntermediateField.mem_toSubfield,
    IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield, range_eq ψ hψ]

theorem isAlgebraic_iff (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a)
    (x : F) : IsAlgebraic k1 x ↔ IsAlgebraic k2 x := by
  constructor
  · rintro ⟨p, hp, hx⟩
    refine ⟨p.map (ψ : k1 →+* k2), (Polynomial.map_ne_zero_iff ψ.injective).2 hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap k2 F).comp (ψ : k1 →+* k2) = algebraMap k1 F := by
      ext a; exact hψ a
    rw [this, ← Polynomial.aeval_def, hx]
  · rintro ⟨p, hp, hx⟩
    refine ⟨p.map (ψ.symm : k2 →+* k1), (Polynomial.map_ne_zero_iff ψ.symm.injective).2 hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap k1 F).comp (ψ.symm : k2 →+* k1) = algebraMap k2 F := by
      ext a; exact hψs ψ hψ a
    rw [this, ← Polynomial.aeval_def, hx]

theorem isAlgebraic_sub {E1 : IntermediateField k1 F} {E2 : IntermediateField k2 F}
    (h : ∀ x, x ∈ E1 ↔ x ∈ E2) (a : F) (ha : IsAlgebraic E1 a) : IsAlgebraic E2 a := by
  obtain ⟨p, hp, hx⟩ := ha
  let f : E1 →+* E2 :=
    { toFun := fun e => ⟨e, (h e).1 e.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hx

theorem isFunField (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a)
    (hF : IsFunField k1 F) : IsFunField k2 F := by
  obtain ⟨⟨S, hS⟩, ⟨x, hx, hxa⟩, hc⟩ := hF
  refine ⟨⟨S, ?_⟩, ⟨x, fun h => hx ((isAlgebraic_iff ψ hψ x).2 h), ?_⟩, fun a ha => ?_⟩
  · rw [eq_top_iff]; intro z _
    rw [← mem_adjoin_iff ψ hψ, hS]; exact IntermediateField.mem_top
  · exact ⟨fun a => isAlgebraic_sub (fun z => mem_adjoin_iff ψ hψ {x} z) a
      (Algebra.IsAlgebraic.isAlgebraic a)⟩
  · rw [← range_eq ψ hψ]; exact hc a ((isAlgebraic_iff ψ hψ a).2 ha)

theorem torsion_nsmul_picardTransportEquiv_eq_zero_iff (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a)
    (n : ℕ) (x : PicardZero k1 F) : n • picardTransportEquiv ψ hψ x = 0 ↔ n • x = 0 := by
  rw [← map_nsmul, AddEquiv.map_eq_zero_iff]

end ConstantFieldTransport
end G
end PadicSections
