import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.DominantRestriction
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.TraceDecomposition
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.InertiaFixesTower
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.GaloisGroupRestriction
open LocalSystemEquidistribution SpecializationOpenStabilizer
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
theorem ex (f : A →+* B) (hf : Function.Injective f) : ∃ e : FractionFieldClosure A →+* FractionFieldClosure B, ∀ x, e (algebraMap A _ x) = algebraMap B _ (f x) := by
  have h : Function.Injective ((algebraMap B (FractionFieldClosure B)).comp f) := inj.comp hf
  letI : Algebra (FractionRing A) (FractionFieldClosure B) := (IsFractionRing.lift h).toAlgebra
  let e : FractionFieldClosure A →ₐ[FractionRing A] FractionFieldClosure B := IsAlgClosed.lift
  refine ⟨e, fun x => ?_⟩
  rw [IsScalarTower.algebraMap_apply A (FractionRing A) (FractionFieldClosure A)]
  exact (e.commutes _).trans (IsFractionRing.lift_algebraMap h x)
theorem mk (s : FractionFieldClosure A ≃+* FractionFieldClosure A) (h : ∀ x, s (algebraMap A _ x) = algebraMap A _ x) : ∃ g : FractionFieldGaloisGroup A, ∀ x, g x = s x := by
  refine ⟨AlgEquiv.ofRingEquiv (f := s) fun k => ?_, fun _ => rfl⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A := A) k
  simp only [map_div₀, ← IsScalarTower.algebraMap_apply, h]
theorem res (e : FractionFieldClosure A →+* FractionFieldClosure B) (he : ∀ (g : FractionFieldGaloisGroup B) (x : A), g (e (algebraMap A _ x)) = e (algebraMap A _ x)) :
    ∃ r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A, Continuous r ∧ ∀ g x, g (e x) = e (r g x) := by
  choose s hs using stable e he
  have h1 : ∀ g : FractionFieldGaloisGroup B, ∃ g' : FractionFieldGaloisGroup A, ∀ x, g (e x) = e (g' x) := fun g => by
    let t : FractionFieldClosure A ≃+* FractionFieldClosure A :=
      { toFun := s g, invFun := s g⁻¹
        left_inv := fun x => e.injective (by rw [← hs, ← hs]; simp)
        right_inv := fun x => e.injective (by rw [← hs, ← hs]; simp)
        map_mul' := fun x y => e.injective (by simp only [map_mul, ← hs])
        map_add' := fun x y => e.injective (by simp only [map_add, ← hs]) }
    obtain ⟨g', h⟩ := mk t fun x => e.injective ((hs g _).symm.trans (he g x))
    exact ⟨g', fun x => by rw [h]; exact hs g x⟩
  choose r hr using h1
  let r' : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A := MonoidHom.mk' r fun g h => AlgEquiv.ext fun x => e.injective (by
    rw [← hr, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hr, ← hr])
  refine ⟨r', SpecializationFixedPoints.cont r' fun x => ?_, hr⟩
  convert stab_open (K := FractionRing B) (e x) using 3 with g
  rw [hr, e.injective.eq_iff]; rfl
theorem fin_ex {K M : Type} [Field K] [Field M] [IsAlgClosed K] (e : K →+* M) (y : M) (hy : IsOfFinOrder y) : ∃ x, IsOfFinOrder x ∧ e x = y := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hy
  obtain ⟨c, rfl⟩ := GenericValuationFilter.const_of e y fun V _ => (SpecializationValuationComparison.pow_mem_iff V y hn.ne').1 (h ▸ V.one_mem)
  exact ⟨c, isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, e.injective (by simpa using h)⟩, rfl⟩
theorem rel (e : FractionFieldClosure A →+* FractionFieldClosure B) (g : FractionFieldGaloisGroup B) (g' : FractionFieldGaloisGroup A) (h : ∀ x, g (e x) = e (g' x)) (m : ℕ) :
    (∀ x : FractionFieldClosure B, IsOfFinOrder x → g x = x ^ m) ↔ ∀ x : FractionFieldClosure A, IsOfFinOrder x → g' x = x ^ m := by
  refine ⟨fun H x hx => e.injective ?_, fun H y hy => ?_⟩
  · rw [← h, H (e x) (e.toMonoidHom.isOfFinOrder hx), map_pow]
  · obtain ⟨x, hx, rfl⟩ := fin_ex e y hy
    rw [h, H x hx, map_pow]
end PadicSections.G.FunctionFieldLanglands.GaloisGroupRestriction
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open GaloisGroupRestriction SpecializationOpenStabilizer
theorem localSystemRestriction_holds : Rst := by
  intro ka kb A B _ _ _ _ _ _ _ _ _ f hf
  refine ⟨ex (f : A →+* B) hf, fun e he => ?_⟩
  obtain ⟨r, hc, hr⟩ := res e fun g x => by rw [he, galois_apply_algebraMap]
  refine ⟨r, hc, hr, fun g => ⟨?_, fun n => ⟨rel e g _ (hr g) _, ?_⟩⟩, fun H => ?_⟩
  · simpa [Geo] using rel e g _ (hr g) 1
  · rintro z ⟨ph, h1, h2⟩
    let t : Ab A →+* Ab B := (e.comp (Ab A).val.toRingHom).codRestrict (Ab B) fun x =>
      IsIntegral.map_of_comp_eq (f : A →+* B) e (RingHom.ext fun a => (he a).symm) x.2
    refine ⟨ph.comp t, fun a => ?_, fun x y hxy => h2 (t x) (t y) ?_⟩
    · rw [RingHom.comp_apply, show t (algebraMap A _ a) = algebraMap B _ (f a) from Subtype.ext (he a), h1]; rfl
    · change g (e x) = e y; rw [hr, hxy]
  · have hp : ExpChar (FractionFieldClosure B) (ringExpChar B) := expChar_of_injective_algebraMap inj _
    have hp' : ExpChar (FractionFieldClosure A) (ringExpChar B) := e.expChar e.injective _
    have h0 : ∀ y : B, ∃ c, e c = algebraMap B _ y ∧ ∀ g : FractionFieldGaloisGroup A, g c = c := fun y => by
      obtain ⟨m, x, x', hx, h⟩ := H y
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap A (FractionFieldClosure A) x / algebraMap A _ x') (expChar_pow_pos B (ringExpChar B) m)
      refine ⟨c, iterateFrobenius_inj _ (ringExpChar B) m ?_, fun g => iterateFrobenius_inj _ (ringExpChar B) m ?_⟩
      · simp only [iterateFrobenius_def]
        rw [← map_pow, hc, map_div₀, he, he, ← h, map_mul, map_pow, mul_div_cancel_right₀]
        exact (map_ne_zero_iff _ inj).2 ((map_ne_zero_iff _ hf).2 hx)
      · simp only [iterateFrobenius_def]
        rw [← map_pow, hc, map_div₀, galois_apply_algebraMap, galois_apply_algebraMap]
    have hs : Function.Surjective e := fun w => GenericValuationFilter.const_of e w fun V hV => by
      have h1 : ∀ k : FractionRing B, algebraMap _ (FractionFieldClosure B) k ∈ V := fun k => by
        obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A := B) k
        obtain ⟨c, hc, -⟩ := h0 a
        obtain ⟨c', hc', -⟩ := h0 a'
        simp only [map_div₀, ← IsScalarTower.algebraMap_apply, ← hc, ← hc']
        rw [← map_div₀]; exact hV _
      obtain ⟨P, hP, e'⟩ := Algebra.IsIntegral.isIntegral (R := FractionRing B) w
      refine ValConjDet.mem_of_int _ V le_rfl ⟨P.map ((algebraMap _ (FractionFieldClosure B)).codRestrict _ h1), hP.map _, ?_⟩
      rw [Polynomial.eval₂_map]; exact e'
    refine ⟨fun g g' h => AlgEquiv.ext fun w => ?_, fun g => ?_⟩
    · obtain ⟨x, rfl⟩ := hs w; rw [hr, hr, h]
    · let E := RingEquiv.ofBijective e ⟨e.injective, hs⟩
      have hE : ∀ x, (E.symm.trans (g.toRingEquiv.trans E)) (e x) = e (g x) := fun x => by
        have : E.symm (e x) = x := E.symm_apply_apply x
        simp only [RingEquiv.trans_apply, this]; rfl
      obtain ⟨g', h⟩ := mk (E.symm.trans (g.toRingEquiv.trans E)) fun y => by
        obtain ⟨c, hc, h⟩ := h0 y
        rw [← hc, hE, h]
      exact ⟨g', AlgEquiv.ext fun x => e.injective (by rw [← hr, h, hE])⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
