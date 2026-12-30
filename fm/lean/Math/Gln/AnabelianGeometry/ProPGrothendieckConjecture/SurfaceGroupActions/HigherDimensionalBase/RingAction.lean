import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω}

theorem act_mem (s : Ω ≃ₐ[k] Ω) (h : ∀ i, s (t i) = t i) {a : Ω} (ha : a ∈ CoordinateIntegralClosure k t) : s a ∈ CoordinateIntegralClosure k t := by
  have e : ∀ c : Algebra.adjoin k (Set.range t), s c = c := fun c => by
    have : Set.EqOn (s : Ω →ₐ[k] Ω) (AlgHom.id k Ω) (Algebra.adjoin k (Set.range t)) :=
      AlgHom.eqOn_adjoin_iff.2 (by rintro _ ⟨i, rfl⟩; exact h i)
    exact this c.2
  let s' : Ω →ₐ[Algebra.adjoin k (Set.range t)] Ω := { (s : Ω →+* Ω) with commutes' := e }
  exact IsIntegral.map s' ha

theorem act_symm (s : Ω ≃ₐ[k] Ω) {z : Ω} (h : s z = z) : s.symm z = z := s.symm_apply_eq.2 h.symm

def coordinateClosureAction (s : Ω ≃ₐ[k] Ω) (h : ∀ i, s (t i) = t i) : CoordinateIntegralClosure k t ≃ₐ[k] CoordinateIntegralClosure k t where
  toFun a := ⟨s a, act_mem s h a.2⟩
  invFun a := ⟨s.symm a, act_mem s.symm (fun i => act_symm s (h i)) a.2⟩
  left_inv a := Subtype.ext (s.symm_apply_apply a)
  right_inv a := Subtype.ext (s.apply_symm_apply a)
  map_mul' a b := Subtype.ext (map_mul s a.1 b.1)
  map_add' a b := Subtype.ext (map_add s a.1 b.1)
  commutes' c := Subtype.ext (s.commutes c)

variable (s : Ω ≃ₐ[k] Ω) (h : ∀ i, s (t i) = t i)
theorem coe_coordinateClosureAction (a : CoordinateIntegralClosure k t) : (coordinateClosureAction s h a).1 = s a := rfl
theorem coe_coordinateClosureAction_symm (a : CoordinateIntegralClosure k t) : ((coordinateClosureAction s h).symm a).1 = s.symm a := rfl
theorem coordinateClosureAction_coordinate (i : Fin d) : coordinateClosureAction s h (tA k t i) = tA k t i := Subtype.ext (h i)
theorem act_mv {x y : RationalPoints₂ k t} : MovesPointTo₃ s id x y ↔ ∀ a, y (coordinateClosureAction s h a) = x a :=
  ⟨fun m a => m a _ rfl, fun m a b e => by rw [show b = coordinateClosureAction s h a from Subtype.ext e]; exact m a⟩
include h in
theorem act_ex (x : RationalPoints₂ k t) : ∃ y, MovesPointTo₃ s id x y :=
  ⟨x.comp (coordinateClosureAction s h).symm, (act_mv s h).2 fun a => by simp⟩
include h in
theorem act_ex' (y : RationalPoints₂ k t) : ∃ x, MovesPointTo₃ s id x y := ⟨y.comp (coordinateClosureAction s h), (act_mv s h).2 fun _ => rfl⟩
variable {s}
theorem act_inv {x y : RationalPoints₂ k t} (m : MovesPointTo₃ s id x y) : MovesPointTo₃ s.symm id y x := fun a b e => (m b a (by rw [e]; simp)).symm
theorem act_refl (x : RationalPoints₂ k t) : MovesPointTo₃ (AlgEquiv.refl : Ω ≃ₐ[k] Ω) id x x := fun a b e => by
  rw [show b = a from Subtype.ext e]; rfl
include h in
theorem act_trans {s' : Ω ≃ₐ[k] Ω} {x y z : RationalPoints₂ k t} (m : MovesPointTo₃ s id x y) (m' : MovesPointTo₃ s' id y z) : MovesPointTo₃ (s.trans s') id x z :=
  fun a b e => (m' (coordinateClosureAction s h a) b e).trans (m a _ rfl)
include h in
theorem act_uniq {x y y' : RationalPoints₂ k t} (m : MovesPointTo₃ s id x y) (m' : MovesPointTo₃ s id x y') : y = y' := AlgHom.ext fun b => by
  obtain ⟨a, rfl⟩ := (coordinateClosureAction s h).surjective b
  exact (m a _ rfl).trans (m' a _ rfl).symm
include h in
theorem coordinates_eq_of_moves_point {x y : RationalPoints₂ k t} (m : MovesPointTo₃ s id x y) : tx x = tx y := funext fun i => (m _ _ (h i).symm).symm
include h in
theorem exists_liesOverLine_moved {P : Ideal (CoordinateIntegralClosure k t)} {i : Fin d} (l : LiesOverLine P i) : ∃ P', LiesOverLine P' i ∧ ∀ x y, MovesPointTo₃ s id x y → (x ∈ IdealZeroLocus P ↔ y ∈ IdealZeroLocus P') := by
  have := l.1
  refine ⟨P.comap (coordinateClosureAction s h).symm, ⟨Ideal.comap_isPrime _ _, fun j => ?_⟩, fun x y m => ⟨fun o a ha => ?_, fun o a ha => ?_⟩⟩
  · rw [← l.2 j]
    refine exists_congr fun a => ?_
    rw [Ideal.mem_comap, map_sub, AlgEquiv.commutes, (coordinateClosureAction s h).symm_apply_eq.2 (coordinateClosureAction_coordinate s h j).symm]
  · rw [← o _ ha, ← (act_mv s h).1 m]; simp
  · rw [← (act_mv s h).1 m]; exact o _ (by simpa [Ideal.mem_comap] using ha)
theorem act_on {P : Ideal (CoordinateIntegralClosure k t)} {i j : Fin d} (l : LiesOverLine P i) {x y : RationalPoints₂ k t} (hx : x ∈ IdealZeroLocus P) (hy : y ∈ IdealZeroLocus P) (n : j ≠ i) : tx x j = tx y j := by
  obtain ⟨a, ha⟩ := (l.2 j).2 n
  have h1 := hx _ ha
  have h2 := hy _ ha
  simp only [map_sub, AlgHom.commutes, sub_eq_zero] at h1 h2
  exact h1.trans h2.symm

def CosetSeparatingElements : Prop := ForAllClosedExtensionsWithCoordinates fun k Ω _ _ _ _ t => ∀ S : Finset Ω, ∃ (I : Type) (_ : Fintype I) (e b : I → CoordinateIntegralClosure k t) (T : Finset (Ω ≃ₐ[k] Ω)), ∑ l, e l * b l ≠ 0 ∧ (∀ s ∈ T, ∀ i, s (t i) = t i) ∧
  ∀ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) → ((∀ z ∈ S, s z = z) → ∀ l, s (e l) = e l) ∧ ((∃ z ∈ S, s z ≠ z) → ∑ l, (e l).1 * s (b l) = 0) ∧ ∃ s' ∈ T, ∀ z ∈ S, s z = s' z
end ProPGrothendieck.SurfaceActionLimitTower.M
