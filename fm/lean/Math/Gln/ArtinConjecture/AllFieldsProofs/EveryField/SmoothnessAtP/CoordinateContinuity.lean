import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.Unobstructed
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function Gal

theorem isCont_aeval {A R T ι : Type} [CommRing A] [CommRing R] [Algebra A R] [TopologicalSpace T] {h : T → ι → R}
    (hc : ∀ i, IsCont A fun t => h t i) (P : MvPolynomial ι ℤ) : IsCont A fun t => MvPolynomial.aeval (h t) P := by
  refine MvPolynomial.induction_on (motive := fun P => IsCont A fun t => MvPolynomial.aeval (h t) P) P (fun a => ?_) (fun P Q hP hQ => ?_) (fun P i hP => ?_)
  · simpa only [MvPolynomial.aeval_C] using IsCont.const (A := A) (T := T) (algebraMap ℤ R a)
  · simpa only [map_add] using hP.add hQ
  · simpa only [map_mul, MvPolynomial.aeval_X] using hP.mul (hc i)

theorem isCont_nat {ι : Type} (Φ : ∀ (R : Type) [CommRing R], (ι → R) → R)
    (nat : ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R') (w : ι → R), f (Φ R w) = Φ R' (f ∘ w))
    {A R T : Type} [CommRing A] [CommRing R] [Algebra A R] [TopologicalSpace T] {h : T → ι → R}
    (hc : ∀ i, IsCont A fun t => h t i) : IsCont A fun t => Φ R (h t) :=
  (isCont_aeval hc (Φ (MvPolynomial ι ℤ) MvPolynomial.X)).congr fun t => by
    let f : MvPolynomial ι ℤ →+* R := (MvPolynomial.aeval (R := ℤ) (h t)).toRingHom
    have e := nat (MvPolynomial ι ℤ) R f MvPolynomial.X
    have w : (⇑f ∘ MvPolynomial.X) = h t := funext fun i => MvPolynomial.aeval_X _ _
    rw [w] at e; exact e

variable {n : ℕ}

def co {R : Type} (g : El n R) : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin n → R := Sum.elim (fun ik => g.y ik.1 ik.2) g.e
def ofCo {R : Type} (w : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin n → R) : El n R := ⟨Matrix.of fun i k => w (.inl (i, k)), fun j => w (.inr j)⟩

theorem ofCo_co {R : Type} (g : El n R) : ofCo (co g) = g := El.ext (Matrix.ext fun _ _ => rfl) rfl
theorem map_ofCo {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (w : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin n → R) :
    (ofCo w).map f = ofCo (f ∘ w) := El.ext (Matrix.ext fun _ _ => rfl) rfl
theorem co_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : El n R) (a) : f (co g a) = co (g.map f) a := by
  cases a <;> rfl

section
variable {A R T : Type} [CommRing A] [CommRing R] [Algebra A R] [TopologicalSpace T]

theorem isCont_coordinate_groupMul {t : T → Fin n → R} {g h : T → El n R} (ht : ∀ j, IsCont A fun s => t s j) (hg : ∀ a, IsCont A fun s => co (g s) a)
    (hh : ∀ a, IsCont A fun s => co (h s) a) (a) : IsCont A fun s => co (groupLaw₂ (t s) (g s) (h s)) a := by
  have := isCont_nat (ι := Fin n ⊕ (((Fin (n + 1) × Fin (n + 1)) ⊕ Fin n) ⊕ ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin n)))
    (fun R _ w => co (groupLaw₂ (w ∘ Sum.inl) (ofCo (w ∘ Sum.inr ∘ Sum.inl)) (ofCo (w ∘ Sum.inr ∘ Sum.inr))) a)
    (fun R R' _ _ f w => by rw [co_map, map_groupMul, map_ofCo, map_ofCo]; rfl)
    (A := A) (h := fun s => Sum.elim (t s) (Sum.elim (co (g s)) (co (h s)))) (fun i => by
      rcases i with j | b | b
      exacts [ht j, hg b, hh b])
  refine this.congr fun s => ?_
  show co (groupLaw₂ (t s) (ofCo (co (g s))) (ofCo (co (h s)))) a = _
  rw [ofCo_co, ofCo_co]

theorem isCont_a {t : T → Fin n → R} {g : T → El n R} (ht : ∀ j, IsCont A fun s => t s j) (hg : ∀ a, IsCont A fun s => co (g s) a) (j : Fin n) :
    IsCont A fun s => El.a (t s) (g s) j := by
  have := isCont_nat (ι := Fin n ⊕ ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin n))
    (fun R _ w => El.a (w ∘ Sum.inl) (ofCo (w ∘ Sum.inr)) j)
    (fun R R' _ _ f w => by rw [Rep.map_a, map_ofCo]; rfl)
    (A := A) (h := fun s => Sum.elim (t s) (co (g s))) (fun i => by
      rcases i with j | b
      exacts [ht j, hg b])
  refine this.congr fun s => ?_
  show El.a (t s) (ofCo (co (g s))) j = _
  rw [ofCo_co]

theorem isCont_det {t : T → Fin n → R} {g : T → El n R} (ht : ∀ j, IsCont A fun s => t s j) (hg : ∀ a, IsCont A fun s => co (g s) a) :
    IsCont A fun s => (toMat (t s) (g s).y).det := by
  have := isCont_nat (ι := Fin n ⊕ ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin n))
    (fun R _ w => (toMat (w ∘ Sum.inl) (ofCo (w ∘ Sum.inr)).y).det)
    (fun R R' _ _ f w => by rw [RingHom.map_det, RingHom.mapMatrix_apply, map_toMat]; rfl)
    (A := A) (h := fun s => Sum.elim (t s) (co (g s))) (fun i => by
      rcases i with j | b
      exacts [ht j, hg b])
  refine this.congr fun s => ?_
  show (toMat (t s) (ofCo (co (g s))).y).det = _
  rw [ofCo_co]

theorem isCont_val {g : T → El n R} (hg : ∀ a, IsCont A fun s => co (g s) a) (a : ElementCoordinate n) : IsCont A fun s => a.val (g s) := by
  cases a with
  | y i k => exact (hg (.inl (i, k))).sub (IsCont.const ((1 : Mat n R) i k))
  | e j => exact hg (.inr j)
end

theorem isUnit_of_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') [IsLocalHom f] {t : Fin n → R} {g : El n R}
    (h : IsUnit (TriangularMonoid.of (f ∘ t) (g.map f))) : IsUnit (TriangularMonoid.of t g) := by
  obtain ⟨d, a⟩ := (TriangularMonoid.isUnit_iff _).1 h
  refine (TriangularMonoid.isUnit_iff t).2 ⟨.of_map f _ ?_, fun j => .of_map f _ ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, map_toMat]; exact d
  · rw [Rep.map_a]; exact a j

end ArtinAllFieldsProofs.LiftingAtP
