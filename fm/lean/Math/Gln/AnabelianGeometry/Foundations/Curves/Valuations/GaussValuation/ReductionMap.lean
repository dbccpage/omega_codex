import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable

noncomputable section

namespace PadicSections
namespace V

open MvPolynomial

theorem tableRingEvalHom_ker {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (x : S) (om : Fin (m + 1) → S)
    (h : SatisfiesMulTable φ c x om) :
    MulTableRelations R m c ≤ RingHom.ker (MvPolynomial.eval₂Hom φ fun v => v.elim x om) := by
  unfold MulTableRelations
  rw [Ideal.span_le]
  rintro _ (rfl | ⟨p, rfl⟩)
  · rw [SetLike.mem_coe, RingHom.mem_ker]
    simp [h.1]
  · rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [map_sub, map_mul, map_sum, MvPolynomial.eval₂Hom_X', Polynomial.hom_eval₂,
      MvPolynomial.eval₂Hom_comp_C, Option.elim]
    exact sub_eq_zero.mpr (h.2 p.1 p.2)

def TableRingEvalHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (x : S) (om : Fin (m + 1) → S)
    (h : SatisfiesMulTable φ c x om) : MulTableRing R m c →+* S :=
  Ideal.Quotient.lift (MulTableRelations R m c) (MvPolynomial.eval₂Hom φ fun v => v.elim x om)
    fun _ ha => tableRingEvalHom_ker φ c x om h ha

theorem tableRingEvalHom_mk {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (x : S) (om : Fin (m + 1) → S)
    (h : SatisfiesMulTable φ c x om) (P : MvPolynomial (MulTableVar m) R) :
    TableRingEvalHom φ c x om h (Ideal.Quotient.mk _ P) = MvPolynomial.eval₂ φ (fun v => v.elim x om) P :=
  Ideal.Quotient.lift_mk _ _ _

theorem tableRingEvalHom_X {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (x : S) (om : Fin (m + 1) → S)
    (h : SatisfiesMulTable φ c x om) (v : MulTableVar m) :
    TableRingEvalHom φ c x om h (Ideal.Quotient.mk _ (X v)) = v.elim x om := by
  simp [tableRingEvalHom_mk]

theorem tableRingEvalHom_alg {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (x : S) (om : Fin (m + 1) → S)
    (h : SatisfiesMulTable φ c x om) (a : R) :
    TableRingEvalHom φ c x om h (algebraMap R _ a) = φ a := by
  have e : algebraMap R (MulTableRing R m c) a = Ideal.Quotient.mk _ (C a) := rfl
  rw [e, tableRingEvalHom_mk, MvPolynomial.eval₂_C]

theorem tableRingEvalHom_smul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (x : S) (om : Fin (m + 1) → S)
    (h : SatisfiesMulTable φ c x om) (a : R) (y : MulTableRing R m c) :
    TableRingEvalHom φ c x om h (a • y) = φ a * TableRingEvalHom φ c x om h y := by
  rw [Algebra.smul_def, map_mul, tableRingEvalHom_alg]

theorem tableRingEvalHom_mono {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (x : S) (om : Fin (m + 1) → S)
    (h : SatisfiesMulTable φ c x om) (b : ℕ × Fin (m + 1)) :
    TableRingEvalHom φ c x om h (MulTableMonomial R m c b) = x ^ b.1 * om b.2 := by
  simp [tableRingEvalHom_mk, MulTableMonomial]

theorem tableRingReduction_ker {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) :
    MulTableRelations R m c ≤ RingHom.ker ((Ideal.Quotient.mk (MulTableRelations R' m fun i j k => (c i j k).map f)).comp
      (MvPolynomial.map f)) := by
  conv_lhs => unfold MulTableRelations
  rw [Ideal.span_le]
  rintro _ (rfl | ⟨p, rfl⟩)
  · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    unfold MulTableRelations
    apply Ideal.subset_span
    simp
  · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    unfold MulTableRelations
    apply Ideal.subset_span
    apply Set.mem_insert_of_mem
    refine ⟨p, ?_⟩
    simp only [map_sub, map_mul, map_sum, MvPolynomial.map_X, Polynomial.hom_eval₂,
      Polynomial.eval₂_map, MvPolynomial.map_comp_C]

def TableRingReduction {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) :
    MulTableRing R m c →+* MulTableRing R' m (fun i j k => (c i j k).map f) :=
  Ideal.Quotient.lift (MulTableRelations R m c) _ fun _ ha => tableRingReduction_ker f m c ha

theorem tableRingReduction_mk {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (P : MvPolynomial (MulTableVar m) R) :
    TableRingReduction f m c (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (MvPolynomial.map f P) := by
  exact Ideal.Quotient.lift_mk _ _ _

theorem tableRingReduction_alg {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (a : R) :
    TableRingReduction f m c (algebraMap R _ a) = algebraMap R' _ (f a) := by
  have e : algebraMap R (MulTableRing R m c) a = Ideal.Quotient.mk _ (C a) := rfl
  have e' : algebraMap R' (MulTableRing R' m fun i j k => (c i j k).map f) (f a) =
    Ideal.Quotient.mk _ (C (f a)) := rfl
  rw [e, e', tableRingReduction_mk, MvPolynomial.map_C]

theorem tableRingReduction_smul {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (a : R) (y : MulTableRing R m c) :
    TableRingReduction f m c (a • y) = f a • TableRingReduction f m c y := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, tableRingReduction_alg]

theorem tableRingReduction_mono {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (b : ℕ × Fin (m + 1)) :
    TableRingReduction f m c (MulTableMonomial R m c b) = MulTableMonomial R' m _ b := by
  simp [MulTableMonomial, tableRingReduction_mk]

theorem tableRingReduction_X {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (v : MulTableVar m) :
    TableRingReduction f m c (Ideal.Quotient.mk _ (X v)) = Ideal.Quotient.mk _ (X v) := by
  simp [tableRingReduction_mk]

theorem tableRingReduction_surj {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (hf : Function.Surjective f) :
    Function.Surjective (TableRingReduction f m c) := by
  intro q
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨P', rfl⟩ := MvPolynomial.map_surjective f hf P
  exact ⟨_, tableRingReduction_mk f m c P'⟩

end V
end PadicSections
