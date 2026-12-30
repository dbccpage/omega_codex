import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GaloisKernel.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable (T v D x) in
structure p0A : Prop where
  auxiliaryFullCondition : T.IsFreeOnPlacesWithGenus Y.g
  na : IsNonarchimedean v
  vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  xm : x ∈ fx (Qb p) T.af ⊤
  dx : D x = 1
  iso : ∀ d a, v (T.af d a) = v a
  oy : ∀ O : OpenSubgroup Y.Q, AuxiliaryGroupSubset T v ⊆ O → IsTowerFrame T v D x O
variable (T v D x) in
structure p0B (X : CharPTower p) (A : Subring T.KK) (r : A →+* X.E) (ρ : Y.Q →* X.F) : Prop extends p0A T v D x where
  mem : ∀ a, a ∈ A ↔ v a ≤ 1 ∧ ∀ d ∈ AuxiliaryGroupSubset T v, T.af d a = a
  ker : ∀ a, r a = 0 ↔ v a < 1
  c : Continuous ρ
  s : Function.Surjective ρ
  k : (ρ.ker : Set Y.Q) = AuxiliaryGroupSubset T v
  eqv : ∀ d (a a' : A), a' = T.af d a → r a' = ρ d • r a
  con : ∀ b, (∃ c, b = algebraMap X.k _ c) ↔ ∃ (a : A) (c : Qb p), a.1 = algebraMap _ _ c ∧ r a = b
  rs : Function.Surjective r
  act : ∀ d, ∀ a ∈ A, T.af d a ∈ A
  der : ∀ a a' : A, D a = a' → X.d (r a) = r a'
  xx : ∀ a : A, a = x → r a = X.x

variable (T) in
def p0S (a : T.KK) : OpenSubgroup Y.Q := ⟨(MulAction.stabilizer _ a).comap T.af, T.lin.2 a⟩

theorem p0_D (h : p0A T v D x) {a : T.KK} (m : ∀ d ∈ AuxiliaryGroupSubset T v, T.af d a = a) : v (D a) ≤ v a ∧ ∀ d ∈ AuxiliaryGroupSubset T v, T.af d (D a) = D a := by
  have := (h.oy (p0S T a) m).1.1.2.2.2.2 a ((tower_mem_fixedField_iff T _ _).2 fun d o => o)
  rw [h.dx, map_one, mul_one] at this
  exact ⟨this.2, fun d o => (tower_mem_fixedField_iff T _ _).1 this.1 d (m d o)⟩

theorem p0_ex (h : p0A T v D x) : ∃ X A r ρ, p0B T v D x X A r ρ := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨I, e, n, c⟩ := fr_in T.af T.lin.2 h.na h.iso
  change _ = AuxiliaryGroupSubset T v at e
  obtain ⟨F, _, _, _, j, js, jk⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq I n c
  have hp1 : v (p : T.KK) < 1 := by rw [s0_nat h.vc]; exact Padic.norm_p_lt_one
  obtain ⟨A, E, _, _, r, hA, rs, h0⟩ := s0_res h.na hp1 (fx (Qb p) T.af I).toSubfield
  replace hA : ∀ a, a ∈ A ↔ v a ≤ 1 ∧ ∀ d ∈ AuxiliaryGroupSubset T v, T.af d a = a := fun a => by
    rw [hA, ← e, and_comm]; exact and_congr_right fun _ => tower_mem_fixedField_iff T I a
  have act : ∀ d, ∀ a ∈ A, T.af d a ∈ A := fun d a m => (hA _).2 ⟨(h.iso d a).trans_le ((hA _).1 m).1, fun i o => by
    conv_rhs => rw [← ((hA _).1 m).2 _ (e.le (n.conj_mem' i (e.ge o) d))]
    simp only [← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]⟩
  have hm : ∀ a ∈ A, D a ∈ A := fun a m => (hA _).2 ⟨(p0_D h ((hA _).1 m).2).1.trans ((hA _).1 m).1, (p0_D h ((hA _).1 m).2).2⟩
  obtain ⟨V, v1, v2⟩ := exists_valuationSubring_of_isNonarchimedean (v.comp (algebraMap (Qb p) T.KK).injective) fun a b => by
    have := h.na (algebraMap (Qb p) _ a) (algebraMap (Qb p) _ b)
    rwa [← map_add] at this
  let f : V →+* A := ((algebraMap (Qb p) T.KK).comp V.subtype).codRestrict A fun a => (hA _).2 ⟨(v1 _).1 a.2, fun d _ => T.lin.1 d _⟩
  have : IsLocalHom (r.comp f) := ⟨fun a u => by_contra fun o => u.ne_zero ((h0 _).2 ((v2 _).1 ((V.valuation_lt_one_iff a).1 o)))⟩
  let _ : Algebra (IsLocalRing.ResidueField V) E := (IsLocalRing.ResidueField.lift (r.comp f)).toAlgebra
  have al : ∀ a, algebraMap _ E (IsLocalRing.residue V a) = r (f a) := fun a => rfl
  have : CharP (IsLocalRing.ResidueField V) p := (algebraMap _ E).charP (algebraMap (IsLocalRing.ResidueField V) E).injective p
  have := DiscVertices.isAlgClosed_residueField_valuationSubring₂ V
  have ks := IsLocalRing.residue_surjective (R := V)
  choose σ hσ using id rs
  choose τ hτ using id js
  have sm : ∀ a : A, v (σ (r a) - a : A) < 1 := fun a => (h0 _).1 (by rw [map_sub, hσ, sub_self])
  let M : Y.Q → A →+* A := fun d => (T.af d).toRingHom.restrict A A (act d)
  let _ : SMul F E := ⟨fun γ b => r (M (τ γ) (σ b))⟩
  have key : ∀ d a, j d • r a = r (M d a) := fun d a => by
    have : M d a = M (τ (j d)) a := Subtype.ext (by
      have := congrArg (T.af d) (((hA _).1 a.2).2 (d⁻¹ * τ (j d)) (e.le (jk.le (show j _ = 1 by rw [map_mul, map_inv, hτ, inv_mul_cancel]))))
      rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left] at this
      exact this.symm)
    change r _ = _
    rw [this, ← sub_eq_zero, ← map_sub, ← map_sub, h0]
    exact (h.iso _ _).trans_lt (sm a)
  let _ : MulSemiringAction F E :=
    { one_smul := rs.forall.2 fun a => by
        rw [← map_one j, key]
        exact congrArg r (Subtype.ext (show T.af 1 a = a by rw [map_one]; rfl))
      mul_smul := js.forall₂.2 fun c d => rs.forall.2 fun a => by
        rw [← map_mul, key, key, key]
        exact congrArg r (Subtype.ext (show T.af (c * d) a = _ by rw [map_mul]; rfl))
      smul_zero := js.forall.2 fun d => by rw [← map_zero r, key, map_zero]
      smul_add := js.forall.2 fun d => rs.forall₂.2 fun a b => by rw [← map_add, key, key, key, map_add, map_add]
      smul_one := js.forall.2 fun d => by rw [← map_one r, key, map_one]
      smul_mul := js.forall.2 fun d => rs.forall₂.2 fun a b => by rw [← map_mul, key, key, key, map_mul, map_mul] }
  have : SMulCommClass F (IsLocalRing.ResidueField V) E := ⟨js.forall.2 fun d => ks.forall.2 fun c b => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', al, key]
    exact congrArg (r · * _) (Subtype.ext (T.lin.1 d _))⟩
  let G : A → A := fun a => ⟨D a, hm _ a.2⟩
  let d0 : E → E := fun b => r (G (σ b))
  have a : ∀ a : A, d0 (r a) = r (G a) := fun a => by
    rw [← sub_eq_zero, ← map_sub, h0]
    refine lt_of_le_of_lt ?_ (sm a)
    simpa [G] using (p0_D h ((hA _).1 (σ (r a) - a).2).2).1
  have lb : ∀ y z, d0 (y * z) = y • d0 z + z • d0 y := rs.forall₂.2 fun y z => by
    rw [← map_mul, a, a, a, smul_eq_mul, smul_eq_mul, ← map_mul, ← map_mul, ← map_add]
    congr 1; ext; simp [G]
  let d : Derivation (IsLocalRing.ResidueField V) E E := Derivation.mk'
    { toFun := d0
      map_add' := rs.forall₂.2 fun y z => by
        rw [← map_add, a, a, a, ← map_add]
        congr 1; ext; simp [G]
      map_smul' := ks.forall.2 fun c y => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, lb, al, a, show G (f c) = 0 from Subtype.ext (D.map_algebraMap _), map_zero, smul_zero, add_zero, smul_eq_mul] } lb
  have xA : x ∈ A := (hA _).2 ⟨(h.oy ⊤ (Set.subset_univ _)).1.1.1.2.1, fun d _ => (tower_mem_fixedField_top_iff T _).1 h.xm d⟩
  refine ⟨{ k := IsLocalRing.ResidueField V, E := E, F := F, d := d, x := r ⟨x, xA⟩ }, A, r, j.toMonoidHom, h, hA, h0, j.continuous, js, by rw [jk, e],
    fun d a a' e => (congrArg r (Subtype.ext e)).trans (key d a).symm, fun b => ⟨?_, ?_⟩, rs, act, fun y z e => (a y).trans (congrArg r (Subtype.ext e)), fun a e => congrArg r (Subtype.ext e)⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨c, rfl⟩ := ks c
    exact ⟨f c, c, rfl, rfl⟩
  · rintro ⟨a, c, e, rfl⟩
    exact ⟨IsLocalRing.residue V ⟨c, (v1 _).2 (show v (algebraMap _ _ c) ≤ 1 from e ▸ ((hA _).1 a.2).1)⟩, congrArg r (Subtype.ext e)⟩
end ProPGrothendieck.CurveTowers.S
