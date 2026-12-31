import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line.Measure
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Fixed
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent.DescentTheta
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing TupleFiniteness.FinitenessOnLine
open Gal (frob)
open ArtinSoluble.L.Op (Witt)
open Sh (Oper TruncatedStageRing)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {Q : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {R : Type} [CommRing R] [Algebra (Witt p) R]

variable (p R) in
theorem isScal [IsCNL R] [Ints p R] [Fits p R] : IsScal p R := by
  obtain ⟨_, w, _⟩ := exists_wittExtensionIntegers_witt p
  have c : (Ints.e (p := p)).comp (algebraMap (Witt p) R) = Ints.e := RingHom.ext fun a => (Fits.e_witt (O := R) a).trans (w.e_witt a).symm
  have := Ints.isLocalHom c; have := Ints.isDomain p R; have := Ints.isDiscreteValuationRing_integers₂ p R; have := Ints.charZero p R
  have : IsAlgClosed (ResidueField R) := .of_ringEquiv _ _ (.ofBijective (ResidueField.map (algebraMap (Witt p) R))
    ⟨RingHom.injective _, fun x => (Ints.residue_onto c x).elim fun w e => ⟨residue _ w, e⟩⟩)
  exact { p_mem := Ints.p_mem p R }

variable [IsScal p R] [Algebra ℤ_[p] R] {ϖ : R} {φ : ∀ j, TruncatedStageRing R (j + 1) →+* TruncatedStageRing R j} {δ : Fin (n + 1) → Q.H →* Rˣ} {x : MatRep F.G (Fin (n + 1)) R}
  (l : ∀ j, Oper (n + 1) (TruncatedStageRing R j) 𝔫.X (𝔫.lev Q 0) →+ TruncatedStageRing R j)

def Near (v : ArtinAllFields.Cx.Pl 𝔫.K) (i : ℕ) (a : R) : Prop :=
  ∃ m ≠ 0, ∀ j Z, algebraMap R (TruncatedStageRing R j) m * l j (Sh.Oper.hecke _ _ v i * Z) = algebraMap R _ m * (algebraMap R _ a * l j Z)

theorem near_all {v} (hv : v ∉ 𝔫.lev Q 0) {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : ∀ i < n + 1, Near l v (i + 1) (M.charpolyRev.coeff (i + 1))) :
    ∀ i, Near l v i (M.charpolyRev.coeff i)
  | 0 => ⟨1, one_ne_zero, fun j Z => by
    rw [OperatorDuality.hecke_zero (𝔫.isLev Q 0) hv, Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]; simp only [map_one, one_mul]⟩
  | i + 1 => (lt_or_ge i (n + 1)).elim (h i) fun le => ⟨1, one_ne_zero, fun j Z => by
    rw [OperatorDuality.hecke_big (𝔫.isLev Q 0) hv (Nat.lt_succ_of_le le), ← Matrix.reverse_charpoly,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.reverse_natDegree_le _).trans_lt (by simpa))]
    simp only [zero_mul, RingHom.map_zero, AddMonoidHom.map_zero]⟩

theorem exists_isEig (t : Tow ϖ (fun j => algebraMap R (TruncatedStageRing R j)) φ) (ch : ∀ j, ArtinAllFields.Cx.IsChar p (𝔫.lev Q 0) (TupleFiniteness.FinitenessOnLine.chi 𝔫 δ j)) {d : ℤ} (hd : |d| ≤ F.d * (n + 1) ^ 2) (one : ∀ j, l j 1 = 1)
    (vec : ∀ j, ∃ y : RankInduction₂.Vec (Sh.functionChainComplex 𝔫.X (𝔫.lev Q 0) (𝔫.X.principalSeriesAt (TruncatedStageRing R j) (𝔫.lev Q 0) (TupleFiniteness.FinitenessOnLine.chi 𝔫 δ j)) ∅) d, ∀ Z, y.val (Z.on _ _) = l j Z)
    (push : ∀ j Z, l j (Z.push (φ j) _) = φ j (l (j + 1) Z)) (eig : ∀ a : TupleFiniteness.FinitenessOnLine.HeckeIndex₂ Q, Near l (𝔫.pl a.1 0) a.2 ((x (frob a.1.1)).charpolyRev.coeff a.2)) : ∃ Θ, 𝔬.patchedTheta.IsEig δ x Θ := by
  choose y hy using vec
  have htpy (j Z h) := (hy j Z).symm.trans (Th.val_htpy (y j) h)
  have null {j Z Z'} (h : Sh.Oper.Null (Z - Z')) : l j Z = l j Z' := by rw [← sub_eq_zero, ← (l j).map_sub]; exact htpy j _ (on_null _ h)
  have ext {a b : R} : (∀ j, algebraMap R (TruncatedStageRing R j) a = algebraMap R _ b) → a = b := t.isLim.ext
  have ex (T : compat (n + 1) φ 𝔫.X (𝔫.lev Q 0)) : ∃ a, ∀ j, algebraMap R _ a = l j (T.1 j) := t.isLim.ex _ fun j => (push j _).symm.trans (null (T.2 j))
  choose μ e using ex
  obtain ⟨H, Z, hH, hZ⟩ := t.exists_ops n Q 𝔬
  obtain ⟨Θ, h⟩ := TupleFiniteness.FinitenessOnLine.exists_sys 𝔬 l (fun j e => (Th.exists_polar_htpy_on_flagged_zero 𝔬 _ (ch j) e).imp fun _ h Z m => htpy j Z (h Z m)) (fun c => μ (Z c)) fun c m j => by
    rw [e, hZ c m]; exact null (isCf_zet_op_st 𝔬 m j).null
  refine ⟨Θ, d, hd, fun j => ⟨y j, fun w c md => (hy j _).trans ?_⟩⟩
  clear hy htpy y
  refine (congrArg (l j) ?_).trans ((e ((w.map H).prod * c.elim 1 Z) j).symm.trans (congrArg _ ?_))
  · simp only [Submonoid.coe_mul, Pi.mul_apply, Submonoid.coe_list_prod, Pi.list_prod_apply, List.map_map, Function.comp_def, hH]
    rcases c with - | c; exacts [rfl, congrArg _ (hZ c (md c rfl) j).symm]
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    rcases c with - | c; exacts [ext fun j => (e 1 j).trans (one j), (h c (md c rfl)).symm]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    obtain ⟨m, ne, k⟩ := eig a
    rw [← ih]
    refine mul_left_cancel₀ ne (ext fun j => ?_)
    simp only [RingHom.map_mul, e, ← k, ← hH]; rfl

end ArtinAllFields.EF.MC.TupleDescent.DescentTheta
