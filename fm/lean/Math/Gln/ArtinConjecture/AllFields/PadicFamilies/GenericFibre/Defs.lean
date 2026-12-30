import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness

open PadicHodge IsLocalRing
open scoped TensorProduct Topology
noncomputable section
namespace ArtinAllFields.SL.RigidGenericFibre
variable {p : ℕ} [Fact p.Prime] {E E' : PadicCoeffField p}

variable (E) in
def integerRingCopyEquiv : LocalLiftingRing.OE E ≃+* OE E where
  toFun o := ⟨o.val, LocalLiftingRing.mem_coefficientRing_iff.1 o.2⟩
  invFun o := ⟨o.val, LocalLiftingRing.mem_coefficientRing_iff.2 o.2⟩
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def inc (h : E ≤ E') : OE E →+* OE E' := (Subalgebra.inclusion (S := OE E) (T := OE E') fun _ hx => ⟨h hx.1, hx.2⟩).toRingHom

@[simp] theorem inc_val (h : E ≤ E') (o : OE E) : (inc h o).val = o.val := rfl

theorem p_ne : (p : Qp p) ≠ 0 := LocalLiftingRing.l_ne

theorem norm_p : ‖(p : Qp p)‖ < 1 := LocalLiftingRing.norm_l

instance instIsLocalRingSubtypeQpMemSubalgebraPadicIntOE : IsLocalRing (OE E) := (integerRingCopyEquiv E).isLocalRing

theorem mem_maximalIdeal_integers_iff_norm_lt_one {o : OE E} : o ∈ maximalIdeal (OE E) ↔ ‖o.val‖ < 1 :=
  (isUnit_map_iff (integerRingCopyEquiv E).symm o).not.symm.trans (LocalLiftingRing.mem_lam (o := (integerRingCopyEquiv E).symm o))

theorem dvd_of_norm {a b : OE E} (ha : a.val ≠ 0) (h : ‖b.val‖ ≤ ‖a.val‖) : a ∣ b :=
  (map_dvd_iff (integerRingCopyEquiv E).symm).1 (LocalLiftingRing.dvd_of_norm ha h)

instance instIsNoetherianRingSubtypeQpMemSubalgebraPadicIntOEOfFiniteDimensionalPadicCf [fd : FiniteDimensional ℚ_[p] E] : IsNoetherianRing (OE E) :=
  have := LocalLiftingRing.noethO fd
  isNoetherianRing_of_ringEquiv _ (integerRingCopyEquiv E)

instance instIsAdicCompleteSubtypeQpMemSubalgebraPadicIntOEMaximalIdealOfFiniteDimensionalPadicCf [fd : FiniteDimensional ℚ_[p] E] : IsAdicComplete (maximalIdeal (OE E)) (OE E) :=
  have := LocalLiftingRing.noethO fd
  have := LocalLiftingRing.complO' fd
  (ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial (integerRingCopyEquiv E).toRingHom (integerRingCopyEquiv E).surjective).isAdicComplete

instance instFiniteResidueFieldSubtypeQpMemSubalgebraPadicIntOEOfFiniteDimensionalPadicCf [fd : FiniteDimensional ℚ_[p] E] : Finite (ResidueField (OE E)) := by
  obtain ⟨T, hT⟩ := LocalLiftingRing.net fd one_pos
  refine .of_surjective (fun t : T => residue _ (integerRingCopyEquiv E t)) (residue_surjective.forall.2 fun o => ?_)
  obtain ⟨t, ht, h⟩ := hT ((integerRingCopyEquiv E).symm o)
  exact ⟨⟨t, ht⟩, (Ideal.Quotient.eq.2 (mem_maximalIdeal_integers_iff_norm_lt_one.2 h)).symm⟩

instance instFiniteResidueFieldMvPowerSeries {σ A : Type} [CommRing A] [IsLocalRing A] [Finite (ResidueField A)] : Finite (ResidueField (MvPowerSeries σ A)) :=
  have : IsLocalHom (MvPowerSeries.constantCoeff (σ := σ) (R := A)) := ⟨fun _ => MvPowerSeries.isUnit_iff_constantCoeff.2⟩
  .of_injective _ (ResidueField.map (MvPowerSeries.constantCoeff (σ := σ) (R := A))).injective

variable {A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B]

variable (E A) in
abbrev Pts : Type := A →ₐ[OE E] Qp p

variable (E A) in
abbrev Fn : Type := Qp p ⊗[OE E] A

def ev (x : Pts E A) : Fn E A →ₐ[Qp p] Qp p := Algebra.TensorProduct.lift (AlgHom.id _ _) x fun _ _ => Commute.all _ _

@[simp] theorem ev_tmul (x : Pts E A) (c : Qp p) (a : A) : ev x (c ⊗ₜ a) = c * x a := rfl

variable (p) in
structure Formal where
  E : PadicCoeffField p
  [finite : FiniteDimensional ℚ_[p] E]
  A : Type
  [ring : CommRing A]
  [algebra : Algebra (OE E) A]
  [isLocal : IsLocalRing A]
  [noetherian : IsNoetherianRing A]
  [complete : IsAdicComplete (maximalIdeal A) A]
  [finiteResidue : Finite (ResidueField A)]
  reduced : ∀ a : A, (∀ x : Pts E A, x a = 0) → a = 0

attribute [instance] Formal.finite Formal.ring Formal.algebra Formal.isLocal Formal.noetherian Formal.complete Formal.finiteResidue

namespace Formal
variable (X : Formal p)

protected abbrev Pts : Type := Pts X.E X.A

protected abbrev Fn : Type := Fn X.E X.A

def Irred : Prop := IsDomain X.Fn

def Split : Prop := ∀ a : X.A, ∃ o : OE X.E, a - algebraMap _ _ o ∈ maximalIdeal X.A

theorem eq_of_pts {a b : X.A} (h : ∀ x : X.Pts, x a = x b) : a = b :=
  sub_eq_zero.1 (X.reduced _ fun x => by rw [map_sub, h, sub_self])

instance nonempty : Nonempty X.Pts := by_contra fun h => one_ne_zero (X.reduced 1 fun x => (h ⟨x⟩).elim)

end Formal

structure Hom (Y : Formal p) (E : PadicCoeffField p) (A : Type) [CommRing A] [Algebra (OE E) A] where
  le : E ≤ Y.E
  ring : A →+* Y.A
  commutes : ∀ o, ring (algebraMap (OE E) A o) = algebraMap _ _ (inc le o)

namespace Hom
variable {Y Z : Formal p} (f : Hom Y E A)

def ofAlg {A : Type} [CommRing A] [Algebra (OE Y.E) A] (φ : A →ₐ[OE Y.E] Y.A) : Hom Y Y.E A := ⟨le_rfl, φ, φ.commutes⟩

def comp (g : Hom Z Y.E Y.A) : Hom Z E A :=
  ⟨f.le.trans g.le, g.ring.comp f.ring, fun o => (congrArg g.ring (f.commutes o)).trans (g.commutes _)⟩

def compAlg (φ : B →ₐ[OE E] A) : Hom Y E B :=
  ⟨f.le, f.ring.comp φ, fun o => (congrArg f.ring (φ.commutes o)).trans (f.commutes _)⟩

def pts (y : Y.Pts) : Pts E A := ⟨y.toRingHom.comp f.ring, fun o => (congrArg y (f.commutes o)).trans (y.commutes _)⟩

@[simp] theorem pts_apply (y : Y.Pts) (a : A) : f.pts y a = y (f.ring a) := rfl

@[simp] theorem comp_pts (g : Hom Z Y.E Y.A) (z : Z.Pts) : (f.comp g).pts z = f.pts (g.pts z) := rfl

def fn : Fn E A →ₐ[Qp p] Y.Fn :=
  let i : Y.A →ₐ[OE Y.E] Y.Fn := Algebra.TensorProduct.includeRight
  Algebra.TensorProduct.lift (Algebra.ofId (Qp p) Y.Fn)
    ⟨i.toRingHom.comp f.ring, fun o => (congrArg i (f.commutes o)).trans (i.commutes _)⟩ fun _ _ => Commute.all _ _

@[simp] theorem fn_tmul (c : Qp p) (a : A) : f.fn (c ⊗ₜ a) = c ⊗ₜ f.ring a := by
  change (c ⊗ₜ[OE Y.E] (1 : Y.A)) * (1 ⊗ₜ f.ring a) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

@[simp] theorem ev_fn (y : Y.Pts) (c : Fn E A) : ev y (f.fn c) = ev (f.pts y) c := by
  induction c using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c a => rw [fn_tmul]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]

def Inner [IsLocalRing A] : Prop := ∃ π : OE Y.E, ‖π.val‖ < 1 ∧ ∀ a ∈ maximalIdeal A, algebraMap _ Y.A π ∣ f.ring a

structure Cuts (I : Ideal (Fn E A)) : Prop where
  finite : f.ring.Finite
  span : ∀ b, b ∈ Submodule.span (OE Y.E) (Set.range f.ring)
  surjective : Function.Surjective f.fn
  ker : RingHom.ker f.fn = I
  injective : Function.Injective f.pts
  range : ∀ x, (∃ y, f.pts y = x) ↔ ∀ c ∈ I, ev x c = 0

end Hom
end ArtinAllFields.SL.RigidGenericFibre
