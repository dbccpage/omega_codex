import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.IrreduciblePullback
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

abbrev Q {E : PadicHodge.PadicCoeffField l} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (N : ℕ) : Type := T.R ⧸ maximalIdeal T.R ^ (N + 1)

theorem pow_ne_top {R : Type} [CommRing R] [IsLocalRing R] (N : ℕ) : maximalIdeal R ^ (N + 1) ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.pow_le_self (by omega))

instance ntQ {E : PadicHodge.PadicCoeffField l} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (N : ℕ) : Nontrivial (Q T N) :=
  Ideal.Quotient.nontrivial_iff.2 (pow_ne_top N)

instance locQ {E : PadicHodge.PadicCoeffField l} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (N : ℕ) : IsLocalRing (Q T N) :=
  .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E]

theorem finQ (σ : Type) [Finite σ] (N : ℕ) :
    IsFiniteLocalPadicAlgebra l (Q (LocalLiftingRing.A.mvPowerSeriesCompleteLocal (inferInstance : FiniteDimensional ℚ_[l] E) σ) N) := by
  set T := LocalLiftingRing.A.mvPowerSeriesCompleteLocal (inferInstance : FiniteDimensional ℚ_[l] E) σ
  let o := BreuilKisin.PointClosedness.oR T
  letI := o.toRingHom.toAlgebra
  have : IsScalarTower ℤ_[l] (PadicHodge.OE E) T.R := .of_algebraMap_eq fun a => (o.commutes a).symm
  let y : T.R →+* PadicHodge.OE E :=
    (BreuilKisin.PointClosedness.eO E).symm.toRingHom.comp (MvPowerSeries.constantCoeff (σ := σ) (R := LocalLiftingRing.OE E))
  have hy : ∀ a, y (algebraMap (PadicHodge.OE E) T.R a) = a := fun a => by
    change (BreuilKisin.PointClosedness.eO E).symm (MvPowerSeries.constantCoeff (algebraMap (LocalLiftingRing.OE E) (MvPowerSeries σ (LocalLiftingRing.OE E))
      (BreuilKisin.PointClosedness.eO E a))) = a
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      MvPowerSeries.constantCoeff_C, RingEquiv.symm_apply_apply]
  have hK : RingHom.ker y ^ (N + 1) ≤ maximalIdeal T.R ^ (N + 1) := Ideal.pow_right_mono (fun g hg => by
    have e : y g = 0 := hg
    have e2 : MvPowerSeries.constantCoeff g = 0 := (map_eq_zero_iff _ (BreuilKisin.PointClosedness.eO E).symm.injective).1 e
    exact LocalLiftingRing.A.mem_max.2 (by rw [e2]; exact zero_mem _)) _
  have := BreuilKisin.PointClosedness.fin_quot y hy hK
  exact ⟨.trans (PadicHodge.OE E) _, inferInstance⟩

variable {n : ℕ}
abbrev MatrixPowerSeriesRing (E : PadicHodge.PadicCoeffField l) [FiniteDimensional ℚ_[l] E] (n : ℕ) : LocalLiftingRing.CompleteNoetherianLocalAlgebra E :=
  LocalLiftingRing.A.mvPowerSeriesCompleteLocal (inferInstance : FiniteDimensional ℚ_[l] E) (Fin n × Fin n)
def xv : Matrix (Fin n) (Fin n) (MatrixPowerSeriesRing E n).R := Matrix.of fun i j => MvPowerSeries.X (i, j)

theorem xv_mem_maximalIdeal (i j : Fin n) : xv (E := E) i j ∈ maximalIdeal (MatrixPowerSeriesRing E n).R := TameTaylorWilesSystems.TameRingComponents.X_max _ (i, j)

theorem isUnit_map_add_xv (X0 : GL (Fin n) (PadicHodge.OE E)) : IsUnit (X0.val.map (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n)) + xv) := by
  rw [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det]
  have : (residue (MatrixPowerSeriesRing E n).R).mapMatrix (X0.val.map (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n)) + xv) =
      (residue (MatrixPowerSeriesRing E n).R).mapMatrix (X0.val.map (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n))) := Matrix.ext fun i j => by
    simp [(residue_eq_zero_iff _).2 (xv_mem_maximalIdeal i j)]
  rw [this, ← RingHom.map_det, residue_ne_zero_iff_isUnit]
  have e : (X0.val.map (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n))).det = BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) X0.val.det :=
    (RingHom.map_det (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n)).toRingHom X0.val).symm
  rw [e]
  exact ((isUnit_iff_isUnit_det _).1 X0.isUnit).map _

def UniversalMatrixDeformation (X0 : GL (Fin n) (PadicHodge.OE E)) : GL (Fin n) (MatrixPowerSeriesRing E n).R := (isUnit_map_add_xv X0).unit
def Xq (X0 : GL (Fin n) (PadicHodge.OE E)) (N : ℕ) : GL (Fin n) (Q (MatrixPowerSeriesRing E n) N) :=
  Matrix.GeneralLinearGroup.map (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (MatrixPowerSeriesRing E n).R ^ (N + 1))).toRingHom (UniversalMatrixDeformation X0)

def g0 : PadicHodge.OE E →ₐ[ℤ_[l]] Q (MatrixPowerSeriesRing E n) 0 := (Ideal.Quotient.mkₐ ℤ_[l] _).comp (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n))

theorem map_universalMatrix_at_zero (X0 : GL (Fin n) (PadicHodge.OE E)) :
    Matrix.GeneralLinearGroup.map (g0 (E := E) (n := n)).toRingHom X0 = Xq X0 0 := Units.ext (Matrix.ext fun i j => by
  change Ideal.Quotient.mk _ (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) (X0.val i j)) =
    Ideal.Quotient.mk _ (X0.val.map (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n)) i j + xv i j)
  have hx : Ideal.Quotient.mk (maximalIdeal (MatrixPowerSeriesRing E n).R ^ (0 + 1)) (xv i j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (by rw [zero_add, pow_one]; exact xv_mem_maximalIdeal i j)
  rw [Matrix.map_apply, map_add, hx, add_zero])

def pi (N : ℕ) : Q (MatrixPowerSeriesRing E n) (N + 1) →ₐ[ℤ_[l]] Q (MatrixPowerSeriesRing E n) N :=
  Ideal.Quotient.factorₐ ℤ_[l] (Ideal.pow_le_pow_right (by omega : N + 1 ≤ N + 1 + 1))

theorem XqS (X0 : GL (Fin n) (PadicHodge.OE E)) (N : ℕ) :
    Matrix.GeneralLinearGroup.map (pi (E := E) (n := n) N).toRingHom (Xq X0 (N + 1)) = Xq X0 N :=
  Units.ext (Matrix.ext fun i j => rfl)

end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}

def LiftFamilyLevel (X0 : GL (Fin n) (PadicHodge.OE E)) (μ : Fin n → ℕ) (h N : ℕ) : Type :=
  {q : (Γ l → GL (Fin n) (Q (MatrixPowerSeriesRing E n) N)) × Matrix (Fin n) (Fin n) (AinfWithCoefficients l (Q (MatrixPowerSeriesRing E n) N)) //
    IsFontaineLaffaille (p := l) h (Xq X0 N) μ q.1 q.2}

variable {X0 : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ} {h : ℕ} {ρ0 : Γ l → GL (Fin n) (PadicHodge.OE E)}
  {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}

def lv0 (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) : LiftFamilyLevel X0 μ h 0 :=
  ⟨(BreuilKisin.psh (g0 (E := E) (n := n)).toRingHom ρ0, Y0.map (mx g0).R), by
    rw [← map_universalMatrix_at_zero X0]; exact AinfFrobeniusEquations.IsFontaineLaffaille.map g0 F0⟩

theorem ex_next (hh : h + 2 ≤ l) (hμ : ∀ j, μ j ≤ h) (N : ℕ) (q : LiftFamilyLevel X0 μ h N) :
    ∃ q' : LiftFamilyLevel X0 μ h (N + 1), BreuilKisin.psh (pi N).toRingHom q'.1.1 = q.1.1 ∧ q'.1.2.map (mx (pi N)).R = q.1.2 := by
  have F := fLex l n h (Q (MatrixPowerSeriesRing E n) (N + 1)) (Xq X0 (N + 1)) μ (finQ _ (N + 1)) hh hμ
  obtain ⟨ρ, Y, H, e1, e2⟩ := (F.2.2 _ (pi N)).2
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega : N + 1 ≤ N + 1 + 1))) (ntQ _ N) q.1.1 q.1.2
    (by rw [XqS X0 N]; exact q.2)
  exact ⟨⟨(ρ, Y), H⟩, e1, e2⟩

def fam (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) : (N : ℕ) → LiftFamilyLevel X0 μ h N
  | 0 => lv0 F0
  | N + 1 => (ex_next hh F0.le N (fam hh F0 N)).choose

theorem fam_succ (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) (N : ℕ) :
    BreuilKisin.psh (pi N).toRingHom (fam hh F0 (N + 1)).1.1 = (fam hh F0 N).1.1 ∧
      (fam hh F0 (N + 1)).1.2.map (mx (pi N)).R = (fam hh F0 N).1.2 :=
  (ex_next hh F0.le N (fam hh F0 N)).choose_spec

end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂
variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
variable {X0 : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ} {h : ℕ} {ρ0 : Γ l → GL (Fin n) (PadicHodge.OE E)}
  {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}

def p0 (N : ℕ) : Q (MatrixPowerSeriesRing E n) N →ₐ[ℤ_[l]] Q (MatrixPowerSeriesRing E n) 0 :=
  Ideal.Quotient.factorₐ ℤ_[l] (Ideal.pow_le_pow_right (by omega : 0 + 1 ≤ N + 1))

theorem p0_succ (N : ℕ) : (p0 (E := E) (n := n) N).comp (pi N) = p0 (N + 1) :=
  Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ => rfl)

theorem p0_zero : p0 (E := E) (n := n) 0 = AlgHom.id ℤ_[l] _ :=
  Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ => rfl)

theorem fam_p0 (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) (N : ℕ) :
    (fam hh F0 N).1.2.map (mx (p0 N)).R = (fam hh F0 0).1.2 := by
  induction N with
  | zero => rw [p0_zero]; exact Matrix.ext fun i j => mx_id_R_apply _
  | succ N ih =>
    rw [← ih, ← (fam_succ hh F0 N).2, ← p0_succ]
    ext i j; simp only [Matrix.map_apply, mx_R_mx_R_eq_comp]
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}

abbrev MatrixPairIndex (n : ℕ) : Type := (Fin n × Fin n) ⊕ (Fin n × Fin n)
abbrev S (E : PadicHodge.PadicCoeffField l) [FiniteDimensional ℚ_[l] E] (n : ℕ) : LocalLiftingRing.CompleteNoetherianLocalAlgebra E :=
  LocalLiftingRing.A.mvPowerSeriesCompleteLocal (inferInstance : FiniteDimensional ℚ_[l] E) (MatrixPairIndex n)

def toZ {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) : A.R →ₐ[ℤ_[l]] B.R :=
  { f.toRingHom with commutes' := fun a => f.commutes _ }

theorem toZ_apply {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) (x : A.R) : toZ f x = f x := rfl

theorem le_comap {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) (N : ℕ) :
    maximalIdeal A.R ^ (N + 1) ≤ (maximalIdeal B.R ^ (N + 1)).comap (toZ f) :=
  (Ideal.pow_right_mono (fun _ hr => LocalLiftingRing.A.map_max f hr) _).trans (Ideal.le_comap_pow _ _)

def qm {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) (N : ℕ) : Q A N →ₐ[ℤ_[l]] Q B N :=
  Ideal.quotientMapₐ _ (toZ f) (le_comap f N)

theorem quotientMap_mk₂ {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) (N : ℕ) (x : A.R) :
    qm f N (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := rfl

def ix : (MatrixPowerSeriesRing E n).R →ₐ[LocalLiftingRing.OE E] (S E n).R :=
  (TameTaylorWilesSystems.TameRingComponents.exists_mvPowerSeries_algHom_X_eq (Fin n × Fin n) (S E n) (fun i => X (Sum.inl i)) fun i => TameTaylorWilesSystems.TameRingComponents.X_max _ _).choose

theorem ix_apply_X (i : Fin n × Fin n) : ix (E := E) (X i) = X (Sum.inl i) :=
  (TameTaylorWilesSystems.TameRingComponents.exists_mvPowerSeries_algHom_X_eq (Fin n × Fin n) (S E n) (fun i => X (Sum.inl i)) fun i => TameTaylorWilesSystems.TameRingComponents.X_max _ _).choose_spec i

def ps : (S E n).R →ₐ[LocalLiftingRing.OE E] (MatrixPowerSeriesRing E n).R :=
  (TameTaylorWilesSystems.TameRingComponents.exists_mvPowerSeries_algHom_X_eq (MatrixPairIndex n) (MatrixPowerSeriesRing E n) (Sum.elim X fun _ => 0) fun i => by
    rcases i with i | i
    · exact TameTaylorWilesSystems.TameRingComponents.X_max _ _
    · exact zero_mem _).choose

theorem ps_X (i : MatrixPairIndex n) : ps (E := E) (X i) = Sum.elim X (fun _ => 0) i :=
  (TameTaylorWilesSystems.TameRingComponents.exists_mvPowerSeries_algHom_X_eq (MatrixPairIndex n) (MatrixPowerSeriesRing E n) (Sum.elim X fun _ => 0) fun i => by
    rcases i with i | i
    · exact TameTaylorWilesSystems.TameRingComponents.X_max _ _
    · exact zero_mem _).choose_spec i

theorem retraction_comp_inclusion : (ps (E := E) (n := n)).comp ix = AlgHom.id _ _ := by
  refine TameTaylorWilesSystems.TameRingComponents.mvPowerSeries_algHom_ext_completeLocal inferInstance (MatrixPowerSeriesRing E n) (f := (ps (E := E) (n := n)).comp ix) (f' := AlgHom.id _ _)
    fun i => ?_
  show ps (ix (X i)) = X i
  rw [ix_apply_X, ps_X]; rfl

theorem retraction_inclusion_apply (x : (MatrixPowerSeriesRing E n).R) : ps (ix x) = x := DFunLike.congr_fun retraction_comp_inclusion x

theorem qm_ps_qm_ix_cancel (N : ℕ) (x : Q (MatrixPowerSeriesRing E n) N) : qm ps N (qm ix N x) = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientMap_mk₂, quotientMap_mk₂, retraction_inclusion_apply]

def yv : Matrix (Fin n) (Fin n) (S E n).R := Matrix.of fun i j => X (Sum.inr (i, j))

theorem yv_mem_maximalIdeal (i j : Fin n) : yv (E := E) i j ∈ maximalIdeal (S E n).R := TameTaylorWilesSystems.TameRingComponents.X_max _ _

theorem c_unit : IsUnit (1 + yv (E := E) (n := n)) := by
  rw [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det]
  have : (residue (S E n).R).mapMatrix (1 + yv) = 1 := Matrix.ext fun i j => by
    simp [(residue_eq_zero_iff _).2 (yv_mem_maximalIdeal i j), Matrix.one_apply, apply_ite (residue (S E n).R)]
  rw [this, det_one]; exact one_ne_zero

def cS : GL (Fin n) (S E n).R := (c_unit (E := E) (n := n)).unit

def cq (N : ℕ) : GL (Fin n) (Q (S E n) N) :=
  Matrix.GeneralLinearGroup.map (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (S E n).R ^ (N + 1))).toRingHom cS

def s0 (N : ℕ) : Q (S E n) N →ₐ[ℤ_[l]] Q (S E n) 0 :=
  Ideal.Quotient.factorₐ ℤ_[l] (Ideal.pow_le_pow_right (by omega : 0 + 1 ≤ N + 1))

theorem specialise_map_quotient_matrix (N : ℕ) : Matrix.GeneralLinearGroup.map (s0 (E := E) (n := n) N).toRingHom (cq N) = 1 :=
  Units.ext (Matrix.ext fun i j => by
    change Ideal.Quotient.mk _ ((1 + yv) i j) = (1 : Matrix (Fin n) (Fin n) (Q (S E n) 0)) i j
    have : Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (0 + 1)) (yv i j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (by rw [zero_add, pow_one]; exact yv_mem_maximalIdeal i j)
    rw [Matrix.add_apply, map_add, this, add_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp)

theorem specialise_comp_quotient_map (N : ℕ) : (s0 (E := E) (n := n) N).comp (qm ix N) = (qm ix 0).comp (p0 N) :=
  Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ => rfl)

theorem qm_p0_at_zero : qm (E := E) (ix (n := n)) 0 = (qm ix 0).comp (p0 0) := by
  rw [p0_zero]; rfl
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
variable {X0 : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ} {h : ℕ} {ρ0 : Γ l → GL (Fin n) (PadicHodge.OE E)}
  {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}

theorem pushforward_algHom_id {A : Type} [CommRing A] [Algebra ℤ_[l] A] (ρ : Γ l → GL (Fin n) A) :
    BreuilKisin.psh (AlgHom.id ℤ_[l] A).toRingHom ρ = ρ := funext fun _ => Units.ext (Matrix.ext fun _ _ => rfl)

theorem pushforward_algHom_comp {A B C : Type} [CommRing A] [Algebra ℤ_[l] A] [CommRing B] [Algebra ℤ_[l] B] [CommRing C]
    [Algebra ℤ_[l] C] (f : A →ₐ[ℤ_[l]] B) (g : B →ₐ[ℤ_[l]] C) (ρ : Γ l → GL (Fin n) A) :
    BreuilKisin.psh (g.comp f).toRingHom ρ = BreuilKisin.psh g.toRingHom (BreuilKisin.psh f.toRingHom ρ) := rfl

theorem fam_p0r (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) (N : ℕ) :
    BreuilKisin.psh (p0 N).toRingHom (fam hh F0 N).1.1 = (fam hh F0 0).1.1 := by
  induction N with
  | zero => rw [p0_zero, pushforward_algHom_id]
  | succ N ih => rw [← p0_succ, pushforward_algHom_comp, (fam_succ hh F0 N).1, ih]

theorem fam_hom (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) (N : ℕ) :
    BreuilKisin.Hom ⊤ (fam hh F0 N).1.1 ∧ BreuilKisin.IsPadicContinuousAtOne ⊤ (fam hh F0 N).1.1 :=
  have := ((fLex l n h _ (Xq X0 N) μ (finQ _ N) hh F0.le).2.1 _ _ (fam hh F0 N).2)
  ⟨this.1, this.2.1⟩

def truncatedLiftFamily (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) (N : ℕ) (γ : Γ l) :
    GL (Fin n) (Q (S E n) N) :=
  cq N * Matrix.GeneralLinearGroup.map (qm ix N).toRingHom ((fam hh F0 N).1.1 γ) * (cq N)⁻¹

def truncatedLocalLiftFamily (j : Qb →+* Ql l) (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) (N : ℕ) :
    Rep n (Q (S E n) N) := fun g => truncatedLiftFamily hh F0 N (Function.invFun (res j) g)

omit [FiniteDimensional ℚ_[l] E] in
theorem integers_mono₃ {E0 : LocalLiftingRing.Cf l} (hle : E0 ≤ E) : LocalLiftingRing.OE E0 ≤ LocalLiftingRing.OE E := fun _ hx =>
  LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hle (LocalLiftingRing.mem_coefficientRing_iff.1 hx).1, (LocalLiftingRing.mem_coefficientRing_iff.1 hx).2⟩

@[reducible] def subringPowerSeriesAlgebra {E0 : LocalLiftingRing.Cf l} (hle : E0 ≤ E) : Algebra (LocalLiftingRing.OE E0) (S E n).R :=
  ((algebraMap (LocalLiftingRing.OE E) (S E n).R).comp (Subring.inclusion (integers_mono₃ hle))).toAlgebra

theorem mem_of_s0 (N : ℕ) (x : Q (S E n) N) (hx : s0 N x = 0) :
    x ∈ (maximalIdeal (S E n).R).map (Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (N + 1))) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine Ideal.mem_map_of_mem _ ?_
  have : Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (0 + 1)) x = 0 := hx
  simpa using Ideal.Quotient.eq_zero_iff_mem.1 this

theorem invFun_mul {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql l} (hj : Ind j P) {a b : G}
    (ha : a ∈ loc k P) (hb : b ∈ loc k P) :
    Function.invFun (res j) (a * b) = Function.invFun (res j) a * Function.invFun (res j) b := by
  have rg : ∀ x ∈ loc k P, res j (Function.invFun (res j) x) = x := fun x hx =>
    Function.invFun_eq (by
      have : x ∈ (res j).range := by rw [(trans l).range P j hj]; exact hx.1
      exact this)
  refine ((trans l).inj j).1 ?_
  rw [map_mul, rg _ ha, rg _ hb, rg _ (mul_mem ha hb)]

theorem invFun_res {j : Qb →+* Ql l} (γ : Γ l) : Function.invFun (res j) (res j γ) = γ :=
  Function.leftInverse_invFun ((trans l).inj j).1 γ
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
variable {X0 : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ} {h : ℕ} {ρ0 : Γ l → GL (Fin n) (PadicHodge.OE E)}
  {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}

theorem truncatedLiftFamily_hom (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) (N : ℕ) (a b : Γ l) :
    truncatedLiftFamily hh F0 N (a * b) = truncatedLiftFamily hh F0 N a * truncatedLiftFamily hh F0 N b := by
  simp only [truncatedLiftFamily, (fam_hom hh F0 N).1 a trivial b trivial, map_mul]
  group

theorem rhoN_continuous (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) (N : ℕ) :
    ∃ U : Subgroup (Γ l), IsOpen (U : Set (Γ l)) ∧ ∀ γ ∈ U, truncatedLiftFamily hh F0 N γ = 1 := by
  obtain ⟨U, hU, e⟩ := (fam_hom hh F0 N).2 (N + 1)
  have p0 : ((l : Q (MatrixPowerSeriesRing E n) N)) ^ (N + 1) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal (MatrixPowerSeriesRing E n).R ^ (N + 1))), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.pow_mem_pow ?_ _
    have := (MatrixPowerSeriesRing E n).lam (l : LocalLiftingRing.OE E) (by simpa using LocalLiftingRing.norm_l (l := l))
    simpa using this
  refine ⟨U, hU, fun γ hγ => ?_⟩
  have : (fam hh F0 N).1.1 γ = 1 := Units.ext (Matrix.ext fun i j => by
    obtain ⟨c, hc⟩ := e γ hγ trivial i j
    rw [p0, zero_mul, Matrix.sub_apply, sub_eq_zero] at hc
    exact hc)
  simp [truncatedLiftFamily, this]

theorem sig_lift {E0 : LocalLiftingRing.Cf l} (hle : E0 ≤ E) {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql l}
    (fk : FiniteDimensional ℚ k) (hj : Ind j P) {ρb : Rep n (kl l)}
    {σ0 : Rep n (Ol l)} (hσ0 : σ0 ∈ LocalLiftingRing.Lifts (loc k P) ρb) (e0 : ∀ γ, toL ρ0 γ = localPullbackRep j σ0 γ)
    (hρb : ∀ g ∈ loc k P, ∀ a b, ∃ o : LocalLiftingRing.OE E0, LocalLiftingRing.rs E0 o = (ρb g).val a b)
    (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) (N : ℕ) :
    letI := subringPowerSeriesAlgebra (n := n) hle
    LocalLiftingRing.IsLift E0 (loc k P) ρb ((maximalIdeal (S E n).R).map
      (Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (N + 1)))) (truncatedLocalLiftFamily j hh F0 N) := by
  letI := subringPowerSeriesAlgebra (n := n) hle
  have rg : ∀ x ∈ loc k P, res j (Function.invFun (res j) x) = x := fun x hx =>
    Function.invFun_eq (by
      have : x ∈ (res j).range := by rw [(trans l).range P j hj]; exact hx.1
      exact this)
  refine ⟨fun a ha b hb => ?_, fun M => ?_, fun g hg a b => ?_⟩
  · simp only [truncatedLocalLiftFamily, invFun_mul hj ha hb, truncatedLiftFamily_hom]
  · obtain ⟨U, hU, e⟩ := rhoN_continuous hh F0 N
    obtain ⟨k', -, fk', hk'⟩ := ((trans l).op P j k hj fk).2.2 U hU
    refine ⟨Gal k', (IntermediateField.fixingSubgroup_isOpen k').mem_nhds (one_mem _), fun g hg hH i i' => ?_⟩
    have : Function.invFun (res j) g ∈ U := hk' (show res j _ ∈ loc k' P by
      rw [rg g hH]; exact ⟨hH.1, hg⟩)
    simp [truncatedLocalLiftFamily, e _ this]
  · obtain ⟨o, ho⟩ := hρb g hg a b
    refine ⟨o, mem_of_s0 N _ ?_, ho⟩
    set γ := Function.invFun (res j) g
    have hγ : res j γ = g := rg g hg
    have e1 : Matrix.GeneralLinearGroup.map (s0 N).toRingHom (truncatedLocalLiftFamily j hh F0 N g) =
        Matrix.GeneralLinearGroup.map (qm ix 0).toRingHom (BreuilKisin.psh (g0 (E := E) (n := n)).toRingHom ρ0 γ) := by
      simp only [truncatedLocalLiftFamily, truncatedLiftFamily, map_mul, map_inv, specialise_map_quotient_matrix, one_mul, inv_one, mul_one]
      have := congrFun (fam_p0r hh F0 N) γ
      rw [show (fam hh F0 0).1.1 = BreuilKisin.psh (g0 (E := E) (n := n)).toRingHom ρ0 from rfl] at this
      rw [← this]
      exact Units.ext (Matrix.ext fun _ _ => DFunLike.congr_fun (specialise_comp_quotient_map N) _)
    have e2 := congrArg (fun M : GL (Fin n) (Q (S E n) 0) => M.val a b) e1
    rw [map_sub]
    change (s0 N) ((truncatedLocalLiftFamily j hh F0 N g).val a b) - _ = 0
    rw [show (s0 N) ((truncatedLocalLiftFamily j hh F0 N g).val a b) = _ from e2]
    change Ideal.Quotient.mk _ (ix (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) ((ρ0 γ).val a b))) -
      Ideal.Quotient.mk _ (algebraMap (LocalLiftingRing.OE E) (S E n).R (Subring.inclusion (integers_mono₃ hle) o)) = 0
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, zero_add, pow_one]
    change ix (algebraMap (LocalLiftingRing.OE E) (MatrixPowerSeriesRing E n).R (BreuilKisin.PointClosedness.eO E ((ρ0 γ).val a b))) - _ ∈ _
    rw [AlgHom.commutes, ← map_sub]
    refine (S E n).lam _ ?_
    have h1 := entry_eq_of_eq_pullback e0 γ a b
    rw [hγ] at h1
    have h2 : residue (Ol l) (Subring.inclusion (show LocalLiftingRing.OE E0 ≤ (Ol l).toSubring from inf_le_right) o) =
        residue (Ol l) ((σ0 g).val a b) := by
      exact ho.trans (congrArg (fun M : GL (Fin n) (kl l) => M.val a b) (hσ0.2 g hg)).symm
    have h3 := norm_red h2
    change ‖((ρ0 γ).val a b : Qp l) - (o : Ql l)‖ < 1
    rw [h1]
    have := LocalLiftingRing.norm_add_lt_of_lt_of_lt₂ (c := 1) (x := ((σ0 g).val a b : Ql l) - (o : Ql l)) (y := 0) (by
      rw [← norm_neg, neg_sub]; exact h3) (by simp)
    simpa using this
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
variable {X0 : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ} {h : ℕ} {ρ0 : Γ l → GL (Fin n) (PadicHodge.OE E)}
  {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}

theorem factor_comp_quotientMap (N : ℕ) : (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (N + 1)))).comp
    (qm (E := E) (ix (n := n)) (N + 1)).toRingHom = (qm ix N).toRingHom.comp (pi N).toRingHom :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

theorem factor_map_quotient_matrix (N : ℕ) : Matrix.GeneralLinearGroup.map
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (N + 1)))) (cq (E := E) (n := n) (N + 1)) =
    cq N := Units.ext (Matrix.ext fun _ _ => rfl)

theorem sig_succ {j : Qb →+* Ql l} (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) (N : ℕ) (g : G) :
    LocalLiftingRing.push (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (N + 1)))) (truncatedLocalLiftFamily j hh F0 (N + 1)) g =
      truncatedLocalLiftFamily j hh F0 N g := by
  simp only [LocalLiftingRing.push, truncatedLocalLiftFamily, truncatedLiftFamily, map_mul, map_inv, factor_map_quotient_matrix]
  congr 2
  have := congrFun (fam_succ hh F0 N).1 (Function.invFun (res j) g)
  rw [← this]
  exact Units.ext (Matrix.ext fun _ _ => RingHom.congr_fun (factor_comp_quotientMap N) _)

theorem ex_f {E0 : LocalLiftingRing.Cf l} (hle : E0 ≤ E) {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql l}
    (a : LocalLiftingRing.At l k P) (hj : Ind j P) {ρb : Rep n (kl l)} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E0} {ρ : Rep n R.R}
    (fd0 : FiniteDimensional ℚ_[l] E0) (u : LocalLiftingRing.IsUniv E0 (loc k P) ρb R ρ)
    {σ0 : Rep n (Ol l)} (hσ0 : σ0 ∈ LocalLiftingRing.Lifts (loc k P) ρb) (e0 : ∀ γ, toL ρ0 γ = localPullbackRep j σ0 γ)
    (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) :
    letI := subringPowerSeriesAlgebra (n := n) hle
    ∃ f : R.R →ₐ[LocalLiftingRing.OE E0] (S E n).R, (∀ r ∈ maximalIdeal R.R, f r ∈ maximalIdeal (S E n).R) ∧
      ∀ N, ∀ g ∈ loc k P, LocalLiftingRing.push ((Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (N + 1))).comp
        (f : R.R →+* (S E n).R)) ρ g = truncatedLocalLiftFamily j hh F0 N g := by
  letI := subringPowerSeriesAlgebra (n := n) hle
  have hρb : ∀ g ∈ loc k P, ∀ a b, ∃ o : LocalLiftingRing.OE E0, LocalLiftingRing.rs E0 o = (ρb g).val a b := fun g hg a b => by
    obtain ⟨o, -, ho⟩ := u.1.red g hg a b
    exact ⟨o, ho⟩
  exact glue l n E0 (loc k P) ρb R ρ (S E n).R (maximalIdeal (S E n).R) (truncatedLocalLiftFamily j hh F0) fd0
    (LocalLiftingRing.goodLoc l k P Fact.out a.1 a.2.1).1 u (S E n).complete
    (fun o ho => (S E n).lam _ (by simpa using ho))
    (fun N => sig_lift hle a.1 hj hσ0 e0 hρb hh F0 N)
    (fun N g _ => sig_succ hh F0 N g)
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
variable {X0 : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ} {h : ℕ} {ρ0 : Γ l → GL (Fin n) (PadicHodge.OE E)}
  {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}
variable {R : Type} [CommRing R]

def rx (j : Qb →+* Ql l) (f : R →+* (S E n).R) (ρ : Rep n R) (γ : Γ l) : GL (Fin n) (MatrixPowerSeriesRing E n).R :=
  Matrix.GeneralLinearGroup.map (ps (E := E) (n := n)).toRingHom
    (cS⁻¹ * Matrix.GeneralLinearGroup.map f (ρ (res j γ)) * cS)

variable {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql l} {f : R →+* (S E n).R} {ρ : Rep n R}

theorem rx_L1_of_isFontaineLaffaille (hd : Dec P ≤ Gal k) (hj : Ind j P) (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0)
    (hf : ∀ N, ∀ g ∈ loc k P, LocalLiftingRing.push ((Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (N + 1))).comp f) ρ g =
      truncatedLocalLiftFamily j hh F0 N g) (N : ℕ) (γ : Γ l) :
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (N + 1)))
      (cS⁻¹ * Matrix.GeneralLinearGroup.map f (ρ (res j γ)) * cS) =
      Matrix.GeneralLinearGroup.map (qm ix N).toRingHom ((fam hh F0 N).1.1 γ) := by
  have hg := hf N (res j γ) (mem_loc hd hj γ)
  simp only [LocalLiftingRing.push, truncatedLocalLiftFamily, invFun_res] at hg
  have e : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (N + 1)))
      (Matrix.GeneralLinearGroup.map f (ρ (res j γ))) = truncatedLiftFamily hh F0 N γ := by
    rw [← hg]; exact Units.ext (Matrix.ext fun _ _ => rfl)
  rw [map_mul, map_mul, map_inv, e, truncatedLiftFamily]
  change (cq N)⁻¹ * (cq N * _ * (cq N)⁻¹) * cq N = _
  group

theorem rx_family_of_isFontaineLaffaille (hd : Dec P ≤ Gal k) (hj : Ind j P) (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0)
    (hf : ∀ N, ∀ g ∈ loc k P, LocalLiftingRing.push ((Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (N + 1))).comp f) ρ g =
      truncatedLocalLiftFamily j hh F0 N g) (N : ℕ) (γ : Γ l) :
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (MatrixPowerSeriesRing E n).R ^ (N + 1))).toRingHom
      (rx j f ρ γ) = (fam hh F0 N).1.1 γ := by
  have := congrArg (Matrix.GeneralLinearGroup.map (qm ps N).toRingHom) (rx_L1_of_isFontaineLaffaille hd hj hh F0 hf N γ)
  refine Eq.trans ?_ (this.trans (Units.ext (Matrix.ext fun _ _ => qm_ps_qm_ix_cancel N _)))
  exact Units.ext (Matrix.ext fun _ _ => rfl)

theorem rx_spec_of_isFontaineLaffaille (hd : Dec P ≤ Gal k) (hj : Ind j P) (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0)
    (hf : ∀ N, ∀ g ∈ loc k P, LocalLiftingRing.push ((Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (N + 1))).comp f) ρ g =
      truncatedLocalLiftFamily j hh F0 N g) (γ : Γ l) :
    Matrix.GeneralLinearGroup.map f (ρ (res j γ)) =
      cS * Matrix.GeneralLinearGroup.map (ix (E := E) (n := n)).toRingHom (rx j f ρ γ) * cS⁻¹ := by
  set u := cS⁻¹ * Matrix.GeneralLinearGroup.map f (ρ (res j γ)) * cS with hu
  have key : u = Matrix.GeneralLinearGroup.map (ix (E := E) (n := n)).toRingHom (rx j f ρ γ) := by
    have := (S E n).complete
    refine Units.ext (Matrix.ext fun a b => LocalLiftingRing.haus_eq (I := maximalIdeal (S E n).R) fun N => ?_)
    rcases N with _ | N
    · simp
    · refine Ideal.Quotient.eq.1 ?_
      have e1 := congrArg (fun M : GL (Fin n) (Q (S E n) N) => M.val a b) (rx_L1_of_isFontaineLaffaille hd hj hh F0 hf N γ)
      have e2 := congrArg (fun M : GL (Fin n) (Q (MatrixPowerSeriesRing E n) N) => M.val a b) (rx_family_of_isFontaineLaffaille hd hj hh F0 hf N γ)
      change Ideal.Quotient.mk _ (u.val a b) = Ideal.Quotient.mk _ (ix (ps (u.val a b)))
      rw [show Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (N + 1)) (ix (ps (u.val a b))) =
        qm ix N (Ideal.Quotient.mk _ (ps (u.val a b))) from rfl]
      refine e1.trans ?_
      change _ = qm ix N ((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mkₐ ℤ_[l]
        (maximalIdeal (MatrixPowerSeriesRing E n).R ^ (N + 1))).toRingHom (rx j f ρ γ)).val a b)
      rw [rx_family_of_isFontaineLaffaille hd hj hh F0 hf N γ]; rfl
  rw [← key, hu]; group
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
variable {X0 : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ} {h : ℕ} {ρ0 : Γ l → GL (Fin n) (PadicHodge.OE E)}
  {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}

theorem matrix_map_map_algHom_comp {A B C : Type} [CommRing A] [Algebra ℤ_[l] A] [CommRing B] [Algebra ℤ_[l] B] [CommRing C]
    [Algebra ℤ_[l] C] (f : A →ₐ[ℤ_[l]] B) (g : B →ₐ[ℤ_[l]] C) (M : Matrix (Fin n) (Fin n) (AinfWithCoefficients l A)) :
    (M.map (mx f).R).map (mx g).R = M.map (mx (g.comp f)).R := Matrix.ext fun _ _ => mx_R_mx_R_eq_comp _ _ _

variable {E'' : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E'']

theorem spec_app (le : E ≤ E'') (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0)
    (wx : (MatrixPowerSeriesRing E n).R →ₐ[ℤ_[l]] PadicHodge.OE E'') (hw : ∀ a, wx (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) a) = inc le a)
    (hm : ∀ s ∈ maximalIdeal (MatrixPowerSeriesRing E n).R, wx s ∈ maximalIdeal (PadicHodge.OE E''))
    (rx : Γ l → GL (Fin n) (MatrixPowerSeriesRing E n).R)
    (hrx : ∀ N γ, Matrix.GeneralLinearGroup.map
      (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (MatrixPowerSeriesRing E n).R ^ (N + 1))).toRingHom (rx γ) = (fam hh F0 N).1.1 γ)
    {ρs : Γ l → GL (Fin n) (PadicHodge.OE E'')} {Ys : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E''))}
    (Fs : IsFontaineLaffaille (p := l) h (Matrix.GeneralLinearGroup.map wx.toRingHom (UniversalMatrixDeformation X0)) μ ρs Ys)
    (ys : Ys.map (mx (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E'')))).R =
      Y0.map (mx ((Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E''))).comp (inc le))).R) :
    ∃ e : GL (Fin n) (PadicHodge.OE E''), (∀ i j, (e.val - 1) i j ∈ maximalIdeal (PadicHodge.OE E'')) ∧
      ∀ γ, BreuilKisin.psh wx.toRingHom rx γ = e * ρs γ * e⁻¹ := by
  obtain ⟨r, r1, hr⟩ := norm_le_unif (E := E'')
  have r0 : 0 ≤ r := (norm_nonneg _).trans (hr 0 (by simp))
  let K : ℕ → Ideal (PadicHodge.OE E'') := fun N =>
    { carrier := {o | ‖(o : Qp l)‖ ≤ r ^ N}
      add_mem' := fun {a b} ha hb => by
        change ‖((a + b : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ N
        rw [Subalgebra.coe_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      zero_mem' := by change ‖((0 : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ N; simp [pow_nonneg r0]
      smul_mem' := fun c o ho => by
        change ‖((c * o : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ N
        rw [Subalgebra.coe_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) c.2.2).trans ho }
  have hK : ∀ N, maximalIdeal (MatrixPowerSeriesRing E n).R ^ N ≤ (K N).comap wx := fun N => by
    induction N with
    | zero => intro s _; change ‖((wx s : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ 0; rw [pow_zero]; exact (wx s).2.2
    | succ N ih =>
      rw [pow_succ]
      refine Ideal.mul_le.2 fun a ha b hb => ?_
      change ‖((wx (a * b) : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ (N + 1)
      rw [map_mul, Subalgebra.coe_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih ha) (hr _ (mem_maximalIdeal_iff_norm_lt_one₂.1 (hm b hb))) (norm_nonneg _) (pow_nonneg r0 N)
  let J : ℕ → Ideal (PadicHodge.OE E'') := fun N => Ideal.map wx (maximalIdeal (MatrixPowerSeriesRing E n).R ^ (N + 1))
  have hJ : ∀ N, ∀ a ∈ J N, ‖(a : Qp l)‖ ≤ r ^ N := fun N a ha =>
    ((Ideal.map_le_iff_le_comap.2 (hK (N + 1))) ha).trans (pow_le_pow_of_le_one r0 r1.le (by omega))
  have Jm : ∀ N, J N ≤ maximalIdeal (PadicHodge.OE E'') := fun N =>
    Ideal.map_le_iff_le_comap.2 fun s hs => hm s (Ideal.pow_le_self (by omega) hs)
  refine (spec hh Fs (BreuilKisin.psh wx.toRingHom rx) J r0 r1 hJ Jm fun N => ?_).imp
    fun e ⟨h1, h2⟩ => ⟨fun i j => mem_maximalIdeal_iff_norm_lt_one₂.2 (h1 i j), h2⟩
  let wN : Q (MatrixPowerSeriesRing E n) N →ₐ[ℤ_[l]] PadicHodge.OE E'' ⧸ J N := Ideal.quotientMapₐ (J N) wx Ideal.le_comap_map
  have F := AinfFrobeniusEquations.IsFontaineLaffaille.map wN (fam hh F0 N).2
  refine ⟨(fam hh F0 N).1.2.map (mx wN).R, ?_, ?_⟩
  · have eX : Matrix.GeneralLinearGroup.map wN.toRingHom (Xq X0 N) =
        Matrix.GeneralLinearGroup.map (Ideal.Quotient.mkₐ ℤ_[l] (J N)).toRingHom
          (Matrix.GeneralLinearGroup.map wx.toRingHom (UniversalMatrixDeformation X0)) := Units.ext (Matrix.ext fun _ _ => rfl)
    have eρ : BreuilKisin.psh wN.toRingHom (fam hh F0 N).1.1 =
        BreuilKisin.psh (Ideal.Quotient.mkₐ ℤ_[l] (J N)).toRingHom (BreuilKisin.psh wx.toRingHom rx) := funext fun γ => by
      have e := congrArg (Matrix.GeneralLinearGroup.map wN.toRingHom) (hrx N γ)
      exact e.symm.trans (Units.ext (Matrix.ext fun _ _ => rfl))
    rw [eX, eρ] at F; exact F
  · let w0 : Q (MatrixPowerSeriesRing E n) 0 →ₐ[ℤ_[l]] PadicHodge.OE E'' ⧸ maximalIdeal (PadicHodge.OE E'') :=
      Ideal.quotientMapₐ _ wx fun s hs => hm s (by simpa using hs)
    have ea : (Ideal.Quotient.factorₐ ℤ_[l] (Jm N)).comp wN = w0.comp (p0 N) :=
      Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ => rfl)
    have eb : w0.comp g0 = (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E''))).comp (inc le) :=
      AlgHom.ext fun a => by
        change Ideal.Quotient.mk _ (wx (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) a)) = _
        rw [hw]; rfl
    rw [matrix_map_map_algHom_comp, ea, ← matrix_map_map_algHom_comp, fam_p0, ys,
      show (fam hh F0 0).1.2 = Y0.map (mx (g0 (E := E) (n := n))).R from rfl, matrix_map_map_algHom_comp, eb]
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
variable {X0 : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ} {h : ℕ} {ρ0 : Γ l → GL (Fin n) (PadicHodge.OE E)}
  {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}
variable {E'' : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E'']

def restrictPointAlgHom (w : (S E n).R →+* PadicHodge.OE E'') (hw : ∀ o : LocalLiftingRing.OE E, ((w (algebraMap _ _ o) : PadicHodge.OE E'') : Ql l) = o) :
    (MatrixPowerSeriesRing E n).R →ₐ[ℤ_[l]] PadicHodge.OE E'' :=
  { w.comp (ix (E := E) (n := n)).toRingHom with
    commutes' := fun a => Subtype.ext (by
      change ((w (ix (algebraMap (LocalLiftingRing.OE E) (MatrixPowerSeriesRing E n).R (BreuilKisin.PointClosedness.eO E (algebraMap ℤ_[l] (PadicHodge.OE E) a)))) :
        PadicHodge.OE E'') : Ql l) = _
      rw [AlgHom.commutes, hw]; rfl) }

theorem restrictPointAlgHom_apply (w : (S E n).R →+* PadicHodge.OE E'') (hw) (s : (MatrixPowerSeriesRing E n).R) : restrictPointAlgHom w hw s = w (ix s) := rfl

theorem restrictPointAlgHom_oR (le : E ≤ E'') (w : (S E n).R →+* PadicHodge.OE E'') (hw) (a : PadicHodge.OE E) :
    restrictPointAlgHom w hw (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) a) = inc le a := Subtype.ext (by
  change ((w (ix (algebraMap (LocalLiftingRing.OE E) (MatrixPowerSeriesRing E n).R (BreuilKisin.PointClosedness.eO E a))) : PadicHodge.OE E'') : Ql l) = _
  rw [AlgHom.commutes, hw]; rfl)

theorem restrictPointAlgHom_max (w : (S E n).R →+* PadicHodge.OE E'') (hw) (hm : ∀ s ∈ maximalIdeal (S E n).R, w s ∈ maximalIdeal (PadicHodge.OE E''))
    (s : (MatrixPowerSeriesRing E n).R) (hs : s ∈ maximalIdeal (MatrixPowerSeriesRing E n).R) : restrictPointAlgHom w hw s ∈ maximalIdeal (PadicHodge.OE E'') :=
  hm _ (LocalLiftingRing.A.map_max ix hs)

theorem X_red (le : E ≤ E'') (wx : (MatrixPowerSeriesRing E n).R →ₐ[ℤ_[l]] PadicHodge.OE E'') (hw : ∀ a, wx (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) a) = inc le a)
    (hm : ∀ s ∈ maximalIdeal (MatrixPowerSeriesRing E n).R, wx s ∈ maximalIdeal (PadicHodge.OE E'')) :
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E''))).toRingHom
      (Matrix.GeneralLinearGroup.map (inc le).toRingHom X0) =
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E''))).toRingHom
      (Matrix.GeneralLinearGroup.map wx.toRingHom (UniversalMatrixDeformation X0)) := Units.ext (Matrix.ext fun i j => by
  change Ideal.Quotient.mk _ (inc le (X0.val i j)) = Ideal.Quotient.mk _ (wx ((X0.val.map (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n)) + xv : Matrix (Fin n) (Fin n) (MatrixPowerSeriesRing E n).R) i j))
  rw [Matrix.add_apply, Matrix.map_apply, map_add, hw, map_add,
    Ideal.Quotient.eq_zero_iff_mem.2 (hm _ (xv_mem_maximalIdeal i j)), add_zero])

theorem reference_reduction_lift (le : E ≤ E'') (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0)
    (wx : (MatrixPowerSeriesRing E n).R →ₐ[ℤ_[l]] PadicHodge.OE E'') (hw : ∀ a, wx (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) a) = inc le a)
    (hm : ∀ s ∈ maximalIdeal (MatrixPowerSeriesRing E n).R, wx s ∈ maximalIdeal (PadicHodge.OE E'')) :
    ∃ ρs Ys, IsFontaineLaffaille (p := l) h (Matrix.GeneralLinearGroup.map wx.toRingHom (UniversalMatrixDeformation X0)) μ ρs Ys ∧
      BreuilKisin.psh (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E''))).toRingHom ρs =
        BreuilKisin.psh (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E''))).toRingHom (BreuilKisin.psh (inc le).toRingHom ρ0) ∧
      Ys.map (mx (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E'')))).R =
        (Y0.map (mx (inc le)).R).map (mx (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E'')))).R := by
  have Fr := AinfFrobeniusEquations.IsFontaineLaffaille.map (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E''))) (AinfFrobeniusEquations.IsFontaineLaffaille.map (inc le) F0)
  rw [X_red le wx hw hm] at Fr
  have := finite_integers_quotient (E := E'') (maximalIdeal _)
  obtain ⟨ρs, Ys, Fs, e1, e2⟩ := ((fLex l n h (PadicHodge.OE E'') _ μ ⟨PadicHodge.W.fin_OE E'', locO E''⟩ hh F0.le).2.2 _
    (Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E'')))).2 Ideal.Quotient.mk_surjective
    (Ideal.Quotient.nontrivial_iff.2 (maximalIdeal.isMaximal _).ne_top) _ _ Fr
  exact ⟨ρs, Ys, Fs, e1, e2⟩
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
variable {X0 : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ} {h : ℕ} {ρ0 : Γ l → GL (Fin n) (PadicHodge.OE E)}
  {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}

def ptR {E0 : LocalLiftingRing.Cf l} (hle : E0 ≤ E) {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E0} (fR : R.R →+* (S E n).R)
    (hfO : ∀ o : LocalLiftingRing.OE E0, fR (algebraMap _ R.R o) =
      algebraMap (LocalLiftingRing.OE E) (S E n).R (Subring.inclusion (integers_mono₃ hle) o)) (z : PolarisedDeformation.Pt (S E n)) : PolarisedDeformation.Pt R :=
  { z.toRingHom.comp fR with
    commutes' := fun o => by
      change z (fR (algebraMap _ R.R o)) = _
      rw [hfO, z.commutes]; rfl }

theorem pulledBackPoint_apply {E0 : LocalLiftingRing.Cf l} (hle : E0 ≤ E) {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E0} (fR : R.R →+* (S E n).R) (hfO)
    (z : PolarisedDeformation.Pt (S E n)) (r : R.R) : ptR hle fR hfO z r = z (fR r) := rfl

theorem img_pt (hl : 4 * h + 7 ≤ l) {E0 : LocalLiftingRing.Cf l} (hle : E0 ≤ E) {k : Fld} {P : Ideal Zb}
    {j : Qb →+* Ql l} (a : LocalLiftingRing.At l k P) (hd : Dec P ≤ Gal k) (hj : Ind j P) {ρb : Rep n (kl l)}
    {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E0} {ρ : Rep n R.R} (fd0 : FiniteDimensional ℚ_[l] E0) (u : LocalLiftingRing.IsUniv E0 (loc k P) ρb R ρ)
    (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) (fR : R.R →+* (S E n).R)
    (hfO : ∀ o : LocalLiftingRing.OE E0, fR (algebraMap _ R.R o) =
      algebraMap (LocalLiftingRing.OE E) (S E n).R (Subring.inclusion (integers_mono₃ hle) o))
    (hf : ∀ N, ∀ g ∈ loc k P, LocalLiftingRing.push ((Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (N + 1))).comp fR) ρ g =
      truncatedLocalLiftFamily j hh F0 N g) (z : PolarisedDeformation.Pt (S E n)) :
    ∃ σ, LocalLiftingRing.IsPt (loc k P) ρ (ptR hle fR hfO z : R.R →+* Ql l) σ ∧ Box n h k P σ := by
  obtain ⟨E'', w, le, fd'', hwz⟩ := (psPt l E inferInstance (MatrixPairIndex n)).1 z
  have hw : ∀ o : LocalLiftingRing.OE E, ((w (algebraMap _ _ o) : PadicHodge.OE E'') : Ql l) = o := fun o => by
    rw [hwz]; exact z.commutes o
  have hm : ∀ s ∈ maximalIdeal (S E n).R, w s ∈ maximalIdeal (PadicHodge.OE E'') := fun s hs =>
    mem_maximalIdeal_iff_norm_lt_one₂.2 (by rw [hwz]; exact LocalLiftingRing.pt_lt z hs)
  obtain ⟨ρs, Ys, Fs, -, ys⟩ := reference_reduction_lift le hh F0 (restrictPointAlgHom w hw) (restrictPointAlgHom_oR le w hw) (restrictPointAlgHom_max w hw hm)
  obtain ⟨e, -, he⟩ := spec_app le hh F0 (restrictPointAlgHom w hw) (restrictPointAlgHom_oR le w hw) (restrictPointAlgHom_max w hw hm) (rx j fR ρ)
    (rx_family_of_isFontaineLaffaille hd hj hh F0 hf) Fs (by rw [ys, matrix_map_map_algHom_comp])
  obtain ⟨σ, hσ⟩ := ((LocalLiftingRing.ptInt l E0 R (ptR hle fR hfO z) fd0).2.2 n _ ρb ρ u.1).1
  refine ⟨σ, hσ, ?_⟩
  let W := Matrix.GeneralLinearGroup.map w (cS (E := E) (n := n))
  have hτ : (fun γ => Matrix.GeneralLinearGroup.map (w.comp fR) (ρ (res j γ))) =
      fun γ => (W * e) * ρs γ * (W * e)⁻¹ := funext fun γ => by
    have e1 := congrArg (Matrix.GeneralLinearGroup.map w) (rx_spec_of_isFontaineLaffaille hd hj hh F0 hf γ)
    rw [map_mul, map_mul, map_inv] at e1
    have e2 : Matrix.GeneralLinearGroup.map w
        (Matrix.GeneralLinearGroup.map (ix (E := E) (n := n)).toRingHom (rx j fR ρ γ)) =
        BreuilKisin.psh (restrictPointAlgHom w hw).toRingHom (rx j fR ρ) γ := Units.ext (Matrix.ext fun _ _ => rfl)
    rw [e2, he γ] at e1
    refine (Units.ext (Matrix.ext fun _ _ => rfl) : Matrix.GeneralLinearGroup.map (w.comp fR) (ρ (res j γ)) =
      Matrix.GeneralLinearGroup.map w (Matrix.GeneralLinearGroup.map fR (ρ (res j γ)))).trans ?_
    rw [e1]
    show _ = (Matrix.GeneralLinearGroup.map w (cS (E := E) (n := n)) * e) * ρs γ *
      (Matrix.GeneralLinearGroup.map w (cS (E := E) (n := n)) * e)⁻¹
    group
  have F := AinfFrobeniusEquations.IsFontaineLaffaille.conj Fs (W * e)
  rw [← hτ] at F
  refine (Fr.crystalline_of_isFontaineLaffaille (fontaineLaffailleCrystalline_holds l) hh a hd hj fd'' F fun γ => Units.ext (Matrix.ext fun a b => ?_)).1
  have := congrArg (fun M : GL (Fin n) (Ql l) => M.val a b) (hσ (res j γ) (mem_loc hd hj γ))
  change ((w (fR ((ρ (res j γ)).val a b)) : PadicHodge.OE E'') : Ql l) = _
  rw [hwz]
  exact this
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
variable {X0 : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ} {h : ℕ} {ρ0 : Γ l → GL (Fin n) (PadicHodge.OE E)}
  {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}
variable {E'' : PadicHodge.PadicCoeffField l}

def underlyingPoint (w : (S E n).R →+* PadicHodge.OE E'') (hw : ∀ o : LocalLiftingRing.OE E, ((w (algebraMap _ _ o) : PadicHodge.OE E'') : Ql l) = o) :
    PolarisedDeformation.Pt (MatrixPowerSeriesRing E n) :=
  { (PadicHodge.OE E'').val.toRingHom.comp (w.comp (ix (E := E) (n := n)).toRingHom) with
    commutes' := fun o => by
      change ((w (ix (algebraMap _ _ o)) : PadicHodge.OE E'') : Ql l) = _
      rw [AlgHom.commutes, hw]; rfl }

theorem restrictPointAlgHom_eq (w w' : (S E n).R →+* PadicHodge.OE E'') (hw hw')
    (e : ∀ i, w (X (Sum.inl i)) = w' (X (Sum.inl i))) (s : (MatrixPowerSeriesRing E n).R) : restrictPointAlgHom w hw s = restrictPointAlgHom w' hw' s := by
  have : underlyingPoint w hw = underlyingPoint w' hw' := TameTaylorWilesSystems.TameRingComponents.mvPowerSeries_point_ext inferInstance fun i => by
    change ((w (ix (X i)) : PadicHodge.OE E'') : Ql l) = ((w' (ix (X i)) : PadicHodge.OE E'') : Ql l)
    rw [ix_apply_X, e]
  exact Subtype.ext (DFunLike.congr_fun this s)

theorem one_mod {E1 : PadicHodge.PadicCoeffField l} {M : GL (Fin n) (PadicHodge.OE E1)} :
    (∀ i j, (M.val - 1) i j ∈ maximalIdeal (PadicHodge.OE E1)) ↔
      Matrix.GeneralLinearGroup.map (residue (PadicHodge.OE E1)) M = 1 := by
  constructor
  · intro hM
    refine Units.ext (Matrix.ext fun i j => ?_)
    change residue _ (M.val i j) = (1 : Matrix (Fin n) (Fin n) _) i j
    have := (residue_eq_zero_iff _).2 (hM i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  · intro hM i j
    have := congrArg (fun N : GL (Fin n) (ResidueField (PadicHodge.OE E1)) => N.val i j) hM
    change residue _ (M.val i j) = (1 : Matrix (Fin n) (Fin n) _) i j at this
    rw [← residue_eq_zero_iff, Matrix.sub_apply, map_sub, this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
variable {X0 : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ} {h : ℕ} {ρ0 : Γ l → GL (Fin n) (PadicHodge.OE E)}
  {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}

theorem core (hess : TameTaylorWilesSystems.T.FontaineLaffailleEssentialSurjectivity l) (hl : 4 * h + 7 ≤ l) {k : Fld} {P : Ideal Zb}
    {j : Qb →+* Ql l} (a : LocalLiftingRing.At l k P) (hd : Dec P ≤ Gal k) (hj : Ind j P) {ρb : Rep n (kl l)}
    {R : Type} [CommRing R] {ρ : Rep n R}
    {σ0 : Rep n (Ol l)} (l0 : σ0 ∈ LocalLiftingRing.Lifts (loc k P) ρb) (e0 : ∀ γ, toL ρ0 γ = localPullbackRep j σ0 γ)
    (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0) (fR : R →+* (S E n).R)
    (hf : ∀ N, ∀ g ∈ loc k P, LocalLiftingRing.push ((Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (N + 1))).comp fR) ρ g =
      truncatedLocalLiftFamily j hh F0 N g) {σ : Rep n (Ol l)} (hσL : σ ∈ LocalLiftingRing.Lifts (loc k P) ρb) (hb : Box n h k P σ) :
    ∃ (E'' : PadicHodge.PadicCoeffField l) (_ : FiniteDimensional ℚ_[l] E'') (le1 : E ≤ E'') (ρ'' : Γ l → GL (Fin n) (PadicHodge.OE E''))
      (ax : Fin n × Fin n → PadicHodge.OE E'') (B : GL (Fin n) (PadicHodge.OE E'')),
      (∀ γ, toL ρ'' γ = localPullbackRep j σ γ) ∧ (∀ i, ‖((ax i : PadicHodge.OE E'') : Ql l)‖ < 1) ∧
      (∀ i j, (B.val - 1) i j ∈ maximalIdeal (PadicHodge.OE E'')) ∧
      ∀ (w : (S E n).R →+* PadicHodge.OE E'') (hw : ∀ o : LocalLiftingRing.OE E, ((w (algebraMap _ _ o) : PadicHodge.OE E'') : Ql l) = o),
        (∀ i, w (X (Sum.inl i)) = ax i) → ∀ γ, B * BreuilKisin.psh (restrictPointAlgHom w hw).toRingHom (rx j fR ρ) γ * B⁻¹ = ρ'' γ := by
  obtain ⟨E2, ρ2, X2, μ2, Y2, fd2, e2, F2, -⟩ := Fr.exists_isFontaineLaffaille hess (fontaineLaffailleCrystalline_holds l) hl a hd hj hb
  have wμ := weights_eq_of_congruent_lattices hl F2 F0 (cong hd hj hσL l0 e2 e0)
  obtain ⟨π, hπ⟩ := ex_perm wμ
  have F2p := IsFontaineLaffaille.perm F2 π
  rw [← hπ] at F2p
  let E'' : PadicHodge.PadicCoeffField l := E ⊔ E2
  have fd'' : FiniteDimensional ℚ_[l] E'' := IntermediateField.finiteDimensional_sup _ _
  have le1 : E ≤ E'' := le_sup_left
  have le2 : E2 ≤ E'' := le_sup_right
  have F'' := AinfFrobeniusEquations.IsFontaineLaffaille.map (inc le2) F2p
  set m := Ideal.Quotient.mkₐ ℤ_[l] (maximalIdeal (PadicHodge.OE E''))
  have Fr := AinfFrobeniusEquations.IsFontaineLaffaille.map m (AinfFrobeniusEquations.IsFontaineLaffaille.map (inc le1) F0)
  have r'' : BreuilKisin.psh m.toRingHom (BreuilKisin.psh (inc le2).toRingHom ρ2) =
      BreuilKisin.psh m.toRingHom (BreuilKisin.psh (inc le1).toRingHom ρ0) :=
    funext fun γ => Units.ext (Matrix.ext fun a b => Ideal.Quotient.eq.2 (mem_maximalIdeal_iff_norm_lt_one₂.2 (by
      have := cong hd hj hσL l0 e2 e0 γ a b
      exact this)))
  obtain ⟨X', hX', H⟩ := fix hl (Matrix.GeneralLinearGroup.map (inc le1).toRingHom X0) μ Fr F'' r''
  let ax : Fin n × Fin n → PadicHodge.OE E'' := fun ij => X'.val ij.1 ij.2 - inc le1 (X0.val ij.1 ij.2)
  have hax : ∀ i, ‖((ax i : PadicHodge.OE E'') : Ql l)‖ < 1 := fun ij => mem_maximalIdeal_iff_norm_lt_one₂.1 (hX' ij.1 ij.2)
  obtain ⟨w1, hw1X, hw1O⟩ := (psPt l E inferInstance (MatrixPairIndex n)).2 E'' (Sum.elim ax fun _ => 0) le1 fd'' (by
    rintro (i | i)
    · exact hax i
    · simp)
  have hm1 : ∀ s ∈ maximalIdeal (S E n).R, w1 s ∈ maximalIdeal (PadicHodge.OE E'') := fun s hs => by
    let z1 : PolarisedDeformation.Pt (S E n) := { (PadicHodge.OE E'').val.toRingHom.comp w1 with commutes' := hw1O }
    exact mem_maximalIdeal_iff_norm_lt_one₂.2 (LocalLiftingRing.pt_lt z1 hs)
  have hXw : Matrix.GeneralLinearGroup.map (restrictPointAlgHom w1 hw1O).toRingHom (UniversalMatrixDeformation X0) = X' :=
    Units.ext (Matrix.ext fun i j => by
      change restrictPointAlgHom w1 hw1O ((X0.val.map (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n)) + xv : Matrix (Fin n) (Fin n) (MatrixPowerSeriesRing E n).R) i j) =
        X'.val i j
      rw [Matrix.add_apply, Matrix.map_apply, map_add, restrictPointAlgHom_oR le1 w1 hw1O, restrictPointAlgHom_apply]
      change _ + w1 (ix (X (i, j))) = _
      rw [ix_apply_X, hw1X]
      simp [ax])
  obtain ⟨ρs, Ys, Fs, rs, ys⟩ := reference_reduction_lift le1 hh F0 (restrictPointAlgHom w1 hw1O) (restrictPointAlgHom_oR le1 w1 hw1O) (restrictPointAlgHom_max w1 hw1O hm1)
  obtain ⟨e, he1, he⟩ := spec_app le1 hh F0 (restrictPointAlgHom w1 hw1O) (restrictPointAlgHom_oR le1 w1 hw1O) (restrictPointAlgHom_max w1 hw1O hm1)
    (rx j fR ρ) (rx_family_of_isFontaineLaffaille hd hj hh F0 hf) Fs (by rw [ys, matrix_map_map_algHom_comp])
  rw [hXw] at Fs
  obtain ⟨c, hc1, hc⟩ := H ρs Ys Fs rs ys
  refine ⟨E'', fd'', le1, BreuilKisin.psh (inc le2).toRingHom ρ2, ax, c⁻¹ * e⁻¹, fun γ => ?_, hax, ?_,
    fun w hw hwx γ => ?_⟩
  · rw [← e2 γ]; exact Units.ext (Matrix.ext fun _ _ => rfl)
  · rw [one_mod] at hc1 he1 ⊢
    rw [map_mul, map_inv, map_inv, hc1, he1, inv_one, one_mul]
  · have eq : ∀ s, restrictPointAlgHom w hw s = restrictPointAlgHom w1 hw1O s :=
      restrictPointAlgHom_eq w w1 hw hw1O fun i => by rw [hwx, hw1X]; rfl
    have e3 : BreuilKisin.psh (restrictPointAlgHom w hw).toRingHom (rx j fR ρ) γ = BreuilKisin.psh (restrictPointAlgHom w1 hw1O).toRingHom (rx j fR ρ) γ :=
      Units.ext (Matrix.ext fun _ _ => eq _)
    rw [e3, he γ]
    have : ρs γ = c * (BreuilKisin.psh (inc le2).toRingHom ρ2 γ) * c⁻¹ := by rw [← hc γ]; group
    rw [this]; group
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement MvPowerSeries
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {l : ℕ} [Fact l.Prime]

attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂

variable {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
variable {X0 : GL (Fin n) (PadicHodge.OE E)} {μ : Fin n → ℕ} {h : ℕ} {ρ0 : Γ l → GL (Fin n) (PadicHodge.OE E)}
  {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))}

theorem sub_img (hess : TameTaylorWilesSystems.T.FontaineLaffailleEssentialSurjectivity l) (hl : 4 * h + 7 ≤ l) {E0 : LocalLiftingRing.Cf l} (hle : E0 ≤ E) {k : Fld}
    {P : Ideal Zb} {j : Qb →+* Ql l} (a : LocalLiftingRing.At l k P) (hd : Dec P ≤ Gal k) (hj : Ind j P)
    {ρb : Rep n (kl l)} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E0} {ρ : Rep n R.R} (fd0 : FiniteDimensional ℚ_[l] E0)
    (u : LocalLiftingRing.IsUniv E0 (loc k P) ρb R ρ) {σ0 : Rep n (Ol l)} (l0 : σ0 ∈ LocalLiftingRing.Lifts (loc k P) ρb)
    (e0 : ∀ γ, toL ρ0 γ = localPullbackRep j σ0 γ) (hh : h + 2 ≤ l) (F0 : IsFontaineLaffaille (p := l) h X0 μ ρ0 Y0)
    (fR : R.R →+* (S E n).R)
    (hfO : ∀ o : LocalLiftingRing.OE E0, fR (algebraMap _ R.R o) =
      algebraMap (LocalLiftingRing.OE E) (S E n).R (Subring.inclusion (integers_mono₃ hle) o))
    (hf : ∀ N, ∀ g ∈ loc k P, LocalLiftingRing.push ((Ideal.Quotient.mk (maximalIdeal (S E n).R ^ (N + 1))).comp fR) ρ g =
      truncatedLocalLiftFamily j hh F0 N g) (y : PolarisedDeformation.Pt R) {σ : Rep n (Ol l)} (hσ : LocalLiftingRing.IsPt (loc k P) ρ (y : R.R →+* Ql l) σ)
    (hb : Box n h k P σ) : ∃ z : PolarisedDeformation.Pt (S E n), y = ptR hle fR hfO z := by
  have hσL := ((LocalLiftingRing.ptInt l E0 R y fd0).2.2 n _ ρb ρ u.1).2 σ hσ
  obtain ⟨E'', fd'', le1, ρ'', ax, B, eρ, hax, hB, key⟩ := core hess hl a hd hj l0 e0 hh F0 fR hf hσL hb
  let ay : Fin n × Fin n → PadicHodge.OE E'' := fun ij => (B.val - 1) ij.1 ij.2
  obtain ⟨w2, hw2X, hw2O⟩ := (psPt l E inferInstance (MatrixPairIndex n)).2 E'' (Sum.elim ax ay) le1 fd'' (by
    rintro (i | i)
    · exact hax i
    · exact mem_maximalIdeal_iff_norm_lt_one₂.1 (hB i.1 i.2))
  let z : PolarisedDeformation.Pt (S E n) := { (PadicHodge.OE E'').val.toRingHom.comp w2 with commutes' := hw2O }
  refine ⟨z, pointDeterminedByRep_holds l n E0 (loc k P) ρb R ρ fd0 (LocalLiftingRing.goodLoc l k P Fact.out a.1 a.2.1).1 u _ _ fun g hg => ?_⟩
  obtain ⟨γ, rfl⟩ : ∃ γ, res j γ = g := by
    have : g ∈ (res j).range := by rw [(trans l).range P j hj]; exact hg.1
    exact this
  have W2 : Matrix.GeneralLinearGroup.map w2 (cS (E := E) (n := n)) = B := Units.ext (Matrix.ext fun i i' => by
    change w2 ((1 + yv : Matrix (Fin n) (Fin n) (S E n).R) i i') = B.val i i'
    rw [Matrix.add_apply, map_add]
    change w2 ((1 : Matrix (Fin n) (Fin n) (S E n).R) i i') + w2 (X (Sum.inr (i, i'))) = _
    rw [hw2X]
    change _ + (B.val - 1) i i' = _
    rw [Matrix.sub_apply]
    by_cases hii : i = i'
    · subst hii; simp
    · simp [Matrix.one_apply_ne hii])
  have e1 := congrArg (Matrix.GeneralLinearGroup.map w2) (rx_spec_of_isFontaineLaffaille hd hj hh F0 hf γ)
  rw [map_mul, map_mul, map_inv, W2] at e1
  have e2 : Matrix.GeneralLinearGroup.map w2
      (Matrix.GeneralLinearGroup.map (ix (E := E) (n := n)).toRingHom (rx j fR ρ γ)) =
      BreuilKisin.psh (restrictPointAlgHom w2 hw2O).toRingHom (rx j fR ρ) γ := Units.ext (Matrix.ext fun _ _ => rfl)
  rw [e2, key w2 hw2O (fun i => by rw [hw2X]; rfl) γ] at e1
  refine Units.ext (Matrix.ext fun a b => ?_)
  have h1 := congrArg (fun M : GL (Fin n) (Ql l) => M.val a b) (hσ (res j γ) hg)
  have h2 := congrArg (fun M : GL (Fin n) (PadicHodge.OE E'') => ((M.val a b : PadicHodge.OE E'') : Ql l)) e1
  have h3 := congrArg (fun M : GL (Fin n) (Ql l) => M.val a b) (eρ γ)
  change (LocalLiftingRing.push (y : R.R →+* Ql l) ρ (res j γ)).val a b = ((w2 (fR ((ρ (res j γ)).val a b)) : PadicHodge.OE E'') : Ql l)
  rw [h1]
  change _ = (((Matrix.GeneralLinearGroup.map w2 (Matrix.GeneralLinearGroup.map fR (ρ (res j γ)))).val a b :
    PadicHodge.OE E'') : Ql l)
  rw [h2]
  exact h3.symm
end

theorem fLirr_of (hess : ∀ (p : ℕ) [Fact p.Prime], TameTaylorWilesSystems.T.FontaineLaffailleEssentialSurjectivity p) : TameTaylorWilesSystems.T.FontaineLaffailleIrreducible := by
  intro n h
  refine ⟨4 * h + 7, fun l _ E0 k P ρb R ρ Z hC a hd fd0 u hZ hne => ?_⟩
  have hl : 4 * h + 7 ≤ l := hC.le
  have hh : h + 2 ≤ l := by omega
  obtain ⟨j, hj⟩ := ex_j a
  obtain ⟨y0, σ0, hy0, b0⟩ : ∃ (y0 : PolarisedDeformation.Pt R) (σ0 : Rep n (Ol l)),
      LocalLiftingRing.IsPt (loc k P) ρ (y0 : R.R →+* Ql l) σ0 ∧ Box n h k P σ0 := by
    obtain ⟨y0, hy0⟩ := hne
    rw [hZ] at hy0
    exact ⟨y0, hy0⟩
  refine ⟨?_, weights (hess l) hl a hd fd0 u ⟨y0, σ0, hy0, b0⟩⟩
  have l0 := ((LocalLiftingRing.ptInt l E0 R y0 fd0).2.2 n _ ρb ρ u.1).2 σ0 hy0
  obtain ⟨Eb, ρb0, Xb, μ, Yb, fdb, eb, Fb, -⟩ := Fr.exists_isFontaineLaffaille (hess l) (fontaineLaffailleCrystalline_holds l) hl a hd hj b0
  let E1 : PadicHodge.PadicCoeffField l := E0 ⊔ Eb
  haveI : FiniteDimensional ℚ_[l] E1 := IntermediateField.finiteDimensional_sup _ _
  have hle : E0 ≤ E1 := le_sup_left
  have leb : Eb ≤ E1 := le_sup_right
  have F0 := AinfFrobeniusEquations.IsFontaineLaffaille.map (inc leb) Fb
  have e0 : ∀ γ, toL (BreuilKisin.psh (inc leb).toRingHom ρb0) γ = localPullbackRep j σ0 γ := fun γ => by
    rw [← eb γ]; exact Units.ext (Matrix.ext fun _ _ => rfl)
  obtain ⟨f, -, hf⟩ := ex_f (n := n) hle a hj fd0 u l0 e0 hh F0
  letI := subringPowerSeriesAlgebra (E := E1) (n := n) hle
  have hfO : ∀ o : LocalLiftingRing.OE E0, (f : R.R →+* (S E1 n).R) (algebraMap _ R.R o) =
      algebraMap (LocalLiftingRing.OE E1) (S E1 n).R (Subring.inclusion (integers_mono₃ hle) o) := fun o => f.commutes o
  refine gIrrPull l E0 E1 hle R (S E1 n) (f : R.R →+* (S E1 n).R) Z hfO
    (PolarisedDeformation.ca2.ps_irr inferInstance (MatrixPairIndex n)) (fun z => ?_) (fun y hy => ?_)
  · obtain ⟨σ, hσ, hb⟩ := img_pt hl hle a hd hj fd0 u hh F0 _ hfO hf z
    exact ⟨ptR hle _ hfO z, by rw [hZ]; exact ⟨σ, hσ, hb⟩, fun r => rfl⟩
  · rw [hZ] at hy
    obtain ⟨σ, hσ, hb⟩ := hy
    obtain ⟨z, rfl⟩ := sub_img (hess l) hl hle a hd hj fd0 u l0 e0 hh F0 _ hfO hf y hσ hb
    exact ⟨z, fun r => rfl⟩
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
