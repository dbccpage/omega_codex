import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.StablePoints.LiftOnBranches
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.BlockMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.MapsOfJetRows

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Mq
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical MumfordTateTateForms.LU Lf Tf
open JetModuleSystems.Vl hiding ex
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S (one)
open JetModuleSystems.UltrafilterModuleSystem hiding X sM
open MumfordTateTateForms.LG hiding mon
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S.Kv (le_one)

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {ι κ M : ExponentialSizeIndexSets c.b} {j : ℕ}
section
variable {R R' P : Type} [CommRing R] [CommRing R'] (D : c.NodeFrameData j R) [Fintype P] [DecidableEq P]
def sJ (τ : Matrix P P (Aj Ax n R)) : Matrix ((c.Fx.ι j × P) × c.β.ι j) ((c.Fx.ι j × P) × c.β.ι j) (Aj Ax n R) := fun y x =>
  C (D.e ((c.eF j x.1.1)⁻¹ * c.eF j y.1.1) y.2 x.2) * (if br x.2 then τ else 1) y.1.2 x.1.2
theorem liftMatrix_map (f : R →+* R') : (sJ (P := P) D 1).map (mA f) = sJ (D.map f) 1 := by
  ext1 y x; simp [sJ, NodeFrameData.map, one_apply, apply_ite (mA (Ax := Ax) (n := n) f)]
theorem jetInclusion_mul_piecewiseDiagonal (τ : Matrix P P _) : sJ D 1 * dE br (oneKronecker (c.Fx.ι j) τ) 1 = sJ D τ := by
  ext1 y x; rw [mul_piecewiseBlock_apply]; by_cases h : br x.2 <;> simp [sJ, h, one_apply, sum_prod_type]
theorem isUnit_piecewiseBlock {τ : Matrix P P (Aj Ax n R)} (h : IsUnit τ) : IsUnit (dE (br (c := c) (j := j)) (oneKronecker (c.Fx.ι j) τ) 1) :=
  let ⟨t, e⟩ := h.exists_right_inv
  .of_mul_eq_one (dE br (oneKronecker _ t) 1) (by rw [piecewiseBlock_mul, ← Lf.oneKronecker_mul, e, oneKronecker, one_kronecker_one, mul_one, piecewiseBlock_one])
theorem xI_mul {D' : c.NodeFrameData j R} {B} (h : D.pt = D'.pt) (u : D.U = B * D'.U) (e t) : xI D P e t = oneKronecker P (B.map C) * xI D' P e t := by
  ext1 y x
  rw [Matrix.mul_apply, sum_prod_type, Finset.sum_eq_single y.1 (fun _ _ m => by simp [one_apply_ne m.symm]) (by simp)]
  simp only [xI, h, u, kroneckerMap_apply, one_apply_eq, one_mul, map_apply, mul_ite, mul_zero, ← mul_assoc, ← map_mul]
  split_ifs; exacts [by rw [← Finset.sum_mul, ← map_sum]; rfl, Finset.sum_const_zero.symm]
theorem liftMatrix_intertwine {D' : c.NodeFrameData j R} {B} (h : ∀ γ, D.e γ * B = B * D'.e γ) : sJ (P := Unit) D 1 * oneKronecker _ (B.map C) = oneKronecker _ (B.map C) * sJ D' 1 := by
  ext1 y x
  simpa [sJ, Matrix.mul_apply, sum_prod_type (α₂ := c.β.ι j), one_apply] using congrArg (C (σ := Ax) <| · y.2 x.2) (h ((c.eF j x.1.1)⁻¹ * c.eF j y.1.1))
theorem isUnit_liftMatrix {S κ ε ψ ω} (I : D.IsSplitFramedModule S κ ε ψ ω) : IsUnit (sJ (P := P) D 1) := by
  refine .of_mul_eq_one (fun y x => C (D.e ((c.eF j y.1.1)⁻¹ * c.eF j x.1.1) y.2 x.2) * (1 : Matrix P P _) y.1.2 x.1.2) (Matrix.ext fun y x => ?_)
  have : ∑ z, D.e ((c.eF j z)⁻¹ * c.eF j y.1.1) * D.e ((c.eF j z)⁻¹ * c.eF j x.1.1) = if y.1.1 = x.1.1 then 1 else 0 := by
    simp only [fun h => (I.idm.2 h).1, mul_right_inj, (c.eF j).injective.eq_iff, Finset.sum_ite_irrel, Finset.sum_const_zero, ← I.idm.1]
    exact if_congr .rfl (sum_equiv ((c.eF j).trans (((Equiv.inv _).trans (Equiv.mulRight (c.eF j y.1.1))).trans (c.eF j).symm)) _ _ fun z => by simp) rfl
  have := congrArg (C (σ := Ax) <| · y.2 x.2) this
  simp only [Matrix.sum_apply, Matrix.mul_apply, map_sum, map_mul] at this
  by_cases h : y.1.2 = x.1.2
  · simp only [Matrix.mul_apply, sJ, sum_prod_type, ite_self, one_apply, h, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, this, Prod.ext_iff]
    by_cases e : y.1.1 = x.1.1 <;> simp [e, one_apply, apply_ite (C (σ := Ax) (R := PS n R))]
  · simp [Matrix.mul_apply, sJ, sum_prod_type, one_apply, h, Prod.ext_iff]
end
variable {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {N : c.PartialDegreeName c.V c.σU} {i : ℕ} {D₀ : E.NodeJetData Φ K s.z} {𝒥 : BranchDataOverField r i D₀} {v : Win c.F} {T D}
  {a a₀ q : BoxSides c.b c.V} {p p' : BoxSides c.b Ax} {o o' : BoxSides c.b (Fin n)}
theorem sigmaMatrix_liftMatrix {R : ℕ → Type} [∀ j, CommRing (R j)] (D : ∀ j, c.NodeFrameData j (R j)) (τ j) : sM D p o p' (M := M) τ j = bm _ _ _ fun s => sJ (D j) (τ j s) := rfl
theorem dρ {y x} (e : y.2.2.2 = x.2.2.2 ∧ (br y.2.1 ↔ br x.2.1)) : dB p' o' r.a κ j y = dB p o r.a ι j x ∧ ρB p' o' r N i κ j y = ρB p o r N i ι j x := by
  simp only [dB, ρB, e.1, e.2, and_self]
theorem blockMatrix_ne_zero_imp {R : Type} [CommRing R] {t : (Ax → ℕ) → Matrix (κ.ι j × c.β.ι j) (ι.ι j × c.β.ι j) (Aj Ax n R)} (z : ∀ s y x, ¬(br y.2 ↔ br x.2) → t s y x = 0) (y x)
    (w : bm (p.e j) (p'.e j) (o.e j) t y x ≠ 0) : y.2.2.2 = x.2.2.2 ∧ (br y.2.1 ↔ br x.2.1) :=
  ⟨by_contra fun e => w (if_neg e), by_contra fun e => w (by rw [bm, z _ _ _ e, map_zero]; exact ite_self _)⟩
theorem quasiInvertible_blockMatrix {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {t : ∀ j, (Ax → ℕ) → Matrix (ι.ι j × c.β.ι j) (ι.ι j × c.β.ι j) (Aj Ax n (R j))}
    (h : ∀ᶠ j in c.UU, ∀ s, IsUnit (t j s)) : S.AsymptoticMatrixCondition (ι := ι.mul (BranchTransferAuxiliary p o p')) (κ := ι.mul (BranchTransferAuxiliary p o p')) fun j => bm _ _ _ (t j) :=
  De.qU (h.mono fun j h => by convert isUnit_localBlockMatrix (p := p.e j) (a := p'.e j) (o := o.e j) h)
theorem chp (j) : CharP (v j).k (v j).p.1 := (CharP.charP_iff_prime_eq_zero (v j).p.2).2 ((map_natCast (v j).ρ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (v j).mem))
theorem co_q {L : Lcl (K := K) (v j)} {E : JetsIntegralAt L D₀} (o : IntegralFormWithFrobenius 𝒥 j E) : L.ρ.comp o.κ = ρq v j ∧ L.O.subtype.comp o.κ = ρK K j :=
  ⟨RingHom.ext fun x => (congrArg L.ρ (Subtype.ext (o.up.2.2.1 x))).trans (L.ρ_eq x (o.up.2.2.1 x ▸ (o.κ x).2)), RingHom.ext o.up.2.2.1⟩
theorem ka1 {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} (y : S.X ((ι.mul c.β).mul κ)) : SecondStabilityOnCover S (fun _ => {1}) y :=
  Into.span (le_one y) (.of_forall fun j _ ⟨_, m, e⟩ => Submodule.subset_span (by rw [e, m]; simp))
theorem frame {f} (I : 𝒥.IsTransferOverField N p f) {U : ∀ j, c.NodeFrameData j K × Gd c j K × Matrix (c.β.ι j) (c.β.ι j) (PS n K)} {Dk : ∀ j, c.NodeFrameData j (v j).k}
    (x : c.S.AsymptoticMatrixCondition (xi (fun j => (U j).1) p r.o r.a (c.Fx.mul (one c.b)) a₀)) (z : c.S.AsymptoticMatrixCondition (sM (fun j => (U j).1) p r.o r.a (M := one c.b) 1)) (H : ∀ᶠ j in c.UU, Co (U j).1 (ρK K j) (U j).2.1 ∧
      ∃ (L : Lcl (K := K) (v j)) (E : JetsIntegralAt L D₀) (o : IntegralFormWithFrobenius 𝒥 j E), Dk j = o.D.map L.ρ ∧ (U j).1 = o.D.map L.O.subtype ∧ (U j).2.2 = o.B) (y) :
    c.S.op (xi (fun j => (U j).1) p r.o r.a _ a₀) (f y) = mvB c.S (fun j => (U j).1) p r.o r N i (M := one c.b) 1 (c.S.op (xi (fun j => (U j).1) p r.o r.a _ a₀) y) := by
  let B : Mat (fun _ => K) ((c.Fx.mul (one c.b)).mul (BranchTransferAuxiliary p r.o r.a)) ((c.Fx.mul (one c.b)).mul (BranchTransferAuxiliary p r.o r.a)) := fun j => bm _ _ _ fun _ => oneKronecker _ ((U j).2.2.map C)
  have qB : c.S.AsymptoticMatrixCondition B := quasiInvertible_blockMatrix (H.mono fun j ⟨_, L, E, o, _, _, e⟩ _ => by
    obtain ⟨t, u⟩ := (o.up.2.2.2.1.map (C (σ := Ax)).mapMatrix).exists_right_inv
    exact .of_mul_eq_one (oneKronecker _ t) (by rw [← Lf.oneKronecker_mul, e]; exact (congrArg _ u).trans one_kronecker_one))
  have n₁ : c.S.AreNearMatrices (xi (fun j => (U j).1) p r.o r.a _ a₀) fun j => B j * xi 𝒥.D p r.o r.a _ a₀ j := .of_eq (H.mono fun j ⟨_, L, E, o, _, e, e'⟩ => by
    rw [xi_eq, xi_eq, blockMatrix_mul_eq, e, e']; exact congrArg _ (funext (xI_mul _ o.up.1 o.up.2.2.2.2.2.1 _)))
  have n₂ : c.S.AreNearMatrices (fun j => sM (fun j => (U j).1) p r.o r.a (M := one c.b) 1 j * B j) fun j => B j * sM 𝒥.D p r.o r.a (M := one c.b) 1 j := .of_eq (H.mono fun j ⟨_, L, E, o, _, e, e'⟩ => by
    rw [sigmaMatrix_liftMatrix, sigmaMatrix_liftMatrix, localBlockMatrix_mul, localBlockMatrix_mul, e, e']; exact congrArg _ (funext fun _ => liftMatrix_intertwine (o.D.map L.O.subtype) (D' := 𝒥.D j) (B := o.B) o.up.2.2.2.2.2.2.1))
  have q₁ := ((x.nr n₁).of_mul x.sim).2
  have e₁ : ∀ y, c.S.op (xi (fun j => (U j).1) p r.o r.a _ a₀) y = c.S.op B (c.S.op (xi 𝒥.D p r.o r.a _ a₀) y) := fun y => by
    rw [← (Lf.lw _).op_nr _ _ x n₁, (Lf.lw _).op_mul _ _ qB q₁]
  rw [e₁ (f y), I, mvB, mvB, ← op_sq z qB qB (((z.mul qB).nr n₂).of_mul (.refl _)).2 n₂, ← gr_blk fb fb qB (H.mono fun j ⟨_, L, E, o, _, _, e⟩ y x w =>
    dρ (blockMatrix_ne_zero_imp (fun _ y x b => by simp [e, o.up.2.2.2.2.1 _ _ b]) y x w)), ← e₁]
variable (ς : Sc 𝒥 v T D a a₀ q)
include ς
theorem ds : GridPointsDistinct (fun j => (v j).k) r.a := by
  filter_upwards [ς.ok.1.bd, r.side.2, c.num] with j b e z u x l x' l' w
  have := chp (v := v) j
  have : r.a.e j u ≤ (v j).p.1 := (e u).trans_le ((Nat.div_le_self _ _).trans (z.2.2.1.2.trans b.1.1))
  exact CharP.natCast_injOn_Iio _ (v j).p.1 (l.trans_le this) (l'.trans_le this) w
theorem qx {e} (f : Fil' p o r.a e) (ι) : (NodeModuleSystem v).AsymptoticMatrixCondition (xi ς.Dk p o r.a ι e) := xi_admissible f (ds ς) (commutant_admissible ς.ok.2.2.2.2.2.2.2.2.1).1 ι
theorem fil : Fil' ς.p ς.o r.a a ∧ c.cov.Good a := by
  obtain ⟨-, -, H, e, P, O, -⟩ := ς.ok
  refine ⟨?_, c.good _ ((H.and (c.τ_sc 3 (i := 1) (by omega) 1)).mono fun j h i => ?_)⟩
  · filter_upwards [H, e, P, O, r.side.2] with j H e P O z
    exact ⟨fun i => by rw [(H _).2.1, e, O]; rfl, fun u => by rw [(H _).2.1, e, P, z]; rfl⟩
  · have := (h.1 (.inl i)).2.2.1; have := h.2; simp only at this
    rw [(h.1 _).2.1, ← exponent_add_one_eq_modulus, add_mul]; omega
theorem su (τ) : ∀ᶠ j in c.UU, (∀ t, IsUnit (τ j t)) → IsUnit (sM ς.Dk p o r.a (M := M) τ j) := ς.ok.2.2.2.2.2.2.2.2.2.mono fun j ⟨_, L, _, o, e, _⟩ u => by
  refine sigmaMatrix_liftMatrix ς.Dk τ j ▸ isUnit_localBlockMatrix fun t => ?_
  rw [← jetInclusion_mul_piecewiseDiagonal, e, ← liftMatrix_map]
  exact ((isUnit_liftMatrix _ o.is.1).map (mA L.ρ).mapMatrix).mul (isUnit_piecewiseBlock (u t))
theorem qs : (NodeModuleSystem v).AsymptoticMatrixCondition (sM ς.Dk p o r.a (M := M) 1) := De.qU ((su (p := p) (o := o) (M := M) ς 1).mono fun _ h => by convert h fun _ => isUnit_one)
theorem md {z} (m : (NodeModuleSystem v).Mod a z) (f : Fa (NodeModuleSystem v) (fun j i => aq v j (some i)) (JetModuleFamily _ a) z) : IsStableUnderMatrixSets (NodeModuleSystem v) (DiagonalGenerators _ ς.p r.a ς.o ι) ((NodeModuleSystem v).op (xi ς.Dk ς.p ς.o r.a ι a) z) ∧
    (NodeModuleSystem v).gr (dB ς.p ς.o r.a ι) 1 ((NodeModuleSystem v).op (xi ς.Dk ς.p ς.o r.a ι a) z) = (NodeModuleSystem v).op (xi ς.Dk ς.p ς.o r.a ι a) z := by
  obtain ⟨G, H⟩ := exists_fun_eventually_of_eventually_exists (r := fun j G => Co (ς.Dk j) (ρq v j) G) (ς.ok.2.2.2.2.2.2.2.2.2.mono fun j ⟨_, L, _, o, e, _⟩ => ⟨_, e ▸ (co_q o).1 ▸ co_of o.is.1 L.ρ⟩)
  exact core (fil ς).1 (ds ς) (fil ς).2 H ς.ok.2.2.2.2.2.2.2.2.1 m f
theorem fil₀ (P : Side p 1) : Fil' p r.o r.a a₀ := by
  filter_upwards [ς.ok.2.2.2.1, P, r.side.1, r.side.2] with j e P O z
  exact ⟨fun i => by rw [e, O]; rfl, fun u => by rw [e, P, z]; exact (one_mul _).symm⟩
theorem down (P : Side p 1) {f} (I : 𝒥.IsTransferOverField N p f) {y} (Y : Fam a₀ y) : (NodeModuleSystem v).op (xi ς.Dk p r.o r.a _ a₀) (c.red v (f y)) =
    mvB (NodeModuleSystem v) ς.Dk p r.o r N i (M := one c.b) 1 ((NodeModuleSystem v).op (xi ς.Dk p r.o r.a _ a₀) (c.red v y)) := by
  obtain ⟨U, H⟩ := exists_fun_eventually_of_eventually_exists (P := fun j => c.NodeFrameData j K × Gd c j K × Matrix (c.β.ι j) (c.β.ι j) (PS n K)) (r := fun j U => Co U.1 (ρK K j) U.2.1 ∧
      ∃ (L : Lcl (K := K) (v j)) (E : JetsIntegralAt L D₀) (o : IntegralFormWithFrobenius 𝒥 j E), ς.Dk j = o.D.map L.ρ ∧ U.1 = o.D.map L.O.subtype ∧ U.2.2 = o.B)
    (ς.ok.2.2.2.2.2.2.2.2.2.mono fun j ⟨_, L, E, o, e, _⟩ => ⟨(_, _, _), (co_q o).2 ▸ co_of o.is.1 _, L, E, o, e, rfl, rfl⟩)
  have x := reduction_op_of_related (t := xi (fun j => (U j).1) p r.o r.a (c.Fx.mul (one c.b)) a₀) (H.mono fun j ⟨_, L, E, o, e, e', _⟩ => by
    have := reducesProjectivelyTo_of_local L (xv (p.e j) (r.a.e j) (r.o.e j) (originIndex p r.o j) (xI o.D ((c.Fx.mul (one c.b)).ι j) (a₀.e j)))
    simp only [localColumnMatrix_map, xI_map] at this
    rwa [xi_eq, xi_eq, e, e']) (qx ς (fil₀ ς P) _)
  have z := reduction_op_of_related (t := sM (fun j => (U j).1) p r.o r.a (M := one c.b) 1) (t' := sM ς.Dk p r.o r.a (M := one c.b) 1) (H.mono fun j ⟨_, L, E, o, e, e', _⟩ => by
    have := reducesProjectivelyTo_of_local L (bm (p.e j) (r.a.e j) (r.o.e j) fun _ => sJ (P := Unit) o.D 1)
    simp only [localBlockMatrix_map, liftMatrix_map] at this
    rwa [sigmaMatrix_liftMatrix, sigmaMatrix_liftMatrix, e, e']) (qs ς)
  have w := reduction_op_of_related (ι := c.β) (κ := c.β) (t := fun j => ((U j).1.U * (U j).1.V).map MvPowerSeries.constantCoeff) (H.mono fun j ⟨_, L, E, o, e, e', _⟩ => by
    rw [e, e', NodeFrameData.map, NodeFrameData.map, ← Matrix.map_mul, ← Matrix.map_mul]
    exact reducesProjectivelyTo_of_local L ((o.D.U * o.D.V).map MvPowerSeries.constantCoeff)) ς.ok.2.2.2.2.2.2.2.2.1
  have g := (core (ι := c.Fx.mul (one c.b)) (S := c.S) (fil₀ ς P) (.of_forall fun _ _ _ _ _ _ => Nat.cast_inj.1) Y.1 (H.mono fun _ => And.left) w.1 Y.2.1 (Into.span Y.2.2 ((integralCoordinate_map_eq_and_height c).mono fun j z => by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨some i, congrArg (truncatedMulMatrix _ _ <| oneKronecker _ ·) (z _).1.symm⟩))).2
  rw [mvB, ← x.2, ← x.2, frame I x.1 z.1 (H.mono fun _ H => ⟨H.1, H.2⟩), mvB, z.2]
  exact congrArg _ ((c.g.r.hD v).tw _ _ _ _ fb g)
theorem thru {t} (Q : FiniteFieldLiftData (NodeModuleSystem v) (aq v) (nq v) t) (P : Side p 1) {y y'} (e : (NodeModuleSystem v).op (xi ς.Dk p r.o r.a _ a₀) y' =
    mvB (NodeModuleSystem v) ς.Dk p r.o r N i (M := one c.b) 1 ((NodeModuleSystem v).op (xi ς.Dk p r.o r.a _ a₀) y)) : (NodeModuleSystem v).op (xi ς.Dk ς.p ς.o r.a _ a) (Ph (NodeModuleSystem v) a q (aq v) (nq v) y') =
    mvB (NodeModuleSystem v) ς.Dk ς.p ς.o r N i (M := one c.b) 1 ((NodeModuleSystem v).op (xi ς.Dk ς.p ς.o r.a _ a) (Ph (NodeModuleSystem v) a q (aq v) (nq v) y)) := by
  have F : ∀ᶠ j in c.UU, IsAdditivePower (v j).k (p.e j) (ς.p.e j) (r.o.e j) (ς.o.e j) (nq v j + 1) := by
    filter_upwards [Q.ch, P, r.side.1, ς.ok.2.2.2.2.1, ς.ok.2.2.2.2.2.1] with j ⟨_, x, y, u, w, e, z⟩ P O P' O'
    exact ⟨⟨x, y, u, w, e⟩, z, ⟨_, O⟩, fun i => by rw [O, O', exponent_add_one_eq_modulus]; exact mul_comm _ _, fun u => by rw [P, P', exponent_add_one_eq_modulus]; exact (one_mul _).symm⟩
  obtain ⟨U, H⟩ := exists_fun_eventually_of_eventually_exists (P := fun j => Gd c j (v j).k × Matrix (c.β.ι j) (c.β.ι j) (PS n (v j).k)) (r := fun j U => Co (ς.Dk j) (ρq v j) U.1 ∧
      (IsUnit U.2 ∧ U.2.map cA *ᵥ (fun x => (cA (Ax := Ax) (U.1.2 x)) ^ (nq v j + 1)) = cA ∘ U.1.2 ∧
        ∀ t ∈ insert (hS c j) (Set.range (fS j)), U.2.map cA * (U.1.1 t).map (· ^ (nq v j + 1)) = U.1.1 (t ^ (nq v j + 1)) * U.2.map cA) ∧
      (∀ x x', ¬(br x ↔ br x') → U.2 x x' = 0) ∧ ∀ γ, U.2 * ((ς.Dk j).e γ).map (· ^ (nq v j + 1)) = (ς.Dk j).e γ * U.2)
    ((F.and ς.ok.2.2.2.2.2.2.2.2.2).mono fun j ⟨F, _, L, E, o, e, _⟩ => by
      obtain ⟨φ, f⟩ := F.hom _ _ (MvPowerSeries.C_injective (σ := Fin n))
      obtain ⟨u, u₁, u₂, u₃, u₄, u₅⟩ := o.pow (2 * k - 1) (φ.comp L.dn) fun x => (f _).trans (congrArg _ (exponent_add_one_eq_modulus j))
      have H := co_of o.is.1 L.ρ
      rw [← e, (co_q o).1] at H
      refine ⟨(_, u), H, ⟨u₁, ?_, fun t b => ?_⟩, u₂, fun γ => by rw [← funext f, e]; exact u₄ γ⟩
      · rw [← congrArg (cA ∘ ·) u₃]; funext x; simp only [← map_pow, ← f]; exact (RingHom.map_mulVec cA u _ x).symm
      obtain ⟨w, hw⟩ : ∃ w : (c.X j).S, t.1 = c.em j w := by
        obtain rfl | ⟨x, rfl⟩ := b
        · obtain ⟨s, _, h⟩ := c.h_eq j
          exact ⟨_, ((c.em_eq j _).trans (h (c.inS j (⟨_, bd_S j⟩ ^ s * (c.fr j).h)) rfl)).symm⟩
        · exact ⟨_, ((c.em_eq j _).trans (((c.iso_eq j).2 (c.inS j (⟨_, bd_S j⟩ ^ _ * (c.fr j).b _ * ⟨_, (c.X j).le a_mem⟩ ^ _))).2.2 x rfl)).symm⟩
      obtain ⟨t, ht⟩ := t
      obtain rfl : t = _ := hw
      obtain ⟨d, hd⟩ := o.is.1.cst w ht
      obtain ⟨Ψ, z⟩ := H.hom
      have : Ψ ⟨_, ht⟩ = (d.map L.dn).map cA := by rw [← z]; ext1 x x'; funext s; simp [hd, cA]
      rw [z, map_pow, this, ← Matrix.map_pow, ← Matrix.map_mul, exponent_add_one_eq_modulus, ← u₅ w ht d (hd 0), Matrix.map_mul, ← exponent_add_one_eq_modulus]
      congr 1; ext1; exact (map_pow cA _ _).symm.trans (congrArg _ (f _).symm))
  obtain ⟨T, G⟩ := hq ς.ok.2.2.1
  have V := val (ρ := ρq v) (ι := c.Fx.mul (one c.b)) F T (fil₀ ς P) (fil ς).1 (ds ς) Q (uq G) (H.mono fun _ H => H.1) (qx ς (fil₀ ς P) _) (qx ς (fil ς).1 _) (H.mono fun _ H => H.2.1)
  have qt := quasiInvertible_lift_of_isUnit (S := NodeModuleSystem v) (D := ς.Dk) (ι := c.Fx.mul (one c.b)) F T (fil₀ ς P) (fil ς).1 (ds ς) (H.mono fun _ H => H.2.1.1)
  have u : ∀ p o, (NodeModuleSystem v).AsymptoticMatrixCondition (sM ς.Dk p o r.a (M := one c.b) 1) := fun p o => qs ς
  refine (V y').trans (Eq.trans ?_ (congrArg _ (V y).symm))
  rw [e, mvB, mvB, ← cp1 (u _ _), ← op_sq (u _ _) qt qt (qi1 (u _ _) _) (.of_eq ((F.and H).mono fun j ⟨F, H⟩ => sigmaMatrix_power_intertwine F H.2.2.2)), ← gr_c fb,
    gr_blk (fun j _ _ => fb j _ _) fb qt (H.mono fun j H y x w => dρ (tt_ne H.2.2.1 w))]
theorem wide {z} (k : IsStableUnderMatrixSets (NodeModuleSystem v) (DiagonalGenerators _ ς.p r.a ς.o (c.Fx.mul (one c.b))) z) : (NodeModuleSystem v).op (sP (P v) _ _) ((NodeModuleSystem v).cp 1 (mvB (NodeModuleSystem v) ς.Dk ς.p ς.o r N i (M := one c.b) 1 z)) =
    ς.mv N ((NodeModuleSystem v).op (sP (P v) _ _) ((NodeModuleSystem v).cp 1 z)) := by
  have u : ∀ M, (NodeModuleSystem v).AsymptoticMatrixCondition (sM ς.Dk ς.p ς.o r.a (M := M) 1) := fun M => qs ς
  let B : Mat (fun j => (v j).k) ((FrameProductIndex v).mul (BranchTransferAuxiliary ς.p ς.o r.a)) ((FrameProductIndex v).mul (BranchTransferAuxiliary ς.p ς.o r.a)) := fun j => bm _ _ _ fun t => dE br (oneKronecker _ (ς.τ j t)) 1
  have qB : (NodeModuleSystem v).AsymptoticMatrixCondition B := quasiInvertible_blockMatrix (.of_forall fun j t => isUnit_piecewiseBlock (NodeJetData.tauM_unit (NodeJetData.aff_unit isUnit_one)))
  have f := (fix_le qB).2 ((le_via (t := fun j => (B j).submatrix (eP _ _ _) (eP _ _ _)) branchLiftMatrix_admissible (.of_eq (.of_forall fun j => by
    rw [MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, MumfordTateTateForms.N.mul_functionMatrix]; rfl))).1 (MatrixCarriesInto.tn k (.of_forall fun j y x => mem_span_diagonalGenerators (F := fun j => (v j).k) (ι := c.Fx.mul (one c.b)) (p := ς.p) (a := r.a) (o := ς.o) (j := j)
      (fun b t => (if b then ς.τ j t else 1) y x) fun y' x' => by
      by_cases e : y'.1.1 = x'.1.1 <;> by_cases e' : y'.2.1 = x'.2.1 <;> by_cases b : br x'.2.1 <;> simp [B, bm, dE, eP, e, e', b, one_apply, Prod.ext_iff])))
  rw [Sc.mv, mvB, mvB, ← cp1 (u _), ← op_sq (u _) branchLiftMatrix_admissible branchLiftMatrix_admissible (qi1 (u _) _) (.of_eq (.of_forall fun _ => sigmaMatrix_branchLiftMatrix)), ← gr_c fb,
    ← gr_blk (fun j _ _ => fb j _ _) fb branchLiftMatrix_admissible (.of_forall fun j y x w => by
      obtain rfl : y = eP _ _ _ x := by_contra fun e => w (if_neg e)
      exact ⟨rfl, rfl⟩), show sM ς.Dk ς.p ς.o r.a (M := P v) ς.τ = fun j => sM ς.Dk ς.p ς.o r.a (M := P v) 1 j * B j from funext fun j => by
      rw [sigmaMatrix_liftMatrix, sigmaMatrix_liftMatrix, localBlockMatrix_mul]; exact congrArg _ (funext fun t => (jetInclusion_mul_piecewiseDiagonal _ _).symm), (Lf.lw _).op_mul _ _ (u _) qB,
    ← gr_blk fb fb qB (.of_forall fun j y x w => dρ (blockMatrix_ne_zero_imp (fun _ y x b => if_neg fun e => b (e ▸ .rfl)) y x w)), f]
omit ς
theorem _root_.TranscendenceDegreeOne.E.stable_points : StablePointsAreSplitModules := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  .of_forall fun v _ _ _ _ ς => ⟨fun _ _ _ ι f => qx ς f ι, fun _ => su ς, fun z h => have := md ς h.1 (st_iff.1 h).2.1
    ⟨this.2, Into.span this.1 (.of_forall fun j _ ⟨f, e⟩ => mem_span_diagonalGenerators (F := fun j => (v j).k) (ι := FrameProductIndex v) (p := ς.p) (o := ς.o) (j := j) (fun b t => f j t b) fun y x => by
      rw [e]
      by_cases e : y.1 = x.1 <;> by_cases e' : y.2.1 = x.2.1 <;> simp [bk', e, e'])⟩⟩
theorem _root_.TranscendenceDegreeOne.E.lift_of_move : BranchTransferPhiStatement := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  fq.mono fun v Q _ _ _ _ ς _ _ y P I Y => by
    obtain ⟨_, Q⟩ := Q ς.ok.2.1
    obtain ⟨T, G⟩ := hq ς.ok.2.2.1
    have z := red_st (v := v) ⊥ Y fun h => by
      simp only [o₂, o₁, fun j => Subgroup.mem_bot.1 (h j).2, Units.val_one, pm_one, one_kronecker_one]; exact op_one' _
    have m := Q.finiteFieldLift_isModule T (uq G) (HT c) z.1
    have f := Q.finiteFieldLift_coverCondition T (uq G) (HT c) z.1 (st_iff.1 z).2.1
    simp only [lf, frobenius_eq_of_finiteFieldLiftData Q ς.ok.2.2.1, lift_comm_extension Q T (uq G), Sc.Ξ, xi_ex (qx ς (fil ς).1)]
    exact ⟨st_iff.2 ⟨ex_mod m, liftOnBranches_preserves f, ka1 _⟩, by rw [thru ς Q P (down ς P I Y), wide ς (md ς m f).1]⟩

end TranscendenceDegreeOne.E.Mq
