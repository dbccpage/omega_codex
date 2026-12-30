import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.BlockMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.OnCover

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lx
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De Tf
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx)
open JetTheory (NameSampleSpace Ren nm)
open MumfordTateTateForms.AW (VI)
open MumfordTateTateForms.AS (hd)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
variable {n : ℕ} {Ax V ν μ R : Type} [Fintype Ax] [DecidableEq Ax] [CommRing R] {p : Ax → ℕ} {o : Fin n → ℕ}
theorem jetRepresentation_C (F : PS n R) : jetMatrixRepresentation p o (.C F) = (1 : Matrix (ExponentBox₅ p) (ExponentBox₅ p) R) ⊗ₖ jH o F := by
  rw [jetMatrixRepresentation, RingHom.comp_apply, show (Vl.J _ p).toRingHom (.C F) = _ from J_C F]
  ext y x; by_cases h : y.1 = x.1 <;> simp [blockMatrixHom, via, one_apply, h]
theorem jetHom_C (x : R) : jH o (.C x) = x • 1 := by
  rw [← map_one (jH o)]; ext y z
  exact (MvPowerSeries.coeff_C_mul _ _ _).trans (congrArg (fun t => x * MvPowerSeries.coeff _ t) (one_mul _).symm)
theorem jetRep_C_X_pow_eq_zero (i) : jetMatrixRepresentation p o (.C (.X i ^ o i : PS n R)) = 0 := by
  have : jH o (.X i ^ o i : PS n R) = 0 := Matrix.ext fun y z => MvPowerSeries.X_pow_dvd_iff.1 (dvd_mul_right _ _) _ (y i).2
  rw [jetRepresentation_C, this, kronecker_zero]
theorem jetRep_X_pow_eq_zero (u) : jetMatrixRepresentation p o (.X u ^ p u : Aj Ax n R) = 0 := by
  rw [jetMatrixRepresentation, RingHom.comp_apply, show (Vl.J (PS n R) p).toRingHom _ = _ from J_nil u, map_zero]
variable [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
def bdM (ψ : μ → PolynomialModuleStructure V R ν) : PolynomialModuleStructure V R (ν × μ) := { (blockDiagonalRingHom ν μ R).comp (Pi.ringHom fun q => (ψ q).toRingHom) with
  commutes' := fun x => by
    show blockDiagonal (fun q => ψ q (algebraMap _ _ x)) = _
    simp only [AlgHom.commutes]
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (blockDiagonal_smul x 1).trans (congrArg _ blockDiagonal_one) }
theorem blockDiagonalHom_apply (ψ : μ → PolynomialModuleStructure V R ν) (P y x) : bdM ψ P y x = if y.2 = x.2 then ψ y.2 P y.1 x.1 else 0 := rfl
theorem bdM_mul {α : Type} (ψ : μ → PolynomialModuleStructure V R ν) (P) (w : Matrix (ν × μ) α R) (y x) : (bdM ψ P * w) y x = ∑ z, ψ y.2 P y.1 z * w (z, y.2) x := by
  simp [mul_apply, sum_prod_type, blockDiagonalHom_apply]
theorem mul_blockDiagonalHom_apply {α : Type} (ψ : μ → PolynomialModuleStructure V R ν) (P) (w : Matrix α (ν × μ) R) (y x) : (w * bdM ψ P) y x = ∑ z, w y (z, x.2) * ψ x.2 P z x.1 := by
  simp [mul_apply, sum_prod_type, blockDiagonalHom_apply]
theorem piecewiseBlock_entry_eq_ite {P F β : Type} [Fintype P] [Fintype F] [DecidableEq F] [Fintype β] [DecidableEq β] {a : Ax → ℕ} (E : β → Prop) (τ : (Ax → ℕ) → Matrix P P (Aj Ax n R))
    (y x : P × ExponentBox₅ p × ExponentBox₅ o) (s s' : (F × β) × ExponentBox₅ a) : bm p a o (fun s => dE E (Vl.oneKronecker F (τ s)) 1) ((s.1.1, y.1), s.1.2, y.2, s.2) ((s'.1.1, x.1), s'.1.2, x.2, s'.2) =
      if s = s' then via (jetMatrixRepresentation p o) (if E s.1.2 then τ (s.2 ·) else 1) y x else 0 := by
  obtain ⟨⟨F, β⟩, t⟩ := s
  obtain ⟨⟨F', β'⟩, t'⟩ := s'
  by_cases z : t = t' <;> by_cases z' : β = β' <;> by_cases z'' : F = F' <;> by_cases w : E β' <;> simp [bm, dE, via, z, z', z'', w, one_apply]
def eW (P B F β : Type) : (P × B) × F × β ≃ ((F × P) × β) × B := ⟨fun y => (((y.2.1, y.1.1), y.2.2), y.1.2), fun y => ((y.1.1.2, y.2), y.1.1.1, y.1.2), fun _ => rfl, fun _ => rfl⟩
def eT (P ν F β B : Type) : (P × ν) × (F × β) × B ≃ (F × P) × β × ν × B :=
  ⟨fun y => ((y.2.1.1, y.1.1), y.2.1.2, y.1.2, y.2.2), fun y => ((y.1.2, y.2.2.1), (y.1.1, y.2.1), y.2.2.2), fun _ => rfl, fun _ => rfl⟩
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {ι M : ExponentialSizeIndexSets c.b} {p a : BoxSides c.b Ax} {o : BoxSides c.b (Fin n)} {e : BoxSides c.b c.V}
def ψ₀ {j} {R : Type} [CommRing R] (D : c.NodeFrameData j R) (p : Ax → ℕ) (o : Fin n → ℕ) (s : Ax → ℕ) : PolynomialModuleStructure c.V R (ExponentBox₅ p × ExponentBox₅ o) := { (jetMatrixRepresentation p o).comp (D.ev s) with
  commutes' := fun x => (congrArg (jetMatrixRepresentation p o) (MvPolynomial.eval₂Hom_C _ _ x)).trans ((jetRepresentation_C _).trans (by
    rw [jetHom_C, kronecker_smul, one_kronecker_one, Algebra.algebraMap_eq_smul_one])) }
theorem ψ₀_apply {j} {R : Type} [CommRing R] (D : c.NodeFrameData j R) (p o s P) : ψ₀ D p o s P = jetMatrixRepresentation p o (D.ev s P) := rfl
theorem blockValues_nilpotent {R : Type} [CommRing R] {p : Ax → ℕ} {o : Fin n → ℕ} {q m C : ℕ} (sp : ∀ u, p u = q) (so : ∀ u, o u = q * m) (two : 2 ≤ m) (h : 3 ≤ C) (u) :
    auxiliaryJetCoordinate (c := c) R (m / 2) u ^ (C * q) ∈ RingHom.ker (jetMatrixRepresentation (R := R) p o) := by
  obtain u | u := u
  · refine Ideal.mem_of_dvd _ ?_ (jetRep_C_X_pow_eq_zero u)
    rw [auxiliaryJetCoordinate, Sum.elim_inl, ← map_pow, ← pow_mul]
    refine map_dvd _ (pow_dvd_pow _ ((so u).trans_le ?_))
    calc q * m ≤ q * (m / 2 * 3) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ q * (m / 2 * C) := by gcongr
      _ = _ := by ring
  · exact Ideal.mem_of_dvd _ (pow_dvd_pow _ ((sp u).trans_le (Nat.le_mul_of_pos_left _ (by omega)))) (jetRep_X_pow_eq_zero u)
section
variable {j} {R : Type} [CommRing R] (D : c.NodeFrameData j R) (p a : Ax → ℕ) (o : Fin n → ℕ)
def cE : Matrix ((ExponentBox₅ p × ExponentBox₅ o) × (c.Fx.ι j × c.β.ι j) × ExponentBox₅ a) ((ExponentBox₅ p × ExponentBox₅ o) × (c.Fx.ι j × c.β.ι j) × ExponentBox₅ a) R := fun y x =>
  if y.2.2 = x.2.2 then jetMatrixRepresentation _ _ (.C (D.e ((c.eF j x.2.1.1)⁻¹ * c.eF j y.2.1.1) y.2.1.2 x.2.1.2)) y.1 x.1 else 0
variable {p a o}
theorem one_mul_eq_blockMatrix_datumMatrix {P : Type} [DecidableEq P] (y x : P) (s t) : (1 : Matrix P P R) y x * cE D p a o s t =
    bm p a o (fun _ => sI D 1) ((s.2.1.1, y), s.2.1.2, s.1, s.2.2) ((t.2.1.1, x), t.2.1.2, t.1, t.2.2) := by
  by_cases z : y = x <;> by_cases z' : br t.2.1.2 <;> simp [cE, bm, sI, z, z', one_apply]
theorem commute_blockDiagonalHom (P) : cE D p a o * bdM (fun s => ψ₀ D p o (s.2 ·)) P = bdM (fun s => ψ₀ D p o (s.2 ·)) P * cE D p a o := Matrix.ext fun y x => by
  rw [mul_blockDiagonalHom_apply, bdM_mul]
  by_cases z : y.2.2 = x.2.2 <;> simp only [cE, z, if_true, if_false, zero_mul, mul_zero]
  simp only [ψ₀_apply]
  rw [← mul_apply, ← mul_apply, ← map_mul, ← map_mul, mul_comm]
end
variable {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {D : ∀ j, c.NodeFrameData j (R j)}
variable (p o) in
abbrev z0 (j : ℕ) : ExponentBox₅ (p.e j) × ExponentBox₅ (o.e j) := (fun u => ⟨0, p.pos j u⟩, fun i => ⟨0, o.pos j i⟩)
abbrev BlockValueMatrix (R : ℕ → Type) [∀ j, CommRing (R j)] (ι : ExponentialSizeIndexSets c.b) := ∀ j, (Ax → ℕ) → Matrix (ι.ι j × c.β.ι j) (ι.ι j × c.β.ι j) (Aj Ax n (R j))
variable (p o a) in
abbrev bb (t : BlockValueMatrix R ι) : Mat R (ι.mul (BranchTransferAuxiliary p o a)) (ι.mul (BranchTransferAuxiliary p o a)) := fun j => bm _ _ _ (t j)
variable (D p o) in
abbrev ψq (s : ℕ → Ax → ℕ) : PolynomialModuleFamily R c.V (p.ix.mul o.ix) := fun j => ψ₀ (D j) _ _ (s j)
variable (D ι) in
abbrev kU : BlockValueMatrix R ι := fun j _ => (1 : Matrix (ι.ι j) (ι.ι j) (Aj Ax n (R j))) ⊗ₖ (D j).U.map MvPolynomial.C
variable (D) in
abbrev evθ (θ : PM R c.V (ι.mul c.β) (ι.mul c.β)) : BlockValueMatrix R ι := fun j s => (θ j).map ((D j).ev s)
abbrev mB (t t' : BlockValueMatrix R ι) : BlockValueMatrix R ι := fun j s => t j s * t' j s
theorem blockValue_mul_eq (t t' : BlockValueMatrix R ι) : bb p a o (mB t t') = ml (bb p a o t) (bb p a o t') := funext fun j => (localBlockMatrix_mul (t j) (t' j)).symm
theorem blockValue_mul_op {t t' : BlockValueMatrix R ι} (q : S.AsymptoticMatrixCondition (bb p a o t)) (q' : S.AsymptoticMatrixCondition (bb p a o t')) : S.AsymptoticMatrixCondition (bb p a o (mB t t')) ∧ ∀ z, S.op (bb p a o (mB t t')) z = S.op (bb p a o t) (S.op (bb p a o t') z) := by
  rw [blockValue_mul_eq]
  exact ⟨q.mul q', lw.op_mul _ _ q q'⟩
theorem blockValue_factors_of_mul {t t' : BlockValueMatrix R ι} (q : S.AsymptoticMatrixCondition (bb p a o (mB t t'))) : S.AsymptoticMatrixCondition (bb p a o t) ∧ S.AsymptoticMatrixCondition (bb p a o t') := by
  rw [blockValue_mul_eq] at q
  exact q.of_mul (.refl _)
theorem quasiInvertible_op_congr {t t' : BlockValueMatrix R ι} (q : S.AsymptoticMatrixCondition (bb p a o t)) (h : ∀ᶠ j in c.UU, t j = t' j) : S.AsymptoticMatrixCondition (bb p a o t') ∧ S.op (bb p a o t') = S.op (bb p a o t) :=
  qC q (h.mono fun _ => congrArg _)
theorem xi_op (q : S.AsymptoticMatrixCondition (xi D p o a ι e)) {u} (m : S.Mod e u) : ∃ z, ∀ θ, e.HasLittleODegrees θ → S.AsymptoticMatrixCondition (Lf.aM (Lf.JetModuleFamily R e) θ) →
    S.AsymptoticMatrixCondition (bb p a o (mB (kU ι D) (evθ D θ))) ∧ S.op (xi D p o a ι e) (S.op (Lf.aM (Lf.JetModuleFamily R e) θ) u) = S.op (bb p a o (mB (kU ι D) (evθ D θ))) z := by
  let x₁ : Mat R (ι.mul (BranchTransferAuxiliary p o a)) ((ι.mul c.β).mul e.ix) := fun j => Tf.xv _ _ _ (z0 p o j) fun s y x => if y = x.1 then (D j).ev s (.monomial (mon x.2) 1) else 0
  have E : xi D p o a ι e = fun j => bb p a o (kU ι D) j * x₁ j := funext fun j => (xi_eq D e j).trans (Eq.trans (congrArg _ (funext fun s => Matrix.ext fun y x => by
    simp [xI, mul_apply, Tf.ev_mon, one_apply])) (blockMatrix_mul_eq _ _ _).symm)
  have s := q.sim
  rw [E] at q ⊢
  obtain ⟨qU, q₁⟩ := q.of_mul s
  let Ψ : PolynomialModuleFamily R c.V ((p.ix.mul o.ix).mul a.ix) := fun j => bdM fun s => ψ₀ (D j) _ _ (s ·)
  let w : Mat R ((p.ix.mul o.ix).mul a.ix) (one c.b) := fun j y _ => if y.1 = z0 p o j then 1 else 0
  obtain ⟨⟨qc, -⟩, h⟩ := De.sub (S := S) (s := Lf.cyM (ι.mul c.β) e Ψ w) (t := x₁) (fun _ => Equiv.prodPUnit _) (fun _ => Equiv.prodAssoc _ _ _) (fun j y x => by
    by_cases z : y.1 = x.1.1 <;> simp [x₁, Tf.xv, cyc, z, Ψ, w, mul_apply, sum_prod_type, blockDiagonalHom_apply, ψ₀_apply]) (.inr q₁)
  have f : ∀ u, S.Mod e u → S.op x₁ u = S.op (fun j => mx _ (Equiv.prodAssoc _ _ _)) (S.vl e Ψ u) := fun u m => by
    rw [(Lf.vw (Lf.HT c) S _).full e Ψ w _ u (fun _ => rfl) qc m]
    exact ((h _).trans (congrArg _ (Lf.op_fstMatrix_copies u))).symm
  refine ⟨S.op x₁ u, fun θ sm qθ => ?_⟩
  have qa := Lf.quasiIso_evalModule_of_cyclic sm qc qθ
  obtain ⟨⟨-, qb⟩, h'⟩ := De.sub (S := S) (s := Lf.aM Ψ θ) (t := bb p a o (evθ D θ)) (fun _ => Equiv.prodAssoc _ _ _) (fun _ => Equiv.prodAssoc _ _ _) (fun j y x => rfl) (.inl qa)
  have v := (Lf.vw (Lf.HT c) S _).op e θ (Lf.aM (Lf.JetModuleFamily R e) θ) u sm (fun _ => rfl) qθ
  refine ⟨(blockValue_mul_op qU qb).1, ?_⟩
  rw [lw.op_mul _ _ qU q₁, (blockValue_mul_op qU qb).2, f _ (v.1.2 m), v.2 Ψ m qa, f u m]
  exact congrArg _ (h' _)
theorem widen_eq_op_of_rename_fixed {y : S.X (M.mul e.ix)} (f : ∀ h : ∀ j, (c.AffineMapsAtLevel j)ˣ, S.ren (fun j => c.π j (h j)) y = y) :
    wid S e y = S.op (ι := (M.mul e.ix).mul (c.Fx.mul c.β)) (fun _ => mx _ (eW _ _ _ _)) (S.cp 1 y) := by
  have P := piecesStatement_holds _ _ _ S
  have : S.cp (ν := c.Fx) (fun j x => c.π j (c.eF j x)) y = S.cp 1 y := dist_le_zero.1 ((P.le _ _ _ _ 0 (P.cp _ y) (P.cp _ y)).1
    (.of_forall fun q => dist_le_zero.2 ((f _).trans (renaming_one_apply y).symm)))
  have a := copy_op_reindex (S := S) (ι := (M.mul e.ix).mul c.Fx) (κ := c.Fx.mul (M.mul e.ix)) (ν := c.β) (fun _ => Equiv.prodComm _ _) 1 (S.cp 1 y)
  have b := mm (S := S) (ι := ((M.mul e.ix).mul c.Fx).mul c.β) (κ := (c.Fx.mul (M.mul e.ix)).mul c.β) (μ := c.SideAuxiliaryType M e) (fun _ => (Equiv.prodComm _ _).prodCongr (.refl _))
    (fun _ => ((Equiv.prodAssoc _ _ _).symm.prodCongr (.refl _)).trans (De.eV _ _ _)) (S.cp 1 (S.cp 1 y))
  rw [← a] at b
  rw [Cx.wid, Cx.ind, this, ← moduleMap_copy, wD, mm]
  refine Eq.trans ?_ (b.trans ?_) <;> congr 1
variable {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {N : c.PartialDegreeName c.V c.σU} {i : ℕ}
variable (r N i) in
abbrev gs (t : ℕ → Ax → ℕ) : ℕ → Ren := N.add fun j ω α => Cx.col (c := c) (true, i, 1) j ω • r.AuxiliaryBranchFamily j (t j) α
theorem gr_const {d} {ρ : RenamingFamily ι} (g) (f : IsConstantOnFibres d ρ) (a : ∀ j x x', d j x = d j x') (b : ∀ᶠ j in c.UU, ∀ x, ρ j x = g j) (z) : S.gr d ρ z = S.ren g z := by
  have := lw.grading_rename_compat (S := S) 0 1 g (fun _ => 1) z fun _ _ _ _ => rfl
  rw [renaming_one_apply, lw.gr_zero] at this
  rw [this, lw.gr_congr d 0 ρ (fun j a => g j * (1 : RenamingFamily ι) j a * 1) (b.mono fun j b => ⟨fun x x' => by simp [a j x x'], funext fun x => by simp [b x]⟩) f fun _ _ _ _ => rfl]
variable (a) in
abbrev μB := (c.Fx.mul c.β).mul a.ix
variable (p a o D) in
abbrev ΨB : PolynomialModuleFamily R c.V ((p.ix.mul o.ix).mul (μB a)) := fun j => bdM fun s => ψ₀ (D j) _ _ (s.2 ·)
variable (M p a o) in
abbrev E₁ (j) : (M.mul ((p.ix.mul o.ix).mul (μB a))).ι j ≃ ((M.mul (p.ix.mul o.ix)).mul (μB a)).ι j := (Equiv.prodAssoc _ _ _).symm
variable (M p a o) in
abbrev E₂ (j) : ((M.mul (p.ix.mul o.ix)).mul (μB a)).ι j ≃ ((c.Fx.mul M).mul (BranchTransferAuxiliary p o a)).ι j := eT _ _ _ _ _
variable {y : S.X (M.mul e.ix)} (my : S.Mod e y)
include my
theorem op_induced_eq_block_values (q : S.AsymptoticMatrixCondition (xi D p o a (c.Fx.mul M) e)) (f : ∀ h : ∀ j, (c.AffineMapsAtLevel j)ˣ, S.ren (fun j => c.π j (h j)) y = y) :
    S.op (xi D p o a _ e) (wid S e y) = S.op (fun j => mx _ ((E₁ M p a o j).trans (E₂ M p a o j))) (S.vl e (ΨB p a o D) y) := by
  let w : Mat R ((p.ix.mul o.ix).mul (μB a)) (c.Fx.mul c.β) := fun j y x => if y.2.1.1 = x.1 then jetMatrixRepresentation _ _ (.C ((D j).U y.2.1.2 x.2)) y.1 (z0 p o j) else 0
  obtain ⟨⟨qc, -⟩, h⟩ := De.sub (S := S) (s := Lf.cyM M e (ΨB p a o D) w) (t := xi D p o a (c.Fx.mul M) e) (fun _ => eW _ _ _ _) (fun j => (E₁ M p a o j).trans (E₂ M p a o j)) (fun j y x => by
    show _ = xi D p o a (c.Fx.mul M) e j ((y.2.2.1.1, y.1), y.2.2.1.2, y.2.1, y.2.2.2) (((x.2.1, x.1.1), x.2.2), x.1.2)
    dsimp only [Lf.cyM, cyc, xi, ΨB]
    rw [bdM_mul, mul_comm (MvPolynomial.C _), map_mul, mul_apply]
    by_cases z : y.1 = x.1.1 <;> by_cases z' : y.2.2.1.1 = x.2.1 <;> simp only [w, z, z', ψ₀_apply, Prod.mk.injEq, if_true, if_false, and_false, false_and, and_self, mul_zero, Finset.sum_const_zero] <;> rfl) (.inr q)
  rw [widen_eq_op_of_rename_fixed f, ← h, ← (Lf.vw (Lf.HT c) S c.V).full e _ w _ y (fun _ => rfl) qc my]
theorem fix_e (u₁ : S.AsymptoticMatrixCondition (bb p a o (ι := c.Fx.mul M) fun j _ => sI (D j) 1)) {z} (h : z = S.op (fun j => mx _ ((E₁ M p a o j).trans (E₂ M p a o j))) (S.vl e (ΨB p a o D) y)) :
    S.op (bb p a o (ι := c.Fx.mul M) fun j _ => sI (D j) 1) z = z := by
  let c₁ : Mat R ((p.ix.mul o.ix).mul (μB a)) ((p.ix.mul o.ix).mul (μB a)) := fun j => cE (D j) _ _ _
  obtain ⟨⟨v₁, -⟩, h₁⟩ := De.sub (S := S) (s := o1 M c₁) (t := bb p a o (ι := c.Fx.mul M) fun j _ => sI (D j) 1) (fun j => (E₁ M p a o j).trans (E₂ M p a o j))
    (fun j => (E₁ M p a o j).trans (E₂ M p a o j)) (fun j y x => one_mul_eq_blockMatrix_datumMatrix (D j) y.1 x.1 y.2 x.2) (.inr u₁)
  have z : ∀ j P, c₁ j * ΨB p a o D j P = ΨB p a o D j P * c₁ j := fun j => commute_blockDiagonalHom (D j)
  rw [h, ← h₁, fix_of ((Lf.vw (Lf.HT c) S c.V).hom e _ _ y my) v₁ (.of_forall fun j => ⟨rfl, c₁ j, z j, rfl⟩)]
theorem move_induced_of_block_values (q : S.AsymptoticMatrixCondition (xi D p o r.a (c.Fx.mul M) e)) (f : ∀ h : ∀ j, (c.AffineMapsAtLevel j)ˣ, S.ren (fun j => c.π j (h j)) y = y) {τ}
    (u : S.AsymptoticMatrixCondition (sM D p o r.a (M := M) τ)) (b : ∀ t : ∀ j, r.a.ix.ι j, S.AsymptoticMatrixCondition (vi (ν := p.ix.mul o.ix) (ι := M) (κ := M) (fun j => jetMatrixRepresentation _ _) fun j => τ j (t j ·)) →
      S.op (vi (ν := p.ix.mul o.ix) (ι := M) (κ := M) (fun j => jetMatrixRepresentation _ _) fun j => τ j (t j ·)) (S.ren (gs r N i (t · ·)) (S.vl e (ψq p o D (t · ·)) y)) = S.vl e (ψq p o D (t · ·)) y) :
    mvB S D p o r N i τ (S.op (xi D p o r.a _ e) (wid S e y)) = S.op (xi D p o r.a _ e) (wid S e y) := by
  have L := Lf.vw (Lf.HT c) S c.V
  have P := piecesStatement_holds _ _ _ S
  let t₂ : BlockValueMatrix R (c.Fx.mul M) := fun j s => dE br ((1 : Matrix (c.Fx.ι j) (c.Fx.ι j) (Aj Ax n (R j))) ⊗ₖ τ j s) 1
  have es : sM D p o r.a (M := M) τ = bb p r.a o (mB (fun j _ => sI (D j) 1) t₂) := funext fun j => (sheetMatrix_eq D τ j).trans (congrArg _ (funext fun s => by
    convert (sheetInclusion_mul_piecewiseDiagonal (D j) 1 (τ j s)).symm; convert (Matrix.one_mul _).symm))
  rw [es] at u
  obtain ⟨u₁, u₂⟩ := blockValue_factors_of_mul u
  rw [mvB, es, (blockValue_mul_op u₁ u₂).2]
  refine .trans (congrArg _ ?_) (fix_e my u₁ (op_induced_eq_block_values my q f))
  let θ j (x : (μB r.a).ι j) : Matrix ((M.mul (p.ix.mul o.ix)).ι j) ((M.mul (p.ix.mul o.ix)).ι j) (R j) := via (jetMatrixRepresentation _ _) (if br x.1.2 then τ j (x.2 ·) else 1)
  obtain ⟨⟨v₂, -⟩, h₂⟩ := De.sub (S := S) (s := blockDiagonalFamily θ) (E₂ M p r.a o) (E₂ M p r.a o) (fun j y x => by
    convert (piecewiseBlock_entry_eq_ite br (τ j) y.1 x.1 y.2 x.2).symm using 1
    · simp only [blockDiagonalFamily, blockDiagonal_apply, θ]; congr!
    · simp only [bb, t₂]; congr!) (.inr u₂)
  have F : IsConstantOnFibres (fun j x => dB p o r.a _ j (E₂ M p r.a o j x)) fun j x => ρB p o r N i _ j (E₂ M p r.a o j x) := fun j _ _ => fb j _ _
  have pc := L.pc (ι := M) e (fun j (s : (μB r.a).ι j) => ψ₀ (D j) _ _ (s.2 ·)) (ΨB p r.a o D) y (fun _ _ => rfl) my
  have : S.op (blockDiagonalFamily θ) _ = S.op (fun j => mx _ (E₁ M p r.a o j)) (S.vl e (ΨB p r.a o D) y) := dist_le_zero.1 ((P.le _ _ _ _ 0 (P.op θ _ _ (P.gr _ _ _ _ F pc) v₂) pc).1
    (((lw.qi_bd θ).1 v₂).mono fun t v => dist_le_zero.2 (by
      rcases c.b.U.em (fun j => br (t j).1.2) with z | z
      · obtain ⟨v', z'⟩ := qC v (θ' := vi (ν := p.ix.mul o.ix) (ι := M) (κ := M) (fun j => jetMatrixRepresentation _ _) fun j => τ j ((t j).2 ·)) (z.mono fun j z => by dsimp only [θ]; rw [if_pos z])
        rw [← z', gr_const (gs r N i fun j => ((t j).2 ·))]
        exacts [b _ v', fun _ _ _ _ => rfl, fun _ _ _ => rfl, z.mono fun j z _ => (if_pos z).trans (add_congr rfl)]
      · rw [← (qC v (θ' := fun _ => 1) (z.mono fun j z => by dsimp only [θ]; rw [if_neg z]; exact via_one _)).2, lw.op_one, gr_const (fun _ => 1), renaming_one_apply]
        exacts [fun _ _ _ _ => rfl, fun _ _ _ => rfl, z.mono fun j z _ => if_neg z])))
  rw [op_induced_eq_block_values my q f, ← mm, lw.gr_op _ _ _ _ _ _ F fb (quasiInvertible_of_equiv _) (.of_forall fun j => ⟨fun y x => ?_, fun y x z => ?_⟩), ← h₂]
  · exact congrArg _ this
  · by_cases z : y = E₂ M p r.a o j x <;> simp [mx, z]
  · rw [show y = E₂ M p r.a o j x from by_contra fun n => z (if_neg n)]

end TranscendenceDegreeOne.E.Lx
