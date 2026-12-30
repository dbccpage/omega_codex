import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.ThinMapLevel
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.LettersAndNames

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Tf
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx)
open JetTheory (NameSampleSpace Ren nm)
open MumfordTateTateForms.AW (VI)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {j : ℕ}
section
variable {R : Type} [CommRing R] (p a : BoxSides c.b Ax) (o : BoxSides c.b (Fin n))
def rB (j : ℕ) : ((Ax → ℕ) → Prop → Aj Ax n R) →+* Matrix ((BranchTransferAuxiliary p o a).ι j) ((BranchTransferAuxiliary p o a).ι j) R where
  toFun f := (bm _ _ _ fun s => diagonal fun z : Unit × _ => f s (br z.2)).submatrix (Equiv.punitProd _).symm (Equiv.punitProd _).symm
  map_one' := by simp only [Pi.one_apply, diagonal_one, localBlockMatrix_one, submatrix_one_equiv]
  map_mul' f f' := by simp only [submatrix_mul_equiv, localBlockMatrix_mul, diagonal_mul_diagonal, Pi.mul_apply]
  map_zero' := by ext; simp [bm]
  map_add' f f' := by
    ext; simp only [bm, submatrix_apply, Matrix.add_apply, Pi.add_apply, ← diagonal_add, map_add]; split_ifs <;> simp
variable {p a o}
theorem via_eq_blockMatrix_piecewiseBlock {P : Type} [DecidableEq P] {t : Matrix P P ((Ax → ℕ) → Prop → Aj Ax n R)} {τ : (Ax → ℕ) → Matrix P P (Aj Ax n R)} (h : ∀ y x s E, t y x s E = (if E then τ s else 1) y x) :
    via (rB p a o j) t = bm _ _ _ fun s => dE br (τ s) 1 := by
  ext y x; by_cases e : y.2.1 = x.2.1 <;> simp [via, rB, bm, dE, diagonal, e, h]
theorem branchRep_eq_zero_of_jetRep {f} (h : ∀ s E, jetMatrixRepresentation (p.e j) (o.e j) (f s E) = 0) : rB (R := R) p a o j f = 0 := by
  ext y x; simp [rB, bm, diagonal, apply_ite (jetMatrixRepresentation (p.e j) (o.e j)), h]
theorem jetRep_C {p : Ax → ℕ} {o : Fin n → ℕ} (F : PS n R) : jetMatrixRepresentation p o (.C F) = (1 : Matrix (ExponentBox₅ p) _ R) ⊗ₖ jH o F :=
  (RingHom.comp_apply _ _ _).trans ((congrArg _ (J_C F)).trans (Matrix.ext fun y x => by by_cases h : y.1 = x.1 <;> simp [blockMatrixHom, via, Matrix.one_apply, h]))
theorem thin_map_cone_of_exponents_le {p : Ax → ℕ} {o : Fin n → ℕ} {M L : ℕ} (h : (∀ u, p u ≤ L) ∧ ∀ i, o i ≤ M * L) (u) : jetMatrixRepresentation p o (auxiliaryJetCoordinate (c := c) R M u ^ L) = 0 := by
  cases u with
  | inr u =>
    obtain ⟨w, e⟩ := Nat.exists_eq_add_of_le (h.1 u)
    have : jetMatrixRepresentation (R := R) p o (.X u ^ p u) = 0 := (RingHom.comp_apply _ _ _).trans ((congrArg _ (J_nil u)).trans (map_zero _))
    rw [e, pow_add, map_mul]; exact (congrArg (· * _) this).trans (zero_mul _)
  | inl i =>
    have : jH o ((MvPowerSeries.X i ^ M) ^ L : PS n R) = 0 := Matrix.ext fun y x => by
      rw [← pow_mul]; exact MvPowerSeries.X_pow_dvd_iff.1 (dvd_mul_right _ _) _ ((y i).2.trans_le (h.2 i))
    exact (congrArg _ (map_pow MvPolynomial.C _ _).symm).trans ((jetRep_C _).trans (by rw [this, kronecker_zero]))
end
variable {s : c.NodeClassWithJet} {W : Set Ax} {m m' h H : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {N : c.PartialDegreeName c.V c.σU} {i : ℕ} {D₀ : NodeJetData Φ K s.z} {𝒥 : BranchDataOverField r i D₀} {T D a a₀ q} (ς : Sc 𝒥 v T D a a₀ q)
theorem fil : Fil' ς.p ς.o r.a a := by
  obtain ⟨-, -, H, a, p, o, -⟩ := ς.ok
  filter_upwards [H, a, p, o, r.side.2] with j H a p o r
  exact ⟨fun i => by rw [(H _).2.1, a, o]; rfl, fun u => by rw [(H _).2.1, a, p, r]; rfl⟩
theorem good (h : IsPowerMultipleOfSide v a a₀ q) : c.cov.Good a := c.good a ((h.and (c.τ_sc 3 (i := 1) (by omega)).lt).mono fun j h i => (h.2.le.trans (h.1 _).2.2.1).trans
  ((Nat.le_mul_of_pos_left _ (pow_pos (v j).p.2.pos _)).trans_eq (h.1 _).2.1.symm))
theorem st₁ {𝒜} {z : (NodeModuleSystem v).X (c.SideAuxiliaryType (P v) a)} (h : St (NodeModuleSystem v) (ρq v) a 𝒜 z) : St₁ z := ⟨h.1, h.2.1, UltrafilterModuleSystem.Into.span ((Lf.fix_le q1).1 (lw.op_one z)) (.of_forall fun j => by
  rintro _ ⟨_, rfl, rfl⟩; exact Submodule.subset_span (by simp))⟩
theorem τ_unit (j t) : IsUnit (ς.τ j t) := .of_mul_eq_one (tauM v j (Aff.tr _)⁻¹.1) ((tauM_mul v j _ _).symm.trans ((congrArg _ (Aff.tr _).inv_mul).trans (tauM_one v j)))
theorem vp (z : SizeConditions (c := c) m m' h H) {x : c.S.X (c.SideAuxiliaryType (P v) a)} {η} (F : SecondCarrierLaw (Uz δ) x) (q₁ : IsQuasiIsomorphism₂ (xi ς.Dk ς.p ς.o r.a (FrameProductIndex v) a)) (q₂ : (NodeModuleSystem v).AsymptoticMatrixCondition (sM ς.Dk ς.p ς.o r.a (M := P v) ς.τ))
    {Ψ : c.cov.CoverModuleFamily (BranchTransferAuxiliary ς.p ς.o r.a)} (b : ∀ (ι κ : ExponentialSizeIndexSets c.b) (t : Mat c.cov.S κ ι), onM Ψ t = bk' ς.p ς.o r.a fun j u y x => 𝒥.Ψ j u (t j y x))
    {Z} (V : c.bk.Val Ψ x Z) (q₃ : c.S.AsymptoticMatrixCondition (xi 𝒥.D ς.p ς.o r.a (FrameProductIndex v) a)) (q₄ : c.S.AsymptoticMatrixCondition (onM Ψ (onP v T)))
    (e : c.S.op (xi 𝒥.D ς.p ς.o r.a _ a) (mv a (onP v T) x) = c.S.op (onM Ψ (onP v T)) Z) (d : dist (c.S.op (sM 𝒥.D ς.p ς.o r.a (M := P v) fun j _ => tq v j (th j s i)) Z) Z ≤ η) :
    dist ((NodeModuleSystem v).op (sM ς.Dk ς.p ς.o r.a (M := P v) ς.τ) (ς.Ξ (dq v a T x))) (ς.Ξ (dq v a T x)) ≤ η := by
  obtain ⟨y, L⟩ := Lf.exists_fun_eventually_of_eventually_exists (lv ς)
  obtain ⟨p₁, e₁⟩ := reduction_op_of_related (t := xi (fun j => (y j).1) ς.p ς.o r.a (FrameProductIndex v) a) (L.mono fun j L => by rw [xi_eq, xi_eq]; exact L.1 _) q₁
  obtain ⟨p₂, e₂⟩ := reduction_op_of_related (t := sM (fun j => (y j).1) ς.p ς.o r.a (M := P v) fun j t => ((y j).2.2 t).1) (L.mono fun j L => by rw [sheetMatrix_eq, sheetMatrix_eq]; exact L.2.1) q₂
  let B : Mat (ConstantFieldFamily K) ((FrameProductIndex v).mul (BranchTransferAuxiliary ς.p ς.o r.a)) ((FrameProductIndex v).mul (BranchTransferAuxiliary ς.p ς.o r.a)) := fun j => bm _ _ _ fun _ => kB (y j).2.1
  have p₃ : c.S.AsymptoticMatrixCondition B := qU (L.mono fun j L => by convert isUnit_localBlockMatrix (p := ς.p.e j) (a := r.a.e j) (o := ς.o.e j) fun _ => L.2.2.1)
  let u : GroupElementFamily₂ c fun _ => (Ax → ℕ) → Prop → Aj Ax n K := fun j b => ⟨1, fun x x' t E => if E then ((y j).2.2 t).2 b x x' else 0⟩
  have w : ∀ j, vi (rB ς.p r.a ς.o) (o1 c.Fx (aM v u)) j = bm _ _ _ fun t => dE br ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ affM v j fun b => ⟨1, ((y j).2.2 t).2 b⟩) 1 := fun j =>
    via_eq_blockMatrix_piecewiseBlock fun x x' t E => by
      have := congrFun₂ (kron_hom ((Pi.evalRingHom (fun _ => Aj Ax n K) E).comp (Pi.evalRingHom (fun _ => Prop → Aj Ax n K) t)) (1 : Matrix (c.Fx.ι j) _ _) (aM v u j)) x x'
      rw [Matrix.map_one _ (map_zero _) (map_one _), affM_map] at this
      refine this.trans ?_
      split_ifs with g
      · exact congrArg (fun z => (_ ⊗ₖ affM v j z) x x') (funext fun b => Aff.ext (Matrix.map_one _ rfl rfl) (Matrix.ext fun _ _ => if_pos g))
      · rw [affM_congr v j (g' := 1) fun b _ => Aff.ext (Matrix.map_one _ rfl rfl) (Matrix.ext fun _ _ => if_neg g), affM_one, one_kronecker_one]
  have p₄ := lw.qi_mul _ _ p₃ q₄
  obtain ⟨p₅, e₅⟩ := qC (θ' := ml (ml B (onM Ψ (onP v T))) (ml (sM 𝒥.D ς.p ς.o r.a (M := P v) fun j _ => tq v j (th j s i)) (vi (rB ς.p r.a ς.o) (o1 c.Fx (aM v u)))))
    (lw.qi_mul _ _ p₂ p₄) (L.mono fun j L => by
      simp only [ml, w, b, blockFamily_eq, sheetMatrix_eq, B, localBlockMatrix_mul]; exact congrArg _ (funext fun t => (L.2.2.2 t).2.1))
  have p₆ := (p₅.of_mul (.refl _)).2
  obtain ⟨p₇, p₈⟩ := p₆.of_mul (.refl _)
  have f := F _ _ _ u Z ⟨Ψ, V, fun j f x => ?_⟩ p₈ ?_
  · have e₃ := (qC (θ' := xi (fun j => (y j).1) ς.p ς.o r.a (FrameProductIndex v) a) (lw.qi_mul _ _ p₃ q₃) (L.mono fun j L => by
      simp only [xi_eq, B, blockMatrix_mul_eq]; exact congrArg _ (funext fun t => (L.2.2.2 t).1))).2
    rw [Sc.Ξ, dq, ← e₁, ← e₂]
    refine (((c.g.r.hD v).lip _).1.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul, e₃, lw.op_mul _ _ p₃ q₃, e, ← lw.op_mul _ _ p₃ q₄, ← lw.op_mul _ _ p₂ p₄, ← e₅, lw.op_mul _ _ p₄ p₆, (lw.op_iso _ p₄).1.dist_eq,
      lw.op_mul _ _ p₇ p₈, f]
    exact d
  · have : Ψ.ψ j x = (bm _ _ _ fun t (y y' : Unit × _) => 𝒥.Ψ j t x y.2 y'.2).submatrix (Equiv.punitProd _).symm (Equiv.punitProd _).symm := Matrix.ext fun y y' => by
      simpa [onM, via, blockFamily_eq] using congrFun₂ (congrFun (b (one _) (one _) fun j' _ _ => Function.update (0 : ∀ j, c.cov.S j) j x j') j) ((), y) ((), y')
    change _ * _ = _ * _
    simp only [this, rB, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, submatrix_mul_equiv, localBlockMatrix_mul]
    congr 2; funext t; ext1 y y'
    rw [diagonal_mul, mul_diagonal, mul_comm]
    by_cases g : br y.2 ↔ br y'.2
    · rw [g]
    · rw [show 𝒥.Ψ j t x _ _ = 0 from (𝒥.is j).2.2.2.2.1.blk t ⟨_, trivial⟩ _ _ g, zero_mul, zero_mul]
  obtain ⟨I, -, -, -, p, o, -⟩ := ς.ok
  filter_upwards [L, p, o, z, I.bd, IsSmallAgainst.pow c.τ_top one_lt_two (card c.V * 3 * 2 ^ (2 * k) + 1), c.Q_top.eventually_gt_atTop 0, (c.sc_top (i := 0) (by omega)).eventually_ge_atTop 2]
    with j L p o z g e Q Q' b l ⟨x, x'⟩ a
  have k0 : 0 < c.τ j ^ 2 := lt_of_lt_of_le (by positivity) e
  obtain ⟨α, rfl⟩ := a.ex
  refine branchRep_eq_zero_of_jetRep fun t E => nil_ker _ (t := 3 * pw v (2 * k - 1 - b) j) (y := fun u => auxiliaryJetCoordinate (c := c) K (m j / 2) u ^ pw v b j) (fun u => ?_) ?_ ?_
  · have : 2 ≤ m j := le_trans (by simpa [Rc.sc] using Q') z.1
    rw [← pow_mul, mul_left_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]
    exact thin_map_cone_of_exponents_le ⟨fun u => by rw [p]; exact Nat.le_mul_of_pos_left _ three_pos, fun i => by
      rw [o, ← mul_assoc, Pi.mul_apply, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)⟩ u
  · cases x'
    · simp [dl, u]
    · change (if E then _ else _) ∈ _
      split_ifs; exacts [(L.2.2.2 t).2.2 b l α _, zero_mem _]
  · have g : pw v (2 * k - 1 - b) j ≤ 2 ^ (2 * k) * c.Q j ^ (2 * k - 1 - b) := (Nat.pow_le_pow_left g.1.2 _).trans (by rw [mul_pow]; gcongr <;> omega)
    calc _ ≤ card c.V * (3 * (2 ^ (2 * k) * c.Q j ^ (2 * k - 1 - b))) := by gcongr
      _ = c.Q j ^ (2 * k - 1 - b) * (card c.V * 3 * 2 ^ (2 * k)) := by ring
      _ < _ := by gcongr; exact lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans e)

end TranscendenceDegreeOne.E.Tf
