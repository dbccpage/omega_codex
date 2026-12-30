import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Square
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.Square.GridValues
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.ShearsAndPermutations

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open JetTheory (NameSampleSpace Ren coord iv nm)
theorem as_bd {R I N U : Type} [CommRing R] [Fintype I] [Fintype N] [Fintype U] [DecidableEq U] (t : Matrix (I × N) (I × N) R) :
    blockDiagonal (fun _ : U => t) * mx R (fun a : I × N × U => ((a.1, a.2.1), a.2.2)) =
      mx R (fun a : I × N × U => ((a.1, a.2.1), a.2.2)) * of fun a b : I × N × U => if a.2.2 = b.2.2 then t (a.1, a.2.1) (b.1, b.2.1) else 0 := Matrix.ext fun y x => by
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ((x.1, x.2.1), x.2.2) (fun _ _ p => mul_eq_zero_of_right _ (if_neg p)) (by simp),
    Finset.sum_eq_single (y.1.1, y.1.2, y.2) (fun _ _ p => mul_eq_zero_of_left (if_neg fun e => p (by rw [e])) _) (by simp)]
  simp [mx, blockDiagonal_apply]
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G) {ι ν μ : ExponentialSizeIndexSets b}
abbrev asL : Mat R ((ι.mul ν).mul μ) (ι.mul (ν.mul μ)) := fun _ => mx _ fun a => ((a.1, a.2.1), a.2.2)
abbrev asQ (ι ν μ : ExponentialSizeIndexSets b) (j : ℕ) : (ι.mul (ν.mul μ)).ι j ≃ ((ι.mul ν).mul μ).ι j := ⟨fun a => ((a.1, a.2.1), a.2.2), fun a => (a.1.1, a.1.2, a.2), fun _ => rfl, fun _ => rfl⟩
theorem q_asL : S.AsymptoticMatrixCondition (asL (ι := ι) (ν := ν) (μ := μ)) := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (asQ ι ν μ)
def blockRenameThenAct (t : Mat R (ι.mul ν) (ι.mul ν)) (ρ : Rg G μ) (z : S.X (ι.mul (ν.mul μ))) : S.X (ι.mul (ν.mul μ)) := S.op (ι := ι.mul (ν.mul μ)) (κ := ι.mul (ν.mul μ))
  (fun j a b => if a.2.2 = b.2.2 then t j (a.1, a.2.1) (b.1, b.2.1) else 0) (S.gr (ι := ι.mul (ν.mul μ)) (fun _ a => equivFin _ a.2.2) (fun j a => ρ j a.2.2) z)
variable {S} {t : Mat R (ι.mul ν) (ι.mul ν)} (i : S.AsymptoticMatrixCondition t) (ρ : Rg G μ)
include i
theorem assoc_blockRenameThenAct (z) : S.op asL (blockRenameThenAct S t ρ z) = S.op (blockDiagonalFamily fun j _ => t j) (S.gr (ι := (ι.mul ν).mul μ) (fun _ a => equivFin _ a.2) (fun j a => ρ j a.2) (S.op asL z)) := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  have q := (L.qi_bd fun j (_ : μ.ι j) => t j).2 (.of_forall fun _ => i)
  let T : Mat R (ι.mul (ν.mul μ)) (ι.mul (ν.mul μ)) := fun j a b => if a.2.2 = b.2.2 then t j (a.1, a.2.1) (b.1, b.2.1) else 0
  have e := UltrafilterModuleSystem.AreNearMatrices.of_eq (S := S) (ι := ι.mul (ν.mul μ)) (κ := (ι.mul ν).mul μ) (.of_forall fun j => as_bd (U := μ.ι j) (t j))
  have q₀ := q.mul (q_asL S)
  have q₁ : S.AsymptoticMatrixCondition T := (UltrafilterModuleSystem.AsymptoticMatrixCondition.of_mul (φ := asL) (q₀.nr e) (.refl _)).2
  have g := L.gr_op (ι := ι.mul (ν.mul μ)) (κ := (ι.mul ν).mul μ) (fun _ a => equivFin _ a.2.2) (fun _ a => equivFin _ a.2) (fun j a => ρ j a.2.2) (fun j a => ρ j a.2) asL asL
    (fun j a a' p => congrArg _ ((equivFin _).injective (Fin.ext p))) (fun j a a' p => congrArg _ ((equivFin _).injective (Fin.ext p))) (q_asL S)
    (.of_forall fun j => ⟨fun a b => by by_cases p : a = ((b.1, b.2.1), b.2.2) <;> simp [mx, p], fun a b p => by rw [of_not_not fun e => p (if_neg e)]⟩) z
  rw [g]
  exact ((L.op_mul _ _ (q_asL S) q₁ _).symm.trans (congrFun (L.op_nr _ _ q₀ e) _)).trans (L.op_mul _ _ q (q_asL S) _)
theorem pieces_blockRenameThenAct {z y} (p : S.IsDirectSumOfPieces (S.op asL z) y) : S.IsDirectSumOfPieces (S.op asL (blockRenameThenAct S t ρ z)) fun q => S.op t (S.ren (fun j => ρ j (q j)) (y q)) := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  have P := piecesStatement_of_moduleSystemLaws moduleSystemLawsStatement_holds _ _ _ S
  rw [assoc_blockRenameThenAct i]
  have a := P.gr (fun _ a => equivFin _ a.2) (fun j a => ρ j a.2) _ _ (fun j a a' p => congrArg _ ((equivFin _).injective (Fin.ext p))) p
  have a := P.op (fun j _ => t j) _ _ a ((L.qi_bd _).2 (.of_forall fun _ => i))
  refine (P.congr _ _ _ a).2 (.of_forall fun q => congrArg (S.op t) ?_)
  have := L.grading_rename_compat 0 1 (fun j => ρ j (q j)) 1 (y q) fun _ _ _ _ => rfl
  rw [L.rename_one₂ 1 (.of_forall fun _ => rfl), L.gr_zero] at this
  rw [this]
  refine congrFun (L.gr_congr _ _ _ _ (.of_forall fun j => ⟨fun _ _ => ?_, funext fun _ => ?_⟩) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl) _ <;> simp
theorem blockRenameThenAct_eq_self_iff {z y} (p : S.IsDirectSumOfPieces (S.op asL z) y) : blockRenameThenAct S t ρ z = z ↔ ∀ᶠ q in JetModuleSystems.most μ, S.op t (S.ren (fun j => ρ j (q j)) (y q)) = y q := by
  have P := piecesStatement_of_moduleSystemLaws moduleSystemLawsStatement_holds _ _ _ S
  exact ⟨fun e => (P.congr _ _ _ (pieces_blockRenameThenAct i ρ p)).1 (e.symm ▸ p), fun e => ((moduleSystemLawsStatement_holds _ _ _ S).op_iso _ (q_asL S)).1.1.injective (dist_le_zero.1
    ((P.le _ _ _ _ 0 (pieces_blockRenameThenAct i ρ p) p).1 (e.mono fun _ a => dist_le_zero.2 a)))⟩
theorem lipschitz_dist_blockRenameThenAct_le (z z') : dist (blockRenameThenAct S t ρ z) (blockRenameThenAct S t ρ z') ≤ dist z z' := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  have I := (L.op_iso _ (q_asL S (ι := ι) (ν := ν) (μ := μ))).1.1
  have J := (L.op_iso _ ((L.qi_bd fun j (_ : μ.ι j) => t j).2 (.of_forall fun _ => i))).1.1
  rw [← I.dist_eq (blockRenameThenAct S t ρ z), ← I.dist_eq z, assoc_blockRenameThenAct i ρ z, assoc_blockRenameThenAct i ρ z', J.dist_eq]
  exact ((L.gr_lip _ _).1.dist_le_mul _ _).trans_eq (one_mul _)
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
namespace Cx
section
variable {j : ℕ} {h h' : c.AffineMapsAtLevel j}
theorem isUnit_of_linearPart_eq_one (a : h.a = 1) : IsUnit h := ⟨⟨h, ⟨1, -h.b⟩, Aff.ext (by simp [a]) (by simp [a]), Aff.ext (by simp [a]) (by simp)⟩, rfl⟩
theorem tr_comm (R : Type) [CommRing R] (a : h.a = 1) (a' : h'.a = 1) : c.pm R h * c.pm R h' = c.pm R h' * c.pm R h :=
  permutationMatrix_conj (isUnit_of_linearPart_eq_one a) (Aff.ext (by simp [a, a']) (by simp [a, a', add_comm]))
abbrev pu (R : Type) [CommRing R] (h : c.AffineMapsAtLevel j) : Matrix (c.F₁.ι j) (c.F₁.ι j) R := c.pm R h ⊗ₖ (1 : Matrix Unit Unit R)
theorem map_kronecker_algebraMap_complex {ν : Type} (h : c.AffineMapsAtLevel j) (s : Matrix ν ν K) : (pu K h ⊗ₖ s).map (algebraMap K ℂ) = pu ℂ h ⊗ₖ s.map (algebraMap K ℂ) := by
  ext x y; simp [← permutationMatrix_map (algebraMap K ℂ)]
variable (c j) in
def trG (μ : ℕ) : Subgroup (c.AffineMapsAtLevel j)ˣ where
  carrier := {h | h.1.a = 1 ∧ ∀ x s, (μ : c.Zn j) ∣ h.1.b x s}
  one_mem' := ⟨rfl, fun _ _ => dvd_zero _⟩
  mul_mem' a b := ⟨by simp [a.1, b.1], fun x s => by simpa [a.1] using dvd_add (b.2 x s) (a.2 x s)⟩
  inv_mem' {h} a := by
    have p := congrArg Aff.a h.mul_inv
    have q := congrArg Aff.b h.mul_inv
    rw [Aff.mul_a, a.1, one_mul] at p
    rw [Aff.mul_b, a.1, Matrix.one_mul] at q
    exact ⟨p, fun x s => by rw [eq_neg_of_add_eq_zero_left q]; exact (a.2 x s).neg_right⟩
variable (c j) in
def puH (ν : Type) [Fintype ν] [DecidableEq ν] : (c.AffineMapsAtLevel j)ˣ × (Matrix ν ν K)ˣ →* Matrix (c.F₁.ι j × ν) (c.F₁.ι j × ν) K where
  toFun p := pu K p.1⁻¹.1 ⊗ₖ p.2.1
  map_one' := by simp [pu, pm_one]
  map_mul' p q := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← permutationMatrix_mul_of_isUnit (Units.isUnit _) (Units.isUnit _), one_mul, Prod.fst_mul, _root_.mul_inv_rev]; rfl
variable (c j) in
def puG (ν : Type) [Fintype ν] [DecidableEq ν] : (c.AffineMapsAtLevel j)ˣ × (Matrix ν ν K)ˣ →* CoverAuxTypeFamily j × (Matrix (c.F₁.ι j × ν) (c.F₁.ι j × ν) K)ˣ :=
  (1 : _ →* CoverAuxTypeFamily j).prod (puH c j ν).toHomUnits
theorem puG_eq {ν : Type} [Fintype ν] [DecidableEq ν] (p) : ((puG c j ν p).1, (puG c j ν p).2.1) = (1, pu K p.1⁻¹.1 ⊗ₖ p.2.1) := rfl
end
theorem fixedValues_matrix_admissible (h : ∀ j, c.AffineMapsAtLevel j) : c.S.AsymptoticMatrixCondition (ι := c.F₁) (κ := c.F₁) fun j => pu K (h j) := PeriodBoundConeSystems.IsQuasiIsomorphism₂.unit (.of_forall fun _ => (isUnit_permutationMatrix _).kronecker isUnit_one)
theorem value_unique₂ {ι ν : ExponentialSizeIndexSets c.b} {e : BoxSides c.b c.V} {Ψ : c.cov.CoverModuleFamily ν} {y z z'} (a : c.bk.Val (ι := ι) (e := e) Ψ y z) (a' : c.bk.Val Ψ y z') : z = z' :=
  dist_le_zero.1 ((c.bk.lip Ψ _ _ _ _ a a').1.trans (dist_self _).le)
variable [Fact l.Prime] {s : c.NodeClassWithJet} {o : BoxSides c.b (Fin n)} {x : Src} {t t' : Mat (fun _ => K) (JetIndexSet (one c.b) o) (JetIndexSet (one c.b) o)} {e : BoxSides c.b c.V}
theorem NodeClassWithJet.tr_mem (s : c.NodeClassWithJet) (x j σ) : PeriodBoundGradedLattices.unitOrOne₂ (s.tr x j σ) ∈ trG c j (x.2.2 j) := by
  refine ⟨congrArg _ (coe_toUnit_of_isUnit (isUnit_of_linearPart_eq_one rfl)), fun y u => ?_⟩
  rw [coe_toUnit_of_isUnit (isUnit_of_linearPart_eq_one rfl)]
  refine Finset.dvd_sum fun _ _ => Dvd.dvd.mul_left ((Finset.dvd_sum fun _ _ => ?_).trans (Matrix.sum_apply ..).symm.dvd) _
  rw [single_apply]; split_ifs
  exacts [dvd_mul_right _ _, dvd_zero _]
theorem NodeClassWithJet.IsSheetwiseShift.bd (i : s.IsSheetwiseShift o x 1 t) : ∀ᶠ j in c.UU, S₁ c.F₁ s.z o j * (t j).map (algebraMap K ℂ) =
    (blockDiagonal fun a : (c.Gx.mul o.ix).ι j => pu ℂ (s.tr x j a.1)) * S₁ c.F₁ s.z o j := i.mono fun j a => a.2.trans (congrArg (· * _) (Matrix.ext fun y y' => by
  have : jm (o.e j) (1 : PS n K) = 1 := (jH _).map_one
  rw [blockDiagonal_apply, of_apply, Pi.one_apply, one_apply, if_pos rfl, this, one_apply]
  by_cases p : y.2.1 = y'.2.1 <;> by_cases q : y.2.2 = y'.2.2 <;> simp [p, q, Prod.ext_iff (x := y.2)]))
theorem s_inj {j} {u u' : Matrix ((JetIndexSet (one c.b) o).ι j) ((JetIndexSet (one c.b) o).ι j) K}
    (h : S₁ c.F₁ s.z o j * u.map (algebraMap K ℂ) = S₁ c.F₁ s.z o j * u'.map (algebraMap K ℂ)) : u = u' :=
  Matrix.map_injective (algebraMap K ℂ).injective ((isUnit_one.kronecker (shS_unit s.mem o j)).mul_left_cancel h)
theorem NodeClassWithJet.IsSheetwiseShift.uniq (i : s.IsSheetwiseShift o x 1 t) (i' : s.IsSheetwiseShift o x 1 t') : ∀ᶠ j in c.UU, t j = t' j := (i.bd.and i'.bd).mono fun _ a => s_inj (a.1.trans a.2.symm)
theorem NodeClassWithJet.IsSheetwiseShift.qi (i : s.IsSheetwiseShift o x 1 t) : c.S.AsymptoticMatrixCondition t := PeriodBoundConeSystems.IsQuasiIsomorphism₂.unit (i.mono fun _ a => a.1)
theorem NodeClassWithJet.IsSheetwiseShift.comm (i : s.IsSheetwiseShift o x 1 t) : ∀ᶠ j in c.UU, ∀ h : c.AffineMapsAtLevel j, h.a = 1 → t j * pu K h ⊗ₖ 1 = pu K h ⊗ₖ 1 * t j := i.bd.mono fun j a h p => s_inj (s := s) (by
  have q : S₁ c.F₁ s.z o j * pu ℂ h ⊗ₖ 1 = pu ℂ h ⊗ₖ 1 * S₁ c.F₁ s.z o j := by simp only [← mul_kronecker_mul, one_mul, mul_one]
  rw [Matrix.map_mul, Matrix.map_mul, map_kronecker_algebraMap_complex, Matrix.map_one _ (map_zero _) (map_one _), ← mul_assoc, a, ← mul_assoc, q, mul_assoc, mul_assoc, a, q, ← mul_assoc, ← mul_assoc,
    kronecker_one, ← blockDiagonal_mul, ← blockDiagonal_mul]
  simp only [← mul_kronecker_mul, tr_comm ℂ p (h' := s.tr x j _) rfl])
theorem NodeClassWithJet.IsSheetwiseShift.dec (i : s.IsSheetwiseShift o x 1 t) {w Ψ} (J : IsJet s.z o w Ψ) : ∀ᶠ j in c.UU, ∃ E : c.Fx.ι j → Matrix ((c.Gx.mul o.ix).ι j) ((c.Gx.mul o.ix).ι j) K,
    t j = ∑ u, pu K (c.eF j u).1 ⊗ₖ E u ∧ ∀ u, E u * E u = E u ∧ Ψ.Hom Ψ j (E u) ∧ (c.eF j u ∈ trG c j (x.2.2 j) ∨ E u = 0) := by
  obtain ⟨D⟩ := nonempty_jetsOnAllBranches s.mem w
  filter_upwards [i.bd, (D.jet o).2 Ψ J] with j a b
  let d := fun (u : c.Fx.ι j) (σ : c.Gx.ι j) => if c.eF j u = PeriodBoundGradedLattices.unitOrOne₂ (s.tr x j σ) then (1 : ℂ) else 0
  obtain ⟨E, hE⟩ : ∃ E : c.Fx.ι j → Matrix ((c.Gx.mul o.ix).ι j) ((c.Gx.mul o.ix).ι j) K, ∀ u,
      Sh s.z o (1 : (c.X j).S) * (E u).map (algebraMap K ℂ) = diagonal (fun a : (c.Gx.mul o.ix).ι j => d u a.1) * Sh s.z o (1 : (c.X j).S) := ⟨fun u p q => t j ((u, ()), p) (((c.eF j).symm 1, ()), q), fun u => Matrix.ext fun p q => by
    have := congrFun₂ a ((u, ()), p) (((c.eF j).symm 1, ()), q)
    rw [one_kronecker_mul_apply, mul_one_kronecker_apply] at this
    refine this.trans (congrArg (fun M : Matrix ((c.Gx.mul o.ix).ι j) ((c.Gx.mul o.ix).ι j) ℂ => (M * Sh s.z o (1 : (c.X j).S)) p q) (Matrix.ext fun p q => ?_))
    simp [blockDiagonal_apply, diagonal_apply, d, pm, mx, Equiv.eq_symm_apply]⟩
  have inj : ∀ {u u' : Matrix ((c.Gx.mul o.ix).ι j) ((c.Gx.mul o.ix).ι j) K}, Sh s.z o 1 * u.map (algebraMap K ℂ) = Sh s.z o 1 * u'.map (algebraMap K ℂ) → u = u' :=
    fun h => Matrix.map_injective (algebraMap K ℂ).injective ((shS_unit s.mem o j).mul_left_cancel h)
  refine ⟨E, s_inj (s := s) (a.trans ?_), fun u => ⟨inj ?_, fun f => inj ?_, or_iff_not_imp_left.2 fun m => inj ?_⟩⟩
  · rw [← RingHom.mapMatrix_apply, map_sum, Finset.mul_sum]
    have k : ∀ u, pu ℂ (c.eF j u).1 ⊗ₖ diagonal (fun a : (c.Gx.mul o.ix).ι j => d u a.1) * S₁ c.F₁ s.z o j =
        S₁ c.F₁ s.z o j * (pu K (c.eF j u).1 ⊗ₖ E u).map (algebraMap K ℂ) := fun u => by
      rw [map_kronecker_algebraMap_complex, ← mul_kronecker_mul, ← mul_kronecker_mul, hE, mul_one, one_mul]
    refine .trans ?_ (Finset.sum_congr rfl fun u _ => k u)
    rw [← Finset.sum_mul]
    refine congrArg (· * _) (Matrix.ext fun y y' => ?_)
    rw [Matrix.sum_apply, Finset.sum_eq_single ((c.eF j).symm (PeriodBoundGradedLattices.unitOrOne₂ (s.tr x j y.2.1))) (fun u _ m => by
      rw [kroneckerMap_apply, diagonal_apply, show d u y.2.1 = 0 from if_neg fun e => m ((c.eF j).eq_symm_apply.2 e), ite_self, mul_zero]) (by simp)]
    simp [blockDiagonal_apply, diagonal_apply, d, coe_toUnit_of_isUnit (isUnit_of_linearPart_eq_one (h := s.tr x j y.2.1) rfl)]
  · rw [Matrix.map_mul, ← mul_assoc, hE, mul_assoc, hE, ← mul_assoc, diagonal_mul_diagonal]
    simp only [d, ite_zero_mul_ite_zero, and_self, one_mul]
  · rw [Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc, hE, b, D.one, mul_assoc, mul_assoc, hE, D.one, ← mul_assoc, ← mul_assoc]
    refine congrArg (· * _) (Matrix.ext fun p q => ?_)
    rw [diagonal_mul, mul_diagonal, via]
    by_cases e : p.1 = q.1
    · rw [e, mul_comm]
    · simp [diagonal_apply_ne _ e]
  · have : ∀ σ, d u σ = 0 := fun σ => if_neg fun e => m (by rw [e]; exact s.tr_mem x j σ)
    rw [hE, Matrix.map_zero _ (map_zero _), mul_zero]
    simp only [this, diagonal_zero, zero_mul]
theorem NodeClassWithJet.IsSheetwiseShift.fix (i : s.IsSheetwiseShift o x 1 t) {w Ψ} (J : IsJet s.z o w Ψ) {y : X₁ e} {z} (v : c.bk.Val Ψ y z) (f : ∀ h, IsTranslationByMultiples x.2.2 h → rightProductMap e h y = y) : c.S.op t z = z := by
  have L := moduleSystemLawsStatement_holds _ _ _ c.S
  have I := mapsIntoStatement_holds _ _ _ c.S
  let C : ∀ j, Subgroup (Matrix ((c.Gx.mul o.ix).ι j) ((c.Gx.mul o.ix).ι j) K)ˣ := fun j => (Submonoid.centralizer (Set.range (Ψ.ψ j))).units
  have st := I.stab (fun j => ((trG c j (x.2.2 j)).prod (C j)).map (puG c j _)) z fun γ => by
    choose p m e using fun j => (γ j).2
    have q : c.S.AsymptoticMatrixCondition (ι := JetIndexSet (one c.b) o) (κ := JetIndexSet (one c.b) o) fun j => (1 : Matrix (c.F₁.ι j) _ K) ⊗ₖ (p j).2.1 :=
      PeriodBoundConeSystems.IsQuasiIsomorphism₂.unit (.of_forall fun j => isUnit_one.kronecker (p j).2.isUnit)
    have a := I.eq _ _ _ 1 _ (c.bk.hom Ψ Ψ y z z v v) (.of_forall fun j => ⟨rfl, _, fun f => ((m j).2.1 _ ⟨f, rfl⟩).symm, rfl⟩) q le_rfl
    have b := (cst' Ψ _ y (c.bk.into Ψ _ _ v).1.1 (fixedValues_matrix_admissible fun j => (p j).1⁻¹.1)).2 z v
    rw [show o₂ c.S _ _ y = y from f _ (.of_forall fun j => (trG c j _).inv_mem (m j).1)] at b
    have e' := fun j => Prod.ext_iff.1 (e j ▸ puG_eq (p j) : ((γ j).1.1, (γ j).1.2.1) = _)
    rw [show (fun j => (γ j).1.1) = 1 from funext fun j => (e' j).1, show (fun j => (γ j).1.2.1) = fun j => pu K (p j).1⁻¹.1 ⊗ₖ 1 * (1 : Matrix (c.F₁.ι j) _ K) ⊗ₖ (p j).2.1 from
      funext fun j => by rw [← mul_kronecker_mul, one_mul, mul_one]; exact (e' j).2]
    exact (L.op_mul _ _ ((fixedValues_matrix_admissible _).kron1 _) q _).trans ((congrArg _ a).trans (value_unique₂ b v))
  refine (congrArg _ (L.rename_one₂ 1 (.of_forall fun _ => rfl) z).symm).trans (I.eq (fun j => {(1, t j)}) _ _ 1 t (I.mono _ _ _ _ st ((i.dec J).mono ?_)) (.of_forall fun _ => rfl) i.qi le_rfl)
  rintro j ⟨E, a, b⟩ _ rfl
  change t j ∈ Submodule.span K _
  rw [a]
  refine Submodule.sum_mem _ fun u _ => ?_
  obtain ⟨p, q, m | m⟩ := b u
  · have i : (1 - (E u + E u)) * (1 - (E u + E u)) = 1 := by simp only [mul_sub, sub_mul, mul_add, add_mul, p, one_mul, mul_one]; abel
    have k : 1 - (E u + E u) ∈ Submonoid.centralizer (Set.range (Ψ.ψ j)) := by
      rintro _ ⟨f, rfl⟩; simp only [mul_sub, sub_mul, mul_add, add_mul, q f, one_mul, mul_one]
    have : pu K (c.eF j u).1 ⊗ₖ E u = (2⁻¹ : K) • (pu K (c.eF j u).1 ⊗ₖ 1 - pu K (c.eF j u).1 ⊗ₖ (1 - (E u + E u))) := by
      refine Matrix.ext fun _ _ => ?_
      simp only [Matrix.smul_apply, Matrix.sub_apply, kroneckerMap_apply, Matrix.add_apply, smul_eq_mul]; ring
    rw [this]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span ⟨_, ⟨((c.eF j u)⁻¹, 1), ⟨(trG c j _).inv_mem m, (C j).one_mem⟩, rfl⟩, by rw [puG_eq, inv_inv, Units.val_one]⟩)
      (Submodule.subset_span ⟨_, ⟨((c.eF j u)⁻¹, ⟨_, _, i, i⟩), ⟨(trG c j _).inv_mem m, k, k⟩, rfl⟩, by rw [puG_eq, inv_inv]⟩))
  · rw [m, kronecker_zero]; exact zero_mem _
variable {W : Set Ax} {m m' h : ℕ → ℕ} (r : s.JetGridPresentation W m m' h) (N : c.PartialDegreeName c.V c.σU)
def NodeClassWithJet.JetGridPresentation.R (x : Src) (a : ℕ → Ax → ℕ) : Nam c.V c.σU := fun j ω α => col (c := c) x j ω • auxiliaryTransform (a j) (r.F j α)
abbrev NodeClassWithJet.JetGridPresentation.as : c.S.X r.I → c.S.X ((JetIndexSet (one c.b) r.o).mul r.a.ix) := c.S.op (asL (ι := c.F₁) (ν := c.Gx.mul r.o.ix) (μ := r.a.ix))
theorem NodeClassWithJet.JetGridPresentation.as_iso : Iso r.as := ((moduleSystemLawsStatement_holds _ _ _ c.S).op_iso _ (q_asL _)).1
def NodeClassWithJet.JetGridPresentation.mo (x : Src) (t : Mat (fun _ => K) (JetIndexSet (one c.b) r.o) (JetIndexSet (one c.b) r.o)) : c.S.X r.I → c.S.X r.I :=
  blockRenameThenAct c.S (ι := c.F₁) (ν := c.Gx.mul r.o.ix) (μ := r.a.ix) t fun j a => N.add (r.R x fun _ u => a u) j
theorem NodeClassWithJet.JetGridPresentation.mv_iff {u : X₁ e} {η} : r.ShiftMovesValuesAtMost N x u η ↔ ∃ t z, s.IsSheetwiseShift r.o x (M := one c.b) 1 t ∧ c.bk.Val r.Ψ u z ∧ dist (r.mo N x t z) z ≤ η := Iff.rfl
theorem NodeClassWithJet.JetGridPresentation.pieces_blockMove {t} (i : s.IsSheetwiseShift r.o x 1 t) {z y} (p : c.S.IsDirectSumOfPieces (r.as z) y) :
    c.S.IsDirectSumOfPieces (r.as (r.mo N x t z)) fun q => c.S.op t (c.S.ren (N.add (r.R x fun j u => q j u)) (y q)) := pieces_blockRenameThenAct i.qi _ p
theorem NodeClassWithJet.JetGridPresentation.move_eq_self_iff {t} (i : s.IsSheetwiseShift r.o x 1 t) {z y} (p : c.S.IsDirectSumOfPieces (r.as z) y) :
    r.mo N x t z = z ↔ ∀ᶠ q in JetModuleSystems.most r.a.ix, c.S.op t (c.S.ren (N.add (r.R x fun j u => q j u)) (y q)) = y q := blockRenameThenAct_eq_self_iff i.qi _ p
theorem NodeClassWithJet.JetGridPresentation.pc {y : X₁ e} {z} (v : c.bk.Val r.Ψ y z) : ∃ u, c.S.IsDirectSumOfPieces (r.as z) u ∧ ∀ᶠ q in JetModuleSystems.most r.a.ix, c.bk.Val (r.φ q) y (u q) :=
  c.bk.pc r.Ψ r.φ y z (fun q => (r.blk q).2) v
theorem NodeClassWithJet.JetGridPresentation.mv_zero {t} (i : s.IsSheetwiseShift r.o x 1 t) {y : X₁ e} {z} (v : c.bk.Val r.Ψ y z) : r.ShiftMovesValuesAtMost N x y 0 ↔ r.mo N x t z = z := by
  rw [r.mv_iff]
  refine ⟨fun ⟨t', z', i', v', d⟩ => ?_, fun e => ⟨t, z, i, v, dist_le_zero.2 e⟩⟩
  obtain rfl := value_unique₂ v v'
  obtain ⟨u, p, -⟩ := r.pc v
  exact (r.move_eq_self_iff N i p).2 (((r.move_eq_self_iff N i' p).1 (dist_le_zero.1 d)).mono fun q a => by
    rwa [(moduleSystemLawsStatement_holds _ _ _ c.S).op_nr _ _ i.qi (.of_eq (i.uniq i'))] at a)
theorem NodeClassWithJet.JetGridPresentation.lipschitz_dist_blockMove_le {t} (i : s.IsSheetwiseShift r.o x 1 t) (z z') : dist (r.mo N x t z) (r.mo N x t z') ≤ dist z z' := lipschitz_dist_blockRenameThenAct_le i.qi _ z z'
theorem NodeClassWithJet.JetGridPresentation.fr (d : c.DisjointNames N.I (Base (c := c))) (x a) : c.Fr N.I (r.R x a) := d.mono fun j d => ⟨_, fun ω ω' e => funext fun α => by
  have k : ∀ β i, nm β i ∈ Base (c := c) j → coord β i ω = coord β i ω' := fun β i m =>
    JetTheory.Vars.dependsOn_coord _ _ fun y p => e y (by rw [Finset.mem_singleton.1 p]; exact m)
  have a := k (c.μ () j) (c.nc j ((), Fin.ofNat _ x.2.1)) (by simp [Base])
  have b := k (c.μ' j) (c.nl j (.inr (Fin.ofNat _ x.2.1))) (by simp [Base])
  simp only [NodeClassWithJet.JetGridPresentation.R, col, sho, Rc.ξ, iv, a, b], d.symm⟩
theorem NodeClassWithJet.JetGridPresentation.fix (k : c.DisjointNames N.I (Base (c := c))) (d : Sid e m) (x) {𝒮} (E : 𝒮 = {y | Fam e y ∧ r.ShiftMovesValuesAtMost N x y 0}) (ne : 𝒮.Nonempty) :
    IsClosed 𝒮 ∧ IsClosedUnderAddSmul 𝒮 ∧ (∀ t, IsTranslationByMultiples 1 t → ∀ y ∈ 𝒮, rightProductMap e t y ∈ 𝒮) ∧
      ∀ y, Fam e y → (∀ t, IsTranslationByMultiples x.2.2 t → rightProductMap e t y = y) → (∀ R, c.Fr N.I R → c.S.ren (N.add R) y = y) → y ∈ 𝒮 := by
  subst E
  obtain ⟨y₀, f₀, t, z₀, i, h₀⟩ := ne
  have L := moduleSystemLawsStatement_holds _ _ _ c.S
  have P := piecesStatement_of_moduleSystemLaws moduleSystemLawsStatement_holds _ _ _ c.S
  have F := c.bk.cn c.F₁ e f₀.1
  have I := (L.op_iso _ i.qi).1
  have blk : ∀ y : X₁ e, Fam e y → (r.ShiftMovesValuesAtMost N x y 0 ↔ ∀ᶠ q in JetModuleSystems.most r.a.ix, ∃ u, c.bk.Val (r.φ q) y u ∧ c.S.op t (c.S.ren (N.add (r.R x fun j u => q j u)) u) = u) := fun y f => by
    obtain ⟨z, -, v, -⟩ := r.val d y y f f
    obtain ⟨u, p, a⟩ := r.pc v
    rw [r.mv_zero N i v, r.move_eq_self_iff N i p]
    exact ⟨fun b => (a.and b).mono fun q b => ⟨_, b⟩, fun b => (a.and b).mono fun q ⟨a, _, a', b⟩ => value_unique₂ a' a ▸ b⟩
  have sm : ∀ (a : ℝ≥0) (y : X₁ e), Fam e y ∧ r.ShiftMovesValuesAtMost N x y 0 → Fam e (a • y) ∧ r.ShiftMovesValuesAtMost N x (a • y) 0 := fun a y b => ⟨F.1.2.1 a y b.1, (blk _ (F.1.2.1 a y b.1)).2
    (((blk y b.1).1 b.2).mono fun q ⟨u, v, p⟩ => ⟨_, (c.bk.ren _ _ _ 1 a v).2, by rw [(L.rename_iso _).2.1, I.2.1, p]⟩)⟩
  refine ⟨isClosed_of_closure_subset fun y a => ?_, ⟨by simpa using sm 0 y₀ ⟨f₀, t, z₀, i, h₀⟩, sm, fun y a y' a' => ?_⟩, fun h b y a => ?_, fun y f a b => ⟨f, (blk y f).2 ?_⟩⟩
  · have f : Fam e y := F.2.closure_subset (closure_mono (fun _ b => b.1) a)
    obtain ⟨z, -, v, -⟩ := r.val d y y f f
    refine ⟨f, (r.mv_zero N i v).2 (dist_le_zero.1 (le_of_forall_pos_le_add fun ε p => ?_))⟩
    obtain ⟨y', a', b⟩ := Metric.mem_closure_iff.1 a (ε / 2) (half_pos p)
    obtain ⟨z', -, v', -⟩ := r.val d y' y' a'.1 a'.1
    have := r.lipschitz_dist_blockMove_le N i z z'
    rw [(r.mv_zero N i v').1 a'.2] at this
    linarith [dist_triangle_right (r.mo N x t z) z z', (c.bk.lip _ _ _ _ _ v v').1]
  · have f := F.1.2.2 y a.1 y' a'.1
    obtain ⟨z, z', v, v', b⟩ := r.val d y y' a.1 a'.1
    obtain ⟨_, -, v'', -⟩ := r.val d _ _ f f
    obtain rfl := (c.bk.lip _ _ _ _ _ v v').2 b _ v''
    obtain ⟨u, p, -⟩ := r.pc v
    obtain ⟨u', p', -⟩ := r.pc v'
    exact ⟨f, (r.mv_zero N i v'').2 ((r.move_eq_self_iff N i (r.as_iso.2.2 z z' ▸ (P.box _ _ _ _ 1 p p').1)).2
      ((((r.move_eq_self_iff N i p).1 ((r.mv_zero N i v).1 a.2)).and ((r.move_eq_self_iff N i p').1 ((r.mv_zero N i v').1 a'.2))).mono fun q b => by
        rw [(L.rename_iso _).2.2, I.2.2, b.1, b.2]))⟩
  · have f := (cst' r.Ψ _ y f₀.1 (fixedValues_matrix_admissible h)).1.2 a.1
    have q₁ := (fixedValues_matrix_admissible h).kron1 (c.Gx.mul r.o.ix)
    refine ⟨f, (blk _ f).2 (((blk y a.1).1 a.2).mono fun q ⟨u, v, p⟩ => ⟨_, (cst' _ _ y f₀.1 (fixedValues_matrix_admissible h)).2 u v, ?_⟩)⟩
    rw [o₁, L.rename_operator_comm _ _ q₁, ← L.op_mul _ _ i.qi q₁, ← L.op_nr _ _ (i.qi.mul q₁) (.of_eq ((i.comm.and b).mono fun j a => a.1 _ a.2.1)), L.op_mul _ _ q₁ i.qi, p]
  · obtain ⟨z, -, v, -⟩ := r.val d y y f f
    obtain ⟨u, -, p⟩ := r.pc v
    refine p.mono fun q v => ⟨_, v, ?_⟩
    have := (c.bk.ren _ _ _ (N.add (r.R x fun j u => q j u)) 1 v).1
    rw [b _ (r.fr N k x _)] at this
    rw [value_unique₂ this v, i.fix (r.blk q).1 v a]
end Cx
theorem fixed_families_of_move : FixedFamiliesOfMove := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N _ _ k d _ _ _ _ _ r x _ => r.fix N k.1 d x

end TranscendenceDegreeOne.E
