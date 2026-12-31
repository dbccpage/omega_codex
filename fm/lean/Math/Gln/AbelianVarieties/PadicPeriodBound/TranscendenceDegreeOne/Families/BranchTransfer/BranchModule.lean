import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.BranchTransfer
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.SingleMatrix
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TilesAndValues
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.OperatorAlgebra
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.Sizes
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.CancellationEnv

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Tb
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
variable {R S N N' I : Type} [CommRing R] [Ring S] [Fintype N] [Fintype N'] [DecidableEq N] [DecidableEq N'] (ε : N' ↪ N)
def KeepsBranch (t : Matrix N N R) : Prop := ∀ x ∉ Set.range ε, ∀ y, t x (ε y) = 0 ∧ t (ε y) x = 0
variable {ε} {t : Matrix N N R}
theorem KeepsBranch.l (h : KeepsBranch ε t) : mx R ε * t.submatrix ε ε = t * mx R ε := by
  ext x y
  by_cases a : x ∈ Set.range ε
  · obtain ⟨x, rfl⟩ := a; simp [mul_apply, mx]
  · have : ∀ z, x ≠ ε z := fun z e => a ⟨z, e.symm⟩
    simp [mul_apply, mx, this, (h x a y).1]
theorem KeepsBranch.r (h : KeepsBranch ε t) : (mx R ε)ᵀ * t = t.submatrix ε ε * (mx R ε)ᵀ := by
  have : KeepsBranch ε tᵀ := fun x a y => (h x a y).symm
  simpa using congrArg transpose this.l.symm
theorem submatrix_eq_transpose_mul_mul (t : Matrix N N R) : t.submatrix ε ε = (mx R ε)ᵀ * t * mx R ε := by ext; simp [mul_apply, mx]
variable (ε) in
def subH (φ : S →+* Matrix N N R) (h : ∀ f, KeepsBranch ε (φ f)) : S →+* Matrix N' N' R where
  toFun f := (φ f).submatrix ε ε
  map_one' := by rw [map_one, submatrix_one_embedding]
  map_mul' f f' := by rw [map_mul, submatrix_eq_transpose_mul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← (h f').l, submatrix_eq_transpose_mul_mul (φ f)]; simp only [Matrix.mul_assoc]
  map_zero' := by rw [map_zero]; rfl
  map_add' f f' := by rw [map_add]; rfl
theorem unit_sub (h : ∀ x ∉ Set.range ε, ∀ y, t x y = (if x = y then 1 else 0) ∧ t y x = if y = x then 1 else 0) (u : IsUnit (t.submatrix ε ε)) : IsUnit t := by
  obtain ⟨u, e⟩ := u.exists_right_inv
  have k : KeepsBranch ε t := fun x a y => ⟨(h x a _).1.trans (if_neg fun e => a ⟨y, e.symm⟩), (h x a _).2.trans (if_neg fun e => a ⟨y, e⟩)⟩
  have q : t * (1 - mx R ε * (mx R ε)ᵀ) = 1 - mx R ε * (mx R ε)ᵀ := by
    have d : 1 - mx R ε * (mx R ε)ᵀ = diagonal fun x => if x ∈ Set.range ε then 0 else 1 := by
      ext x y
      by_cases a : x ∈ Set.range ε
      · obtain ⟨x, rfl⟩ := a
        have : (mx R ε * (mx R ε)ᵀ) (ε x) y = if y = ε x then 1 else 0 := by
          rw [mul_apply, Finset.sum_eq_single x (fun z _ n => by simp [mx, n.symm]) (by simp)]; simp [mx]
        rw [Matrix.sub_apply, this, one_apply, diagonal_apply, if_pos (Set.mem_range_self x), ite_self, if_congr eq_comm rfl rfl, sub_self]
      · have : ∀ z, x ≠ ε z := fun z e => a ⟨z, e.symm⟩
        simp [mul_apply, mx, this, one_apply, diagonal_apply, -Set.mem_range, a]
    rw [d]; ext x y
    rw [mul_diagonal, diagonal_apply]
    by_cases a : y ∈ Set.range ε
    · rw [if_pos a, mul_zero]; split_ifs with b b' <;> first | rfl | exact (b' (b ▸ a)).elim
    · rw [if_neg a, mul_one, (h y a x).2]; split_ifs with b b' <;> first | rfl | exact (a (b ▸ b')).elim
  refine .of_mul_eq_one (mx R ε * u * (mx R ε)ᵀ + (1 - mx R ε * (mx R ε)ᵀ)) ?_
  rw [mul_add, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← k.l, Matrix.mul_assoc _ _ u, e, Matrix.mul_one, add_sub_cancel]
theorem kronecker_one_functionMatrix [DecidableEq I] : (1 : Matrix I I R) ⊗ₖ mx R ε = mx R ((Function.Embedding.refl I).prodMap ε) := by
  ext ⟨i, q⟩ ⟨i', q'⟩; by_cases h : i = i' <;> simp [mx, h]
end
section
variable {n : ℕ} {Ax β R S : Type} [Fintype Ax] [DecidableEq Ax] [CommRing R] [Ring S] [Fintype β] [DecidableEq β] (p a : Ax → ℕ) (o : Fin n → ℕ)
theorem jetRepresentation_C (F : PS n R) (y x) : jetMatrixRepresentation p o (.C F) y x = if y.1 = x.1 then jm o F y.2 x.2 else 0 := by
  have : Vl.J (PS n R) p (.C F) = F • 1 := ((Vl.J (PS n R) p).commutes F).trans (Algebra.algebraMap_eq_smul_one F)
  change via (jH o) (Vl.J (PS n R) p (.C F)) y x = _
  rw [this, via_smul]; simp [one_apply, jH]
def bmH (Ψ : (Ax → ℕ) → S →+* Matrix β β (Aj Ax n R)) : S →+* Matrix (β × (ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) (β × (ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) R where
  toFun f y x := if y.2.2 = x.2.2 then jetMatrixRepresentation p o (Ψ (y.2.2 ·) f y.1 x.1) y.2.1 x.2.1 else 0
  map_one' := by
    ext ⟨y, y', s⟩ ⟨x, x', s'⟩
    by_cases h : y = x <;> by_cases e : s = s' <;> simp [one_apply, h, e]
  map_mul' f f' := by
    ext y x
    simp only [mul_apply, map_sum, map_mul, Matrix.sum_apply, sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs <;> simp
  map_zero' := by ext; simp
  map_add' f f' := by ext y x; by_cases e : y.2.2 = x.2.2 <;> simp [e]
theorem bmH_apply (Ψ : (Ax → ℕ) → S →+* Matrix β β (Aj Ax n R)) (f y x) :
    bmH p a o Ψ f y x = if y.2.2 = x.2.2 then jetMatrixRepresentation p o (Ψ (y.2.2 ·) f y.1 x.1) y.2.1 x.2.1 else 0 := rfl
theorem sum_mul_jetRep_eq_jetRep_mulVec (Ψ : (Ax → ℕ) → S →+* Matrix β β (Aj Ax n R)) (f) (w : (Ax → ℕ) → β → Aj Ax n R) (z y) :
    ∑ x, bmH p a o Ψ f y x * jetMatrixRepresentation p o (w (x.2.2 ·) x.1) x.2.1 z = jetMatrixRepresentation p o ((Ψ (y.2.2 ·) f *ᵥ w (y.2.2 ·)) y.1) y.2.1 z := by
  simp only [bmH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mulVec, dotProduct, mul_apply, map_sum, map_mul, Matrix.sum_apply, sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {i : ℕ} {D₀ : NodeJetData Φ K s.z} (𝒥 : BranchDataOverField r i D₀)
  {ι κ M : ExponentialSizeIndexSets c.b} (p : BoxSides c.b Ax) (o : BoxSides c.b (Fin n)) (a : BoxSides c.b Ax) {e e' : BoxSides c.b c.V}
def Ψa : c.cov.CoverModuleFamily (BranchTransferAuxiliary p o a) where
  ψ j := bmH _ _ _ (𝒥.Ψ j)
  lin j x := by
    ext ⟨y, y', s⟩ ⟨z, z', s'⟩
    rw [bmH_apply, (𝒥.is j).2.2.2.2.2, show (𝒥.D j).ev _ (.C x) = .C (.C x) from MvPolynomial.eval₂Hom_C _ _ _]
    have : jm (o.e j) (.C x) = x • 1 := jetHom_C _ x
    by_cases h : y = z <;> by_cases e : s = s' <;> simp [one_apply, h, e, jetRepresentation_C, this, Prod.ext_iff, ite_and]
abbrev z0 (j : ℕ) : ExponentBox₅ (p.e j) × ExponentBox₅ (o.e j) := (fun u => ⟨0, p.pos j u⟩, fun i => ⟨0, o.pos j i⟩)
theorem fr_ω (j t x P) : 𝒥.Ψ j t (c.cov.fr j x * c.cov.y j P) *ᵥ (MvPolynomial.C ∘ 𝒥.ω j) = fun y => .C ((𝒥.D j).U y x) * (𝒥.D j).ev t P := by
  have := (𝒥.is j).2.2.2.2.1.fr.2 t x trivial
  rw [map_mul, (𝒥.is j).2.2.2.2.2, Matrix.mul_smul, mul_one, smul_mulVec]
  exact (congrArg _ this).trans (funext fun _ => mul_comm _ _)
theorem cyc_xi (j) : (Ψa 𝒥 p o a).cyc ι e (μ := one c.b) (fun j z _ => jetMatrixRepresentation _ _ (.C (𝒥.ω j z.1)) z.2.1 (z0 p o j)) j = xi 𝒥.D p o a ι e j * mx K Prod.fst := by
  refine Matrix.ext fun y x => ?_
  rw [Vl.mul_functionMatrix, Cov.CoverModuleFamily.cyc, xi]
  have := sum_mul_jetRep_eq_jetRep_mulVec _ _ _ (𝒥.Ψ j) (c.cov.fr j x.1.1.2 * c.cov.y j (.monomial (mon x.1.2) 1)) (fun _ => MvPolynomial.C ∘ 𝒥.ω j) (z0 p o j) y.2
  rw [fr_ω] at this
  split_ifs; exacts [this, rfl]
variable {p o a}
theorem val_xi (q : ∀ ι, c.S.AsymptoticMatrixCondition (xi 𝒥.D p o a ι e)) : Full e (Ψa 𝒥 p o a) ∧ ∀ x, Fam (ι := ι) e x → c.bk.Val (Ψa 𝒥 p o a) x (c.S.op (xi 𝒥.D p o a ι e) x) := by
  have u : ∀ ι : ExponentialSizeIndexSets c.b, c.S.AsymptoticMatrixCondition (ι := ι.mul (one c.b)) (κ := ι) fun _ => mx K Prod.fst := fun ι =>
    lw.quasiIso_of_unit _ (fun _ => mx K fun a => (a, ())) (.of_forall fun _ => ⟨(Vl.functionMatrix_mul₂ _ _).trans functionMatrix_id₂, (Vl.functionMatrix_mul₂ _ _).trans functionMatrix_id₂⟩)
  have u' : ∀ ι : ExponentialSizeIndexSets c.b, c.S.AsymptoticMatrixCondition (κ := ι.mul (one c.b)) (ι := ι) fun _ => mx K fun a => (a, ()) := fun ι =>
    lw.quasiIso_of_unit _ (fun _ => mx K Prod.fst) (.of_forall fun _ => ⟨(Vl.functionMatrix_mul₂ _ _).trans functionMatrix_id₂, (Vl.functionMatrix_mul₂ _ _).trans functionMatrix_id₂⟩)
  have F := fun ι => qC ((q ι).mul (u _)) (.of_forall fun j => (cyc_xi 𝒥 p o a j).symm)
  refine ⟨⟨_, _, fun ι => (F ι).1⟩, fun x f => (c.bk.fam _ _ x _ f.1 (F ι).1 f.2.1 ?_).2 f⟩
  rw [(F ι).2, lw.op_mul _ _ (q ι) (u _), (lw.cp_one (ν := one c.b) 1 (fun _ => ()) x (.of_forall fun _ => rfl)).trans (congrArg _ (lw.rename_one₂ _ (.of_forall fun _ => rfl) x)), ← lw.op_mul _ _ (u _) (u' _)]
  simp only [Vl.functionMatrix_mul₂, functionMatrix_id₂, lw.op_one]
variable (p o a)
abbrev BranchIndex := (c.Gx.mul o.ix).mul (p.ix.mul a.ix)
def εb (j : ℕ) : (BranchIndex p o a).ι j ↪ (BranchTransferAuxiliary p o a).ι j := ⟨fun x => (𝒥.ι j x.1.1, (x.2.1, x.1.2), x.2.2), fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ h => by
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h ⊢; tauto⟩
theorem mem_εb (j x) : x ∈ Set.range (εb 𝒥 p o a j) ↔ br x.1 := ⟨fun ⟨y, e⟩ => ((𝒥.on j).1 _).2 ⟨y.1.1, congrArg Prod.fst e⟩, fun h =>
  let ⟨y, e⟩ := ((𝒥.on j).1 _).1 h; ⟨((y, x.2.1.2), x.2.1.1, x.2.2), Prod.ext e rfl⟩⟩
theorem Ψa_blk (j f x y) (h : ¬(br x.1 ↔ br y.1)) : (Ψa 𝒥 p o a).ψ j f x y = 0 := by
  have : 𝒥.Ψ j (x.2.2 ·) f x.1 y.1 = 0 := (𝒥.is j).2.2.2.2.1.blk _ ⟨f, trivial⟩ _ _ h
  refine (bmH_apply _ _ _ _ _ _ _).trans ?_
  rw [this]; simp
theorem psi_preserves_branch_part (j f) : KeepsBranch (εb 𝒥 p o a j) ((Ψa 𝒥 p o a).ψ j f) := fun x m y =>
  have b := (mem_εb 𝒥 p o a j _).1 ⟨y, rfl⟩
  have b' := mt (mem_εb 𝒥 p o a j _).2 m
  ⟨Ψa_blk _ _ _ _ _ _ _ _ fun e => b' (e.2 b), Ψa_blk _ _ _ _ _ _ _ _ fun e => b' (e.1 b)⟩
def Ψb : c.cov.CoverModuleFamily (BranchIndex p o a) where
  ψ j := subH _ _ (psi_preserves_branch_part 𝒥 p o a j)
  lin j x := (congrArg (submatrix · _ _) ((Ψa 𝒥 p o a).lin j x)).trans (by ext; simp [one_apply])
abbrev eb (ι : ExponentialSizeIndexSets c.b) (j : ℕ) : (ι.mul (BranchIndex p o a)).ι j ↪ (ι.mul (BranchTransferAuxiliary p o a)).ι j := (Function.Embedding.refl _).prodMap (εb 𝒥 p o a j)
theorem card_Nu (j) : card ((BranchTransferAuxiliary p o a).ι j) = c.d₀ * card ((BranchIndex p o a).ι j) := by
  rw [(card_β (one c.b) _ j).1]; simp only [card_prod]; ring
theorem card_Nu' (ι : ExponentialSizeIndexSets c.b) (j) : card ((ι.mul (BranchTransferAuxiliary p o a)).ι j) = c.d₀ * card ((ι.mul (BranchIndex p o a)).ι j) := by
  rw [card_prod, card_Nu, card_prod (ι.ι j)]; ring
theorem cm_Nu : SmallnessTransfers₂ (ι.mul (BranchTransferAuxiliary p o a)) (ι.mul (BranchIndex p o a)) := .of _ c.d_pos (.of_forall fun j => by rw [card_Nu']; exact (Nat.cast_mul _ _).le)
variable {p o a}
theorem le_eq (ε : ∀ j, κ.ι j ↪ ι.ι j) {y w Z} (L : c.S.MatrixCarriesInto (fun j => (mx K (ε j))ᵀ) Z w) (L' : c.S.MatrixCarriesInto (fun j => mx K (ε j)) y Z) (m : SmallnessTransfers₂ ι κ) (e : w.law = y.law) : y = w :=
  (lw.op_one y).symm.trans (((L.mul L' m).congr (.of_forall fun j => (transpose_indexMatrix_mul_self (ε j).injective).symm)).eq q1 (by rw [Fil.mean, Fil.mean, e]))
theorem part {x Z} (v : c.bk.Val (ι := ι) (e := e) (Ψa 𝒥 p o a) x Z) : c.S.gr (ι := ι.mul (BranchTransferAuxiliary p o a)) (fun _ y => if br y.2.1 then 1 else 0) 1 Z = Z ∧
    ∀ w, w.law = x.law → c.S.MatrixCarriesInto (fun j => (mx K (eb 𝒥 p o a ι j))ᵀ) Z w → c.S.MatrixCarriesInto (fun j => mx K (eb 𝒥 p o a ι j)) w Z := by
  refine ⟨(il.split _ _).2 (il.mono _ _ _ _ (c.bk.hom _ _ x Z Z v v) (.of_forall fun j t ⟨b, d, q⟩ => Submodule.subset_span
    ⟨b, diagonal fun y => d (if br y.1 then 1 else 0), fun f => ?_, ?_⟩)), fun w m L => ?_⟩
  · ext y z
    rw [diagonal_mul, mul_diagonal]
    by_cases u : br y.1 ↔ br z.1
    · simp only [u, mul_comm]
    · rw [Ψa_blk _ _ _ _ _ _ _ _ u, mul_zero, zero_mul]
  · refine q.symm.trans ?_
    rw [← diagonal_one, diagonal_kronecker_diagonal]; simp only [one_mul]; rfl
  · obtain ⟨y, v'⟩ := (c.bk.part _ (Ψb 𝒥 p o a) c.d₀ x Z v (.of_forall fun j => ⟨(card_Nu p o a j).le, _, _, fun f => (psi_preserves_branch_part 𝒥 p o a j f).r,
      fun f => (psi_preserves_branch_part 𝒥 p o a j f).l, transpose_indexMatrix_mul_self (εb 𝒥 p o a j).injective⟩)).1
    have L' : c.S.MatrixCarriesInto (fun j => mx K (eb 𝒥 p o a ι j)) y Z := UltrafilterModuleSystem.Into.one (c.bk.hom _ _ x y Z v' v)
      (.of_forall fun j => Submodule.subset_span ⟨_, fun f => (psi_preserves_branch_part 𝒥 p o a j f).l, kronecker_one_functionMatrix.symm⟩)
    rwa [← le_eq _ L L' (cm_Nu p o a) (m.trans (c.bk.into _ _ _ v').2.2.symm)]

end TranscendenceDegreeOne.E.Tb
