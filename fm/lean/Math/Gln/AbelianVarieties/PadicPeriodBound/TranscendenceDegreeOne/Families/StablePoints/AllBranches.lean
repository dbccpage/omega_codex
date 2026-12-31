import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.StablePoints.FrobeniusOnJets

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Mq
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical MumfordTateTateForms.LU Lf
open JetModuleSystems.Vl hiding ex
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S (one)
open JetModuleSystems.UltrafilterModuleSystem hiding X
open MumfordTateTateForms.LG hiding mon
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S (deg_map)
open JetModuleSystems.S.Kv (le_one)

section
variable {n : ℕ} {Ax R α β γ ι : Type} [Fintype Ax] [DecidableEq Ax] [CommRing R] {p a : Ax → ℕ} {o : Fin n → ℕ} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq ι]
def cA : PS n R →+* GridJetAlgebra Ax n R := (Pi.constRingHom _ _).comp C
variable (R p a o β) in
def vH := blockMatrixHom (S' := GridJetAlgebra Ax n R) (S := R) (ch p a o) β
theorem allBranches_map_eq_via (t) : vH R β p a o t = via (ch p a o) t := rfl
variable (p a o) in
def cl (ω : β → GridJetAlgebra Ax n R) : Matrix (β × (ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) ((ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) R := fun y x => ch p a o (ω y.1) y.2 x
theorem via_cl (t : Matrix γ β (GridJetAlgebra Ax n R)) (ω) : via (ch p a o) t * cl p a o ω = cl p a o (t *ᵥ ω) := by
  ext y x; simp [via, cl, Matrix.mul_apply, sum_prod_type (α₁ := β), mulVec, dotProduct, Matrix.sum_apply]
theorem columnMatrix_mul_gridJetMatrix (ω : β → GridJetAlgebra Ax n R) (t) : cl p a o ω * ch p a o t = cl p a o (t • ω) := by
  ext y x; exact (congrFun₂ (map_mul (ch p a o) _ _).symm _ _).trans (by rw [mul_comm]; rfl)
variable (R a) in
def w0 (z : ExponentBox₅ p × ExponentBox₅ o) : Matrix ((ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) Unit R := fun y _ => if y.1 = z then 1 else 0
theorem mul_apply_eq_jetRepresentation (t : GridJetAlgebra Ax n R) (z y x) : (ch p a o t * w0 R a z) y x = jetMatrixRepresentation p o (t (y.2 ·)) y.1 z := by
  simp [Matrix.mul_apply, gridJetMatrix_apply, w0, sum_prod_type (α₂ := ExponentBox₅ a)]
theorem cl_w0 (ω : β → GridJetAlgebra Ax n R) (z y x) : (cl p a o ω * w0 R a z) y x = jetMatrixRepresentation p o (ω y.1 (y.2.2 ·)) y.2.1 z := mul_apply_eq_jetRepresentation _ z y.2 x
theorem gridJetMatrix_triangular (t : Matrix α β (PS n R)) : Tri (fun y => lex y.2.1.2) (fun y => lex y.2.1.2) (via (ch p a o) (t.map cA)) (t.map MvPowerSeries.constantCoeff ⊗ₖ 1) := fun y x => by
  have : via (ch p a o) (t.map cA) y x = if y.2.2 = x.2.2 ∧ y.2.1.1 = x.2.1.1 ∧ mon x.2.1.2 ≤ mon y.2.1.2 then MvPowerSeries.coeff (mon y.2.1.2 - mon x.2.1.2) (t y.1 x.1) else 0 := by
    simp [via, gridJetMatrix_apply, cA, jetRepresentation_C, one_apply, jm, MvPowerSeries.coeff_mul_monomial, ite_and]
    split_ifs <;> rfl
  rw [this]
  refine ⟨fun l => if_neg fun h => (lex_le h.2.2).not_gt l, ?_⟩
  by_cases h : y.2.1.2 = x.2.1.2 <;> simp [lex_inj, h, one_apply, Prod.ext_iff, and_comm]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {ι κ M : ExponentialSizeIndexSets c.b} {j : ℕ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] (D : c.NodeFrameData j R) {p a : Ax → ℕ} {o : Fin n → ℕ}
def eA : MvPolynomial c.V R →+* GridJetAlgebra Ax n R := Pi.ringHom D.ev
theorem branchEval_apply (P s) : eA D P s = D.ev s P := rfl
variable (p a o) in
def Y0 : PolynomialModuleStructure c.V R ((ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) := ⟨(ch p a o).comp (eA D), fun r => by
  ext y x; simp [gridJetMatrix_apply, branchEval_apply, NodeFrameData.ev, jetRepresentation_C, jetMulMatrix_C, algebraMap_matrix_apply, one_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl⟩
theorem Y_eq (β : Type) [Fintype β] [DecidableEq β] (P) : T0 β (Y0 D p a o) P = via (ch p a o) (eA D P • 1) := by rw [amplifiedModule_eq_kronecker, via_smul]; rfl
abbrev Gd (c : Cx A Φ K l k δ Ax) (j : ℕ) (R : Type) [CommRing R] := (c.IntegralFunctionSubring j → Matrix (c.β.ι j) (c.β.ι j) (GridJetAlgebra Ax n R)) × (c.β.ι j → PS n R)
structure Co (ρ : 𝓞 K →+* R) (G : Gd c j R) : Prop where
  hom : ∃ Ψ : c.IntegralFunctionSubring j →+* Matrix (c.β.ι j) (c.β.ι j) (GridJetAlgebra Ax n R), G.1 = Ψ
  y : ∀ P, G.1 (yS c j P) = eA D (P.map ρ) • 1
  h : G.1 (hS c j) = D.U.map cA * D.V.map cA
  fr : ∀ x, G.1 (fS j x) *ᵥ (cA ∘ G.2) = fun x' => cA (D.U x' x)
  blk : ∀ f x x', ¬(br x ↔ br x') → G.1 f x x' = 0
variable {D}
theorem co_of {κ ε ψ ω} (I : D.IsSplitFramedModule (c.IntegralFunctionSubring j) κ ε ψ ω) (f : R →+* R') : Co (D.map f) (f.comp κ) (fun u x x' s => mA f (ψ s u x x'), MvPowerSeries.map f ∘ ω) where
  hom := ⟨piRingEquiv.symm.toRingHom.comp (Pi.ringHom fun s => (mA f).mapMatrix.comp (ψ s)), rfl⟩
  y P := by
    ext1 x x'; funext s
    have : mA f (D.ev s (P.map κ)) = (D.map f).ev s (P.map (f.comp κ)) := by
      rw [← MvPolynomial.map_map]
      exact DFunLike.congr_fun (ringHom_ext (f := (mA f).comp (D.ev s)) (g := ((D.map f).ev s).comp (MvPolynomial.map f)) (by simp [NodeFrameData.ev])
        (by rintro (u | u) <;> simp [NodeFrameData.ev, NodeFrameData.pt, NodeFrameData.map])) _
    refine (congrArg (mA f <| · x x') (I.y s P _)).trans ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Pi.mul_apply, branchEval_apply, map_mul, this, one_apply, one_apply]
    split_ifs; exacts [by rw [map_one]; rfl, by rw [map_zero]; rfl]
  h := by
    ext1 x x'; funext s
    refine (congrArg (mA f <| · x x') (I.fr.1 s _)).trans ?_
    simp [Matrix.mul_apply, cA, NodeFrameData.map]
  fr x := by
    funext x' s
    simpa [mulVec, dotProduct, cA, NodeFrameData.map] using congrArg (mA f <| · x') (I.fr.2 s x (fr_mem j x))
  blk u x x' h := funext fun s => by simp [I.blk s u x x' h]
variable {ρ : 𝓞 K →+* R} {G : Gd c j R} (H : Co D ρ G)
include H
theorem Co.mul (f f') : via (ch p a o) (G.1 f) * via (ch p a o) (G.1 f') = via (ch p a o) (G.1 (f * f')) := by obtain ⟨Ψ, e⟩ := H.hom; rw [e, map_mul, via_mul]
theorem Co.pow (f m) : via (ch p a o) (G.1 f) ^ m = via (ch p a o) (G.1 (f ^ m)) := by obtain ⟨Ψ, e⟩ := H.hom; rw [e, map_pow, ← allBranches_map_eq_via, ← allBranches_map_eq_via, map_pow]
theorem Co.rel {f : c.IntegralFunctionSubring j} {P : c.β.ι j → _} (h : f.1 = ∑ x, c.yo j (P x) * c.cov.fr j x) :
    via (ch p a o) (G.1 f) = ∑ x, via (ch p a o) (G.1 (fS j x)) * T0 _ (Y0 D p a o) ((P x).map ρ) := by
  simp only [Y_eq, ← H.y, H.mul]
  obtain ⟨Ψ, e⟩ := H.hom
  simp only [e, ← allBranches_map_eq_via, ← map_sum]
  congr 2
  exact Subtype.ext (h.trans (by rw [AddSubmonoidClass.coe_finset_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _))
theorem Co.at {θ : Matrix (c.β.ι j) (c.β.ι j) _} (h : ∀ x, c.cov.h j * 1 * c.cov.fr j x = ∑ y, c.yo j (θ y x) * c.cov.fr j y) :
    via (ch p a o) (D.U.map cA) * via (ch p a o) (D.V.map cA) * via (ch p a o) (D.U.map cA) = via (ch p a o) (D.U.map cA) * atM (Y0 D p a o) (θ.map (MvPolynomial.map ρ)) := by
  rw [show atM (Y0 D p a o) _ = via (ch p a o) ((θ.map (MvPolynomial.map ρ)).map (eA D)) from rfl, ← via_mul, ← via_mul, ← via_mul, ← H.h]
  congr 1; ext1 y x
  obtain ⟨Ψ, e⟩ := H.hom
  have : hS c j * fS j x = ∑ y, yS c j (θ y x) * fS j y := Subtype.ext (by rw [AddSubmonoidClass.coe_finset_sum]; exact (congrArg (· * _) (mul_one _).symm).trans (h x))
  have := congrArg (fun f => (Ψ f *ᵥ (cA ∘ G.2)) y) this
  simp only [map_sum, map_mul, sum_mulVec, ← mulVec_mulVec] at this
  simp only [← e, H.fr, H.y, smul_mulVec, one_mulVec] at this
  exact this.trans ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
theorem Co.dg (f : Prop → GridJetAlgebra Ax n R) (t) : Commute (via (ch p a o) (diagonal fun b => f (br b))) (via (ch p a o) (G.1 t)) := by
  rw [Commute, SemiconjBy, ← via_mul, ← via_mul]; congr 1; ext1 b b'
  rw [diagonal_mul, mul_diagonal, mul_comm]
  by_cases h : br b ↔ br b'; exacts [by rw [propext h], by rw [H.blk _ _ _ h, zero_mul, zero_mul]]
theorem Co.commute_gridJet_product (t) : Commute (via (ch p a o) (D.U.map cA) * via (ch p a o) (D.V.map cA)) (via (ch p a o) (G.1 t)) := by
  rw [← via_mul, ← H.h, Commute, SemiconjBy, H.mul, H.mul, mul_comm t]
theorem Co.col (y x) : via (ch p a o) (D.U.map cA) y x = (via (ch p a o) (G.1 (fS j x.1)) * cl p a o (cA ∘ G.2)) y x.2 := by rw [via_cl, H.fr]; rfl
theorem Co.r₁ {x} {P : c.β.ι j → _} (h : c.cov.h j * 1 * c.cov.fr j x = ∑ y, c.yo j (P y) * c.cov.fr j y) : via (ch p a o) (G.1 (hS c j)) * via (ch p a o) (G.1 (fS j x)) =
    ∑ x, via (ch p a o) (G.1 (fS j x)) * T0 _ (Y0 D p a o) ((P x).map ρ) := by rw [mul_one] at h; rw [H.mul]; exact H.rel h
theorem Co.r₂ {d x} {P : c.β.ι j → _} (h : c.cov.h j * c.cov.fr j d * c.cov.fr j x = ∑ y, c.yo j (P y) * c.cov.fr j y) : via (ch p a o) (G.1 (hS c j)) * via (ch p a o) (G.1 (fS j x)) *
    via (ch p a o) (G.1 (fS j d)) = ∑ x, via (ch p a o) (G.1 (fS j x)) * T0 _ (Y0 D p a o) ((P x).map ρ) := by rw [mul_right_comm] at h; rw [H.mul, H.mul]; exact H.rel h
end
theorem via_Y {R α β : Type} [CommRing R] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (D : c.NodeFrameData j R) {p a o} (t : Matrix α β _) (P) :
    via (ch p a o) t * T0 β (Y0 D p a o) P = T0 α (Y0 D p a o) P * via (ch p a o) t := by rw [Y_eq, Y_eq, ← via_mul, ← via_mul]; simp
variable {F : ℕ → Type} [∀ j, Field (F j)] {S : UltrafilterModuleSystem c.b F CoverAuxTypeFamily} {D : ∀ j, c.NodeFrameData j (F j)} {p a : BoxSides c.b Ax} {o : BoxSides c.b (Fin n)} {e : BoxSides c.b c.V}
  {ρ : ∀ j, 𝓞 K →+* F j} {G : ∀ j, Gd c j (F j)}
variable (p o a) in
abbrev N0 := (p.ix.mul o.ix).mul a.ix
variable (p o a) in
abbrev vi (t : Mat (fun j => GridJetAlgebra Ax n (F j)) κ ι) : Mat F (κ.mul (N0 p a o)) (ι.mul (N0 p a o)) := fun j => via (ch _ _ _) (t j)
variable (p o) in
abbrev originIndex (j : ℕ) : ExponentBox₅ (p.e j) × ExponentBox₅ (o.e j) := (fun u => ⟨0, p.pos j u⟩, fun i => ⟨0, o.pos j i⟩)
variable (F p o a) in
abbrev W0 : Mat F (N0 p a o) (one c.b) := fun j => w0 _ _ (originIndex p o j)
variable (D p o a) in
abbrev GridModuleFamily : PolynomialModuleFamily F c.V (N0 p a o) := fun j => Y0 (D j) _ _ _
variable (F a) in
def GridPointsDistinct : Prop := ∀ᶠ j in c.UU, ∀ u, ∀ s < a.e j u, ∀ s' < a.e j u, (s : F j) = s' → s = s'
theorem quasiInvertible_of_constantCoeff {t : Mat (fun j => PS n (F j)) κ ι} (q : S.AsymptoticMatrixCondition fun j => (t j).map MvPowerSeries.constantCoeff) : S.AsymptoticMatrixCondition (vi p a o fun j => (t j).map cA) :=
  (lw S).quasiIso_triangular (ι := ι.mul (N0 p a o)) (κ := κ.mul (N0 p a o)) _ _ _ _ (qi1 q _) (.of_forall fun j => gridJetMatrix_triangular _)
theorem allBranches_matrix_admissible (f : Fil' p o a e) (d : GridPointsDistinct F a) : S.AsymptoticMatrixCondition (cyM (one c.b) e (GridModuleFamily D p a o) (W0 F p a o)) := by
  refine .left (.of_eq (f.mono fun j f => ?_)) ((f.and d).mono fun j ⟨f, d⟩ => ?_)
  · simp only [card_prod, card_pi, Fintype.card_fin, card_unit]
    rw [show ∏ u, e.e j u = _ from Fintype.prod_sum_type (e.e j)]; simp only [f.1, f.2, Finset.prod_mul_distrib]; ring
  obtain ⟨s, h⟩ := her (D j).y (D j).w f.2 d (z := originIndex p o j) ⟨Finsupp.ext fun _ => rfl, Finsupp.ext fun _ => rfl⟩ (fun x : (Unit × ExponentBox₅ (e.e j)) × Unit =>
    (fun u => x.1.2 (.inr u), fun i => (x.1.2 (.inl i)).cast (f.1 i))) (fun x x' h => Prod.ext (Prod.ext rfl (funext fun u => by
      rcases u with u | u; exacts [Fin.ext (congrArg (·.2 u : _ → ℕ) h), congrArg (·.1 u) h])) rfl) (t := fun y => cyM (one c.b) e (GridModuleFamily D p a o) (W0 F p a o) j ((), y)) fun x i => by
    refine (if_pos rfl).trans ((mul_apply_eq_jetRepresentation _ _ _ _).trans (congrArg (jetMatrixRepresentation _ _ · _ _) ?_))
    rw [branchEval_apply, NodeFrameData.ev, eval₂Hom_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
    simp only [map_pow]
    exact Fintype.prod_sum_type fun u : c.V => (D j).pt _ u ^ mon i.1.2 u
  exact ⟨fun x y => s x y.2, Eq.trans (by ext; simp [Matrix.mul_apply, sum_prod_type (α₁ := Unit)]) h⟩
theorem xi_app (j y x) : xi D p o a ι e j y x = if y.1 = x.1.1 then (cl (p.e j) (a.e j) (o.e j) (fun b => cA ((D j).U b x.1.2)) * (GridModuleFamily D p a o j (monomial (mon x.2) 1) * W0 F p a o j) : Matrix _ Unit (F j)) y.2 () else 0 := by
  rw [← Matrix.mul_assoc, show GridModuleFamily D p a o j _ = ch _ _ _ _ from rfl, columnMatrix_mul_gridJetMatrix, cl_w0, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, mul_comm (eA _ _ _), xi]; rfl
theorem xi_admissible (f : Fil' p o a e) (d : GridPointsDistinct F a) (q : S.AsymptoticMatrixCondition (vi (ι := c.β) (κ := c.β) p a o fun j => (D j).U.map cA)) (ι : ExponentialSizeIndexSets c.b) : S.AsymptoticMatrixCondition (xi D p o a ι e) :=
  (((((qi0 q ι).mul admissible_assocMatrix).mul (quasiIso_cyclic_of_one (allBranches_matrix_admissible (D := D) f d) (ι.mul c.β))).nr (θ' := fun j => xi D p o a ι e j * fM F _ j) (.of_eq (.of_forall fun j => by
    ext y x; rw [Vl.mul_functionMatrix, xi_app, MumfordTateTateForms.N.mul_functionMatrix, Matrix.mul_apply, Matrix.mul_apply]
    simp [cyc, sum_prod_type (α₁ := ι.ι j × c.β.ι j), one_apply, via, cl]))).of_mul (quasiIso_fstMatrix (S := S)).sim).1
variable (G p o a) in
abbrev BranchOperator (j : ℕ) (x : c.β.ι j) : Matrix ((BranchTransferAuxiliary p o a).ι j) ((BranchTransferAuxiliary p o a).ι j) (F j) := via (ch _ _ _) ((G j).1 (fS j x))
variable (D p o a) in
abbrev BranchModuleFamily : PolynomialModuleFamily F c.V (BranchTransferAuxiliary p o a) := fun j => T0 _ (Y0 (D j) _ _ _)
variable (G p o a) in
abbrev WW : Mat F (BranchTransferAuxiliary p o a) (one c.b) := fun j => cl _ _ _ (cA ∘ (G j).2) * W0 F p a o j
theorem cl_Y (ω : c.β.ι j → _) (P) : cl _ _ _ ω * GridModuleFamily D p a o j P = BranchModuleFamily D p a o j P * cl _ _ _ ω := by
  rw [Y_eq, via_cl, smul_mulVec, one_mulVec]; exact columnMatrix_mul_gridJetMatrix _ _
theorem xi_mul_eq_allBranches_matrix (H : Co (D j) (ρ j) (G j)) : xi D p o a ι e j * fM F _ j = cY ι e (BranchOperator p a o G) (BranchModuleFamily D p a o) (WW p a o G) j := by
  ext y x; rw [Vl.mul_functionMatrix, xi_app, coverCyclicMatrix_apply, ← H.fr, ← via_cl, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (cl _ _ _ _), cl_Y, Matrix.mul_assoc]
theorem op_allBranches_matrix_eq_op_xi (H : ∀ᶠ j in c.UU, Co (D j) (ρ j) (G j)) (q : S.AsymptoticMatrixCondition (xi D p o a ι e)) : S.AsymptoticMatrixCondition (cY ι e (BranchOperator p a o G) (BranchModuleFamily D p a o) (WW p a o G)) ∧
    ∀ y, S.op (cY ι e (BranchOperator p a o G) (BranchModuleFamily D p a o) (WW p a o G)) (S.cp 1 y) = S.op (xi D p o a ι e) y :=
  have := De.qC (q.mul quasiIso_fstMatrix) (H.mono fun _ => xi_mul_eq_allBranches_matrix)
  ⟨this.1, fun y => by rw [this.2, (lw S).op_mul _ _ q quasiIso_fstMatrix, op_fstMatrix_copies]⟩

end TranscendenceDegreeOne.E.Mq
