import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.BranchTransfer
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.ValuesOnModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TilesAndValues
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.ActionOnModularPoints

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
section
variable {n : ℕ} {Ax ι κ μ β β' β'' R R' : Type} [Fintype Ax] [DecidableEq Ax] [CommRing R] [CommRing R'] {p a : Ax → ℕ} {o : Fin n → ℕ}
theorem jetRep_map (f : R →+* R') (x : Aj Ax n R) : (jetMatrixRepresentation p o x).map f = jetMatrixRepresentation p o (mA f x) := Matrix.ext fun y z =>
  (congrFun₂ (jetMatrix_map₂ f o _) _ _).trans (congrArg (jm o · y.2 z.2) (congrFun₂ (Lf.cutOrCyclicModule_map (e := p) (MvPowerSeries.map f) false x) y.1 z.1))
variable (p o a) in
def xv (z : ExponentBox₅ p × ExponentBox₅ o) (t : (Ax → ℕ) → Matrix (κ × β) ι (Aj Ax n R)) : Matrix (κ × β × (ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) ι R := fun y x => jetMatrixRepresentation p o (t (y.2.2.2 ·) (y.1, y.2.1) x) y.2.2.1 z
variable (p o a) in
def bm (t : (Ax → ℕ) → Matrix (κ × β') (ι × β) (Aj Ax n R)) : Matrix (κ × β' × (ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) (ι × β × (ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) R := fun y x =>
  if y.2.2.2 = x.2.2.2 then jetMatrixRepresentation p o (t (y.2.2.2 ·) (y.1, y.2.1) (x.1, x.2.1)) y.2.2.1 x.2.2.1 else 0
theorem localColumnMatrix_map (f : R →+* R') (z) (t : (Ax → ℕ) → Matrix (κ × β) ι (Aj Ax n R)) : (xv p a o z t).map f = xv p a o z fun s => (t s).map (mA f) :=
  Matrix.ext fun _ _ => congrFun₂ (jetRep_map f _) _ _
theorem localBlockMatrix_map (f : R →+* R') (t : (Ax → ℕ) → Matrix (κ × β') (ι × β) (Aj Ax n R)) : (bm p a o t).map f = bm p a o fun s => (t s).map (mA f) :=
  Matrix.ext fun y x => by
    rw [map_apply, bm, bm]; split_ifs; exacts [congrFun₂ (jetRep_map f _) _ _, map_zero f]
variable [Fintype κ] [Fintype β'] (t' : (Ax → ℕ) → Matrix (μ × β'') (κ × β') (Aj Ax n R))
theorem blockMatrix_mul_eq (z) (t : (Ax → ℕ) → Matrix (κ × β') ι (Aj Ax n R)) : bm p a o t' * xv p a o z t = xv p a o z fun s => t' s * t s := by
  ext y x
  simp only [bm, xv, mul_apply, map_sum, map_mul, Matrix.sum_apply, sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem localBlockMatrix_mul (t : (Ax → ℕ) → Matrix (κ × β') (ι × β) (Aj Ax n R)) : bm p a o t' * bm p a o t = bm p a o fun s => t' s * t s := by
  ext y x
  simp only [bm, mul_apply, map_sum, map_mul, Matrix.sum_apply, sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split_ifs <;> simp
variable [DecidableEq κ] [DecidableEq β']
theorem localBlockMatrix_one : bm p a o (fun _ => (1 : Matrix (κ × β') (κ × β') (Aj Ax n R))) = 1 := by
  ext ⟨y, y', y'', s⟩ ⟨x, x', x'', s'⟩
  by_cases h : (y, y') = (x, x')
  · cases h; by_cases e : s = s' <;> simp [bm, e, one_apply]
  · rw [bm, one_apply_ne h, map_zero, one_apply_ne fun e => h (by cases e; rfl)]; simp
theorem isUnit_localBlockMatrix {t : (Ax → ℕ) → Matrix (κ × β') (κ × β') (Aj Ax n R)} (h : ∀ s, IsUnit (t s)) : IsUnit (bm p a o t) := by
  choose u e using fun s => (h s).exists_right_inv
  exact .of_mul_eq_one (bm p a o u) (by simp only [localBlockMatrix_mul, e, localBlockMatrix_one])
end
section
variable {S P β : Type} [CommRing S] [Fintype P] [DecidableEq P] [Fintype β] [DecidableEq β] (E : β → Prop)
def dE (τ τ' : Matrix P P S) : Matrix (P × β) (P × β) S := fun y x => if y.2 = x.2 then (if E x.2 then τ else τ') y.1 x.1 else 0
theorem mul_piecewiseBlock_apply {α : Type} (t : Matrix α (P × β) S) (τ τ' : Matrix P P S) (y) (x : P × β) : (t * dE E τ τ' : Matrix _ _ S) y x = ∑ z, t y (z, x.2) * (if E x.2 then τ else τ') z x.1 := by
  simp [dE, mul_apply, sum_prod_type]
theorem piecewiseDiagonal_mul_apply {α : Type} (t : Matrix (P × β) α S) (τ τ' : Matrix P P S) (y : P × β) (x) : (dE E τ τ' * t : Matrix _ _ S) y x = ∑ z, (if E y.2 then τ else τ') y.1 z * t (z, y.2) x := by
  simp [dE, mul_apply, sum_prod_type]
theorem piecewiseBlock_mul (τ τ' σ σ' : Matrix P P S) : dE E τ τ' * dE E σ σ' = dE E (τ * σ) (τ' * σ') := by
  ext y x; rw [mul_piecewiseBlock_apply]; by_cases h : y.2 = x.2 <;> by_cases e : E x.2 <;> simp [dE, h, e, mul_apply]
theorem piecewiseBlock_one : dE E (1 : Matrix P P S) 1 = 1 := by ext y x; by_cases h : y.2 = x.2 <;> simp [dE, h, one_apply, Prod.ext_iff]
theorem piecewiseDiagonal_comm {t : Matrix (P × β) (P × β) S} {G τ τ' : Matrix P P S} {f : Matrix β β S} (b : ∀ y x, ¬(E y.2 ↔ E x.2) → t y x = 0)
    (h : ∀ y x, E x.2 → t y x = f y.2 x.2 * G y.1 x.1) (e : τ * G = G * τ') : dE E τ 1 * t = t * dE E τ' 1 := by
  ext y x; rw [mul_piecewiseBlock_apply, piecewiseDiagonal_mul_apply]
  by_cases u : E y.2 ↔ E x.2
  · by_cases v : E x.2
    · have := congrArg (f y.2 x.2 * · y.1 x.1) e
      simp only [mul_apply, Finset.mul_sum] at this
      simp only [u, v, if_true, fun z => h (z, y.2) x v, fun z => h y (z, x.2) v, mul_left_comm _ (f _ _), mul_assoc, this]
    · simp [u, v, one_apply]
  · simp [fun z => b (z, y.2) x u, fun z => b y (z, x.2) u]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {ι κ M : ExponentialSizeIndexSets c.b} {p a : BoxSides c.b Ax} {o : BoxSides c.b (Fin n)} {j : ℕ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] (D : c.NodeFrameData j R) (f : R →+* R')
theorem pt_map (s u) : mA f (D.pt s u) = (D.map f).pt s u := by cases u <;> simp [NodeFrameData.pt, NodeFrameData.map]
theorem ev_mon (s m) : D.ev s (.monomial m 1) = m.prod fun u i => D.pt s u ^ i := by simp [NodeFrameData.ev]
def xI (ι : Type) (e : c.V → ℕ) (s : Ax → ℕ) : Matrix (ι × c.β.ι j) ((ι × c.β.ι j) × ExponentBox₅ e) (Aj Ax n R) := fun y x =>
  if y.1 = x.1.1 then .C (D.U y.2 x.1.2) * (mon x.2).prod fun u i => D.pt s u ^ i else 0
def sI {P : Type} (τ : Matrix P P (Aj Ax n R)) : Matrix ((c.Fx.ι j × P) × c.β.ι j) ((c.Fx.ι j × P) × c.β.ι j) (Aj Ax n R) := fun y x =>
  .C (D.e ((c.eF j x.1.1)⁻¹ * c.eF j y.1.1) y.2 x.2) * (if br x.2 then τ else 1) y.1.2 x.1.2
theorem xI_map (ι e s) : (xI D ι e s).map (mA f) = xI (D.map f) ι e s := by
  ext1 y x; simp only [xI, map_apply, ← pt_map]; split_ifs <;> simp [NodeFrameData.map, Finsupp.prod]
theorem sheetInclusion_map {P : Type} (τ : Matrix P P _) : (sI D τ).map (mA f) = sI (D.map f) (τ.map (mA f)) := by
  ext1 y x; simp only [sI, map_apply]; split_ifs <;> simp [NodeFrameData.map, one_apply, apply_ite (mA (Ax := Ax) (n := n) f)]
theorem sheetInclusion_mul_piecewiseDiagonal {P : Type} [Fintype P] (τ τ' : Matrix P P _) : sI D τ * dE br ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ τ') 1 = sI D (τ * τ') := by
  ext1 y x; rw [mul_piecewiseBlock_apply]; by_cases h : br x.2 <;> simp [sI, h, one_apply, sum_prod_type, mul_apply, Finset.mul_sum, mul_assoc]
theorem map_wittJet {s : c.NodeClassWithJet} {W m m' h} (r : s.JetGridPresentation W m m' h) (t x) : WittVector.map (mA f) (bW r v D t x) = bW r v (D.map f) t x := by
  rw [bW, bW, ← RingHom.toIntAlgHom_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp [WittVector.map_teichmuller, pt_map]
end
section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] (D : ∀ j, c.NodeFrameData j (R j))
theorem blockFamily_eq (t) (j) : bk' (R := R) (ι := ι) (κ := κ) p o a t j = bm _ _ _ fun s y x => t j s y.1 x.1 y.2 x.2 := by ext; simp only [bk', bm]
theorem xi_eq (e) (j) : xi D p o a ι e j = xv _ _ _ (fun u => ⟨0, p.pos j u⟩, fun i => ⟨0, o.pos j i⟩) (xI (D j) _ _) := by
  ext y x; simp only [xi, xv, xI, ev_mon]; split_ifs <;> simp
theorem sheetMatrix_eq (τ) (j) : sM D p o a (M := M) τ j = bm _ _ _ fun s => sI (D j) (τ j s) := by
  rw [sM, blockFamily_eq]; congr; ext1; ext1; ext1; simp only [sI]; congr!
end
variable (v j) in
def ReducesProjectivelyTo {α β : Type} (t : Matrix β α K) (t' : Matrix β α (v j).k) : Prop :=
  ∃ θ : Matrix β α (𝓞 K) × 𝓞 K, ρq v j θ.2 ≠ 0 ∧ θ.1.map (algebraMap _ K) = (θ.2 : K) • t ∧ θ.1.map (ρq v j) = ρq v j θ.2 • t'
theorem reducesProjectivelyTo_of_local {α β : Type} [Fintype α] [Fintype β] (L : Lcl (K := K) (v j)) (t : Matrix β α L.O) : ReducesProjectivelyTo v j (t.map L.O.subtype) (t.map L.ρ) := by
  choose a b m e using fun z : β × α => (L.mem _).1 (t z.1 z.2).2
  have i : ∀ x : 𝓞 K, (x : K) ∈ L.O := fun x => (L.mem _).2 ⟨x, 1, fun h => (v j).max.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  have q : ∀ y x, ((a (y, x) * ∏ z ∈ Finset.univ.erase (y, x), b z : 𝓞 K) : K) = (∏ z, b z : 𝓞 K) * t y x := fun y x => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (y, x))]
    exact (map_mul (algebraMap _ K) _ _).trans ((congrArg (· * _) (e (y, x)).symm).trans ((mul_right_comm _ _ _).trans (congrArg (· * _) (map_mul (algebraMap (𝓞 K) K) _ _).symm)))
  refine ⟨(fun y x => a (y, x) * ∏ z ∈ Finset.univ.erase (y, x), b z, ∏ z, b z), ?_, Matrix.ext q, Matrix.ext fun y x => ?_⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun z _ h => m z (Ideal.Quotient.eq_zero_iff_mem.1 h)
  · exact (L.ρ_eq _ (i _)).symm.trans ((congrArg L.ρ (Subtype.ext (q y x) : _ = (⟨_, i _⟩ : L.O) * t y x)).trans (by rw [map_mul, L.ρ_eq]; rfl))
theorem admissible_scalar {F : ℕ → Type} [∀ j, Field (F j)] {S : UltrafilterModuleSystem c.b F CoverAuxTypeFamily} {t : Mat F κ ι} (q : S.AsymptoticMatrixCondition t) {u : ∀ j, F j} (h : ∀ᶠ j in c.UU, u j ≠ 0) : S.AsymptoticMatrixCondition fun j => u j • t j :=
  (qC (lw.qi_mul (fun j => u j • 1) _ (qU (h.mono fun j h => .of_mul_eq_one ((u j)⁻¹ • 1) (by simp [smul_smul, h]))) q) (.of_forall fun j => by simp)).1
theorem reduction_op_of_related {t : Mat (ConstantFieldFamily K) κ ι} {t' : Mat (fun j => (v j).k) κ ι} (h : ∀ᶠ j in c.UU, ReducesProjectivelyTo v j (t j) (t' j)) (q : (NodeModuleSystem v).AsymptoticMatrixCondition t') :
    c.S.AsymptoticMatrixCondition t ∧ ∀ x, c.red v (c.S.op t x) = (NodeModuleSystem v).op t' (c.red v x) := by
  obtain ⟨θ, h⟩ := Lf.exists_fun_eventually_of_eventually_exists h
  have u := admissible_scalar q (h.mono fun _ h => h.1)
  obtain ⟨a, a'⟩ := qC u (h.mono fun _ h => h.2.2.symm)
  obtain ⟨b, b'⟩ := (c.g.r.hD v).op _ _ _ a
  obtain ⟨d, d'⟩ := qC b (h.mono fun _ h => h.2.1)
  exact ⟨(lw.op_smul _ _ d).1, fun x => by rw [← (lw.op_smul _ _ d).2, d', ← (lw.op_smul _ _ u).2, ← a']; exact b' x⟩
theorem ev_all {I : ℕ → Type} [∀ j, Nonempty (I j)] {P : ∀ j, I j → Prop} (h : ∀ i : ∀ j, I j, ∀ᶠ j in c.UU, P j (i j)) : ∀ᶠ j in c.UU, ∀ i, P j i := by
  by_contra n
  obtain ⟨i, z⟩ := Lf.exists_fun_eventually_of_eventually_exists ((Ultrafilter.eventually_not.2 n).mono fun j => not_forall.1)
  exact ((h i).and z).exists.elim fun _ h => h.2 h.1
variable {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {N : c.PartialDegreeName c.V c.σU} {i : ℕ}
theorem fb : IsConstantOnFibres (dB p o r.a ι) (ρB p o r N i ι) := fun j x x' e => by
  have z : ∀ {a b : ℕ} {P Q : Prop}, (2 * a + if P then 1 else 0) = (2 * b + if Q then 1 else 0) → a = b ∧ (P ↔ Q) := fun e => by
    split_ifs at e <;> first | omega | exact ⟨by omega, by simp [*]⟩
  have a : x.2.2.2 = x'.2.2.2 := Equiv.injective _ (Fin.ext (z e).1)
  simp only [ρB, a, (z e).2]
theorem fr_col (d : c.DisjointNames N.I (Base (c := c))) (F : ℕ → c.σU → PolynomialsIn c.V) : c.Fr N.I fun j ω α => Cx.col (c := c) (true, i, 1) j ω • F j α := d.mono fun j d =>
  ⟨_, fun _ _ e => by
    simp only [Cx.col, Rc.ξ, cond, JetTheory.iv, JetTheory.coord, e _ (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ((), Fin.ofNat _ i)))))], d.symm⟩
theorem add_congr {R R' : Nam c.V c.σU} (e : R j = R' j) : N.add R j = N.add R' j := by rw [PartialDegreeName.add, PartialDegreeName.add, e]
def kp (I : Finset Name) : Subgroup Ren where
  carrier := {u | ∀ ω, ∀ x ∈ I, u.1 ω x = ω x}
  one_mem' _ _ _ := rfl
  mul_mem' a b ω x m := (a _ x m).trans (b ω x m)
  inv_mem' {u} a ω x m := (a _ x m).symm.trans (congrFun (u.1.apply_symm_apply ω) x)
theorem gr_base {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} (H : c.Nms c.V) (d : c.DisjointNames N.I (Base (c := c))) {z : S.X (ι.mul (BranchTransferAuxiliary p o r.a))} (e : S.gr (dB p o r.a ι) 1 z = z)
    (f : ∀ u, c.KeepsNames (Base (c := c)) u → S.ren u z = z) : S.gr (dB p o r.a ι) (ρB p o r N i ι) z = z := by
  haveI := (ι.mul (BranchTransferAuxiliary p o r.a)).ne
  refine S.gr_fix (fun j => kp (Base (c := c) j)) fb e (fun u => f _ (.of_forall fun j => (u j).2)) (ev_all fun x => ?_)
  have := fr_col (i := i) d fun j => r.AuxiliaryBranchFamily j ((x j).2.2.2 ·)
  filter_upwards [(H.add N _ _ this this).1, d] with j a d
  rw [ρB]; split_ifs
  · rw [add_congr (R' := fun j ω α => Cx.col (c := c) (true, i, 1) j ω • r.AuxiliaryBranchFamily j ((x j).2.2.2 ·) α) rfl]
    exact fun ω y m => a ω y (Finset.disjoint_right.1 d m)
  · exact one_mem _

end TranscendenceDegreeOne.E.Tf
