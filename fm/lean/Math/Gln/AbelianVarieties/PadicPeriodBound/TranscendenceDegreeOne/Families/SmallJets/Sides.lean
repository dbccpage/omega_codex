import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Reduction
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.SmallPowersEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ChangeOfCentreEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.GridValuesInModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FiniteType

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Pw
open MumfordTateTateForms.LU.S (Tiny Shows zi shiftedRename jt)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open X Cx Cx.Pt
namespace SB
section
variable {b : Base} {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem b R CoverAuxTypeFamily} {ι κ ν μ ι' κ' ν' : ExponentialSizeIndexSets b}
theorem equivMatrix_mul_apply {R α β γ : Type} [CommRing R] [Fintype β] (e : β ≃ γ) (t : Matrix β α R) (y x) : (mx R e * t) y x = t (e.symm y) x := by
  simp [mx, mul_apply, ← e.symm_apply_eq]
theorem mem_spanFamily_of_mem_span {𝒱 : RenamingMatrixPairSets R CoverAuxTypeFamily κ ι} {j g} {t : Matrix (κ.ι j) (ι.ι j) (R j)} (t') (e : t = t') (h : t' ∈ Submodule.span (R j) {θ | (g, θ) ∈ 𝒱 j}) : (g, t) ∈ 𝒱.sp j := e ▸ h
theorem copies_reindex₂ (E : IndexEquiv₂ κ ι) (ρ : RenamingFamily ν) (y) : S.cp ρ (om S E y) = om S (ι := κ.mul ν) (κ := ι.mul ν) (fun j => (E j).prodCongr (.refl _)) (S.cp ρ y) := by
  rw [← TX.op_copies_left (.equiv E)]; congr 1; funext j; ext x y; simp [mx, one_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl
def sw3 (α β γ : Type) : (α × β) × γ ≃ (α × γ) × β := ⟨fun a => ((a.1.1, a.2), a.1.2), fun a => ((a.1.1, a.2), a.1.2), fun _ => rfl, fun _ => rfl⟩
theorem spc {x : S.X (μ.mul ν)} {y} (h : S.IsDirectSumOfPieces x y) (ρ : RenamingFamily ι) (E : IndexEquiv₂ (μ.mul ι) κ) : S.IsDirectSumOfPieces (om S (ι := (μ.mul ν).mul ι) (κ := κ.mul ν)
    (fun j => (sw3 _ _ _).trans ((E j).prodCongr (.refl _))) (S.cp ρ x)) fun q => om S E (S.cp ρ (y q)) := by
  have e : blockDiagonalFamily (ν := ν) (fun j _ => mx (R j) (E j)) = fun j => mx _ ((E j).prodCongr (.refl (ν.ι j))) := by
    funext j; ext x y; simp [mx, blockDiagonal_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl
  have := (X.pl S).op (fun j _ => mx (R j) (E j)) _ _ ((X.pl S).swap ρ x y h) (e ▸ .equiv (ι := (μ.mul ι).mul ν) (κ := κ.mul ν) _)
  rw [e] at this
  rw [← reindex_reindex_trans (κ := (μ.mul ι).mul ν)]; exact this
theorem into_reindex {𝒱 : RenamingMatrixPairSets R CoverAuxTypeFamily κ ι} {x y} (h : S.Into 𝒱 x y) (E : IndexEquiv₂ ι ι') (E' : IndexEquiv₂ κ κ') :
    S.Into (RenamingMatrixPairSets.of fun j => {t | (1, t.submatrix (E' j) (E j)) ∈ 𝒱 j}) (om S E x) (om S E' y) := by
  have a : x = om S (fun j => (E j).symm) (S.ren 1 (om S E x)) := by
    rw [renaming_one_apply₂, reindex_reindex_trans]; simpa [om, Vl.functionMatrix_id₃, Function.id_def] using ((lw S).op_one x).symm
  have := (il S).conj 𝒱 1 1 _ _ _ y (.equiv _) (.equiv E') (a ▸ h)
  rw [renaming_one_apply₂] at this
  refine (il S).mono _ _ _ _ this (.of_forall fun j t m => Submodule.subset_span ⟨_, m.2, Prod.ext (by simpa using m.1.symm) (Matrix.ext fun y x => ?_)⟩)
  exact (Vl.mul_functionMatrix _ _ _ _).trans ((equivMatrix_mul_apply _ _ _ _).trans (by simp))
variable {V : Type} [Fintype V] [DecidableEq V]
theorem up_one (e : BoxSides b V) (u : S.X (ι.mul e.ix)) : S.op (upM ι e e (blk R e (Sd1 b V))) (S.cp 1 u) = u := by
  have q : S.AsymptoticMatrixCondition (upM ι e e (blk R e (Sd1 b V))) := up_iff.2 (.refl e)
  rw [(lw S).cp_one 1 (fun _ _ => ⟨0, one_pos⟩) u (.of_forall fun _ => by simp [Sd1]), ← (lw S).op_mul _ _ q (.mx (.of_forall fun _ _ _ h => congrArg Prod.fst h) q.sim.symm)]
  refine Eq.trans ?_ (((lw S).op_one _).trans (renaming_one_apply₂ u))
  congr 1; funext j; ext y x
  simp [Vl.mul_functionMatrix, upM, JetModuleSystems.blk, MvPolynomial.coeff_monomial, Vl.mon_inj, one_apply, Prod.ext_iff, ite_and, eq_comm]
end
section
variable {k n p : ℕ} [Fact p.Prime] {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {K V : Type} [Field K] [NumberField K] [Fintype V]
  {c : Rc A (cF K) k ℛ 𝒞} {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {o : Pw io r} {w : FixedPlaceWindow c.g.m o} {ι κ ν ν' μ : ExponentialSizeIndexSets c.b} {h : HullContext c V} (d : w.SmallJetsCondition)
theorem reduction_reindex (E : IndexEquiv₂ ι κ) (x) : w.D.red (om c.g.m.ms E x) = om w.S E (w.D.red x) := by
  have e : ∀ {T : ℕ → Type} [∀ j, CommRing (T j)] (f : ∀ j, (PadicFieldIntegerSubring (o.k j)).comap io →+* T j), (fun j => (mx _ (E j)).map (f j)) = fun j => mx (T j) (E j) := fun f => by
    funext j; ext; simp [mx, apply_ite (f j)]
  have := ((gradingProjectionStatement_holds w.D).op ι κ (fun j => mx _ (E j)) (e o.ρ ▸ .equiv E)).2 x
  rwa [e, e] at this
theorem reduction_copies_comm (ρ : RenamingFamily ν) (x : c.g.m.ms.X ι) : w.D.red (c.g.m.ms.cp ρ x) = w.S.cp ρ (w.D.red x) := (gradingProjectionStatement_holds w.D).cp _ _ ρ x
abbrev as (ν μ : ExponentialSizeIndexSets c.b) : IndexEquiv₂ ((one c.b).mul (ν.mul μ)) (((one c.b).mul ν).mul μ) := fun _ => (Equiv.prodAssoc _ _ _).symm
theorem pieces_bar_reindex (L : c.g.m.ms.ValLaws V) (ψ : ∀ j, μ.ι j → PolynomialModuleStructure V K (ν.ι j)) {y} (m : c.g.m.ms.Mod h.e y) :
    w.S.IsDirectSumOfPieces (om _ (as ν μ) ((w.wi d).bar h (ν := ν.mul μ) (fun j => TX.blockDiagonalModule (ψ j)) y)) fun q => (w.wi d).bar h (fun j => ψ j (q j)) y :=
  reduction_reindex (w := w) (as ν μ) _ ▸ (gradingProjectionStatement_holds w.D).pc _ _ _ _ (L.pc h.e ψ _ y (fun _ _ => rfl) m)
abbrev PolynomialPullbackFamily {P : Type} (ψ : PolynomialModuleFamily c.F.L P ν) (a : ∀ j, μ.ι j → V → MvPolynomial P K) : PolynomialModuleFamily c.F.L V (ν.mul μ) := fun j => TX.blockDiagonalModule fun q => (ψ j).comp (MvPolynomial.aeval (a j q))
theorem characterization_by_components {P : Type} (ψ : PolynomialModuleFamily c.F.L P ν) (a : ∀ j, μ.ι j → V → MvPolynomial P K) (j u y x) :
    (y.2 = x.2 → PolynomialPullbackFamily ψ a j (.X u) y x = ψ j (a j y.2 u) y.1 x.1) ∧ (y.2 ≠ x.2 → PolynomialPullbackFamily ψ a j (.X u) y x = 0) :=
  ⟨fun z => (blockDiagonal_apply _ _ _).trans ((if_pos z).trans (congrFun₂ (congrArg (ψ j) (MvPolynomial.aeval_X _ _)) _ _)), fun z => (blockDiagonal_apply _ _ _).trans (if_neg z)⟩
theorem pieces_bar_pull {P : Type} [Fintype P] (L : c.g.m.ms.ValLaws V) (ψ : PolynomialModuleFamily c.F.L P ν) (a : ∀ j, μ.ι j → V → MvPolynomial P K) {y} (m : c.g.m.ms.Mod h.e y) :
    w.S.IsDirectSumOfPieces (om _ (as ν μ) ((w.wi d).bar h (PolynomialPullbackFamily ψ a) y)) fun q => (w.wi d).bar h (pull (fun j => a j (q j)) ψ) y := pieces_bar_reindex d L _ m
theorem tri (Ξ : h.HullReadingLaws) (L : c.g.m.ms.ValLaws V) {N : ∀ j, (w.wi d).O j} (t : (w.wi d).Tm N) {Ψ : PolynomialModuleFamily c.F.L V ν} {Ψ' : PolynomialModuleFamily c.F.L V ν'} (F : IndexEquiv₂ ν' (ν.mul μ)) (D : IndexDegree μ)
    (i : ∀ᶠ j in c.UU, ∀ u, (∀ y x, ‖io (N j * Ψ j (.X u) y x)‖ ≤ 1) ∧ (∀ y x, ‖io (N j * Ψ' j (.X u) y x)‖ ≤ 1) ∧ ∀ y x, (D j (F j y).2 < D j (F j x).2 → Ψ' j (.X u) y x = 0) ∧
      (D j (F j y).2 = D j (F j x).2 → (F j y).2 = (F j x).2 ∧ o.rd j (io (N j * Ψ j (.X u) (F j y).1 (F j x).1)) = o.rd j (io (N j * Ψ' j (.X u) y x)))) {𝒯 y} (m : y ∈ h.Eqv 𝒯) :
    w.S.gr (ι := ((one c.b).mul ν).mul μ) (fun j a => D j a.2) 1 (om _ (ι := (one c.b).mul ν') (fun j => ((Equiv.refl _).prodCongr (F j)).trans (as ν μ j)) ((w.wi d).bar h Ψ' y)) =
      w.S.cp 1 ((w.wi d).bar h Ψ y) := by
  let Ψ₁ : PolynomialModuleFamily c.F.L V (ν.mul μ) := fun j => (reindexAlgEquiv K K (F j)).toAlgHom.comp (Ψ' j)
  have i₁ := SA.int d (Ψ := Ψ₁) t (i.mono fun j i u y x => (i u).2.1 _ _)
  have e₀ : ∀ j u (y x : ν.ι j × μ.ι j), TX.blockDiagonalModule (fun _ => Ψ j) (.X u) y x = if y.2 = x.2 then Ψ j (.X u) y.1 x.1 else 0 := fun _ _ _ _ => blockDiagonal_apply _ _ _
  have i₀ := SA.int d (ν := ν.mul μ) (Ψ := fun j => TX.blockDiagonalModule fun _ => Ψ j) t (i.mono fun j i u y x => by rw [e₀]; split_ifs; exacts [(i u).1 _ _, by simp])
  have a := Ξ.hom _ _ _ Ψ' Ψ₁ N _ _ (fun j => mx _ (F j)) 𝒯 (SA.int d t (i.mono fun j i u => (i u).2.1)) i₁ (.equiv F) (.of_forall fun j u => by
    ext y x; rw [equivMatrix_mul_apply, Vl.mul_functionMatrix]; simp [SA.rm, Ψ₁]) y m
  have g := Ξ.tri _ _ Ψ₁ _ N _ _ (fun j a => D j a.2) 𝒯 i₁ i₀ (i.mono fun j i u y x => by
    obtain ⟨y, rfl⟩ := (F j).surjective y
    obtain ⟨x, rfl⟩ := (F j).surjective x
    obtain ⟨a, b⟩ := (i u).2.2 y x
    refine ⟨fun l => by simp [SA.rm, Ψ₁, a l], ?_⟩
    rw [SA.rm, e₀]
    by_cases l : D j (F j y).2 = D j (F j x).2
    · rw [if_pos l, if_pos (b l).1, (b l).2]; simp [SA.rm, Ψ₁]
    · rw [if_neg l, if_neg fun z => l (by rw [z])]; simp) y m
  have e : om w.S (ι := (one c.b).mul ν') (κ := (one c.b).mul (ν.mul μ)) (fun j => (Equiv.refl _).prodCongr (F j)) ((w.wi d).bar h Ψ' y) = (w.wi d).bar h Ψ₁ y := by
    refine Eq.trans (congrArg (w.S.op · _) ?_) a
    funext j; ext y x; simp [mx, Prod.ext_iff]
  rw [← reindex_reindex_trans (κ := (one c.b).mul (ν.mul μ)), e, grading_reindex_comm (as ν μ) (d := fun j a => D j a.2.2) (.of_forall fun _ _ _ => .rfl), g]
  exact TX.eq_of_pieces_eq (pieces_bar_reindex d L _ m.2.1) ((X.pl _).cp 1 _) fun _ => (renaming_one_apply₂ _).symm
variable {I : Type} [Fintype I] [DecidableEq I] {j m m' : ℕ} {s t s' t' : Matrix I I ℂ_[p]}
variable (o j) in
def EqModPowAfterClearingPoles (m : ℕ) (s t : Matrix I I ℂ_[p]) : Prop := o.PadicMatrixCondition j ((p : ℂ_[p]) ^ m • s) ∧ o.PadicMatrixCondition j ((p : ℂ_[p]) ^ m • t) ∧ ((p : ℂ_[p]) ^ m • s).map (o.rd j) = ((p : ℂ_[p]) ^ m • t).map (o.rd j)
theorem EqModPowAfterClearingPoles.mul (a : EqModPowAfterClearingPoles o j m s t) (b : EqModPowAfterClearingPoles o j m' s' t') : EqModPowAfterClearingPoles o j (m + m') (s * s') (t * t') := by
  simp only [EqModPowAfterClearingPoles, pow_add, ← smul_mul_smul_comm]
  exact ⟨(a.1.mul b.1).1, (a.2.1.mul b.2.1).1, by rw [(a.1.mul b.1).2, (a.2.1.mul b.2.1).2, a.2.2, b.2.2]⟩
theorem EqModPowAfterClearingPoles.one (m) : EqModPowAfterClearingPoles o j m (1 : Matrix I I _) 1 :=
  have a : o.PadicMatrixCondition j ((p : ℂ_[p]) ^ m • (1 : Matrix I I ℂ_[p])) := fun y x => by
    rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs; exacts [mul_mem (pow_mem (natCast_mem _ _) _) (one_mem _), by simp]
  ⟨a, a, rfl⟩
theorem EqModPowAfterClearingPoles.mono (a : EqModPowAfterClearingPoles o j m s t) (l : m ≤ m') : EqModPowAfterClearingPoles o j m' s t := by simpa [l] using a.mul (.one (m' - m))
theorem related_monomial (f f' : MvPolynomial V K →+* Matrix I I ℂ_[p]) (wt : V → ℕ) (a : ∀ u, EqModPowAfterClearingPoles o j (wt u) (f (.X u)) (f' (.X u))) (x : V →₀ ℕ) :
    EqModPowAfterClearingPoles o j (∑ u, wt u * x u) (f (.monomial x 1)) (f' (.monomial x 1)) := by
  induction x using Finsupp.induction_linear with
  | zero => simpa using EqModPowAfterClearingPoles.one 0
  | add x y b c => simpa [mul_add, Finset.sum_add_distrib, ← map_mul] using b.mul c
  | single u i =>
    simp only [Finsupp.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← MvPolynomial.X_pow_eq_monomial, map_pow]
    induction i with
    | zero => simpa using EqModPowAfterClearingPoles.one 0
    | succ i b => simpa only [pow_succ, mul_add, mul_one] using b.mul (a u)
theorem related_monomial_module (Ψ : PolynomialModuleFamily c.F.L V ν) (f : MvPolynomial V K →+* Matrix (ν.ι j) (ν.ι j) ℂ_[p]) (wt : V → ℕ) (a : ∀ u, EqModPowAfterClearingPoles o j (wt u) ((Ψ j (.X u)).map io) (f (.X u))) (x : V →₀ ℕ) :
    EqModPowAfterClearingPoles o j (∑ u, wt u * x u) ((Ψ j (.monomial x 1)).map io) (f (.monomial x 1)) := related_monomial (io.mapMatrix.comp (Ψ j).toRingHom) f wt a x
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p} {Λ : π.Loc}
  {e : BoxSides c.b c.V} {ι : ExponentialSizeIndexSets c.b} {ψ : PolynomialModuleFamily c.toRc.F.L (Fin n) Λ.o.ix} (a : ∀ j, Λ.B.ι j → c.V → MvPolynomial (Fin n) K)
variable (ψ) in
abbrev PS' := PolynomialPullbackFamily (c := c.toRc) (ν := Λ.o.ix) (μ := Λ.B) ψ a
theorem Ψ_eq (J : IsJ (c := c.toRc) Λ.o ψ) (j u y x) : PS' ψ a j (.X u) y x = if y.2 = x.2 ∧ mon x.1 ≤ mon y.1 then (a j y.2 u).coeff (mon y.1 - mon x.1) else 0 := by
  by_cases z : y.2 = x.2
  · rw [(characterization_by_components _ _ _ _ _ _).1 z, SA.IsJ.eq J, jacquetMap_equivariant]; simp [z]
  · rw [(characterization_by_components _ _ _ _ _ _).2 z, if_neg fun v => z v.1]
variable (Λ ι) in
abbrev LocalIndexEquiv : IndexEquiv₂ (((one c.b).mul (Λ.o.ix.mul Λ.B)).mul ι) (Λ.I ι) := fun _ =>
  ⟨fun x => ((x.2, x.1.2.1), x.1.2.2), fun y => (((), y.1.2, y.2), y.1.1), fun _ => rfl, fun _ => rfl⟩
abbrev UnitProductSwapEquiv (ι ν : ExponentialSizeIndexSets c.b) : IndexEquiv₂ (((one c.b).mul ν).mul ι) (ι.mul ν) := fun _ => ⟨fun x => (x.2, x.1.2), fun y => (((), y.2), y.1), fun _ => rfl, fun _ => rfl⟩
abbrev wt (Λ : π.Loc) (j : ℕ) : c.V → ℕ := Sum.elim 0 fun _ => Λ.N j
theorem psi : ∀ᶠ j in c.UU, (∀ x, π.o.PadicMatrixCondition j (Λ.ψ j (c.cov.fr j x))) ∧ ∀ u, Λ.ψ j (c.cov.y j (.X u)) = blockDiagonal (fun q => jm (Λ.o.e j) (Λ.ctr j q u)) ∧
    ∀ q β, (p : ℂ_[p]) ^ wt Λ j u * MvPowerSeries.coeff β (Λ.ctr j q u) ∈ PadicFieldIntegerSubring (π.o.k j) := (Λ.eq.and π.ok).mono fun j b => by
  obtain ⟨a, b⟩ := b
  have t : ∀ f β, MvPowerSeries.coeff β (π.tay (j := j) f) ∈ PadicFieldIntegerSubring (π.o.k j) := fun f β => mem_admissible_iff.2 ⟨div_mem (mem_admissible_iff.1 (b.2.1 _)).1 (natCast_mem _ _),
    (c.X j).tay_int _ (std_of c) (fun f => (mem_admissible_iff.1 (b.2.1 f)).2) f β⟩
  refine ⟨fun x y z => ?_, fun u => ?_⟩
  · rw [show c.cov.fr j x = c.emM j (c.bS j ^ _ * (c.fr j).b (c.eβ j x).1 * c.aS j ^ _) from (((c.iso_eq j).2 _).2.2 x rfl).symm, ← c.embed_eq_embedHom, a.1, blockDiagonal_apply, jacquetMap_equivariant]; split_ifs; exacts [t _ _, zero_mem _, zero_mem _]
  rcases u with i | u
  · have y : π.tay ((c.X j).y i) = .C (π.φ j ((c.X j).y i)) + .X i := (c.X j).tay_y c.std.2.1 _ i
    refine ⟨?_, fun q β => by simpa [y, Loc.ctr] using t ((c.X j).y i) β⟩
    rw [← ((c.iso_eq j).2 (c.inM j ((c.X j).y i))).1 i rfl]
    refine ((congrArg _ (c.embed_eq_embedHom j _)).symm.trans (a.1 _)).trans (congrArg _ (funext fun q => ?_))
    rw [((c.X j).fixed _).2 (pol_le (coordinate_mem_polynomialSubring i)) _ (Λ.sh j q.1).2, y]; rfl
  · refine ⟨(a.2 u).1, fun q β => ?_⟩
    show _ * MvPowerSeries.coeff β (_ + _) ∈ _
    rw [map_add, mul_add, ← map_natCast MvPowerSeries.C, MvPowerSeries.coeff_C]
    refine add_mem ((a.2 u).2 β) (mul_mem (pow_mem (natCast_mem _ _) _) ?_)
    split_ifs; exacts [natCast_mem _ _, zero_mem _]
theorem whole (L : c.S.ValLaws c.V) (J : IsJ (c := c.toRc) Λ.o ψ) (x : ∀ᶠ j in c.UU, ∀ u, Λ.a.e j u = e.e j (Sum.inr u))
    (m : ∀ᶠ j in c.UU, ∀ q, Nr' π.io (π.r j) (Λ.o.e j) (Λ.ctr j q) (a j q)) (ρ : RenamingFamily ι) {y z} (M : c.S.Mod e y)
    (v : Λ.Val (e := e) (renamedCopies c.S (ι := ι.mul c.β) (fun j x => ρ j x.1) y) z) : z = om _ (LocalIndexEquiv Λ ι) (π.w.S.cp ρ (π.w.D.red (c.S.vl e (PS' ψ a) y))) := by
  let T := fun j => ∑ u, Λ.N j * Λ.a.e j u
  have Q := π.nearlyInvertible_small_prime_pow (ι := (Λ.I ι).mul (one c.b)) (m := T) (by
    simpa [Lil, T, Finset.sum_div] using tendsto_finset_sum Finset.univ fun u _ => SA.little_of_le_mul (c := c.toRc) (f := fun j => Λ.N j * Λ.a.e j u) (Λ.tame u) 1
      (.of_forall fun j => ⟨by positivity, by positivity, by rw [one_mul]; gcongr; linarith⟩))
  let e₁ : IndexEquiv₂ (Λ.I ι) ((Λ.I ι).mul (one c.b)) := fun _ => (Equiv.prodPUnit _).symm
  have i := into_reindex ((il _).tn (ν := ι.mul c.β) _ _ _ (fun j x => ρ j x.1) ρ ((gradingProjectionStatement_holds π.w.D).into _ _ _ _ _ (L.into e (PS' ψ a) y M))) (UnitProductSwapEquiv _ _) fun j => (LocalIndexEquiv Λ ι j).trans (e₁ j)
  rw [← reduction_copies_comm (c := c.toRc), ← reduction_reindex (c := c.toRc), ← reindex_reindex_trans, ← (lw _).op_one (om _ e₁ _), ← ((lw _).op_smul _ _ Q).2] at i
  have := (v.2 _ _).1 ⟨into_cancel Q i ((x.and (m.and (psi (Λ := Λ)))).mono fun j ⟨x, m, s⟩ t ⟨t₁, ω, w₁, w₂⟩ => ⟨t₁, rfl, fun i' i => ?_⟩), le_of_eq ?_⟩
  · rw [(lw _).cp_one 1 (fun _ => ()) z (.of_forall fun _ => rfl)] at this
    exact (((reindex_isometry_surjective e₁).1.1.injective this).trans (renaming_one_apply₂ _)).symm
  · have R := fun x' : ExponentBox₅ (e.e j) => (related_monomial_module (c := c.toRc) (o := π.o) (j := j) (PS' ψ a) ((Λ.ψ j).comp (c.cov.y j)) (wt Λ j) (fun u => by
      have : ∀ y x, ((p : ℂ_[p]) ^ wt Λ j u • Λ.ψ j (c.cov.y j (.X u))) y x ∈ PadicFieldIntegerSubring (π.o.k j) ∧ ‖π.io (p ^ wt Λ j u * PS' ψ a j (.X u) y x) -
          ((p : ℂ_[p]) ^ wt Λ j u • Λ.ψ j (c.cov.y j (.X u))) y x‖ ≤ ((p : ℝ) ^ π.r j)⁻¹ := fun y x => by
        rw [Matrix.smul_apply, (s.2 u).1, blockDiagonal_apply, jacquetMap_equivariant, Ψ_eq a J, ← ite_and, map_mul, map_pow, map_natCast, smul_eq_mul, ← mul_sub, norm_mul, SA.np]
        split_ifs
        exacts [⟨(s.2 u).2 _ _, (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ SA.p1))).trans (m _ u _ (SA.sub_lt _ _))⟩, by simp]
      have q := fun y x => residue_eq_of_norm_sub_le (this y x).1 ((π.o.fin j).2.2 _) (this y x).2
      simp only [map_mul, map_pow, map_natCast] at q
      exact ⟨fun y x => (q y x).1, fun y x => (this y x).1, Matrix.ext fun y x => (q y x).2⟩) (mon x')).mono (m' := T j) (by
        rw [show ∑ u, wt Λ j u * mon x' u = _ from Fintype.sum_sum_type _]
        simpa using Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ ((x' (Sum.inr u)).2.le.trans (x u).ge))
    by_cases z : i' = i.1
    · let w' := Λ.ψ j (c.cov.fr j i.2) *ᵥ ω ()
      have w₃ : ∀ y, w' y ∈ PadicFieldIntegerSubring (π.o.k j) := fun y => sum_mem fun _ _ => mul_mem (s.1 _ _ _) (w₁ _ _)
      let θ : _ → Matrix (Unit × _) (Unit × ExponentBox₅ (e.e j)) ((PadicFieldIntegerSubring (π.o.k j)).comap π.io) := fun y' y x =>
        ⟨p ^ T j * PS' ψ a j (.monomial (mon x.2) 1) y.2 y', by simpa using (R x.2).1 y.2 y'⟩
      refine mem_spanFamily_of_mem_span (∑ y', π.o.rd j (w' y') • (θ y').map (π.o.ρ j)) ?_
        (sum_mem fun y' _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      · ext y x
        obtain ⟨h₁, h₂⟩ := w₂ (((i', y.2.1), y.2.2), ()) (i, x.2)
        have e₂ := fun y' => congrFun₂ (R x.2).2.2 y.2 y'
        replace h₂ := h₂.trans (placeReduction_eq_projection _).symm
        dsimp only at h₁ h₂
        rw [if_pos z, mul_comm (c.cov.fr j _), map_mul, ← mulVec_mulVec] at h₁ h₂
        rw [Matrix.smul_mul, Matrix.one_mul]
        show _ * t.2 (((i', y.2.1), y.2.2), ()) (i, x.2) = _
        rw [h₂, ← placeReduction_prime_pow, ← placeReduction_mul (pow_mem (natCast_mem _ _) _) h₁, mulVec, dotProduct, Finset.mul_sum, Matrix.sum_apply]
        simp only [← mul_assoc]
        refine (placeReduction_sum fun y' => mul_mem ((R x.2).2.1 y.2 y') (w₃ y')).trans (Finset.sum_congr rfl fun y' _ => ?_)
        erw [placeReduction_mul ((R x.2).2.1 y.2 y') (w₃ y')]
        refine (mul_comm _ _).trans (congrArg _ ((e₂ y').symm.trans ?_))
        rw [Matrix.map_apply, Matrix.map_apply, SA.rho_eq_reduction_inclusion]; simp [θ]
      · refine ⟨1, θ y', ⟨rfl, fun y _ => if y = y' then p ^ T j else 0, ?_⟩, Prod.ext (by simp [z]) rfl⟩
        refine Matrix.ext fun y x => ?_
        dsimp only [submatrix_apply, id]
        rw [JetModuleSystems.cyc, if_pos (Subsingleton.elim (α := Unit) _ _), Matrix.mul_apply]
        refine (Finset.sum_eq_single y' (fun _ _ n => ?_) fun n => absurd (Finset.mem_univ _) n).trans ?_
        exacts [(congrArg _ (if_neg n)).trans (mul_zero _), (congrArg _ (if_pos rfl)).trans (mul_comm _ _)]
    · refine mem_spanFamily_of_mem_span 0 ?_ (zero_mem _)
      ext y x
      obtain ⟨h₁, h₂⟩ := w₂ (((i', y.2.1), y.2.2), ()) (i, x.2)
      replace h₂ := h₂.trans (placeReduction_eq_projection _).symm
      dsimp only at h₂
      rw [if_neg z, placeReduction_zero] at h₂
      rw [Matrix.smul_mul, Matrix.one_mul]
      exact (congrArg _ h₂).trans (mul_zero _)
  · have lc : ∀ {R : ℕ → Type} [∀ j, CommRing (R j)] (S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily) {ι ν} (ρ : RenamingFamily ν) (y : S.X ι), (S.cp ρ y).law = y.law := fun S ι _ ρ y => ((lw S).law (κ := ι) 1 1 ρ 0 1 y).2.2.1
    rw [Fil.mean, Fil.mean, law_op (.equiv _), law_op (.equiv _), lc, (((gradingProjectionStatement_holds π.w.D).lip _).2.1 _).2, (L.isVal e _ y M).2.1]
    rw [show (renamedCopies c.S (ι := ι.mul c.β) (fun j x => ρ j x.1) y).law = y.law from (law_op (S := c.S) (.equiv (UnitProductSwapEquiv (ι.mul c.β) e.ix)) _).trans (lc c.S _ y)]
def sE (e : BoxSides c.b c.V) (E : Fin n → Prop) : BoxSides c.b (Fin n) := ⟨fun j i => if E i then e.e j (Sum.inl i) else 1, fun j i => by split_ifs; exacts [e.pos _ _, one_pos],
  e.small.imp fun _ h => h.mono fun j h => le_trans (Real.log_le_log (Nat.cast_pos.2 (card_pos_iff.2 ⟨fun i => ⟨0, by beta_reduce; split_ifs; exacts [e.pos _ _, one_pos]⟩⟩)) (Nat.cast_le.2 (by
    simp only [card_pi, Fintype.card_fin]
    rw [show ∏ u, e.e j u = _ from Fintype.prod_sum_type _]
    exact (Finset.prod_le_prod' fun i _ => by split_ifs; exacts [le_rfl, e.pos _ _]).trans (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ => e.pos _ _))))) h⟩
theorem smallJets_auxiliary_step {h : HullContext c.toRc c.V} (Ξ : h.HullReadingLaws) (W : ∀ Λ : π.Loc, Λ.SidesAgreeExceptOrderOne e (fun _ => False) → ∀ ι u, Fam (ι := ι) e u → Λ.Val u (Λ.bar u)) : Λ.Brg e h := by
  intro d E ψ a t ι ρ 𝒯 u x J l m q y my eu f G
  obtain ⟨L⟩ := valAll _ _ _ c.S H_top c.V
  obtain ⟨χ, hχ, -⟩ := exists_whole_change_order (e := e) Λ (SdMul (sE e E) Λ.o)
  let Λ' : π.Loc := { Λ with o := SdMul (sE e E) Λ.o, ψ := χ, eq := hχ }
  have x' : Λ'.SidesAgreeExceptOrderOne e fun _ => False := ⟨x.1, x.2.mono fun j a => ⟨a.1, fun i => by
    change (sE e E).e j i * Λ.o.e j i = _
    rw [a.2]; by_cases w : E i <;> simp [w, sE]⟩⟩
  obtain ⟨ψ', J'⟩ := SA.ex_J (c := c.toRc) Λ'.o
  choose! a' ha using fun j q => SA.ex_nr (io := π.io) (L := Λ.N j) (r := π.r j) (Λ'.o.e j) (W := Λ.ctr j q)
  have U := fun {ν} (Ψ : PolynomialModuleFamily c.toRc.F.L c.V ν) => L.up e h.e t Ψ y q my.2.1
  have g := G Λ' (sE e E) (fun _ => .refl _) (fun _ => dd _ _) e u _ ⟨f, _, up_iff.2 (.refl e), (up_one e u).symm⟩ x' (W Λ' x' ι u f)
    (.inr (x.2.mono fun j a i l => by have := e.pos j (Sum.inl i); rw [a.2] at l; simp only [sE]; split_ifs at l ⊢ <;> omega))
    (.of_forall fun j => ⟨fun _ => ⟨rfl, fun _ => rfl⟩, isBoxDivision_boxDivMod, fun _ => rfl⟩)
  rw [whole (Λ := Λ') a' L J' (x.2.mono fun _ a => a.1) (m.mono fun j m q => ha j q (m q).1) ρ (U (PS' ψ a)).1 (z := Λ'.bar u) (by rw [← eu]; exact W Λ' x' ι u f), (U _).2] at g
  let F : IndexEquiv₂ (Λ'.o.ix.mul Λ.B) ((Λ.o.ix.mul Λ.B).mul (sE e E).ix) := fun j => ((dd _ _).prodCongr (.refl _)).trans (sw3 _ _ _)
  have T := tri d Ξ L (SA.tm d (N := SA.pL d Λ.N) l (.of_forall fun j => (SA.norm_prime_pow_eq_inv d j).ge)) (Ψ := PS' ψ a) (Ψ' := PS' (Λ := Λ') ψ' a') F (fun _ => lex) (m.mono fun j m u => by
    have b := fun q β l => SA.le1 ((m q).2 u β l) ((m q).1 u β).2 (SA.norm_prime_pow_eq_inv d j).le
    have b' := fun q β l => SA.le1 (ha j q (m q).1 u β l) ((m q).1 u β).2 (SA.norm_prime_pow_eq_inv d j).le
    refine ⟨fun y x => ?_, fun y x => ?_, fun y x => ⟨fun l => ?_, fun l => ⟨Vl.lex_inj.1 l, ?_⟩⟩⟩
    · rw [Ψ_eq a J]; split_ifs; exacts [b _ _ (SA.sub_lt _ _), by simp]
    · rw [Ψ_eq (Λ := Λ') a' J']; split_ifs; exacts [b' _ _ (SA.sub_lt _ _), by simp]
    · rw [Ψ_eq (Λ := Λ') a' J', if_neg fun z => l.not_ge (Vl.lex_le fun i => Nat.div_le_div_right (z.2 i))]
    · have z : ∀ i, (y.1 i : ℕ) = (F j y).1.1 i + Λ.o.e j i * (F j x).2 i ∧ (x.1 i : ℕ) = (F j x).1.1 i + Λ.o.e j i * (F j x).2 i := fun i =>
        ⟨Vl.lex_inj.1 l ▸ isBoxDivision_boxDivMod y.1 i, isBoxDivision_boxDivMod x.1 i⟩
      have z₁ : mon y.1 - mon x.1 = mon (F j y).1.1 - mon (F j x).1.1 := Finsupp.ext fun i => by
        show (y.1 i : ℕ) - x.1 i = (F j y).1.1 i - (F j x).1.1 i
        rw [(z i).1, (z i).2, Nat.add_sub_add_right]
      have z₂ : mon x.1 ≤ mon y.1 ↔ mon (F j x).1.1 ≤ mon (F j y).1.1 := forall_congr' fun i => by
        show (x.1 i : ℕ) ≤ y.1 i ↔ ((F j x).1.1 i : ℕ) ≤ (F j y).1.1 i
        rw [(z i).1, (z i).2, Nat.add_le_add_iff_right]
      rw [Ψ_eq a J, Ψ_eq (Λ := Λ') a' J']
      by_cases w : y.2 = x.2 ∧ mon x.1 ≤ mon y.1
      · rw [if_pos w, if_pos ⟨w.1, z₂.1 w.2⟩, ← z₁]
        exact SA.reduction_eq_of_near (mem_admissible_iff.1 (SA.pL d Λ.N j).2).2 (b' _ _ (SA.sub_lt _ _)) (ha j _ (m _).1 u _ (SA.sub_lt _ _)) ((m _).2 u _ (z₁ ▸ SA.sub_lt _ _))
      · rw [if_neg w, if_neg fun v => w ⟨v.1, z₂.2 v.2⟩]) my
  have P := TX.eq_of_pieces_eq (spc ((X.pl π.w.S).cp (ν := (sE e E).ix) 1 ((π.w.wi d).bar h (PS' ψ a) y)) ρ (LocalIndexEquiv Λ ι)) ((X.pl _).cp 1 (om _ (LocalIndexEquiv Λ ι) (π.w.S.cp ρ ((π.w.wi d).bar h (PS' ψ a) y))))
    fun _ => by erw [renaming_one_apply₂, renaming_one_apply₂]
  rw [← T, ← (lw _).grading_copies_compat (ι := ((one c.b).mul (Λ.o.ix.mul Λ.B)).mul (sE e E).ix) (fun _ a => lex a.2) (fun _ a => lex a.1.2) 1 1 ρ ρ (fb _) (fb _) (fun _ _ _ _ => .rfl) (fun _ _ _ => by simp),
    ← grading_reindex_comm (κ := (Λ.I ι).mul (sE e E).ix) _ (d' := fun _ a => lex a.2), copies_reindex₂, reindex_reindex_trans] at P
  swap; · exact .of_forall fun _ _ _ => .rfl
  rw [moduleCopies_injective (g.symm.trans ((congrArg _ (reindex_reindex_trans (LocalIndexEquiv Λ' ι) (eE (Λ' := Λ') (Λ := Λ) (t := sE e E) ι (fun _ => .refl _) fun _ => dd _ _) _)).trans P))]
  have := spc (pieces_bar_pull (h := h) d L ψ a my.2.1) ρ (UnitProductSwapEquiv ι _)
  rwa [copies_reindex₂, reindex_reindex_trans] at this
theorem smallJets_of_wholeJetsIsometricOnLow (W : WholeJetsIsometricOnLow) : SmallJetsStatement := fun k A dg 𝒮 𝒮₁ => (W k A dg 𝒮 𝒮₁).mono fun _ W _ _ _ _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ p _ π e l _ _ X =>
  smallJets_auxiliary_step X fun Λ x => (W _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ p π e Λ x.localData_fits_of_exact l).2.1 x
end SB
end TranscendenceDegreeOne.E
