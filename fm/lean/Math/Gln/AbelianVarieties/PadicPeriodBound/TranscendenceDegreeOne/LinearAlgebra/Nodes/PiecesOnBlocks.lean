import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.ActionOnModularPoints
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.BlocksInterleaving
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.GridValues
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.AlmostDirectSums

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.NodeJetData
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems JetModuleSystems.S Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
open JetModuleSystems.UltrafilterModuleSystem (sM bM quasiInvertible_shiftMatrix quasiInvertible_blockFamily)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {k V : Type} [CommRing k] [Fintype V] [DecidableEq V]
theorem lucas {q i r e r' : ℕ} [Fact q.Prime] [CharP k q] (s : ℕ) (l : r' < q ^ i) :
    ((r + q ^ i * e).choose r' : k) * s ^ (r + q ^ i * e - r') = r.choose r' * s ^ (r - r') * s ^ e := by
  have d := (sub_dvd_pow_sub_pow (Polynomial.X ^ q ^ i + Polynomial.C (s : k)) (.C (s : k)) e).mul_left ((.X + .C (s : k)) ^ r)
  rw [add_sub_cancel_right, Polynomial.X_pow_dvd_iff] at d
  have z : (Polynomial.X + Polynomial.C (s : k)) ^ q ^ i = .X ^ q ^ i + .C (s : k) := by
    rw [add_pow_char_pow, ← map_pow, show (s : k) ^ q ^ i = s from map_natCast (iterateFrobenius k q i) s]
  have := d r' l
  rw [mul_sub, ← z, ← pow_mul, ← pow_add, ← map_pow, Polynomial.coeff_sub, Polynomial.coeff_mul_C, sub_eq_zero] at this
  simpa only [Polynomial.coeff_X_add_C_pow, mul_comm] using this
def auxiliaryTransform (s : V → k) : MvPolynomial V k →ₐ[k] MvPolynomial V k := aeval fun u => X u + C (s u)
def bc (s : V → k) (r e : V → ℕ) : k := ∏ u, ((e u).choose (r u) : k) * s u ^ (e u - r u)
theorem ev_sh (s : V → k) (e r : V →₀ ℕ) : eval s ((sh (monomial e 1)).coeff r) = bc s r e := by
  simp [sh_mon, eval_monomial, Finsupp.prod_fintype, bc, Finset.prod_mul_distrib]
theorem shift_eq_map_eval (s : V → k) (P) : auxiliaryTransform s P = MvPolynomial.map (eval s) (sh P) :=
  DFunLike.congr_fun (show (auxiliaryTransform s).toRingHom = (MvPolynomial.map (eval s)).comp sh.toRingHom from ringHom_ext (by simp [auxiliaryTransform, sh]) (by simp [auxiliaryTransform, sh])) P
end
variable {b : Base} {V : Type} [Fintype V]
theorem mod_red {R G R' G' O H : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] [∀ j, CommRing (R' j)] [∀ j, Group (G' j)] [∀ j, CommRing (O j)] [∀ j, Group (H j)]
    {S : UltrafilterModuleSystem b R G} {S' : UltrafilterModuleSystem b R' G'} {f : ∀ j, O j →+* R j} {f' : ∀ j, O j →+* R' j} {π : ∀ j, H j →* G j} {π' : ∀ j, H j →* G' j} (D : Dg S S' f f' π π')
    {ι : ExponentialSizeIndexSets b} {e : BoxSides b V} {u : S.X (ι.mul e.ix)} : S.Mod e u → S'.Mod e (D.red u) := fun ⟨r, n, h, t, s⟩ => ⟨r, n, h, t, fun i v l => by
  have c := (gradingProjectionStatement_holds D).cp _ r.ix 1 u
  simp only [Pi.one_apply, map_one] at c
  have z : ∀ {R : Type} [CommRing R] {j} (f : O j →+* R), (sM O ι n v i j).map f = truncatedMulMatrix _ _ (diagonal fun _ => X v ^ i j) := fun f => by
    ext; simp only [map_apply, truncatedMulMatrix, ← coeff_map, diagonal_apply, map_mul, map_monomial, apply_ite (MvPolynomial.map f), map_pow, map_X, map_zero, map_one]
  have z' : ∀ {R : ℕ → Type} [∀ j, CommRing (R j)] (f : ∀ j, O j →+* R j), (fun j => (bM O ι n e r j).map (f j)) = bM R ι n e r := fun f => by
    ext j; simp only [map_apply, upM, JetModuleSystems.blk, apply_ite (f j), ← coeff_map, map_mul, map_monomial, map_prod, map_pow, map_X, map_zero, map_one]
  have a := (gradingProjectionStatement_holds D).op _ _ (sM O ι n v i)
  have a' := (gradingProjectionStatement_holds D).op _ _ (bM O ι n e r)
  simp only [z] at a
  rw [z', z'] at a'
  have k := ((a' (quasiInvertible_blockFamily h)).2 (S.cp 1 u)).trans (congrArg _ c)
  exact (congrArg _ k.symm).trans ((((a (quasiInvertible_shiftMatrix h t l)).2 _).symm.trans (congrArg _ (s i v l))).trans k)⟩
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {ι : ExponentialSizeIndexSets b} (a a₀ q : BoxSides b V)
abbrev BlockAuxType (ι : ExponentialSizeIndexSets b) := (ι.mul q.ix).mul a₀.ix
abbrev nat {s : V → ℕ} (R : Type) [CommRing R] (e : ExponentBox₅ s) (u : V) : R := (e u : ℕ)
def ψs (j) (s : ExponentBox₅ (a₀.e j)) : JetModuleSystems.PolynomialModuleStructure V (k j) (ExponentBox₅ (q.e j)) := (Vl.J _ _).comp (auxiliaryTransform (nat _ s))
abbrev mc {κ : ExponentialSizeIndexSets b} (t : PM k V κ ι) : Mat k (κ.mul a.ix) (ι.mul a.ix) := fun j => truncatedMulMatrix _ _ (t j)
abbrev am {κ ν : ExponentialSizeIndexSets b} (ψ : PolynomialModuleFamily k V ν) (t : PM k V κ ι) : Mat k (κ.mul ν) (ι.mul ν) := fun j => atM (ψ j) (t j)
def lf (j) (e : ExponentBox₅ (a₀.e j)) (r : ExponentBox₅ (q.e j)) : ExponentBox₅ (a.e j) := fun u => ⟨(r u + q.e j u * e u) % a.e j u, Nat.mod_lt _ (a.pos j u)⟩
variable (k) in
def κM (ι : ExponentialSizeIndexSets b) : Mat k (BlockAuxType a₀ q ι) (ι.mul a.ix) := fun _ y x => if y.1.1 = x.1 then bc (nat _ y.2) (y.1.2 ·) (x.2 ·) else 0
variable (k) in
abbrev ev : Mat k a.ix a.ix := fun j => boxVandermonde _ (a.e j)
variable (k) in
def BlockCondition : Prop := ∀ᶠ j in (b.U : Filter ℕ), ∃ p i, p.Prime ∧ CharP (k j) p ∧ ∀ u, q.e j u = p ^ i ∧ a.e j u = q.e j u * a₀.e j u ∧ a₀.e j u ≤ p
variable {a a₀ q}
theorem block_evalMatrix_spec (j) (s) : (fun y => κM k a a₀ q ι j (y, s)) = oneKronecker _ (monomialEvaluationMatrix _ (ψs a₀ q j s) (Pi.single (fun u => ⟨0, q.pos j u⟩) 1)) := by
  ext y x
  have : mon (e := q.e j) (fun u => ⟨0, q.pos j u⟩) = 0 := Finsupp.ext fun _ => rfl
  simp [κM, one_apply, monomialEvaluationMatrix, ψs, J_apply, this, shift_eq_map_eval, coeff_map, ev_sh]; rfl
theorem κ_nr {t : PM k V ι ι} (h : a.HasLittleODegrees t) : IsNearMatrix (fun j => κM k a a₀ q ι j * mc a t j)
    fun j => blockDiagonalFamily (ι := ι.mul q.ix) (κ := ι.mul q.ix) (fun j s => atM (ψs a₀ q j s) (t j)) j * κM k a a₀ q ι j :=
  littleO_of_eventually_le (card V) fun ε e => (h ε e).mono fun j h => ⟨Nat.cast_nonneg _, rank_edge₁ id e.le (a.pos j) fun y x l => by
    have := evalMatrix_mul_mulCoeffMatrix (ψs a₀ q j y.2) (Pi.single (fun u => ⟨0, q.pos j u⟩) 1) (t j) y.1 x fun v => .inl (by have := Nat.le_floor (h y.1.1 x.1 v); have := l v; dsimp at *; omega)
    rw [← block_evalMatrix_spec] at this
    refine sub_eq_zero.2 (this.trans (mul_apply.trans (Eq.trans ?_ (mul_apply.trans (Fintype.sum_prod_type _)).symm)))
    exact Finset.sum_congr rfl fun z _ => by simp [blockDiagonal_apply]⟩
variable (B : BlockCondition k a a₀ q) (S : Sys W b k)
include B
theorem BlockCondition.ev : IsQuasiIsomorphism₂ (ev k a₀) := .unit (B.mono fun _ ⟨p, _, _, _, l⟩ => isUnit_gridVandermonde fun u i e z =>
  Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff _ p _).1 z) (e.trans_le (l u).2.2))
theorem BlockCondition.lf : ∀ᶠ j in (b.U : Filter ℕ), ∀ e r u, (lf a a₀ q j e r u : ℕ) = r u + q.e j u * e u ∧ lf a a₀ q j e r u % q.e j u = r u ∧ lf a a₀ q j e r u / q.e j u = e u :=
  B.mono fun j ⟨_, _, _, _, l⟩ e r u => by
  have := (r u).2
  have z : (NodeJetData.lf a a₀ q j e r u : ℕ) = r u + q.e j u * e u := Nat.mod_eq_of_lt (by rw [(l u).2.1]; nlinarith [(e u).2])
  rw [z, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega), Nat.mod_eq_of_lt this, Nat.div_eq_of_lt this, zero_add]
  exact ⟨rfl, rfl, rfl⟩
theorem BlockCondition.sim : ((ι.mul a₀.ix).mul q.ix).Sim (ι.mul a.ix) := .of_eq (B.mono fun j ⟨_, _, _, _, l⟩ => by
  simp [fun u => (l u).2.1, Finset.prod_mul_distrib, mul_assoc, mul_comm])
theorem BlockCondition.frobenius_quasiInvertible_and_op : IsQuasiIsomorphism₂ (κM k a a₀ q ι) ∧ IsQuasiIsomorphism₂ (frM k ι a a₀ q) ∧ ∀ y z, Tight W z → S.op (kn ι (NodeJetData.ev k a₀)) y = S.par z →
    S.op (κM k a a₀ q ι) (S.op (frM k ι a a₀ q) (S.cp 1 y)) = S.par (ι := BlockAuxType a₀ q ι) fun j x => z j (x.1.1, x.2) := by
  let D : Mat k (BlockAuxType a₀ q ι) (BlockAuxType a₀ q ι) := fun j => blockDiagonal fun s => oneKronecker _ ((bin _ _ _).map (eval (nat (k j) s)))
  have d₀ : ∀ j (s : ExponentBox₅ (a₀.e j)), IsUnit (oneKronecker (ι.ι j) ((bin (k j) (q.e j) (q.e j)).map (eval (nat (k j) s)))) := fun j s => (isUnit_iff_isUnit_det _).2 (by
    have := (bin_unit (k := k j) (n := q.e j)).map (eval (nat (k j) s))
    rw [RingHom.map_det] at this
    rw [det_kronecker, det_one, one_pow, one_mul]; exact this.pow _)
  have d : IsQuasiIsomorphism₂ D := .unit (.of_forall fun j => (Pi.isUnit_iff.2 (d₀ j)).map (blockDiagonalRingHom _ _ _))
  let D' : Mat k (BlockAuxType a₀ q ι) ((ι.mul a₀.ix).mul q.ix) := fun j => D j * swM k ι a₀.ix q.ix j
  have d' : IsQuasiIsomorphism₂ D' := d.mul quasiIso_swap₂
  have e := ((IsQuasiIsomorphism₂.one (ι := ι)).kron B.ev).kron (IsQuasiIsomorphism₂.one (ι := q.ix))
  have u : ∀ j y x, D' j y x = if y.2 = x.1.2 then if y.1.1 = x.1.1 then bc (nat (k j) y.2) (y.1.2 ·) (x.2 ·) else 0 else 0 := fun j y x => by
    simp [swM, JetModuleSystems.S.mul_functionMatrix, D, D', blockDiagonal_apply, one_apply, bin, ev_sh]; rfl
  have n := IsNearMatrix.of_eq (ι := (ι.mul a₀.ix).mul q.ix) (κ := BlockAuxType a₀ q ι) (θ := fun j => D' j * (kn ι (NodeJetData.ev k a₀) j ⊗ₖ (1 : Matrix (q.ix.ι j) (q.ix.ι j) (k j))))
    (θ' := fun j => κM k a a₀ q ι j * frM k ι a a₀ q j) (by
    filter_upwards [B, B.lf] with j ⟨p, i, r, _, z⟩ l
    have w : frM k ι a a₀ q j = mx _ fun y : ((ι.mul a₀.ix).mul q.ix).ι j => (y.1.1, NodeJetData.lf a a₀ q j y.1.2 y.2) := by
      ext y x; simp [frM, mx, Prod.ext_iff, _root_.funext_iff, Fin.ext_iff, fun e r u => (l e r u).1]
    ext y x
    have := Fact.mk r
    rw [w, JetModuleSystems.S.mul_functionMatrix, mul_apply, Finset.sum_eq_single ((y.1.1, y.2), x.2) (fun z _ n => by
      rw [u]; split_ifs with a a'
      exacts [mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (one_apply_ne fun r => n (Prod.ext (Prod.ext a'.symm a.symm) r))), zero_mul _, zero_mul _]) (by simp), u]
    simp only [if_true, kroneckerMap_apply, one_apply, mul_one, submatrix_apply, κM, id, bc, boxVandermonde, fun e r u => (l e r u).1]
    split_ifs
    swap
    · rw [zero_mul, mul_zero]
    rw [one_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have := (y.1.2 v).2
    generalize (y.1.2 v : ℕ) = r' at *
    generalize (x.2 v : ℕ) = r at *
    rw [(z v).1] at this ⊢
    exact (lucas _ this).symm)
  have q' := ((d'.mul e).nr n).of_mul B.sim
  refine ⟨q'.1, q'.2, fun y z t h => ?_⟩
  have t' := U.tight_renaming_smul (κ := (ι.mul a₀.ix).mul q.ix) t 1 fun _ => Prod.fst
  rw [← op_comm S d' e q'.1 q'.2 n, ← copy_operator_comm S (IsQuasiIsomorphism₂.one.kron B.ev), h, S.partition_copy _ _ t]
  refine S.par_op _ _ _ d' t' (by simpa using U.tight_renaming_smul (κ := BlockAuxType a₀ q ι) t 1 fun _ x => (x.1.1, x.2)) (.of_forall fun j y x n => ?_)
  rw [u] at n
  rw [of_not_not fun r => n (if_neg r), show y.1.1 = x.1.1 from of_not_not fun r => n (by simp [r])]
  exact (one_smul (GG Name) _).symm
omit B
theorem tight_cmp {κ : ExponentialSizeIndexSets b} {z : ∀ j, ι.ι j → (W j).M.F} (t : Tight W z) (e : ∀ j, κ.ι j → ι.ι j) : Tight W fun j s => z j (e j s) := fun ε p =>
  (t ε p).imp fun _ h => h.mono fun _ h _ => h _
theorem par_cp1 {ν : ExponentialSizeIndexSets b} {z : ∀ j, ι.ι j → (W j).M.F} (t : Tight W z) : S.cp 1 (S.par z) = S.par (ι := ι.mul ν) fun j x => z j x.1 :=
  (S.partition_copy 1 _ t).trans (congrArg S.par (funext₂ fun _ _ => one_smul (GG Name) _))
variable {rp : ∀ j, PeriodBoundConeSystems.FieldMatrixRepresentation (F j) (k j)} {L : StableSubobjectLattices W rp b} (m : LevelwiseModuleStructure L)
def IsBlockPieces (y : L.X (ι.mul a.ix)) (f : (∀ j, ExponentBox₅ (a₀.e j)) → L.X (ι.mul q.ix)) : Prop := m.ms.IsDirectSumOfPieces (ν := a₀.ix) (L.op (κM k a a₀ q ι) y) f
variable {m} (h : L.Laws) {y y' : L.X (ι.mul a.ix)} {f f' : (∀ j, ExponentBox₅ (a₀.e j)) → L.X (ι.mul q.ix)}
theorem IsBlockPieces.congr (c : IsBlockPieces m y f) (e : ∀ᶠ s in most a₀.ix, f s = f' s) : IsBlockPieces m y f' := ((piecesStatement_holds _ _ _ m.ms).congr _ _ _ c).2 e
include B h
theorem IsBlockPieces.eq (c : IsBlockPieces m y f) (c' : IsBlockPieces m y' f') (e : ∀ᶠ s in most a₀.ix, f s = f' s) : y = y' :=
  (op_bij (L.sys h) (B.frobenius_quasiInvertible_and_op (L.sys h)).1).1 (dist_le_zero.1 (((piecesStatement_holds _ _ _ m.ms).le _ _ _ _ 0 c c').1 (e.mono fun s e => by rw [e, dist_self])))
theorem IsBlockPieces.box (c : IsBlockPieces m y f) (c' : IsBlockPieces m y' f') : IsBlockPieces m (y ⊞₂ y') fun s => f s ⊞₂ f' s :=
  (((L.sys h).op_iso _ (B.frobenius_quasiInvertible_and_op (L.sys h)).1).box y y').symm.subst (motive := (m.ms.IsDirectSumOfPieces · _)) ((piecesStatement_holds _ _ _ m.ms).box _ _ _ _ 0 c c').1
theorem IsBlockPieces.isBlockPieces_rename (c : IsBlockPieces m y f) (g) : IsBlockPieces m (L.renameGlobal g y) fun s => L.renameGlobal g (f s) := by
  have r : ∀ ι (x : L.X ι), m.ms.gr 0 (fun j _ => g j) x = L.renameGlobal g x := fun ι x => by
    have := (L.sys h).grading_rename_compat 0 1 g 1 x fun _ _ _ _ => rfl
    rw [Sys.gr_zero, Sys.rename_one₂ _ 1 (.of_forall fun _ => rfl)] at this
    change L.gr _ _ x = _
    simpa using this.symm
  have := (piecesStatement_holds _ _ _ m.ms).gr 0 (fun j _ => g j) _ _ (fun _ _ _ _ => rfl) c
  rw [r] at this
  exact ((L.sys h).rename_operator_comm g _ (B.frobenius_quasiInvertible_and_op (L.sys h)).1 y).subst (motive := (m.ms.IsDirectSumOfPieces · _)) (((piecesStatement_holds _ _ _ m.ms).congr _ _ _ this).2 (.of_forall fun s => r _ _))
theorem IsBlockPieces.mc (c : IsBlockPieces m y f) {t : PM k V ι ι} (s : a.HasLittleODegrees t) (u : IsQuasiIsomorphism₂ (mc a t)) : IsBlockPieces m (L.op (mc a t) y) fun s => L.op (am (fun j => ψs a₀ q j (s j)) t) (f s) :=
  have κ := (B.frobenius_quasiInvertible_and_op (ι := ι) (L.sys h)).1
  have d := ((κ.mul u).nr (κ_nr s)).of_mul κ.sim
  (op_comm (L.sys h) κ u d.1 κ (κ_nr s) y).symm.subst (motive := (m.ms.IsDirectSumOfPieces · _)) ((piecesStatement_holds _ _ _ m.ms).op _ _ _ c d.1)
omit B h in
theorem sm_const₂ {κ : ExponentialSizeIndexSets b} (t : Mat k κ ι) : a.HasLittleODegrees (ι := ι) (κ := κ) (fun j => (t j).map C) ∧ mc a (ι := ι) (κ := κ) (fun j => (t j).map C) = fun j => t j ⊗ₖ (1 : Matrix (ExponentBox₅ (a.e j)) (ExponentBox₅ (a.e j)) (k j)) :=
  ⟨fun ε e => .of_forall fun _ _ _ _ => by simpa [degreeOf_C] using by positivity, _root_.funext fun j => evalAtModule_map_C (ψ := Vl.J (k j) (a.e j)) (t j)⟩
theorem IsBlockPieces.op (c : IsBlockPieces m y f) {t : Mat k ι ι} (u : IsQuasiIsomorphism₂ t) : IsBlockPieces m (L.op (ι := ι.mul a.ix) (κ := ι.mul a.ix) (fun j => t j ⊗ₖ (1 : Matrix (ExponentBox₅ (a.e j)) (ExponentBox₅ (a.e j)) (k j))) y)
    fun s => L.op (ι := ι.mul q.ix) (κ := ι.mul q.ix) (fun j => t j ⊗ₖ (1 : Matrix (ExponentBox₅ (q.e j)) (ExponentBox₅ (q.e j)) (k j))) (f s) := by
  have := c.mc B h (sm_const₂ t).1 (by rw [(sm_const₂ t).2]; exact u.kron .one)
  rw [(sm_const₂ t).2] at this
  exact this.congr (.of_forall fun s => congrArg (L.op · _) (_root_.funext fun j => evalAtModule_map_C _))
omit B in
theorem IsBlockPieces.par {z : ∀ j, ι.ι j × ExponentBox₅ (a₀.e j) → (W j).M.F} (t : Tight W (ι := ι.mul a₀.ix) z) (e : L.op (κM k a a₀ q ι) y = L.par (ι := BlockAuxType a₀ q ι) fun j x => z j (x.1.1, x.2)) :
    IsBlockPieces (q := q) m y fun s => L.cp 1 (L.par fun j i => z j (i, s j)) := by
  have := (limitLawsStatement_holds m).pc (ι.mul q.ix) a₀.ix _ (tight_cmp (κ := BlockAuxType a₀ q ι) t fun _ x => (x.1.1, x.2))
  rw [← e] at this
  exact IsBlockPieces.congr this (.of_forall fun s => (par_cp1 (L.sys h) (ν := q.ix) (tight_cmp (κ := ι) t fun j x => (x, s j))).symm)

end TranscendenceDegreeOne.E.NodeJetData
