import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.RemainingCentres
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.GridMatrices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
namespace X
variable {b : Base} {R G T : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι ι' κ κ' μ μ' ν ν' : ExponentialSizeIndexSets b}
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
theorem dist_blocks_eq_of_le {x x' : S.X (ι.mul ν)} {y y'} (h : S.IsDirectSumOfPieces x y) (h' : S.IsDirectSumOfPieces x' y') (l : ∀ᶠ q in JetModuleSystems.most ν, dist (y q) (y' q) ≤ dist x x') :
    ∀ᶠ q in JetModuleSystems.most ν, dist (y q) (y' q) = dist x x' := by
  obtain ⟨f, -, ⟨t, u, k⟩, -⟩ := h.two h'
  generalize hc : dist x x' = c at *
  have u' : IsUniformlyIntegrableFamily fun j q => max (f j q ^ 2 - c ^ 2) 0 := u.of_le u 1 (.of_forall fun j q => by
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (sq_nonneg _)]; exact max_le (by nlinarith) (by positivity))
  have a : ν.Lil fun j => ∑ q, max (f j q ^ 2 - c ^ 2) 0 := ExponentialSizeIndexSets.Lil.iff.2 fun ε z => by
    obtain ⟨d, w, s⟩ := u'.ev (c := ε / 2) ((k.and l).mono fun q a => (((a.1.pow 2).sub_const (c ^ 2)).eventually_lt_const (show _ < ε / 2 by
      nlinarith [a.2, dist_nonneg (x := y q) (y := y' q)])).mono fun _ a => max_le a.le (by positivity))
    refine (ExponentialSizeIndexSets.Lil.iff.1 w _ (half_pos z)).mono fun j a => ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun q _ => le_max_right _ _)]
    linarith [s j, le_abs_self (d j)]
  have a' : ν.Lil fun j => c ^ 2 * card (ν.ι j) - ∑ q, f j q ^ 2 := Tendsto.congr (fun j => by rw [sub_div, mul_div_cancel_right₀ _ (ν.pos j).ne'])
    ((t.const_sub (c ^ 2)).mono_right (congrArg nhds (sub_self _)).le)
  filter_upwards [k, l, most_zero (f := fun j q => max (c ^ 2 - f j q ^ 2) 0) (fun _ _ => le_max_right _ _) ((a.add a').congr fun j => by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [max_def, max_def]; split_ifs <;> linarith)] with q k l m
  have := (tendsto_nhds_unique (((k.pow 2).const_sub (c ^ 2)).max tendsto_const_nhds) m).le
  exact l.antisymm (abs_le_of_sq_le_sq' (by linarith [le_max_left (c ^ 2 - dist (y q) (y' q) ^ 2) 0]) dist_nonneg).2
open MvPolynomial Vl
variable {V k : Type} [Fintype V] [DecidableEq V] {i : V}
section
variable [CommRing k] {e : V → ℕ}
variable (e i) in
def md (P : MvPolynomial V k) : JetModuleSystems.PolynomialModuleStructure V k (ExponentBox₅ e) := (J k e).comp (aeval (Function.update X i P))
theorem substModule_monomial (P : MvPolynomial V k) (s : V →₀ ℕ) : md i e P (monomial s 1) = J k e (P ^ s i * monomial (s.erase i) 1) := by
  refine (AlgHom.comp_apply _ _ _).trans (congrArg (J k e) ?_)
  rw [aeval_monomial, map_one, one_mul, ← Finsupp.mul_prod_erase' s i _ (by simp), Function.update_self, monomial_eq, C_1, one_mul]
  exact congrArg _ (Finsupp.prod_congr fun v h => by rw [Function.update_of_ne (by rintro rfl; simp at h)])
theorem mon_iff {x y : ExponentBox₅ e} {m : ℕ} : (mon x).erase i + .single i m = mon y ↔ m = y i ∧ ∀ v ≠ i, y v = x v :=
  ⟨fun h => ⟨by simpa using DFunLike.congr_fun h i, fun v w => Fin.ext (by simpa [w] using (DFunLike.congr_fun h v).symm)⟩,
    fun h => Finsupp.ext fun v => by by_cases w : v = i; exacts [by simpa [w] using h.1, by simp [w, h.2 v w]]⟩
theorem substModule_triangular (a : k) (p) : Tri (fun y => (y i : ℕ)) (fun y => (y i : ℕ)) (md i e (X i + C a) p) (md i e (C a) p) := by
  have c : ∀ r : k, J k e (C r) = r • 1 := fun r => ((J k e).commutes r).trans (Algebra.algebraMap_eq_smul_one r)
  have x : ∀ v (y x : ExponentBox₅ e), J k e (X v) y x ≠ 0 → (y i : ℕ) = Finsupp.single v 1 i + x i := fun v y x h => by
    rw [J_apply, X, monomial_mul, coeff_monomial] at h
    exact (DFunLike.congr_fun (by_contra fun u => h (if_neg u) : _ = mon y) i).symm
  change (md i e (X i + C a) p, md i e (C a) p) ∈ TX.rT k fun y : ExponentBox₅ e => (y i : ℕ)
  induction p using MvPolynomial.induction_on with
  | C r => simp only [md, AlgHom.comp_apply, aeval_C, algebraMap_eq, c]; exact TX.tri_smul _ r
  | add p q h h' => simp only [map_add]; exact add_mem h h'
  | mul_X p v h =>
    simp only [map_mul]
    refine mul_mem (b := (md i e (X i + C a) (X v), md i e (C a) (X v))) h ?_
    by_cases w : v = i
    · have : (J k e (X i), 0) ∈ TX.rT k fun y : ExponentBox₅ e => (y i : ℕ) := fun y z => ⟨fun l => by_contra fun u => by have := x _ _ _ u; simp only at l; omega, by
        split_ifs with l; exacts [(by_contra fun u => by have := x _ _ _ u; simp [show (y i : ℕ) = z i from l] at this : J k e (X i) y z = 0).symm, rfl]⟩
      simpa [md, w, c] using add_mem (b := (a • 1, a • 1)) this (TX.tri_smul _ a)
    · simp only [md, AlgHom.comp_apply, aeval_X, Function.update_of_ne w]
      exact fun y z => ⟨fun l => by_contra fun u => by have := x _ _ _ u; simp only at l; omega, by
        split_ifs with l; exacts [rfl, by_contra fun u => l (by simpa [w] using x _ _ _ u)]⟩
theorem moduleEntry_X_add_C_monomial (a : k) (y x z : ExponentBox₅ e) (h : mon z = 0) : md i e (X i + C a) (monomial (mon x) 1) y z =
    if ∀ v ≠ i, y v = x v then ((x i : ℕ).choose (y i) : k) * a ^ (x i - y i : ℕ) else 0 := by
  have : ∀ m : ℕ, (X i ^ m * C a ^ (x i - m : ℕ) * ((x i : ℕ).choose m : MvPolynomial V k) * monomial ((mon x).erase i) 1).coeff (mon y) =
      if m = y i then if ∀ v ≠ i, y v = x v then ((x i : ℕ).choose m : k) * a ^ (x i - m : ℕ) else 0 else 0 := fun m => by
    rw [← map_natCast C, ← C_pow, mul_assoc (X i ^ m), ← C_mul, mul_right_comm, mul_comm, coeff_C_mul, X_pow_eq_monomial, monomial_mul, coeff_monomial, add_comm, ← ite_and]
    simp [mon_iff, mul_comm]
  rw [substModule_monomial, J_apply, h, ← one_def, mul_one, add_pow, Finset.sum_mul, coeff_sum]
  simp only [mon_apply, this, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with u w w; exacts [rfl, rfl, by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp, rfl]
theorem moduleEntry_C_monomial (a : k) (y x z : ExponentBox₅ e) (m : ℕ) (h : mon z = .single i m) : md i e (C a) (monomial (mon x) 1) y z = if m = y i ∧ ∀ v ≠ i, y v = x v then a ^ (x i : ℕ) else 0 := by
  rw [substModule_monomial, J_apply, h, mul_assoc, ← C_pow, coeff_C_mul, monomial_mul, coeff_monomial]
  simp [mon_iff]
end
variable (S) in
abbrev tg (e : BoxSides b V) (i : V) (a : ∀ j, R j) (u : S.X (ι.mul e.ix)) := S.gr (ι := ι.mul e.ix) (fun _ y => y.2 i) 1 (S.op (trI ι e i a) u)
abbrev fn (e : BoxSides b V) (i : V) : ExponentialSizeIndexSets b where
  ι j := Fin (e.e j i)
  ne j := ⟨⟨0, e.pos j i⟩⟩
  small := (s1 (n := 1) e i 0).small.imp fun _ h => h.mono fun j h => by simpa [s1] using h
theorem cyc_tr (e : BoxSides b V) (a : ∀ j, R j) (j) (y x) : cyc (ι.ι j) (e.e j) (md i _ (X i + C (a j))) (mx _ fun _ : Unit => fun v => ⟨0, e.pos j v⟩) y x = trI ι e i a j y x.1 := by
  rw [cyc, Vl.mul_functionMatrix, moduleEntry_X_add_C_monomial _ _ _ _ (Finsupp.ext fun _ => rfl), ← ite_and]; rfl
theorem nearlyInvertible_translationMatrix (e : BoxSides b V) (a : ∀ j, R j) : S.AsymptoticMatrixCondition (trI ι e i a) :=
  (lw S).quasiIso_triangular (ι := ι.mul e.ix) (κ := ι.mul e.ix) (fun j y => e.e j i - y.2 i) (fun j y => e.e j i - y.2 i) _ _ .one (.of_forall fun j y x => by
    have := (y.2 i).2; have := (x.2 i).2
    refine ⟨fun l => by simp [trI, Nat.choose_eq_zero_of_lt (show (x.2 i : ℕ) < y.2 i by simp only at l; omega)], ?_⟩
    split_ifs with l
    · have l : y.2 i = x.2 i := Fin.ext (by simp only at l; omega)
      simp only [trI, l, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_apply]
      exact ite_congr_of_iff_of_eq ⟨by rintro rfl; simp, fun h => Prod.ext h.1 (_root_.funext fun v => by by_cases w : v = i; exacts [w ▸ l, h.2 v w])⟩ rfl rfl
    · exact one_apply_ne (by rintro rfl; exact l rfl))
theorem value_translation (L : S.ValLaws V) {e : BoxSides b V} (a : ∀ j, R j) {u : S.X (ι.mul e.ix)} (m : S.Mod e u) :
    S.vl (ν := e.ix) e (fun j => md i _ (X i + C (a j))) u = S.op (trI ι e i a) u := by
  let E : IndexEquiv₂ (ι.mul e.ix) ((ι.mul e.ix).mul (JetModuleSystems.S.one b)) := fun _ => (Equiv.prodPUnit _).symm
  let w : Mat R e.ix (JetModuleSystems.S.one b) := fun j => mx _ fun _ v => ⟨0, e.pos j v⟩
  let t : Mat R (ι.mul e.ix) ((ι.mul e.ix).mul (JetModuleSystems.S.one b)) := fun j => cyc _ _ (md i _ (X i + C (a j))) (w j)
  have q : S.AsymptoticMatrixCondition t := (conjugation₂ (κ := ι.mul e.ix) (θ := t) (fun j => (E j).symm) (fun _ => .refl _) (nearlyInvertible_translationMatrix (i := i) e a) (.of_forall fun j => cyc_tr e a j)).1
  have c : S.cp 1 u = om S E u := ((lw S).cp_one (ν := JetModuleSystems.S.one b) 1 (fun _ => ()) u (.of_forall fun _ => card_unit)).trans (congrArg (om S E) (renaming_one_apply₂ u))
  refine (L.full (ν := e.ix) e (fun j => md i _ (X i + C (a j))) w t u (fun _ => rfl) q m).trans ((congrArg (S.op t) c).trans (((lw S).op_mul t _ q (.equiv E) u).symm.trans ?_))
  exact congrFun (opc (nearlyInvertible_translationMatrix (i := i) e a) (.of_forall fun j => Matrix.ext fun y x => ((Vl.mul_functionMatrix (t j) (E j) y x).trans (cyc_tr e a j y _)).symm)) u
theorem cyc_grid [CommRing k] {I : Type} [DecidableEq I] {e : V → ℕ} (o : ExponentBox₅ e) (h : ∀ v, (o v : ℕ) = 0) (a : Fin (e i) → k) (y : I × ExponentBox₅ e × Fin (e i)) (x : (I × ExponentBox₅ e) × Fin (e i)) :
    cyc I e (TX.blockDiagonalModule fun q => md i e (C (a q))) (.of fun y x => mx k (Function.update o i) y.1 x) y x =
      if (y.1, y.2.1) = (x.1.1, Function.update x.1.2 i x.2) then a y.2.2 ^ (x.1.2 i : ℕ) else 0 := by
  have b : ∀ p, TX.blockDiagonalModule (fun q => md i e (C (a q))) p = blockDiagonal fun q => md i e (C (a q)) p := fun _ => rfl
  have c := moduleEntry_C_monomial (i := i) (a y.2.2) y.2.1 x.1.2 (Function.update o i x.2) x.2 (Finsupp.ext fun v => by by_cases w : v = i; exacts [by subst w; simp, by simp [h, w]])
  have d : ∀ M : Fin (e i) → Matrix (ExponentBox₅ e) (ExponentBox₅ e) k, (blockDiagonal M * Matrix.of fun y x => mx k (Function.update o i) y.1 x : Matrix _ (Fin (e i)) k) y.2 x.2 =
    M y.2.2 y.2.1 (Function.update o i x.2) := fun M => by simp [Matrix.mul_apply, sum_prod_type, blockDiagonal_apply, mx]
  rw [cyc, b, d, c, ← ite_and]
  exact ite_congr_of_iff_of_eq (by rw [Prod.ext_iff, Function.eq_update_iff, Fin.ext_iff, eq_comm (a := (x.2 : ℕ))]) rfl rfl
variable [Field k] (S : UltrafilterModuleSystem b (fun _ => k) G) (e : BoxSides b V)
abbrev gΨ (a : ∀ j, (fn e i).ι j → k) : PolynomialModuleFamily (fun _ => k) V (e.ix.mul (fn e i)) := fun j => TX.blockDiagonalModule fun q => md i _ (C (a j q))
theorem exists_nearlyInvertible_grid {a : ∀ j, (fn e i).ι j → k} (h : ∀ j, Function.Injective (a j)) : ∃ w : Mat (fun _ => k) (e.ix.mul (fn e i)) (fn e i),
    S.AsymptoticMatrixCondition (ι := (ι.mul e.ix).mul (fn e i)) (κ := ι.mul (e.ix.mul (fn e i))) fun j => cyc _ _ (gΨ e a j) (w j) := by
  have q : S.AsymptoticMatrixCondition (ι := fn e i) (κ := fn e i) fun j => vandermonde (a j) := .left (.refl _) (.of_forall fun j => ⟨_, nonsing_inv_mul _ (det_vandermonde_ne_zero_iff.2 (h j)).isUnit⟩)
  let E : IndexEquiv₂ ((ι.mul e.ix).mul (fn e i)) ((ι.mul e.ix).mul (fn e i)) := fun j =>
    Function.Involutive.toPerm (fun x => ((x.1.1, Function.update x.1.2 i x.2), x.1.2 i)) fun _ => by simp
  let E' : IndexEquiv₂ (ι.mul (e.ix.mul (fn e i))) ((ι.mul e.ix).mul (fn e i)) := fun _ => (Equiv.prodAssoc _ _ _).symm
  have q' : S.AsymptoticMatrixCondition (ι := (ι.mul e.ix).mul (fn e i)) (κ := (ι.mul e.ix).mul (fn e i)) fun j y x => if y.1 = x.1 then a j y.2 ^ (x.2 : ℕ) else 0 :=
    ((lw S).quasiIso_kronecker (ι := ι.mul e.ix) _ _ .one q).nr (.of_eq (.of_forall fun j => Matrix.ext fun y x => by simp [one_apply]))
  let w : Mat (fun _ => k) (e.ix.mul (fn e i)) (fn e i) := fun j => .of fun y x => mx k (Function.update (fun v => ⟨0, e.pos j v⟩) i) y.1 x
  exact ⟨w, (conjugation₂ E E' (θ := fun j => cyc _ _ (gΨ e a j) (w j)) q' (.of_forall fun j y x => cyc_grid (fun v => ⟨0, e.pos j v⟩) (fun _ => rfl) (a j) y x)).1⟩
theorem gen_iso [CharZero k] (L : S.ValLaws V) {u u' : S.X (ι.mul e.ix)} (m : S.Mod e u) (m' : S.Mod e u') (E : ℕ → Finset k) :
    ∃ a : ℕ → k, (∀ j, a j ∉ E j) ∧ dist (tg S e i a u) (tg S e i a u') = dist u u' := by
  obtain ⟨a, ha, ha'⟩ : ∃ a : ∀ j, (fn e i).ι j → k, (∀ j, Function.Injective (a j)) ∧ ∀ j q, a j q ∉ E j := by
    choose N hN using fun j => ((E j).finite_toSet.preimage (Nat.cast_injective (R := k)).injOn).bddAbove
    exact ⟨fun j q => (N j + 1 + q : ℕ), fun _ _ _ h => Fin.ext (Nat.add_left_cancel (Nat.cast_injective h)), fun j q t => by
      have : N j + 1 + (q : ℕ) ≤ N j := hN j t
      omega⟩
  obtain ⟨w, q⟩ := exists_nearlyInvertible_grid (ι := ι) S e ha
  have p := fun u m => L.pc (ι := ι) (ν := e.ix) (μ := fn e i) e (fun j q => md i _ (C (a j q))) (gΨ e a) u (fun _ _ => rfl) m
  have f := fun u m => L.full_directSum (ι := ι) (ν := e.ix) (μ := fn e i) e (fun j q => md i _ (C (a j q))) (gΨ e a) u (fun _ _ => rfl) (L.full_of_quasiIso e _ w u q m)
  have d₀ : dist (S.vl e (gΨ e a) u) (S.vl e (gΨ e a) u') = dist u u' := (congrArg₂ dist (L.full e _ w _ u (fun _ => rfl) q m) (L.full e _ w _ u' (fun _ => rfl) q m')).trans
    ((((lw S).op_iso _ q).1.1.dist_eq _ _).trans (((lw S).cp_iso 1).1.dist_eq u u'))
  have d := (((lw S).op_iso (ι := ι.mul (e.ix.mul (fn e i))) (κ := (ι.mul e.ix).mul (fn e i)) (fun _ => mx k fun a => ((a.1, a.2.1), a.2.2))
    (.mx (.of_forall fun _ => (Equiv.prodAssoc _ _ _).symm.injective) (.of_eq (.of_forall fun _ => by simp [mul_assoc])))).1.1.dist_eq _ _).trans d₀
  have s := dist_blocks_eq_of_le (p u m) (p u' m')
  rw [d] at s
  obtain ⟨r, h, h', s⟩ := ((f u m).and ((f u' m').and (s (.of_forall fun r => (L.isVal e _ u m).2.2.2.2 u' m')))).exists
  have g : ∀ u, S.Mod e u → L.Fu (ι := ι) (ν := e.ix) e (fun j => md i _ (C (a j (r j)))) u →
      tg S e i (fun j => a j (r j)) u = S.vl (ν := e.ix) e (fun j => md i _ (C (a j (r j)))) u := fun u m h => (congrArg (S.gr _ 1) (value_translation L _ m)).symm.trans
    (L.full_triangular (ν := e.ix) e (fun j => md i _ (X i + C (a j (r j)))) _ (fun _ y => y i) u (fun j => substModule_triangular (a j (r j))) h).2
  exact ⟨fun j => a j (r j), fun j => ha' j _, (congrArg₂ dist (g u m h) (g u' m' h')).trans s⟩
end X

end TranscendenceDegreeOne.E
