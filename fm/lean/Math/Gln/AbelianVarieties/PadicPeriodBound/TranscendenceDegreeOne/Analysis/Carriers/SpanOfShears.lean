import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CommutingShears
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ConjugateMoves
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.DigitMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TwistedProducts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.ComplexModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.UnitValues

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {ν : ExponentialSizeIndexSets c.b} {j : ℕ} {R R' : Type} [CommRing R] [CommRing R']
abbrev LevelMatrix₂ (c : Cx A Φ K l k δ Ax) (j : ℕ) (R : Type) := Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) R
variable (v) in
def pq (h : LevelMatrix₂ c j (c.Zn j)) (t : LevelMatrix₂ c j R) : Matrix ((FrameProductIndex v).ι j) ((FrameProductIndex v).ι j) R := c.pm R (.lin h) ⊗ₖ tq v j (.lin t)
theorem representation_mul_rev {h h' : LevelMatrix₂ c j (c.Zn j)} (u : IsUnit h) (u' : IsUnit h') (t t' : LevelMatrix₂ c j R) : pq v (h * h') (t * t') = pq v h' t' * pq v h t := by
  rw [pq, map_mul, map_mul, permutationMatrix_mul_of_isUnit (u.map _) (u'.map _), affineActionMatrix_mul, mul_kronecker_mul]; rfl
theorem pq_one : pq v (1 : LevelMatrix₂ c j _) (1 : LevelMatrix₂ c j R) = 1 := by rw [pq, map_one, map_one, pm_one, affineActionMatrix_one, one_kronecker_one]
theorem isUnit_shear_matrix_of_isUnit (h : LevelMatrix₂ c j (c.Zn j)) {t : LevelMatrix₂ c j R} (u : IsUnit t) : IsUnit (pq v h t) := (isUnit_permutationMatrix _).kronecker (isUnit_affineActionMatrix (u.map _))
theorem map_linear_action (f : R →+* R') (t : LevelMatrix₂ c j R) : (tq v j (.lin t)).map f = tq v j (.lin (t.map f)) :=
  (affineActionMatrix_map f _).trans (congrArg _ (Aff.ext rfl (Matrix.map_zero _ f.map_zero)))
theorem totalDegree_linear_action_le {V : Type} {t : LevelMatrix₂ c j (MvPolynomial V R)} (h : ∀ r r', (t r r').totalDegree ≤ 1) (y x) :
    (tq v j (.lin t) y x).totalDegree ≤ c.wt (Rc.pw v 1) j := by
  refine (coeffDegree_aeval_monomial (fun z d => ?_) x.mo y.mo).trans ((Finsupp.degree_eq_sum _).trans_le ((Finset.sum_le_sum fun z _ =>
    Nat.le_mul_of_pos_left _ (pow_pos (v j).p.2.pos z.2)).trans (x.2.trans_eq (by simp [Rc.wt]))))
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_finsetSum_le fun e _ => ?_) (CoefficientDegreeBound.mon 0 (Nat.zero_le _) d))
  refine (CoefficientDegreeBound.mon 0 ?_).mul (CoefficientDegreeBound.mon (a := 0) _ (by simp)) d
  refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (h _ _) (?_ : _ ≤ 0))
  rw [one_apply]; split_ifs <;> simp
variable {X Y : ∀ j, Set (c.LevelRowIndex j)} {x : c.S.X ((FrameProductIndex v).mul ν)} {S : ∀ j, Set (Matrix (ν.ι j) (ν.ι j) K)}
theorem linear_action_mem_span_pattern (f : K →+* R) {t : LevelMatrix₂ c j R} (p : Pat (X j) (Y j) t) :
    tq v j (.lin t) ∈ Submodule.span R {s | ∃ a : LevelMatrix₂ c j K, Pat (X j) (Y j) a ∧ s = (tq v j (.lin a)).map f} := by
  let u : LevelMatrix₂ c j (MvPolynomial (c.LevelRowIndex j × c.LevelRowIndex j) K) := 1 + OffDiagonalBlock₃ (X j) (Y j) (.of fun r r' => .X (r, r'))
  have := dens (tq v j (.lin u)) {a | IsUnit (u.map (MvPolynomial.eval a))} (fun w h => (mul_eq_zero (b := u.det).1 (MvPolynomial.funext fun a => ?_)).resolve_right fun z => ?_)
    f fun r => (t - 1) r.1 r.2
  · rw [map_linear_action, map_one_add_blockPart, p.eq fun r _ r' _ => by simp] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨a, m, rfl⟩
    exact ⟨u.map (MvPolynomial.eval a), by rw [Set.mem_setOf, map_one_add_blockPart] at m; rw [map_one_add_blockPart]; exact pattern_one_add_blockPart m, by rw [map_linear_action]⟩
  · rw [map_mul, map_zero, mul_eq_zero, RingHom.map_det]
    exact or_iff_not_imp_right.2 fun z => h a ((isUnit_iff_isUnit_det _).2 (Ne.isUnit z))
  · have := congrArg (MvPolynomial.eval 0) z
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_one_add_blockPart, Pat.one.eq fun r _ r' _ => by simp] at this
    simp at this
variable (X Y x) in
def Fxd : Prop := ∀ (h : ∀ j, LevelMatrix₂ c j (c.Zn j)) (t : ∀ j, LevelMatrix₂ c j K), (∀ j, Pat (X j) (Y j) (h j) ∧ Pat (X j) (Y j) (t j)) →
  o₁ c.S (ι := FrameProductIndex v) (κ := FrameProductIndex v) ν (fun j => pq v (h j) (t j)) x = x
variable (v X Y S j) in
def ShearGenerators : Set (Matrix (((FrameProductIndex v).mul ν).ι j) (((FrameProductIndex v).mul ν).ι j) K) :=
  {s | ∃ h t u, Pat (X j) (Y j) h ∧ Pat (X j) (Y j) t ∧ IsUnit u ∧ (∀ f ∈ S j, Commute u f) ∧ s = pq v h t ⊗ₖ u}
variable (S x) in
def ShearSpanCondition : Prop := ∀ u : MatrixSequence ν ν, (∀ j, IsUnit (u j) ∧ ∀ f ∈ S j, Commute (u j) f) →
  c.S.op (ι := (FrameProductIndex v).mul ν) (κ := (FrameProductIndex v).mul ν) (fun j => (1 : Matrix ((FrameProductIndex v).ι j) _ K) ⊗ₖ u j) x = x
theorem op_kronecker_fixed {ι : ExponentialSizeIndexSets c.b} {x : c.S.X (ι.mul ν)} {t : MatrixSequence ι ι} {u : MatrixSequence ν ν} (p : ∀ j, IsUnit (t j)) (q : ∀ j, IsUnit (u j)) (a : o₁ c.S ν t x = x)
    (b : c.S.op (ι := ι.mul ν) (κ := ι.mul ν) (fun j => (1 : Matrix (ι.ι j) _ K) ⊗ₖ u j) x = x) : c.S.op (ι := ι.mul ν) (κ := ι.mul ν) (fun j => t j ⊗ₖ u j) x = x := by
  have := operator_laws.op_mul _ _ (qk (quasiInvertible_of_isUnit (.of_forall p)) ν) (operator_laws.quasiIso_kronecker _ _ (q1 (ι := ι)) (quasiInvertible_of_isUnit (.of_forall q))) x
  simp only [← mul_kronecker_mul, mul_one, one_mul] at this
  rw [this, b]; exact a
theorem into_grp {ι : ExponentialSizeIndexSets c.b} {x : c.S.X ι} {T : ∀ j, Set (Matrix (ι.ι j) (ι.ι j) K)} (o : ∀ j, 1 ∈ T j) (m : ∀ j, ∀ s ∈ T j, ∀ t ∈ T j, s * t ∈ T j)
    (i : ∀ j, ∀ s ∈ T j, ∃ t ∈ T j, s * t = 1) (f : ∀ t : MatrixSequence ι ι, (∀ j, t j ∈ T j) → c.S.op t x = x) : c.S.Into (RenamingMatrixPairSets.of T) x x := by
  have I := mapsIntoStatement_holds _ _ _ c.S
  refine I.mono _ _ _ _ (I.stab (fun j => { carrier := {γ | γ.1 = 1 ∧ γ.2.1 ∈ T j}, one_mem' := ⟨rfl, o j⟩, mul_mem' := ?_, inv_mem' := ?_ }) x fun γ => ?_)
    (.of_forall fun j => ?_)
  · exact fun a b => ⟨by rw [Prod.fst_mul, a.1, b.1, one_mul], m j _ a.2 _ b.2⟩
  · rintro γ ⟨a, b⟩
    obtain ⟨t, p, e⟩ := i j _ b
    exact ⟨by rw [Prod.fst_inv, a, inv_one], (Units.inv_eq_of_mul_eq_one_right e).symm ▸ p⟩
  · rw [operator_laws.rename_one₂ _ (.of_forall fun j => (γ j).2.1)]; exact f _ fun j => (γ j).2.2
  · rintro ⟨_, θ⟩ ⟨rfl, b⟩
    obtain ⟨t, -, e⟩ := i j _ b
    obtain ⟨θ, rfl⟩ : IsUnit θ := .of_mul_eq_one _ e
    exact Submodule.subset_span ⟨(1, θ), ⟨rfl, b⟩, rfl⟩
theorem into_shear_generators_self (f : Fxd X Y x) (m : ShearSpanCondition x S) : c.S.Into (RenamingMatrixPairSets.of (ShearGenerators v · X Y S)) x x := by
  refine into_grp (fun j => ⟨1, 1, 1, .one, .one, isUnit_one, fun _ _ => .one_left _, by rw [pq_one, one_kronecker_one]⟩) ?_ ?_ fun γ a => ?_
  · rintro j _ ⟨h, t, u, p, q, r, s, rfl⟩ _ ⟨h', t', u', p', q', r', s', rfl⟩
    exact ⟨_, _, _, p'.mul p, q'.mul q, r.mul r', fun f m => (s f m).mul_left (s' f m), by rw [representation_mul_rev p'.1 p.1, mul_kronecker_mul]⟩
  · rintro j _ ⟨h, t, _, p, q, ⟨u, rfl⟩, s, rfl⟩
    exact ⟨_, ⟨_, _, u⁻¹.1, p.inv p.1.mul_val_inv, q.inv q.1.mul_val_inv, u⁻¹.isUnit, fun f m => (s f m).units_inv_left, rfl⟩, by
      rw [← mul_kronecker_mul, ← representation_mul_rev (Units.isUnit _) p.1, p.1.val_inv_mul, q.1.val_inv_mul, pq_one, u.mul_inv, one_kronecker_one]⟩
  · choose h t u p q r s e using a
    rw [funext e]
    exact op_kronecker_fixed (fun j => isUnit_shear_matrix_of_isUnit _ (q j).1) r (f h t fun j => ⟨p j, q j⟩) (m u fun j => ⟨r j, s j⟩)
abbrev ιc : K →+* ℂ := algebraMap K ℂ
theorem fix_span {et r} (E : ScalePairCondition (c := c) et r) (f : Fxd X Y x) (m : ShearSpanCondition x S) {t : ComplexMatrixFamily ((FrameProductIndex v).mul ν) ((FrameProductIndex v).mul ν)} (a : Tame et t) (h : ∀ᶠ j in c.UU, t j ∈ Submodule.span ℂ
    {s | ∃ h t u, Pat (X j) (Y j) h ∧ Pat (X j) (Y j) t ∧ (∀ f ∈ S j, Commute u (f.map ιc)) ∧ s = (pq (R := K) v h t).map ιc ⊗ₖ u}) : E.act t (E.red x) = E.red x := by
  refine (congrArg _ (E.rename_one₂ x).symm).trans (E.alg _ x x 1 t (into_shear_generators_self f m) le_rfl a (h.mono fun j z => Submodule.span_le.2 ?_ z))
  rintro _ ⟨h, t, u, p, q, s, rfl⟩
  refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span (kroneckerBilinear (R := ℂ) ((pq (R := K) v h t).map ιc)) (comm_span _ s))
  rintro _ ⟨_, ⟨u, r, s, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨rfl, h, t, u, p, q, r, s, rfl⟩, by ext; exact (map_mul ιc _ _).symm⟩
variable (v) in
def ρ (o : BoxSides c.b (Fin n)) (h : ∀ j, c.Gx.ι j → LevelMatrix₂ c j (c.Zn j)) (t : ∀ j, LevelMatrix₂ c j (PS n ℂ)) := shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o fun j σ => pq v (h j σ) (t j)
theorem ρ_span (o) {h t} (p : ∀ σ, Pat (X j) (Y j) (h j σ)) (q : Pat (X j) (Y j) (t j)) : ρ v o h t j ∈ Submodule.span ℂ
    {s | ∃ h t σ F, Pat (X j) (Y j) h ∧ Pat (X j) (Y j) t ∧ s = (pq (R := K) v h t).map ιc ⊗ₖ (single σ σ (1 : ℂ) ⊗ₖ jH (o.e j) F)} := by
  let L : c.Gx.ι j → Matrix ((P v).ι j) ((P v).ι j) (PS n ℂ) → Matrix (((FrameProductIndex v).mul (c.Gx.mul o.ix)).ι j) (((FrameProductIndex v).mul (c.Gx.mul o.ix)).ι j) ℂ := fun σ m y x =>
    (single σ σ (1 : ℂ) ⊗ₖ jH (o.e j) (c.pm _ (.lin (h j σ)) y.1.1 x.1.1 * m y.1.2 x.1.2)) y.2 x.2
  have e : ρ v o h t j = ∑ σ, L σ ((1 : PS n ℂ) • tq v j (.lin (t j))) := by
    ext y x
    rw [one_smul, Matrix.sum_apply, Finset.sum_eq_single y.2.1 (fun σ _ n => by simp [L, n]) (by simp)]
    simp only [L, ρ, shM, kroneckerMap_apply, single_apply, true_and, ite_mul, one_mul, zero_mul]; rfl
  rw [e]
  refine Submodule.mem_span.2 fun U hU => ?_
  refine Submodule.sum_mem _ fun σ _ => Submodule.span_induction (p := fun m _ => ∀ F : PS n ℂ, L σ (F • m) ∈ U) ?_ (fun F => ?_) (fun s t _ _ a b F => ?_)
    (fun r t _ a F => by rw [smul_smul]; exact a _) (linear_action_mem_span_pattern (MvPowerSeries.C.comp (ιc (K := K))) q) 1
  · rintro _ ⟨a, m, rfl⟩ F
    refine hU ⟨_, a, σ, F, p σ, m, ?_⟩
    ext y x
    simp only [L]
    rw [← permutationMatrix_map (MvPowerSeries.C.comp (ιc (K := K))), Matrix.smul_apply, map_apply, map_apply, smul_eq_mul, mul_comm F, ← mul_assoc, ← map_mul, map_mul (jH _),
      RingHom.comp_apply, jetHom_C, smul_one_mul, kronecker_smul]; rfl
  · rw [show L σ (F • 0) = 0 by ext; simp [L]]; exact zero_mem _
  · rw [show L σ (F • (s + t)) = L σ (F • s) + L σ (F • t) by
      ext y x; rw [smul_add, Matrix.add_apply]; simp only [L]; rw [Matrix.add_apply, mul_add, map_add, kronecker_add]; rfl]; exact add_mem (a F) (b F)

end TranscendenceDegreeOne.E.Ca
