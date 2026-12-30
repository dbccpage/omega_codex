import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.SplitPointsDigits
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.SplitPointsStatement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.SubstitutionMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.JetsAtIntegerNodes
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.ReductionHeights

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
namespace Nw
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S Rc
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open JetTheory hiding cop
open JetTheory.FiniteVariables U MumfordTateTateForms.LG TranscendenceDegreeOne.E.Cx
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {a a₀ q : BoxSides c.b c.V} {M : ExponentialSizeIndexSets c.b}
theorem π_fun : ∀ᶠ j in c.UU, ∀ h, FunOf (CoordinateRestriction₂ (c.Base j)) (variableMap₂ (c.π j h) (CoordinateRestriction₂ (c.Base j))) := by
  filter_upwards [c.ν_eq, c.Q_top.eventually_ge_atTop 2] with j N Q h ω ω' e
  have two : 2 ≤ l ^ c.ν j := by
    have := (Q.trans (Nat.le_self_pow (by have := c.lam_ge; omega) _)).trans N.1
    rw [mul_comm, pow_mul] at this
    exact by_contra fun z => absurd (this.trans (Nat.pow_le_pow_left (show _ ≤ 1 by omega) 2)) (by simp)
  obtain ⟨ω, rfl⟩ := (c.π j h).1.surjective ω
  obtain ⟨ω', rfl⟩ := (c.π j h).1.surjective ω'
  have z : ∀ x ∈ c.Base j, ω x = ω' x := fun x m => (congrFun ((c.π j h).1.symm_apply_apply ω) x).symm.trans
    ((congrFun e ⟨x, m⟩).trans (congrFun ((c.π j h).1.symm_apply_apply ω') x))
  refine funext fun ⟨x, m⟩ => show (c.π j h).1 ω x = (c.π j h).1 ω' x from ?_
  by_cases u : ∃ y, x = nm (l ^ c.ν j) (c.nl j (.inl y))
  · obtain ⟨y, rfl⟩ := u
    refine (Vars.letter two _).injective (congrFun ((c.π_eq j h ω).1.trans (Eq.trans ?_ (c.π_eq j h ω').1.symm)) y)
    have m₁ y : nm (l ^ c.ν j) (c.nl j (.inl y)) ∈ c.Base j := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
    have m₂ y : nm (c.μ' j) (c.nl j (.inr y)) ∈ c.Base j := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
    have m₃ y : nm (c.μ () j) (c.nc j y) ∈ c.Base j := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))
    simp only [Rc.ξ, iv, coord, z _ (m₁ _), z _ (m₂ _), z _ (m₃ _)]
  · rw [(c.π_eq j h ω).2 x (not_exists.1 u), (c.π_eq j h ω').2 x (not_exists.1 u), z x m]
section
variable {b : PeriodBoundConeSystems.Base} {F R : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (R j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b R) {M X β ν : ExponentialSizeIndexSets b} (ρ : PeriodBoundConeSystems.RenamingFamily X)
abbrev fW (j) (y : (M.mul ν).ι j × (X.mul β).ι j) : (((X.mul M).mul β).mul ν).ι j := (((y.2.1, y.1.1), y.2.2), y.1.2)
theorem bjW : IsAlmostBijective ((M.mul ν).mul (X.mul β)) (((X.mul M).mul β).mul ν) fW := .of (fun _ y => ((y.1.1.2, y.2), y.1.1.1, y.1.2)) (fun _ _ => rfl) fun _ _ => rfl
abbrev id' (y : S.X M) := cop S (κ := X.mul M) X (fun _ x => (x.2, x.1)) ρ y
theorem widen_unitIndex (y) : cop S (ι := X.mul (M.mul ν)) (κ := ((X.mul M).mul β).mul ν) β (fun _ x => (((x.1.1, x.1.2.1), x.2), x.1.2.2)) 1 (id' S (M := M.mul ν) ρ y) =
    cop S (X.mul β) fW (fun j x => ρ j x.1) y := by
  rw [cop_cop S .swap _ (IsAlmostBijective.of (ι := (X.mul (M.mul ν)).mul β) (κ := ((X.mul M).mul β).mul ν) (fun _ y => ((y.1.1.1, y.1.1.2, y.2), y.1.2)) (fun _ _ => rfl) fun _ _ => rfl)]
  simp only [Pi.one_apply, one_mul]
theorem cn₀ (y : S.X M) : S.cp (ν := ν) 1 (S.cp (ν := β) 1 (id' S ρ y)) = cop S (X.mul β) fW (fun j x => ρ j x.1) (S.cp 1 y) := by
  have u : IsAlmostBijective (M.mul (X.mul β)) ((X.mul M).mul β) fun _ y => ((y.2.1, y.1), y.2.2) := .of (fun _ y => (y.1.2, y.1.1, y.2)) (fun _ _ => rfl) fun _ _ => rfl
  rw [copy_eq_copyOperator S 1 y, cop_cop S .id _ bjW, copy_eq_copyOperator S 1 (id' S ρ y), cop_cop S .swap _ .id, copy_eq_copyOperator, cop_cop S u _ .id]
  exact cop_eq S (IsAlmostBijective.of (ι := M.mul ((X.mul β).mul ν)) (κ := ((X.mul M).mul β).mul ν) (fun _ y => (y.1.1.2, (y.1.1.1, y.1.2), y.2)) (fun _ _ => rfl) fun _ _ => rfl) _
    (IsAlmostBijective.of (ι := M.mul (ν.mul (X.mul β))) (κ := ((X.mul M).mul β).mul ν) (fun _ y => (y.1.1.2, y.2, y.1.1.1, y.1.2)) (fun _ _ => rfl) fun _ _ => rfl)
    (fun _ => Prod.swap) (.of_forall fun _ _ => ⟨by simp, fun _ => rfl⟩) y
end
theorem widen_eq₂ (y) : Cx.wid (M := M) (E.NodeModuleSystem v) a y = cop (c.pl v).S (c.Fx.mul c.β) fW (fun j x => c.π j (c.eF j x.1)) y := widen_unitIndex (c.pl v).S _ y
theorem splitPoint_aux_eq (y) : cn (M := M) (E.NodeModuleSystem v) a y = cop (c.pl v).S (c.Fx.mul c.β) fW (fun j x => c.π j (c.eF j x.1)) ((c.pl v).S.cp 1 y) := cn₀ (c.pl v).S _ y
theorem cast₄ {X M β ν R : Type} [DecidableEq X] [DecidableEq β] [CommRing R] (s : Matrix M M ℤ) (t : Matrix ν ν ℤ) :
    intCastMatrix₂ R ((((1 : Matrix X X ℤ) ⊗ₖ s) ⊗ₖ (1 : Matrix β β ℤ)) ⊗ₖ t) = ((1 ⊗ₖ s.map (Int.castRingHom R)) ⊗ₖ 1) ⊗ₖ intCastMatrix₂ R t := Matrix.ext fun y x =>
  (Int.cast_mul _ _).trans (congrArg (· * _) (by simp [one_apply]))
theorem sg₄ {X M β ν R : Type} [Fintype M] [DecidableEq M] [Fintype (((X × M) × β) × ν)] [DecidableEq (((X × M) × β) × ν)] [CommRing R] (f : M → R)
    (r : Matrix X X R) (s : Matrix M M R) (t : Matrix β β R) (u : Matrix ν ν R) :
    diagonal (fun y : ((X × M) × β) × ν => f y.1.1.2) * (((r ⊗ₖ s) ⊗ₖ t) ⊗ₖ u) = ((r ⊗ₖ (diagonal f * s)) ⊗ₖ t) ⊗ₖ u := by
  ext; simp only [kroneckerMap_apply, diagonal_mul]; ring
theorem kronecker_mul_reindexMatrix_comm {b : PeriodBoundConeSystems.Base} {M X β ν : ExponentialSizeIndexSets b} {R : Type} [CommRing R] {j} (s : Matrix (M.ι j) (M.ι j) R) (t : Matrix (ν.ι j) (ν.ι j) R) :
    (((1 : Matrix (X.ι j) (X.ι j) R) ⊗ₖ s) ⊗ₖ (1 : Matrix (β.ι j) (β.ι j) R)) ⊗ₖ t * mx _ (fW j) = mx _ (fW j) * (s ⊗ₖ t) ⊗ₖ (1 : Matrix ((X.mul β).ι j) ((X.mul β).ι j) R) :=
  (mul_functionMatrix _ _).trans (Eq.trans (by ext; simp [one_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl)
    (permMatrix_mul_eq_submatrix ⟨fW j, fun y => ((y.1.1.2, y.2), y.1.1.1, y.1.2), fun _ => rfl, fun _ => rfl⟩ _).symm)
variable (v a) in
abbrev binomialDigitMatrix : Mat (fun _ => ℤ) a.ix a.ix := fun j => .of fun e' e => ∏ y, (((e y : ℕ).choose (e' y % qK v j) * (e' y / qK v j) ^ (e y - e' y % qK v j) : ℕ) : ℤ)
theorem cast_binomialDigitMatrix_eq (R : Type) [CommRing R] (j) : intCastMatrix₂ R (binomialDigitMatrix v a j) =
    .of fun e' e => ∏ y, (((e y : ℕ).choose (e' y % qK v j) * (e' y / qK v j) ^ (e y - e' y % qK v j) : ℕ) : R) :=
  Matrix.ext fun _ _ => (Int.cast_prod _ _).trans (Finset.prod_congr rfl fun _ _ => Int.cast_natCast _)
theorem eq_jet_kronecker_binomialDigitMatrix : jb v a = fun j => jet v j (v j).k ⊗ₖ intCastMatrix₂ (v j).k (binomialDigitMatrix v a j) := funext fun j => by rw [cast_binomialDigitMatrix_eq]; rfl
variable (I : c.WindowInRange v) (H : IsPowerMultipleOfSide v a a₀ q)
include I H
theorem admissible_splitPointMatrix : IsQuasiIsomorphism₂ (k := (c.pl v).K) (fun j => intCastMatrix₂ _ (binomialDigitMatrix v a j)) ∧ IsQuasiIsomorphism₂ (k := c.F.L) fun j => intCastMatrix₂ _ (binomialDigitMatrix v a j) := by
  refine ⟨.unit ?_, .unit (H.mono fun j s => by
    rw [cast_binomialDigitMatrix_eq]; exact unit_pi (t := fun y => Matrix.of fun e' e => _) fun y => jet_one (s y).2.1 fun _ _ _ _ => Nat.cast_inj.1)⟩
  filter_upwards [H, I.bd, c.τ_pos] with j s b t
  have : CharP (v j).k (v j).p.1 := (CharP.charP_iff_prime_eq_zero (v j).p.2).2 (by
    rw [← map_natCast (v j).ρ]; exact Ideal.Quotient.eq_zero_iff_mem.2 (v j).mem)
  rw [cast_binomialDigitMatrix_eq]
  refine unit_pi (t := fun y => Matrix.of fun e' e => _) fun y => jet_one (s y).2.1 fun x h x' h' e => ?_
  have := (Nat.le_mul_of_pos_right _ t).trans (s y).2.2.2
  exact Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast _ (v j).p.1).1 e) (by omega) (by omega)
variable (G : Alg v)
include G
theorem new₁ {x} (s : Sp v a x) {τ : Type} [Fintype τ] {d : τ → ℕ} {W} (N : New v c.Base W)
    (p : ∀ (y : c.K.S.X (c.SideAuxiliaryType (P v) a)) (e : ∀ j, _ → ℕ) (V : ℕ → ℕ → τ → NameSampleSpace → ℤ) (h : ℕ → ℕ → Ren),
      (∀ᶠ j in c.UU, ∀ t, SplitPointNameCondition v c.Base j (V j t) ∧ FunOf (CoordinateRestriction₂ (c.Base j)) (variableMap₂ (h j t) (CoordinateRestriction₂ (c.Base j)))) → c.K.S.gr e 1 y = y → RenamingConditionForNameSets c.Base y →
      0 ≤ ip (c.red v y) ((c.pl v).S.par fun j u => h j (e j u) • zq v j d (V j (e j u)))) : 0 ≤ ip (c.red v x) (Cx.wid (E.NodeModuleSystem v) a (nb v a d W)) := by
  obtain ⟨qt, qK'⟩ := admissible_splitPointMatrix I H
  have q' : IsQuasiIsomorphism₂ (jb v a) := by rw [eq_jet_kronecker_binomialDigitMatrix]; exact G.jetq.kron qt
  choose d₁ i₁ using fun j => exists_injective_nat (c.LevelEntryIndex j → ℤ)
  obtain ⟨d₂, i₂⟩ := exists_injective_nat (c.V → ℕ)
  have i₀ j : Function.Injective fun y : c.Fx.ι j => (equivFin _ y : ℕ) := Fin.val_injective.comp (Equiv.injective _)
  have q₁ := (IsQuasiIsomorphism₂.one (ι := (FrameProductIndex v).mul c.β)).kron qK'
  have o : ∀ {t : Mat c.F.L (P v) (P v)} (u : IsQuasiIsomorphism₂ t), _ := fun u => (((IsQuasiIsomorphism₂.one (ι := c.Fx)).kron u).kron (.one (ι := c.β))).kron (.one (ι := a.ix))
  have q₂ := o G.jetK
  let J : Mat (fun _ => ℤ) (c.SideAuxiliaryType (P v) a) (c.SideAuxiliaryType (P v) a) := fun j => ((1 ⊗ₖ jet v j ℤ) ⊗ₖ 1) ⊗ₖ binomialDigitMatrix v a j
  have zJ : ∀ j (R : Type) [CommRing R], intCastMatrix₂ R (J j) = ((1 ⊗ₖ jet v j R) ⊗ₖ 1) ⊗ₖ intCastMatrix₂ R (binomialDigitMatrix v a j) := fun j R _ =>
    (cast₄ _ _).trans (by rw [jet_map])
  have n : ∀ j, intCastMatrix₂ _ (J j) * mx _ (fW j) = mx _ (fW j) * jb v a j ⊗ₖ (1 : Matrix ((c.Fx.mul c.β).ι j) ((c.Fx.mul c.β).ι j) _) := fun j => by
    rw [zJ, eq_jet_kronecker_binomialDigitMatrix]; exact kronecker_mul_reindexMatrix_comm _ _
  have qJ : IsQuasiIsomorphism₂ (k := (c.pl v).K) fun j => intCastMatrix₂ _ (J j) := by
    simpa only [zJ] using (((IsQuasiIsomorphism₂.one (ι := c.Fx)).kron G.jetq).kron (.one (ι := c.β))).kron qt
  have e₁ : c.K.S.op (fun j => intCastMatrix₂ _ (J j)) x = _ := (congrArg (c.K.S.op · x) (funext fun j => by
    rw [zJ, ← mul_kronecker_mul, one_mul, mul_one])).trans (c.K.S.op_mul _ _ q₁ q₂ x)
  have e₂ : c.K.S.op (fun j => intCastMatrix₂ _ (J j)) x = _ := (congrArg (c.K.S.op · x) (funext fun j => by
    rw [zJ, ← mul_kronecker_mul, one_mul, mul_one])).trans (c.K.S.op_mul _ _ q₂ q₁ x)
  have k := p (c.K.S.op (fun j => intCastMatrix₂ _ (J j)) x) (fun j y => (equivFin _ y.1.1.1 : ℕ).pair ((d₁ j (node v j y.1.1.2)).pair (d₂ fun u => y.2 u / qK v j)))
    (fun j i => W j ((d₁ j).invFun i.unpair.2.unpair.1) fun u => (d₂.invFun i.unpair.2.unpair.2 u : ℕ))
    (fun j i => c.π j (c.eF j ((fun y : c.Fx.ι j => (equivFin _ y : ℕ)).invFun i.unpair.1))) ((N.and π_fun).mono fun _ N _ => ⟨N.1 _ _, N.2 _⟩)
  simp only [Nat.unpair_pair, Function.leftInverse_invFun (i₁ _) _, Function.leftInverse_invFun i₂ _, Function.leftInverse_invFun (i₀ _) _] at k
  have T := tight_splitPoint_at_place I (ι := (P v).mul a.ix) d fun j y => W j (node v j y.1) fun u => (y.2 u / qK v j : ℕ)
  refine le_of_le_of_eq ?_ ((congrArg₂ ip (int_red J qJ x) ((congrArg _ (widen_eq₂ _)).trans ((op_cop _ bjW _ bjW q' qJ (.of_eq (.of_forall n)) _).trans
    ((congrArg _ ((inv_eq _ (op_bij _ q')).1 rfl).symm).trans (cop_par _ bjW _ _ T _ (tight_renaming_smul (κ := c.SideAuxiliaryType (P v) a) T (fun j y => c.π j (c.eF j y.1.1.1)) fun _ y => (y.1.1.2, y.2))
      (tight_renaming_smul (κ := ((P v).mul a.ix).mul (c.Fx.mul c.β)) T (fun j y => c.π j (c.eF j y.2.1)) fun _ y => y.1) (.of_forall fun _ _ => rfl))))).symm).trans
    (((c.pl v).S.op_iso _ qJ).cone_inner_map_map _ _))
  have z₁ : ∀ {α β : Type} [DecidableEq α] {t : Matrix β β K} {y y'}, ((1 : Matrix α α K) ⊗ₖ t) y y' ≠ 0 → y.1 = y'.1 := fun h =>
    by_contra fun e => left_ne_zero_of_mul h (one_apply_ne e)
  refine k (split_two ((congrArg (SplitPointSignCondition _) e₁).mpr (((SplitPointSignCondition.of s.2.1).op q₂ fun _ _ _ h => ?_).op q₁ fun _ _ _ h => by rw [z₁ h]))
    (.of (split_two ((congrArg (SplitPointSignCondition _) e₁).mpr (SplitPointSignCondition.op (fun u => ?_) q₁ fun _ _ _ h => by rw [z₁ h]))
    ((congrArg (SplitPointSignCondition _) e₂).mpr ((splitting_digit s.1 _ qK' (fun j y x => congrFun₂ (cast_binomialDigitMatrix_eq _ j) y x) d₂).op q₂ fun _ _ _ h => ?_))))) fun r o => ?_
  · rw [z₁ (left_ne_zero_of_mul (left_ne_zero_of_mul h))]
  · refine (c.K.S.op_mul _ _ (admissible_splitPointMap _ u) q₂ x).symm.trans ((congrArg (c.K.S.op · x) (funext fun j => ?_)).trans (s.2.2.2 fun j y => u j (d₁ j y)))
    exact sg₄ (fun y => ((u j (d₁ j (node v j y)) : ℤ) : K)) _ _ _ _
  · rw [by_contra fun e => right_ne_zero_of_mul h (one_apply_ne e)]
  · exact (congrArg _ e₁).trans ((c.K.S.rename_operator_comm _ _ q₁ _).trans ((congrArg _ ((c.K.S.rename_operator_comm _ _ q₂ _).trans (congrArg _ (s.2.2.1 r o)))).trans e₁.symm))
theorem splitPoint_eq_copy_inv {τ : Type} [Fintype τ] (d : τ → ℕ) (V : ∀ j, (c.LevelEntryIndex j → ℤ) → τ → NameSampleSpace → ℤ) : nb v a d (fun j u _ => V j u) =
    (c.pl v).S.cp 1 (inv _ ((c.pl v).S.op (κ := WindowMonomialIndex v) fun j => jet v j _) ((c.pl v).S.par fun j s => zq v j d (V j (node v j s)))) := by
  have t := (admissible_splitPointMatrix I H).1
  rw [nb, eq_jet_kronecker_binomialDigitMatrix]
  refine (inv_eq _ (op_bij _ (G.jetq.kron t))).2 (Eq.trans ?_ ((c.pl v).S.copies_operator_compat 1 1 _ _ G.jetq t (.of_forall fun _ _ _ _ => rfl) _).symm)
  rw [← (inv_eq _ (op_bij _ G.jetq)).1 rfl, (c.pl v).S.partition_copy _ _ (tight_splitPoint_at_place I _ _)]
  exact congrArg _ (funext₂ fun _ _ => (one_smul Ren _).symm)
theorem new₂ (y) (h : ∀ (τ : Type) [Fintype τ] (d : τ → ℕ) W, HullContext.DepthCondition k d → New v c.Base W → 0 ≤ ip y (Cx.wid (E.NodeModuleSystem v) a (nb v a d W)))
    {σ : Type} [Fintype σ] {d : σ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} (l : HullContext.DepthCondition k d) (R : RegQ v σ ρ 0) : 0 ≤ ip y (cn (E.NodeModuleSystem v) a (nz v d (c.sg ρ) 0)) := by
  obtain ⟨η, u, _, w⟩ := G.jetq.inv
  have e : inv _ ((c.pl v).S.op (κ := WindowMonomialIndex v) fun j => jet v j _) = (c.pl v).S.op η :=
    funext fun y => (inv_eq _ (op_bij _ G.jetq)).2 (by rw [← Sys.op_mul _ _ _ G.jetq u, Sys.op_nr _ _ _ .one w, Sys.op_one])
  have i := (cop_iso (c.pl v).S (bjW (M := WindowMonomialIndex v) (β := c.β) (ν := a.ix)) fun j x => c.π j (c.eF j x.1)).comp (((c.pl v).S.cp_iso (ν := a.ix) 1).comp ((c.pl v).S.op_iso η u))
  have U : Hh (ι := WindowMonomialIndex v) (fun j => (v j).p) (2 * k) c.lg (fun j s α => Rc.form j (node v j s) (c.sg ρ j α) + 0) := R.hat
  have z : (c.pl v).S.par (fun j s => zq v j d fun α => Rc.form j (node v j s) (c.sg ρ j α) + 0) = _ :=
    (congrArg _ (funext₂ fun _ _ => jetSum_eq_of_coefficients _ _ _)).trans (limit_intJetSum_eq_finsetBoxSum I.sc (fun _ => sum_jetCoeff_le_one _) (c.pl v).S U)
  rw [splitPoint_aux_eq, show nz v d (c.sg ρ) 0 = _ from (congrFun e _).trans (congrArg _ z)]
  refine ((Finset.sum_nonneg fun α _ => ?_).trans (JetTheory.inner_finsetBoxSum _ _ _)).trans_eq (congrArg _ (map_finsetBoxSum_of_iso i _ _).symm)
  have := star_mem (𝓘 := c.Base) I (𝒟 := {z | 0 ≤ ip y (cop _ _ fW _ ((c.pl v).S.cp 1 ((c.pl v).S.op η z)))}) ⟨by simp [show cop _ _ _ _ _ = _ from i.zero], fun s z m => by
      rw [Set.mem_setOf, show cop _ _ _ _ _ = _ from i.smul s z, coneInner_smul_right]; exact mul_nonneg s.2 m, fun z m z' m' => by
      rw [Set.mem_setOf, show cop _ _ _ _ _ = _ from i.box z z']; exact (add_nonneg m m').trans (coneInner_box_superadditive _ _ _)⟩ ((isClosed_convex_inner_halfspace y 0).1.preimage i.1.continuous) (r := d α) (n := node v) (fun V N =>
    (h _ (fun _ => d α) (fun j u _ => V j u) (fun _ => l α) (N.mono fun _ N u _ => N u)).trans_eq
      (congrArg _ ((widen_eq₂ _).trans (congrArg _ ((splitPoint_eq_copy_inv I H G _ V).trans (congrArg _ (congrFun e _)))))))
    (B := fun j u => Rc.form j u (c.sg ρ j α) + 0) (fun j u ω ω' z => by
      have s y : ω (nm (c.μ () j) (c.nc j y)) = ω' _ := congrFun z ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))⟩
      simp only [add_zero, Rc.form, Rc.ξ, iv, coord, s]) (U.sub (e := fun _ => α) (Function.injective_of_subsingleton _))
  exact le_of_le_of_eq this (congrArg (fun z => ip y (cop _ _ fW _ ((c.pl v).S.cp 1 ((c.pl v).S.op η ((c.pl v).S.par z))))) (funext₂ fun _ _ => jetSum_eq_of_coefficients _ _ _))
end Nw
open Nw in
theorem splitPointsStatement_holds : SplitPointsStatement := fun k A dg 𝒮 𝒮₁ => (at₀ k A dg 𝒮 𝒮₁).mono fun _ t _ _ _ _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ _ R => by
  filter_upwards [Rc.most_in, prod_of (t _ _ _ c.toRc e₁ e₂ e₃ e₄), R.reg.2] with v I p r _ a a₀ q H x s
  have h := fun (τ : Type) [Fintype τ] (d : τ → ℕ) W (l : HullContext.DepthCondition k d) N => new₁ I H (R.alg v I).1 s (W := W) N fun y e V h => p _ τ d _ y e V h l
  exact ⟨h, fun σ _ d ρ l i => new₂ I H (R.alg v I).1 _ h l (r σ ρ 0 i ⟨0, .of_forall fun _ => ⟨∅, fun _ _ _ _ => rfl, by simp⟩⟩)⟩

end TranscendenceDegreeOne.E
