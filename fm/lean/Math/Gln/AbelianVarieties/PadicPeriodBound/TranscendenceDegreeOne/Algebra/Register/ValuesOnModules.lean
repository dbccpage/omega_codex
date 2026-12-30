import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.MonomialMatrices
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.JetsToModules

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MvPolynomial hiding funext
open Vl
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open Lg
theorem congr_left_arg {α β γ : Type*} (f : α → β → γ) {a a' : α} {b : β} (h : a = a') : f a b = f a' b := h ▸ rfl
section
variable {τ R R' : Type} [Fintype τ] [DecidableEq τ] [CommRing R] [CommRing R'] (n : τ → ℕ)
def BoxValueMatrix (p : τ → R) : Matrix (ExponentBox₅ n) (ExponentBox₅ n) R := fun c a => ∏ v, (p v + (c v : ℕ)) ^ (a v : ℕ)
def bn (η : τ → R) : Matrix (ExponentBox₅ n) (ExponentBox₅ n) R := fun c a => ∏ v, η v ^ (a v - c v : ℕ) * (a v : ℕ).choose (c v)
def av (p : τ → R) : MvPolynomial τ ℤ →+* R := (aeval p).toRingHom
@[simp] theorem evalAt_X₂ (p : τ → R) (v) : av p (X v) = p v := aeval_X _ _
theorem polynomialValue_map (f : R →+* R') (p : τ → R) (P) : f (av p P) = av (fun v => f (p v)) P :=
  DFunLike.congr_fun (ringHom_ext' (f := f.comp (av p)) (RingHom.ext_int _ _) (by simp)) P
theorem evalAt_monomial₂ (p : τ → R) (s a) : av p (monomial s a) = a * ∏ v, p v ^ s v := (aeval_monomial _ _ _).trans (by simp [Finsupp.prod_fintype])
theorem shiftedGridMatrix_map (f : R →+* R') (p : τ → R) : (BoxValueMatrix n p).map f = BoxValueMatrix n fun v => f (p v) := by ext; simp [BoxValueMatrix]
theorem boxBinomialMatrix_map (f : R →+* R') (p : τ → R) : (bn n p).map f = bn n fun v => f (p v) := by ext; simp [bn]
theorem boxValueMatrix_add (p η : τ → R) : BoxValueMatrix n (p + η) = BoxValueMatrix n p * bn n η := Matrix.ext fun c a => by
  simp only [BoxValueMatrix, bn, mul_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (f := fun v (i : Fin (n v)) => (p v + (c v : ℕ)) ^ (i : ℕ) * (η v ^ (a v - i : ℕ) * (a v : ℕ).choose i))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Fin.sum_univ_eq_sum_range fun i => (p v + (c v : ℕ)) ^ i * (η v ^ (a v - i : ℕ) * (a v : ℕ).choose i), Pi.add_apply, add_right_comm, add_pow]
  simp only [mul_assoc]
  exact Finset.sum_subset (Finset.range_mono (a v).2) fun i _ h => by rw [Nat.choose_eq_zero_of_lt (by simpa using h)]; simp
theorem binomialMatrix_X : bn n X = bin ℤ n n := Matrix.ext fun c a => by
  rw [bin, sh_mon, monomial_eq, Finsupp.prod_fintype _ _ (by simp)]; simp [bn, Finset.prod_mul_distrib, mul_comm]
theorem isUnit_binomialMatrix (η : τ → R) : IsUnit (bn n η) := by
  have := ((isUnit_iff_isUnit_det _).2 (bin_unit (k := ℤ) (n := n))).map (av η).mapMatrix
  rw [← binomialMatrix_X, RingHom.mapMatrix_apply, boxBinomialMatrix_map] at this
  simpa using this
theorem shiftedGridMatrix_eq_aeval (p : τ → R) : BoxValueMatrix n p = cy mon (.pi fun c : ExponentBox₅ n => (aeval fun v => p v + (c v : ℕ)).toLinearMap) := by
  ext; simp [cy, BoxValueMatrix, aeval_monomial, Finsupp.prod_fintype]
theorem isUnit_boxValueMatrix_zero {K : Type} [Field K] (h : ∀ v, ∀ a : ℕ, 0 < a → a < n v → (a : K) ≠ 0) : IsUnit (BoxValueMatrix n (0 : τ → K)) := by
  convert ev_unit (K := K) (mo := mon (e := n)) (fun _ _ => mon_inj.1) (fun e s l => ex_mon fun v => (l v).trans_lt (e v).2) fun e v a p l => h v a p (l.trans_lt (e v).2)
  ext; simp [BoxValueMatrix, monomialMatrix_eval_apply]
theorem degreeOf_shiftedGridMatrix_le (c a : ExponentBox₅ n) (u) : (BoxValueMatrix n X c a : MvPolynomial τ ℤ).degreeOf u ≤ n u := (degreeOf_prod_le _ _ _).trans
  ((Finset.sum_le_sum (g := fun v => if u = v then n v else 0) fun v _ => (degreeOf_pow_le _ _ _).trans ((Nat.mul_le_mul (a v).2.le
    ((degreeOf_add_le _ _ _).trans (max_le (degreeOf_X _ _).le (by rw [← map_natCast C, degreeOf_C]; exact Nat.zero_le _)))).trans (by simp))).trans (by simp))
end
structure BoxFamily (b : Base) (τ : ℕ → Type) [∀ j, Fintype (τ j)] [∀ j, DecidableEq (τ j)] where
  n : ∀ j, τ j → ℕ
  pos : ∀ j v, 0 < n j v
  small : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (card (ExponentBox₅ (n j))) ≤ C * b.H₀ j
variable {b : Base} {F k τ : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {S : Sys W b k} {ι ι' μ : ExponentialSizeIndexSets b}
abbrev PolynomialHomFamily (τ k : ℕ → Type) [∀ j, CommRing (k j)] (ι : ExponentialSizeIndexSets b) := ∀ j, MvPolynomial (τ j) ℤ →+* Matrix (ι.ι j) (ι.ι j) (k j)
def IntertwinesOnGoodColumns (D : ∀ j, τ j → ℕ) (M : ∀ j, MvPolynomial (τ j) ℤ → Matrix (μ.ι j) (μ.ι j) (k j)) (E : ∀ j, μ.ι j → Prop) (φ : PolynomialHomFamily τ k ι) (A : Mat k ι μ) : Prop :=
  ∀ᶠ j in (b.U : Filter ℕ), ∀ P : MvPolynomial (τ j) ℤ, (∀ v, P.degreeOf v ≤ D j v) → ∀ y z, ¬E j z → (φ j P * A j) y z = (A j * M j P) y z
theorem IntertwinesOnGoodColumns.twI {i D : ℕ → ℕ} {m : U.IndexedModules k τ i μ} {m' : U.IndexedModules k τ i ι} {M E} {A : Mat k μ μ} {A'} (h : IntertwinesOnGoodColumns (fun j _ => D j) M E m.φ A) (h' : IntertwinesOnGoodColumns (fun j _ => D j) M E m'.φ A')
    (u : ∀ᶠ j in (b.U : Filter ℕ), IsUnit (A j)) (l : μ.Lil fun j => Set.ncard {z | E j z}) : U.TwI m m' (fun j => A' j * (A j)⁻¹) D := fun η e => by
  filter_upwards [h, h', u, ExponentialSizeIndexSets.Lil.iff.1 l η e] with j h h' u l
  have a : ∀ {ι : Type} {s t : Matrix ι (μ.ι j) (k j)}, (∀ y z, ¬E j z → s y z = t y z) → ∀ x ∈ zc (k j) (E j), s *ᵥ x = t *ᵥ x := fun h x a => funext fun y =>
    Finset.sum_congr rfl fun z _ => by
      by_cases e : E j z
      exacts [by rw [mem_zeroCoordinates_iff.1 a z e, mul_zero, mul_zero], congr_left_arg HMul.hMul (h y z e)]
  refine ⟨(zc _ (E j)).map (A j).mulVecLin, ?_, ?_⟩
  · have := codim_zeroCoordinates_le_card (k := k j) (E j)
    rw [← Nat.card_eq_fintype_card, cod] at this
    rw [← (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 u) _).finrank_eq]
    linarith [le_abs_self (Set.ncard {z | E j z} : ℝ), show (Nat.card {z // E j z} : ℝ) = Set.ncard {z | E j z} from rfl]
  · rintro P d _ ⟨x, hx, rfl⟩
    have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)
    rw [mulVecLin_apply, mulVec_mulVec x, a (h P d) x hx, mulVec_mulVec, mulVec_mulVec x, Matrix.mul_assoc, Matrix.mul_assoc, i, ← Matrix.mul_assoc _ (A j), i,
      Matrix.one_mul, Matrix.mul_one, mulVec_mulVec, a (h' P d) x hx]
variable [∀ j, Fintype (τ j)] [∀ j, DecidableEq (τ j)] (B : BoxFamily b τ)
namespace BoxFamily
abbrev ix : ExponentialSizeIndexSets b := { ι := fun j => ExponentBox₅ (B.n j), ne := fun j => ⟨fun v => ⟨0, B.pos j v⟩⟩, small := B.small }
abbrev tr (φ : PolynomialHomFamily τ k ι) : Mat k (B.ix.mul ι) (B.ix.mul ι) := fun j => thr (φ j) (BoxValueMatrix (B.n j) X)
abbrev swapMatrix₆ (k : ℕ → Type) [∀ j, Field (k j)] (ι μ : ExponentialSizeIndexSets b) : Mat k (μ.mul ι) (ι.mul μ) := fun j => mx (k j) (Equiv.prodComm _ _)
theorem quasiInvertible_swap : IsQuasiIsomorphism₂ (swapMatrix₆ k ι μ) := IsQuasiIsomorphism₂.equiv (ι := ι.mul μ) (κ := μ.mul ι) fun _ => Equiv.prodComm _ _
variable {B} {X₀ : S.X B.ix} {T : RenamingFamily B.ix} {φ φ₁ : PolynomialHomFamily τ k ι} {φ' : PolynomialHomFamily τ k ι'} {y y' : S.X ι}
variable (X₀ T φ y) in
def Val : Prop := S.op (B.tr φ) (S.cp 1 X₀) = S.op (swapMatrix₆ k ι B.ix) (S.cp T y)
theorem Val.uniq (h : Val X₀ T φ y) (h' : Val X₀ T φ y') : y = y' := (S.cp_iso T).1.injective ((op_bij S quasiInvertible_swap).1 (h.symm.trans h'))
theorem tr_eq (j) : B.tr φ j = BoxValueMatrix (B.n j) 0 ⊗ₖ (1 : Matrix (ι.ι j) (ι.ι j) (k j)) * thr (φ j) (bin ℤ _ _) := by
  have := blockSubst_intCast_eq_kronecker (φ j) (BoxValueMatrix (B.n j) 0)
  simp only [shiftedGridMatrix_map, Pi.zero_apply, map_zero] at this
  rw [tr, ← zero_add X, boxValueMatrix_add, blockSubst_mul, binomialMatrix_X]; exact congr_left_arg HMul.hMul this
theorem q_bin : IsQuasiIsomorphism₂ (ι := B.ix.mul ι) (κ := B.ix.mul ι) fun j => thr (φ j) (bin ℤ _ _) := .unit (.of_forall fun _ => isUnit_blockSubst _ ((isUnit_iff_isUnit_det _).2 bin_unit))
variable (u : ∀ᶠ j in (b.U : Filter ℕ), IsUnit (BoxValueMatrix (B.n j) (0 : τ j → k j)))
include u
theorem q_tr (φ : PolynomialHomFamily τ k ι) : IsQuasiIsomorphism₂ (B.tr φ) := by
  rw [funext (tr_eq (φ := φ))]; exact ((IsQuasiIsomorphism₂.unit (ι := B.ix) u).kron .one).mul q_bin
theorem Val.congr (h : Val X₀ T φ y) (e : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, φ j (X v) = φ₁ j (X v)) : Val X₀ T φ₁ y :=
  (congrFun (op_congr S (q_tr u φ) (e.mono fun j e => congr_left_arg thr (ringHom_ext' (RingHom.ext_int _ _) e))) _).trans h
omit u in
theorem op_swap_copies_op {ν : ExponentialSizeIndexSets b} {A : Mat k ι μ} (q : IsQuasiIsomorphism₂ A) (T : RenamingFamily ν) (y) : S.op (swapMatrix₆ k ι ν) (S.cp T (S.op A y)) =
    S.op (ι := ν.mul μ) (κ := ν.mul ι) (fun j => (1 : Matrix (ν.ι j) (ν.ι j) (k j)) ⊗ₖ A j) (S.op (swapMatrix₆ k μ ν) (S.cp T y)) := by
  rw [← operator_kronecker_copies S q, ← S.op_mul _ _ quasiInvertible_swap (q.kron .one), ← S.op_mul _ _ (IsQuasiIsomorphism₂.one.kron q) quasiInvertible_swap]
  exact congrArg (S.op · _) (funext fun j => by rw [permMatrix_mul_eq_submatrix, mul_functionMatrix]; exact Matrix.ext fun _ _ => mul_comm _ _)
omit u in
theorem tw_rank {K α β γ P : Type} [Field K] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [CommRing P] (t : Matrix α α P) (φ : P →+* Matrix β β K) (M : P → Matrix γ γ K)
    (A : Matrix β γ K) (E : γ → Prop) (h : ∀ a a' y z, ¬E z → (φ (t a a') * A) y z = (A * M (t a a')) y z) :
    ((thr φ t * (1 : Matrix α α K) ⊗ₖ A - (1 : Matrix α α K) ⊗ₖ A * of fun y z : α × γ => M (t y.1 z.1) y.2 z.2).rank : ℝ) ≤
      Set.ncard {z | E z} * card α := (rank_cols _ (fun z : α × γ => E z.2) fun y z e => sub_eq_zero.2 (by
    simpa [mul_apply, Fintype.sum_prod_type, one_apply, thr] using h y.1 z.1 y.2 z.2 e)).trans_eq (by
  rw [show {z : α × γ | E z.2} = Set.univ ×ˢ {z | E z} by ext; simp, Set.ncard_prod]; simp [mul_comm])
omit u in
theorem val₀ {Y : Mat k ι μ} {t : Mat k ι ι} {N : Mat k μ μ} (p : IsQuasiIsomorphism₂ t) (q : IsQuasiIsomorphism₂ Y) {f} (l : μ.Lil f) (h : ∀ᶠ j in (b.U : Filter ℕ), ((t j * Y j - Y j * N j).rank : ℝ) ≤ f j)
    (x) : S.op t (S.op Y x) = S.op Y (S.op N x) :=
  have n : IsNearMatrix (fun j => t j * Y j) fun j => Y j * N j := l.of_le (h.mono fun _ h => ⟨Nat.cast_nonneg _, h⟩)
  op_comm S p q q (IsQuasiIsomorphism₂.of_mul ((p.mul q).nr n) (.refl _)).2 n _
omit u in
theorem val₁ {ν : ExponentialSizeIndexSets b} {A : Mat k ι μ} {t : Mat k (ν.mul ι) (ν.mul ι)} {N : Mat k (ν.mul μ) (ν.mul μ)} (p : IsQuasiIsomorphism₂ t) (q : IsQuasiIsomorphism₂ A) {f} (l : μ.Lil f) (h : ∀ᶠ j in (b.U : Filter ℕ),
    ((t j * (1 : Matrix (ν.ι j) (ν.ι j) (k j)) ⊗ₖ A j - (1 : Matrix (ν.ι j) (ν.ι j) (k j)) ⊗ₖ A j * N j).rank : ℝ) ≤ f j * card (ν.ι j)) (x : S.X ν) :
    S.op t (S.cp 1 x) = S.op (ι := ν.mul μ) (κ := ν.mul ι) (fun j => (1 : Matrix (ν.ι j) (ν.ι j) (k j)) ⊗ₖ A j) (S.op N (S.cp 1 x)) := by
  rw [← op_fixed_auxMatrix S q x]
  exact val₀ (ι := ν.mul ι) (μ := ν.mul μ) p ((IsQuasiIsomorphism₂.one (ι := ν)).kron q) (l.mul ν).2 h _
omit u in
variable (B) in
def nm' (M : ∀ j, MvPolynomial (τ j) ℤ → Matrix (μ.ι j) (μ.ι j) (k j)) : Mat k (B.ix.mul μ) (B.ix.mul μ) := fun j => of fun y z => M j (BoxValueMatrix (B.n j) X y.1 z.1) y.2 z.2
theorem val_iff {M E} {A : Mat k ι μ} (q : IsQuasiIsomorphism₂ A) (h : IntertwinesOnGoodColumns B.n M E φ A) (l : μ.Lil fun j => Set.ncard {z | E j z}) (y) : Val X₀ T φ (S.op A y) ↔
    S.op (B.nm' M) (S.cp 1 X₀) = S.op (swapMatrix₆ k μ B.ix) (S.cp T y) := by
  have e := val₁ (S := S) (N := B.nm' M) (q_tr u φ) q l (h.mono fun j h => tw_rank (BoxValueMatrix (B.n j) X) (φ j) (M j) (A j) (E j) fun a a' => h _ (degreeOf_shiftedGridMatrix_le _ a a')) X₀
  exact (Eq.congr e (op_swap_copies_op q T y)).trans (op_bij S (IsQuasiIsomorphism₂.one.kron q)).1.eq_iff
theorem Val.tw {M E} {A : Mat k ι μ} {A' : Mat k ι' μ} {y} (v : Val X₀ T φ (S.op A y)) (q : IsQuasiIsomorphism₂ A) (q' : IsQuasiIsomorphism₂ A') (h : IntertwinesOnGoodColumns B.n M E φ A) (h' : IntertwinesOnGoodColumns B.n M E φ' A')
    (l : μ.Lil fun j => Set.ncard {z | E j z}) : Val X₀ T φ' (S.op A' y) := (val_iff u q' h' l y).2 ((val_iff u q h l y).1 v)
theorem Val.nil {𝔟 : ℕ → Type} [∀ j, CommRing (𝔟 j)] (r : ∀ j, 𝔟 j →+* Matrix (ι.ι j) (ι.ι j) (k j)) (p η : ∀ j, τ j → 𝔟 j) {e}
    (h : Uni S e (fun _ => bin ℤ _ _) X₀) (o : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, r j (η j v ^ e j v) = 0) (v : Val X₀ T (fun j => (r j).comp (av (p j))) y) :
    Val X₀ T (fun j => (r j).comp (av (p j + η j))) y := by
  have := jets_to_all_modules S e _ X₀ (fun j => (r j).comp (av (η j))) h (o.mono fun j o v => .inr (by simpa using o v)) q_bin
  refine Eq.trans (congrFun (congrArg _ (funext fun j => ?_)) _) ((S.op_mul _ _ (q_tr u _) q_bin _).trans ((congrArg _ this).trans v))
  simp only [tr, ← blockSubst_map, ← blockSubst_mul, ← binomialMatrix_X, shiftedGridMatrix_map, boxBinomialMatrix_map, evalAt_X₂]
  exact congrArg _ (boxValueMatrix_add _ _ _)
theorem Val.gr (v : Val X₀ T φ y) (d : ∀ j, ι.ι j → ℕ) (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ P y z, φ j P y z ≠ 0 → d j y = d j z) : S.gr d 1 y = y := by
  have f : ∀ {ι : ExponentialSizeIndexSets b} d, Fib (ι := ι) d 1 := fun _ _ _ _ _ => rfl
  have t : ∀ {ι κ : ExponentialSizeIndexSets b} {θ : Mat k κ ι} d d', IsQuasiIsomorphism₂ θ → (∀ᶠ j in (b.U : Filter ℕ), ∀ y z, θ j y z ≠ 0 → d' j y = d j z) → ∀ x, S.gr d' 1 (S.op θ x) = S.op θ (S.gr d 1 x) :=
    fun d d' q h => S.gr_op d d' 1 1 _ _ (f _) (f _) q q (h.mono fun j h => ⟨fun y z => ⟨fun l => by_contra fun n => l.ne (h y z n),
      by split_ifs with e; exacts [rfl, by_contra fun n => e (h y z n)]⟩, fun _ _ _ => rfl⟩)
  refine Val.uniq ?_ v
  have := congrArg (S.gr (ι := B.ix.mul ι) (fun j y => d j y.2) 1) v
  rwa [t (ι := B.ix.mul ι) (fun j y => d j y.2) _ (q_tr u φ) (h.mono fun j h y z => h _ _ _), t (ι := ι.mul B.ix) (fun j y => d j y.1) _ quasiInvertible_swap
    (.of_forall fun j y z n => by rw [show y = z.swap by simpa [mx] using n]; rfl),
    S.grading_copies_compat 0 _ 1 1 1 1 (f _) (f _) (by simp) (by simp), S.gr_zero, S.grading_copies_compat d _ 1 1 T T (f _) (f _) (by simp) (by simp)] at this
end BoxFamily

end TranscendenceDegreeOne.E
