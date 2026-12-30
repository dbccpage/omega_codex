import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.ValuesOnModules
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.Idempotent
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.Reduction
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.TracePowers
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.BaseChange

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lf
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S.Kv (le_one all')
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S (one)
open MumfordTateTateForms.LU

theorem tri_nil {k ν : Type} [CommRing k] [Fintype ν] [DecidableEq ν] {d : ν → ℕ} {t : Matrix ν ν k} (h : Tri d d t 0) : IsNilpotent t := by
  have : ∀ m a b, (t ^ m) a b ≠ 0 → d b + m ≤ d a := fun m => by
    induction m with
    | zero => intro a b n; rw [show a = b from not_not.1 fun z => n (by rw [pow_zero]; exact one_apply_ne z)]; rfl
    | succ m i =>
      intro a b n
      rw [pow_succ, Matrix.mul_apply] at n
      obtain ⟨c, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
      have := i a c (left_ne_zero_of_mul n)
      have := not_lt.1 (mt (h c b).1 (right_ne_zero_of_mul n))
      have : d c ≠ d b := fun z => right_ne_zero_of_mul n (((h c b).2.trans (if_pos z)).symm)
      omega
  exact ⟨Finset.univ.sup d + 1, Matrix.ext fun a b => not_not.1 fun n => by have := this _ a b n; have := Finset.le_sup (f := d) (Finset.mem_univ a); omega⟩
variable {b : Base} {k G : ℕ → Type} [∀ j, Field (k j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b k G} {ι κ μ ν β : ExponentialSizeIndexSets b}
  {V : Type} [Fintype V] [DecidableEq V] {e a q : BoxSides b V} {s : ∀ j, V → k j} {θ θ' : PM k V β β} {c : Bool}
abbrev pt (s : ∀ j, V → k j) : PolynomialModuleFamily k V (one b) := fun j => pts fun _ => s j
abbrev jt (e : BoxSides b V) (s : ∀ j, V → k j) : PolynomialModuleFamily k V (e.ix.mul (one b)) := fun j => T (e.e j) (pt (b := b) s j)
abbrev ev (s : ∀ j, V → k j) (θ : PM k V κ ι) : Mat k κ ι := fun j => (θ j).map (aeval (s j))
theorem quasiIso_jetModule_of_quasiIso_eval (l : e.HasLittleODegrees θ) (p : S.AsymptoticMatrixCondition (ev s θ)) : S.AsymptoticMatrixCondition (aM (JetModuleFamily k e) θ) :=
  quasiIso_mul_matrix (ψ := pt s) l ((qi1 p (one b)).nr (.of_eq (.of_forall fun j => by ext; simp [atM, pts])))
theorem quasiIso_jetAt_of_quasiIso_eval (p : S.AsymptoticMatrixCondition (ev s θ)) : S.AsymptoticMatrixCondition (aM (jt e s) θ) := (lw S).quasiIso_triangular (ι := β.mul (e.ix.mul (one b))) (κ := β.mul (e.ix.mul (one b))) _ _ _ _
  ((qi1 p _).nr (.of_eq (.of_forall fun j => by ext y x; simp [atM, T0_apply, pts, one_apply, Prod.ext_iff]))) (.of_forall fun j => atM_tri (T_tri _) (θ j))
theorem quasiIso_cyclic_jetAt : S.AsymptoticMatrixCondition (cyM ι e (jt e s) (μ := one b) fun j => inc _ _ fun v => ⟨0, e.pos j v⟩) := .left (.of_eq (.of_forall fun _ => by simp)) (.of_forall fun j => by
  obtain ⟨u, h⟩ := tau_left (ι := ι.ι j) (e := e.e j) (pt (b := b) s j)
  refine ⟨u * mx _ (((Equiv.prodAssoc _ _ _).symm.trans (asE _ _ _))), Eq.trans ?_ h⟩
  rw [Matrix.mul_assoc, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]; congr 1; ext y x
  rw [tau_eq]; exact cyc_T (Finsupp.ext fun _ => rfl) (y.1.1, y.2, y.1.2) x)
theorem jet_nil (j p) (h : aeval (s j) p = 0) : IsNilpotent (jt e s j p) := tri_nil (by
  convert T_tri (N := e.e j) (pt (b := b) s j) p; ext; simp [T0_apply, pts, h])
abbrev PolynomialMatrixTupleFamily (k : ℕ → Type) [∀ j, CommRing (k j)] (V : Type) (β : ExponentialSizeIndexSets b) := ∀ j, Option (β.ι j) → Matrix (β.ι j) (β.ι j) (MvPolynomial V (k j))
abbrev MatrixTupleBoxCondition (e : BoxSides b V) {R : ℕ → Type} [∀ j, CommRing (R j)] (A : PolynomialMatrixTupleFamily R V β) : Prop := PolynomialMatrixSetCondition e fun j => Set.range (A j)
structure FiniteFieldLiftData (S : UltrafilterModuleSystem b k G) (A : PolynomialMatrixTupleFamily k V β) (n : ℕ → ℕ) (s : ∀ j, V → k j) : Prop where
  alg : ∀ᶠ j in (b.U : Filter ℕ), FAlg (A j) ∧ ∃ (_ : Fintype (k j)) (K : ℕ), n j + 1 = card (k j) ^ K
  rk : ∀ j (t : Matrix (β.ι j) (β.ι j) (k j)), S.rk t = t.rank
  qT : S.AsymptoticMatrixCondition (ev s fun j => fT (A j))
variable {A : PolynomialMatrixTupleFamily k V β} {n : ℕ → ℕ}
theorem small_of_degreeOf_le {R : ℕ → Type} [∀ j, CommRing (R j)] {A : PolynomialMatrixTupleFamily R V β} {θ : PM R V β β} (u : MatrixTupleBoxCondition e A) {m : ℕ → ℕ} {C : ℕ} (l : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, m j * e.e j v ≤ C * a.e j v)
    (h : ∀ j v d, (∀ i x y, (A j i x y).degreeOf v ≤ d) → ∀ x y, (θ j x y).degreeOf v ≤ m j * d) : a.HasLittleODegrees θ := fun ε p =>
  ((u (ε / (C + 1)) (by positivity)).and l).mono fun j ⟨u, l⟩ x y v => by
    have := h j v ⌊ε / (C + 1) * e.e j v⌋₊ (fun i x y => Nat.le_floor (u _ ⟨i, rfl⟩ _ _ _)) x y
    have l : (m j : ℝ) * e.e j v ≤ (C + 1) * a.e j v := by exact_mod_cast (l v).trans (Nat.mul_le_mul_right _ C.le_succ)
    calc _ ≤ (m j : ℝ) * (ε / (C + 1) * e.e j v) := (Nat.cast_le.2 this).trans (by push_cast; gcongr; exact Nat.floor_le (by positivity))
      _ = ε / (C + 1) * (m j * e.e j v) := by ring
      _ ≤ ε / (C + 1) * ((C + 1) * a.e j v) := by gcongr
      _ = _ := by field_simp
theorem uniformlySmall_of_forall_small {R : ℕ → Type} [∀ j, CommRing (R j)] {I : ℕ → Type} [∀ j, Nonempty (I j)] {f : ∀ j, I j → Matrix (β.ι j) (β.ι j) (MvPolynomial V (R j))}
    (h : ∀ i : ∀ j, I j, e.HasLittleODegrees (ι := β) (κ := β) fun j => f j (i j)) : PolynomialMatrixSetCondition e fun j => Set.range (f j) := fun ε p => by
  by_contra n
  obtain ⟨i, z⟩ := exists_fun_eventually_of_eventually_exists ((Ultrafilter.eventually_not.2 n).mono fun j n => not_forall.1 (mt Set.forall_mem_range.2 n))
  exact ((h i ε p).and z).exists.elim fun _ a => a.2 a.1
abbrev t₁ {R : ℕ → Type} [∀ j, CommRing (R j)] (A : PolynomialMatrixTupleFamily R V β) (n : ℕ → ℕ) : PM R V β β := fun j => A j none ^ n j
abbrev t₂ {R : ℕ → Type} [∀ j, CommRing (R j)] (A : PolynomialMatrixTupleFamily R V β) (n : ℕ → ℕ) : PM R V β β := fun j => fP (A j) (n j)
def FiniteFieldBoxCondition (a e q : BoxSides b V) (n : ℕ → ℕ) : Prop := ∀ᶠ j in (b.U : Filter ℕ), ∀ v, q.e j v = n j + 1 ∧ a.e j v = e.e j v * q.e j v
theorem FiniteFieldBoxCondition.tm (h : FiniteFieldBoxCondition a e q n) : Tm a e q := h.mono fun _ h v => (h v).2
theorem FiniteFieldBoxCondition.le (h : FiniteFieldBoxCondition a e q n) {m : ℕ → ℕ} {C} (l : ∀ j, m j ≤ C * (n j + 1)) : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, m j * e.e j v ≤ C * a.e j v :=
  h.mono fun j h v => by rw [(h v).2, (h v).1, mul_comm (e.e j v), ← mul_assoc]; exact Nat.mul_le_mul_right _ (l j)
theorem FiniteFieldBoxCondition.sm {R : ℕ → Type} [∀ j, CommRing (R j)] {A : PolynomialMatrixTupleFamily R V β} (h : FiniteFieldBoxCondition a e q n) (u : MatrixTupleBoxCondition e A) : a.HasLittleODegrees (t₁ A n) ∧ a.HasLittleODegrees (t₂ A n) ∧ a.HasLittleODegrees (ι := β) (κ := β) (fun j => fT (A j)) ∧
    PolynomialMatrixSetCondition a (fun j => Set.range fun i => A j (some i) ^ (n j + 1)) ∧ PolynomialMatrixSetCondition a fun j => Set.range fun i => A j (some i) :=
  ⟨small_of_degreeOf_le u (h.le (C := 1) fun _ => by omega) fun _ _ _ d => degreeOf_matrix_pow_le (d _) _, small_of_degreeOf_le u (h.le (C := 1) fun _ => by omega) fun _ _ _ d _ _ => degreeOf_matrix_pow_le (d _) _ _ _,
    small_of_degreeOf_le u (m := fun _ => 3) (h.le (C := 3) fun _ => by omega) fun _ _ _ d => degreeOf_traceForm_le d,
    uniformlySmall_of_forall_small fun _ => small_of_degreeOf_le u (m := (n · + 1)) (h.le (C := 1) fun _ => by omega) fun _ _ _ d => degreeOf_matrix_pow_le (d _) _,
    uniformlySmall_of_forall_small fun _ => small_of_degreeOf_le u (m := fun _ => 1) (h.le (C := 1) fun _ => by omega) fun _ _ _ d _ _ => (d _ _ _).trans_eq (one_mul _).symm⟩
namespace FiniteFieldLiftData
variable (F : FiniteFieldLiftData S A n s)
include F
theorem ch : ∀ᶠ j in (b.U : Filter ℕ), FAlg (A j) ∧ ∃ (p K : ℕ) (_ : Fact p.Prime) (_ : CharP (k j) p), n j + 1 = p ^ K ∧ ∀ x : k j, x ^ (n j + 1) = x :=
  F.alg.mono fun j ⟨a, _, K, e⟩ => let ⟨p, c, m, r, z⟩ := FiniteField.card' (k j)
    ⟨a, p, m * K, ⟨r⟩, c, by rw [e, z, pow_mul], fun x => e ▸ FiniteField.pow_card_pow _ _⟩
theorem pts : S.AsymptoticMatrixCondition (ev s fun j => A j none) ∧ S.AsymptoticMatrixCondition (ev s (t₁ A n)) ∧ S.AsymptoticMatrixCondition (ev s (t₂ A n)) := by
  obtain ⟨L, e⟩ := exists_fun_eventually_of_eventually_exists (F.ch.mono fun j ⟨a, p, K, _, _, e, z⟩ => (show ∃ L : Matrix _ _ (k j), ev s (fun j => fT (A j)) j = L * ev s (fun j => A j none) j * ev s (t₁ A n) j * ev s (t₂ A n) j by
    obtain ⟨L, h⟩ := (finiteAlgebra_trace_powers_holds _ _ _ p K _ (a.map (aeval (s j)).toRingHom) e).1
    rw [← traceForm_map, ← powerMatrix_map, ← Matrix.map_pow, funext z] at h
    exact ⟨L, h⟩))
  have h := (F.qT.nr (.of_eq e)).of_mul (.refl β)
  have h' := h.1.of_mul (.refl β)
  exact ⟨(h'.1.of_mul (.refl β)).2, h'.2, h.2⟩
theorem q₀ (u : MatrixTupleBoxCondition e A) (ι : ExponentialSizeIndexSets b) : S.AsymptoticMatrixCondition (jP ι e fun j => A j none) := quasiIso_evalModule_oneKronecker (quasiIso_jetModule_of_quasiIso_eval (u.sm fun _ => Submodule.subset_span ⟨_, rfl⟩) F.pts.1) ι
variable (h : FiniteFieldBoxCondition a e q n) (u : MatrixTupleBoxCondition e A)
include h u
theorem q₁ (ι : ExponentialSizeIndexSets b) : S.AsymptoticMatrixCondition (jP ι a (t₁ A n)) := quasiIso_evalModule_oneKronecker (quasiIso_jetModule_of_quasiIso_eval (h.sm u).1 F.pts.2.1) ι
theorem q₂ (ι : ExponentialSizeIndexSets b) : S.AsymptoticMatrixCondition (jP ι a (t₂ A n)) := quasiIso_evalModule_oneKronecker (quasiIso_jetModule_of_quasiIso_eval (h.sm u).2.1 F.pts.2.2) ι
end FiniteFieldLiftData
variable (S A n a q) in
abbrev Ph (y : S.X ((ι.mul β).mul e.ix)) : S.X ((ι.mul β).mul a.ix) := gate S (jP ι a (t₁ A n)) (jP ι a (t₂ A n)) (Fr S a q y)
theorem k_nr {ψ : PolynomialModuleFamily k V ν} (t : Mat k κ ι) : S.AreNearMatrices (fun j => k1 (k1 t β) ν j * aM ψ (oneKroneckerPolynomialMatrix ι θ) j) fun j => aM ψ (oneKroneckerPolynomialMatrix κ θ) j * k1 (k1 t β) ν j :=
  .of_eq (.of_forall fun j => by rw [← evalModule_const ψ, ← atM_mul, ← atM_mul, map_C_kronecker_mul_oneKronecker])
theorem le_lin (H : Tendsto b.H₀ b.U atTop) {f : ∀ j, β.ι j → Matrix (β.ι j) (β.ι j) (MvPolynomial V (k j))} {z : S.X ((ι.mul β).mul a.ix)} (u : PolynomialMatrixSetCondition a fun j => Set.range (f j))
    (m : S.Mod a z) (l : Fa S f (JetModuleFamily k a) z) (h : ∀ᶠ j in (b.U : Filter ℕ), θ j ∈ Submodule.span (MvPolynomial V (k j)) (insert 1 (Set.range (f j)))) :
    S.MatrixCarriesInto (aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι θ)) z z := by
  have := le_pol H (t := aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι θ)) (uniformlySmall_kronecker u) (admissible_cyclicMatrix_boxModule (c := c)) m l (h.mono fun j h => ⟨_, Submodule.span_induction (p := fun t _ => oneKronecker (ι.ι j) t ∈ _)
    (fun t m => Submodule.subset_span (by obtain rfl | ⟨i, rfl⟩ := m; exacts [.inl one_kronecker_one, .inr ⟨i, rfl⟩])) (by rw [oneKronecker, kronecker_zero]; exact zero_mem _)
    (fun _ _ _ _ l l' => by rw [oneKronecker, kronecker_add]; exact add_mem l l') (fun _ _ _ l => by rw [oneKronecker, kronecker_smul]; exact Submodule.smul_mem _ _ l) h, rfl⟩)
  rwa [value_eq_self_of_modular H m] at this
def IsMatrixAfterLift (S : UltrafilterModuleSystem b k G) (A : PolynomialMatrixTupleFamily k V β) (n : ℕ → ℕ) (a q : BoxSides b V) (c : Bool) (θ θ' : PM k V β β) : Prop := ∀ ι : ExponentialSizeIndexSets b,
  S.AreNearMatrices (fun j => aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι θ') j * jP ι a (t₁ A n) j) (fun j => jP ι a (t₁ A n) j * aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι θ') j) ∧
  S.AreNearMatrices (fun j => aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι θ') j * jP ι a (t₂ A n) j) fun j => jP ι a (t₂ A n) j * aM (cutOrCyclicModuleFamily k a c) (eX q (oneKroneckerPolynomialMatrix ι θ)) j
theorem expand_oneKronecker : eX q (oneKroneckerPolynomialMatrix ι θ) = oneKroneckerPolynomialMatrix ι (eX q θ) := by funext j; ext1 y x; by_cases z : y.1 = x.1 <;> simp [one_apply, z]
theorem tw_of {T : PM k V β β} (l : a.HasLittleODegrees (t₁ A n) ∧ a.HasLittleODegrees (t₂ A n) ∧ a.HasLittleODegrees T) (p : S.AsymptoticMatrixCondition (aM (JetModuleFamily k a) T))
    (h : ∀ᶠ j in (b.U : Filter ℕ), θ' j * t₁ A n j = t₁ A n j * θ' j ∧ T j * (θ' j * t₂ A n j) = T j * (t₂ A n j * eX q θ j)) : IsMatrixAfterLift S A n a q c θ θ' := fun ι => by
  have z : ∀ {t x x' : PM k V β β}, a.HasLittleODegrees t → S.AreNearMatrices (aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι fun j => x j * t j)) (aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι fun j => t j * x' j)) →
      S.AreNearMatrices (fun j => aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι x) j * jP ι a t j) fun j => jP ι a t j * aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι x') j := fun {t x x'} l o =>
    have m : ∀ x t : PM k V β β, S.AreNearMatrices (aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι fun j => x j * t j)) fun j => aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι x) j * aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι t) j := fun _ _ =>
      .of_eq (.of_forall fun j => (congrArg (atM _) (oneKronecker_mul _ _)).trans (atM_mul _ _ _))
    ((nr_left (aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι x)) (near_evalModule_jetModule (c := c) (small_oneKroneckerPolynomialMatrix l ι)).symm).trans (((m x t).symm.trans o).trans (m t x'))).trans
      (UltrafilterModuleSystem.AreNearMatrices.mul (.refl _) (near_evalModule_jetModule (c := c) (small_oneKroneckerPolynomialMatrix l ι)) (matrix_near_refl (A := aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι x'))))
  rw [expand_oneKronecker]
  exact ⟨z l.1 (.of_eq (h.mono fun j h => congrArg (fun x => atM _ (oneKronecker _ x)) h.1)), z l.2.1 (nr_L ((quasiIso_evalModule_oneKronecker p ι).nr (near_evalModule_jetModule (c := c) (small_oneKroneckerPolynomialMatrix l.2.2 ι)).symm) (.refl _)
    (.of_eq (h.mono fun j h => by rw [← atM_mul, ← atM_mul, ← oneKronecker_mul, ← oneKronecker_mul, h.2])))⟩
namespace FiniteFieldLiftData
variable (F : FiniteFieldLiftData S A n s) (h : FiniteFieldBoxCondition a e q n) (u : MatrixTupleBoxCondition e A) {y : S.X ((ι.mul β).mul e.ix)}
include F h u
theorem tw (p : ∀ j, MvPolynomial V (k j)) (r : ∀ j, β.ι j → k j) : IsMatrixAfterLift S A n a q c (fun j => p j • 1 + ∑ i, r j i • A j (some i))
    fun j => ex _ (q.e j) (p j) • 1 + ∑ i, r j i • A j (some i) ^ (n j + 1) :=
  tw_of ⟨(h.sm u).1, (h.sm u).2.1, (h.sm u).2.2.1⟩ (quasiIso_jetModule_of_quasiIso_eval (h.sm u).2.2.1 F.qT) ((F.ch.and h).mono fun j ⟨⟨a, l, K, _, _, e, z⟩, h⟩ => ⟨
    ((Commute.one_left _).smul_left _).add_left (Commute.sum_left _ _ _ fun i _ => ((a.comm _ _).pow_pow _ _).smul_left _), by
    have x : ⇑(ex (k j) (q.e j)) = (· ^ (n j + 1)) := by
      rw [e]; exact congrArg DFunLike.coe (ringHom_ext (f := (ex (k j) (q.e j)).toRingHom) (g := iterateFrobenius _ l K) (fun r => by
        rw [iterateFrobenius_def, ← e, ← map_pow, z]; exact aeval_C _ _) fun v => by rw [iterateFrobenius_def, ← e, ← (h v).1]; exact aeval_X _ _)
    rw [show eX q (fun j => p j • 1 + ∑ i, r j i • A j (some i)) j = ex _ (q.e j) (p j) • 1 + ∑ i, r j i • (A j (some i)).map (ex _ (q.e j)) by
      ext1; simp [Matrix.sum_apply, one_apply, apply_ite (ex (k j) (q.e j))], x]
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, (finiteAlgebra_trace_powers_holds _ _ _ l K _ a e).2.1, one_mul, mul_one]⟩)
theorem tw_le (t : IsMatrixAfterLift S A n a q c θ θ') (l : S.MatrixCarriesInto (aM (cutOrCyclicModuleFamily k e c) (oneKroneckerPolynomialMatrix ι θ)) y y) : S.MatrixCarriesInto (aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι θ')) (Ph S a q A n y) (Ph S a q A n y) :=
  (le_iff_le_gate (F.q₁ h u ι) (F.q₂ h u ι) (t ι).1 (t ι).2).1 (fr_le h.tm l)
theorem tw_op (t : IsMatrixAfterLift S A n a q c θ θ') (l : S.AsymptoticMatrixCondition (aM (cutOrCyclicModuleFamily k e c) (oneKroneckerPolynomialMatrix ι θ))) :
    S.AsymptoticMatrixCondition (aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι θ')) ∧ Ph S a q A n (S.op (aM (cutOrCyclicModuleFamily k e c) (oneKroneckerPolynomialMatrix ι θ)) y) = S.op (aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι θ')) (Ph S a q A n y) :=
  have := leftQuotient_operator (F.q₁ h u ι) (F.q₂ h u ι) (F.q₁ h u ι) (F.q₂ h u ι) (t ι).1 (t ι).2 (fr_op h.tm l).1
  ⟨this.1, by rw [Ph, (fr_op h.tm l).2, this.2]⟩
theorem finiteFieldLift_op_kronecker_one {t : Mat k κ ι} (p : S.AsymptoticMatrixCondition t) : Ph S a q A n (S.op (k1 (k1 t β) e.ix) y) = S.op (k1 (k1 t β) a.ix) (Ph S a q A n y) := by
  rw [Ph, fr_k1 h.tm (qi1 p β), (leftQuotient_operator (F.q₁ h u ι) (F.q₂ h u ι) (F.q₁ h u κ) (F.q₂ h u κ) (k_nr t) (k_nr t) (qi1 (qi1 p β) _)).2]
theorem finiteFieldLift_preserves_kept {𝒜} (l : SecondStabilityOnCover S 𝒜 y) : SecondStabilityOnCover S 𝒜 (Ph S a q A n y) := keptBySpan_iff_forall_le_kronecker.2 fun t m => (le_iff_le_gate (F.q₁ h u ι) (F.q₂ h u ι) (k_nr t) (k_nr t)).1 (by
  have := fr_le (c := false) (θ := cS V (k1 t β)) h.tm (by rw [evalModule_const]; exact keptBySpan_iff_forall_le_kronecker.1 l t m)
  rwa [expand_const₂, evalModule_const] at this)
variable (H : Tendsto b.H₀ b.U atTop)
include H
theorem finiteFieldLift_isModule (m : S.Mod e y) : S.Mod a (Ph S a q A n y) := by
  rw [← mod_op H (small_oneKroneckerPolynomialMatrix (h.sm u).1 ι) (F.q₁ h u ι), leftQuotient_eq (F.q₁ h u ι), mod_op H (small_oneKroneckerPolynomialMatrix (h.sm u).2.1 ι) (F.q₂ h u ι)]
  exact (vw H S V).fr _ _ _ _ (admissible_boxLiftMatrix h.tm) m
theorem finiteFieldLift_widen {x : S.X (ι.mul e.ix)} (m : S.Mod e x) : Ph S a q A n (WideningByCopies S 1 x) = WideningByCopies S 1 (Fr S a q x) := by
  have m := (vw H S V).fr _ _ _ _ (admissible_boxLiftMatrix h.tm) m
  refine op_inj (F.q₁ h u ι) ?_
  rw [leftQuotient_eq (F.q₁ h u ι), boxLift_widen_comm h.tm, (fix_le (F.q₁ h u ι)).2 (le_copies_of_modular H m _), (fix_le (F.q₂ h u ι)).2 (le_copies_of_modular H m _)]
theorem finiteFieldLift_coverCondition (m : S.Mod e y) (l : Fa S (fun j i => A j (some i)) (JetModuleFamily k e) y) : Fa S (fun j i => A j (some i)) (JetModuleFamily k a) (Ph S a q A n y) := by
  have m := F.finiteFieldLift_isModule h u H m
  have l : Fa S (fun j i => A j (some i) ^ (n j + 1)) (JetModuleFamily k a) (Ph S a q A n y) := coverCondition_iff_forall_le.2 fun r =>
    (F.tw_le h u (F.tw (c := false) h u 0 r) ((coverCondition_iff_forall_le.1 l r).congr (.of_forall fun j => by simp [aM, md]))).congr (.of_forall fun j => by simp [aM, md])
  obtain ⟨g, z⟩ := exists_fun_eventually_of_eventually_exists (F.alg.mono fun j ⟨o, _, K, e⟩ => by
    have := (a.ix.mul (one b)).ne j
    have := finiteAlgebraIdempotent_of_reduction finiteAlgebra_reduction_holds _ _ _ _ (A j) (aeval (s j)) (jt a s j) K o (jet_nil j); rwa [← e] at this)
  have p : S.AsymptoticMatrixCondition (aM (jt a s) (oneKroneckerPolynomialMatrix ι g)) := quasiIso_evalModule_oneKronecker (quasiIso_jetAt_of_quasiIso_eval (UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨.refl _, ExponentialSizeIndexSets.Lil.of_le F.qT (z.mono fun j z => ⟨sub_nonneg.2 (S.rk_le _).1, by
    rw [F.rk, F.rk]; have : (2 * (ev s (fun j => fT (A j)) j).rank : ℝ) ≤ (ev s g j).rank + card (β.ι j) := by exact_mod_cast z.1
    linarith⟩)⟩)) ι
  have key : ∀ r : ∀ j, Option (β.ι j) → k j, S.MatrixCarriesInto (fun j => aM (jt a s) (oneKroneckerPolynomialMatrix ι g) j * aM (jt a s) (oneKroneckerPolynomialMatrix ι fun j => ∑ i, r j i • i.elim 1 fun i => A j (some i)) j) _ _ := fun r =>
    le_pol H (uniformlySmall_kronecker (h.sm u).2.2.2.1) (quasiIso_cyclic_jetAt (s := s)) m l (z.mono fun j z => by
      choose w z using z.2
      refine ⟨∑ i, r j i • ∑ c, w i c • oneKronecker _ (c.elim 1 (fun c => A j (some c)) ^ (n j + 1)), sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (sum_mem fun c _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ?_)), ?_⟩
      · cases c; exacts [.inl (by simp), .inr ⟨_, rfl⟩]
      rw [← atM_mul, ← oneKronecker_mul, Finset.mul_sum]
      simp only [mul_smul_comm, ← oneKronecker_sum_smul]
      ext y x
      by_cases o : y.1.1 = x.1.1 <;> simp only [atM, kroneckerMap_apply, one_apply, o, if_true, if_false, one_mul, zero_mul]
      rw [Matrix.sum_apply, Matrix.sum_apply, map_sum, map_sum]
      refine congrFun₂ (Finset.sum_congr rfl fun i _ => ?_) _ _
      rw [Matrix.smul_apply, Matrix.smul_apply, map_smul, map_smul]; exact congrArg _ (congrFun₂ (z i) _ _))
  have o := (fix_le p).2 ((key fun _ i => i.elim 1 0).congr (.of_forall fun j => by simp [aM, atM_one]))
  exact (kept_value H (uniformlySmall_kronecker (h.sm u).2.2.2.2) (quasiIso_cyclic_jetAt (s := s)) m).2 (coverCondition_iff_forall_le.2 fun r => canL p .rfl (by
    rw [o]; exact (key fun j i => i.elim 0 (r j)).congr (.of_forall fun j => by simp [aM])))
theorem le_self_scalar_add_sum_pow {z : S.X ((ι.mul β).mul a.ix)} (m : S.Mod a z) (l : Fa S (fun j i => A j (some i)) (JetModuleFamily k a) z) (p : ∀ j, MvPolynomial V (k j)) (r : ∀ j, β.ι j → k j) :
    S.MatrixCarriesInto (aM (cutOrCyclicModuleFamily k a c) (oneKroneckerPolynomialMatrix ι fun j => p j • 1 + ∑ i, r j i • A j (some i) ^ (n j + 1))) z z :=
  le_lin H (h.sm u).2.2.2.2 m l (F.ch.mono fun j ⟨a, l, K, _, _, e, _⟩ => add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl))) (sum_mem fun i _ =>
    Submodule.smul_of_tower_mem _ _ (by rw [(finiteAlgebra_trace_powers_holds _ _ _ l K _ a e).2.2]; exact sum_mem fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨c, rfl⟩)))))
end FiniteFieldLiftData

end TranscendenceDegreeOne.E.Lf
