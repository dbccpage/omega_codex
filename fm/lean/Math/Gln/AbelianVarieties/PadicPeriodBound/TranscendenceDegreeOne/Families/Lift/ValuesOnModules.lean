import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.CyclicModules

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

section
variable {k V ι κ ν ν' ν'' μ β : Type} [CommRing k] [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype ν'] [Fintype ν''] [Fintype μ] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν] [DecidableEq ν'] [DecidableEq β] {F F' : β → Matrix ν' ν k}
variable (ι) in
def evF (F : β → Matrix ν' ν k) : Matrix (ι × ν') ((ι × β) × ν) k := fun y x => if y.1 = x.1.1 then F x.1.2 y.2 x.2 else 0
theorem ev_at (Y : PolynomialModuleStructure V k ν) (θ : Matrix β β (MvPolynomial V k)) : evF ι F * atM Y (oneKronecker ι θ) = evF ι fun x => ∑ x', F x' * Y (θ x' x) := by
  ext y x; by_cases h : y.1 = x.1.1 <;> simp [Matrix.mul_apply, evF, atM, sum_prod_type, one_apply, Matrix.sum_apply, h]
theorem kronecker_mul_evalMatrix (α : Matrix κ ι k) (s : Matrix ν'' ν' k) : α ⊗ₖ s * evF ι F = evF κ (s * F ·) * (α ⊗ₖ (1 : Matrix β β k)) ⊗ₖ (1 : Matrix ν ν k) := by
  ext y x; simp [Matrix.mul_apply, evF, sum_prod_type, one_apply, Finset.mul_sum, mul_comm, mul_left_comm]
theorem oneKronecker_mul_evalFamily (s : Matrix ν'' ν' k) : oneKronecker ι s * evF ι F = evF ι (s * F ·) := by rw [kronecker_mul_evalMatrix, one_kronecker_one, one_kronecker_one, Matrix.mul_one]
theorem evalFamily_mul_oneKronecker (s : Matrix ν ν'' k) : evF ι F * oneKronecker _ s = evF ι (F · * s) := by
  ext y x; by_cases h : y.1 = x.1.1 <;> simp [Matrix.mul_apply, evF, sum_prod_type (α₁ := ι × β), one_apply, h]
theorem ev_sum (F : μ → β → Matrix ν' ν k) : ∑ c, evF ι (F c) = evF ι fun x => ∑ c, F c x := by ext y x; simp [evF, Matrix.sum_apply]
theorem oneKronecker_mul (s : Matrix ν'' ν' k) (t : Matrix ν' ν k) : oneKronecker ι (s * t) = oneKronecker ι s * oneKronecker ι t := by rw [← mul_kronecker_mul, Matrix.one_mul]
theorem oneKronecker_sum_smul {A : Type} [CommRing A] [Algebra A k] (c : μ → A) (f : μ → Matrix ν ν k) : oneKronecker ι (∑ i, c i • f i) = ∑ i, c i • oneKronecker ι (f i) := by
  ext; simp [Matrix.sum_apply, Finset.mul_sum]
theorem map_C_kronecker_mul_oneKronecker (α : Matrix κ ι k) (θ : Matrix β β (MvPolynomial V k)) : (α ⊗ₖ (1 : Matrix β β k)).map C * oneKronecker ι θ = oneKronecker κ θ * (α ⊗ₖ (1 : Matrix β β k)).map C := by
  rw [show (α ⊗ₖ (1 : Matrix β β k)).map C = α.map C ⊗ₖ (1 : Matrix β β (MvPolynomial V k)) by ext1; simp [one_apply, apply_ite C], ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
theorem ind_gen {a : β → Matrix β β (MvPolynomial V k)} {ψ : PolynomialModuleStructure V k ν} {Y : PolynomialModuleStructure V k ν'} {i : Matrix ν' ν k} {E : Matrix ν' (β × ν) k} {E' : Matrix (β × ν) ν' k} {F : β → Matrix ν' ν' k}
    {h s : Matrix ν' ν' k} (e : ∀ y x, E y x = (F x.1 * i) y x.2) (l : ∀ p, i * ψ p = Y p * i ∧ E' * Y p = oneKronecker β (ψ p) * E') (g : ∀ x, Commute (E * E') (F x))
    (r : ∀ c x, h * F x * F c = ∑ x', F x' * Y (a c x' x)) (c : (∀ x, Commute s (F x)) ∧ ∀ p, Commute s (Y p)) (α : Matrix ι ι k) : ∃ u : β → Matrix ν ν k, (∀ c p, u c * ψ p = ψ p * u c) ∧
      oneKronecker ι (h * (E * E')) * α ⊗ₖ s * evF ι (F · * i) = evF ι (F · * i) * ∑ c, atM ψ (oneKronecker ι (a c) * (α ⊗ₖ (1 : Matrix β β k)).map C) * oneKronecker _ (u c) := by
  refine ⟨fun c => .of fun p q => (E' * s * i) (c, p) q, fun x p => ?_, ?_⟩
  · have : E' * s * i * ψ p = oneKronecker β (ψ p) * (E' * s * i) := by
      rw [Matrix.mul_assoc, (l p).1, ← Matrix.mul_assoc, Matrix.mul_assoc E', (c.2 p).eq, ← Matrix.mul_assoc, (l p).2]; simp only [Matrix.mul_assoc]
    ext y z; simpa [Matrix.mul_apply (N := ψ p), Matrix.mul_apply (M := ψ p), Matrix.mul_apply (M := oneKronecker β (ψ p)), sum_prod_type, one_apply] using congrFun₂ this (x, y) z
  have z : ∀ u : Matrix ν ν k, (α ⊗ₖ (1 : Matrix β β k)) ⊗ₖ (1 : Matrix ν ν k) * oneKronecker _ u = oneKronecker _ u * (α ⊗ₖ (1 : Matrix β β k)) ⊗ₖ (1 : Matrix ν ν k) := fun u => by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  simp only [Matrix.mul_sum, atM_mul, evalAtModule_map_C, Matrix.mul_assoc (atM _ _), z]
  simp only [← Matrix.mul_assoc (evF _ _), ev_at, evalFamily_mul_oneKronecker]
  rw [← Matrix.sum_mul, ev_sum, Matrix.mul_assoc, kronecker_mul_evalMatrix, ← Matrix.mul_assoc, oneKronecker_mul_evalFamily]
  congr 2; funext x
  have : E * (E' * s * i) = ∑ c, F c * i * Matrix.of fun p q => (E' * s * i) (c, p) q := by
    ext y q; simp [Matrix.mul_apply (M := E), Matrix.mul_apply (M := _ * i), Matrix.sum_apply, sum_prod_type, e]
  rw [← Matrix.mul_assoc s, (c.1 x).eq, show h * (E * E') * (F x * s * i) = h * (E * E' * F x) * s * i by simp only [Matrix.mul_assoc], (g x).eq,
    show h * (F x * (E * E')) * s * i = h * F x * (E * (E' * s * i)) by simp only [Matrix.mul_assoc], this, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, r, Matrix.sum_mul]; simp only [Matrix.mul_assoc, (l _).1]
def two' (f : β → Matrix β β (MvPolynomial V k)) (𝒜 : Set (Matrix ι ι k)) : Set (Matrix (ι × β) (ι × β) (MvPolynomial V k)) :=
  {t | ∃ c, ∃ α ∈ 𝒜, t = oneKronecker _ (f c) * (α ⊗ₖ (1 : Matrix β β k)).map C}
theorem ind_span {a : β → Matrix β β (MvPolynomial V k)} {ψ : PolynomialModuleStructure V k ν} {Y : PolynomialModuleStructure V k ν'} {i : Matrix ν' ν k} {E : Matrix ν' (β × ν) k} {E' : Matrix (β × ν) ν' k} {F : β → Matrix ν' ν' k}
    {h : Matrix ν' ν' k} (e : ∀ y x, E y x = (F x.1 * i) y x.2) (l : ∀ p, i * ψ p = Y p * i ∧ E' * Y p = oneKronecker β (ψ p) * E') (g : ∀ x, Commute (E * E') (F x))
    (r : ∀ c x, h * F x * F c = ∑ x', F x' * Y (a c x' x)) {𝒜 : Set (Matrix ι ι k)} {T}
    (m : T ∈ Submodule.span k {t | ∃ α ∈ 𝒜, ∃ s, ((∀ x, Commute s (F x)) ∧ ∀ p, Commute s (Y p)) ∧ t = α ⊗ₖ s}) :
    ∃ t ∈ Submodule.span k {t | ∃ θ ∈ two' a 𝒜, ∃ s, (∀ p, s * ψ p = ψ p * s) ∧ t = atM ψ θ * oneKronecker _ s}, oneKronecker ι (h * (E * E')) * T * evF ι (F · * i) = evF ι (F · * i) * t := by
  induction m using Submodule.span_induction with
  | mem _ o =>
    obtain ⟨α, m, s, c, rfl⟩ := o
    obtain ⟨u, l, z⟩ := ind_gen e l g r c α
    exact ⟨_, sum_mem fun c _ => Submodule.subset_span ⟨_, ⟨c, α, m, rfl⟩, _, l c, rfl⟩, z⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ o o' =>
    obtain ⟨⟨t, m, e⟩, t', m', e'⟩ := And.intro o o'
    exact ⟨t + t', add_mem m m', by rw [mul_add, Matrix.add_mul, e, e', Matrix.mul_add]⟩
  | smul c _ _ o => obtain ⟨t, m, e⟩ := o; exact ⟨c • t, Submodule.smul_mem _ _ m, by rw [Matrix.mul_smul, Matrix.smul_mul, e, Matrix.mul_smul]⟩
end
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ μ ν ν' β ι' κ' : ExponentialSizeIndexSets b}
  {V : Type} [Fintype V] [DecidableEq V] {e a q : BoxSides b V}
theorem exists_fun_eventually_of_eventually_exists {l : Filter ℕ} {P : ℕ → Type} [∀ j, Nonempty (P j)] {r : ∀ j, P j → Prop} (h : ∀ᶠ j in l, ∃ y, r j y) : ∃ f : ∀ j, P j, ∀ᶠ j in l, r j (f j) :=
  ⟨fun j => epsilon (r j), h.mono fun _ => epsilon_spec⟩
variable (S) in
def gate (p : Mat R κ κ) (t : Mat R κ ι) (x : S.X ι) : S.X κ := @Function.invFun _ _ ⟨0⟩ (S.op p) (S.op t x)
section
variable {p : Mat R κ κ} {t : Mat R κ ι} {p' : Mat R κ' κ'} {t' : Mat R κ' ι'} (qp : S.AsymptoticMatrixCondition p)
include qp
theorem leftQuotient_eq (x) : S.op p (gate S p t x) = S.op t x := @Function.invFun_eq _ _ ⟨0⟩ _ _ (((lw S).op_iso _ qp).2 _)
variable (qt : S.AsymptoticMatrixCondition t)
include qt
theorem leftQuotient_iso : Iso (gate S p t) :=
  have i := ((lw S).op_iso _ qp).1
  have i' := ((lw S).op_iso _ qt).1
  ⟨.of_dist_eq fun x y => by rw [← i.dist_eq, leftQuotient_eq qp, leftQuotient_eq qp, i'.dist_eq], fun c x => op_inj qp (by rw [i.smul, leftQuotient_eq qp, leftQuotient_eq qp, i'.smul]),
    fun x y => op_inj qp (by rw [i.box, leftQuotient_eq qp, leftQuotient_eq qp, leftQuotient_eq qp, i'.box])⟩
theorem gate_rename (g x) : gate S p t (S.ren g x) = S.ren g (gate S p t x) := op_inj qp (by rw [leftQuotient_eq qp, ← (lw S).rename_operator_comm _ _ qp, leftQuotient_eq qp, (lw S).rename_operator_comm _ _ qt])
theorem le_iff_le_gate {s : Mat R κ κ} {r : Mat R ι ι} (n : S.AreNearMatrices (fun j => s j * p j) fun j => p j * s j) (n' : S.AreNearMatrices (fun j => s j * t j) fun j => t j * r j) {x} :
    S.MatrixCarriesInto r x x ↔ S.MatrixCarriesInto s (gate S p t x) (gate S p t x) := by rw [le_via qt n', le_via (x := gate S p t x) qp n, leftQuotient_eq qp]
theorem leftQuotient_operator (qp' : S.AsymptoticMatrixCondition p') (qt' : S.AsymptoticMatrixCondition t') {s : Mat R κ' κ} {r : Mat R ι' ι} (n : S.AreNearMatrices (fun j => s j * p j) fun j => p' j * s j)
    (n' : S.AreNearMatrices (fun j => s j * t j) fun j => t' j * r j) (qr : S.AsymptoticMatrixCondition r) : S.AsymptoticMatrixCondition s ∧ ∀ x, gate S p' t' (S.op r x) = S.op s (gate S p t x) :=
  have qs := (((qt'.mul qr).nr n'.symm).of_mul qt.sim).1
  ⟨qs, fun x => op_inj qp' (by rw [leftQuotient_eq qp', ← op_sq qs qp qp' qs n, leftQuotient_eq qp, op_sq qs qt qt' qr n'])⟩
theorem gate_smul_congr {p' t'} (qp' : S.AsymptoticMatrixCondition p') (qt' : S.AsymptoticMatrixCondition t') (n : ∀ᶠ j in (b.U : Filter ℕ), p j * p' j = p' j * p j ∧ p j * t' j = p' j * t j) : gate S p t = gate S p' t' :=
  funext fun x => op_inj qp' (op_inj qp (by
    rw [leftQuotient_eq qp', op_sq qp qp' qp' qp (.of_eq (n.mono fun _ => And.left)), leftQuotient_eq qp, op_sq qp qt' qp' qt (.of_eq (n.mono fun _ => And.right))]))
end
theorem admissible_assocMatrix : S.AsymptoticMatrixCondition (ι := (ι.mul β).mul ν) (κ := ι.mul (β.mul ν)) fun _ => mx _ (Equiv.prodAssoc _ _ _) := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := (ι.mul β).mul ν) (κ := ι.mul (β.mul ν)) _
theorem quasiIso_evalModule_oneKronecker {ψ : PolynomialModuleFamily R V ν} {θ : PM R V β β} (h : S.AsymptoticMatrixCondition (aM ψ θ)) (ι : ExponentialSizeIndexSets b) : S.AsymptoticMatrixCondition (aM ψ (oneKroneckerPolynomialMatrix ι θ)) :=
  (UltrafilterModuleSystem.AsymptoticMatrixCondition.of_mul (μ := ι.mul (β.mul ν)) (φ := fun j => mx _ (Equiv.prodAssoc _ _ _)) (((qi0 h ι).mul admissible_assocMatrix).nr (.of_eq (.of_forall fun j => by
    rw [MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, MumfordTateTateForms.N.mul_functionMatrix]; ext y x; by_cases z : y.1 = x.1.1 <;> simp [atM, one_apply, z]))) (.refl _)).2
theorem small_oneKroneckerPolynomialMatrix {θ : PM R V β β} (h : e.HasLittleODegrees θ) (ι : ExponentialSizeIndexSets b) : e.HasLittleODegrees (oneKroneckerPolynomialMatrix ι θ) := fun ε p => (h ε p).mono fun j h y x v => by
  by_cases z : y.1 = x.1 <;> simp [one_apply, z, h]; positivity
theorem quasiIso_cyclic_of_one {ψ : PolynomialModuleFamily R V ν} {w : Mat R ν μ} (h : S.AsymptoticMatrixCondition (cyM (one b) e ψ w)) (κ : ExponentialSizeIndexSets b) : S.AsymptoticMatrixCondition (cyM κ e ψ w) :=
  ((qi0 ((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := (one b).mul ν) (κ := ν) fun _ => Equiv.punitProd _).mul h) κ).mul (UltrafilterModuleSystem.AsymptoticMatrixCondition.mx (ι := (κ.mul e.ix).mul μ) (e := fun _ x => (x.1.1, ((), x.1.2), x.2))
    (.of_forall fun _ _ _ h => by simpa [Prod.ext_iff, and_assoc] using h) (.of_eq (.of_forall fun _ => by simp [mul_assoc])))).nr (.of_eq (.of_forall fun j => by
      rw [k0, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, MumfordTateTateForms.N.mul_functionMatrix]; ext y x; simp [cyc, one_apply]))
abbrev eV (ι : ExponentialSizeIndexSets b) (F : ∀ j, β.ι j → Matrix (ν'.ι j) (ν.ι j) (R j)) : Mat R (ι.mul ν') ((ι.mul β).mul ν) := fun j => evF _ (F j)
abbrev cY (ι : ExponentialSizeIndexSets b) (e : BoxSides b V) (F : ∀ j, β.ι j → Matrix (ν.ι j) (ν.ι j) (R j)) (Y : PolynomialModuleFamily R V ν) (w : Mat R ν μ) : Mat R (ι.mul ν) (((ι.mul β).mul e.ix).mul μ) :=
  fun j => eV ι F j * cyM (ι.mul β) e Y w j
abbrev jP (ι : ExponentialSizeIndexSets b) (e : BoxSides b V) (θ : PM R V β β) := aM (JetModuleFamily R e) (oneKroneckerPolynomialMatrix ι θ)
variable {F F₁ : ∀ j, β.ι j → Matrix (ν.ι j) (ν.ι j) (R j)} {Y : PolynomialModuleFamily R V ν} {w : Mat R ν μ} {h : Mat R ν ν} {θ θ₁ θ₂ : PM R V β β}
theorem coverCyclicMatrix_apply (j y x) : cY ι e F Y w j y x = if y.1 = x.1.1.1 then (F j x.1.1.2 * Y j (monomial (mon x.1.2) 1) * w j) y.2 x.2 else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, cY, Matrix.mul_apply]; simp [evF, cyc, sum_prod_type (α₁ := ι.ι j × β.ι j)]
theorem coverCyclicMatrix_near (s : e.HasLittleODegrees θ) (r : ∀ᶠ j in (b.U : Filter ℕ), ∀ x, h j * F₁ j x = ∑ x', F j x' * Y j (θ j x' x)) :
    S.AreNearMatrices (fun j => k0 ι h j * cY ι e F₁ Y w j) fun j => cY ι e F Y w j * k1 (jP ι e θ) μ j :=
  .trans (.of_eq (r.mono fun j r => by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, oneKronecker_mul_evalFamily, ev_at, funext r]))
    ((nr_left (eV ι F) (cyc_nr (ψ := Y) (w := w) (small_oneKroneckerPolynomialMatrix s ι))).trans (.of_eq (.of_forall fun j => (Matrix.mul_assoc _ _ _).symm)))
theorem val_gen {F' : ∀ j, β.ι j → Matrix (ν'.ι j) (ν'.ι j) (R j)} {Y' : PolynomialModuleFamily R V ν'} {h' : Mat R ν' ν'} {i : Mat R ν' ν} {t : Mat R (ι.mul ν') ((ι.mul ν).mul q.ix)} {n : ℕ → ℕ}
    (T : Tm a e q) (s : e.HasLittleODegrees θ) (s₁ : a.HasLittleODegrees θ₁) (s₂ : a.HasLittleODegrees θ₂) (p : S.AsymptoticMatrixCondition (jP ι e θ)) (p₁ : S.AsymptoticMatrixCondition (jP ι a θ₁)) (p₂ : S.AsymptoticMatrixCondition (jP ι a θ₂)) (qt : S.AsymptoticMatrixCondition t) (qc : S.AsymptoticMatrixCondition (cY ι e F Y w))
    (r : ∀ᶠ j in (b.U : Filter ℕ), (∀ x, h j * F j x = ∑ x', F j x' * Y j (θ j x' x)) ∧ (∀ x, h' j ^ n j * F' j x = ∑ x', F' j x' * Y' j (θ₁ j x' x)) ∧
      (∀ x, h' j ^ n j * F' j x ^ (n j + 1) = ∑ x', F' j x' * Y' j (θ₂ j x' x)) ∧ t j = lay _ (fun r => Y' j (monomial (mon r) 1) * i j) ∧
      (∀ p, h' j * h' j ^ n j * (Y' j p * i j) = Y' j p * i j * h j) ∧ ∀ x p m, F' j x ^ (n j + 1) * Y' j (p * ex _ (q.e j) (monomial m 1)) * i j = Y' j p * i j * (F j x * Y j (monomial m 1))) :
    S.AsymptoticMatrixCondition (cY ι a F' Y' fun j => i j * w j) ∧ ∀ y, S.op (cY ι a F' Y' fun j => i j * w j) (S.cp 1 (gate S (jP ι a θ₁) (jP ι a θ₂) (Fr S a q y))) =
      S.op t (S.cp 1 (S.op (cY ι e F Y w) (S.cp 1 y))) := by
  have qh : S.AsymptoticMatrixCondition (k0 ι h) := (((qc.mul (qi1 p μ)).nr (coverCyclicMatrix_near s (r.mono fun _ r => r.1)).symm).of_mul qc.sim).1
  have qh' : S.AsymptoticMatrixCondition (k0 ι fun j => h' j ^ n j) := ((((qt.mul (qi1 qh _)).nr (θ' := fun j => k0 ι h' j * k0 ι (fun j => h' j ^ n j) j * t j) (.of_eq (r.mono fun j r => by
    rw [← oneKronecker_mul, r.2.2.2.1]
    refine (layer_matrix_mul fun x y u => (?_ : ((1 : Matrix _ _ (R j)) x y • (h' j * h' j ^ n j)) * (Y' j (monomial (mon u) 1) * i j) =
      Y' j (monomial (mon u) 1) * i j * ((1 : Matrix _ _ (R j)) x y • h j))).symm
    rw [Matrix.smul_mul, Matrix.mul_smul, r.2.2.2.2.1]))).of_mul qt.sim).1.of_mul (.refl _)).2
  have qf := (qi1 (admissible_boxLiftMatrix (S := S) (ι := ι.mul β) T) μ).mul quasiIso_swap₂
  have n₂ := UltrafilterModuleSystem.AreNearMatrices.mul qf.sim (coverCyclicMatrix_near (S := S) (ι := ι) (w := fun j => i j * w j) (h := fun j => h' j ^ n j) s₂ (r.mono fun _ r => r.2.2.1)) (matrix_near_refl (A := fun j => k1 (frM R (ι.mul β) a e q) μ j * swM R _ μ q.ix j))
  replace n₂ := UltrafilterModuleSystem.AreNearMatrices.trans (θ := fun j => k0 ι (fun j => h' j ^ n j) j * (t j * k1 (cY ι e F Y w) q.ix j)) (.of_eq ((r.and T).mono fun j ⟨r, T⟩ => by
    rw [Matrix.mul_assoc, r.2.2.2.1, k1, k1, boxLiftMatrix_eq_matrixOfMap T, ← MumfordTateTateForms.N.functionMatrix_id (ι := μ.ι j), MumfordTateTateForms.N.functionMatrix_kronecker, swM, functionMatrix_mul₂]
    congr 1; ext y x
    rw [mul_functionMatrix, coverCyclicMatrix_apply]; dsimp only [Prod.map, id]
    rw [← Matrix.mul_assoc, show monomial (mon (tl T x.2 x.1.1.2)) (1 : R j) = monomial (mon x.2) 1 * ex _ (q.e j) (monomial (mon x.1.1.2) 1) by
      rw [expand_monomial_one, monomial_mul, one_mul]; exact congrArg (monomial · _) (Finsupp.ext fun _ => rfl), r.2.2.2.2.2, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    simp [lay, sum_prod_type, one_apply, coverCyclicMatrix_apply])) n₂
  have q₀ := (qh'.mul (qt.mul (qi1 qc _))).nr n₂
  have q₁ := ((q₀.of_mul qf.sim).1.of_mul (.refl _)).1
  refine ⟨q₁, fun y => op_inj qh' ?_⟩
  rw [op_sq qh' q₁ q₁ (qi1 p₁ μ) (coverCyclicMatrix_near s₁ (r.mono fun _ r => r.2.1)), cp1 p₁, leftQuotient_eq p₁, ← cp1 p₂, ← cp1 (admissible_boxLiftMatrix T), ← op_swap_copies_copies, ← cp1 qc, ← (lw S).op_mul _ _ qt (qi1 qc _),
    op_sq qh' (qt.mul (qi1 qc _)) (q₁.mul (qi1 p₂ μ)) qf n₂, (lw S).op_mul _ _ q₁ (qi1 p₂ μ), (lw S).op_mul _ _ (qi1 (admissible_boxLiftMatrix T) μ) quasiIso_swap₂]
variable {f : ∀ j, β.ι j → Matrix (β.ι j) (β.ι j) (MvPolynomial V (R j))} {𝒜 : ∀ j, Set (Matrix (ι.ι j) (ι.ι j) (R j))}
variable (S f) in
abbrev Fa (ψ : PolynomialModuleFamily R V ν) (z : S.X ((ι.mul β).mul ν)) : Prop := IsStableUnderMatrixSets S (ι := (ι.mul β).mul ν) (fun j => atM (ψ j) '' Set.range fun i => oneKronecker (ι.ι j) (f j i)) z
variable (S 𝒜) in
abbrev SecondStabilityOnCover (z : S.X ((ι.mul β).mul ν)) : Prop :=
  IsStableUnderMatrixSets S (ι := (ι.mul β).mul ν) (fun j => {t | ∃ a ∈ 𝒜 j, t = (a ⊗ₖ (1 : Matrix (β.ι j) (β.ι j) (R j))) ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) (R j))}) z
theorem coverCondition_iff_forall_le {z : S.X ((ι.mul β).mul ν)} : Fa S f Y z ↔ ∀ c : ∀ j, β.ι j → R j, S.MatrixCarriesInto (aM Y (oneKroneckerPolynomialMatrix ι fun j => ∑ i, c j i • f j i)) z z := kept_at_module.trans
  ⟨fun h c => h _ fun j => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c j, (oneKronecker_sum_smul _ _).symm⟩, fun h θ m => by
    choose c e using fun j => (Submodule.mem_span_range_iff_exists_fun _).1 (m j)
    exact (h c).congr (.of_forall fun j => by rw [aM, ← e, ← oneKronecker_sum_smul])⟩
theorem keptBySpan_iff_forall_le_kronecker {z : S.X ((ι.mul β).mul ν)} : SecondStabilityOnCover S 𝒜 z ↔ ∀ t : Mat R ι ι, (∀ j, t j ∈ Submodule.span (R j) (𝒜 j)) → S.MatrixCarriesInto (k1 (k1 t β) ν) z z := by
  let L : ∀ j, Matrix (ι.ι j) (ι.ι j) (R j) →ₗ[R j] Matrix ((ι.ι j × β.ι j) × ν.ι j) ((ι.ι j × β.ι j) × ν.ι j) (R j) := fun j =>
    ⟨⟨fun a => (a ⊗ₖ 1) ⊗ₖ 1, fun _ _ => by rw [add_kronecker, add_kronecker]⟩, fun _ _ => by simp only [smul_kronecker]; rfl⟩
  refine ⟨fun h t m => h.one (.of_forall fun j => Submodule.span_mono (by exact fun _ ⟨a, m, e⟩ => ⟨a, m, e.symm⟩) (Submodule.apply_mem_span_image_of_mem_span (L j) (m j))),
    fun h => isStableUnderMatrixSets_of_span fun T m => ?_⟩
  choose t a e using fun j => (Submodule.map_span (L j) (𝒜 j)).ge (Submodule.span_mono (by exact fun _ ⟨a, m, e⟩ => ⟨a, m, e.symm⟩) (m j))
  exact (h t a).congr (.of_forall fun j => (e j).symm)
theorem uniformlySmall_kronecker (s : PolynomialMatrixSetCondition e fun j => Set.range (f j)) : PolynomialMatrixSetCondition (ι := ι.mul β) (κ := ι.mul β) e fun j => Set.range fun i => oneKronecker (ι.ι j) (f j i) := fun ε p => (s ε p).mono fun j s => by
  rintro _ ⟨i, rfl⟩ y x v; by_cases z : y.1 = x.1 <;> simp [one_apply, z, s]; positivity
theorem uniformlySmall_two (s : PolynomialMatrixSetCondition e fun j => Set.range (f j)) : PolynomialMatrixSetCondition (ι := ι.mul β) (κ := ι.mul β) e fun j => two' (f j) (𝒜 j) := fun ε p => (s ε p).mono fun j s => by
  rintro _ ⟨c, α, -, rfl⟩ y x v
  rw [show (oneKronecker (ι.ι j) (f j c) * (α ⊗ₖ (1 : Matrix (β.ι j) (β.ι j) (R j))).map C : Matrix _ _ _) y x = C (α y.1 x.1) * f j c y.2 x.2 by
    simp [Matrix.mul_apply, sum_prod_type, one_apply, apply_ite C, mul_comm]]
  exact (Nat.cast_le.2 (degreeOf_C_mul_le _ _ _)).trans (s _ ⟨c, rfl⟩ _ _ _)
theorem isStableUnderMatrixSets_of_both {z : S.X ((ι.mul β).mul ν)} (a : Fa S f Y z) (a' : SecondStabilityOnCover S 𝒜 z) : IsStableUnderMatrixSets S (ι := (ι.mul β).mul ν) (fun j => atM (Y j) '' two' (f j) (𝒜 j)) z :=
  Into.span (IsStableUnderMatrixSets.prod a a' (by
    rintro j _ ⟨_, ⟨c, rfl⟩, rfl⟩ _ ⟨α, -, rfl⟩
    rw [← evalAtModule_map_C (ψ := Y j), Commute, SemiconjBy, ← atM_mul, ← atM_mul, map_C_kronecker_mul_oneKronecker])) (.of_forall fun j => by
      rintro _ ⟨_, ⟨c, α, m, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, _, ⟨α, m, rfl⟩, by rw [atM_mul, evalAtModule_map_C]⟩)
theorem mod_gen (H : Tendsto b.H₀ b.U atTop) {ψ : PolynomialModuleFamily R V ν'} {w₀ : Mat R ν' μ} {i : Mat R ν ν'} {E : Mat R ν (β.mul ν')} {E' : Mat R (β.mul ν') ν} (qE : S.AsymptoticMatrixCondition E) (qE' : S.AsymptoticMatrixCondition E')
    (qc : S.AsymptoticMatrixCondition (cyM (one b) e ψ w₀)) (s : e.HasLittleODegrees θ) (p : S.AsymptoticMatrixCondition (jP ι e θ)) (sf : PolynomialMatrixSetCondition e fun j => Set.range (f j))
    (r : ∀ᶠ j in (b.U : Filter ℕ), w j = i j * w₀ j ∧ (∀ y x, E j y x = (F j x.1 * i j) y x.2) ∧ (∀ p, i j * ψ j p = Y j p * i j ∧ E' j * Y j p = oneKronecker _ (ψ j p) * E' j) ∧
      (∀ x, Commute (E j * E' j) (F j x)) ∧ (∀ c x, h j * F j x * F j c = ∑ x', F j x' * Y j (f j c x' x)) ∧ ∀ x, h j * F j x = ∑ x', F j x' * Y j (θ j x' x)) :
    S.AsymptoticMatrixCondition (cY ι e F Y w) ∧ ∀ y, S.Mod e y → Fa S f (JetModuleFamily R e) y → SecondStabilityOnCover S 𝒜 y → IsStableUnderMatrixSets S (ι := ι.mul ν)
      (fun j => {t | ∃ a ∈ 𝒜 j, ∃ s, ((∀ x, Commute s (F j x)) ∧ ∀ p, Commute s (Y j p)) ∧ t = a ⊗ₖ s}) (S.op (cY ι e F Y w) (S.cp 1 y)) := by
  have qv : S.AsymptoticMatrixCondition (eV ι fun j x => F j x * i j) := ((qi0 qE ι).mul admissible_assocMatrix).nr (.of_eq (r.mono fun j r => by rw [MumfordTateTateForms.N.mul_functionMatrix]; ext; simp [evF, one_apply, r.2.1]))
  have qc := quasiIso_cyclic_of_one qc (ι.mul β)
  have n : S.AreNearMatrices (fun j => eV ι (fun j x => F j x * i j) j * cyM _ e ψ w₀ j) (cY ι e F Y w) := .of_eq (r.mono fun j r => by
    rw [eV, ← evalFamily_mul_oneKronecker, cY, cyM, cyM, cyc_eq, cyc_eq, r.1, oneKronecker_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (oneKronecker _ _), atM_hom _ _ fun p => (r.2.2.1 p).1, Matrix.mul_assoc])
  have qy := (qv.mul qc).nr n
  have qh : S.AsymptoticMatrixCondition (k0 ι fun j => h j * (E j * E' j)) := ((((qy.mul (qi1 p μ)).nr (coverCyclicMatrix_near s (r.mono fun _ r => r.2.2.2.2.2)).symm).of_mul qy.sim).1.mul (qi0 (qE.mul qE') ι)).nr
    (.of_eq (.of_forall fun _ => (oneKronecker_mul _ _).symm))
  refine ⟨qy, fun y m a a' => ?_⟩
  rw [(lw S).op_nr _ _ (qv.mul qc) n, (lw S).op_mul _ _ qv qc, ← (vw H S V).full e ψ w₀ _ y (fun _ => rfl) qc m]
  have key : ∀ 𝒜, SecondStabilityOnCover S 𝒜 y → ∀ T : Mat R (ι.mul ν) (ι.mul ν), (∀ j, T j ∈ Submodule.span (R j) {t | ∃ a ∈ 𝒜 j, ∃ s, ((∀ x, Commute s (F j x)) ∧ ∀ p, Commute s (Y j p)) ∧ t = a ⊗ₖ s}) →
      S.MatrixCarriesInto (fun j => k0 ι (fun j => h j * (E j * E' j)) j * T j) (S.op (eV ι fun j x => F j x * i j) (S.vl e ψ y)) (S.op (eV ι fun j x => F j x * i j) (S.vl e ψ y)) := fun 𝒜 a' T mT => by
    obtain ⟨t, e⟩ := exists_fun_eventually_of_eventually_exists (r.mono fun j r => ind_span r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 (mT j))
    exact (le_via qv (.of_eq (e.mono fun _ => And.right))).1 ((kept_with_module_maps H (uniformlySmall_two sf) qc m (isStableUnderMatrixSets_of_both a a')).one (e.mono fun _ => And.left))
  have o := (fix_le qh).2 ((key (fun _ => {1}) (Into.span (le_one y) (.of_forall fun j _ ⟨_, m, e⟩ => Submodule.subset_span (by rw [e, m]; simp))) (fun _ => 1) fun j =>
    Submodule.subset_span ⟨1, rfl, 1, ⟨fun _ => Commute.one_left _, fun _ => Commute.one_left _⟩, one_kronecker_one.symm⟩).congr (.of_forall fun _ => (mul_one _).symm))
  exact isStableUnderMatrixSets_of_span fun T m => canL qh .rfl (by rw [o]; exact key 𝒜 a' T m)

end TranscendenceDegreeOne.E.Lf
