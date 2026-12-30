import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Abstract
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.GeneralLinear
import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.Main
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals CellEstimates.MirabolicSeriesAndConstantTerms
open SymplecticTransfer.IteratedFiniteDifferences (AA)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {b c : Fin n}
  {χ : AddChar (AA F S0) ℂ} {Φ : GG F S0 n → ℂ}
variable (F S0 n) in
def νV (k : ℕ) : Measure (ColumnUnipotentRadical n F S0 k) := (e1Quot (F := F) (S0 := S0) (wV n k)).choose
variable (F S0 n) in
def UnipotentColumnFundamentalDomain (k : ℕ) : Set (ColumnUnipotentRadical n F S0 k) := (e1Quot (F := F) (S0 := S0) (wV n k)).choose_spec.choose
theorem qV (k : ℕ) : IsQ (ΓL F S0 (Fin n)) (ColumnUnipotentRadical n F S0 k) (νV n F S0 k) (UnipotentColumnFundamentalDomain n F S0 k) :=
  (e1Quot (F := F) (S0 := S0) (wV n k)).choose_spec.choose_spec.1
def PartialWhittakerFunction (χ : AddChar (AA F S0) ℂ) (k : ℕ) (Φ : GG F S0 n → ℂ) (g : GG F S0 n) : ℂ :=
  ∫ u in UnipotentColumnFundamentalDomain n F S0 k, Φ (u.1 * g) * conj (χ (sA u.1)) ∂νV n F S0 k
def Aut (Φ : GG F S0 n → ℂ) : Prop := Continuous Φ ∧ ∀ γ g, Φ (rationalToAdelicGL₃ γ * g) = Φ g
def Cusp (Φ : GG F S0 n → ℂ) : Prop := ∀ b : Fin n, (∃ c, b < c) → ∀ ν E,
  IsQ (ΓL F S0 (Fin n)) (adelicUnipotentRadicalGL F S0 (Fin n) (CuspFormDecay.wc b)) ν E → ∀ g, ∫ u in E, Φ (u.1 * g) ∂ν = 0
theorem sA_one : sA (1 : GG F S0 n) = 0 := by
  simpa using sA_mul (one_mem (ColumnUnipotentRadical n F S0 0)) (one_mem (ColumnUnipotentRadical n F S0 0))
instance secondCountable_adelicGL : SecondCountableTopology (GG F S0 n) := inferInstanceAs (SecondCountableTopology (_ × _))
instance firstCountable_adelicGL : FirstCountableTopology (GG F S0 n) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
theorem W_cont (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Continuous Φ) (k) : Continuous (PartialWhittakerFunction χ k Φ) :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (qV k) ((hΦ.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
    (Complex.continuous_conj.comp (h.cont.comp (sA_cont.comp (continuous_subtype_val.comp continuous_snd)))))
theorem whittakerIntegrand_rational_mul (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {k k'} (g) : ∀ γ ∈ ΓL F S0 (Fin n), γ ∈ ColumnUnipotentRadical n F S0 k → ∀ u ∈ ColumnUnipotentRadical n F S0 k',
    Φ (γ * u * g) * conj (χ (sA (γ * u))) = Φ (u * g) * conj (χ (sA u)) := fun γ a d u hu => by
  obtain ⟨δ, rfl⟩ := mem_ΓL.1 a
  rw [mul_assoc, hΦ.2, sA_mul d hu, sA_rat, AddChar.map_add_eq_mul, h.rat, one_mul]
theorem W_V (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {k} {v} (hv : v ∈ ColumnUnipotentRadical n F S0 k) (g) : PartialWhittakerFunction χ k Φ (v * g) = χ (sA v) * PartialWhittakerFunction χ k Φ g := by
  rw [PartialWhittakerFunction, PartialWhittakerFunction, ← (qV k).integral_mul_right (f := fun u => Φ (u.1 * g) * conj (χ (sA u.1)))
    (fun γ a u => whittakerIntegrand_rational_mul h hΦ g _ a γ.2 _ u.2) ⟨v, hv⟩, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [Subgroup.coe_mul, sA_mul u.2 hv, AddChar.map_add_eq_mul, map_mul, mul_assoc]
  have : χ (sA v) * conj (χ (sA v)) = 1 := by rw [Complex.mul_conj', h.nrm]; simp
  linear_combination (-Φ (u.1 * (v * g)) * conj (χ (sA u.1))) * this
theorem W_top (Φ : GG F S0 n → ℂ) : PartialWhittakerFunction χ n Φ = Φ := funext fun g => by
  have := (qV (F := F) (S0 := S0) (n := n) n).prob
  have e : ∀ u : ColumnUnipotentRadical n F S0 n, u.1 = 1 := fun u => Prod.ext
    (Units.ext (Matrix.ext fun i j => by rw [(mem_columnUnipotentRadical_iff.1 u.2).1 i j (.inr j.2)]; simp [one_apply, eq_comm]))
    (Units.ext (Matrix.ext fun i j => by rw [(mem_columnUnipotentRadical_iff.1 u.2).2 i j (.inr j.2)]; simp [one_apply, eq_comm]))
  have : sA (1 : GG F S0 n) = 0 := sA_one
  simp [PartialWhittakerFunction, e, this]
theorem W_conj (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {k} {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n k F) (g) :
    PartialWhittakerFunction χ k Φ (rationalToAdelicGL₃ γ * g) = ∫ u in UnipotentColumnFundamentalDomain n F S0 k, Φ (u.1 * g) *
      conj (χ (sA (rationalToAdelicGL₃ γ * u.1 * (rationalToAdelicGL₃ γ)⁻¹))) ∂νV n F S0 k := by
  rw [PartialWhittakerFunction, ← (qV k).integral_conj (qV k) (g := rationalToAdelicGL₃ γ) (fun u => ⟨(inR_rat hγ).conj, fun e => by
      simpa [mul_assoc] using (inR_rat hγ).inv.conj e⟩) (fun u _ => conj_mem_iff (mem_ΓL.2 ⟨γ, rfl⟩) u)
    (f := fun u => Φ (u * (rationalToAdelicGL₃ γ * g)) * conj (χ (sA u))) (whittakerIntegrand_rational_mul h hΦ _)]
  simp only [mul_assoc, inv_mul_cancel_left, hΦ.2]
theorem W_N (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {k k'} {γ : GL (Fin n) F} (hγ : (rationalToAdelicGL₃ γ : GG F S0 n) ∈ ColumnUnipotentRadical n F S0 k') (g) :
    PartialWhittakerFunction χ k Φ (rationalToAdelicGL₃ γ * g) = PartialWhittakerFunction χ k Φ g := by
  rw [W_conj h hΦ (rat_N hγ), PartialWhittakerFunction]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have a := columnUnipotentRadical_antitone (Nat.zero_le _) hγ
  have a2 := columnUnipotentRadical_antitone (Nat.zero_le _) u.2
  have e := sA_mul (inv_mem a) a
  have : sA (1 : GG F S0 n) = 0 := sA_one
  rw [inv_mul_cancel, this] at e
  simp only
  rw [sA_mul (mul_mem a a2) (inv_mem a), sA_mul a a2]
  congr 3; linear_combination -e
def ψ' (χ : AddChar (AA F S0) ℂ) (b c : Fin n) (ξ : IndexBelow c → F) (u : GG F S0 n) : ℂ :=
  χ (sA u - en u b c) * ch χ ξ (pc c u)
theorem W_coef (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n c F) (g) :
    PartialWhittakerFunction χ c Φ (rationalToAdelicGL₃ γ * g) = ∫ u in UnipotentColumnFundamentalDomain n F S0 c, Φ (u.1 * g) * conj (ψ' χ b c (row b c γ) u.1) ∂νV n F S0 c := by
  rw [W_conj h hΦ hγ]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [sA_conj hbc hγ u.2, AddChar.map_add_eq_mul]; rfl
theorem W_row (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n b F) (g) :
    PartialWhittakerFunction χ (b + 1) Φ (rationalToAdelicGL₃ γ * g) = PartialWhittakerFunction χ (b + 1) Φ g := by
  by_cases e : (b : ℕ) + 1 < n
  · have hbc : ((⟨b + 1, e⟩ : Fin n) : ℕ) = b + 1 := rfl
    have h1 := row_le (Nat.le_succ _) hγ
    have := W_coef h hΦ hbc (one_mem _) g
    rw [rationalGL_one, one_mul, ← (row_one hbc h1).2 hγ] at this
    exact (W_coef h hΦ hbc h1 g).trans this.symm
  · rw [show (b : ℕ) + 1 = n by have := b.2; omega, W_top, hΦ.2]
def hh (χ : AddChar (AA F S0) ℂ) (Φ : GG F S0 n → ℂ) (b c : Fin n) (g : GG F S0 n) (x : IndexBelow c → AA F S0) : ℂ :=
  PartialWhittakerFunction χ (c + 1) Φ (sc b c x * g)
theorem sc_add (x y : IndexBelow c → AA F S0) : sc b c (x + y) = sc b c x * sc b c y := by
  rw [sc, sc, sc, ← CuspFormDecay.adelicUnipotent_add₂]; congr 1; funext p; simp only [Pi.add_apply]; split_ifs <;> simp
theorem periodic_partialWhittakerFunction_column (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) (g) : Per (hh χ Φ b c g) := by
  refine ⟨(W_cont h hΦ.1 _).comp (sc_cont.mul continuous_const), fun q x => ?_⟩
  obtain ⟨γ, e⟩ : ∃ γ, (sc b c fun i => toA F S0 (q i)) = rationalToAdelicGL₃ γ := by
    refine ⟨_, Eq.trans ?_ (CuspFormDecay.adelicUnipotent_rational₂ (c := b) fun p => if h : (p.1 : ℕ) < c then q ⟨p.1, h⟩ else 0)⟩
    rw [sc]; congr 1; funext p
    split_ifs
    · rfl
    · exact (map_zero _).symm
  have m := sc_mem hbc fun i => toA F S0 (q i)
  rw [e] at m
  rw [hh, sc_add, mul_assoc, e, W_N h hΦ m, hh]
theorem partialWhittakerFunction_column_zero (g) : hh χ Φ b c g 0 = PartialWhittakerFunction χ (c + 1) Φ g := by
  rw [hh, show sc b c (0 : IndexBelow c → AA F S0) = 1 from mul_eq_left.1 ((sc_add 0 0).symm.trans (by rw [add_zero])), one_mul]
theorem entry_mul_of_mem_columnUnipotentRadical (hbc : (c : ℕ) = b + 1) {u v : GG F S0 n} (hu : u ∈ ColumnUnipotentRadical n F S0 c) (hv : v ∈ ColumnUnipotentRadical n F S0 c) :
    en (u * v) b c = en u b c + en v b c := congrFun (columnProjection_mul hu hv) ⟨b, by omega⟩
theorem ψ'_mul (hbc : (c : ℕ) = b + 1) (ξ) {u v : GG F S0 n} (hu : u ∈ ColumnUnipotentRadical n F S0 c) (hv : v ∈ ColumnUnipotentRadical n F S0 c) :
    ψ' χ b c ξ (u * v) = ψ' χ b c ξ u * ψ' χ b c ξ v := by
  rw [ψ', ψ', ψ', sA_mul hu hv, entry_mul_of_mem_columnUnipotentRadical hbc hu hv, columnProjection_mul hu hv, ch_add_right, add_sub_add_comm, AddChar.map_add_eq_mul]
  ring
theorem ψ'_succ (hbc : (c : ℕ) = b + 1) (ξ) {u : GG F S0 n} (hu : u ∈ ColumnUnipotentRadical n F S0 (c + 1)) :
    ψ' χ b c ξ u = χ (sA u) := by
  have : en u b c = 0 := congrFun (columnProjection_eq_zero hu) ⟨b, by omega⟩
  simp [ψ', this, columnProjection_eq_zero hu, ch]
theorem fac (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) {u} (hu : u ∈ ColumnUnipotentRadical n F S0 c) (g) :
    PartialWhittakerFunction χ (c + 1) Φ (u * g) = ψ' χ b c 0 u * hh χ Φ b c g (pc c u) := by
  have m := sc_mem hbc (pc c u)
  have m1 := mul_mem hu (inv_mem m)
  have e : u = u * (sc b c (pc c u))⁻¹ * sc b c (pc c u) := by simp
  have m2 : u * (sc b c (pc c u))⁻¹ ∈ ColumnUnipotentRadical n F S0 (c + 1) := mem_succ m1 (by
    have := columnProjection_mul m1 m
    rw [← e, columnProjection_columnSection hbc] at this
    exact left_eq_add.1 (this.trans (add_comm _ _)))
  have e2 : ψ' χ b c 0 (sc b c (pc c u)) = 1 := by
    rw [ψ', superdiagonalSum_eq_entry_of_mem_radical hbc (show sc b c (pc c u) ∈ _ from CuspFormDecay.adelicUnipotent_mem_radical₂ _)]; simp [ch_zero_left]
  conv_lhs => rw [e, mul_assoc, W_V h hΦ m2]
  conv_rhs => rw [e, ψ'_mul hbc _ m1 m, e2, ψ'_succ hbc _ m2, ← e, mul_one, hh]
def cf (χ : AddChar (AA F S0) ℂ) (Φ : GG F S0 n → ℂ) (b c : Fin n) (g : GG F S0 n) (ξ : IndexBelow c → F) : ℂ :=
  ∫ u in UnipotentColumnFundamentalDomain n F S0 c, conj (ch χ ξ (pc c u.1)) * hh χ Φ b c g (pc c u.1) ∂νV n F S0 c
theorem ψ'_cont (h : IsNondegenerateAdeleCharacter₂ χ) (ξ) : Continuous (ψ' χ b c ξ) :=
  (h.cont.comp (sA_cont.sub (continuous_adelicEntry _ _))).mul ((h.continuous_ch₄ ξ).comp (continuous_pi fun _ => continuous_adelicEntry _ _))
theorem ψ'_rat (h : IsNondegenerateAdeleCharacter₂ χ) (ξ) (γ : GL (Fin n) F) : ψ' χ b c ξ (rationalToAdelicGL₃ γ) = 1 := by
  rw [ψ', sA_rat, show en (rationalToAdelicGL₃ γ : GG F S0 n) b c = toA F S0 (γ.val b c) from rfl, ← map_sub, h.rat, one_mul]
  exact h.ch_toA_eq_one ξ fun i => γ.val i.1 c
theorem inv1 (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) (ξ g) : ∀ γ ∈ ΓL F S0 (Fin n), γ ∈ ColumnUnipotentRadical n F S0 c →
    ∀ u ∈ ColumnUnipotentRadical n F S0 c, Φ (γ * u * g) * conj (ψ' χ b c ξ (γ * u)) = Φ (u * g) * conj (ψ' χ b c ξ u) :=
  fun γ a d u hu => by
  obtain ⟨δ, rfl⟩ := mem_ΓL.1 a
  rw [mul_assoc, hΦ.2, ψ'_mul hbc _ d hu, ψ'_rat h, one_mul]
theorem coef_eq (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) (g ξ) :
    ∫ u in UnipotentColumnFundamentalDomain n F S0 c, Φ (u.1 * g) * conj (ψ' χ b c ξ u.1) ∂νV n F S0 c = cf χ Φ b c g ξ := by
  rw [avg (isClosed_adelicRadicalGL _) (isClosed_adelicRadicalGL _) (columnUnipotentRadical_antitone (Nat.le_succ c)) (fun x hx u hu => (inR_V hx).conj hu)
    (qV (c + 1)) (qV c) (D := fun z => Φ (z * g) * conj (ψ' χ b c ξ z))
    ((hΦ.1.comp (continuous_mul_const g)).mul (Complex.continuous_conj.comp (ψ'_cont h ξ))) (inv1 h hΦ hbc ξ g)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have e : ∀ e : ColumnUnipotentRadical n F S0 (c + 1), Φ (e.1 * z.1 * g) * conj (ψ' χ b c ξ (e.1 * z.1)) =
      Φ (e.1 * (z.1 * g)) * conj (χ (sA e.1)) * conj (ψ' χ b c ξ z.1) := fun e => by
    rw [ψ'_mul hbc _ (columnUnipotentRadical_antitone (Nat.le_succ _) e.2) z.2, ψ'_succ hbc _ e.2, map_mul, mul_assoc, mul_assoc]
  simp only [e]
  rw [integral_mul_const]
  have := fac h hΦ hbc z.2 g
  rw [PartialWhittakerFunction] at this
  rw [this]
  have k : χ (sA z.1 - en z.1 b c) * conj (χ (sA z.1 - en z.1 b c)) = 1 := by rw [Complex.mul_conj', h.nrm]; simp
  simp only [ψ', ch_zero_left, map_mul]
  linear_combination (hh χ Φ b c g (pc c z.1) * conj (ch χ ξ (pc c z.1))) * k
theorem fourierCoeff_row_eq_partialWhittakerFunction (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n c F) (g) :
    cf χ Φ b c g (row b c γ) = PartialWhittakerFunction χ c Φ (rationalToAdelicGL₃ γ * g) := by rw [W_coef h hΦ hbc hγ, coef_eq h hΦ hbc]
theorem fourierCoeff_zero_of_cusp (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (h0 : Cusp Φ) (hbc : (c : ℕ) = b + 1) (g) : cf χ Φ b c g 0 = 0 := by
  obtain ⟨ν, E, q, -⟩ := e1Quot (F := F) (S0 := S0) (CuspFormDecay.wc b)
  rw [← coef_eq h hΦ hbc]
  refine zf (isClosed_adelicRadicalGL _) (isClosed_adelicRadicalGL _) (radical_le_columnUnipotentRadical hbc) (fun x hx u hu => by
      have := mem_columnUnipotentRadical_iff.1 (inv_mem hx)
      simpa using (CuspFormDecay.conj_U (υ := x⁻¹) fun i j e => ⟨unitriangular_of_columnUnipotent this.1 i j e, unitriangular_of_columnUnipotent this.2 i j e⟩).2 hu)
    q (qV c) (D := fun z => Φ (z * g) * conj (ψ' χ b c 0 z))
    ((hΦ.1.comp (continuous_mul_const g)).mul (Complex.continuous_conj.comp (ψ'_cont h 0))) (inv1 h hΦ hbc 0 g)
    fun y hy => ?_
  have e : ∀ e : adelicUnipotentRadicalGL F S0 (Fin n) (CuspFormDecay.wc b), ψ' χ b c 0 (e.1 * y) = ψ' χ b c 0 y := fun e => by
    rw [ψ'_mul hbc _ (radical_le_columnUnipotentRadical hbc e.2) hy, ψ', superdiagonalSum_eq_entry_of_mem_radical hbc e.2]; simp [ch_zero_left]
  simp only [e, mul_assoc]
  rw [integral_mul_const, h0 b ⟨c, Fin.lt_def.2 (by omega)⟩ ν E q, zero_mul]
theorem W_inj (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (h0 : Cusp Φ) (hn : 1 ≤ n) (hW : PartialWhittakerFunction χ 1 Φ = 0) : Φ = 0 := by
  have : ∀ k, k + 1 ≤ n → PartialWhittakerFunction χ (k + 1) Φ = 0 := fun k => by
    induction k with
    | zero => exact fun _ => hW
    | succ k ih =>
      intro hk
      let b : Fin n := ⟨k, by omega⟩
      let c : Fin n := ⟨k + 1, by omega⟩
      have hbc : (c : ℕ) = b + 1 := rfl
      funext g
      refine (partialWhittakerFunction_column_zero (b := b) (c := c) g).symm.trans (inj h (qV c) (isRationalAdditiveSurjection_columnProjection hbc) (periodic_partialWhittakerFunction_column h hΦ hbc g) (fun ξ => ?_) 0)
      by_cases e : ξ = 0
      · exact e ▸ fourierCoeff_zero_of_cusp h hΦ h0 hbc g
      · obtain ⟨γ, a, rfl⟩ := row_surj hbc e
        exact (fourierCoeff_row_eq_partialWhittakerFunction h hΦ hbc a g).trans (congrFun (ih (by omega)) _)
  rw [← W_top (χ := χ) Φ]
  simpa [Nat.sub_add_cancel hn] using this (n - 1) (by omega)
def Rep (k : ℕ) (R : Set (GL (Fin n) F)) : Prop :=
  (∀ r ∈ R, r ∈ rowGrp n k F) ∧ ∀ p ∈ rowGrp n k F, ∃! r, r ∈ R ∧ p * r⁻¹ ∈ rowGrp n 0 F
theorem expand (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (h0 : Cusp Φ)
    (hs : ∀ k, k + 1 ≤ n → ∀ R, Rep k R → ∀ g, Summable fun r : R => PartialWhittakerFunction χ 1 Φ (rationalToAdelicGL₃ r.1 * g)) (k : ℕ) :
    k + 1 ≤ n → ∀ R, Rep k R → ∀ g, HasSum (fun r : R => PartialWhittakerFunction χ 1 Φ (rationalToAdelicGL₃ r.1 * g)) (PartialWhittakerFunction χ (k + 1) Φ g) := by
  induction k with
  | zero =>
    intro hk R hR g
    obtain ⟨r, ⟨r1, r2⟩, hu⟩ := hR.2 1 (one_mem _)
    have := hasSum_single (f := fun r : R => PartialWhittakerFunction χ 1 Φ (rationalToAdelicGL₃ r.1 * g)) ⟨r, r1⟩ fun r' e => absurd
      (Subtype.ext (hu r'.1 ⟨r'.2, by simpa using hR.1 _ r'.2⟩)) e
    rwa [show PartialWhittakerFunction χ 1 Φ (rationalToAdelicGL₃ r * g) = _ from W_row (b := ⟨0, hk⟩) h hΦ (hR.1 r r1) g] at this
  | succ k ih =>
    intro hk R hR g
    let b : Fin n := ⟨k, by omega⟩
    let c : Fin n := ⟨k + 1, by omega⟩
    have hbc : (c : ℕ) = b + 1 := rfl
    let π : R → IndexBelow c → F := fun r => row b c r.1
    have fib : ∀ ξ, HasSum (fun r : {r // π r = ξ} => PartialWhittakerFunction χ 1 Φ (rationalToAdelicGL₃ r.1.1 * g)) (cf χ Φ b c g ξ) := fun ξ => by
      by_cases e : ξ = 0
      · have : IsEmpty {r // π r = ξ} := ⟨fun r => row_ne hbc (hR.1 _ r.1.2) (r.2.trans e)⟩
        rw [e, fourierCoeff_zero_of_cusp h hΦ h0 hbc]; exact e ▸ hasSum_empty
      obtain ⟨a, ha, rfl⟩ := row_surj hbc e
      have H := ih (by omega) {p | p * a ∈ R ∧ p ∈ rowGrp n k F} ⟨fun p hp => hp.2, fun p hp => by
        obtain ⟨r, ⟨r1, r2⟩, hu⟩ := hR.2 (p * a) (mul_mem (row_le (Nat.le_succ _) hp) ha)
        refine ⟨r * a⁻¹, ⟨⟨by simpa using r1, ?_⟩, by simpa [mul_assoc] using r2⟩, fun r' hr' =>
          eq_mul_inv_of_mul_eq (hu _ ⟨hr'.1.1, by simpa [mul_assoc] using hr'.2⟩)⟩
        rw [show r * a⁻¹ = (p * a * r⁻¹)⁻¹ * p by group]
        exact mul_mem (inv_mem (row_le (Nat.zero_le _) r2)) hp⟩ (rationalToAdelicGL₃ a * g)
      let e : {p : GL (Fin n) F | p * a ∈ R ∧ p ∈ rowGrp n k F} ≃ {r // π r = row b c a} :=
        { toFun := fun p => ⟨⟨p.1 * a, p.2.1⟩, (row_eq hbc (hR.1 _ p.2.1) ha).2 (by simpa using p.2.2)⟩
          invFun := fun r => ⟨r.1.1 * a⁻¹, by simpa using r.1.2, (row_eq hbc (hR.1 _ r.1.2) ha).1 r.2⟩
          left_inv := fun p => by simp
          right_inv := fun p => by simp }
      rw [fourierCoeff_row_eq_partialWhittakerFunction h hΦ hbc ha, ← e.hasSum_iff]
      simpa only [Function.comp_def, e, Equiv.coe_fn_mk, rationalGL_mul, mul_assoc] using H
    have s1 := ((Equiv.sigmaFiberEquiv π).hasSum_iff.2 (hs _ hk R hR g).hasSum).sigma fib
    have s2 := inversion h (qV c) (isRationalAdditiveSurjection_columnProjection hbc) (periodic_partialWhittakerFunction_column h hΦ hbc g) s1.summable
    rw [partialWhittakerFunction_column_zero] at s2
    exact s1.unique s2 ▸ (hs _ hk R hR g).hasSum
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover
open SymplecticTransfer.IteratedFiniteDifferences (adeleFinitePart)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
def IsIntegralAdele (x : AA F S0) : Prop := ∀ v, ‖evA v x‖ ≤ 1
theorem isIntegralAdele_iff {x : AA F S0} : IsIntegralAdele x ↔ (∀ v, ‖x.1.2 v‖ ≤ 1) ∧ ∀ v, ‖finiteAdeleEval v x.2‖ ≤ 1 :=
  ⟨fun h => ⟨fun v => evA_of_mem_finset v x ▸ h v.1, fun v => evA_eq_evf v x ▸ h v.1⟩, fun h =>
    place_induction (S0 := S0) (fun v => by rw [evA_of_mem_finset]; exact h.1 v) fun v => by rw [evA_eq_evf]; exact h.2 v⟩
theorem IsIntegralAdele.mul {x y : AA F S0} (h : IsIntegralAdele x) (h' : IsIntegralAdele y) : IsIntegralAdele (x * y) := fun v => by
  rw [map_mul, norm_mul]; exact mul_le_one₀ (h v) (norm_nonneg _) (h' v)
theorem isIntegralAdele_ringOfIntegers (d : 𝓞 F) : IsIntegralAdele (toA F S0 d) := fun v => by rw [evA_toA]; exact norm_toCompletion_integer_le_one d
theorem isOpen_isIntegralAdele : IsOpen {x : AA F S0 | IsIntegralAdele x} := by
  simp only [isIntegralAdele_iff]
  refine IsOpen.inter (s := {x : AA F S0 | ∀ v, ‖x.1.2 v‖ ≤ 1}) ?_ (isOpen_integralFiniteAdeles₃.preimage continuous_snd)
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun v => ((isClopen_ball v.1 1 one_ne_zero).isOpen).preimage
    (show Continuous fun x : AA F S0 => x.1.2 v by fun_prop)
theorem eventually_cofinite_norm_adele_le_one (x : AA F S0) : ∀ᶠ v in cofinite, ‖evA v x‖ ≤ 1 := by
  refine (S0.finite_toSet.union ((eventually_norm_finiteAdeleEval_le_one x.2).image Subtype.val)).subset fun v hv => ?_
  by_cases h0 : v ∈ S0
  · exact Or.inl h0
  · exact Or.inr ⟨⟨v, h0⟩, by simpa [← evA_eq_evf] using hv, rfl⟩
theorem den_cpt {K : Set (AA F S0)} (hK : IsCompact K) : ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ x ∈ K, IsIntegralAdele (toA F S0 d * x) := by
  have : Nonempty {d : 𝓞 F // d ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨d, hd⟩ := hK.elim_directed_cover (fun d : {d : 𝓞 F // d ≠ 0} => {x | IsIntegralAdele (toA F S0 d.1 * x)})
    (fun d => isOpen_isIntegralAdele.preimage (continuous_const_mul _)) (fun x _ => by
      obtain ⟨d, d0, h⟩ := IteratedFiniteDifferences.exists_den (fun v => evA v x) (eventually_cofinite_norm_adele_le_one x)
      exact Set.mem_iUnion.2 ⟨⟨d, d0⟩, fun v => by simpa using h v⟩)
    (fun a b => ⟨⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩, fun x hx => by
      have := (isIntegralAdele_ringOfIntegers b.1).mul hx
      show IsIntegralAdele _
      push_cast; rwa [map_mul, mul_comm (toA F S0 a.1), mul_assoc], fun x hx => by
      have := (isIntegralAdele_ringOfIntegers a.1).mul hx
      show IsIntegralAdele _
      push_cast; rwa [map_mul, mul_assoc]⟩)
  exact ⟨d.1, d.2, hd⟩
theorem loc_dual {v : Pl F} {χ : AddChar (Fv F v) Circle} {y β : Fv F v} (hy : χ y ≠ 1)
    (h : ∀ x, ‖x‖ ≤ 1 → χ (β * x) = 1) : ‖β‖ ≤ ‖y * (unif v).val‖ := by
  have y0 : y ≠ 0 := by rintro rfl; simp at hy
  have : ‖β / y‖ < 1 := lt_of_not_ge fun e => hy (by
    have b0 : β ≠ 0 := by rintro rfl; norm_num at e
    rw [← h (y / β) (by
      rw [norm_div] at e ⊢
      rwa [div_le_one (norm_pos_iff.2 b0), ← one_le_div (norm_pos_iff.2 y0)]), mul_div_cancel₀ _ b0])
  rw [norm_lt_one_iff, norm_div, div_le_iff₀' (norm_pos_iff.2 y0)] at this
  rwa [norm_mul, norm_unif]
theorem den_dual (ψ : GlobalAddCharacter F S0) {N : Set (AA F S0)} (hN : N ∈ 𝓝 0) : ∃ d : 𝓞 F, d ≠ 0 ∧
    ∀ α, (∀ x ∈ N, x.1.1 = 0 → x1psi0 ψ (α * x) = 1) → IsIntegralAdele (toA F S0 d * α) := by
  classical
  obtain ⟨T, ε, hε, h⟩ := IteratedFiniteDifferences.nhds_fin hN
  choose z hz using fun v : Pl F => NormedField.exists_lt_norm (Fv F v) ε⁻¹
  obtain ⟨d1, d10, h1⟩ := IteratedFiniteDifferences.exists_den (fun v => if v ∈ S0 ∪ T.image Subtype.val then z v else 1)
    ((S0 ∪ T.image Subtype.val).eventually_cofinite_notMem.mono fun v hv => by simp only [if_neg hv, norm_one, le_rfl])
  have e1 : ∀ v ∈ S0 ∪ T.image Subtype.val, ‖toV v (d1 : F)‖ ≤ ε := fun v hv => by
    have := h1 v
    rw [if_pos hv, norm_mul] at this
    have h2 := mul_le_mul_of_nonneg_left (hz v).le (norm_nonneg (toV v (d1 : F)))
    rw [← div_eq_mul_inv] at h2
    exact (div_le_one hε).1 (h2.trans this)
  have ne : ∀ {v : Pl F} {χ : AddChar (Fv F v) Circle}, χ ≠ 1 → ∃ y, χ y ≠ 1 := fun h => by
    by_contra! e; exact h (AddChar.ext _ _ e)
  choose yS hS using fun v : S0 => ne (ψ.neS v)
  have : ∀ v : Pf F S0, ∃ y, ψ.loc v y ≠ 1 ∧ (Unram v.1 (ψ.loc v) → ‖y‖ ≤ qv v.1) := fun v => by
    by_cases u : Unram v.1 (ψ.loc v)
    · obtain ⟨y, a, b⟩ := u.2; exact ⟨y, b, fun _ => a⟩
    · obtain ⟨y, a⟩ := ne (ψ.ne v); exact ⟨y, a, fun h => absurd h u⟩
  choose yf hf hf' using this
  let Y : AA F S0 := ((0, fun v => yS v * (unif v.1).val), Af.mk' (fun v => yf v * (unif v.1).val)
    (ψ.unram.mono fun v u => by
      rw [norm_mul, norm_unif, ← div_eq_mul_inv, div_le_one (residueCard_pos₃ _)]; exact hf' v u))
  obtain ⟨d2, d20, h2⟩ := IteratedFiniteDifferences.exists_den (fun v => evA v Y) (eventually_cofinite_norm_adele_le_one Y)
  refine ⟨d2 * d1, mul_ne_zero d20 d10, fun α hα v => ?_⟩
  have k : ∀ x : AA F S0, x.1.1 = 0 → IsIntegralAdele x → x1psi0 ψ (toA F S0 d1 * α * x) = 1 := fun x x0 xi => by
    have b : ∀ v ∈ S0 ∪ T.image Subtype.val, ‖evA v (toA F S0 d1 * x)‖ ≤ ε := fun v hv => by
      rw [map_mul, norm_mul, evA_toA]
      exact (mul_le_of_le_one_right (norm_nonneg _) (xi v)).trans (e1 v hv)
    have m := h (toA F S0 d1 * x) (fun v => evA_of_mem_finset v _ ▸ b v.1 (Finset.mem_union_left _ v.2))
      (fun v hv => evA_eq_evf v _ ▸ b v.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)))
      (isIntegralAdele_iff.1 ((isIntegralAdele_ringOfIntegers d1).mul xi)).2
    rw [show adeleFinitePart (toA F S0 d1 * x) = toA F S0 d1 * x from Prod.ext (Prod.ext (by simp [adeleFinitePart, x0]) rfl) rfl] at m
    rw [mul_comm _ α, mul_assoc]; exact hα _ m (by simp [x0])
  have b : ‖evA v (toA F S0 d1 * α)‖ ≤ ‖evA v Y‖ := by
    refine place_induction (S0 := S0) (P := fun v => ‖evA v (toA F S0 d1 * α)‖ ≤ ‖evA v Y‖) (fun v => ?_) (fun v => ?_) v
    · rw [evA_of_mem_finset, evA_of_mem_finset]
      refine loc_dual (hS v) fun x hx => Circle.ext ?_
      have := k ((0, Pi.single v x), 0) rfl (isIntegralAdele_iff.2 ⟨fun u => by
        by_cases e : u = v
        · subst e; simpa using hx
        · simp [Pi.single_eq_of_ne e], by simp⟩)
      change ψ.rr _ * ψ.af _ = 1 at this
      rw [Prod.snd_mul, mul_zero, GlobalAddCharacter.finiteAdelicChar_zero, mul_one, GlobalAddCharacter.rr, Finset.prod_eq_single v (fun w' _ h => by
        simp [Pi.single_eq_of_ne h]) (by simp)] at this
      simpa using this
    · rw [evA_eq_evf, evA_eq_evf, finiteAdeleEval_mk]
      refine loc_dual (hf v) fun x hx => Circle.ext ?_
      have i : ∀ u : Pf F S0, ‖Pi.single (M := fun u : Pf F S0 => Fv F u.1) v x u‖ ≤ 1 := fun u => by
        by_cases e : u = v
        · subst e; simpa using hx
        · simp [Pi.single_eq_of_ne e]
      have := k (0, Af.mk' _ (.of_forall i)) rfl (isIntegralAdele_iff.2 ⟨by simp, fun u => by rw [finiteAdeleEval_mk]; exact i u⟩)
      change ψ.rr _ * ψ.af _ = 1 at this
      rw [Prod.fst_mul, mul_zero, GlobalAddCharacter.semilocalChar_zero, one_mul, GlobalAddCharacter.af, finprod_eq_single _ v (fun u hu => by
        simp [finiteAdeleEval_mk, Pi.single_eq_of_ne hu])] at this
      simpa [finiteAdeleEval_mk] using this
  push_cast
  rw [map_mul (toA F S0), mul_assoc, map_mul, norm_mul, evA_toA]
  exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans ((norm_mul _ _).symm.trans_le (h2 v))
theorem down {x : Fin n → ℝ} {M : ℝ} (hM : 1 ≤ M) (h : ∀ b c : Fin n, (c : ℕ) = b + 1 → x b ≤ M * x c)
    (hl : ∀ i : Fin n, (i : ℕ) + 1 = n → x i ≤ M) (i : Fin n) : x i ≤ M ^ n := by
  have : ∀ d, ∀ i : Fin n, (i : ℕ) + d + 1 = n → x i ≤ M ^ (d + 1) := fun d => by
    induction d with
    | zero => exact fun i e => by simpa using hl i e
    | succ d ih => exact fun i e => (h i ⟨i + 1, by omega⟩ rfl).trans (by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_left (ih _ (by simp; omega)) (by linarith))
  exact (this (n - 1 - i) i (by have := i.2; omega)).trans (pow_le_pow_right₀ hM (by have := i.2; omega))
theorem hl_diagonal_mul_norm_det_le {K : Type} [NormedField K] (t : Fin n → Kˣ) {M : ℝ} (hM : 1 ≤ M) (h : ∀ i, ‖(t i).val‖ ≤ M) :
    hl (dU t) * ‖(dU t).val.det‖ ≤ M ^ (n + 1) := by
  classical
  have e : ‖(dU t).val.det‖ = ∏ i, ‖(t i).val‖ := by simp [dU, norm_prod]
  have p : 0 < ∏ i, ‖(t i).val‖ := Finset.prod_pos fun i _ => norm_pos_iff.2 (t i).ne_zero
  have b : ∀ s : Finset (Fin n), ∏ i ∈ s, ‖(t i).val‖ ≤ M ^ n := fun s =>
    ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h i).trans_eq (Finset.prod_const M)).trans (pow_le_pow_right₀ hM (by simpa using s.card_le_univ))
  rw [e, ← le_div_iff₀ p]
  refine max_le ((mnorm_le_iff (by positivity)).2 fun i j => ?_) ((mnorm_le_iff (by positivity)).2 fun i j => ?_)
  · show ‖diagonal (fun i => (t i).val) i j‖ ≤ _
    rw [diagonal_apply]; split_ifs
    · rw [le_div_iff₀ p, pow_succ']; exact mul_le_mul (h i) (b _) p.le (by linarith)
    · rw [norm_zero]; positivity
  · show ‖diagonal (fun i => ((t i)⁻¹).val) i j‖ ≤ _
    rw [diagonal_apply]; split_ifs
    · rw [le_div_iff₀ p, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← norm_mul, Units.inv_mul,
        norm_one, one_mul]
      exact (b _).trans (pow_le_pow_right₀ hM (Nat.le_succ _))
    · rw [norm_zero]; positivity
theorem map_diagonalUnits {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : Fin n → Aˣ) :
    GeneralLinearGroup.map f (dU t) = dU fun i => Units.map f.toMonoidHom (t i) :=
  Units.ext (diagonal_map (map_zero f))
theorem ht_diag [NeZero n] (t : Fin n → (AA F S0)ˣ) {M : ℝ} (hM : 1 ≤ M) (hi : ∀ i, IsIntegralAdele (t i).val)
    (h : ∀ w i, |evW w (t i).val| ≤ M) :
    adelicHeightGL (toG (dU t)) * abDet (toG (dU t)) ≤ (M ^ (n + 1)) ^ Fintype.card (InfinitePlace F) := by
  have k : ∀ {K : Type} [NormedField K] {B : Type} [CommRing B] (g : AA F S0 →+* B) (f : B →+* K) {M : ℝ}, 1 ≤ M →
      (∀ i, ‖f (g (t i).val)‖ ≤ M) → hl (GeneralLinearGroup.map f (GeneralLinearGroup.map g (dU t))) *
        ‖f (GeneralLinearGroup.map g (dU t)).val.det‖ ≤ M ^ (n + 1) := fun g f M hM h => by
    rw [RingHom.map_det]
    have := hl_diagonal_mul_norm_det_le (fun i => Units.map f.toMonoidHom (Units.map g.toMonoidHom (t i))) hM h
    rwa [← map_diagonalUnits, ← map_diagonalUnits] at this
  have a1 := Finset.prod_le_prod₀ (s := Finset.univ) (fun w _ => mul_nonneg (glHeight_nonneg _) (norm_nonneg _))
    fun w _ => k (RingHom.fst _ _) (prW w) hM (h w)
  have a2 := Finset.prod_le_prod₀ (s := Finset.univ) (fun w _ => mul_nonneg (glHeight_nonneg _) (norm_nonneg _))
    fun v _ => k (RingHom.fst _ _) (prS v) le_rfl fun i => (isIntegralAdele_iff.1 (hi i)).1 v
  have f1 := finite_mulSupport_localHeightGL (toG (dU t)).2
  have f2 := finiteAdelicAbs_fin (gl_det_isUnit (toG (dU t)).2)
  have a3 := finprod_le_finprod₀ (f1.mul f2) (fun v => mul_nonneg (glHeight_nonneg _) (norm_nonneg _))
    (g := fun _ => 1) (by simp [Function.HasFiniteMulSupport]) fun v =>
      (k (RingHom.snd _ _) (finiteAdeleEval v) le_rfl fun i => (isIntegralAdele_iff.1 (hi i)).2 v).trans_eq (one_pow _)
  simp only [Pi.mul_apply] at a3
  rw [finprod_mul_distrib f1 f2, finprod_one] at a3
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, one_pow] at a1 a2
  have p0 : ∀ {ι : Type} [Fintype ι] (a b : ι → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → 0 ≤ (∏ i, a i) * ∏ i, b i :=
    fun a b h1 h2 => mul_nonneg (Finset.prod_nonneg fun i _ => h1 i) (Finset.prod_nonneg fun i _ => h2 i)
  have := mul_le_mul (mul_le_mul a1 a2 (p0 _ _ (fun _ => glHeight_nonneg _) fun _ => norm_nonneg _) (by positivity)) a3
    (mul_nonneg (finprod_nonneg fun _ => glHeight_nonneg _) (finprod_nonneg fun _ => norm_nonneg _)) (by positivity)
  rw [mul_one, mul_one] at this
  refine le_trans (le_of_eq ?_) this
  rw [adelicHeightGL_eq_prod, abDet, semilocalAbs, htf, finiteAdelicAbs]
  simp only [Real.norm_eq_abs]
  show _ = _ * (∏ w, |(toG (dU t)).1.val.det.1 w|) * (_ * ∏ v, ‖(toG (dU t)).1.val.det.2 v‖) * _
  simp only [Red.toG, MonoidHom.prod_apply]
  ring
theorem mnorm_mS_le_hl {K : Type} [NormedCommRing K] (a : GL (Fin n) K) : matrixEntrySupNorm (mS a).val ≤ hl a :=
  (mnorm_le_iff (glHeight_nonneg _)).2 (by
    rintro (i | i) (j | j)
    exacts [(le_mnorm a.val i j).trans (le_max_left _ _), (norm_zero.trans_le (glHeight_nonneg _)),
      (norm_zero.trans_le (glHeight_nonneg _)), (le_mnorm (a⁻¹).val j i).trans (le_max_right _ _)])
theorem height_siegelLevi_le [NeZero n] (g : GG F S0 n) : htA (mA g) ≤ adelicHeightGL g := by
  rw [htA, adelicHeightGL_eq_prod]
  refine mul_le_mul (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => mnorm_nonneg' _) fun w _ => mnorm_mS_le_hl _)
    (Finset.prod_le_prod₀ (fun _ _ => mnorm_nonneg' _) fun w _ => mnorm_mS_le_hl _)
    (Finset.prod_nonneg fun _ _ => mnorm_nonneg' _) (Finset.prod_nonneg fun _ _ => glHeight_nonneg _))
    (finprod_le_finprod₀ ?_ (fun _ => mnorm_nonneg' _) (finite_mulSupport_localHeightGL _) fun v => ?_)
    (finprod_nonneg fun _ => mnorm_nonneg' _)
    (mul_nonneg (Finset.prod_nonneg fun _ _ => glHeight_nonneg _) (Finset.prod_nonneg fun _ _ => glHeight_nonneg _))
  · have e : (fun v => matrixEntrySupNorm (spMap (finiteAdeleEval v) (mA g).2).val) =
        fun v => hl (R := Fv F v.1) (GeneralLinearGroup.map (finiteAdeleEval v) (symplecticToGL (mA g).2)) := funext fun v =>
      (glHeight_symplecticToGL (spMap (finiteAdeleEval v) (mA g).2)).symm.trans (congrArg hl (Units.ext rfl))
    exact e ▸ finite_mulSupport_localHeightGL (symplecticToGL (mA g).2)
  · show matrixEntrySupNorm (spMap (finiteAdeleEval v) (mS g.2)).val ≤ _
    rw [spMap_siegelLevi]; exact mnorm_mS_le_hl _
theorem sum_count {X : Type} {h : X → ℝ} (h0 : ∀ x, 0 < h x) {C : ℝ} {e : ℕ}
    (hc : ∀ A : ℝ, 1 ≤ A → {x | h x ≤ A}.Finite ∧ (Set.ncard {x | h x ≤ A} : ℝ) ≤ C * A ^ e) :
    Summable fun x => (h x ^ (e + 2))⁻¹ := by
  classical
  have s : Summable fun j : ℕ => C * 2 ^ (e + 2) * ((j : ℝ) ^ 2)⁻¹ := (Real.summable_nat_pow_inv.2 one_lt_two).mul_left _
  have C0 : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (hc 1 le_rfl).2
  rw [← (hc 1 le_rfl).1.summable_compl_iff]
  refine summable_of_sum_le (c := ∑' j : ℕ, C * 2 ^ (e + 2) * ((j : ℝ) ^ 2)⁻¹) (fun x => inv_nonneg.2 (pow_pos (h0 _) _).le)
    fun u => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => ⌈h x.1⌉₊) (t := u.image fun x => ⌈h x.1⌉₊)
    fun x hx => Finset.mem_image_of_mem _ hx]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (s.sum_le_tsum _ fun j _ => by positivity)
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hj
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hy ▸ Nat.one_le_ceil_iff.2 (h0 _)
  refine (Finset.sum_le_card_nsmul _ _ (((j / 2 : ℝ) ^ (e + 2))⁻¹) fun x hx => ?_).trans ?_
  · have a := Nat.ceil_lt_add_one (h0 x.1).le
    rw [(Finset.mem_filter.1 hx).2] at a
    have b : 1 < h x.1 := not_le.1 x.2
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  · have : ((u.filter fun x => ⌈h x.1⌉₊ = j).card : ℝ) ≤ C * j ^ e := by
      refine le_trans (Nat.cast_le.2 ?_) (hc j j1).2
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard_of_injOn Subtype.val (fun x hx => by
        have := (Finset.mem_filter.1 hx).2
        show h x.1 ≤ j
        rw [← this]; exact Nat.le_ceil _) Subtype.val_injective.injOn (hc j j1).1
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
    rw [div_pow]; field_simp; ring
theorem sum_GL [NeZero n] : ∃ N : ℕ, Summable fun γ : GL (Fin n) F => (adelicHeightGL (rationalToAdelicGL₃ γ : GG F S0 n) ^ N)⁻¹ := by
  obtain ⟨C, e, -, h⟩ := HeightCountXiIntegral.northcott (F := F) (S0 := S0) (n := n)
  refine ⟨e + 2, ((sum_count (fun γ => htA_pos _) h).comp_injective siegelLevi_injective).of_nonneg_of_le
    (fun γ => by have := adelicHeightGL_pos (rationalToAdelicGL₃ γ : GG F S0 n); positivity) fun γ => ?_⟩
  have := height_siegelLevi_le (rationalToAdelicGL₃ γ : GG F S0 n)
  rw [mA_ratGL_eq_siegelLevi] at this
  exact inv_anti₀ (pow_pos (htA_pos _) _) (pow_le_pow_left₀ (htA_pos _).le this _)
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover EisensteinContinuation.K LocalHarmonicAnalysis.CuspFormDecay
open CellEstimates.MirabolicSeriesAndConstantTerms (elem rowGrp Col)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {b c : Fin n}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ}
def Good (Φ : GG F S0 n → ℂ) : Prop := (∀ᶠ y in 𝓝 (1 : GG F S0 n), pI y.1 = 1 → ∀ g, Φ (g * y) = Φ g) ∧
  ∀ j : ℕ, ∃ B ε0 : ℝ, 0 ≤ B ∧ 0 < ε0 ∧ ∀ g (ε : ℝ) (l : List (GG F S0 n)), 0 ≤ ε → ε ≤ ε0 → l.length = j →
    (∀ y ∈ l, y ∈ ArchimedeanSubgroupGL _ F S0 ∧ dL y⁻¹ ≤ ε) → ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => Φ (g * y)) 1‖ ≤ B * ε ^ j
theorem Good.W (h : IsNondegenerateAdeleCharacter₂ χ) (hc : Continuous Φ) (hΦ : Good Φ) (k) : Good (PartialWhittakerFunction χ k Φ) := by
  refine ⟨hΦ.1.mono fun y hy h1 g => by simp only [PartialWhittakerFunction, ← mul_assoc, hy h1], fun j => ?_⟩
  obtain ⟨B, ε0, B0, e0, H⟩ := hΦ.2 j
  refine ⟨B, ε0, B0, e0, fun g ε l a1 a2 a3 a4 => ?_⟩
  simp only [PartialWhittakerFunction]
  rw [(iteratedDifference_integral (k := fun y (u : ColumnUnipotentRadical n F S0 k) => Φ (u.1 * (g * y)) * conj (χ (sA u.1))) (fun y => (qV k).integrableOn ((hc.comp (continuous_subtype_val.mul continuous_const)).mul
    (Complex.continuous_conj.comp (h.cont.comp (sA_cont.comp continuous_subtype_val))))) _ 1).2]
  refine ConstantTermBlocks.SymplecticTransfer.IsQ.norm_le (qV k) (.of_forall fun u => ?_)
  simp only [← mul_assoc]
  rw [iteratedDifference_mul_const (f := fun y => Φ (u.1 * g * y)), norm_mul, Complex.norm_conj, h.nrm, mul_one]
  exact H _ ε l a1 a2 a3 a4
def el (hbc : (c : ℕ) = b + 1) (x : AA F S0) : GL (Fin n) (AA F S0) := elem (p := b) (q := c) (Fin.lt_def.2 (by omega)) x
theorem adelicTransvection_val₂ (hbc : (c : ℕ) = b + 1) (x : AA F S0) : (el hbc x).val = 1 + Matrix.single b c x := rfl
theorem adelicTransvection_add (hbc : (c : ℕ) = b + 1) (x y : AA F S0) : el hbc (x + y) = el hbc x * el hbc y := Units.ext (by
  have : c ≠ b := fun e => by rw [e] at hbc; omega
  simp [adelicTransvection_val₂, mul_add, add_mul, Matrix.single_mul_single_of_ne _ _ _ _ this, Matrix.single_add, add_assoc])
theorem adelicTransvection_zero (hbc : (c : ℕ) = b + 1) : el hbc (0 : AA F S0) = 1 := Units.ext (by simp [adelicTransvection_val₂])
theorem el_val_apply (hbc : (c : ℕ) = b + 1) (x : AA F S0) (i j) :
    (el hbc x).val i j = (1 : Matrix _ _ (AA F S0)) i j + if b = i ∧ c = j then x else 0 := rfl
theorem continuous_adelicTransvection (hbc : (c : ℕ) = b + 1) : Continuous (el hbc : AA F S0 → _) := by
  have h (i j) : Continuous fun x : AA F S0 => Matrix.single b c x i j := by
    simp only [Matrix.single, of_apply]; split_ifs <;> fun_prop
  exact cont_gl (fun i j => continuous_const.add (h i j)) fun i j => continuous_const.sub (h i j)
theorem toG_el_mem_radL (hbc : (c : ℕ) = b + 1) (x : AA F S0) : Red.toG (el hbc x) ∈ adelicUnipotentRadicalGL F S0 (Fin n) (wc b) := by
  have : Rad (wc b) (el hbc x).val := fun i j h => by
    rw [el_val_apply, if_neg, add_zero]
    rintro ⟨rfl, rfl⟩
    exact not_lt.2 h (wc_lt_wc_iff.2 ⟨le_rfl, Fin.lt_def.2 (by omega)⟩)
  exact mem_adelicRadicalGL_iff.2 ⟨this.map _, this.map _⟩
theorem dU_mul_el_eq_el_mul_dU (hbc : (c : ℕ) = b + 1) (t : Fin n → (AA F S0)ˣ) (x) :
    dU t * el hbc x = el hbc ((t b).val * ((t c)⁻¹).val * x) * dU t := Units.ext (Matrix.ext fun i j => by
  show ((diagonal fun i => (t i).val) * (el hbc x).val : Matrix _ _ _) i j =
    ((el hbc _).val * diagonal fun i => (t i).val : Matrix _ _ _) i j
  rw [diagonal_mul, mul_diagonal, el_val_apply, el_val_apply, one_apply]
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.2.symm) fun e => by rw [← h2.1] at e; rw [e] at hbc; omega
  · simp [h1]
  · rw [← h2.1, ← h2.2]; linear_combination (-(t b).val * x) * (t c).inv_mul
  · simp)
theorem whittaker_mul_conj_adelicTransvection (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) (t : Fin n → (AA F S0)ˣ) (k x) :
    PartialWhittakerFunction χ 1 Φ (Red.toG (dU t * k) * Red.toG (k⁻¹ * el hbc x * k)) =
      χ ((t b).val * ((t c)⁻¹).val * x) * PartialWhittakerFunction χ 1 Φ (Red.toG (dU t * k)) := by
  rw [← map_mul, show dU t * k * (k⁻¹ * el hbc x * k) = dU t * el hbc x * k by group, dU_mul_el_eq_el_mul_dU, mul_assoc, map_mul,
    W_V h hΦ (columnUnipotentRadical_antitone (by omega) (radical_le_columnUnipotentRadical hbc (toG_el_mem_radL hbc _))), superdiagonalSum_eq_entry_of_mem_radical hbc (toG_el_mem_radL hbc _)]
  congr 2
  have : b ≠ c := fun e => by rw [e] at hbc; omega
  show (el hbc _).val b c = _
  rw [el_val_apply, one_apply_ne this]; simp
theorem GD_replicate_neg (w : ℂ) (j : ℕ) (s : ℂ) : IteratedDifference₅ (List.replicate j fun s => -s) (fun s => s * w) s = (-2) ^ j * s * w := by
  induction j generalizing s with
  | zero => simp [IteratedDifference₅]
  | succ j ih => simp only [List.replicate_succ, IteratedDifference₅, ih]; ring
theorem gauge_fin (ψ : GlobalAddCharacter F S0) (hΦ : Aut Φ) (hG : Good Φ) (hbc : (c : ℕ) = b + 1) : ∃ d : 𝓞 F, d ≠ 0 ∧
    ∀ t, ∀ k ∈ AdelicMaximalCompact₃ F S0 (Fin n), PartialWhittakerFunction (x1psi0 ψ) 1 Φ (Red.toG (dU t * k)) ≠ 0 →
      IsIntegralAdele (toA F S0 d * ((t b).val * ((t c)⁻¹).val)) := by
  have := ((Red.continuous_toG₂.comp (continuous_adelicTransvection hbc)).tendsto' 0 1 (by simp [adelicTransvection_zero])).eventually
    (conj_unif' (isCompact_adelicMaximalCompact₃.image Red.continuous_toG₂) (hG.W (ps0 ψ) hΦ.1 1).1)
  obtain ⟨d, d0, hd⟩ := den_dual ψ this
  refine ⟨d, d0, fun t k hk h0 => hd _ fun x hx x0 => mul_right_cancel₀ h0 ?_⟩
  have e : pI (Red.toG (el hbc x)).1 = 1 := Units.ext (Matrix.ext fun i j => by
    show ((el hbc x).val i j).1.1 = _
    rw [el_val_apply]; simp only [one_apply, Units.val_one]; split_ifs <;> simp [x0])
  rw [← whittaker_mul_conj_adelicTransvection (ps0 ψ) hΦ hbc, one_mul, map_mul Red.toG (k⁻¹ * _), map_mul Red.toG k⁻¹, map_inv]
  exact hx _ ⟨k, hk, rfl⟩ (by simp [e]) _
theorem gauge_re (ψ : GlobalAddCharacter F S0) (hΦ : Aut Φ) (hG : Good Φ) (hbc : (c : ℕ) = b + 1) (w) (j : ℕ) : ∃ B,
    ∀ t, ∀ k ∈ AdelicMaximalCompact₃ F S0 (Fin n), ‖PartialWhittakerFunction (x1psi0 ψ) 1 Φ (Red.toG (dU t * k))‖ *
      |evW w ((t b).val * ((t c)⁻¹).val)| ^ j ≤ B := by
  classical
  obtain ⟨B, ε0, B0, e0, H⟩ := (hG.W (ps0 ψ) hΦ.1 1).2 j
  obtain ⟨B', ε', B0', e0', H0⟩ := (hG.W (ps0 ψ) hΦ.1 1).2 0
  obtain ⟨R, hR⟩ := (isCompact_adelicMaximalCompact₃.image Red.continuous_toG₂).exists_bound_of_continuousOn
    (continuous_archimedeanEntries (F := F) (S0 := S0) (ι := Fin n)).continuousOn
  set C : ℝ := Fintype.card (Fin n) * (Fintype.card (Fin n) * (|R| * |2 * ψ.α w|⁻¹) * |R|) with hC
  refine ⟨B * C ^ j + B' * (C / ε0 + 1) ^ j, fun t k hk => ?_⟩
  set α := (t b).val * ((t c)⁻¹).val
  set W := PartialWhittakerFunction (x1psi0 ψ) 1 Φ
  have p1 : 0 ≤ B * C ^ j := by positivity
  by_cases hs : |evW w α| < C / ε0 + 1
  · have := H0 (Red.toG (dU t * k)) 0 [] le_rfl e0'.le rfl (by simp)
    simp only [List.map_nil, IteratedDifference₅, mul_one, pow_zero] at this
    exact le_add_of_nonneg_of_le p1 (by gcongr)
  have a1 : 0 < |evW w α| := lt_of_lt_of_le (by positivity) (not_lt.1 hs)
  have a0 : evW w α ≠ 0 := abs_pos.1 a1
  let X : ℝ → AA F S0 := fun s => ((Pi.single w s, 0), 0)
  let y : AA F S0 → GG F S0 n := fun x => Red.toG (k⁻¹ * el hbc x * k)
  have ya : ∀ x x', y (x + x') = y x * y x' := fun x x' => by simp only [y, adelicTransvection_add, ← map_mul]; congr 1; group
  set s := (2 * ψ.α w * evW w α)⁻¹ with hs'
  have d : ∀ s, d1 (y (X s)) ≤ Fintype.card (Fin n) * (Fintype.card (Fin n) * (|R| * |s|) * |R|) := fun s => by
    have b0 : d1 (Red.toG (el hbc (X s))) ≤ |s| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun w' =>
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => by
        show ‖((el hbc (X s)).val i j).1.1 w' - ((1 : Matrix _ _ (RR F S0)) i j).1 w'‖ ≤ _
        rw [el_val_apply]; simp only [one_apply]
        by_cases e : w' = w <;> split_ifs <;> simp [X, e, Pi.single_eq_of_ne]
    have b1 := (hR _ ⟨k, hk, rfl⟩).trans (le_abs_self _)
    have b2 := (hR _ ⟨k⁻¹, inv_mem hk, rfl⟩).trans (le_abs_self _)
    have : 0 ≤ d1 (Red.toG (el hbc (X s))) := norm_nonneg _
    simp only [y, map_mul, map_inv] at b2 ⊢
    exact (d1_conj _ _).trans (by gcongr)
  have yi : (y (X s))⁻¹ = y (X (-s)) := inv_eq_of_mul_eq_one_right (by
    rw [← ya, show X s + X (-s) = 0 by simp [X, Pi.single_neg]]; simp [y, adelicTransvection_zero])
  have eb : Fintype.card (Fin n) * (Fintype.card (Fin n) * (|R| * |s|) * |R|) = C / |evW w α| := by
    rw [hs', hC, abs_inv, abs_mul _ (evW w α), mul_inv]; ring
  have m1 : x1psi0 ψ (α * X s) = -1 := by
    change ψ.rr _ * ψ.af _ = _
    rw [Prod.snd_mul, mul_zero, GlobalAddCharacter.finiteAdelicChar_zero, mul_one, GlobalAddCharacter.rr, Finset.prod_eq_single w (fun w' _ h => by
      simp [X, Pi.single_eq_of_ne h]) (by simp)]
    have e : ψ.α w * (α.1.1 w * s) = 2⁻¹ := by
      have := ψ.neR w
      have a0' : α.1.1 w ≠ 0 := a0
      rw [hs', show evW w α = α.1.1 w from rfl]; field_simp
    simp only [X, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_zero, Pi.single_eq_same, GlobalAddCharacter.re, e, Pi.zero_apply,
      AddChar.map_zero_eq_one, Circle.coe_one, Finset.prod_const_one, mul_one]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((2⁻¹ : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have := H (Red.toG (dU t * k)) (C / |evW w α|) (List.replicate j (y (X s))) (by positivity)
    (by rw [div_le_iff₀ a1, ← div_le_iff₀' e0]; linarith) (by simp) fun z hz => by
      rw [List.eq_of_mem_replicate hz]
      refine ⟨?_, max_le (by rw [yi, ← eb, ← abs_neg s]; exact d _) (by rw [inv_inv, ← eb]; exact d _)⟩
      simp only [y, map_mul, map_inv]
      refine conj_mem_RL (mem_archimedeanSubgroupGL_iff.2 ⟨Units.ext (Matrix.ext fun i j => ?_), Units.ext (Matrix.ext fun i j => ?_)⟩) _
      · show ((el hbc (X s)).val i j).1.2 = _
        rw [el_val_apply]; simp only [one_apply, Units.val_one]; split_ifs <;> simp [X]
      · show ((el hbc (X s)).val i j).2 = _
        rw [el_val_apply]; simp only [one_apply, Units.val_one]; split_ifs <;> simp [X]
  rw [iteratedDifference_eq_of_forall2 (g := fun s => s * W (Red.toG (dU t * k))) (fun _ u z => ∃ x, u = y x ∧ z = x1psi0 ψ (α * x)) j
    (fun _ _ _ h => h) (fun _ u z _ ⟨x, h1, h2⟩ => by rw [h1, h2]; exact whittaker_mul_conj_adelicTransvection (ps0 ψ) hΦ hbc t k x)
    (l' := List.replicate j fun s => -s) ?_ 0 1 1 (by simp) ⟨0, by simp [y, adelicTransvection_zero], by simp⟩, GD_replicate_neg] at this
  · rw [norm_mul, mul_one, norm_pow, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at this
    refine le_add_of_le_of_nonneg (le_trans ?_ this) (by positivity)
    gcongr
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))
  · rw [List.map_replicate]
    refine List.forall₂_of_length_eq_of_get (by simp) fun i h1 h2 => ?_
    simp only [List.get_eq_getElem, List.getElem_replicate]
    rintro _ u z ⟨x, rfl, rfl⟩
    exact ⟨x + X s, (ya _ _).symm, by rw [mul_add, AddChar.map_add_eq_mul, m1, mul_neg_one]⟩
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover EisensteinContinuation.K LocalHarmonicAnalysis.CuspFormDecay
open CellEstimates.MirabolicSeriesAndConstantTerms (elem rowGrp Col NN map_rowGrp)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {b c : Fin n}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ}
theorem pow_sum_bd {I : Type} [Fintype I] [Nonempty I] {A B : ℝ} {x : I → ℝ} {j : ℕ} (hA : 0 ≤ A) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, A * x i ^ j ≤ B) : A * (∑ i, x i) ^ j ≤ (Fintype.card I : ℝ) ^ j * B := by
  obtain ⟨i, hi⟩ := Finite.exists_max x
  have : ∑ i, x i ≤ Fintype.card I * x i := by
    simpa using Finset.sum_le_card_nsmul Finset.univ x _ fun k _ => hi k
  calc _ ≤ A * (Fintype.card I * x i) ^ j := by gcongr; exact Finset.sum_nonneg fun i _ => hx i
    _ = (Fintype.card I : ℝ) ^ j * (A * x i ^ j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h i) (by positivity)
theorem ht3 [NeZero n] {K K' : Set (GG F S0 n)} (hK : IsCompact K) (hK' : IsCompact K') :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K', ∀ g, adelicHeightGL (x * g * y) ≤ C * adelicHeightGL g := by
  obtain ⟨C1, h1⟩ := adelicHeightGL_bounded_of_isCompact hK
  obtain ⟨C2, h2⟩ := adelicHeightGL_bounded_of_isCompact hK'
  set A : ℝ := (Fintype.card (Fin n) : ℝ) ^ Fintype.card (InfinitePlace F)
  refine ⟨A * (A * |C1| * |C2|), by positivity, fun x hx y hy g => (adelicHeightGL_mul_le _ _).trans ?_⟩
  have a := (h1 x hx).trans (le_abs_self _)
  have b := (h2 y hy).trans (le_abs_self _)
  have := adelicHeightGL_pos g
  have := adelicHeightGL_pos y
  have := adelicHeightGL_mul_le x g
  calc _ ≤ A * (A * (|C1| * adelicHeightGL g) * |C2|) := by gcongr; exact this.trans (by gcongr)
    _ = _ := by ring
theorem gauge [NeZero n] (ψ : GlobalAddCharacter F S0) (hΦ : Aut Φ) (hG : Good Φ) (a : GG F S0 n) (N : ℕ) : ∃ B, ∀ k, k + 1 ≤ n →
    ∀ r ∈ rowGrp n k F, ∃ γ ∈ rowGrp n 0 F,
      ‖PartialWhittakerFunction (x1psi0 ψ) 1 Φ (rationalToAdelicGL₃ r * a)‖ * adelicHeightGL (rationalToAdelicGL₃ (γ * r) : GG F S0 n) ^ N ≤ B := by
  classical
  obtain ⟨a', rfl⟩ := toG_surjective₂ a
  let P := {p : Fin n × Fin n // (p.2 : ℕ) = p.1 + 1}
  let l : Fin n := ⟨n - 1, by have := NeZero.pos n; omega⟩
  have cK : IsCompact ((fun k => (a' * k⁻¹).val l l) '' (AdelicMaximalCompact₃ F S0 (Fin n) : Set _)) :=
    isCompact_adelicMaximalCompact₃.image ((gl_entry_cont l l).comp (continuous_const.mul continuous_inv))
  obtain ⟨d0, d00, h0⟩ := den_cpt cK
  obtain ⟨R0, hR0⟩ := cK.exists_bound_of_continuousOn (f := fun x => x.1.1) (by fun_prop)
  choose d dn hd using fun p : P => gauge_fin ψ hΦ hG p.2
  set D : 𝓞 F := d0 * ∏ p, d p with hD
  have D0 : (D : F) ≠ 0 := by exact_mod_cast mul_ne_zero d00 (Finset.prod_ne_zero_iff.2 fun p _ => dn p)
  have iD : ∀ (e : 𝓞 F) x, e ∣ D → IsIntegralAdele (toA F S0 e * x) → IsIntegralAdele (toA F S0 D * x) := by
    rintro e x ⟨f, hf⟩ h
    have := (isIntegralAdele_ringOfIntegers f).mul h
    rwa [← mul_assoc, ← map_mul, mul_comm (f : F), show (e : F) * f = D by rw [hf]; push_cast; rfl] at this
  set J0 := n * (n + 1) * Fintype.card (InfinitePlace F)
  choose B hB using fun p : P × InfinitePlace F => gauge_re ψ hΦ hG p.1.2 p.2 (J0 * N)
  obtain ⟨B', ε', B0', e0', H0⟩ := (hG.W (ps0 ψ) hΦ.1 1).2 0
  obtain ⟨B1, hB1⟩ := (Set.finite_range B).bddAbove
  obtain ⟨ω, w1, w2, w3⟩ := uni_red (F := F) (S0 := S0) (ι := Fin n)
  let DG : GL (Fin n) F := dU fun _ => Units.mk0 (D : F) D0 ^ n
  obtain ⟨C1, C10, h1⟩ := ht3 ((w1.image Red.continuous_toG₂).mul (isCompact_singleton (x := (rationalToAdelicGL₃ DG)⁻¹)))
    ((isCompact_adelicMaximalCompact₃.image Red.continuous_toG₂).mul (isCompact_singleton (x := (Red.toG a')⁻¹)))
  obtain ⟨C2, h2⟩ := (isCompact_adelicMaximalCompact₃.image Red.continuous_toG₂).exists_bound_of_continuousOn
    (abDet_cont (F := F) (S0 := S0) (ι := Fin n)).continuousOn
  set cD : ℝ := 1 + ∑ w, |re w (D : F)|
  have A0 := abDet_pos (Red.toG a')
  refine ⟨(C1 * (|C2| / abDet (Red.toG a')) * cD ^ J0) ^ N * ((Fintype.card (Option (P × InfinitePlace F)) : ℝ) ^ (J0 * N) *
    max B1 (B' * (1 + |R0|) ^ (J0 * N))), fun k hk r hr => ?_⟩
  obtain ⟨β, κ, hκ, hβ, e⟩ := exists_adelic_iwasawa_decomposition (GeneralLinearGroup.map (toA F S0) r * a')
  let t : Fin n → (AA F S0)ˣ := fun i => (up_unit hβ i).unit
  have ht : ∀ i, (t i).val = β.val i i := fun i => rfl
  have hu : IsUpperUnitriangularGL (β * (dU t)⁻¹) := fun i j hij => by
    show (β.val * diagonal fun i => ((t i)⁻¹).val : Matrix _ _ _) i j = _
    rw [mul_diagonal]
    rcases hij.eq_or_lt with rfl | h
    · rw [← ht, Units.mul_inv, one_apply_eq]
    · rw [hβ h, one_apply_ne h.ne', zero_mul]
  obtain ⟨γ, hγ⟩ := w3 _ hu
  have uN : β * (dU t)⁻¹ ∈ NN n _ := mem_unipotentGroup_iff_unitriangular.2 hu
  have γN : γ ∈ rowGrp n 0 F := fun i j a b => by
    have := (Subgroup.mul_mem_cancel_right _ uN).1 (mem_unipotentGroup_iff_unitriangular.2 (w2 _ hγ)) i j a b
    apply toSemilocalRing_injective (S0 := S0)
    rw [apply_ite (toSemilocalRing F S0), map_one, map_zero]
    refine (congrArg Prod.fst this).trans ?_
    split_ifs <;> rfl
  refine ⟨γ, γN, ?_⟩
  have e1 : rationalToAdelicGL₃ r * Red.toG a' = Red.toG (β * (dU t)⁻¹) * Red.toG (dU t * κ) := by
    rw [← Red.toG_map_eq_ratGL, ← map_mul, e, ← map_mul]; congr 1; group
  have uV : Red.toG (β * (dU t)⁻¹) ∈ ColumnUnipotentRadical n F S0 1 := mem_columnUnipotentRadical_iff.2
    ⟨fun i j h => map_rowGrp _ uN i j (Nat.zero_le _) (Fin.le_def.2 (by omega)),
      fun i j h => map_rowGrp _ uN i j (Nat.zero_le _) (Fin.le_def.2 (by omega))⟩
  rw [e1, W_V (ps0 ψ) hΦ uV, norm_mul, (ps0 ψ).nrm, one_mul]
  set W := PartialWhittakerFunction (x1psi0 ψ) 1 Φ (Red.toG (dU t * κ))
  by_cases W0 : W = 0
  · rw [W0, norm_zero, zero_mul]
    have : 0 ≤ max B1 (B' * (1 + |R0|) ^ (J0 * N)) := le_max_of_le_right (by positivity)
    positivity
  have tl : (t l).val = (a' * κ⁻¹).val l l := by
    rw [ht, show β = GeneralLinearGroup.map (toA F S0) r * (a' * κ⁻¹) by rw [← mul_assoc, e]; simp, Units.val_mul,
      mul_apply, Finset.sum_eq_single l (fun j _ hj => by
        rw [map_rowGrp _ hr l j (by simp only [l]; omega) (Fin.le_def.2 (by simp only [l]; omega)), if_neg hj, zero_mul])
        (by simp), map_rowGrp _ hr l l (by simp only [l]; omega) le_rfl, if_pos rfl, one_mul]
  have il : ∀ i : Fin n, (i : ℕ) + 1 = n → i = l := fun i h => Fin.ext (by simp only [l]; omega)
  let x : Option (P × InfinitePlace F) → ℝ := fun o => o.elim (1 + |R0|) fun p =>
    |evW p.2 ((t p.1.1.1).val * ((t p.1.1.2)⁻¹).val)|
  have x0 : ∀ o, 0 ≤ x o := by rintro (_ | p); exacts [by simp only [x, Option.elim]; positivity, abs_nonneg _]
  have xM : ∀ o, x o ≤ ∑ o, x o := fun o => Finset.single_le_sum (fun o _ => x0 o) (Finset.mem_univ o)
  set M := ∑ o, x o
  have M1 : 1 + |R0| ≤ M := xM none
  have M1' : 1 ≤ M := by linarith [abs_nonneg R0]
  have hM := pow_sum_bd (A := ‖W‖) (B := max B1 (B' * (1 + |R0|) ^ (J0 * N))) (j := J0 * N) (norm_nonneg _) x0 (by
    rintro (_ | p)
    · have := H0 (Red.toG (dU t * κ)) 0 [] le_rfl e0'.le rfl (by simp)
      simp only [List.map_nil, IteratedDifference₅, mul_one, pow_zero] at this
      exact le_max_of_le_right (mul_le_mul_of_nonneg_right this (pow_nonneg (x0 none) _))
    · exact le_max_of_le_left ((hB p t κ hκ).trans (hB1 ⟨p, rfl⟩)))
  have sp : ∀ b c : Fin n, (t b).val = (t b).val * ((t c)⁻¹).val * (t c).val := fun b c => by simp
  let t' : Fin n → (AA F S0)ˣ := fun i => Units.map (toA F S0).toMonoidHom (Units.mk0 (D : F) D0 ^ n) * t i
  have t'v : ∀ i, (t' i).val = toA F S0 D ^ n * (t i).val := fun i => by simp [t']
  have cD1 : 1 ≤ cD := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have k1 := ht_diag t' (M := (cD * M) ^ n) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le cD1 M1')) (fun i v => by
      have p : 0 < ‖toV v (D : F)‖ := norm_pos_iff.2 ((map_ne_zero _).2 D0)
      have q : ∀ y, IsIntegralAdele (toA F S0 D * y) → ‖evA v y‖ ≤ ‖toV v (D : F)‖⁻¹ := fun y h => by
        have := h v
        rw [map_mul, norm_mul, evA_toA] at this
        rw [← one_div, le_div_iff₀' p]; exact this
      have := down (x := fun i => ‖evA v (t i).val‖) (M := ‖toV v (D : F)‖⁻¹)
        (one_le_inv₀ p |>.2 (norm_toCompletion_integer_le_one D)) (fun b c h => by
          rw [sp b c, map_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (q _ (iD _ _ ((Finset.dvd_prod_of_mem d
            (Finset.mem_univ (⟨(b, c), h⟩ : P))).mul_left _) (hd ⟨(b, c), h⟩ t κ hκ W0))) (norm_nonneg _))
        (fun i h => by rw [il i h, tl]; exact q _ (iD _ _ (dvd_mul_right _ _) (h0 _ ⟨κ, hκ, rfl⟩))) i
      rw [t'v, map_mul, map_pow, evA_toA, norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
      rw [← mul_pow, mul_inv_cancel₀ p.ne', one_pow]) fun w i => by
      have := down (x := fun i => |evW w (t i).val|) M1' (fun b c h => by
          rw [sp b c, map_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (xM (some (⟨(b, c), h⟩, w))) (abs_nonneg _))
        (fun i h => by
          rw [il i h, tl]
          linarith [(norm_le_pi_norm _ w).trans (hR0 _ ⟨κ, hκ, rfl⟩), le_abs_self R0,
            show |evW w ((a' * κ⁻¹).val l l)| = ‖((a' * κ⁻¹).val l l).1.1 w‖ from rfl]) i
      rw [t'v, map_mul, map_pow, abs_mul, abs_pow, mul_pow]
      refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_of_le zero_le_one ?_) _) this
        (abs_nonneg _) (by positivity)
      exact Finset.single_le_sum (f := fun w => |re w (D : F)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
  have e2 : Red.toG (dU t') = rationalToAdelicGL₃ DG * Red.toG (dU t) := by
    rw [← Red.toG_map_eq_ratGL, ← map_mul, map_diagonalUnits, ← dU_map_mul]; rfl
  have e3 : abDet (Red.toG a') = abDet (Red.toG (dU t')) * abDet (Red.toG κ) := by
    have := congrArg abDet e1
    rw [abDet_mul, abDet_mul, adelicAbsDet_rationalGL, mem_normOneAdelicGL_iff.1 (adelicRadicalGL_le_normOne _ uV), map_mul, abDet_mul] at this
    rw [e2, abDet_mul, adelicAbsDet_rationalGL]; linarith
  have e4 : (rationalToAdelicGL₃ (γ * r) : GG F S0 n) = Red.toG (GeneralLinearGroup.map (toA F S0) γ * (β * (dU t)⁻¹)) *
      (rationalToAdelicGL₃ DG)⁻¹ * Red.toG (dU t') * (Red.toG κ * (Red.toG a')⁻¹) := by
    rw [rationalGL_mul, eq_mul_inv_of_mul_eq e1, e2, map_mul _ (GeneralLinearGroup.map _ γ), Red.toG_map_eq_ratGL, map_mul _ (dU t)]
    group
  have k2 : adelicHeightGL (rationalToAdelicGL₃ (γ * r) : GG F S0 n) ≤ C1 * (|C2| / abDet (Red.toG a')) * cD ^ J0 * M ^ J0 := by
    rw [e4]
    refine (h1 _ ⟨_, ⟨_, hγ, rfl⟩, _, rfl, rfl⟩ _ ⟨_, ⟨κ, hκ, rfl⟩, _, rfl, rfl⟩ _).trans ?_
    rw [mul_assoc, mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ C10
    rw [← pow_mul, ← pow_mul, ← mul_assoc] at k1
    have b2 : abDet (Red.toG κ) ≤ |C2| := (le_abs_self _).trans ((h2 _ ⟨κ, hκ, rfl⟩).trans (le_abs_self _))
    rw [div_mul_eq_mul_div, le_div_iff₀ A0, e3, ← mul_assoc, mul_comm |C2|]
    exact mul_le_mul k1 b2 (abDet_pos _).le (by positivity)
  have := adelicHeightGL_pos (rationalToAdelicGL₃ (γ * r) : GG F S0 n)
  calc _ ≤ ‖W‖ * (C1 * (|C2| / abDet (Red.toG a')) * cD ^ J0 * M ^ J0) ^ N := by gcongr
    _ = (C1 * (|C2| / abDet (Red.toG a')) * cD ^ J0) ^ N * (‖W‖ * M ^ (J0 * N)) := by rw [mul_pow _ (M ^ J0), pow_mul M]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)
theorem summable_whittaker_translates [NeZero n] (ψ : GlobalAddCharacter F S0) (hΦ : Aut Φ) (hG : Good Φ) (k) (hk : k + 1 ≤ n) (R) (hR : Rep k R) (a) :
    Summable fun r : R => PartialWhittakerFunction (x1psi0 ψ) 1 Φ (rationalToAdelicGL₃ r.1 * a) := by
  obtain ⟨N, hN⟩ := sum_GL (F := F) (S0 := S0) (n := n)
  obtain ⟨B, hB⟩ := gauge ψ hΦ hG a N
  choose γ h1 h2 using fun r : R => hB k hk r.1 (hR.1 _ r.2)
  have inj : Function.Injective fun r : R => γ r * r.1 := fun r r' e => Subtype.ext
    ((hR.2 r.1 (hR.1 _ r.2)).unique ⟨r.2, by simp⟩ ⟨r'.2, by
      rw [show r.1 * r'.1⁻¹ = (γ r)⁻¹ * γ r' by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, show γ r * r.1 = _ from e]; simp]
      exact mul_mem (inv_mem (h1 r)) (h1 r')⟩)
  refine .of_norm_bounded ((hN.comp_injective inj).mul_left B) fun r => ?_
  rw [Function.comp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (adelicHeightGL_pos _) _)]
  exact h2 r
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover EisensteinContinuation.K LocalHarmonicAnalysis.CuspFormDecay
open CellEstimates.MirabolicSeriesAndConstantTerms (elem rowGrp Col NN map_rowGrp)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ}
theorem mem_unipotent_iff_mem_columnUnipotentRadical {u : GG F S0 n} : u ∈ LeviUnipotentRadical F S0 n ↔ u ∈ ColumnUnipotentRadical n F S0 1 := by
  have k : ∀ a b : Fin n, -(a : ℤ) ≤ -(b : ℤ) ↔ wV n 1 a ≤ wV n 1 b := fun a b => by simp only [wV]; omega
  simp only [mem_adelicRadicalGL_iff, Rad, k]
theorem W_eq (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {ν E} (q : IsQ (ΓL F S0 (Fin n)) (LeviUnipotentRadical F S0 n) ν E) (g) :
    ∫ u in E, Φ (u.1 * g) * conj (χ (sA u.1)) ∂ν = PartialWhittakerFunction χ 1 Φ g := by
  have := q.integral_conj (qV 1) (g := 1) (fun u => by simpa using mem_unipotent_iff_mem_columnUnipotentRadical) (fun u _ => by simp)
    (f := fun u => Φ (u * g) * conj (χ (sA u))) fun γ a b u hu => by simpa [mul_assoc] using whittakerIntegrand_rational_mul h hΦ g γ a b u hu
  simpa [PartialWhittakerFunction] using this
theorem whittaker_eq_partialWhittakerFunction_one (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) (hΦ : Aut Φ) : WL ψ l Φ = PartialWhittakerFunction (x1psi0 ψ) 1 Φ := funext fun g => by
  rw [← W_eq (ps0 ψ) hΦ l.q, WL]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only
  rw [← Complex.inv_eq_conj ((ps0 ψ).nrm _)]; rfl
variable [NeZero n] {l : GeneralLinearMeasureData F S0 (Fin n)} {φ : NormOneAdelicGL F S0 n → ℂ}
theorem aut_ex (hφ : φ ∈ C2 ((ΓL F S0 _).subgroupOf (G1 F S0 _)) (𝒩L F S0 _) l.μ l.D) : Aut (ex φ) :=
  ⟨E2.ex_cont hφ.1, fun γ g => by
    rw [ex, E2.normOneProjection_mul, E2.normOneProjection_of_mem (mem_normOneAdelicGL_iff.2 (adelicAbsDet_rationalGL γ))]
    exact hφ.2.1 _ (mem_ΓL.2 ⟨γ, rfl⟩) _⟩
theorem cusp_ex (hφ : φ ∈ C2 ((ΓL F S0 _).subgroupOf (G1 F S0 _)) (𝒩L F S0 _) l.μ l.D) : Cusp (ex φ) :=
  fun b hb ν E q g => by
  obtain ⟨ν', E', q', e⟩ := exists_isQ_subgroupOf q (adelicRadicalGL_le_normOne _)
  rw [← e fun u => ex φ (u * g)]
  simp only [ex, E2.normOneProjection_mul, E2.normOneProjection_coe]
  exact hφ.2.2.2 _ ⟨b, hb, rfl⟩ ν' E' q' (pj g)
theorem convolution_prod_indicator_eq (μ : Measure (GL (Fin n) (RR F S0))) [μ.IsHaarMeasure] (ν : Measure (FiniteAdelicGL₅ F S0 n)) [ν.IsHaarMeasure]
    (cΦ : Continuous Φ) {η} (hη : Test η) {J : Subgroup (FiniteAdelicGL₅ F S0 n)} (Jo : IsOpen (J : Set (FiniteAdelicGL₅ F S0 n)))
    (Jc : IsCompact (J : Set (FiniteAdelicGL₅ F S0 n))) (hJ : ∀ k ∈ J, rt (1, k) Φ = Φ) (g) :
    cv (μ.prod ν) (fun x => η x.1 * (J : Set (FiniteAdelicGL₅ F S0 n)).indicator 1 x.2) Φ g = conv μ Φ η g * ν.real J := by
  have tα := isAdelicGLTestFunction_mul_indicator hη Jo Jc
  rw [cv, integral_prod (fun x : AdelicGL F S0 (Fin n) => η x.1 * (J : Set (FiniteAdelicGL₅ F S0 n)).indicator 1 x.2 *
    Φ (g * x)) ((tα.1.mul (cΦ.comp (continuous_const_mul _))).integrable_of_hasCompactSupport
    tα.2.1.mul_right), conv, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun h => ?_)
  have : ∀ k, η h * (J : Set (FiniteAdelicGL₅ F S0 n)).indicator 1 k * Φ (g * (h, k)) =
      (J : Set (FiniteAdelicGL₅ F S0 n)).indicator (fun _ => Φ (g * (h, 1)) * η h) k := fun k => by
    by_cases hk : k ∈ J
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, ← congrFun (hJ k hk) (g * (h, 1))]
      simp [rt, mul_assoc, mul_comm]
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]; simp
  simp only [this]
  rw [integral_indicator Jo.measurableSet, setIntegral_const, Complex.real_smul, mul_comm]
theorem good_of (μ : Measure (GL (Fin n) (RR F S0))) [μ.IsHaarMeasure] (cΦ : Continuous Φ) (hs : FinSmooth Φ) {η}
    (hη : Test η) (e : conv μ Φ η = Φ) {B0 : ℝ} (hB : ∀ g, ‖Φ g‖ ≤ B0) : Good Φ := by
  refine ⟨e ▸ IteratedFiniteDifferences.conv_fin hs hη, fun j => ?_⟩
  obtain ⟨mf, hmf, hmf'⟩ := exists_adelicCongruenceGL_subset_of_nhds_one (hs.mem_nhds (show rt (1, 1) Φ = Φ from rightTranslate_one₃ _))
  have Jo := isOpen_adelicCongruenceGL (ι := Fin n) hmf
  have Jc := isCompact_adelicCongruenceGL (ι := Fin n) mf
  set J := KfL S0 (Fin n) mf
  let ν : Measure (FiniteAdelicGL₅ F S0 n) := Measure.haar
  have hp : (μ.prod ν).IsHaarMeasure := haar_prod_inst μ ν
  obtain ⟨K, hK, H⟩ := diff (μ := μ.prod ν) (smoothKernel_of_isAdelicGLTestFunction (isAdelicGLTestFunction_mul_indicator hη Jo Jc) (j := MonoidHom.id _) IsClosedEmbedding.id)
  obtain ⟨B, ε0, b0, e0, H⟩ := H j
  have J0 : 0 < ν.real J := ENNReal.toReal_pos (Jo.measure_pos ν ⟨1, J.one_mem⟩).ne' Jc.measure_lt_top.ne
  have B00 : 0 ≤ B0 := (norm_nonneg _).trans (hB 1)
  refine ⟨B * (B0 * (μ.prod ν).real K) / ν.real J, ε0, by positivity, e0, fun g ε L a1 a2 a3 a4 => ?_⟩
  have := H Φ cΦ g (B0 * (μ.prod ν).real K) (by positivity) (by
    refine (setLIntegral_mono' hK.measurableSet (g := fun _ => ENNReal.ofReal B0) fun x _ => ?_).trans (le_of_eq ?_)
    · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB _)
    · rw [setLIntegral_const, ENNReal.ofReal_mul B00, Measure.real, ENNReal.ofReal_toReal hK.measure_lt_top.ne])
    ε L a1 a2 a3 a4
  simp only [MonoidHom.id_apply, convolution_prod_indicator_eq μ ν cΦ hη Jo Jc hmf', e] at this
  rw [iteratedDifference_mul_const (f := fun y => Φ (g * y)), norm_mul, Complex.norm_real, Real.norm_of_nonneg J0.le] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ J0]
  exact this.trans_eq (by ring)
theorem lastBasis_vecMul_eq_iff {p : GL (Fin n) F} : eA n F ᵥ* p.val = eA n F ↔ p ∈ rowGrp n (n - 1) F := by
  have hn := NeZero.pos n
  let l : Fin n := ⟨n - 1, by omega⟩
  have e : ∀ j, (eA n F ᵥ* p.val) j = p.val l j := fun j => by
    rw [vecMul, dotProduct, Finset.sum_eq_single l (fun i _ hi => by
      rw [eA, if_neg fun e => hi (Fin.ext (by simp only [l]; omega)), zero_mul]) (by simp), eA,
      if_pos (by simp only [l]; omega), one_mul]
  have k : ∀ j : Fin n, (j : ℕ) + 1 = n ↔ j = l := fun j => by rw [Fin.ext_iff]; simp only [l]; omega
  refine ⟨fun h i j hi _ => ?_, fun h => funext fun j => ?_⟩
  · obtain rfl : i = l := Fin.ext (by have := i.2; simp only [l]; omega)
    rw [← e, h, eA]; simp only [k]
  · rw [e, h l j le_rfl (Fin.le_def.2 (by have := j.2; simp only [l]; omega)), eA]; simp only [k]
omit [NeZero n] in
theorem inFourier (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) (hb : InBddL l) : InFourier ψ l := by
  intro ρ hρ φ hφ
  have : NeZero n := ⟨by omega⟩
  have c2 := hρ.1.1 hφ
  rw [whittaker_eq_partialWhittakerFunction_one ψ l (aut_ex c2)]
  refine ⟨fun h => funext fun g => ?_, fun hk Rp h1 h2 a => ?_⟩
  · rw [← E2.ex_coe φ g, W_inj (ps0 ψ) (aut_ex c2) (cusp_ex c2) hn h]; rfl
  obtain ⟨η, hη, eη⟩ := (hb (haarAny _) inferInstance ρ hρ φ hφ).2 hk
  obtain ⟨B0, hB0⟩ := (hb (haarAny _) inferInstance ρ hρ φ hφ).1 hk.1 η hη
  rw [eη] at hB0
  have := expand (ps0 ψ) (aut_ex c2) (cusp_ex c2)
    (summable_whittaker_translates ψ (aut_ex c2) (good_of _ (aut_ex c2).1 hk.1 hη eη hB0)) (n - 1) (by omega) Rp
    ⟨fun r hr => lastBasis_vecMul_eq_iff.1 (h1 r hr), fun p hp => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simpa only [← mem_unipotentGroup_iff_unitriangular] using h2 p (lastBasis_vecMul_eq_iff.2 hp)⟩ a
  rwa [Nat.sub_add_cancel hn, W_top] at this
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp Col NN map_rowGrp)
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ Δ V U' : Subgroup H} [Countable Δ] {μ : Measure H}
  [μ.IsMulLeftInvariant] [SFinite μ] {D : Set H}
theorem lintegral_average_fundamentalDomain [LocallyCompactSpace V] (hD : IsFundamentalDomain Δ D μ) {ν E} (q : IsQ Δ V ν E)
    (hn : ∀ δ ∈ Δ, ∀ u, u ∈ V ↔ δ * u * δ⁻¹ ∈ V) {f : H → ℝ≥0∞} (hm : Measurable f)
    (hf : ∀ δ ∈ Δ, ∀ z, f (δ * z) = f z) : ∫⁻ z in D, ∫⁻ e in E, f (e.1 * z) ∂ν ∂μ = ∫⁻ z in D, f z ∂μ := by
  obtain ⟨D0, m0, e0, hD0⟩ := fd_meas hD
  rw [← setLIntegral_congr e0, ← setLIntegral_congr e0]
  have := q.1
  have := q.isRight
  have : ν.IsInvInvariant := haar_inv_of_right ν
  obtain ⟨κ, r, hr⟩ := PoincareSeriesBound.exists_repsOf Δ V
  have := hr.countable
  set g := D0.indicator f with hg
  have gm : Measurable g := hm.indicator m0
  rw [← lintegral_indicator m0 f, ← unfold_lint hD0 q.2.1 q.2.2.1 hr gm]
  have a2 : ∀ᵐ y ∂μ, ∀ᵐ e ∂ν, ∃! δ : Δ, δ • (e.1 * y) ∈ D0 := by
    obtain ⟨B, b1, b2, b3⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_unique hD0))
    have hc : Continuous fun p : H × V => p.2.1 * p.1 := by fun_prop
    have : ∀ᵐ y ∂μ, ∀ᵐ e ∂ν, e.1 * y ∉ B := by
      rw [Measure.ae_ae_comm (p := fun (y : H) (e : V) => e.1 * y ∉ B) (hc.measurable b2.compl)]
      exact ae_of_all _ fun e => (measurePreserving_mul_left μ e.1).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.1 b3)
    filter_upwards [this] with y hy
    filter_upwards [hy] with e he
    exact by_contra fun h => he (b1 h)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae a2] with y h2
  have cm : ∀ δ : H, Measurable fun e : V => g (δ * (e.1 * y)) := fun δ => gm.comp (by fun_prop)
  have l1 : ∀ k, ∫⁻ x, g (x.1 * (r k * y)) ∂ν =
      ∑' δ : Δ.subgroupOf V, ∫⁻ e in E, g (δ.1.1 * r k * (e.1 * y)) ∂ν := fun k => by
    have q' := q.iso (Γ' := Δ) (conjSubgroupEquiv₂ (r k) (hn _ (hr.1 k))) fun u => conj_mem_iff (hr.1 k) _
    have p2 := q'.meas_eq q
    let φ := (conjSubgroupEquiv₂ (r k) (hn _ (hr.1 k))).toHomeomorph
    have p3 : IsFundamentalDomain (Δ.subgroupOf V) (φ '' E) ν := p2 ▸ q'.2.1
    rw [p3.lintegral_eq_tsum'']
    refine tsum_congr fun δ => ?_
    conv_lhs => rw [← show ν.map φ = ν from p2]
    rw [φ.measurableEmbedding.restrict_map, φ.measurableEmbedding.lintegral_map, φ.injective.preimage_image]
    refine lintegral_congr fun e => ?_
    change g (δ.1.1 * (r k * e.1 * (r k)⁻¹) * _) = _
    simp [mul_assoc]
  simp only [l1]
  refine Eq.trans ?_ (ENNReal.tsum_prod' (f := fun c => ∫⁻ e in E, g ((hr.equiv c).1 * (e.1 * y)) ∂ν))
  rw [hr.equiv.tsum_eq fun δ : Δ => ∫⁻ e in E, g (δ.1 * (e.1 * y)) ∂ν,
    ← lintegral_tsum fun δ : Δ => (cm δ.1).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h2] with e ⟨δ, d1, d2⟩
  refine ((tsum_eq_single δ fun δ' h => Set.indicator_of_notMem (fun h' => h (d2 δ' h')) f).trans ?_).symm
  exact (Set.indicator_of_mem d1 _).trans (hf _ δ.2 _)
theorem exists_quotientMeasure_subgroupOf [LocallyCompactSpace V] {ν E} (q : IsQ Γ V ν E) (hle : V ≤ U') {Δ : Subgroup U'}
    (hΔ : ∀ u : U', u.1 ∈ V → (u ∈ Δ ↔ u.1 ∈ Γ)) : ∃ ν' E', IsQ Δ (V.subgroupOf U') ν' E' ∧
      ∀ f : H → ℝ≥0∞, ∫⁻ e in E', f e.1.1 ∂ν' = ∫⁻ e in E, f e.1 ∂ν := by
  let φ : V ≃ₜ* V.subgroupOf U' :=
    { (Subgroup.subgroupOfEquivOfLe hle).symm with
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have := q.1
  obtain ⟨K, hK, hE⟩ := q.2.2.2
  refine ⟨ν.map φ.toHomeomorph, φ.toHomeomorph '' E, ⟨φ.isHaarMeasure_map ν,
    q.2.1.image_of_equiv φ.toHomeomorph.toEquiv ?_
    ⟨fun γ => ⟨φ.symm γ.1, (hΔ _ γ.1.2).1 γ.2⟩, fun γ => ⟨φ γ.1, (hΔ _ γ.1.2).2 γ.2⟩, fun γ => rfl, fun γ => rfl⟩
    (fun γ u => rfl), ?_, φ '' K, hK.image φ.continuous, Set.image_mono hE⟩, fun f => ?_⟩
  · exact (MeasurePreserving.symm φ.toHomeomorph.toMeasurableEquiv
      ⟨φ.toHomeomorph.measurable, rfl⟩).quasiMeasurePreserving
  · rw [φ.toHomeomorph.measurableEmbedding.map_apply, φ.toHomeomorph.injective.preimage_image, q.2.2.1]
  · rw [φ.toHomeomorph.measurableEmbedding.restrict_map, φ.toHomeomorph.measurableEmbedding.lintegral_map,
      φ.toHomeomorph.injective.preimage_image]; rfl
end abs
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {b c : Fin n}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ}
def em (g : GG F S0 n) : Matrix (Fin n) (Fin n) (AA F S0) := of fun i j => en g i j
theorem em_mul (g h : GG F S0 n) : em (g * h) = em g * em h := Matrix.ext fun i j => by
  refine Prod.ext ?_ ?_ <;> simp [em, en, mul_apply, Prod.fst_sum, Prod.snd_sum]
def rv (x : Fin n → F) (g : GG F S0 n) : Fin n → AA F S0 := (fun i => toA F S0 (x i)) ᵥ* em g
theorem continuous_rowVector (x : Fin n → F) : Continuous (rv (S0 := S0) x) :=
  continuous_const.matrix_vecMul (continuous_matrix fun i j => continuous_adelicEntry i j)
theorem rowVector_mul (x : Fin n → F) (g h : GG F S0 n) : rv x (g * h) = rv x g ᵥ* em h := by rw [rv, em_mul, ← vecMul_vecMul, rv]
theorem rv_ratGL_mul (x : Fin n → F) (γ) (g : GG F S0 n) : rv x (rationalToAdelicGL₃ γ * g) = rv (x ᵥ* γ.val) g := by
  rw [rowVector_mul, rv, rv]; congr 1; funext j
  exact (RingHom.map_vecMul (toA F S0) γ.val x j).symm
variable [NeZero n]
def lastIndex₃ (n : ℕ) [NeZero n] : Fin n := ⟨n - 1, by have := NeZero.pos n; omega⟩
theorem rv_eA_eq_en_lst (g : GG F S0 n) (j) : rv (eA n F) g j = en g (lastIndex₃ n) j := by
  have := NeZero.pos n
  rw [rv, vecMul, dotProduct, Finset.sum_eq_single (lastIndex₃ n) (fun i _ hi => by
    rw [eA, if_neg fun e => hi (Fin.ext (by simp only [lastIndex₃]; omega)), map_zero, zero_mul]) (by simp), eA,
    if_pos (by simp only [lastIndex₃]; omega), map_one, one_mul]; rfl
theorem rv_eA_mul_of_inR {x : GG F S0 n} (h : InR (n - 1) x) (g) : rv (eA n F) (x * g) = rv (eA n F) g := by
  rw [rowVector_mul, ← one_mul g, rowVector_mul, one_mul]; congr 1; funext j
  have : j ≤ lastIndex₃ n := Fin.le_def.2 (by have := j.2; simp only [lastIndex₃]; omega)
  rw [rv_eA_eq_en_lst, rv_eA_eq_en_lst]
  exact Prod.ext ((h.1 _ j le_rfl this).trans ((one_mem (rowGrp n 0 _)) _ j (Nat.zero_le _) this).symm)
    ((h.2 _ j le_rfl this).trans ((one_mem (rowGrp n 0 _)) _ j (Nat.zero_le _) this).symm)
variable (F S0 n) in
def ΓR (k : ℕ) : Subgroup (NormOneAdelicGL F S0 n) := ((rowGrp n k F).map (rationalPointsGLHom S0)).subgroupOf _
theorem mem_ΓR {k} {g : NormOneAdelicGL F S0 n} : g ∈ ΓR n F S0 k ↔ ∃ γ ∈ rowGrp n k F, rationalToAdelicGL₃ γ = g.1 := Iff.rfl
theorem ΓR_le (k) : ΓR n F S0 k ≤ (ΓL F S0 _).subgroupOf (G1 F S0 _) := fun g ⟨γ, _, e⟩ => mem_ΓL.2 ⟨γ, e⟩
instance (k) : Countable (ΓR n F S0 k) := (Subgroup.inclusion_injective (ΓR_le k)).countable
def TruncatedWhittakerNormSq (χ : AddChar (AA F S0) ℂ) (Φ : GG F S0 n → ℂ) (S : Set (Fin n → AA F S0)) (k : ℕ) (g : GG F S0 n) : ℝ≥0∞ :=
  S.indicator 1 (rv (eA n F) g) * ‖PartialWhittakerFunction χ k Φ g‖ₑ ^ 2
theorem ind_meas {S : Set (Fin n → AA F S0)} (hS : IsClosed S) (x) :
    Measurable fun g : NormOneAdelicGL F S0 n => S.indicator (1 : (Fin n → AA F S0) → ℝ≥0∞) (rv x g.1) :=
  (measurable_const (a := (1 : ℝ≥0∞))).indicator
    (hS.preimage ((continuous_rowVector x).comp continuous_subtype_val)).measurableSet
theorem measurable_Gk (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {S} (hS : IsClosed S) (k) : Measurable fun g : NormOneAdelicGL F S0 n => TruncatedWhittakerNormSq χ Φ S k g.1 :=
  (ind_meas hS _).mul (((W_cont h hΦ.1 k).comp continuous_subtype_val).measurable.enorm.pow_const 2)
theorem chain (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {S} (hS : IsClosed S) (l : GeneralLinearMeasureData F S0 (Fin n)) (d : ℕ) : ∀ k, k + 1 + d = n →
    ∃ D, IsFundamentalDomain (ΓR n F S0 k) D l.μ ∧ ∫⁻ g in D, TruncatedWhittakerNormSq χ Φ S (k + 1) g.1 ∂l.μ ≤
      ∫⁻ g in l.D, (∑' x : Fin n → F, S.indicator 1 (rv x g.1)) * ‖Φ g.1‖ₑ ^ 2 ∂l.μ := by
  have := l.haar
  induction d with
  | zero =>
    intro k hk
    obtain ⟨κ, η, hr⟩ := PoincareSeriesBound.exists_repsOf ((ΓL F S0 _).subgroupOf (G1 F S0 _)) (ΓR n F S0 k)
    have := hr.countable
    refine ⟨_, (fd_sub l.fd (ΓR_le k) hr).1, (lintegral_iUnion_le _ _).trans ?_⟩
    simp only [lint_smul (f := fun g : NormOneAdelicGL F S0 n => TruncatedWhittakerNormSq χ Φ S (k + 1) g.1)]
    rw [← lintegral_tsum (f := fun i (z : NormOneAdelicGL F S0 n) => TruncatedWhittakerNormSq χ Φ S (k + 1) (η i * z).1) fun i => ((measurable_Gk h hΦ hS _).comp (measurable_const_mul _)).aemeasurable]
    choose γ hγ using fun i => show ∃ γ, rationalToAdelicGL₃ γ = (η i).1 from mem_ΓL.1 (hr.1 i)
    refine lintegral_mono fun g => ?_
    obtain rfl : k = n - 1 := by omega
    simp only [Function.comp, TruncatedWhittakerNormSq, Subgroup.coe_mul, ← hγ, rv_ratGL_mul, show n - 1 + 1 = n from hk, W_top, hΦ.2]
    rw [ENNReal.tsum_mul_right]
    refine mul_le_mul_left (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i => eA n F ᵥ* (γ i).val) (fun i j e => ?_)
      fun x => S.indicator 1 (rv x g.1)) _
    refine (hr.2 _ (hr.1 i)).unique (by simp) ⟨γ i * (γ j)⁻¹, lastBasis_vecMul_eq_iff.1 ?_, by simp [rationalGL_mul, rationalGL_inv, hγ]⟩
    rw [Units.val_mul, ← vecMul_vecMul, show eA n F ᵥ* (γ i).val = _ from e, vecMul_vecMul]; simp
  | succ d ih =>
    intro k hk
    obtain ⟨D, hD, hI⟩ := ih (k + 1) (by omega)
    let b : Fin n := ⟨k, by omega⟩
    let c : Fin n := ⟨k + 1, by omega⟩
    have hbc : (c : ℕ) = b + 1 := rfl
    have le : ΓR n F S0 k ≤ ΓR n F S0 (k + 1) := fun g ⟨γ, a, e⟩ => ⟨γ, row_le (Nat.le_succ _) a, e⟩
    obtain ⟨κ, η, hr⟩ := PoincareSeriesBound.exists_repsOf (ΓR n F S0 (k + 1)) (ΓR n F S0 k)
    have := hr.countable
    refine ⟨_, (fd_sub hD le hr).1, (lintegral_iUnion_le _ _).trans (le_trans ?_ hI)⟩
    simp only [lint_smul (f := fun g : NormOneAdelicGL F S0 n => TruncatedWhittakerNormSq χ Φ S (k + 1) g.1)]
    rw [← lintegral_tsum (f := fun i (z : NormOneAdelicGL F S0 n) => TruncatedWhittakerNormSq χ Φ S (k + 1) (η i * z).1) fun i => ((measurable_Gk h hΦ hS _).comp (measurable_const_mul _)).aemeasurable]
    choose γ h1 hγ using fun i => mem_ΓR.1 (hr.1 i)
    obtain ⟨ν', E', q', e'⟩ := exists_quotientMeasure_subgroupOf (qV (F := F) (S0 := S0) (n := n) c) (adelicRadicalGL_le_normOne _) (Δ := ΓR n F S0 (k + 1))
      fun u hu => ⟨fun a => ΓR_le _ a, fun a => let ⟨δ, e⟩ := mem_ΓL.1 a; ⟨δ, rat_N (e ▸ hu), e⟩⟩
    have iR : ∀ {x : GG F S0 n}, InR (k + 1) x → InR (n - 1) x := fun a =>
      ⟨row_le (by omega) a.1, row_le (by omega) a.2⟩
    rw [← lintegral_average_fundamentalDomain hD q' (fun δ ⟨γ, a, e⟩ u => ⟨fun m => by
        show (δ.1 * u.1 * δ.1⁻¹) ∈ ColumnUnipotentRadical n F S0 c
        rw [← show rationalToAdelicGL₃ γ = δ.1 from e]; exact (inR_rat a).conj m, fun m => by
        have := (inR_rat a).inv.conj (show δ.1 * u.1 * δ.1⁻¹ ∈ ColumnUnipotentRadical n F S0 c from m)
        rw [show rationalToAdelicGL₃ γ = δ.1 from e] at this
        simpa [mul_assoc, Subgroup.mem_subgroupOf] using this⟩) (measurable_Gk h hΦ hS _) fun δ ⟨γ, a, e⟩ z => by
      rw [Subgroup.coe_mul, ← show rationalToAdelicGL₃ γ = δ.1 from e, TruncatedWhittakerNormSq, TruncatedWhittakerNormSq, rv_eA_mul_of_inR (iR (inR_rat a)), W_row (b := c) h hΦ a]]
    refine lintegral_mono fun g => ?_
    simp only [Function.comp, Subgroup.coe_mul, ← hγ]
    rw [e' fun u => TruncatedWhittakerNormSq χ Φ S (k + 1 + 1) (u * g.1)]
    simp only [TruncatedWhittakerNormSq, fun i => rv_eA_mul_of_inR (iR (inR_rat (h1 i))) g.1, fun u : ColumnUnipotentRadical n F S0 c => rv_eA_mul_of_inR (inR_V u.2) g.1]
    rw [ENNReal.tsum_mul_left, lintegral_const_mul' _ _ (by by_cases e : rv (eA n F) g.1 ∈ S <;> simp [e])]
    refine mul_le_mul_right ?_ _
    have cc := (periodic_partialWhittakerFunction_column h hΦ hbc g.1).1
    have inj : Function.Injective fun i => row b c (γ i) := fun i j e =>
      (hr.2 _ (hr.1 i)).unique (by simp) ⟨γ i * (γ j)⁻¹, (row_eq hbc (h1 i) (h1 j)).1 e, by
        simp [rationalGL_mul, rationalGL_inv, hγ]⟩
    have e2 : ∫⁻ u in UnipotentColumnFundamentalDomain n F S0 c, ‖PartialWhittakerFunction χ (k + 1 + 1) Φ (u.1 * g.1)‖ₑ ^ 2 ∂νV n F S0 c =
        ENNReal.ofReal (∫ u in UnipotentColumnFundamentalDomain n F S0 c, ‖hh χ Φ b c g.1 (pc c u.1)‖ ^ 2 ∂νV n F S0 c) := by
      rw [ofReal_integral_eq_lintegral_ofReal ((qV c).integrableOn
        (f := fun u => ‖hh χ Φ b c g.1 (pc c u.1)‖ ^ 2) ((cc.comp (isRationalAdditiveSurjection_columnProjection hbc).cont).norm.pow 2))
        (.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun u => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm, show PartialWhittakerFunction χ (k + 1 + 1) Φ (u.1 * g.1) = _ from
        fac h hΦ hbc u.2 g.1, norm_mul, ψ', norm_mul, h.nrm, h.norm_ch₂, one_mul, one_mul]
    rw [e2]
    refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
    classical
    have := bessel' h (qV c) (isRationalAdditiveSurjection_columnProjection hbc) cc (s.image fun i => row b c (γ i))
    rw [Finset.sum_image inj.injOn] at this
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal this)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact congrArg (‖·‖ₑ ^ 2) (fourierCoeff_row_eq_partialWhittakerFunction h hΦ hbc (h1 i) g.1).symm
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.PoissonWeilSplitting
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Red LocalHarmonicAnalysis.Four WhittakerFunctionals SymplecticTransfer.AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
abbrev X (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) := Fin n → AA F S0
instance (priority := high) : MeasurableSpace (X F S0 n) := borel _
instance : BorelSpace (X F S0 n) := ⟨rfl⟩
abbrev Y (n : ℕ) (T : Finset (Pf F S0)) :=
  (InfinitePlace F → Fin n → ℝ) × (∀ v : S0, Fin n → Fv F v.1) × ∀ v : T, Fin n → Fv F v.1.1
instance bY1 : BorelSpace (InfinitePlace F → Fin n → ℝ) := Pi.borelSpace
instance bY2 : BorelSpace (∀ v : S0, Fin n → Fv F v.1) := Pi.borelSpace
instance bY3 (T : Finset (Pf F S0)) : BorelSpace (∀ v : T, Fin n → Fv F v.1.1) := Pi.borelSpace
instance bY4 (T : Finset (Pf F S0)) : BorelSpace ((∀ v : S0, Fin n → Fv F v.1) × ∀ v : T, Fin n → Fv F v.1.1) :=
  Prod.borelSpace
instance bY (T : Finset (Pf F S0)) : BorelSpace (Y n T) := Prod.borelSpace
def pT (T : Finset (Pf F S0)) : X F S0 n →+ Y n T where
  toFun x := (fun w i => (x i).1.1 w, fun v i => (x i).1.2 v, fun v i => finiteAdeleEval v.1 (x i).2)
  map_zero' := rfl
  map_add' _ _ := rfl
theorem pT_cont (T : Finset (Pf F S0)) : Continuous (pT (n := n) T) := by
  refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_)
  exact continuous_pi fun v => continuous_pi fun i => (continuous_finiteAdeleEval _).comp (by fun_prop)
def IntegralOutsideVectors (n : ℕ) (T : Finset (Pf F S0)) : AddSubgroup (X F S0 n) where
  carrier := {x | ∀ i, ∀ v ∉ T, ‖finiteAdeleEval v (x i).2‖ ≤ 1}
  zero_mem' := fun i v _ => by simp
  add_mem' := fun a b i v h => norm_add_le_of_le_local (a i v h) (b i v h)
  neg_mem' := fun a i v h => by simpa using a i v h
theorem isOpen_UT (T : Finset (Pf F S0)) : IsOpen (IntegralOutsideVectors n T : Set (X F S0 n)) := by
  rw [show (IntegralOutsideVectors n T : Set (X F S0 n)) = ⋂ i, (fun x => (x i).2) ⁻¹' AfT T from
    Set.ext fun x => by rw [Set.mem_iInter]; rfl]
  exact isOpen_iInter_of_finite fun i => (isOpen_adelesIntegralOutside T).preimage (by fun_prop)
open Classical in
def sT (T : Finset (Pf F S0)) (y : Y n T) : X F S0 n := fun i => ((fun w => y.1 w i, fun v => y.2.1 v i),
  Af.mk' (fun v => if h : v ∈ T then y.2.2 ⟨v, h⟩ i else 0) (T.eventually_cofinite_notMem.mono fun v h => by simp [h]))
theorem sT_f (T : Finset (Pf F S0)) (y : Y n T) (i v) :
    finiteAdeleEval v (sT T y i).2 = open Classical in if h : v ∈ T then y.2.2 ⟨v, h⟩ i else 0 := rfl
theorem pT_sT (T : Finset (Pf F S0)) (y : Y n T) : pT T (sT T y) = y :=
  Prod.ext rfl (Prod.ext rfl (funext fun v => funext fun i => (sT_f T y i v).trans (dif_pos v.2)))
theorem sT_mem (T : Finset (Pf F S0)) (y : Y n T) : sT T y ∈ IntegralOutsideVectors n T := fun i v h => by simp [sT_f, h]
theorem sT_cont (T : Finset (Pf F S0)) : Continuous (sT (n := n) T) := continuous_pi fun i =>
  Continuous.prodMk (by fun_prop) (continuous_finiteAdeles_of_components₂ T (fun y => sT_mem T y i) fun v => by
    simp only [finiteAdeleEval_mk]; split_ifs <;> fun_prop)
theorem cpt_pre (T : Finset (Pf F S0)) {K : Set (Y n T)} (hK : IsCompact K) : IsCompact (pT T ⁻¹' K ∩ IntegralOutsideVectors n T) := by
  have z : IsCompact (Set.univ.pi fun _ : Fin n => ({0} : Set (RR F S0)) ×ˢ (IntegralFiniteAdeles₃ F S0 : Set (Af F S0))) :=
    isCompact_univ_pi fun _ => isCompact_singleton.prod isCompact_integralFiniteAdeles₃
  refine ((hK.image (sT_cont T)).add z).of_isClosed_subset ((hK.isClosed.preimage (pT_cont T)).inter
    ((IntegralOutsideVectors n T).isClosed_of_isOpen (isOpen_UT T))) fun x hx => ⟨_, ⟨_, hx.1, rfl⟩, x - sT T (pT T x), fun i _ => ⟨?_, fun v => ?_⟩, by simp⟩
  · exact sub_eq_zero.2 rfl
  · show ‖finiteAdeleEval v ((x i).2 - (sT T (pT T x) i).2)‖ ≤ 1
    rw [map_sub, sT_f]; split_ifs with h
    · rw [show (pT T x).2.2 ⟨v, h⟩ i = finiteAdeleEval v (x i).2 from rfl, sub_self, norm_zero]; exact zero_le_one
    · simpa using hx.2 i v h
def productVectorMeasure (n : ℕ) (T : Finset (Pf F S0)) : Measure (Y n T) :=
  (Measure.pi fun _ => volume).prod ((Measure.pi fun v => integralVectorHaar n v.1).prod (Measure.pi fun v => integralVectorHaar n v.1.1))
instance (T : Finset (Pf F S0)) : (productVectorMeasure n T).IsAddHaarMeasure := by
  have : (Measure.pi fun _ : InfinitePlace F => (volume : Measure (Fin n → ℝ))).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have : (Measure.pi fun v : S0 => integralVectorHaar n v.1).IsAddHaarMeasure := inferInstance
  have : (Measure.pi fun v : T => integralVectorHaar n v.1.1).IsAddHaarMeasure := inferInstance
  have : ((Measure.pi fun v : S0 => integralVectorHaar n v.1).prod (Measure.pi fun v : T => integralVectorHaar n v.1.1)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.prod.instIsAddHaarMeasure _ _
def AdelicUnitBox (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) : Set (X F S0 n) :=
  {x | ∀ i, (∀ w, (x i).1.1 w ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ v, ‖(x i).1.2 v‖ ≤ 1) ∧ ∀ v, ‖finiteAdeleEval v (x i).2‖ ≤ 1}
set_option synthInstance.maxHeartbeats 80000 in
theorem push (μ : Measure (X F S0 n)) [μ.IsAddHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ T : Finset (Pf F S0),
    (μ.restrict (IntegralOutsideVectors n T)).map (pT T) = c • productVectorMeasure n T := by
  have key : ∀ T : Finset (Pf F S0), ∃ c : ℝ≥0, (c : ℝ≥0∞) = μ (AdelicUnitBox F S0 n) ∧ (μ.restrict (IntegralOutsideVectors n T)).map (pT T) = c • productVectorMeasure n T := fun T => by
    have m := (pT_cont (n := n) T).measurable
    have mU := (isOpen_UT (n := n) T).measurableSet
    have : IsFiniteMeasureOnCompacts ((μ.restrict (IntegralOutsideVectors n T)).map (pT T)) := ⟨fun K hK => by
      rw [Measure.map_apply m hK.measurableSet, Measure.restrict_apply' mU]; exact (cpt_pre T hK).measure_lt_top⟩
    have : ((μ.restrict (IntegralOutsideVectors n T)).map (pT T)).IsAddLeftInvariant := ⟨fun y => Measure.ext fun s hs => by
      rw [Measure.map_apply (measurable_const_add y) hs, Measure.map_apply m hs,
        Measure.map_apply m (measurable_const_add y hs), Measure.restrict_apply' mU, Measure.restrict_apply' mU,
        ← measure_preimage_add μ (sT T y) (pT T ⁻¹' s ∩ IntegralOutsideVectors n T)]
      congr 1; ext x
      simp [pT_sT, (IntegralOutsideVectors n T).add_mem_cancel_left (sT_mem T y)]⟩
    have e := Measure.isAddLeftInvariant_eq_smul ((μ.restrict (IntegralOutsideVectors n T)).map (pT T)) (productVectorMeasure n T)
    refine ⟨_, ?_, e⟩
    let B : Set (Y n T) := (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun v => {x | ‖x‖ ≤ 1}) ×ˢ (Set.univ.pi fun v => {x | ‖x‖ ≤ 1})
    have mB : MeasurableSet B := (MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod
      ((MeasurableSet.univ_pi fun _ => (vec_ball_open one_pos).measurableSet).prod
        (MeasurableSet.univ_pi fun _ => (vec_ball_open one_pos).measurableSet))
    have := congrArg (fun ν : Measure (Y n T) => ν B) e
    simp only [Measure.smul_apply, Measure.map_apply m mB, Measure.restrict_apply' mU] at this
    rw [show productVectorMeasure n T B = 1 by
      simp only [productVectorMeasure, B, Measure.prod_prod, Measure.pi_pi, vectorVolume_unitBall, volume_pi]; simp, ENNReal.smul_def,
      smul_eq_mul, mul_one] at this
    rw [← this]; congr 1; ext x
    simp only [B, AdelicUnitBox, pT, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Set.mem_ofPred_eq, pi_norm_le_iff_of_nonneg (zero_le_one (α := ℝ))]
    exact ⟨fun ⟨⟨a, b, c⟩, d⟩ i => ⟨fun w => a w i, fun v => b v i, fun v => by
      by_cases h : v ∈ T
      · exact c ⟨v, h⟩ i
      · exact d i v h⟩, fun h => ⟨⟨fun w i => (h i).1 w, fun v i => (h i).2.1 v, fun v i => (h i).2.2 v⟩,
        fun i v _ => (h i).2.2 v⟩⟩
  choose c h1 h2 using key
  refine ⟨c ∅, fun z => ?_, fun T => (h2 T).trans (by rw [ENNReal.coe_injective ((h1 T).trans (h1 ∅).symm)])⟩
  have := congrArg (fun ν : Measure (Y n (∅ : Finset (Pf F S0))) => ν Set.univ) (h2 ∅)
  simp only [z, zero_smul, Measure.map_apply (pT_cont _).measurable .univ, Set.preimage_univ, Measure.restrict_apply_univ] at this
  exact ((isOpen_UT ∅).measure_pos μ ⟨0, zero_mem _⟩).ne' (by simpa using this)
abbrev SR (F : Type) [Field F] [NumberField F] (S0 : Finset (Pl F)) (n : ℕ) :=
  (InfinitePlace F → SchwartzMap (Fin n → ℝ) ℂ) × ∀ v : S0, SchwartzBruhatSpace n v.1
variable (ΦR : SR F S0 n) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1)
def fA (x : X F S0 n) : ℂ := ((∏ w, ΦR.1 w fun i => (x i).1.1 w) * ∏ v, (ΦR.2 v).1 fun i => (x i).1.2 v) *
  ∏ᶠ v, (Φ v).1 fun i => finiteAdeleEval v (x i).2
def ProductTestFunction₂ (T : Finset (Pf F S0)) (y : Y n T) : ℂ := (∏ w, ΦR.1 w (y.1 w)) * ((∏ v, (ΦR.2 v).1 (y.2.1 v)) * ∏ v : T, (Φ v).1 (y.2.2 v))
theorem GT_cont (T : Finset (Pf F S0)) : Continuous (ProductTestFunction₂ ΦR Φ T) :=
  (continuous_finsetProd _ fun w _ => (ΦR.1 w).continuous.comp (by fun_prop)).mul
    ((continuous_finsetProd _ fun v _ => (ΦR.2 v).2.1.continuous.comp (by fun_prop)).mul
      (continuous_finsetProd _ fun v _ => (Φ v).2.1.continuous.comp (by fun_prop)))
variable {Φ} {T : Finset (Pf F S0)} (hT : ∀ v ∉ T, (Φ v).1 = integralVectorIndicator n v.1)
include hT
theorem adelicTestFunction_eq_indicator : fA ΦR Φ = (IntegralOutsideVectors n T : Set (X F S0 n)).indicator fun x => ProductTestFunction₂ ΦR Φ T (pT T x) := funext fun x => by
  by_cases h : x ∈ IntegralOutsideVectors n T
  · rw [Set.indicator_of_mem h, fA, GlobalWeilRepresentation.fp_eq T fun v hv => by
      rw [hT v hv]; exact if_pos ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => h i v hv), mul_assoc]; rfl
  · rw [Set.indicator_of_notMem h, fA]
    obtain ⟨i, v, hv, e⟩ : ∃ i, ∃ v ∉ T, ¬ ‖finiteAdeleEval v (x i).2‖ ≤ 1 := by by_contra! k; exact h k
    rw [finprod_eq_zero _ v (by rw [hT v hv]; exact if_neg fun k => e ((norm_le_pi_norm _ i).trans k)) ?_, mul_zero]
    refine eventually_cofinite.1 ?_
    filter_upwards [T.eventually_cofinite_notMem, eventually_all.2 fun i => eventually_norm_finiteAdeleEval_le_one (x i).2] with v a b
    rw [hT v a]; exact if_pos ((pi_norm_le_iff_of_nonneg zero_le_one).2 b)
theorem continuous_adelicTestFunction : Continuous (fA ΦR Φ) := by
  rw [adelicTestFunction_eq_indicator ΦR hT]
  exact (show IsClopen (IntegralOutsideVectors n T : Set (X F S0 n)) from ⟨(IntegralOutsideVectors n T).isClosed_of_isOpen (isOpen_UT T), isOpen_UT T⟩).continuous_indicator
    ((GT_cont ΦR Φ T).comp (pT_cont T))
theorem exists_summable_bound_fA_on_compact {K : Set (X F S0 n)} (hK : IsCompact K) : ∃ u : (Fin n → F) → ℝ, Summable u ∧
    ∀ x ∈ K, ∀ r, ‖fA ΦR Φ ((fun i => toA F S0 (r i)) + x)‖ ≤ u r := by
  obtain ⟨k, c, -, hc⟩ := exists_summable_uD F n
  have cS : IsCompact (pT T ⁻¹' (({0} : Set _) ×ˢ (Set.univ.pi fun v => tsupport (ΦR.2 v).1) ×ˢ
      Set.univ.pi fun v : T => tsupport (Φ v).1) ∩ IntegralOutsideVectors n T) := cpt_pre T (isCompact_singleton.prod
        ((isCompact_univ_pi fun v => (ΦR.2 v).2.2).prod (isCompact_univ_pi fun v => (Φ v).2.2)))
  obtain ⟨d, d0, hd⟩ := den_cpt (isCompact_iUnion fun i => (cS.add hK.neg).image (continuous_apply i))
  set D := Ideal.absNorm (Ideal.span {d})
  have D0 : 0 < D := Nat.pos_of_ne_zero (by simpa [D] using d0)
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {d}))
  obtain ⟨R, hR⟩ := (hK.image (continuous_fst.comp (pT_cont T))).isBounded.exists_norm_le
  choose B hB using fun v => (ΦR.2 v).2.2.exists_bound_of_continuous (ΦR.2 v).2.1.continuous
  choose B' hB' using fun v => (Φ v).2.2.exists_bound_of_continuous (Φ v).2.1.continuous
  let A := fun w => 2 ^ k * ((Finset.Iic (k, 0)).sup fun m => SchwartzMap.seminorm ℂ m.1 m.2) (ΦR.1 w)
  have hA : ∀ w y, (1 + ‖y‖) ^ k * ‖ΦR.1 w y‖ ≤ A w := fun w y => by
    simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) (n := 0) le_rfl le_rfl (ΦR.1 w) y
  refine ⟨fun r => D ^ k * (∏ w, (1 + |R|) ^ k * A w) * ((∏ v, B v) * ∏ v : T, B' v) * uD k D r,
    (hc D D0).1.mul_left _, fun x hx r => ?_⟩
  have b0 : ∀ v, 0 ≤ B v := fun v => (norm_nonneg _).trans (hB v 0)
  have b1 : ∀ v, 0 ≤ B' v := fun v => (norm_nonneg _).trans (hB' v 0)
  have a0 : ∀ w, 0 ≤ A w := fun w => le_trans (by positivity) (hA w 0)
  have p1 := Finset.prod_nonneg fun w (_ : w ∈ Finset.univ) => mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |R|) k) (a0 w)
  have p2 := mul_nonneg (Finset.prod_nonneg fun v (_ : v ∈ Finset.univ) => b0 v)
    (Finset.prod_nonneg fun (v : T) (_ : v ∈ Finset.univ) => b1 v)
  set z := (fun i => toA F S0 (r i)) + x with hz
  by_cases z0 : fA ΦR Φ z = 0
  · rw [z0, norm_zero]; have := zero_le_uD k D r; positivity
  rw [adelicTestFunction_eq_indicator ΦR hT] at z0 ⊢
  have zU : z ∈ IntegralOutsideVectors n T := Set.mem_of_indicator_ne_zero z0
  rw [Set.indicator_of_mem zU] at z0 ⊢
  have rD : r ∈ IntD D := fun i v => by
    let o : X F S0 n := fun i => (((z i).1.1, 0), 0)
    have po : pT T (z - o) = (0, (pT T z).2) := Prod.ext (funext fun w => funext fun j => sub_self _)
      (Prod.ext (funext fun w => funext fun j => sub_zero _) (funext fun w => funext fun j => congrArg (finiteAdeleEval _) (sub_zero _)))
    have := hd _ (Set.mem_iUnion.2 ⟨i, z - o + -x, ⟨z - o, ⟨by
      rw [Set.mem_preimage, po]
      exact ⟨rfl, fun v _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul
        (right_ne_zero_of_mul z0)) v (Finset.mem_univ _)), fun v _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1
        (right_ne_zero_of_mul (right_ne_zero_of_mul z0)) v (Finset.mem_univ _))⟩,
      fun j v h => by simpa [o] using zU j v h⟩, -x, by simpa using hx, rfl⟩, rfl⟩) v
    have e0 : evA v (o i) = 0 := place_induction (S0 := S0) (P := fun v => evA v (o i) = 0)
      (fun v => by rw [evA_of_mem_finset]; rfl) (fun v => by rw [evA_eq_evf]; rfl) v
    simp only [hz, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, map_mul, map_add, map_sub, map_neg, e0, evA_toA] at this
    rw [show (D : F) = (e : F) * d by exact_mod_cast congrArg (fun a : 𝓞 F => (a : F)) he.symm, mul_assoc, map_mul,
      norm_mul, map_mul]
    exact mul_le_one₀ (norm_toCompletion_integer_le_one e) (norm_nonneg _) (by simpa using this)
  have q : 1 + ‖ScaledRealEmbedding D r‖ ≤ D * ∏ w, (1 + |R|) * (1 + ‖(pT T z).1 w‖) := by
    have o : ∀ w, 1 ≤ (1 + |R|) * (1 + ‖(pT T z).1 w‖) := fun w =>
      one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg R]) (by linarith [norm_nonneg ((pT T z).1 w)])
    have D1 : (1 : ℝ) ≤ D := by exact_mod_cast D0
    have o' := Finset.one_le_prod₀ (s := Finset.univ) fun w _ => o w
    rw [add_comm, ← le_sub_iff_add_le]
    refine (pi_norm_le_iff_of_nonneg (by nlinarith)).2 fun ⟨w, i⟩ => ?_
    have s : (1 + |R|) * (1 + ‖(pT T z).1 w‖) ≤ ∏ w, (1 + |R|) * (1 + ‖(pT T z).1 w‖) := by
      classical
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
      exact le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun w _ => o w)
    have e1 : re w (r i) = (pT T z).1 w i - (pT T x).1 w i := by simp [hz, pT]; rfl
    have e2 := (norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ w).trans ((hR _ ⟨x, hx, rfl⟩).trans (le_abs_self R)))
    have e3 := norm_le_pi_norm ((pT T z).1 w) i
    have e4 : ‖re w (r i)‖ ≤ ‖(pT T z).1 w‖ + |R| := by rw [e1]; exact (norm_sub_le _ _).trans (add_le_add e3 e2)
    simp only [ScaledRealEmbedding, map_mul, map_natCast, norm_mul, Real.norm_natCast]
    nlinarith [norm_nonneg (re w (r i)), mul_nonneg (abs_nonneg R) (norm_nonneg ((pT T z).1 w))]
  beta_reduce
  rw [uD, Set.indicator_of_mem rD, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ProductTestFunction₂, norm_mul, norm_mul, norm_prod,
    norm_prod, norm_prod, mul_right_comm]
  refine mul_le_mul ?_ (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hB v _)
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hB' v _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_nonneg fun v _ => b0 v)) (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q k)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
  rw [mul_pow, mul_left_comm, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => ?_) (by positivity)
  rw [mul_pow, mul_left_comm, mul_comm ‖_‖]
  exact mul_le_mul_of_nonneg_left (hA w _) (by positivity)
end LocalHarmonicAnalysis.PoissonWeilSplitting
end
end
