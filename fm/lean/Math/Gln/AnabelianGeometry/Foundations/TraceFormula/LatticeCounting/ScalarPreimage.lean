import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.Part01
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function

theorem fg_le_of_monotone_chain {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] {A : Submodule O M} (hA : A.FG) (P : ℕ → Submodule O M)
    (hP : ∀ n, P n ≤ P (n + 1)) (h : ∀ v ∈ A, ∃ n, v ∈ P n) : ∃ n, A ≤ P n := by
  obtain ⟨S, rfl⟩ := hA
  choose! n hn using h
  exact ⟨S.sup n, Submodule.span_le.2 fun v hv => monotone_nat_of_le_succ hP (Finset.le_sup hv) (hn v (Submodule.subset_span hv))⟩

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {x : P ka K} {γ : GL (Fin k) K}
  {E : Type} [Field E] [Algebra K E] {s s' : ℕ}
  {ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K} {e : Eˣ} {R : Subring E} {g₀ : GL (Fin k) K} {v₀ : Fin k → K} {X : Ce ka K} {t : K}
  {w : Eˣ → (Fin s → ℤ) × (Fin s' → ℤ)} {V : P X.kb X.L} {δ : G X k}

theorem exists_pow_smul_mem_columnLattice (hF : B.IsFunField ka K) (ht : B.IsUnif x t) (a b : GL (Fin k) K) : ∃ N : ℕ, ∀ v ∈ ColumnLattice x a, t ^ N • v ∈ ColumnLattice x b := by
  obtain ⟨N, hN⟩ := exists_mem_boundedValuationMatrices hF ht (b⁻¹ * a).val
  refine ⟨N, fun v hv i => ?_⟩
  have : b⁻¹.val *ᵥ (t ^ N • v) = (t ^ N • (b⁻¹ * a).val) *ᵥ (a⁻¹.val *ᵥ v) := by
    rw [smul_mulVec, mulVec_smul, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right]
  rw [this]
  refine sum_mem (t := Finset.univ) fun j _ => mul_mem (a := t ^ N * (b⁻¹ * a).val i j) ?_ (hv j)
  have := hN i j
  rwa [_root_.zpow_neg, zpow_natCast, ← mul_one (_ ^ N)⁻¹, le_inv_mul_iff₀ (pow_pos (valuation_unif_pos₃ ht) N), ← map_pow, ← map_mul,
    ValuationSubring.valuation_le_one_iff] at this

variable [Module E (Fin k → X.L)] (hσ : ∀ (y : E) (v : Fin k → X.L), y • v = MatrixBaseChangeHom X (ρ y) *ᵥ v)
include hσ

theorem smul_eq_unitsToGeneralLinear_mulVec (y : Eˣ) (v : Fin k → X.L) : y.1 • v = (io X (UnitsToGeneralLinear ρ y)).val *ᵥ v := hσ y v

def ScalarPreimageSubmodule (y : E) (B : Submodule V.1 (Fin k → X.L)) : Submodule V.1 (Fin k → X.L) where
  carrier := {v | y • v ∈ B}
  add_mem' := fun {a b} ha hb => show y • (a + b) ∈ B from smul_add y a b ▸ add_mem ha hb
  zero_mem' := show y • (0 : Fin k → X.L) ∈ B by simp
  smul_mem' := fun o v hv => show y • (o.1 • v) ∈ B by
    rw [hσ, mulVec_smul, ← hσ]; exact B.smul_mem o hv

theorem lattice_fg_and_span_eq_top_of_commensurable (hX : X.IsValidConstantExtension) {N : Submodule V.1 (Fin k → X.L)} {a b : G X k} (r r' : Eˣ) (h : ∀ v ∈ N, r.1 • v ∈ ColumnLattice V a)
    (h' : ∀ v ∈ ColumnLattice V b, r'.1 • v ∈ N) : N.FG ∧ Submodule.span X.L (N : Set (Fin k → X.L)) = ⊤ := by
  have := PadicSections.H.place_isDiscreteValuationRing₂ hX.2.2.1 V
  refine ⟨(columnLattice_fg (g := io X (UnitsToGeneralLinear ρ r⁻¹) * a)).of_le fun v hv => ?_, eq_top_iff.2 ?_⟩
  · have := (mulVec_mem_columnLattice_mul_iff (h := io X (UnitsToGeneralLinear ρ r⁻¹))).2 (h v hv)
    rwa [← smul_eq_unitsToGeneralLinear_mulVec hσ, smul_smul, Units.inv_mul, one_smul] at this
  · rw [← span_columnLattice_eq_top (V := V) (g := io X (UnitsToGeneralLinear ρ r') * b)]
    refine Submodule.span_mono fun v hv => ?_
    have e : r'.1 • r'⁻¹.1 • v = v := by rw [smul_smul, Units.mul_inv, one_smul]
    rw [← e] at hv ⊢
    exact h' _ (mulVec_mem_columnLattice_mul_iff.1 (smul_eq_unitsToGeneralLinear_mulVec hσ r' _ ▸ hv))

variable (H : IsPlaceCycleAbove X x t V) (D : EllipticElementLatticeData x γ ρ e R g₀ v₀)
include H D

theorem exists_unit_smul_mem_columnLattice (a b : G X k) : ∃ r : Eˣ, r.1 ∈ R ∧ ∀ v ∈ ColumnLattice V a, r.1 • v ∈ ColumnLattice V b := by
  obtain ⟨N, hN⟩ := exists_pow_smul_mem_columnLattice H.H.ok.2.2.1 (H.H.up V H.hV) a b
  refine ⟨.mk0 (algebraMap K E (t ^ N)) (by simp [ne_zero_of_isUnif₁₂ H.H.un]),
    D.alg (pow_mem ((x.1.valuation_le_one_iff _).1 H.H.un.1.le) N), fun v hv => ?_⟩
  have : MatrixBaseChangeHom X (ρ (algebraMap K E (t ^ N))) = algebraMap K X.L t ^ N • (1 : Matrix _ _ _) := by
    rw [ρ.commutes]
    ext a b
    by_cases h : a = b <;> simp [Matrix.algebraMap_matrix_apply, h, -map_pow, ← map_pow (algebraMap K X.L)]
  rw [Units.val_mk0, hσ, this, smul_mulVec, one_mulVec]
  exact hN v hv

theorem mem_iff_smul_mem_columnLattice (y : Eˣ) : y.1 ∈ R ↔ ∀ v ∈ ColumnLattice V (io X g₀), y.1 • v ∈ ColumnLattice V (io X g₀) := by
  simp only [smul_eq_unitsToGeneralLinear_mulVec hσ]
  rw [mulVec_mem_columnLattice_iff_isIntegralAtPlace, ← map_inv, ← map_mul, ← map_mul, isIntegralAtPlace_io_iff H.hV, D.int]

theorem mem_of_smul_columnLattice_stable (W : SemilocalExponentVectors R w e) {a : G X k} {y : Eˣ} (h : ∀ v ∈ ColumnLattice V a, y.1 • v ∈ ColumnLattice V a) : y.1 ∈ R := by
  obtain ⟨r, -, hr⟩ := exists_unit_smul_mem_columnLattice hσ H D a (io X g₀)
  obtain ⟨r', -, hr'⟩ := exists_unit_smul_mem_columnLattice hσ H D (io X g₀) a
  refine W.bd (r := r * r') fun n => (mem_iff_smul_mem_columnLattice hσ H D _).2 fun v hv => ?_
  rw [mul_right_comm, Units.val_mul, Units.val_mul, mul_smul, mul_smul]
  refine hr _ ?_
  induction n with
  | zero => simpa using hr' v hv
  | succ n ih => rw [pow_succ', Units.val_mul, mul_smul]; exact h _ ih

variable {φ : (Fin k → X.L) ≃+ (Fin k → X.L)} (hφ : ∀ v, φ v = (fun w => δ.val *ᵥ (X.θ ∘ w))^[Nat.gcd X.n x.deg] v)
  (hZ : ∀ y, io X (UnitsToGeneralLinear ρ y) ∈ TwistedCentralizer₂ X δ)
include hφ hZ

omit H D in
theorem map_smul_scalar_comm (y : E) (v : Fin k → X.L) : φ (y • v) = y • φ v := by
  by_cases h : y = 0
  · simp [h]
  rw [hφ, hφ, hσ, hσ]
  exact iterate_mulVec_theta_comm_of_mem_zc (hZ (.mk0 y h)) _ _

theorem exists_stable_columnLattice_with_multiplierRing (W : SemilocalExponentVectors R w e) (hP : IsEllipticNormPair X γ δ) : ∃ a : G X k, (∀ v ∈ ColumnLattice V a, φ v ∈ ColumnLattice V a) ∧
    ∀ y : E, y ∈ R ↔ ∀ v ∈ ColumnLattice V a, y • v ∈ ColumnLattice V a := by
  have h1 : ∀ y ∈ R, ∀ v ∈ ColumnLattice V (io X g₀), y • v ∈ ColumnLattice V (io X g₀) := fun y hy => by
    by_cases h : y = 0
    · simp [h]
    exact (mem_iff_smul_mem_columnLattice hσ H D (.mk0 y h)).1 hy
  have h2 : ∀ (y : E) i v, φ^[i] (y • v) = y • φ^[i] v := fun y i =>
    (Function.Commute.iterate_left (g := fun v => y • v) (map_smul_scalar_comm hσ hφ hZ y) i).eq
  have h3 : ∀ i v, φ^[i] v = (fun w => δ.val *ᵥ (X.θ ∘ w))^[Nat.gcd X.n x.deg * i] v := fun i v => by rw [funext hφ, iterate_mul]
  let N : Submodule V.1 (Fin k → X.L) :=
    { carrier := {v | ∀ i, φ^[i] v ∈ ColumnLattice V (io X g₀)}
      add_mem' := fun ha hb i => by rw [iterate_map_add]; exact add_mem (ha i) (hb i)
      zero_mem' := fun i => by rw [iterate_map_zero]; exact zero_mem _
      smul_mem' := fun o v hv i => by
        have := hv i
        rw [h3] at this ⊢
        refine (semilinear_iterate_smul _ o.1 v).symm ▸ Submodule.smul_mem _ (⟨_, ?_⟩ : V.1) this
        rw [← mem_iterate_placeTwist_iff H.pc, pl_iterate_gcd_mul H]; exact o.2 }
  obtain ⟨r, hr⟩ := exists_iterate_eq_io_mulVec H hP hφ
  choose u hu hu' using fun i => exists_unit_smul_mem_columnLattice hσ H D ((fun g => δ * tg X g)^[Nat.gcd X.n x.deg * i] (io X g₀)) (io X g₀)
  have hN := lattice_fg_and_span_eq_top_of_commensurable hσ H.H.ok (N := N) (a := io X g₀) (b := io X g₀) 1 (∏ i ∈ Finset.range (r + 1), u i)
    (fun v hv => by simpa using hv 0) fun v hv i => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    by_cases hi : i < r + 1
    · rw [h2, ← Finset.prod_erase_mul _ _ (Finset.mem_range.2 hi), Units.val_mul, mul_smul, h3]
      refine h1 _ (by rw [Units.coe_prod]; exact prod_mem fun j _ => hu j) _ (hu' i _ ((iterate_semilinear_mem_columnLattice_iff H _ _).2 ?_))
      rwa [pl_iterate_gcd_mul H]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi)
      rw [iterate_add_apply, hr, ← D.ue, ← smul_eq_unitsToGeneralLinear_mulVec hσ]
      exact h1 _ W.em _ (ih j (by omega))
  obtain ⟨a, ha⟩ := exists_eq_columnLattice_of_fg_of_span_eq_top H.H.ok.2.2.1 N hN.1 hN.2
  refine ⟨a, ha ▸ fun v hv i => hv (i + 1), fun y => ⟨fun hy => ha ▸ fun v hv i => (h2 y i v).symm ▸ h1 y hy _ (hv i), fun h => ?_⟩⟩
  by_cases h0 : y = 0
  · simp [h0]
  exact mem_of_smul_columnLattice_stable hσ H D W (y := .mk0 y h0) h
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
