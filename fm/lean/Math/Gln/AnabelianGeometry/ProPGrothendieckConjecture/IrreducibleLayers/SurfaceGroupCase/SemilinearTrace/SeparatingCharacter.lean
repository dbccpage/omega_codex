import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.JordanDecomposition

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck Matrix Polynomial ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc IsNaturalTensorDerivation)
open scoped Kronecker
section
variable {K n m : Type} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
theorem exists_character_mod_int_ne_one [CharZero K] (z : K) (hz : ∀ k : ℤ, z ≠ k) : ∃ h : K → Kˣ, (∀ a b, h (a + b) = h a * h b) ∧ h 0 = 1 ∧ h 1 = 1 ∧ h z ≠ 1 := by
  let a : K ⧸ AddSubgroup.zmultiples (1 : K) := z
  have a0 : a ≠ 0 := fun e => by
    obtain ⟨k, e⟩ := (QuotientAddGroup.eq_zero_iff _).1 e
    exact hz k (by simpa using e.symm)
  obtain ⟨c, c1, c2⟩ : ∃ c : Kˣ, c ≠ 1 ∧ c ^ addOrderOf a = 1 := by
    rcases eq_or_ne (addOrderOf a) 0 with e | e
    · exact ⟨Units.mk0 2 two_ne_zero, fun t => by simpa using congrArg Units.val t, by rw [e, pow_zero]⟩
    have : NeZero (addOrderOf a) := ⟨e⟩
    obtain ⟨ζ, t⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (addOrderOf a)
    have := mt AddMonoid.addOrderOf_eq_one_iff.1 a0
    exact ⟨(t.isUnit e).unit, fun s => t.ne_one (by omega) (congrArg Units.val s), Units.ext (by simpa using t.pow_eq_one)⟩
  let _ : DivisibleBy (Additive Kˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {k} e x => by
    obtain ⟨y, t⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : K) (Nat.pos_of_ne_zero e)
    exact ⟨.ofMul (Units.mk0 y fun s => x.toMul.ne_zero (by rw [← t, s, zero_pow e])), Additive.toMul.injective (Units.ext (by simpa using t))⟩
  let _ : DivisibleBy (Additive Kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let f := LinearMap.toSpanSingleton ℤ _ a
  obtain ⟨h, e⟩ := (Module.Baer.of_divisible (Additive Kˣ)).extension_property (f.ker.liftQ f le_rfl) (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    (f.ker.liftQ (LinearMap.toSpanSingleton ℤ _ (Additive.ofMul c)) fun k s => by
      obtain ⟨j, rfl⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.2 (show k • a = 0 from s)
      change c ^ (_ * j : ℤ) = 1
      rw [_root_.zpow_mul, zpow_natCast, c2, _root_.one_zpow])
  refine ⟨fun x => (h x).toMul, fun x y => by simp, by simp, ?_, fun s => c1 ?_⟩
  · beta_reduce; rw [(QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _)]; simp
  · have : h ((1 : ℤ) • a) = (1 : ℤ) • Additive.ofMul c := LinearMap.congr_fun e (Submodule.Quotient.mk 1)
    rw [one_smul, one_smul] at this
    exact (congrArg Additive.toMul this).symm.trans s
theorem generalizedEigenvector_add_induction (T : Matrix n n K) (P : (n → K) → Prop) (h : ∀ z v, SurfaceGroupOuterActions.C.IsGeneralizedEigenvector T z v → P v) (a : ∀ v w, P v → P w → P (v + w)) (v) : P v := by
  have : v ∈ ⨆ z, Module.End.maxGenEigenspace (toLin' T) z := by rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  exact Submodule.iSup_induction _ (motive := P) this (fun z v g => h z v (generalizedEigenvector_iff_mem_maxGenEigenspace.2 g)) (h 0 0 ⟨0, mulVec_zero _⟩) a
theorem Fc_kronecker_sum_eq_kronecker {h : K → K} (e : ∀ a b, h (a + b) = h a * h b) {T S : Matrix n n K} {T' S' : Matrix m m K} {R} (a : IsFunctionalCalculus h T S) (b : IsFunctionalCalculus h T' S') (c : IsFunctionalCalculus h (T ⊗ₖ 1 + 1 ⊗ₖ T') R) : R = S ⊗ₖ S' := by
  let t (v : n → K) (w : m → K) (x : n × m) := v x.1 * w x.2
  have k (A : Matrix n n K) (B : Matrix m m K) v w : (A ⊗ₖ B) *ᵥ t v w = t (A *ᵥ v) (B *ᵥ w) := by
    ext x; simp only [t, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, kroneckerMap, of_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have q (A : Matrix n n K) (B : Matrix m m K) (j : ℕ) : (A ⊗ₖ B) ^ j = (A ^ j) ⊗ₖ (B ^ j) := by
    induction j with
    | zero => simp
    | succ j i => simp only [pow_succ, i, mul_kronecker_mul]
  have g v w : R *ᵥ t v w = (S ⊗ₖ S') *ᵥ t v w := by
    refine generalizedEigenvector_add_induction T (fun v => R *ᵥ t v w = (S ⊗ₖ S') *ᵥ t v w) (fun z v g => ?_) (fun v v' x y => by
      rw [show t (v + v') w = t v w + t v' w from funext fun _ => add_mul _ _ _, mulVec_add, mulVec_add, x, y]) v
    refine generalizedEigenvector_add_induction T' (fun w => R *ᵥ t v w = (S ⊗ₖ S') *ᵥ t v w) (fun z' w g' => ?_) (fun w w' x y => by
      rw [show t v (w + w') = t v w + t v w' from funext fun _ => mul_add _ _ _, mulVec_add, mulVec_add, x, y]) w
    rw [k, a z v g, b z' w g', c (z + z'), e]
    · ext x; simp only [t, Pi.smul_apply, smul_eq_mul]; ring
    obtain ⟨i, g⟩ := g
    obtain ⟨j, g'⟩ := g'
    simp only [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, SurfaceGroupOuterActions.C.IsGeneralizedEigenvector] at g g' ⊢
    let I : Ideal (Matrix (n × m) (n × m) K) := ⟨⟨⟨{M | M *ᵥ t v w = 0}, fun x y => (add_mulVec _ _ _).trans (by rw [x, y, add_zero])⟩, zero_mulVec _⟩,
      fun M N x => (mulVec_mulVec _ _ _).symm.trans (by rw [x, mulVec_zero])⟩
    refine ⟨i + j - 1, Eq.trans ?_ (I.add_pow_add_pred_mem_of_pow_mem_of_commute (a := (T - z • 1) ⊗ₖ 1) (b := 1 ⊗ₖ (T' - z' • 1)) (m := i) (n := j) ?_ ?_
      (by simp [Commute, SemiconjBy, ← mul_kronecker_mul]))⟩
    · congr 2
      simp only [sub_eq_add_neg, ← neg_smul, add_kronecker, kronecker_add, smul_kronecker, kronecker_smul, one_kronecker_one]
      module
    · change _ *ᵥ _ = 0
      rw [q, k, g]; ext; simp [t]
    · change _ *ᵥ _ = 0
      rw [q, k, g']; ext; simp [t]
  ext x ⟨i, j⟩
  have := congrFun (g (Pi.single i 1) (Pi.single j 1)) x
  rwa [show t (Pi.single i 1) (Pi.single j 1) = Pi.single (i, j) 1 by ext ⟨a, b⟩; simp [t, Pi.single_apply, ite_and]; grind, mulVec_single_one, mulVec_single_one] at this
end
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {G : Subgroup X.E} {ι : Type} [Fintype ι] [DecidableEq ι] {Θ : Fam p X.E}
theorem commute_baseChange_aeval_operator (r : IsRigidFamily G Θ) {ρ : X.E →* Matrix ι ι ℚ_[p]} (h : SurfaceGroupOuterActions.IsOuterRepresentation ρ) (g : ℂ_[p][X])
    (b : ∀ T θ : Matrix ι ι ℂ_[p], T.charpoly = (Θ ι ρ).charpoly → T * θ = θ * T + θ → Commute (aeval T g) θ) {e} (m : e ∈ G) : Commute (bc (ρ e)) (aeval (Θ ι ρ) g) := by
  have v i j (T : Matrix ι ι ℂ_[p]) : MvPolynomial.eval (fun x => T x.1 x.2) (aeval (mvPolynomialX ι ι ℂ_[p]) g i j) = aeval T g i j := by
    have := aeval_algHom_apply (MvPolynomial.aeval (R := ℂ_[p]) fun x : ι × ι => T x.1 x.2).mapMatrix (mvPolynomialX ι ι ℂ_[p]) g
    rw [mvPolynomialX_mapMatrix_aeval] at this
    rw [this]
    simp
  have : aeval (bc (ρ e) * Θ ι ρ * bc (ρ e⁻¹)) g = aeval (Θ ι ρ) g := Matrix.ext fun i j => by
    rw [← v, ← v]
    refine r ι ρ _ h (fun T θ c _ s => ?_) e m
    obtain ⟨u, w, z⟩ := exists_conj_add_of_commutator_eq_self s
    rw [v, v, ← (Units.mul_inv_eq_iff_eq_mul u).2 (mul_aeval_eq_aeval_mul_of_semiconj w.symm g), ← (z _ (b T θ c s)).eq, Units.mul_inv_cancel_right]
  exact (mul_aeval_eq_aeval_mul_of_semiconj (by rw [mul_assoc _ _ (bc (ρ e)), bc_inv_mul_bc, mul_one]) g).trans (congrArg (· * _) this)
theorem operator_trivial_rep_eq_zero {w} (nt : IsNaturalTensorDerivation X.χ w Θ) : Θ ι 1 = 0 := by
  have c {κ : Type} [Fintype κ] [DecidableEq κ] : Continuous (1 : X.E →* Matrix κ κ ℚ_[p]) := continuous_const
  have a := (nt.2 Unit (Unit × Unit) 1 1 c c).1 (of fun _ _ => 1) (by simp)
  rw [(nt.2 Unit Unit 1 1 c c).2 1 (by simp)] at a
  have b : Θ Unit 1 = 0 := by ext ⟨⟩ ⟨⟩; simpa [mul_apply, Fintype.sum_prod_type] using congrFun (congrFun a ((), ())) ()
  ext i j
  have d := (nt.2 ι Unit 1 1 c c).1 (single () i 1) (by simp)
  simpa [b, mul_apply, single, apply_ite (algebraMap ℚ_[p] ℂ_[p])] using congrFun (congrFun d ()) j
theorem rigidityOfNilpotentPart_holds : RigidityOfNilpotentPart := fun p _ X G _ _ _ Θ nt r => by
  refine ⟨fun ν h ι _ _ ρ a e m => ?_, fun z hz => ?_⟩
  · obtain ⟨f, -, w⟩ := exists_polynomial_isFunctionalCalculus id (Θ ι ρ).charpoly_monic.ne_zero
    have := commute_baseChange_aeval_operator r a (Polynomial.X - f) (fun T θ c s => matrix_ext_of_generalizedEigenvectors T fun z v g => ?_) m
    · rwa [map_sub, aeval_X, show aeval (Θ ι ρ) f = Θ ι ρ - ν ι ρ by simpa using (w _ _ (aeval_self_charpoly _)).nat (IsJordanNilpotentPart.fc (h ι ρ)) (A := 1) (by simp), sub_sub_cancel] at this
    have u := w _ T (c ▸ aeval_self_charpoly T)
    rw [map_sub, aeval_X, sub_mul, mul_sub, s, sub_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec _ (aeval T f), u _ _ (g.shift s), ← mulVec_mulVec _ _ (aeval T f), u _ _ g, mulVec_smul]
    simp [add_smul]
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_character_mod_int_ne_one z hz
  choose f _ w using fun (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : X.E →* Matrix ι ι ℚ_[p]) => exists_polynomial_isFunctionalCalculus (fun y => (h y : ℂ_[p])) (Θ ι ρ).charpoly_monic.ne_zero
  have u (ι : Type) [Fintype ι] [DecidableEq ι] ρ := w ι ρ _ _ (aeval_self_charpoly _)
  have o (ι : Type) [Fintype ι] [DecidableEq ι] ρ (y : ℂ_[p]) v (e : Θ ι ρ *ᵥ v = y • v) := u ι ρ y v ⟨1, by simp [sub_mulVec, e, Algebra.algebraMap_eq_smul_one, smul_mulVec]⟩
  refine ⟨fun ι _ _ ρ => aeval (Θ ι ρ) (f ι ρ), h z, fun e => h4 (Units.ext e), fun ι _ _ ρ a e m => commute_baseChange_aeval_operator r a _ (fun T θ c s => matrix_ext_of_generalizedEigenvectors T fun y v g => ?_) m,
    fun ι κ _ _ _ _ ρ ρ' c c' => ⟨?_, ?_, o ι ρ z, fun A e => (u ι ρ).nat (u κ ρ') ((nt.2 ι κ ρ ρ' c c').1 A e), fun s e =>
      Fc_kronecker_sum_eq_kronecker (fun a b => by rw [h1, Units.val_mul]) (u ι ρ) (u κ ρ') (by rw [← (nt.2 ι κ ρ ρ' c c').2 s e]; exact u _ s)⟩⟩
  · have t := w ι ρ _ T (c ▸ aeval_self_charpoly T)
    rw [← mulVec_mulVec, ← mulVec_mulVec, t _ _ (g.shift s), t _ _ g, mulVec_smul]
    simp only [h1, h3, mul_one]
  · obtain ⟨g, -, t⟩ := exists_polynomial_isFunctionalCalculus (fun y => (h y : ℂ_[p])⁻¹) (Θ ι ρ).charpoly_monic.ne_zero
    refine IsUnit.of_mul_eq_one (aeval (Θ ι ρ) g) (matrix_ext_of_generalizedEigenvectors (Θ ι ρ) fun y v a => ?_)
    rw [← mulVec_mulVec, t _ _ (aeval_self_charpoly _) y v a, mulVec_smul, u ι ρ y v a, inv_smul_smul₀ (h y).ne_zero, one_mulVec]
  · rintro rfl
    exact matrix_ext_of_generalizedEigenvectors 0 fun _ v _ => (o ι 1 0 v (by simp [operator_trivial_rep_eq_zero nt])).trans (by simp [h2])
end ProPGrothendieck.IR
