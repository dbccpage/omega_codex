import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.ShearsAndPermutations
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.DividedPowerSeries
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.DigitMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FiniteType
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.GenericFixedRing

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw JetModuleSystems.Vl MvPolynomial MumfordTateTateForms.AW
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
abbrev MonomialBlockAuxType (g : ℕ) := MvPolynomial (Fin (g + g)) ℤ
theorem map_pairing_intCast_mul {σ ι S : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [CommRing S] (n : (σ →₀ ℕ) → S) (H : Matrix ι ι ℤ) (T : Matrix ι ι (MvPolynomial σ ℤ)) :
    (H.map (Int.cast : ℤ → MvPolynomial σ ℤ) * T).map (pr n) = H.map (Int.cast : ℤ → S) * T.map (pr n) ∧
      (T * H.map (Int.cast : ℤ → MvPolynomial σ ℤ)).map (pr n) = T.map (pr n) * H.map (Int.cast : ℤ → S) := by
  constructor <;> ext <;> simp only [Matrix.mul_apply, map_apply, map_sum]
  · simp only [← zsmul_eq_mul, map_zsmul]
  · simp only [← zsmul_eq_mul', map_zsmul]
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
namespace Cx
variable {c : Cx A Φ K l k δ Ax} {j : ℕ} {v : Win c.F} {m m' : SignedMove} {B B' : Mx g ℤ} {R : Type} [CommRing R]
variable (v j m B) in
def TT (L : Mx g ℤ) : Matrix ((P v).ι j) ((P v).ι j) (MonomialBlockAuxType g) := tq v j (m.sh B (L.map (↑) *ᵥ MvPolynomial.X))
theorem TT_map (L : Mx g ℤ) (f : MonomialBlockAuxType g →+* R) : (TT j v m B L).map f = tq v j (m.sh B (L.map (↑) *ᵥ fun i => f (.X i))) := by
  rw [TT, affineActionMatrix_map, sh_map]; congr 2; ext i; simp [mulVec, dotProduct]
theorem TT_one (o : m.IsAdmissibleMove δ) (i : m.LettersInRange δ (c.J j)) (L : Mx g ℤ) : OneP (TT j v m B L) := ⟨by
  rw [TT_map]; simp only [constantCoeff_X]; rw [← Pi.zero_def, mulVec_zero, sh_zero, affineActionMatrix_one], by
  rw [TT_map, TT_map, ← affineActionMatrix_mul, ← sh_add o i, ← mulVec_add]
  exact (TT_map L Vl.sh.toRingHom).trans (by congr 3; ext1 a; simp [Vl.sh, add_comm])⟩
theorem TT_comm (i : m.LettersInRange δ (c.J j)) (i' : m'.LettersInRange δ (c.J j)) (h : ∀ x ∈ m ++ m', ∀ x' ∈ m ++ m', x.2.2 ≠ x'.2.1) (L L' : Mx g ℤ) (n n' : _ → R) :
    Commute ((TT j v m B L).map (pr n)) ((TT j v m' B' L').map (pr n')) := by
  rw [Commute, SemiconjBy, (map_pairing_mul _ _ _ _).1, (map_pairing_mul _ _ n n').2, TT_map, TT_map, ← affineActionMatrix_mul, ← affineActionMatrix_mul, (sh_comm i i' h).eq]
theorem linearMove_entry_mem_filtration {d : ℕ → AddSubgroup R} (F : MumfordTateTateForms.AW.Fil d) {h : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) R} (a : ∀ y y', h y y' ∈ d 1) (y z) :
    tq v j (.lin h) y z ∈ d (c.wt (Rc.pw v 1) j) := by
  have G := isFiltration_coeffFiltrationSubgroup (c.LevelEntryIndex j × Fin (2 * k)) F
  rw [tq, Rc.affM, matP, aff, aeval_monomial, map_one, one_mul]
  refine F.1 ((one_mul _).trans_le ((weight_monomialIndex_le z).trans_eq (by simp [Rc.wt]))) (G.mono _ (MumfordTateTateForms.AW.wt _ _) 1 (fun u => G.1 (Nat.mul_pos one_pos (pow_pos (v j).p.2.pos _))
    (add_mem (sum_mem fun u' _ => G.2.2 1 0 _ (monomial_mem_coeffFiltrationSubgroup ?_ 0) _ (monomial_mem_coeffFiltrationSubgroup F.2.1 _)) (monomial_mem_coeffFiltrationSubgroup (zero_mem _) 0))) _ _)
  exact F.2.2 1 0 _ (a _ _) _ (by rw [one_apply]; split_ifs; exacts [F.2.1, zero_mem _])
theorem seminorm_linearMove_entry_le (N : RingSeminorm R) (o : N 1 ≤ 1) {h : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) R} {H : ℝ} (p : 1 ≤ H) (a : ∀ y y', N (h y y') ≤ H) (y z) :
    N (tq v j (.lin h) y z) ≤ ((card (c.LevelEntryIndex j) + 1) * H) ^ c.wt (Rc.pw v 1) j := by
  have q : 1 ≤ (card (c.LevelEntryIndex j) + 1) * H := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) p
  rw [tq, Rc.affM, matP, aff, aeval_monomial, map_one, one_mul]
  refine le_trans ?_ ((sn_mono (coeffL1Seminorm _ N) ((coeffL1Seminorm_one N).trans_le o) (fun x : c.LevelEntryIndex j × Fin (2 * k) => ∑ e, C (big (.lin h : c.LevelAffineMap j R) x.1 e) * .X (e, x.2) + C 0)
    (MumfordTateTateForms.AW.wt (v j).p.1 _) _ (fun u => le_trans ?_ (le_self_pow₀ q (pow_pos (v j).p.2.pos _).ne')) z.mo).trans
      (pow_le_pow_right₀ q ((weight_monomialIndex_le z).trans_eq (by simp [Rc.wt]))))
  · exact le_of_le_of_eq (Finset.single_le_sum (fun _ _ => apply_nonneg N _) (Finset.mem_insert_self _ _)) (n1_eq N _ (Finset.subset_insert y.mo _)).symm
  · rw [map_zero, add_zero]
    refine (coeffNorm_sum_le₂ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (H * 1 * 1) fun e _ => coeffNorm_mul_le₂ _ ((coeffL1Seminorm_C N _).trans_le (coeffNorm_mul_le₂ N (a _ _) ?_))
      ((coeffL1Seminorm_X N _).trans_le o)).trans (by simp; linarith))
    rw [one_apply]; split_ifs; exacts [o, (map_zero N).trans_le zero_le_one]
theorem totalDegree_movePolynomial_le_weight (L : Mx g ℤ) (y z) : (TT j v m B L y z).totalDegree ≤ c.wt (Rc.pw v 1) j := by
  have F := isFiltration_weightedDegreeSubgroup (R := ℤ) (1 : Fin (g + g) → ℕ)
  rw [← weightedTotalDegree_one, ← mem_weightedDegreeSubgroup]
  refine linearMove_entry_mem_filtration F (fun y y' => add_mem ?_ ?_) y z
  · rw [one_apply]; split_ifs; exacts [F.1 zero_le_one F.2.1, zero_mem _]
  · rw [nil_sum, Matrix.sum_apply]
    exact sum_mem fun i _ => F.2.2 1 0 _ (sum_mem fun a _ => F.2.2 0 1 _ (C_mem_weightedDegreeSubgroup _ _) _ (X_mem_weightedDegreeSubgroup _ _)) _ (C_mem_weightedDegreeSubgroup _ _)
end Cx
theorem nil_nrm {R : Type} [CommRing R] (N : RingSeminorm R) {B : Mx g ℤ} {μ : Fin (g + g) → R} {m : SignedMove} (δ) : ∃ H : ℝ, ∀ J [NeZero J] (y y' : LtJ g δ J), N (m.nil B μ y y') ≤ H := by
  induction m with
  | nil => exact ⟨0, fun _ _ _ _ => (map_zero N).le⟩
  | cons x m h =>
    obtain ⟨H, h⟩ := h
    obtain ⟨H', h'⟩ := (Set.finite_range fun r : LetterRow g δ × LetterRow g δ => N (x.1 • (fill μ r.1 r.2 + fill (μ ᵥ* B.map (↑)) r.2 r.1))).bddAbove
    refine ⟨H' + H, fun J _ y y' => ?_⟩
    rw [nil_cons, Matrix.add_apply]
    refine (map_add_le_add N _ _).trans (add_le_add (le_trans ?_ (h' ⟨(y.1, y'.1), rfl⟩)) (h J y y'))
    rw [Matrix.smul_apply, arr]; split_ifs
    exacts [le_rfl, by simp]
namespace Cx
variable {c : Cx A Φ K l k δ Ax} {j : ℕ} {v : Win c.F} {m m' : SignedMove} {B B' : Mx g ℤ} {R : Type} [CommRing R]
theorem l1_eq {σ : Type} (p : MvPolynomial σ ℤ) : ((l1 p : ℤ) : ℝ) = coeffL1Seminorm σ (normRingSeminorm ℤ) p :=
  (Int.cast_sum _ _).trans (Finset.sum_congr rfl fun _ _ => Int.cast_abs)
theorem nz_eq (a : ℤ) : normRingSeminorm ℤ a = ‖a‖ := rfl
theorem eventually_card_entries_mul_le_two_pow (H : ℕ) : ∀ᶠ j in c.UU, ((card (c.LevelEntryIndex j) : ℝ) + 1) * (1 + H) ≤ 2 ^ c.τ j := by
  obtain ⟨r, e⟩ : ∃ r, ∀ j, card (c.LevelEntryIndex j) = r * c.J j ^ 2 := ⟨card (LetterRow g δ), fun j => by
    rw [card_prod, card_prod (LetterRow g δ), card_prod Unit, card_unit, Fintype.card_fin, one_mul, mul_assoc, sq]⟩
  refine (c.J_τ' 2 ((r + 1) * (1 + H))).mono fun j a => ?_
  have : (r * c.J j ^ 2 + 1) * (1 + H) ≤ 2 ^ c.τ j := le_trans (by
    rw [mul_right_comm (_ + 1)]; exact Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le (c.J j ^ 2)])) (a.trans Nat.lt_two_pow_self.le)
  rw [e]; exact_mod_cast this
theorem seminorm_shearMove_entry_le (v : Win c.F) (m : SignedMove) (B : Mx g ℤ) (N : RingSeminorm R) (o : N 1 ≤ 1) (μ : Fin (g + g) → R) :
    ∀ᶠ j in c.UU, ∀ y z, N (tq v j (m.sh B μ) y z) ≤ (2 ^ c.τ j) ^ c.wt (Rc.pw v 1) j := by
  obtain ⟨H, h⟩ := nil_nrm N (B := B) (μ := μ) (m := m) δ
  refine (eventually_card_entries_mul_le_two_pow (c := c) ⌈H⌉₊).mono fun j b y z => (seminorm_linearMove_entry_le (v := v) N o (h := 1 + m.nil B μ) (H := 1 + (⌈H⌉₊ : ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg _)) (fun y y' => ?_) y z).trans
    (pow_le_pow_left₀ (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_nonneg zero_le_one (Nat.cast_nonneg _))) b _)
  rw [Matrix.add_apply]
  refine (map_add_le_add N _ _).trans (add_le_add ?_ ((h _ y y').trans (Nat.le_ceil H)))
  rw [one_apply]; split_ifs; exacts [o, (map_zero N).trans_le zero_le_one]
theorem l1_le {σ : Type} {p : MvPolynomial σ ℤ} {a b : ℕ} (h : coeffL1Seminorm σ (normRingSeminorm ℤ) p ≤ (2 ^ a) ^ b) : l1 p ≤ 2 ^ (a * b) := by
  rw [← l1_eq, ← pow_mul] at h; exact_mod_cast h
theorem l1Norm_movePolynomial_le_two_pow (v : Win c.F) (m : SignedMove) (B L : Mx g ℤ) : ∀ᶠ j in c.UU, ∀ y z, l1 (TT j v m B L y z) ≤ 2 ^ (c.τ j * c.wt (Rc.pw v 1) j) :=
  (seminorm_shearMove_entry_le v m B (coeffL1Seminorm (Fin (g + g)) (normRingSeminorm ℤ)) ((coeffL1Seminorm_one _).trans_le ((nz_eq 1).trans norm_one).le) (L.map (↑) *ᵥ MvPolynomial.X)).mono fun _ a y z => l1_le (a y z)
variable (c j) in
def blockLevelElement : (c.X j).S := ⟨_, (c.X j).rootOfUnity_mem₃⟩
theorem isPrimitiveRoot_zeta_level : IsPrimitiveRoot (c.blockLevelElement j) (l ^ c.ν j) := let ⟨z, _⟩ := c.Z_finite_nonempty_le.2.1; have p := isPrimitiveRoot_exp_one_div (NeZero.ne (l ^ c.ν j))
  ⟨Subtype.ext (funext fun _ => p.1), fun i h => p.2 i (congrFun (congrArg Subtype.val h) z)⟩
variable (c j m) in
def ScaledIdempotent (ζ : R) : (Fin (g + g) → c.Zn j) → Matrix (c.Fx.ι j) (c.Fx.ι j) R := CharacterBlockMatrix ζ ((-8 : c.Zn j) • Φ.E.map (↑)) fun μ => c.pm R (m.sh Φ.E μ)
theorem scaledIdempotent_map {R' : Type} [CommRing R'] (f : R →+* R') (ζ : R) (x) : (c.ScaledIdempotent j m ζ x).map f = c.ScaledIdempotent j m (f ζ) x := by
  ext; simp [ScaledIdempotent, CharacterBlockMatrix, Matrix.sum_apply, ← permutationMatrix_map f]
theorem moveMonomialMatrix_eq_sum_kronecker (W a) : moveMonomialMatrix v m W a j = ∑ x, c.ScaledIdempotent j m (c.emM j (c.blockLevelElement j)) x ⊗ₖ (TT j v m (StandardIntegerMatrix g) (-StandardIntegerMatrix g)).map (pr (num' (W j) (a j) j x)) := by
  refine Finset.sum_congr rfl fun x _ => congrArg₂ _ (Finset.sum_congr rfl fun μ _ => ?_) ?_
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← map_pow, ← embed_eq_embedHom]; rfl
  · rw [TT, Matrix.map_neg _ Int.cast_neg, neg_mulVec]; exact congrArg _ (funext fun P => (coeffSum_eq_sum_support _ P).symm)
theorem permutationMatrix_shear_add (o : m.IsAdmissibleMove δ) (i : m.LettersInRange δ (c.J j)) (μ μ') : c.pm R (m.sh B (μ + μ') : c.AffineMapsAtLevel j) = c.pm R (m.sh B μ) * c.pm R (m.sh B μ') := by
  rw [add_comm μ, sh_add o i, permutationMatrix_mul_of_isUnit (sh_unit o i) (sh_unit o i)]
theorem M_unit : IsUnit ((-8 : c.Zn j) • Φ.E.map (↑) : Mx g (c.Zn j)) := by
  have : IsUnit (8 : c.Zn j) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 8 _).2 (Nat.Coprime.pow 3 _ c.std.2.1.b_dvd.1.coprime_two_left)
  rw [Algebra.smul_def]
  exact (this.neg.map _).mul (c.E_unit.map (Int.castRingHom _).mapMatrix)
theorem moveBlocks_completeOrthogonalIdempotents [IsDomain R] (o : m.IsAdmissibleMove δ) (i : m.LettersInRange δ (c.J j)) {ζ u : R} (h : IsPrimitiveRoot ζ (l ^ c.ν j)) (e : u * card (Fin (g + g) → c.Zn j) = 1) :
    CompleteOrthogonalIdempotents fun x => u • c.ScaledIdempotent j m ζ x := characterBlocks_completeOrthogonalIdempotents h M_unit (permutationMatrix_shear_add o i) (by rw [sh_zero, pm_one]) e
theorem moveBlock_factors_through_orbits (o : m.IsAdmissibleMove δ) (i : m.LettersInRange δ (c.J j)) : ∃ (T : Type) (_ : Fintype T), card T * card (Fin (g + g) → c.Zn j) = card (c.Fx.ι j) ∧
    ∀ (R : Type) [CommRing R] (ζ : R), ζ ^ l ^ c.ν j = 1 → ∀ x, ∃ (U : Matrix _ T R) (C : Matrix T _ R), c.ScaledIdempotent j m ζ x = U * C := by
  obtain ⟨T, f, a, b⟩ := free_fac (A := Fin (g + g) → c.Zn j) (c.eF j) (MonoidHom.mk' (fun μ => PeriodBoundGradedLattices.unitOrOne₂ (m.sh Φ.E μ.toAdd)) fun _ _ => Units.ext (by
    simp only [Units.val_mul, coe_toUnit_of_isUnit (sh_unit o i), toAdd_mul, ← sh_add o i])) ((injective_iff_map_eq_one _).2 fun μ e =>
      sh_inj o i c.E_unit ((coe_toUnit_of_isUnit (sh_unit o i)).symm.trans (congrArg Units.val e)))
  exact ⟨T, f, a, fun R _ ζ h x => b R _ _ (characterBlock_mul h (permutationMatrix_shear_add o i) x)⟩
theorem hat_comm (i : m.LettersInRange δ (c.J j)) (i' : m'.LettersInRange δ (c.J j)) (h : ∀ x ∈ m ++ m', ∀ x' ∈ m ++ m', x.2.2 ≠ x'.2.1) (o : m.IsAdmissibleMove δ) (W a W' a') :
    Commute (moveMonomialMatrix v m W a j) (moveMonomialMatrix v m' W' a' j) := by
  rw [moveMonomialMatrix_eq_sum_kronecker, moveMonomialMatrix_eq_sum_kronecker]
  refine .sum_left _ _ _ fun x _ => .sum_right _ _ _ fun x' _ => ?_
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, (TT_comm i i' h _ _ _ _).eq]
  exact congrArg (· ⊗ₖ _) (Commute.sum_left _ _ _ fun μ _ => .sum_right _ _ _ fun μ' _ =>
    .smul_left (.smul_right (show Commute (c.pm (c.cov.S j) (m.sh Φ.E μ)) (c.pm (c.cov.S j) (m'.sh Φ.E μ')) from
      permutationMatrix_conj (R := c.cov.S j) (a := m'.sh Φ.E μ') (a' := m'.sh Φ.E μ') (h := m.sh Φ.E μ) (sh_unit o i) (sh_comm i i' h).symm.eq) _) _)
theorem affine_map_intCast_lin (H : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ) : Aff.map (Int.castRingHom R) (.lin H : c.LevelAffineMap j ℤ) = .lin (H.map (↑)) := Aff.ext rfl (Matrix.map_zero _ Int.cast_zero)
theorem both_map {R' : Type} [CommRing R'] (f : R →+* R') (h : c.IntegralMapPair) : (both v R h j).map f =
    c.pm R' (.lin ((h true j).map (↑))) ⊗ₖ (tq v j (.lin (h false j))).map (Int.cast : ℤ → R') := by
  have : tq v j (.lin ((h false j).map (↑)) : c.LevelAffineMap j R) = (tq v j (.lin (h false j))).map (Int.castRingHom R) := by rw [affineActionMatrix_map, affine_map_intCast_lin]
  rw [both, this, ← permutationMatrix_map f]
  exact Matrix.ext fun y z => (map_mul f _ _).trans (congrArg _ (map_intCast f _))
theorem hat_conj (f : R →+* c.cov.S j) {h : c.IntegralMapPair} (u : IsUnit (h true j)) (e : ∀ (B : Mx g ℤ) μ t, m.nil B μ * h t j = h t j * m'.nil B μ) (W a) :
    (both v R h j).map f * moveMonomialMatrix v m W a j = moveMonomialMatrix v m' W a j * (both v R h j).map f := by
  have s : ∀ (S C : Type) [CommRing S] (B : Mx g ℤ) μ t, (m.sh B μ * .lin ((h t j).map (↑)) : Aff _ C S) = .lin ((h t j).map (↑)) * m'.sh B μ := fun S C _ B μ t => by
    rw [SignedMove.sh, SignedMove.sh, ← map_mul, ← map_mul, add_mul, mul_add, nil_conj (e B · t), one_mul, mul_one]
  rw [both_map, moveMonomialMatrix_eq_sum_kronecker, moveMonomialMatrix_eq_sum_kronecker, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => (mul_kronecker_mul _ _ _ _).symm.trans ((congrArg₂ (kroneckerMap _) ?_ ?_).trans (mul_kronecker_mul _ _ _ _))
  · rw [ScaledIdempotent, ScaledIdempotent, CharacterBlockMatrix, CharacterBlockMatrix, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg _ (permutationMatrix_conj (h := .lin ((h true j).map (↑))) ((u.map (Int.castRingHom _).mapMatrix).map Aff.lin) (s _ _ Φ.E μ true))
  · have : (tq v j (.lin (h false j))).map (Int.cast : ℤ → MonomialBlockAuxType g) = tq v j (.lin ((h false j).map (↑)) : c.LevelAffineMap j (MonomialBlockAuxType g)) :=
      (affineActionMatrix_map (Int.castRingHom (MonomialBlockAuxType g)) (.lin (h false j))).trans (congrArg (tq v j) (Aff.ext rfl (Matrix.map_zero _ Int.cast_zero)))
    rw [← (map_pairing_intCast_mul _ _ _).1, ← (map_pairing_intCast_mul _ _ _).2, this, TT, TT, ← affineActionMatrix_mul, ← affineActionMatrix_mul, s]
end Cx

end TranscendenceDegreeOne.E
