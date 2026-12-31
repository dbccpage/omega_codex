import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatRepresentations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnramifiedGradedModules
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.PeriodMatrixCongruences
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FrobeniusDegreeKernel
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnitClasses
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TotallyRealModularity.FontaineLaffaille
noncomputable section
namespace DerivedPatching.FlatRankTwoStatements
variable (p : ℕ) [Fact p.Prime]
def PrimeFieldDataUniformInDegree : Prop := ∀ (f N : ℕ) [NeZero f] (k : Type) [Field k] [Finite k] [Algebra ℤ_[p] k] (d : PadicHodge.Γ p → ZMod f)
  (ε : ZMod f → AinfWithCoefficients p k) (gr γ : Fin N → ZMod f) (X : GL (Fin N) k) μ W Y, 11 ≤ p → IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y →
  (∀ g i j, (W g).val i j ^ p = (W g).val i j) → N = 2 * f → ∑ i, μ i = f →
  ∃ e : Fin N ≃ ZMod f × Fin 2, (∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val) ∧
    ((∀ a, X.val (e.symm (a + 1, 0)) (e.symm (a, 0)) ≠ 0) ∨ ∀ a, X.val (e.symm (a + 1, 0)) (e.symm (a, 0)) = 0)
def OrdinaryCaseUnitClass : Prop := ∀ (f N : ℕ) [NeZero f] (k : Type) [Field k] [Finite k] [Algebra ℤ_[p] k] [Algebra (ZMod p) k]
  (d : PadicHodge.Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p k) (gr γ : Fin N → ZMod f) (X : GL (Fin N) k) μ W Y
  (e : Fin N ≃ ZMod f × Fin 2) (b : Fin 2 → Fin N) (σ : PadicHodge.Γ p → GL (Fin 2) k), 11 ≤ p → Function.Surjective d →
  (∀ g, Deg g 0 0 → d g = 0) → IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y → (∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val) → Enu gr b →
  Blk d b W σ → (∀ a, X.val (e.symm (a + 1, 0)) (e.symm (a, 0)) ≠ 0) →
  ∃ c : GL (Fin 2) k, (∀ g, d g = 0 → (c * σ g * c⁻¹).val 1 0 = 0) ∧
    (∀ g, Deg g 0 0 → (c * σ g * c⁻¹).val 0 0 = 1 ∧ cy p k g * (c * σ g * c⁻¹).val 1 1 = 1) ∧
    IsUnitKummerClassOver p fun g => (c * σ g * c⁻¹).val 0 1 / (c * σ g * c⁻¹).val 1 1
def SupersingularLevelTwo : Prop := ∀ (f N : ℕ) [NeZero f] (k : Type) [Field k] [Finite k] [Algebra ℤ_[p] k]
  (d : PadicHodge.Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p k) (gr γ : Fin N → ZMod f) (X : GL (Fin N) k) μ W Y
  (e : Fin N ≃ ZMod f × Fin 2) (b : Fin 2 → Fin N) (σ : PadicHodge.Γ p → GL (Fin 2) k), 11 ≤ p → Function.Surjective d →
  (∀ g, Deg g 0 0 → d g = 0) → IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y → (∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val) → Enu gr b →
  Blk d b W σ → (∀ a, X.val (e.symm (a + 1, 0)) (e.symm (a, 0)) = 0) → L2 p σ
end DerivedPatching.FlatRankTwoStatements
end
end
section
open Matrix PadicHodge PadicHodge.Z PadicHodge.O TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TameTaylorWilesSystems.Fr TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.s
noncomputable section
namespace DerivedPatching.FlatRankTwoDiagonal
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

def dg {S : Type} (μ : Fin N → ℕ) (x y : S) (j : Fin N) : S := if μ j = 0 then x else y

theorem prod_diagonal_entries_eq_pow {S : Type} [CommMonoid S] {f : ℕ} [NeZero f] (e : Fin N ≃ ZMod f × Fin 2) {μ : Fin N → ℕ}
    (he : ∀ i, μ i = (e i).2.val) (x y : S) : ∏ j, dg μ x y j = (x * y) ^ f := by
  rw [Fintype.prod_equiv e _ (fun z => if z.2.val = 0 then x else y) (fun j => by simp [dg, he]),
    Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, ZMod.card]

theorem sum_mul_diagonal_entries_eq_add {S : Type} [CommRing S] {f : ℕ} [NeZero f] (e : Fin N ≃ ZMod f × Fin 2) {μ : Fin N → ℕ}
    {γ : Fin N → ZMod f} (he : ∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val) (c : ZMod f → S) (hc : ∑ a, c a = 1)
    (x y : S) : ∑ j, c (γ j) * dg μ x y j = x + y := by
  rw [Fintype.sum_equiv e _ (fun z => c z.1 * if z.2.val = 0 then x else y)
    (fun j => by simp [dg, (he j).1, (he j).2]), Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, ← mul_add, ← Finset.sum_mul, hc]

theorem mem_nonZeroDivisors_of_mul_mem {S : Type} [CommRing S] {a b : S} (h : a * b ∈ nonZeroDivisors S) : a ∈ nonZeroDivisors S :=
  mem_nonZeroDivisors_iff_right.2 fun x hx =>
    mem_nonZeroDivisors_iff_right.1 h x (by rw [← mul_assoc, hx, zero_mul])

theorem unit_Q {S : Type} [CommRing S] {f : ℕ} [NeZero f] (e : Fin N ≃ ZMod f × Fin 2) {μ : Fin N → ℕ}
    (he : ∀ i, μ i = (e i).2.val) {A : Matrix (Fin N) (Fin N) S} (hA : IsUnit A)
    (h0 : ∀ i j, μ i = 0 → μ j = 0 → A i j = 0) {s u : S} (hs : s ∈ nonZeroDivisors S) (hu : IsUnit u) :
    IsUnit (Matrix.of fun i j => A i j * if μ j = 0 then 1 else if μ i = 0 then u else u * s) := by
  set Q : Matrix (Fin N) (Fin N) S := Matrix.of fun i j => A i j * if μ j = 0 then 1 else if μ i = 0 then u else u * s
  have e1 : Q * diagonal (dg μ s 1) = diagonal (dg μ 1 s) * A * diagonal (dg μ 1 u) := by
    ext i j
    simp only [mul_diagonal, diagonal_mul, Q, Matrix.of_apply, dg]
    by_cases hi : μ i = 0 <;> by_cases hj : μ j = 0 <;> simp [hi, hj, h0 i j] <;> ring
  have e2 := congrArg Matrix.det e1
  simp only [det_mul, det_diagonal, prod_diagonal_entries_eq_pow e he, one_mul, mul_one] at e2
  have e3 : Q.det = A.det * u ^ f := by
    refine sub_eq_zero.1 (mem_nonZeroDivisors_iff_right.1 (pow_mem hs f) _ ?_)
    rw [sub_mul, e2]; ring
  rw [Matrix.isUnit_iff_isUnit_det, e3]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hA).mul (hu.pow f)

omit [Fact p.Prime] in
theorem dd {S : Type} [CommRing S] (μ : Fin N → ℕ) {t v m : S} (tp : t ^ p = t * t ^ (p - 1)) (h2 : t ^ p * v = m) :
    diagonal (dg μ t (t ^ p)) * diagonal (dg μ (t ^ (p - 1) * v) v) = m • (1 : Matrix (Fin N) (Fin N) S) := by
  rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr 1; funext j
  simp only [dg]
  split_ifs
  · rw [← h2, tp]; ring
  · exact h2

variable {k : Type} [Field k] [Finite k] [Algebra ℤ_[p] k]

theorem ex_N {f : ℕ} [NeZero f] {X : GL (Fin N) k} {μ ρ Y} (H : IsFontaineLaffaille (p := p) 1 X μ ρ Y)
    (e : Fin N ≃ ZMod f × Fin 2) (he : ∀ i, μ i = (e i).2.val) (h0 : ∀ i j, μ i = 0 → μ j = 0 → X.val i j = 0)
    {t u v : AinfWithCoefficients p k} (hu : IsUnit u) (ft : fR p k t = t ^ p) (h1 : (t ^ p) ^ p * u = iR p k (qt p) * t)
    (h2 : t ^ p * v = μR p k) :
    ∃ (c : GL (Fin N) k) (M : Matrix (Fin N) (Fin N) (AinfWithCoefficients p k)), IsUnit M ∧
      c.val.map (aR p k) * (M * diagonal (dg μ t (t ^ p))) = Y := by
  have := module_finite_padicInt₂ (p := p) (A := k)
  have hp := (Fact.out : p.Prime)
  have tp : t ^ p = t * t ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp.pos]
  have nt : t ∈ nonZeroDivisors (AinfWithCoefficients p k) := mem_nonZeroDivisors_of_mul_mem (b := t ^ (p - 1) * v) (by
    rw [← mul_assoc, ← tp, h2]; simpa using mu_pow_mem_nonZeroDivisors (p := p) (A := k) 1)
  have hQ := unit_Q e he (a_unit (p := p) X) (fun i j hi hj => by simp [h0 i j hi hj]) (pow_mem nt (p - 1)) hu
  set Q : Matrix (Fin N) (Fin N) (AinfWithCoefficients p k) := Matrix.of fun i j => X.val.map (aR p k) i j *
    if μ j = 0 then 1 else if μ i = 0 then u else u * t ^ (p - 1)
  obtain ⟨M, hN, dN⟩ := ex_Y (p := p) (h := 0) (P := Q) ⟨hQ.unit⁻¹.val, by rw [pow_zero, one_smul, hQ.mul_val_inv]⟩
  have uN : IsUnit M := dN.unit (by simp)
  have eq : Q * (diagonal (dg μ t (t ^ p))).map (fR p k) = diagonal (dg μ t (t ^ p)) * WachFrobeniusMatrix X μ := by
    rw [Matrix.diagonal_map (map_zero _), WachFrobeniusMatrix, ← Matrix.mul_assoc]
    ext i j
    simp only [mul_diagonal, diagonal_mul, Q, Matrix.of_apply, dg, Matrix.map_apply]
    have hj : μ j = 0 ∨ μ j = 1 := by have := H.le j; omega
    have ftp : fR p k (t ^ p) = (t ^ p) ^ p := by rw [map_pow, ft]
    by_cases hi : μ i = 0 <;> rcases hj with hj | hj
    · simp [hi, hj, h0 i j hi hj, ft]
    · simp only [hi, hj, ftp, if_true, one_ne_zero, if_false, pow_one]
      linear_combination aR p k (X.val i j) * h1
    · simp [hi, hj, ft]; ring
    · simp only [hi, hj, ftp, one_ne_zero, if_false, pow_one]
      linear_combination aR p k (X.val i j) * t ^ (p - 1) * h1 - aR p k (X.val i j) * iR p k (qt p) * tp
  obtain ⟨c, hc⟩ := exists_gl_mul_eq_of_frobenius_solutions (h := 1) (Y := M * diagonal (dg μ t (t ^ p))) (Y' := Y) (P := WachFrobeniusMatrix X μ)
    (HasScaledRightInverse.unit_mul ⟨diagonal (dg μ (t ^ (p - 1) * v) v), by rw [pow_one]; exact dd μ tp h2⟩ uN)
    (by rw [Matrix.map_mul, hN, Matrix.mul_assoc, eq, Matrix.mul_assoc]) H.inv H.phi
  exact ⟨c, M, uN, hc⟩
end DerivedPatching.FlatRankTwoDiagonal
end
end
section
open Matrix PadicHodge PadicHodge.Z PadicHodge.O TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TameTaylorWilesSystems.Fr TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.s
noncomputable section
namespace DerivedPatching.FlatRankTwoDiagonal
variable {p : ℕ} [Fact p.Prime] {N f : ℕ} [NeZero f]

omit [Fact p.Prime] [NeZero f] in
theorem blk_inv {B : Type} [CommRing B] {gr : Fin N → ZMod f} {b : Fin 2 → Fin N} (hb : Enu gr b) (A : GL (Fin N) B)
    (s : GL (Fin 2) B) (hA : ∀ i j, gr i ≠ gr j → A.val i j = 0) (hs : s.val = A.val.submatrix b b) :
    s⁻¹.val = A⁻¹.val.submatrix b b := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  ext i j
  have e : (A.val * A⁻¹.val) (b i) (b j) = (1 : Matrix (Fin N) (Fin N) B) (b i) (b j) := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [Matrix.mul_apply, Matrix.one_apply, hb.1.eq_iff] at e
  rw [hs, Matrix.mul_apply, Matrix.one_apply, ← e]
  refine Fintype.sum_of_injective b hb.1 _ _ (fun l hl => ?_) (fun _ => rfl)
  rw [hA (b i) l fun h => hl ((hb.2 l).1 (h.symm.trans ((hb.2 _).2 ⟨i, rfl⟩))), zero_mul]

omit [Fact p.Prime] [NeZero f] in
theorem tr_blk {S : Type} [CommRing S] {gr : Fin N → ZMod f} {b : Fin 2 → Fin N} (hb : Enu gr b)
    (M : Matrix (Fin N) (Fin N) S) :
    (diagonal (fun i => if gr i = 0 then (1 : S) else 0) * M).trace = ∑ l, M (b l) (b l) := by
  refine (Fintype.sum_of_injective b hb.1 _ _ (fun l hl => ?_) (fun l => ?_)).symm
  · have : gr l ≠ 0 := fun h => hl ((hb.2 l).1 h)
    simp [Matrix.diagonal_mul, this]
  · simp [Matrix.diagonal_mul, (hb.2 _).2 ⟨l, rfl⟩]

omit [Fact p.Prime] in
theorem proj {S : Type} [CommRing S] {ε : ZMod f → S} (hε : CompleteOrthogonalIdempotents ε) {gr γ : Fin N → ZMod f}
    {M : Matrix (Fin N) (Fin N) S} (hM : ∀ i j, ε (gr i + γ j) * M i j = M i j) :
    diagonal (fun i => if gr i = 0 then (1 : S) else 0) * M = M * diagonal fun j => ε (γ j) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases hi : gr i = 0
  · have := hM i j
    rw [hi, zero_add] at this
    rw [if_pos hi, one_mul, mul_comm]; exact this.symm
  · rw [if_neg hi, zero_mul, ← hM i j, mul_right_comm,
      hε.ortho (show gr i + γ j ≠ γ j by simpa using hi), zero_mul]

omit [Fact p.Prime] in
theorem tr_main {S : Type} [CommRing S] (U : (Matrix (Fin N) (Fin N) S)ˣ) (P : Matrix (Fin N) (Fin N) S)
    (a c : Fin N → S) (h : P * U.val = U.val * diagonal c) :
    (P * (U.val * diagonal a * U⁻¹.val)).trace = ∑ j, c j * a j := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc U.val, diagonal_mul_diagonal, Matrix.trace_units_conj]
  simp [Matrix.trace]

omit [Fact p.Prime] in
theorem map_diag {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (x : Fin N → S) :
    φ.mapMatrix (diagonal x) = diagonal fun i => φ (x i) := by
  rw [RingHom.mapMatrix_apply, diagonal_map (map_zero _)]

variable {k : Type} [Field k] [Finite k] [Algebra ℤ_[p] k]

theorem key {d : PadicHodge.Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p k} {gr γ : Fin N → ZMod f} {X : GL (Fin N) k} {μ W Y}
    (G : IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y) (h11 : 11 ≤ p) (e : Fin N ≃ ZMod f × Fin 2) (he : ∀ i, μ i = (e i).2.val)
    (h0 : ∀ i j, μ i = 0 → μ j = 0 → X.val i j = 0) {g : PadicHodge.Γ p} (hg : Deg g 0 0) {z uu v ee : PadicHodge.Fl p}
    (hu : IsUnit uu) (h1 : (z ^ p) ^ p * uu = c0 (qt p) * z) (h2 : z ^ p * v = c0 (mu p)) (h3 : σF g z = z * ee) :
    ∃ U : (Matrix (Fin N) (Fin N) (AinfWithCoefficients p k))ˣ,
      (W g)⁻¹.val.map (aR p k) = U.val * diagonal (dg μ (τR k (pi0 p ee)) (τR k (pi0 p ee) ^ p)) * U⁻¹.val ∧
      diagonal (fun i => if gr i = 0 then (1 : AinfWithCoefficients p k) else 0) * U.val = U.val * diagonal fun j => PiR p k (ε (γ j)) := by
  have hp : (p : k) = 0 := FB.p_zero
  have := module_finite_padicInt₂ (p := p) (A := k)
  have H := G.fl
  have h2' : τR k z ^ p * τR k v = μR p k := by rw [μR, iR_eq_tauR_c0_of_char hp, ← h2, map_mul, map_pow]
  obtain ⟨c, M0, uN, hY⟩ := ex_N H e he h0 (hu.map (τR k)) (f_τ z)
    (by rw [iR_eq_tauR_c0_of_char hp, ← map_mul, ← h1, map_mul, map_pow, map_pow]) h2'
  obtain ⟨Wm, hW⟩ := H.gal g
  set t := τR k z with ht
  have tp : t ^ p = t * t ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  set D : Matrix (Fin N) (Fin N) (AinfWithCoefficients p k) := diagonal (dg μ t (t ^ p)) with hD
  set D' : Matrix (Fin N) (Fin N) (AinfWithCoefficients p k) := diagonal (dg μ (t ^ (p - 1) * τR k v) (τR k v)) with hD'
  have DD : D * D' = μR p k • (1 : Matrix (Fin N) (Fin N) _) := dd μ tp h2'
  have DD' : D' * D = μR p k • (1 : Matrix (Fin N) (Fin N) _) := by
    rw [← DD, hD, hD', diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg _ (funext fun _ => mul_comm _ _)
  set E : Matrix (Fin N) (Fin N) (AinfWithCoefficients p k) := diagonal (dg μ (τR k ee) (τR k ee ^ p)) with hE
  have gD : D.map (gR k g) = E * D := by
    have : gR k g t = τR k ee * t := by rw [ht, g_τ, h3, map_mul, mul_comm]
    rw [hD, hE, diagonal_map (map_zero _), diagonal_mul_diagonal]
    congr 1; funext j
    simp only [dg]
    split_ifs <;> simp [this, mul_pow]
  set M := c.val.map (aR p k) * M0 with hM
  have uM : IsUnit M := (a_unit c).mul uN
  have hMY : M * D = Y := by rw [hM, Matrix.mul_assoc]; exact hY
  have ntp : t ^ p ∈ nonZeroDivisors (AinfWithCoefficients p k) := mem_nonZeroDivisors_of_mul_mem (b := τR k v) (by rw [h2']; simpa using mu_pow_mem_nonZeroDivisors (p := p) (A := k) 1)
  have nt : t ∈ nonZeroDivisors (AinfWithCoefficients p k) := mem_nonZeroDivisors_of_mul_mem (b := t ^ (p - 1)) (by rw [← tp]; exact ntp)
  have gM : ∀ i j, ε (gr i + γ j) * M i j = M i j := fun i j => by
    have a := G.y i j
    rw [← hMY, hD, mul_diagonal] at a
    have nD : dg μ t (t ^ p) j ∈ nonZeroDivisors (AinfWithCoefficients p k) := by
      unfold dg; split_ifs
      · exact nt
      · exact ntp
    refine sub_eq_zero.1 (mem_nonZeroDivisors_iff_right.1 nD _ ?_)
    rw [sub_mul, mul_assoc, a, sub_self]
  have key : (W g).val.map (aR p k) * M.map (gR k g) * E = M * (1 + μR p k ^ (p - 2) • (D * Wm * D')) := by
    refine AinfFrobeniusEquations.right_cancel (by simpa using mu_pow_mem_nonZeroDivisors (p := p) (A := k) 1) DD ?_
    rw [← hY, ← Matrix.mul_assoc _ M0, ← hM, Matrix.map_mul] at hW
    erw [gD] at hW
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    refine hW.trans ?_
    rw [Matrix.mul_assoc M, Matrix.mul_assoc M, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_assoc _ D',
      DD', Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
    simp
  have k2 := congrArg (PiR p k).mapMatrix key
  have a1 : ∀ B : Matrix (Fin N) (Fin N) k, (PiR p k).mapMatrix (B.map (aR p k)) = B.map (aR p k) :=
    fun B => Matrix.ext fun i j => pi_apply_coeff_inclusion _
  have a2 : (PiR p k).mapMatrix (M.map (gR k g)) = (PiR p k).mapMatrix M := Matrix.ext fun i j => Pi_g hp hg _
  have a3 : (PiR p k).mapMatrix (μR p k ^ (p - 2) • (D * Wm * D')) = 0 := Matrix.ext fun i j => by
    simp [Pi_mu hp, show p - 2 ≠ 0 by omega]
  rw [map_mul, map_mul, map_mul, map_add, map_one, a1, a2, a3, add_zero, mul_one] at k2
  obtain ⟨U, hU⟩ := uM.map (PiR p k).mapMatrix
  rw [← hU] at k2
  have k3 : (W g)⁻¹.val.map (aR p k) = U.val * (PiR p k).mapMatrix E * U⁻¹.val := by
    rw [Units.eq_mul_inv_iff_mul_eq]
    conv_lhs => rw [← k2]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.inv_mul, matrix_one_map_ringHom, Matrix.one_mul]
  refine ⟨U, ?_, ?_⟩
  · rw [k3, hE, map_diag]
    congr 3; funext j
    simp only [dg]
    split_ifs <;> simp [Pi_τ]
  · have := congrArg (PiR p k).mapMatrix (proj G.per.idem gM)
    rw [map_mul (PiR p k).mapMatrix _ M, map_mul (PiR p k).mapMatrix M, ← hU, map_diag, map_diag] at this
    simpa [apply_ite (PiR p k)] using this
end DerivedPatching.FlatRankTwoDiagonal

namespace DerivedPatching.FlatRankTwoStatements
open DerivedPatching.FlatRankTwoDiagonal
theorem supersingular_level_two (p : ℕ) [Fact p.Prime] : SupersingularLevelTwo p := by
  intro f N _ k _ _ _ d ε gr γ X μ W Y e b σ h11 _ hd G he hb hB hz π hπ g hg
  have hp : (p : k) = 0 := FB.p_zero
  have := module_finite_padicInt₂ (p := p) (A := k)
  obtain ⟨z, u, v, ee, n, hu, h1, h2, h3, h4, h5⟩ := ex_z hπ g
  refine ⟨n, h5, coeffInclusion_injective (p := p) ?_⟩
  have h0 : ∀ i j, μ i = 0 → μ j = 0 → X.val i j = 0 := fun i j hi hj => by
    by_cases c : γ i = γ j + 1
    · have ei : e i = (γ j + 1, 0) := Prod.ext (by rw [← (he i).1, c]) (Fin.ext (by rw [← (he i).2, hi]; rfl))
      have ej : e j = (γ j, 0) := Prod.ext (he j).1.symm (Fin.ext (by rw [← (he j).2, hj]; rfl))
      have := hz (γ j)
      rwa [← ei, ← ej, e.symm_apply_apply, e.symm_apply_apply] at this
    · exact G.x i j c
  obtain ⟨U, k3, hP⟩ := key G h11 e (fun i => (he i).2) h0 hg hu h1 h2 h3
  have hi := blk_inv hb (W g) (σ g) (fun i j h => G.w g i j (by rwa [hd g hg, add_zero])) (hB g (hd g hg))
  have t1 : aR p k ((σ g)⁻¹.val.trace) = (diagonal (fun i => if gr i = 0 then (1 : AinfWithCoefficients p k) else 0) *
      (W g)⁻¹.val.map (aR p k)).trace := by
    rw [tr_blk hb, hi]; simp [Matrix.trace]
  rw [t1, k3, tr_main U _ _ _ hP, sum_mul_diagonal_entries_eq_add e he (fun a => PiR p k (ε a)) (by rw [← map_sum, G.per.idem.complete, map_one]),
    map_natCast, ← map_natCast (iR p k), iR_eq_tauR_c0_of_char hp, map_natCast, ← h4, τ_add, map_pow]
end DerivedPatching.FlatRankTwoStatements
end
end
section
open Matrix PadicHodge TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.g
noncomputable section
namespace DerivedPatching.FlatRankTwoDichotomy
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [Algebra ℤ_[p] k]

theorem algebraMap_padicInt_pow_char (z : ℤ_[p]) : algebraMap ℤ_[p] k z ^ p = algebraMap ℤ_[p] k z := by
  have h0 : (p : k) = 0 := FB.p_zero
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 h0
  have : ExpChar k p := ExpChar.prime Fact.out
  obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range z
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hn
  obtain ⟨t, ht⟩ := hn
  have e : algebraMap ℤ_[p] k z = (n : k) := by
    rw [show z = n + p * t by linear_combination ht]; simp
  have := map_natCast (frobenius k p) n
  rw [frobenius_def] at this
  rw [e, this]

variable (p k) in
def fk : k →ₐ[ℤ_[p]] k :=
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 FB.p_zero
  have : ExpChar k p := ExpChar.prime Fact.out
  { frobenius k p with commutes' := fun z => algebraMap_padicInt_pow_char z }

theorem frobenius_apply_eq_pow (x : k) : fk p k x = x ^ p := rfl

theorem i_pow (b : Ainf p) : iR p k (φA b) = iR p k b ^ p := by
  have h0 : (p : k) = 0 := FB.p_zero
  have := TotallyRealModularity.FontaineLaffaille.s.f_τ (k := k) (c0 b)
  rwa [← iR_eq_tauR_c0_of_char h0 b, fR_i] at this

theorem mx_fk_fR_eq_pow (x : AinfWithCoefficients p k) : (mx (fk p k)).R (fR p k x) = x ^ p := by
  have : Module.Finite ℤ_[p] k := Module.Finite.of_finite
  have h0 : (p : k) = 0 := FB.p_zero
  have : Nontrivial (AinfWithCoefficients p k) := ⟨⟨aR p k 1, 0, fun e => one_ne_zero (am (1 : k) ⟨0, by rw [e, mul_zero]⟩)⟩⟩
  have : CharP (AinfWithCoefficients p k) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (aR p k), h0, map_zero])
  have : ExpChar (AinfWithCoefficients p k) p := ExpChar.prime Fact.out
  obtain ⟨n, e, d, h⟩ := ex_co (p := p) (A := k)
  obtain ⟨b, rfl⟩ := h.tensorSum_surjective x
  rw [ss_apply, sum_pow_char]
  simp only [map_sum, map_mul, Mor.morphism_map_coeff, Mor.morphism_map_ainf, mul_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← i_pow, ← map_pow]
  rfl

section
variable {f N : ℕ} [NeZero f] {d : PadicHodge.Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p k}

theorem eps_shift (P : Per d ε) (a : ZMod f) : (mx (fk p k)).R (ε (a + 1)) = ε a := by
  have := mx_fk_fR_eq_pow (ε a)
  rw [P.phi a] at this
  have q := (P.idem.idem a).pow_succ_eq (p - 1)
  rwa [Nat.sub_add_cancel (Fact.out : p.Prime).pos, ← this] at q

theorem gShift (hp : 3 ≤ p) {gr γ : Fin N → ZMod f} {X : GL (Fin N) k} {μ W Y} (G : IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y)
    (hW : ∀ g i j, (W g).val i j ^ p = (W g).val i j) :
    IsGradedFontaineLaffaille 1 d ε gr (fun j => γ j - 1) (GeneralLinearGroup.map (fk p k).toRingHom X) μ W (Y.map (mx (fk p k)).R) := by
  have G1 := (gr1 p f N 1 k k (fk p k) d ε gr γ X μ ⟨Module.Finite.of_finite, inferInstance⟩ (by omega)).1 W Y G
  have eW : BreuilKisin.psh (fk p k).toRingHom W = W := funext fun g => Units.ext (Matrix.ext fun i j => hW g i j)
  rw [eW] at G1
  refine ⟨G.per, G1.fl, fun i j c => G1.x i j fun e => c (by rw [e]; ring), G.w, fun i j => ?_⟩
  have := G1.y i j
  rwa [show gr i + γ j = gr i + (γ j - 1) + 1 by ring, eps_shift G.per] at this
end

theorem zc {α : Type} {f : ℕ} [NeZero f] (g : ZMod f → α) (h : ∀ a, g (a + 1) = g a) (a : ZMod f) : g a = g 0 := by
  have t : ∀ n : ℕ, g (n : ZMod f) = g 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h, ih]
  have := t a.val
  rwa [ZMod.natCast_zmod_val] at this

theorem exE {f N : ℕ} [NeZero f] (γ : Fin N → ZMod f) (μ : Fin N → ℕ) (π : Equiv.Perm (Fin N)) (hμ : μ ∘ π = μ)
    (hγ : ∀ j, γ (π j) - 1 = γ j) (le : ∀ j, μ j ≤ 1) (hN : N = 2 * f) (hs : ∑ i, μ i = f) :
    ∃ e : Fin N ≃ ZMod f × Fin 2, ∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val := by
  classical
  have hf : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  let F : Fin N → ZMod f × Fin 2 := fun i => (γ i, ⟨μ i, by have := le i; omega⟩)
  let n : ZMod f × Fin 2 → ℕ := fun b => (Finset.univ.filter fun i => F i = b).card
  have sh : ∀ m a, n (a + 1, m) = n (a, m) := fun m a => (Finset.card_equiv π fun i => by
    have e1 : γ (π i) = γ i + 1 := by rw [← hγ i]; ring
    have e2 : μ (π i) = μ i := congrFun hμ i
    simp [F, Prod.ext_iff, Fin.ext_iff, e1, e2]).symm
  have cn : ∀ m a, n (a, m) = n (0, m) := fun m => zc (fun a => n (a, m)) (sh m)
  have sw : ∀ w : ZMod f × Fin 2 → ℕ, ∑ i, w (F i) = ∑ a, (n (0, 0) * w (a, 0) + n (0, 1) * w (a, 1)) := fun w => by
    rw [← Finset.sum_fiberwise Finset.univ F, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_two, ← cn 0 a, ← cn 1 a]
    congr 1 <;> rw [Finset.sum_congr rfl fun i hi => congrArg w (Finset.mem_filter.1 hi).2, Finset.sum_const, smul_eq_mul]
  have e1 : ∑ i : Fin N, 1 = _ := sw fun _ => 1
  have e2 : ∑ i, μ i = _ := sw fun b => b.2.val
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one, Fintype.card_fin, Fin.val_zero,
    Fin.val_one, mul_zero, zero_add, hs] at e1 e2
  have n1 : n (0, 1) = 1 := Nat.eq_of_mul_eq_mul_left hf (by rw [mul_one]; exact e2.symm)
  have n0 : n (0, 0) + n (0, 1) = 2 := Nat.eq_of_mul_eq_mul_left hf (by rw [← e1, hN]; ring)
  have n2 : n (0, 0) = 1 := by rw [n1] at n0; omega
  have one : ∀ b, n b = 1 := fun ⟨a, m⟩ => by
    rw [cn]
    exact Fin.forall_fin_two (p := fun m => n (0, m) = 1).2 ⟨n2, n1⟩ m
  have bij : Function.Bijective F := by
    constructor
    · intro i j hij
      exact Finset.card_le_one.1 (one (F i)).le i (by simp) j (by simp [hij])
    · intro b
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < n b by rw [one]; omega)
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  exact ⟨Equiv.ofBijective F bij, fun i => ⟨rfl, rfl⟩⟩

theorem entry_vanishing_dichotomy {f N : ℕ} [NeZero f] {K : Type} [Field K] (h0 : (p : K) = 0) {γ : Fin N → ZMod f} {μ : Fin N → ℕ}
    {X X' U : Matrix (Fin N) (Fin N) K} (e : Fin N ≃ ZMod f × Fin 2) (he : ∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val)
    (fU : Fil μ μ U) (gU : ∀ i j, γ i ≠ γ j - 1 + 0 → U i j = 0) (dU : U.det ≠ 0)
    (rU : U * X' = X * weightScaledMatrix p μ μ U) (hX : ∀ i j, X' i j = X i j ^ p) :
    (∀ a, X (e.symm (a + 1, 0)) (e.symm (a, 0)) ≠ 0) ∨ ∀ a, X (e.symm (a + 1, 0)) (e.symm (a, 0)) = 0 := by
  have z1 : ∀ a, γ (e.symm (a, 0)) = a := fun a => by rw [(he _).1, Equiv.apply_symm_apply]
  have z2 : ∀ a, μ (e.symm (a, 0)) = 0 := fun a => by rw [(he _).2, Equiv.apply_symm_apply]; rfl
  have z3 : ∀ l, μ l = 0 → l = e.symm (γ l, 0) := fun l m => by
    rw [Equiv.eq_symm_apply]
    exact Prod.ext (he l).1.symm (Fin.ext (by rw [← (he l).2, m]; rfl))
  have row : ∀ a l, l ≠ e.symm (a + 1, 0) → U (e.symm (a, 0)) l = 0 := fun a l hl => by
    by_contra c
    have m : μ l = 0 := by
      by_contra m
      exact c (fU _ _ (by rw [z2]; omega))
    have g : γ l = a + 1 := by
      by_contra g
      exact c (gU _ _ (by rw [z1, add_zero]; intro q; exact g (by rw [q]; ring)))
    exact hl (by rw [← g]; exact z3 l m)
  have col : ∀ a l, l ≠ e.symm (a, 0) → weightScaledMatrix p μ μ U l (e.symm (a + 1, 0)) = 0 := fun a l hl => by
    by_cases m : μ l = 0
    · have g : γ l ≠ a := fun g => hl (by rw [← g]; exact z3 l m)
      have : U l (e.symm (a + 1, 0)) = 0 := gU _ _ (by rw [z1, add_zero]; simpa using g)
      simp [weightScaledMatrix, this]
    · simp [weightScaledMatrix, z2, h0, zero_pow m]
  have u0 : ∀ a, U (e.symm (a, 0)) (e.symm (a + 1, 0)) ≠ 0 := fun a c =>
    dU (Matrix.det_eq_zero_of_row_eq_zero (e.symm (a, 0)) fun l => by
      by_cases q : l = e.symm (a + 1, 0)
      · rw [q, c]
      · exact row a l q)
  have key : ∀ a, U (e.symm (a + 1, 0)) (e.symm (a + 1 + 1, 0)) * X (e.symm (a + 1 + 1, 0)) (e.symm (a + 1, 0)) ^ p =
      X (e.symm (a + 1, 0)) (e.symm (a, 0)) * U (e.symm (a, 0)) (e.symm (a + 1, 0)) := fun a => by
    have t := congrFun (congrFun rU (e.symm (a + 1, 0))) (e.symm (a + 1, 0))
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single (e.symm (a + 1 + 1, 0)) (fun l _ hl => by rw [row _ l hl, zero_mul]) (by simp),
      Finset.sum_eq_single (e.symm (a, 0)) (fun l _ hl => by rw [col a l hl, mul_zero]) (by simp), hX] at t
    simpa [weightScaledMatrix, z2] using t
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have cst := zc (fun a => X (e.symm (a + 1, 0)) (e.symm (a, 0)) ≠ 0) fun a => propext ⟨fun c q => by
    have := key a
    rw [q, zero_mul] at this
    exact mul_ne_zero (u0 _) (pow_ne_zero _ c) this, fun c q => by
    have := key a
    rw [q, zero_pow hp0, mul_zero] at this
    exact mul_ne_zero c (u0 _) this.symm⟩
  by_cases c : X (e.symm (0 + 1, 0)) (e.symm (0, 0)) ≠ 0
  · exact Or.inl fun a => (cst a).symm ▸ c
  · exact Or.inr fun a => by_contra fun q => c (cst a ▸ q)
end DerivedPatching.FlatRankTwoDichotomy
end
end
section
open Matrix PadicHodge TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TotallyRealModularity.FontaineLaffaille
noncomputable section
namespace DerivedPatching.FlatRankTwoStatements
theorem gUniM (p : ℕ) [Fact p.Prime] : PrimeFieldDataUniformInDegree p := by
  intro f N _ k _ _ _ d ε gr γ X μ W Y hp G hW hN hs
  have h0 : (p : k) = 0 := FB.p_zero
  have : Module.Finite ℤ_[p] k := Module.Finite.of_finite
  have G' := FlatRankTwoDichotomy.gShift (by omega) G hW
  obtain ⟨⟨π, hμ, hγ⟩, U, fU, gU, dU, rU, -⟩ := TotallyRealModularity.FontaineLaffaille.g.cmp h0 (h := 1) (by omega) G G'
  obtain ⟨e, he⟩ := FlatRankTwoDichotomy.exE γ μ π hμ (congrFun hγ) G.fl.le hN hs
  exact ⟨e, he, FlatRankTwoDichotomy.entry_vanishing_dichotomy h0 e he fU gU dU rU fun _ _ => rfl⟩
end DerivedPatching.FlatRankTwoStatements
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations Module
noncomputable section
namespace DerivedPatching.FlatRankTwoUnits
open TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.h TotallyRealModularity.FontaineLaffaille.t
variable {p : ℕ} [hp : Fact p.Prime]
theorem un1_congr {c c' : PadicHodge.Γ p → ZMod p} (e : ∀ g, Deg g 0 0 → c g = c' g) (h : IsUnitKummerClass p c) : IsUnitKummerClass p c' := by
  obtain ⟨ζ, y, a, b, s⟩ := h
  exact ⟨ζ, y, a, b, fun g d => by rw [← e g d]; exact s g d⟩
section
variable {A : Type} [CommRing A] [Algebra (ZMod p) A] {χ C : PadicHodge.Γ p → A} (S : Subgroup (PadicHodge.Γ p))
  (hS : ∀ g, Deg g 0 0 → g ∈ S) (hχ : ∀ g, Deg g 0 0 → χ g = 1)
  (hC : ∀ g ∈ S, ∀ h ∈ S, C (g * h) = C g + algebraMap (ZMod p) A (ce g) * χ g * C h)
include hS hχ hC
theorem cjS (t : Dual (ZMod p) A) {f g : PadicHodge.Γ p} (hf : f ∈ S) (d : Deg g 0 0) :
    ce f * t (χ f * C (f⁻¹ * g * f)) = t (C g) + (ce g - 1) * t (C f) := by
  have a := hC f hf (f⁻¹ * g * f) (S.mul_mem (S.mul_mem (S.inv_mem hf) (hS g d)) hf)
  rw [show f * (f⁻¹ * g * f) = g * f by group, hC g (hS g d) f hf, hχ g d] at a
  rw [← smul_eq_mul, ← smul_eq_mul (ce g - 1), ← map_smul, ← map_smul, ← map_add, Algebra.smul_def, Algebra.smul_def]
  refine congrArg t ?_
  simp only [map_sub, map_one]
  linear_combination -a
theorem unitS (U : Subgroup (PadicHodge.Γ p)) (hU : IsOpen (U : Set (PadicHodge.Γ p))) (h0 : ∀ g ∈ U, C g = 0) (t : Dual (ZMod p) A)
    {f : PadicHodge.Γ p} (hf : f ∈ S) : IsUnitKummerClass p fun g => t ((1 - χ f) * C g) := by
  obtain ⟨y, y0, hy⟩ := h90 (Z.InertiaSubgroup₂ p) U hU (fun g => rootOfUnityPow (t (χ f * C g))) (fun _ => rootOfUnityPow_ne_zero _)
    (fun g a h b => by
      rw [hC g (hS g a) h (hS h b), hχ g a, galois_zz_eq_zz_ce_mul, ← AddChar.map_add_eq_mul, mul_add, map_add, mul_one, mul_left_comm,
        ← Algebra.smul_def, map_smul, smul_eq_mul]) fun g a => by rw [h0 g a, mul_zero, map_zero, AddChar.map_zero_eq_one]
  have a : IsInertialKummerGenerator (fun g => t (χ f * C g)) y := hy
  have b := (a.conj (c' := fun g => t (C g)) f _ fun g d => cjS S hS hχ hC t hf d).div a
  refine isUnitKummerClass_iff_exists_norm_eq_one.2 ⟨_, ?_, fun g d => (b g d).trans ?_⟩
  · rw [norm_div, norm_mul, norm_gal, norm_zz_eq_one, mul_one, div_self (norm_ne_zero_iff.2 y0)]
  · simp only [Pi.sub_apply, ← map_sub, sub_mul, one_mul]
end
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] [fin : Module.Finite ℤ_[p] A]
theorem trivial_on_inertia_of_weight_zero (h0 : (p : A) = 0) {n : ℕ} {X : GL (Fin n) A} {μ ρ Y} (H : IsFontaineLaffaille (p := p) 0 X μ ρ Y) {g : PadicHodge.Γ p}
    (d : Deg g 0 0) : ρ g = 1 := by
  obtain ⟨W, e⟩ := H.gal g
  obtain ⟨Q, hQ⟩ := H.inv
  rw [pow_zero, one_smul] at hQ
  have m : ∀ (P Z : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)), (P * Z).map (Fr.PiR p A) = P.map (Fr.PiR p A) * Z.map (Fr.PiR p A) :=
    fun P Z => Matrix.map_mul
  have e1 := congrArg (·.map (Fr.PiR p A)) e
  have e2 := congrArg (·.map (Fr.PiR p A)) hQ
  beta_reduce at e1 e2
  rw [m, m] at e1
  rw [m] at e2
  have a1 : ((ρ g).val.map (aR p A)).map (Fr.PiR p A) = (ρ g).val.map (aR p A) := Matrix.ext fun i j => Fr.pi_apply_coeff_inclusion _
  have a2 : (Y.map (mσ A g).R).map (Fr.PiR p A) = Y.map (Fr.PiR p A) := Matrix.ext fun i j => Fr.Pi_g h0 d _
  have a3 : (1 + iR p A (mu p) ^ (p - 1) • W).map (Fr.PiR p A) = 1 := Matrix.ext fun i j => by
    simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_pow, pi_mu_pow_pred_eq_zero h0, zero_mul,
      add_zero, Matrix.one_apply]
    split_ifs <;> simp
  have a4 : (1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)).map (Fr.PiR p A) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  rw [a1, a2, a3, Matrix.mul_one] at e1
  rw [a4] at e2
  have e3 : (ρ g).val.map (aR p A) = 1 := by
    have := congrArg (· * Q.map (Fr.PiR p A)) e1
    beta_reduce at this
    rwa [Matrix.mul_assoc, e2, Matrix.mul_one] at this
  refine Units.ext (Matrix.ext fun i j => coeffInclusion_injective (p := p) ?_)
  have := congrFun (congrFun e3 i) j
  rw [map_apply] at this
  rw [this, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem weight_one_period_congruence (h3 : 3 ≤ p) {y s s' w : AinfWithCoefficients p A} {δ a a' : A} {g : PadicHodge.Γ p} {e : Ainf p} (hs : s * s' = 1) (ha : a * a' = 1)
    (hy : y * s = μR p A * aR p A a) (gal : aR p A δ * gR A g y = y + μR p A ^ (p - 1) * w)
    (he : mu p * e = σA g (mu p)) :
    ∃ z, aR p A δ * iR p A e * s - gR A g s = μR p A ^ (p - 2) * z := by
  have e1 : y = μR p A * aR p A a * s' := by linear_combination s' * hy - y * hs
  have e2 : gR A g (μR p A) = μR p A * iR p A e := by rw [galois_ainfInclusion, ← he, map_mul]
  have e3 : gR A g s * gR A g s' = 1 := by rw [← map_mul, hs, map_one]
  have e4 : aR p A a * aR p A a' = 1 := by rw [← map_mul, ha, map_one]
  have e5 : gR A g y = μR p A * iR p A e * aR p A a * gR A g s' := by rw [e1, map_mul, map_mul, e2, galois_coeffInclusion]
  rw [e5, e1] at gal
  have e6 : μR p A ^ (p - 1) = μR p A * μR p A ^ (p - 2) := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
  have B : μR p A * (aR p A δ * iR p A e * aR p A a * gR A g s' - aR p A a * s' - μR p A ^ (p - 2) * w) = 0 := by
    linear_combination gal + w * e6
  have B' := (mul_left_mem_nonZeroDivisors_eq_zero_iff (by simpa using mu_pow_mem_nonZeroDivisors (p := p) (A := A) 1)).1 B
  refine ⟨w * aR p A a' * s * gR A g s, ?_⟩
  linear_combination (aR p A a' * s * gR A g s) * B' - aR p A δ * iR p A e * s * gR A g s * gR A g s' * e4 -
    aR p A δ * iR p A e * s * e3 + gR A g s * s * s' * e4 + gR A g s * hs
end DerivedPatching.FlatRankTwoUnits
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
namespace DerivedPatching.FlatRankTwoUnits
open TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.t
variable {p : ℕ} [hp : Fact p.Prime] {f N : ℕ} [NeZero f] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
def zt (f : ℕ) [NeZero f] : Fin f ≃ ZMod f := (ZMod.finEquiv f).toEquiv
def auxiliaryTransform (f : ℕ) [NeZero f] : Equiv.Perm (Fin f) := ((zt f).trans (Equiv.addRight (-1))).trans (zt f).symm
theorem cyclic_shift_eq_iff_eq_add_one (i j : Fin f) : auxiliaryTransform f i = j ↔ zt f i = zt f j + 1 := by
  change (zt f).symm (zt f i + -1) = j ↔ _
  rw [Equiv.symm_apply_eq]
  constructor <;> intro h
  · rw [← h]; ring
  · rw [h]; ring
def CyclicShiftMatrix₄ (x : ZMod f → A) : Matrix (Fin f) (Fin f) A := of fun i j => if zt f i = zt f j + 1 then x (zt f j) else 0
theorem det_Xf_eq_sign_mul_prod (x : ZMod f → A) : (CyclicShiftMatrix₄ x).det = ((Equiv.Perm.sign (auxiliaryTransform f) : ℤ) : A) * ∏ a, x a := by
  have e : CyclicShiftMatrix₄ x = (auxiliaryTransform f).permMatrix A * diagonal fun j => x (zt f j) := by
    ext i j
    rw [mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    simp only [CyclicShiftMatrix₄, of_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, cyclic_shift_eq_iff_eq_add_one]
    by_cases c : zt f i = zt f j + 1
    · rw [if_pos c, if_pos c, one_mul]
    · rw [if_neg c, if_neg c, zero_mul]
  rw [e, det_mul, det_diagonal, Equiv.prod_comp (zt f) x, Matrix.det_permutation]
def weightZeroEntry (X : GL (Fin N) A) (e : Fin N ≃ ZMod f × Fin 2) (a : ZMod f) : A := X.val (e.symm (a + 1, 0)) (e.symm (a, 0))
def SubobjectInclusionMatrix (e : Fin N ≃ ZMod f × Fin 2) (u : ZMod f → A) : Matrix (Fin N) (Fin f) A :=
  of fun i j => if (e i).1 = zt f j then (if (e i).2 = 0 then 1 else u (e i).1) else 0
variable {d : PadicHodge.Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} {gr γ : Fin N → ZMod f} {X : GL (Fin N) A} {μ : Fin N → ℕ}
  {W : PadicHodge.Γ p → GL (Fin N) A} {Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)} {e : Fin N ≃ ZMod f × Fin 2}
theorem w01 (w : Fin 2) : w = 0 ∨ w = 1 := by fin_cases w <;> simp
theorem exists_subobjectInclusionMatrix_mul_cyclicShift_eq (h0 : (p : A) = 0) (x : GrX γ X) (e1 : ∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val)
    (hx : ∀ a, IsUnit (weightZeroEntry X e a)) : ∃ u : ZMod f → A, SubobjectInclusionMatrix e u * CyclicShiftMatrix₄ (weightZeroEntry X e) = X.val * weightScaledMatrix p μ (fun _ => 0) (SubobjectInclusionMatrix e u) := by
  choose xi hxi using fun a => (hx a).exists_right_inv
  obtain ⟨u, hu⟩ : ∃ u : ZMod f → A, u = fun a => X.val (e.symm (a, 1)) (e.symm (a - 1, 0)) * xi (a - 1) := ⟨_, rfl⟩
  refine ⟨u, Matrix.ext fun i j => ?_⟩
  have l1 : (SubobjectInclusionMatrix e u * CyclicShiftMatrix₄ (weightZeroEntry X e)) i j = SubobjectInclusionMatrix e u i ((zt f).symm (zt f j + 1)) * weightZeroEntry X e (zt f j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ((zt f).symm (zt f j + 1))]
    · simp [CyclicShiftMatrix₄]
    · intro l _ n
      have : CyclicShiftMatrix₄ (weightZeroEntry X e) l j = 0 := if_neg fun z => n ((zt f).eq_symm_apply.2 z)
      rw [this, mul_zero]
    · simp
  have l2 : (X.val * weightScaledMatrix p μ (fun _ => 0) (SubobjectInclusionMatrix e u)) i j = X.val i (e.symm (zt f j, 0)) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm (zt f j, 0))]
    · simp [weightScaledMatrix, SubobjectInclusionMatrix, (e1 _).2]
    · intro l _ n
      obtain ⟨⟨a, w⟩, rfl⟩ := e.symm.surjective l
      by_cases c : a = zt f j
      · rcases w01 w with rfl | rfl
        · exact absurd (by rw [c]) n
        · simp [weightScaledMatrix, (e1 _).2, h0]
      · simp [weightScaledMatrix, SubobjectInclusionMatrix, c]
    · simp
  rw [l1, l2]
  obtain ⟨⟨a, w⟩, rfl⟩ := e.symm.surjective i
  by_cases c : a = zt f j + 1
  · subst c
    rcases w01 w with rfl | rfl
    · simp [SubobjectInclusionMatrix, weightZeroEntry]
    · simp [SubobjectInclusionMatrix, weightZeroEntry, hu]
      have := hxi (zt f j)
      rw [weightZeroEntry] at this
      rw [mul_assoc, mul_comm (xi _), this, mul_one]
  · rw [x _ _ (by rw [(e1 _).1, (e1 _).1]; simpa using c)]
    simp [SubobjectInclusionMatrix, c]
theorem sub (hA : IsFiniteLocalPadicAlgebra p A) (h0 : (p : A) = 0) (h11 : 11 ≤ p) (G : IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y)
    (e1 : ∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val) (hx : ∀ a, IsUnit (weightZeroEntry X e a)) :
    ∃ (X₁ : GL (Fin f) A) (α : PadicHodge.Γ p → GL (Fin f) A) (Y₁ : Matrix (Fin f) (Fin f) (AinfWithCoefficients p A)) (u : ZMod f → A) (R : Matrix (Fin N) (Fin f) (AinfWithCoefficients p A)) (c : Matrix (Fin N) (Fin f) A),
      X₁.val = CyclicShiftMatrix₄ (weightZeroEntry X e) ∧ IsFontaineLaffaille (p := p) 0 X₁ (fun _ => 0) α Y₁ ∧
      c.map (aR p A) * Y₁ = Y * ((SubobjectInclusionMatrix e u).map (aR p A) + iR p A (mu p) ^ (p - 1) • R) ∧
      ∀ g, (W g).val * c = c * (α g).val := by
  obtain ⟨u, hu⟩ := exists_subobjectInclusionMatrix_mul_cyclicShift_eq h0 G.x e1 hx
  let X₁ : GL (Fin f) A := GeneralLinearGroup.mk'' (CyclicShiftMatrix₄ (weightZeroEntry X e)) (by
    rw [det_Xf_eq_sign_mul_prod]
    exact ((Units.isUnit _).map (Int.castRingHom A)).mul
      (Finset.univ.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun a _ => hx a))
  obtain ⟨α, Y₁, F₁⟩ := (fLex p f 0 A X₁ (fun _ => 0) hA (by omega) fun _ => le_rfl).1
  obtain ⟨c, R, ec, ic⟩ := fLmor p N f 1 A X X₁ μ (fun _ => 0) W α Y Y₁ (SubobjectInclusionMatrix e u) hA (by omega) G.fl (mono F₁)
    (fun i j h => absurd h (Nat.not_lt_zero _)) hu
  exact ⟨X₁, α, Y₁, u, R, c, rfl, F₁, ec, ic⟩
theorem minor [Module.Finite ℤ_[p] A] (idem : CompleteOrthogonalIdempotents ε) (y : GrY ε gr γ Y) {U : Matrix (Fin N) (Fin f) A}
    (hU : ∀ l j, γ l ≠ zt f j → U l j = 0) {c : Matrix (Fin N) (Fin f) A} {Y₁ Q₁ : Matrix (Fin f) (Fin f) (AinfWithCoefficients p A)}
    {R : Matrix (Fin N) (Fin f) (AinfWithCoefficients p A)} (h3 : 3 ≤ p) (hQ : Y₁ * Q₁ = 1)
    (ec : c.map (aR p A) * Y₁ = Y * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • R)) {i i' : Fin N} (hi : gr i = 0)
    (hi' : gr i' = 0) (j j' : Fin f) : c i j * c i' j' = c i j' * c i' j := by
  obtain ⟨Gm, hG⟩ : ∃ Gm, Gm = Y * U.map (aR p A) := ⟨_, rfl⟩
  have ca : c.map (aR p A) = Gm * Q₁ + iR p A (mu p) ^ (p - 1) • (Y * R * Q₁) := by
    calc c.map (aR p A) = c.map (aR p A) * Y₁ * Q₁ := by rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
      _ = _ := by rw [ec, hG, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have gE : ∀ i, gr i = 0 → ∀ a, ε (zt f a) * Gm i a = Gm i a := fun i hi a => by
    rw [hG, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases z : γ l = zt f a
    · have := y i l
      rw [hi, zero_add, z] at this
      rw [← mul_assoc, this]
    · rw [map_apply, hU l a z, map_zero, mul_zero, mul_zero]
  have bE : ∀ i, gr i = 0 → ∀ a, Gm i a = ε (zt f a) * ∑ a', Gm i a' := fun i hi a => by
    rw [Finset.mul_sum, Finset.sum_eq_single a]
    · exact (gE i hi a).symm
    · intro a' _ n
      rw [← gE i hi a', ← mul_assoc, idem.toOrthogonalIdempotents.mul_eq, if_neg fun z => n ((zt f).injective z).symm,
        zero_mul]
    · simp
  have cE : ∀ i, gr i = 0 → ∀ j, aR p A (c i j) = (∑ a', Gm i a') * (∑ a, ε (zt f a) * Q₁ a j) +
      iR p A (mu p) ^ (p - 1) * (Y * R * Q₁) i j := fun i hi j => by
    have := congrFun (congrFun ca i) j
    rw [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
    rw [this, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [bE i hi a]; ring
  have hP : iR p A (mu p) ^ (p - 1) = iR p A (mu p) * iR p A (mu p) ^ (p - 2) := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
  obtain ⟨z, hz⟩ : ∃ z, aR p A (c i j * c i' j' - c i j' * c i' j) = iR p A (mu p) * z := by
    rw [map_sub, map_mul, map_mul, cE i hi, cE i hi, cE i' hi', cE i' hi']
    generalize (∑ a', Gm i a') = a1
    generalize (∑ a', Gm i' a') = a2
    generalize (∑ a, ε (zt f a) * Q₁ a j) = b1
    generalize (∑ a, ε (zt f a) * Q₁ a j') = b2
    generalize (Y * R * Q₁) i j = s1
    generalize (Y * R * Q₁) i' j' = s2
    generalize (Y * R * Q₁) i j' = s3
    generalize (Y * R * Q₁) i' j = s4
    refine ⟨iR p A (mu p) ^ (p - 2) * (a1 * b1 * s2 + s1 * a2 * b2 + iR p A (mu p) ^ (p - 1) * s1 * s2 - a1 * b2 * s4 -
      s3 * a2 * b1 - iR p A (mu p) ^ (p - 1) * s3 * s4), ?_⟩
    rw [← mul_assoc, ← hP]
    ring
  exact sub_eq_zero.1 (eq_zero_of_aR_eq_mu_mul _ z hz)
omit [NeZero f] in
theorem sum_eq_sum_degree_zero {n : ℕ} {b : Fin n → Fin N} (en : Enu gr b) {M : Type} [AddCommMonoid M] (F : Fin N → M)
    (h : ∀ l, gr l ≠ 0 → F l = 0) : ∑ l, F l = ∑ i, F (b i) :=
  (Fintype.sum_of_injective b en.1 _ F (fun l hl => h l fun z => hl ((en.2 l).1 z)) fun _ => rfl).symm
omit [NeZero f] in
theorem exists_ne_zero_on_degree_zero_block [Module.Finite ℤ_[p] A] (hs : Function.Surjective d) {k : Type} [Field k] [Finite k] [Algebra ℤ_[p] k]
    (r : A →ₐ[ℤ_[p]] k) (wG : GrW d gr W) (F : IsFontaineLaffaille 1 X μ W Y) {α : PadicHodge.Γ p → GL (Fin f) A} {U c : Matrix (Fin N) (Fin f) A}
    {Y₁ : Matrix (Fin f) (Fin f) (AinfWithCoefficients p A)} {R : Matrix (Fin N) (Fin f) (AinfWithCoefficients p A)}
    (ec : c.map (aR p A) * Y₁ = Y * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • R))
    (ic : ∀ g, (W g).val * c = c * (α g).val) {i₁ : Fin N} {j₁ : Fin f} (U1 : r (U i₁ j₁) ≠ 0) :
    ∃ i j, gr i = 0 ∧ r (c i j) ≠ 0 := by
  by_contra! hn
  have all : ∀ i j, r (c i j) = 0 := fun i j => by
    obtain ⟨g, hg⟩ := hs (gr i)
    have e : c i j = ((W g).val * c * (α g)⁻¹.val) i j := by
      rw [ic, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [e, Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [map_mul, Matrix.mul_apply, map_sum, Finset.sum_eq_zero, zero_mul]
    intro l _
    by_cases z : gr l = 0
    · rw [map_mul, hn l n z, mul_zero]
    · rw [wG g i l (fun q => z (by rw [hg] at q; simpa using q.symm)), zero_mul, map_zero]
  have e2 := mor_red r ec
  rw [show (c.map r).map (aR p k) = 0 from Matrix.ext fun i j => by simp [all], Matrix.zero_mul] at e2
  exact U1 (nz (fin := Module.Finite.of_finite) FB.p_zero (AinfFrobeniusEquations.IsFontaineLaffaille.map r F) e2.symm i₁ j₁)
omit [NeZero f] [Algebra ℤ_[p] A] in
theorem line {b : Fin 2 → Fin N} (en : Enu gr b) (wG : GrW d gr W) {c : Matrix (Fin N) (Fin f) A}
    {α : PadicHodge.Γ p → GL (Fin f) A} (ic : ∀ g, (W g).val * c = c * (α g).val)
    (mi : ∀ i i', gr i = 0 → gr i' = 0 → ∀ j j', c i j * c i' j' = c i j' * c i' j) {i₀ : Fin N} {j₀ : Fin f}
    (hi : gr i₀ = 0) (u : IsUnit (c i₀ j₀)) :
    ∃ (T : GL (Fin 2) A) (τ : Fin 2 → A), (∀ i j, c (b i) j = τ i * c i₀ j) ∧ ∀ g, d g = 0 →
      (T.val * (W g).val.submatrix b b * T⁻¹.val) 1 0 = 0 ∧
      ∀ j, (c i₀ ᵥ* (α g).val) j = (T.val * (W g).val.submatrix b b * T⁻¹.val) 0 0 * c i₀ j := by
  obtain ⟨w, hw⟩ := u.exists_right_inv
  obtain ⟨i₁, rfl⟩ := (en.2 i₀).1 hi
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin 2 → A, τ = fun i => c (b i) j₀ * w := ⟨_, rfl⟩
  have gb : ∀ i, gr (b i) = 0 := fun i => (en.2 _).2 ⟨i, rfl⟩
  have ht : ∀ i j, c (b i) j = τ i * c (b i₁) j := fun i j => by
    have := mi _ _ (gb i) (gb i₁) j j₀
    rw [hτ]
    linear_combination c (b i) j * (-hw) + w * this
  have t1 : τ i₁ = 1 := by rw [hτ]; exact hw
  let Ω : GL (Fin 2) A := GeneralLinearGroup.mk'' !![τ 0, if i₁ = 0 then 0 else 1; τ 1, if i₁ = 0 then 1 else 0] (by
    rw [det_fin_two_of]
    rcases w01 i₁ with rfl | rfl
    · simp [t1]
    · simp [t1])
  have sτ : Ω.val *ᵥ Pi.single 0 1 = τ := by
    rw [Matrix.mulVec_single_one]
    funext i; fin_cases i <;> rfl
  refine ⟨Ω⁻¹, τ, ht, fun g hg => ?_⟩
  have rel : ∀ i j, ((W g).val.submatrix b b *ᵥ τ) i * c (b i₁) j = τ i * (c (b i₁) ᵥ* (α g).val) j := fun i j => by
    have := congrFun (congrFun (ic g) (b i)) j
    rw [Matrix.mul_apply, sum_eq_sum_degree_zero en _ (fun l hl => by
      rw [wG g (b i) l (fun q => hl (by rw [gb, hg] at q; simpa using q.symm)), zero_mul]), Matrix.mul_apply] at this
    simp only [mulVec, vecMul, dotProduct, submatrix_apply, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun i' _ => ?_).trans (this.trans (Finset.sum_congr rfl fun n _ => ?_))
    · rw [ht i' j]; ring
    · rw [ht i n]; ring
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ((W g).val.submatrix b b *ᵥ τ) i₁ := ⟨_, rfl⟩
  have h1 : ∀ j, (c (b i₁) ᵥ* (α g).val) j = Λ * c (b i₁) j := fun j => by
    have := rel i₁ j
    rw [t1, one_mul, ← hΛ] at this
    exact this.symm
  have h2 : (W g).val.submatrix b b *ᵥ τ = Λ • τ := by
    funext i
    have := rel i j₀
    rw [h1] at this
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination w * this - (((W g).val.submatrix b b *ᵥ τ) i - τ i * Λ) * hw
  have key : ((Ω⁻¹).val * (W g).val.submatrix b b * (Ω⁻¹)⁻¹.val) *ᵥ Pi.single 0 1 = Λ • Pi.single 0 1 := by
    rw [inv_inv, ← mulVec_mulVec, ← mulVec_mulVec, sτ, h2, mulVec_smul, ← sτ, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mulVec]
  rw [Matrix.mulVec_single_one] at key
  have k1 := congrFun key 1
  have k0 := congrFun key 0
  simp only [col_apply, Pi.smul_apply, smul_eq_mul] at k1 k0
  refine ⟨by simpa using k1, fun j => ?_⟩
  rw [h1, k0]; simp
end DerivedPatching.FlatRankTwoUnits
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
namespace DerivedPatching.FlatRankTwoUnits
open TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.t
variable {p : ℕ} [hp : Fact p.Prime] {f N : ℕ} [NeZero f] {A : Type} [CommRing A]
  {d : PadicHodge.Γ p → ZMod f} {gr : Fin N → ZMod f} {W : PadicHodge.Γ p → GL (Fin N) A} {α : PadicHodge.Γ p → GL (Fin f) A}
omit [NeZero f] in
theorem cInj [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] {X : GL (Fin N) A} {μ : Fin N → ℕ} {Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)}
    (F : IsFontaineLaffaille 1 X μ W Y) {Y₁ Q₁ : Matrix (Fin f) (Fin f) (AinfWithCoefficients p A)} (hQ : Y₁ * Q₁ = 1) {U c : Matrix (Fin N) (Fin f) A}
    {R : Matrix (Fin N) (Fin f) (AinfWithCoefficients p A)} (ec : c.map (aR p A) * Y₁ = Y * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • R))
    (lU : ∀ j, ∃ i, ∀ j', U i j' = if j' = j then 1 else 0) (h3 : 3 ≤ p) {x : Fin f → A} (hx : c *ᵥ x = 0) : x = 0 := by
  obtain ⟨Q, hQy⟩ := F.inv
  obtain ⟨xh, hxh⟩ : ∃ xh : Matrix (Fin f) (Fin 1) A, xh = of fun j _ => x j := ⟨_, rfl⟩
  have e0 : c * xh = 0 := Matrix.ext fun i o => by
    have := congrFun hx i
    simpa [hxh, Matrix.mul_apply, mulVec, dotProduct] using this
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Q₁ * xh.map (aR p A) := ⟨_, rfl⟩
  have e1 : Y * ((U.map (aR p A) + iR p A (mu p) ^ (p - 1) • R) * Z) = Y * (0 : Matrix (Fin N) (Fin 1) (AinfWithCoefficients p A)) := by
    rw [← Matrix.mul_assoc, ← ec, hZ, Matrix.mul_assoc, ← Matrix.mul_assoc Y₁, hQ, Matrix.one_mul, Matrix.mul_zero,
      ← Matrix.map_mul, e0]
    exact Matrix.ext fun i o => map_zero (aR p A)
  have e2 := BreuilKisin.GaloisInvariantsOfPeriods.left_cancel (mu_pow_mem_nonZeroDivisors (p := p) (A := A) 1) hQy e1
  have e3 : ∀ j, ∃ v, Z j 0 = iR p A (mu p) ^ (p - 1) * v := fun j => by
    obtain ⟨i, hi⟩ := lU j
    have := congrFun (congrFun e2 i) 0
    rw [Matrix.add_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
    simp only [map_apply, hi, apply_ite (aR p A), map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Matrix.zero_apply] at this
    exact ⟨-(R * Z) i 0, by linear_combination this⟩
  choose v hv using e3
  funext j
  have e4 : xh.map (aR p A) = Y₁ * Z := by rw [hZ, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have e5 := congrFun (congrFun e4 j) 0
  rw [Matrix.mul_apply, map_apply, hxh, of_apply] at e5
  simp only [hv] at e5
  refine eq_zero_of_aR_eq_mu_mul (x j) (iR p A (mu p) ^ (p - 2) * ∑ l, Y₁ j l * v l) (e5.trans ?_)
  rw [← mul_assoc, ← pow_succ', show p - 2 + 1 = p - 1 by omega, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring
def Th (α : PadicHodge.Γ p → GL (Fin f) A) (s : ZMod f → PadicHodge.Γ p) (t : Fin f → A) : Matrix (Fin f) (Fin f) A :=
  of fun m j => (t ᵥ* (α (s (zt f m)))⁻¹.val) j
theorem Th_unit {k : Type} [Field k] (r : A →+* k) (hf : ∀ a, r a ≠ 0 → IsUnit a) {b : Fin 2 → Fin N} (en : Enu gr b)
    (wG : GrW d gr W) {c : Matrix (Fin N) (Fin f) A} (ic : ∀ g, (W g).val * c = c * (α g).val) {s : ZMod f → PadicHodge.Γ p}
    (hs : ∀ a, d (s a) = a) {t : Fin f → A} {τ : Fin 2 → A} (ht : ∀ i j, c (b i) j = τ i * t j)
    (inj : ∀ x, (c.map r) *ᵥ x = 0 → x = 0) : IsUnit (Th α s t).det := by
  refine hf _ fun z => ?_
  rw [RingHom.map_det] at z
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 z
  refine v0 (inj v (funext fun i => ?_))
  have gb : ∀ i, gr (b i) = 0 := fun i => (en.2 _).2 ⟨i, rfl⟩
  obtain ⟨m, hm⟩ := (zt f).surjective (gr i)
  have e : ∀ j, c i j = (∑ i', (W (s (gr i))).val i (b i') * τ i') * Th α s t m j := fun j => by
    have e1 : c i j = ((W (s (gr i))).val * c * (α (s (gr i)))⁻¹.val) i j := by
      rw [ic, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [e1, Matrix.mul_assoc, Matrix.mul_apply, sum_eq_sum_degree_zero en _ (fun l hl => by
      rw [wG _ i l (fun q => hl (by rw [hs] at q; simpa using q.symm)), zero_mul]), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [mul_assoc, Matrix.mul_apply]
    simp only [ht, Th, of_apply, hm, vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have e2 := congrFun hv m
  simp only [mulVec, dotProduct, map_apply, Pi.zero_apply, RingHom.mapMatrix_apply] at e2 ⊢
  simp only [e, map_mul, mul_assoc, ← Finset.mul_sum, e2, mul_zero]
theorem det_mem (add : ∀ a b, d (a * b) = d a + d b) (S : Subring A) (hom : ∀ g h, α (g * h) = α g * α h)
    {s : ZMod f → PadicHodge.Γ p} (hs : ∀ a, d (s a) = a) {t : Fin f → A} {Λ : PadicHodge.Γ p → A}
    (ht : ∀ g, d g = 0 → t ᵥ* (α g).val = Λ g • t) (hΛ : ∀ g, d g = 0 → Λ g ∈ S) (u : IsUnit (Th α s t).det) (g : PadicHodge.Γ p) :
    (α g).val.det ∈ S := by
  have d1 : d 1 = 0 := by simpa using add 1 1
  have di : ∀ g, d g⁻¹ = - d g := fun g => by
    have := add g⁻¹ g
    rw [inv_mul_cancel, d1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  let ζ := zt f
  let M : Matrix (Fin f) (Fin f) A := of fun m m' =>
    if ζ m = ζ m' + d g then Λ ((s (ζ m))⁻¹ * g * s (ζ m')) else 0
  have dh : ∀ m m', ζ m = ζ m' + d g → d ((s (ζ m))⁻¹ * g * s (ζ m')) = 0 := fun m m' e => by
    rw [add, add, di, hs, hs, e]; ring
  have e : Th α s t * (α g).val = M * Th α s t := Matrix.ext fun m j => by
    obtain ⟨m', hm'⟩ : ∃ m', ζ m = ζ m' + d g := ⟨ζ.symm (ζ m - d g), by simp⟩
    have a1 : (M * Th α s t) m j = M m m' * Th α s t m' j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single m']
      · intro l _ n
        have : M m l = 0 := if_neg fun z => n (ζ.injective (add_right_cancel (z.symm.trans hm')))
        rw [this, zero_mul]
      · simp
    have a2 : (α (s (ζ m)))⁻¹ * α g = α ((s (ζ m))⁻¹ * g * s (ζ m')) * (α (s (ζ m')))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul, ← hom, ← hom]
      congr 1; group
    rw [a1, show M m m' = Λ ((s (ζ m))⁻¹ * g * s (ζ m')) from if_pos hm']
    have a3 : (Th α s t * (α g).val) m j = (t ᵥ* ((α (s (ζ m)))⁻¹ * α g).val) j := by
      rw [Units.val_mul, ← vecMul_vecMul]; rfl
    rw [a3, a2, Units.val_mul, ← vecMul_vecMul, ht _ (dh m m' hm'), smul_vecMul]; rfl
  have e2 := congrArg Matrix.det e
  rw [det_mul, det_mul, mul_comm] at e2
  have e3 := u.mul_right_cancel e2
  rw [e3, det_apply']
  refine S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun m _ => ?_)
  by_cases z : ζ (σ m) = ζ m + d g
  · have : M (σ m) m = Λ ((s (ζ (σ m)))⁻¹ * g * s (ζ m)) := if_pos z
    rw [this]; exact hΛ _ (dh _ _ z)
  · have : M (σ m) m = 0 := if_neg z
    rw [this]; exact S.zero_mem
end DerivedPatching.FlatRankTwoUnits
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
namespace DerivedPatching.FlatRankTwoUnits
open TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.t TotallyRealModularity.FontaineLaffaille.g
variable {p : ℕ} [hp : Fact p.Prime] {f N : ℕ} [NeZero f] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
  {d : PadicHodge.Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} {gr γ : Fin N → ZMod f} {X : GL (Fin N) A} {μ : Fin N → ℕ}
  {W : PadicHodge.Γ p → GL (Fin N) A} {Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)} {e : Fin N ≃ ZMod f × Fin 2} {b : Fin 2 → Fin N}
def IdempotentSum (ε : ZMod f → AinfWithCoefficients p A) (u : ZMod f → A) : AinfWithCoefficients p A := ∑ a, ε (a + 1) * aR p A (u a)
theorem eps_mul (idem : CompleteOrthogonalIdempotents ε) (u v : ZMod f → A) :
    IdempotentSum ε u * IdempotentSum ε v = IdempotentSum ε fun a => u a * v a := by
  simp only [IdempotentSum]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · have := idem.toOrthogonalIdempotents.mul_eq (a + 1) (a + 1)
    rw [if_pos rfl] at this
    rw [map_mul]
    linear_combination (aR p A (u a) * aR p A (v a)) * this
  · intro a' _ n
    have := idem.toOrthogonalIdempotents.mul_eq (a + 1) (a' + 1)
    rw [if_neg fun z => n (add_right_cancel z).symm] at this
    linear_combination (aR p A (u a) * aR p A (v a')) * this
  · simp
theorem Ev_one (idem : CompleteOrthogonalIdempotents ε) : IdempotentSum ε (fun _ => 1) = 1 := by
  simp only [IdempotentSum, map_one, mul_one]
  rw [← idem.complete, ← Equiv.sum_comp (Equiv.addRight 1) ε]; rfl
def DegreeZeroRowBlock (Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)) (e : Fin N ≃ ZMod f × Fin 2) (b : Fin 2 → Fin N) :
    Matrix (Fin 2) (Fin 2) (AinfWithCoefficients p A) := of fun i w => ∑ a, Y (b i) (e.symm (a, w))
def DegreeZeroColumnBlock (ε : ZMod f → AinfWithCoefficients p A) (Q : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)) (e : Fin N ≃ ZMod f × Fin 2) (b : Fin 2 → Fin N) :
    Matrix (Fin 2) (Fin 2) (AinfWithCoefficients p A) := of fun w i => ∑ a, ε a * Q (e.symm (a, w)) (b i)
def DegreeShiftBlock (X : GL (Fin N) A) (e : Fin N ≃ ZMod f × Fin 2) (a : ZMod f) : Matrix (Fin 2) (Fin 2) A :=
  of fun w' w => X.val (e.symm (a + 1, w')) (e.symm (a, w))
def IdempotentShiftBlock (ε : ZMod f → AinfWithCoefficients p A) (X : GL (Fin N) A) (e : Fin N ≃ ZMod f × Fin 2) : Matrix (Fin 2) (Fin 2) (AinfWithCoefficients p A) :=
  of fun w' w => IdempotentSum ε fun a => DegreeShiftBlock X e a w' w
theorem det_Xm_eq_Ev_det_Xb (idem : CompleteOrthogonalIdempotents ε) : (IdempotentShiftBlock ε X e).det = IdempotentSum ε fun a => (DegreeShiftBlock X e a).det := by
  rw [det_fin_two]
  simp only [IdempotentShiftBlock, of_apply, eps_mul idem]
  simp only [IdempotentSum, det_fin_two, map_sub, mul_sub, Finset.sum_sub_distrib]
omit [NeZero f] in
theorem sum_eq_sum_degree_fibre (he : ∀ i, γ i = (e i).1) (a : ZMod f) {M : Type} [AddCommMonoid M] (F : Fin N → M)
    (h : ∀ l, γ l ≠ a → F l = 0) : ∑ l, F l = ∑ w, F (e.symm (a, w)) :=
  (Fintype.sum_of_injective (fun w => e.symm (a, w)) (fun w w' z => by simpa using e.symm.injective z) _ F
    (fun l hl => h l fun z => hl ⟨(e l).2, e.symm_apply_eq.2 (Prod.ext ((he l).symm.trans z).symm rfl)⟩) fun _ => rfl).symm
theorem sum_eq_sum_sum_graded {M : Type} [AddCommMonoid M] (F : Fin N → M) : ∑ l, F l = ∑ a, ∑ w, F (e.symm (a, w)) := by
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
theorem Bm_mul_idempotent (idem : CompleteOrthogonalIdempotents ε) (y : GrY ε gr γ Y) (he : ∀ i, γ i = (e i).1) (en : Enu gr b)
    (i w) (c : ZMod f) : DegreeZeroRowBlock Y e b i w * ε c = Y (b i) (e.symm (c, w)) := by
  have gb : gr (b i) = 0 := (en.2 _).2 ⟨i, rfl⟩
  have yy : ∀ a, ε a * Y (b i) (e.symm (a, w)) = Y (b i) (e.symm (a, w)) := fun a => by
    have := y (b i) (e.symm (a, w))
    rwa [gb, zero_add, he, Equiv.apply_symm_apply] at this
  simp only [DegreeZeroRowBlock, of_apply]
  rw [Finset.sum_mul, Finset.sum_eq_single c]
  · rw [mul_comm]; exact yy c
  · intro a _ n
    have := idem.toOrthogonalIdempotents.mul_eq a c
    rw [if_neg n] at this
    linear_combination (-ε c) * yy a + Y (b i) (e.symm (a, w)) * this
  · simp
theorem map_fR_Bm_eq_mul_Xm_mul_diagonal (G : IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y) (he : ∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val) (en : Enu gr b) :
    (DegreeZeroRowBlock Y e b).map (fR p A) = DegreeZeroRowBlock Y e b * IdempotentShiftBlock ε X e * diagonal fun w : Fin 2 => iR p A (qt p) ^ w.val := by
  refine Matrix.ext fun i w => ?_
  have ph : ∀ j, fR p A (Y (b i) j) = ∑ l, Y (b i) l * (aR p A (X.val l j) * iR p A (qt p) ^ μ j) := fun j => by
    have := congrFun (congrFun G.fl.phi (b i)) j
    rw [map_apply, Matrix.mul_apply] at this
    rw [show fR p A (Y (b i) j) = _ from this]
    simp only [WachFrobeniusMatrix, mul_diagonal, map_apply]
  have L : fR p A (DegreeZeroRowBlock Y e b i w) =
      ∑ a, ∑ w', Y (b i) (e.symm (a + 1, w')) * (aR p A (DegreeShiftBlock X e a w' w) * iR p A (qt p) ^ w.val) := by
    simp only [DegreeZeroRowBlock, of_apply, map_sum, ph]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_eq_sum_degree_fibre (γ := γ) (e := e) (fun i => (he i).1) (a + 1) (fun l => Y (b i) l * (aR p A (X.val l (e.symm (a, w))) *
      iR p A (qt p) ^ μ (e.symm (a, w)))) fun l hl => by
        rw [G.x l _ (by rw [(he (e.symm (a, w))).1, Equiv.apply_symm_apply]; exact hl), map_zero, zero_mul, mul_zero]]
    simp only [(he _).2, Equiv.apply_symm_apply, DegreeShiftBlock, of_apply]
  have Rr : (DegreeZeroRowBlock Y e b * IdempotentShiftBlock ε X e) i w = ∑ a, ∑ w', Y (b i) (e.symm (a + 1, w')) * aR p A (DegreeShiftBlock X e a w' w) := by
    rw [Matrix.mul_apply]
    simp only [IdempotentShiftBlock, of_apply, IdempotentSum, Finset.mul_sum, ← mul_assoc, Bm_mul_idempotent G.per.idem G.y (fun i => (he i).1) en]
    rw [Finset.sum_comm]
  rw [mul_diagonal, Rr, map_apply, L, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun w' _ => by ring
theorem Bm_mul_Qm_eq_smul_one (G : IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y) (he : ∀ i, γ i = (e i).1) (en : Enu gr b) {Q}
    (hQ : Y * Q = iR p A (mu p) ^ 1 • 1) : DegreeZeroRowBlock Y e b * DegreeZeroColumnBlock ε Q e b = iR p A (mu p) ^ 1 • 1 := by
  refine Matrix.ext fun i i' => ?_
  have := congrFun (congrFun hQ (b i)) (b i')
  rw [Matrix.mul_apply, sum_eq_sum_sum_graded (e := e)] at this
  rw [Matrix.mul_apply]
  simp only [DegreeZeroColumnBlock, of_apply, Finset.mul_sum, ← mul_assoc, Bm_mul_idempotent G.per.idem G.y he en]
  rw [Finset.sum_comm, this]
  simp [Matrix.smul_apply, Matrix.one_apply, en.1.eq_iff]
theorem exists_galois_mul_map_Bm_eq_add_smul (en : Enu gr b) (w : GrW d gr W) {g : PadicHodge.Γ p} (hg : d g = 0)
    {Z : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)}
    (hW : (W g).val.map (aR p A) * Y.map (mσ A g).R = Y * (1 + iR p A (mu p) ^ (p - 1) • Z)) :
    ∃ E, ((W g).val.submatrix b b).map (aR p A) * (DegreeZeroRowBlock Y e b).map (gR A g) = DegreeZeroRowBlock Y e b + iR p A (mu p) ^ (p - 1) • E := by
  refine ⟨of fun i w => ∑ a, (Y * Z) (b i) (e.symm (a, w)), Matrix.ext fun i v => ?_⟩
  have gb : ∀ i, gr (b i) = 0 := fun i => (en.2 _).2 ⟨i, rfl⟩
  have hE : ∀ a, ∑ i', aR p A ((W g).val (b i) (b i')) * gR A g (Y (b i') (e.symm (a, v))) =
      Y (b i) (e.symm (a, v)) + iR p A (mu p) ^ (p - 1) * (Y * Z) (b i) (e.symm (a, v)) := fun a => by
    have := congrFun (congrFun hW (b i)) (e.symm (a, v))
    rw [Matrix.mul_apply, sum_eq_sum_degree_zero en _ fun l hl => by
      rw [map_apply, w g (b i) l (fun q => hl (by rw [gb, hg] at q; simpa using q.symm)), map_zero, zero_mul],
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at this
    exact this
  rw [Matrix.mul_apply]
  simp only [DegreeZeroRowBlock, map_apply, submatrix_apply, of_apply, map_sum, Finset.mul_sum, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => hE a
theorem blk (G : IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y) (he : ∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val) (en : Enu gr b) :
    ∃ y y' : AinfWithCoefficients p A, fR p A y = y * (IdempotentShiftBlock ε X e).det * iR p A (qt p) ∧ y * y' = iR p A (mu p) ^ 2 ∧ ∀ g, d g = 0 →
      ∃ w, aR p A ((W g).val.submatrix b b).det * gR A g y = y + iR p A (mu p) ^ (p - 1) * w := by
  obtain ⟨Q, hQ⟩ := G.fl.inv
  have m : ∀ {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) (Z : Matrix (Fin 2) (Fin 2) B),
      (Z.map f).det = f Z.det := fun f Z => by rw [RingHom.map_det, RingHom.mapMatrix_apply]
  refine ⟨(DegreeZeroRowBlock Y e b).det, (DegreeZeroColumnBlock ε Q e b).det, ?_, ?_, fun g hg => ?_⟩
  · have := congrArg Matrix.det (map_fR_Bm_eq_mul_Xm_mul_diagonal G he en)
    rw [m, det_mul, det_mul, det_diagonal, Fin.prod_univ_two] at this
    simpa using this
  · have := congrArg Matrix.det (Bm_mul_Qm_eq_smul_one G (fun i => (he i).1) en hQ)
    rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
    exact this
  · obtain ⟨Z, hZ⟩ := G.fl.gal g
    obtain ⟨E, hE⟩ := exists_galois_mul_map_Bm_eq_add_smul en G.w hg hZ
    have := congrArg Matrix.det hE
    rw [det_mul, m, m, det_fin_two (_ + _)] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
    refine ⟨DegreeZeroRowBlock Y e b 0 0 * E 1 1 + E 0 0 * DegreeZeroRowBlock Y e b 1 1 + iR p A (mu p) ^ (p - 1) * E 0 0 * E 1 1 - DegreeZeroRowBlock Y e b 0 1 * E 1 0 -
      E 0 1 * DegreeZeroRowBlock Y e b 1 0 - iR p A (mu p) ^ (p - 1) * E 0 1 * E 1 0, this.trans ?_⟩
    rw [det_fin_two]
    ring
end DerivedPatching.FlatRankTwoUnits
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
namespace DerivedPatching.FlatRankTwoUnits
open TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.t TotallyRealModularity.FontaineLaffaille.g
variable {p : ℕ} [hp : Fact p.Prime] {f N : ℕ} [NeZero f] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
  {d : PadicHodge.Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} {gr γ : Fin N → ZMod f} {X : GL (Fin N) A} {μ : Fin N → ℕ}
  {W : PadicHodge.Γ p → GL (Fin N) A} {Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)} {e : Fin N ≃ ZMod f × Fin 2} {b : Fin 2 → Fin N}
def ConjugatedDegreeZeroBlock (T : GL (Fin 2) A) (W : PadicHodge.Γ p → GL (Fin N) A) (b : Fin 2 → Fin N) (g : PadicHodge.Γ p) : Matrix (Fin 2) (Fin 2) A :=
  T.val * (W g).val.submatrix b b * T⁻¹.val
theorem isUnit_det_Xb (x : GrX γ X) (he : ∀ i, γ i = (e i).1) (a : ZMod f) : IsUnit (DegreeShiftBlock X e a).det := by
  refine Matrix.isUnit_det_of_right_inverse (B := of fun w w' => X⁻¹.val (e.symm (a, w)) (e.symm (a + 1, w')))
    (Matrix.ext fun w w' => ?_)
  have e0 : X.val * X⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have := congrFun (congrFun e0 (e.symm (a + 1, w))) (e.symm (a + 1, w'))
  rw [Matrix.mul_apply, sum_eq_sum_degree_fibre he a _ fun l hl => by
    rw [x _ l (fun q => hl (by rw [he, Equiv.apply_symm_apply] at q; exact (add_right_cancel q).symm)), zero_mul]] at this
  rw [Matrix.mul_apply]
  simp only [DegreeShiftBlock, of_apply]
  rw [this, Matrix.one_apply, Matrix.one_apply]
  simp
theorem Ev_unit (idem : CompleteOrthogonalIdempotents ε) {u : ZMod f → A} (hu : ∀ a, IsUnit (u a)) : IsUnit (IdempotentSum ε u) := by
  choose v hv using fun a => (hu a).exists_right_inv
  exact IsUnit.of_mul_eq_one (IdempotentSum ε v) (by rw [eps_mul idem, ← Ev_one idem]; simp only [hv])
theorem blk2 [Module.Finite ℤ_[p] A] (h3 : 3 ≤ p) {k : Type} [Field k] [Finite k] [Algebra ℤ_[p] k] (r : A →ₐ[ℤ_[p]] k)
    (hf : ∀ a, r a ≠ 0 → IsUnit a) (G : IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y) (he : ∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val) (en : Enu gr b)
    {s s' : AinfWithCoefficients p A} (hss : s * s' = 1) (hs : (IdempotentShiftBlock ε X e).det * fR p A s = iR p A (ww p) * s) {g : PadicHodge.Γ p} (hg : d g = 0)
    {ee : Ainf p} (hee : mu p * ee = σA g (mu p)) :
    ∃ z, aR p A ((W g).val.submatrix b b).det * iR p A ee * s - gR A g s = iR p A (mu p) ^ (p - 2) * z := by
  have : Module.Finite ℤ_[p] k := Module.Finite.of_finite
  have : Nontrivial (AinfWithCoefficients p k) := coeffInclusion_injective.nontrivial
  obtain ⟨y, y', phi, inv, gal⟩ := blk G he en
  obtain ⟨a, ha⟩ := R_inv 1 (y * s) (by
    rw [map_mul, phi, pow_one, qR, qq_eq_ww_mul_qt, map_mul]
    linear_combination (y * iR p A (qt p)) * hs)
  have a0 : r a ≠ 0 := fun z => by
    have e1 := congrArg (mx r).R ha
    have e2 := congrArg (mx r).R inv
    have e3 := congrArg (mx r).R hss
    have e4 : (mx r).R (aR p A a) = 0 := by rw [Mor.morphism_map_coeff]; change aR p k (r a) = 0; rw [z, map_zero]
    simp only [map_mul, map_pow, map_one, e4, mul_zero] at e1 e2 e3
    refine nonZeroDivisors.ne_zero (mu_pow_mem_nonZeroDivisors (p := p) (A := k) 2) ?_
    have e5 : (mx r).R (iR p A (mu p)) = μR p k := Mor.morphism_map_ainf _ _
    rw [e5] at e2
    rw [← e2]
    linear_combination (-(mx r).R y * (mx r).R y') * e3 + ((mx r).R y' * (mx r).R s') * e1
  obtain ⟨a', ha'⟩ := (hf a a0).exists_right_inv
  obtain ⟨w, hw⟩ := gal g hg
  exact weight_one_period_congruence h3 hss ha' (by rw [ha, pow_one]) hw hee
theorem exists_triangular_form₂ (hA : IsFiniteLocalPadicAlgebra p A) (h0 : (p : A) = 0) (h11 : 11 ≤ p) {k : Type} [Field k] [Finite k] [Algebra ℤ_[p] k]
    (r : A →ₐ[ℤ_[p]] k) (hf : ∀ a, r a ≠ 0 → IsUnit a) (hsur : Function.Surjective d) (hI : ∀ g, Deg g 0 0 → d g = 0)
    (G : IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y) (he : ∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val) (en : Enu gr b)
    (hx : ∀ a, IsUnit (weightZeroEntry X e a)) :
    ∃ (T : GL (Fin 2) A) (X₁ : GL (Fin f) A) (α : PadicHodge.Γ p → GL (Fin f) A) (Y₁ : Matrix (Fin f) (Fin f) (AinfWithCoefficients p A)),
      X₁.val = CyclicShiftMatrix₄ (weightZeroEntry X e) ∧ IsFontaineLaffaille (p := p) 0 X₁ (fun _ => 0) α Y₁ ∧ (∀ g, d g = 0 → ConjugatedDegreeZeroBlock T W b g 1 0 = 0) ∧
      (∀ g, Deg g 0 0 → ConjugatedDegreeZeroBlock T W b g 0 0 = 1) ∧
      ∀ S : Subring A, (∀ g, d g = 0 → ConjugatedDegreeZeroBlock T W b g 0 0 ∈ S) → ∀ g, (α g).val.det ∈ S := by
  have := hA.1
  have : Module.Finite ℤ_[p] k := Module.Finite.of_finite
  obtain ⟨X₁, α, Y₁, u, R, c, hX, F₁, ec, ic⟩ := sub hA h0 h11 G he hx
  obtain ⟨Q₁, hQ⟩ := F₁.inv
  rw [pow_zero, one_smul] at hQ
  have hU : ∀ l j, γ l ≠ zt f j → SubobjectInclusionMatrix e u l j = 0 := fun l j h => if_neg fun z => h (by rw [(he l).1, z])
  have mi : ∀ i i', gr i = 0 → gr i' = 0 → ∀ j j', c i j * c i' j' = c i j' * c i' j := fun i i' hi hi' j j' =>
    minor G.per.idem G.y hU (by omega) hQ ec hi hi' j j'
  obtain ⟨i₀, j₀, hi, hr⟩ := exists_ne_zero_on_degree_zero_block hsur r G.w G.fl ec ic (i₁ := e.symm (zt f ((zt f).symm 0), 0)) (j₁ := (zt f).symm 0)
    (by simp [SubobjectInclusionMatrix])
  have ut := hf _ hr
  obtain ⟨T, τ, hτ, hl⟩ := line en G.w ic mi hi ut
  refine ⟨T, X₁, α, Y₁, hX, F₁, fun g hg => (hl g hg).1, fun g dg => ?_, fun S hS g => ?_⟩
  · have := (hl g (hI g dg)).2 j₀
    rw [trivial_on_inertia_of_weight_zero h0 F₁ dg, Units.val_one, vecMul_one] at this
    change c i₀ j₀ = ConjugatedDegreeZeroBlock T W b g 0 0 * c i₀ j₀ at this
    obtain ⟨w, hw⟩ := ut.exists_right_inv
    linear_combination (-w) * this - (ConjugatedDegreeZeroBlock T W b g 0 0 - 1) * hw
  · obtain ⟨hom, -, -⟩ := (fLex p f 0 A X₁ (fun _ => 0) hA (by omega) fun _ => le_rfl).2.1 _ _ F₁
    choose s hs using hsur
    have hQ' : Y₁.map (mx r).R * Q₁.map (mx r).R = 1 := by
      rw [← Matrix.map_mul, hQ]; exact Matrix.map_one _ (map_zero _) (map_one _)
    have inj : ∀ x, (c.map r.toRingHom) *ᵥ x = 0 → x = 0 := fun x hx =>
      cInj (W := BreuilKisin.psh r.toRingHom W) (AinfFrobeniusEquations.IsFontaineLaffaille.map r G.fl) hQ' (mor_red r ec) (fun j => ⟨e.symm (zt f j, 0), fun j' => by
        by_cases z : j' = j
        · simp [SubobjectInclusionMatrix, z]
        · simp [SubobjectInclusionMatrix, z, (zt f).injective.eq_iff, Ne.symm z]⟩) (by omega) hx
    exact det_mem G.per.add S (fun g h => hom g trivial h trivial) hs (Λ := fun g => ConjugatedDegreeZeroBlock T W b g 0 0)
      (fun g hg => funext fun j => (hl g hg).2 j) hS (Th_unit r.toRingHom hf en G.w ic hs hτ inj) g
end DerivedPatching.FlatRankTwoUnits
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TrivSqZeroExt
noncomputable section
namespace DerivedPatching.FlatRankTwoUnits
open TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.t TotallyRealModularity.FontaineLaffaille.g
variable {p : ℕ} [hp : Fact p.Prime] {f N : ℕ} [NeZero f] {k : Type} [Field k]
def dd (γ : Fin N → ZMod f) (μ : Fin N → ℕ) (j : Fin N) : DualNumber k :=
  if γ j = 0 then (if μ j = 0 then 1 + DualNumber.eps else 1 - DualNumber.eps) else 1
theorem auxiliaryMap_fst (γ : Fin N → ZMod f) (μ : Fin N → ℕ) (j : Fin N) : (dd (k := k) γ μ j).fst = 1 := by
  simp only [dd]
  split_ifs <;> simp
variable [Finite k] [Algebra ℤ_[p] k]
def DeformedMatrix (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℤ_[p] k] (X : GL (Fin N) k) (γ : Fin N → ZMod f) (μ : Fin N → ℕ) :
    GL (Fin N) (DualNumber k) := GeneralLinearGroup.map (iD p k).toRingHom X *
  GeneralLinearGroup.mk'' (diagonal (dd γ μ)) (by
    rw [det_diagonal, isUnit_iff_isUnit_fst, show (∏ i, dd (k := k) γ μ i).fst = ∏ i, (dd (k := k) γ μ i).fst from
      map_prod (fstHom k k k) _ _]
    simp [auxiliaryMap_fst])
theorem XD_entry_eq_inl_mul_dd (X : GL (Fin N) k) (γ : Fin N → ZMod f) (μ : Fin N → ℕ) (i j : Fin N) :
    (DeformedMatrix p X γ μ).val i j = inl (X.val i j) * dd γ μ j := by
  change ((X.val.map (iD p k).toRingHom) * diagonal (dd γ μ) : Matrix (Fin N) (Fin N) (DualNumber k)) i j = _
  rw [mul_diagonal]; rfl
variable {d : PadicHodge.Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p k} {gr γ : Fin N → ZMod f} {X : GL (Fin N) k} {μ : Fin N → ℕ}
  {W : PadicHodge.Γ p → GL (Fin N) k} {Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p k)} {e : Fin N ≃ ZMod f × Fin 2} {b : Fin 2 → Fin N}
theorem map_fst_deformedMatrix : GeneralLinearGroup.map (fD p k).toRingHom (DeformedMatrix p X γ μ) = X := Units.ext (Matrix.ext fun i j => by
  change ((DeformedMatrix p X γ μ).val i j).fst = _
  rw [XD_entry_eq_inl_mul_dd, fst_mul, fst_inl, auxiliaryMap_fst, mul_one])
theorem XD_entry_eq_zero_of_degree_ne (x : GrX γ X) (i j : Fin N) (h : γ i ≠ γ j + 1) : (DeformedMatrix p X γ μ).val i j = 0 := by
  have e := XD_entry_eq_inl_mul_dd (p := p) X γ μ i j
  rw [x i j h] at e
  exact e.trans (by simp)
theorem exists_dual_number_deformation (h11 : 11 ≤ p) (G : IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y) :
    ∃ WD YD, IsGradedFontaineLaffaille 1 d (fun a => (mx (iD p k)).R (ε a)) gr γ (DeformedMatrix p X γ μ) μ WD YD ∧ BreuilKisin.psh (fD p k).toRingHom WD = W := by
  have : Finite (DualNumber k) := inferInstanceAs (Finite (k × k))
  have fin : Module.Finite ℤ_[p] (DualNumber k) := Module.Finite.of_finite
  have hA : IsFiniteLocalPadicAlgebra p (DualNumber k) := ⟨fin, inferInstance⟩
  obtain ⟨εD, hε⟩ : ∃ εD : ZMod f → AinfWithCoefficients p (DualNumber k), εD = fun a => (mx (iD p k)).R (ε a) := ⟨_, rfl⟩
  have P : Per d εD := hε ▸ (TotallyRealModularity.FontaineLaffaille.eps p).2 f k _ (iD p k) d ε G.per
  have e0 : (fun a => (mx (fD p k)).R (εD a)) = ε := funext fun a => by
    rw [hε, mx_R_mx_R_eq_comp, show (fD p k).comp (iD p k) = AlgHom.id ℤ_[p] k from AlgHom.ext fun _ => rfl, mx_id_R_apply]
  have G0 : IsGradedFontaineLaffaille 1 d (fun a => (mx (fD p k)).R (εD a)) gr γ (GeneralLinearGroup.map (fD p k).toRingHom (DeformedMatrix p X γ μ)) μ W Y := by
    rw [e0, map_fst_deformedMatrix]; exact G
  obtain ⟨W', Y', G', hW, -⟩ := (gr1 p f N 1 (DualNumber k) k (fD p k) d εD gr γ (DeformedMatrix p X γ μ) μ hA (by omega)).2
    (fun a => ⟨inl a, rfl⟩) inferInstance P (XD_entry_eq_zero_of_degree_ne G.x) W Y G0
  rw [← hε]
  exact ⟨W', Y', G', hW⟩
theorem delta (h11 : 11 ≤ p) (hI : ∀ g, Deg g 0 0 → d g = 0) (G : IsGradedFontaineLaffaille 1 d ε gr γ X μ W Y)
    (he : ∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val) (en : Enu gr b) {WD YD}
    (GD : IsGradedFontaineLaffaille 1 d (fun a => (mx (iD p k)).R (ε a)) gr γ (DeformedMatrix p X γ μ) μ WD YD) :
    (∀ g, d g = 0 → ((WD g).val.submatrix b b).det = inl ((W g).val.submatrix b b).det) ∧
    ∀ g, Deg g 0 0 → ((W g).val.submatrix b b).det * cy p k g = 1 := by
  have : Finite (DualNumber k) := inferInstanceAs (Finite (k × k))
  have : Module.Finite ℤ_[p] (DualNumber k) := Module.Finite.of_finite
  have : Module.Finite ℤ_[p] k := Module.Finite.of_finite
  have : Nontrivial (AinfWithCoefficients p k) := coeffInclusion_injective.nontrivial
  have hp0 : (p : k) = 0 := FB.p_zero
  have hd : IsUnit (IdempotentShiftBlock ε X e).det := by
    rw [det_Xm_eq_Ev_det_Xb G.per.idem]
    exact Ev_unit G.per.idem (isUnit_det_Xb G.x fun i => (he i).1)
  obtain ⟨dI, hdI⟩ := hd.exists_right_inv
  have hu : IsUnit (dI * iR p k (ww p)) :=
    (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hdI)).mul (isUnit_ww.map _)
  obtain ⟨s0, hs0⟩ := Fr.lang_unit hu.unit
  obtain ⟨s, hs⟩ : ∃ s : AinfWithCoefficients p k, s = s0 := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s' : AinfWithCoefficients p k, s' = ((s0⁻¹ : (AinfWithCoefficients p k)ˣ) : AinfWithCoefficients p k) := ⟨_, rfl⟩
  have hss : s * s' = 1 := by rw [hs, hs', Units.mul_inv]
  have hf : (IdempotentShiftBlock ε X e).det * fR p k s = iR p k (ww p) * s := by
    rw [hs, hs0, IsUnit.unit_spec]
    linear_combination (s0 * iR p k (ww p) : AinfWithCoefficients p k) * hdI
  obtain ⟨sD, hsD⟩ : ∃ sD, sD = (mx (iD p k)).R s := ⟨_, rfl⟩
  obtain ⟨sD', hsD'⟩ : ∃ sD', sD' = (mx (iD p k)).R s' := ⟨_, rfl⟩
  have hssD : sD * sD' = 1 := by rw [hsD, hsD', ← map_mul, hss, map_one]
  have dD : (IdempotentShiftBlock (fun a => (mx (iD p k)).R (ε a)) (DeformedMatrix p X γ μ) e).det = (mx (iD p k)).R (IdempotentShiftBlock ε X e).det := by
    rw [det_Xm_eq_Ev_det_Xb GD.per.idem, det_Xm_eq_Ev_det_Xb G.per.idem]
    simp only [IdempotentSum, map_sum, map_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Mor.morphism_map_coeff]
    congr 2
    have c01 : dd (k := k) γ μ (e.symm (a, 0)) * dd γ μ (e.symm (a, 1)) = 1 := by
      by_cases z : a = 0
      · simp only [dd, (he _).1, (he _).2, Equiv.apply_symm_apply, z, if_true]
        simp
        ext <;> simp
      · simp [dd, (he _).1, z]
    change _ = inl (DegreeShiftBlock X e a).det
    rw [det_fin_two, det_fin_two]
    simp only [DegreeShiftBlock, of_apply, XD_entry_eq_inl_mul_dd, inl_sub, inl_mul]
    linear_combination (inl (X.val (e.symm (a + 1, 0)) (e.symm (a, 0))) * inl (X.val (e.symm (a + 1, 1)) (e.symm (a, 1))) -
      inl (X.val (e.symm (a + 1, 0)) (e.symm (a, 1))) * inl (X.val (e.symm (a + 1, 1)) (e.symm (a, 0)))) * c01
  have hfD : (IdempotentShiftBlock (fun a => (mx (iD p k)).R (ε a)) (DeformedMatrix p X γ μ) e).det * fR p (DualNumber k) sD =
      iR p (DualNumber k) (ww p) * sD := by
    rw [dD, hsD, show fR p (DualNumber k) ((mx (iD p k)).R s) = (mx (iD p k)).R (fR p k s) from (mx_R_comm_frobenius _ _).symm, ← map_mul, hf,
      map_mul, Mor.morphism_map_ainf]; rfl
  have key := fun g (hg : d g = 0) ee (hee : mu p * ee = σA g (mu p)) =>
    blk2 (by omega) (AlgHom.id ℤ_[p] k) (fun a h => isUnit_iff_ne_zero.2 h) G he en hss hf hg hee
  refine ⟨fun g hg => ?_, fun g dg => ?_⟩
  · obtain ⟨u', hu'⟩ := σ_mu (p := p) g
    obtain ⟨z, hz⟩ := key g hg _ hu'
    obtain ⟨zD, hzD⟩ := blk2 (by omega) (fD p k) (fun a h => isUnit_iff_isUnit_fst.2 (Ne.isUnit h)) GD he en hssD hfD hg hu'
    have hz' := congrArg (mx (iD p k)).R hz
    simp only [map_sub, map_mul, map_pow, Mor.morphism_map_coeff, Mor.morphism_map_ainf, mx_R_comm_galois, ← hsD] at hz'
    have hz2 : aR p (DualNumber k) (inl ((W g).val.submatrix b b).det) * iR p (DualNumber k) (u' : Ainf p) * sD -
        gR (DualNumber k) g sD = iR p (DualNumber k) (mu p) ^ (p - 2) * (mx (iD p k)).R z := hz'
    obtain ⟨v, hv⟩ := (show IsUnit (iR p (DualNumber k) (u' : Ainf p)) from (u'.isUnit).map _).exists_right_inv
    refine sub_eq_zero.1 (eq_zero_of_aR_eq_mu_mul _ (iR p _ (mu p) ^ (p - 3) * ((zD - (mx (iD p k)).R z) * (v * sD'))) ?_)
    rw [map_sub, ← mul_assoc, ← pow_succ', show p - 3 + 1 = p - 2 by omega]
    linear_combination (v * sD') * (hzD - hz2) - (aR p (DualNumber k) ((WD g).val.submatrix b b).det -
      aR p (DualNumber k) (inl ((W g).val.submatrix b b).det)) * (sD * sD' * hv + hssD)
  · obtain ⟨u', hu'⟩ := σ_mu (p := p) g
    obtain ⟨z, hz⟩ := key g (hI g dg) _ hu'
    have C := congrArg (Fr.PiR p k) hz
    simp only [map_sub, map_mul, map_pow, Fr.pi_apply_coeff_inclusion, Fr.Pi_e hp0 g hu', Fr.Pi_mu hp0, Fr.Pi_g hp0 dg,
      zero_pow (show p - 2 ≠ 0 by omega), zero_mul] at C
    rw [← map_mul, sub_eq_zero] at C
    have u1 : IsUnit (Fr.PiR p k s) := (IsUnit.of_mul_eq_one s' hss).map _
    have C' : aR p k (((W g).val.submatrix b b).det * cy p k g) = aR p k 1 := by
      rw [map_one]; exact u1.mul_left_inj.1 (by rw [one_mul]; exact C)
    exact coeffInclusion_injective C'
end DerivedPatching.FlatRankTwoUnits
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TrivSqZeroExt
noncomputable section
namespace DerivedPatching.FlatRankTwoUnits
open TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.t TotallyRealModularity.FontaineLaffaille.g
variable {p : ℕ} [hp : Fact p.Prime] {f N : ℕ} [NeZero f]
section
variable {A : Type} [CommRing A] {d : PadicHodge.Γ p → ZMod f} {gr : Fin N → ZMod f} {W : PadicHodge.Γ p → GL (Fin N) A} {b : Fin 2 → Fin N}
omit [NeZero f] in
theorem conjugatedDegreeZeroBlock_mul (en : Enu gr b) (w : GrW d gr W) (T : GL (Fin 2) A) (hom : ∀ g h, W (g * h) = W g * W h) {g h : PadicHodge.Γ p}
    (hg : d g = 0) : ConjugatedDegreeZeroBlock T W b (g * h) = ConjugatedDegreeZeroBlock T W b g * ConjugatedDegreeZeroBlock T W b h := by
  · have e : (W (g * h)).val.submatrix b b = (W g).val.submatrix b b * (W h).val.submatrix b b :=
      Matrix.ext fun i j => by
        rw [hom, Units.val_mul, submatrix_apply, Matrix.mul_apply, sum_eq_sum_degree_zero en _ fun l hl => by
          rw [w g (b i) l (fun q => hl (by
            rw [(en.2 _).2 ⟨i, rfl⟩, hg] at q; simpa using q.symm)), zero_mul], Matrix.mul_apply]
        rfl
    have t : T⁻¹.val * T.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp only [ConjugatedDegreeZeroBlock]
    rw [e]
    calc _ = T.val * (W g).val.submatrix b b * 1 * (W h).val.submatrix b b * T⁻¹.val := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [← t]; simp only [Matrix.mul_assoc]
end
variable {k : Type} [Field k] [Finite k] [Algebra ℤ_[p] k]
theorem nonconst (h11 : 11 ≤ p) {X₁ : GL (Fin f) (DualNumber k)} {α Y₁} (F₁ : IsFontaineLaffaille (p := p) 0 X₁ (fun _ => 0) α Y₁)
    (hd : ∀ g, ((α g).val.det).snd = 0) : (X₁.val.det).snd = 0 := by
  have : Finite (DualNumber k) := inferInstanceAs (Finite (k × k))
  have fin : Module.Finite ℤ_[p] (DualNumber k) := Module.Finite.of_finite
  have p0 : (p : DualNumber k) = 0 := by rw [← map_natCast (iD p k), FB.p_zero, map_zero]
  have G : IsFontaineLaffaille (p := p) 0 (sc (GeneralLinearGroup.det X₁)) (fun _ => 0) (fun g => sc (GeneralLinearGroup.det (α g)))
      (Matrix.of fun _ _ => Y₁.det) := by
    simpa only [mul_zero, Finset.sum_const_zero] using isFontaineLaffaille_det F₁
  have G₁ := AinfFrobeniusEquations.IsFontaineLaffaille.map (iD p k) (AinfFrobeniusEquations.IsFontaineLaffaille.map (fD p k) G)
  rw [show BreuilKisin.psh (iD p k).toRingHom (BreuilKisin.psh (fD p k).toRingHom fun g => sc (GeneralLinearGroup.det (α g))) =
      fun g => sc (GeneralLinearGroup.det (α g)) from funext fun g => Units.ext (ext1
    (TrivSqZeroExt.ext rfl (by
      rw [sc_val, GeneralLinearGroup.val_det_apply, hd g]; rfl)))] at G₁
  have e : (sc (GeneralLinearGroup.det X₁)).val 0 0 = inl ((sc (GeneralLinearGroup.det X₁)).val 0 0).fst :=
    rig p0 (by omega) G G₁
  rw [sc_val, GeneralLinearGroup.val_det_apply] at e
  simpa using congrArg snd e
end DerivedPatching.FlatRankTwoUnits
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TrivSqZeroExt
noncomputable section
namespace DerivedPatching.FlatRankTwoUnits
open TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.t TotallyRealModularity.FontaineLaffaille.g
variable {p : ℕ} [hp : Fact p.Prime] {f N : ℕ} [NeZero f] {k : Type} [Field k] [Finite k] [Algebra ℤ_[p] k] {γ : Fin N → ZMod f}
  {X : GL (Fin N) k} {μ : Fin N → ℕ} {e : Fin N ≃ ZMod f × Fin 2}
theorem xd_apply_XD (he : ∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val) (a : ZMod f) :
    weightZeroEntry (A := DualNumber k) (DeformedMatrix p X γ μ) e a = iD p k (weightZeroEntry X e a) * (if a = 0 then 1 + DualNumber.eps else 1) := by
  have e1 : dd (k := k) γ μ (e.symm (a, 0)) = if a = 0 then 1 + DualNumber.eps else 1 := by
    simp [dd, (he _).1, (he _).2]
  rw [weightZeroEntry, XD_entry_eq_inl_mul_dd, e1]; rfl
theorem det_snd (he : ∀ i, γ i = (e i).1 ∧ μ i = (e i).2.val) (hx : ∀ a, weightZeroEntry X e a ≠ 0) :
    ((CyclicShiftMatrix₄ (weightZeroEntry (A := DualNumber k) (DeformedMatrix p X γ μ) e)).det).snd ≠ 0 := by
  have e1 : ∏ a, weightZeroEntry (A := DualNumber k) (DeformedMatrix p X γ μ) e a = iD p k (∏ a, weightZeroEntry X e a) * (1 + DualNumber.eps) := by
    simp only [xd_apply_XD he]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', map_prod]
    simp
  have s0 : ((Equiv.Perm.sign (auxiliaryTransform f) : ℤ) : k) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (auxiliaryTransform f)) with z | z <;> simp [z]
  rw [det_Xf_eq_sign_mul_prod, e1, ← map_intCast (iD p k), ← mul_assoc, ← map_mul]
  change (inl _ * (1 + DualNumber.eps) : DualNumber k).snd ≠ 0
  simpa using ⟨s0, Finset.prod_ne_zero_iff.2 fun a _ => hx a⟩
end DerivedPatching.FlatRankTwoUnits
namespace DerivedPatching.FlatRankTwoStatements
open TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.t TotallyRealModularity.FontaineLaffaille.g DerivedPatching.FlatRankTwoUnits
theorem gTriM (p : ℕ) [hp : Fact p.Prime] : OrdinaryCaseUnitClass p := by
  intro f N _ k _ _ _ _ d ε gr γ X μ W Y e b σ h11 hsur hI G he en bk hx
  have : Finite (DualNumber k) := inferInstanceAs (Finite (k × k))
  have fin : Module.Finite ℤ_[p] (DualNumber k) := Module.Finite.of_finite
  have hA : IsFiniteLocalPadicAlgebra p (DualNumber k) := ⟨fin, inferInstance⟩
  have p0 : (p : DualNumber k) = 0 := by rw [← map_natCast (iD p k), FB.p_zero, map_zero]
  have hf : ∀ a, fD p k a ≠ 0 → IsUnit a := fun a h => isUnit_iff_isUnit_fst.2 (Ne.isUnit h)
  obtain ⟨WD, YD, GD, hW⟩ := exists_dual_number_deformation h11 G
  have hxD : ∀ a, IsUnit (weightZeroEntry (A := DualNumber k) (DeformedMatrix p X γ μ) e a) := fun a => hf _ (by
    change ((DeformedMatrix p X γ μ).val _ _).fst ≠ 0
    rw [XD_entry_eq_inl_mul_dd, fst_mul, fst_inl, auxiliaryMap_fst, mul_one]
    exact hx a)
  obtain ⟨T, X₁, α, Y₁, hX, F₁, h10, h00, hS⟩ := exists_triangular_form₂ hA p0 h11 (fD p k) hf hsur hI GD he en hxD
  obtain ⟨dE, dC⟩ := delta h11 hI G he en GD
  obtain ⟨homW, cts, -⟩ := (fLex p N 1 (DualNumber k) (DeformedMatrix p X γ μ) μ hA (by omega) GD.fl.le).2.1 _ _ GD.fl
  have hom : ∀ g h, WD (g * h) = WD g * WD h := fun g h => homW g trivial h trivial
  obtain ⟨U, hU, hu⟩ := cts 1
  have add := G.per.add
  have d1 : d 1 = 0 := by simpa using add 1 1
  have dinv : ∀ g, d g = 0 → d g⁻¹ = 0 := fun g hg => by
    have := add g⁻¹ g
    rwa [inv_mul_cancel, d1, hg, add_zero, eq_comm] at this
  obtain ⟨R, hR⟩ : ∃ R, R = ConjugatedDegreeZeroBlock T WD b := ⟨_, rfl⟩
  rw [← hR] at h10 h00 hS
  have Rm : ∀ g h, d g = 0 → d h = 0 → R (g * h) = R g * R h := fun g h hg hh => by
    rw [hR]; exact conjugatedDegreeZeroBlock_mul en GD.w T hom hg
  have R1g : ∀ g, WD g = 1 → R g = 1 := fun g z => by
    rw [hR, ConjugatedDegreeZeroBlock, z, Units.val_one, submatrix_one _ en.1, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have R1 : R 1 = 1 := R1g 1 (by simpa using hom 1 1)
  obtain ⟨w, hwd⟩ : ∃ w : PadicHodge.Γ p → DualNumber k, w = fun g => R g⁻¹ 1 1 := ⟨_, rfl⟩
  have hw : ∀ g, d g = 0 → R g 1 1 * w g = 1 := fun g hg => by
    have := congrFun (congrFun (Rm g g⁻¹ hg (dinv g hg)) 1) 1
    rw [mul_inv_cancel, R1, Matrix.mul_apply, Fin.sum_univ_two, h10 g hg, zero_mul, zero_add, one_apply_eq] at this
    rw [hwd]; exact this.symm
  have m : ∀ g h i, d g = 0 → d h = 0 → R (g * h) i 1 = R g i 0 * R h 0 1 + R g i 1 * R h 1 1 := fun g h i hg hh => by
    rw [Rm g h hg hh, Matrix.mul_apply, Fin.sum_univ_two]
  have dmul : ∀ g h, d g = 0 → d h = 0 → d (g * h) = 0 := fun g h hg hh => by rw [add, hg, hh, add_zero]
  have wm : ∀ g h, d g = 0 → d h = 0 → w (g * h) = w g * w h := fun g h hg hh => by
    have a := hw (g * h) (dmul g h hg hh)
    rw [m g h 1 hg hh, h10 g hg, zero_mul, zero_add] at a
    linear_combination (w g * w h) * a - w (g * h) * (R h 1 1 * w h) * hw g hg - w (g * h) * hw h hh
  have ec : ∀ g, algebraMap (ZMod p) (DualNumber k) (h.ce g) = inl (cy p k g) := fun g =>
    congrArg inl (h.alg_eq (k := k) _).symm
  have c0 : ∀ g, cy p k g ≠ 0 := fun g => ((Units.isUnit _).map (algebraMap ℤ_[p] k)).ne_zero
  have ci : ∀ g, (inl (cy p k g) * inl (cy p k g)⁻¹ : DualNumber k) = 1 := fun g => by
    rw [inl_mul_inl, mul_inv_cancel₀ (c0 g), inl_one]
  have detR : ∀ g, d g = 0 → R g 0 0 * R g 1 1 = inl ((W g).val.submatrix b b).det := fun g hg => by
    have e2 : (R g).det = ((WD g).val.submatrix b b).det := by rw [hR]; exact det_units_conj T _
    rw [det_fin_two, h10 g hg, mul_zero, sub_zero, dE g hg] at e2
    exact e2
  have dc : ∀ g, Deg g 0 0 → R g 1 1 * inl (cy p k g) = 1 := fun g dg => by
    have a := detR g (hI g dg)
    rw [h00 g dg, one_mul] at a
    rw [a, inl_mul_inl, dC g dg, inl_one]
  let c : GL (Fin 2) k := GeneralLinearGroup.map (fD p k).toRingHom T
  have hc : ∀ g, d g = 0 → ∀ i j, (c * σ g * c⁻¹).val i j = (R g i j).fst := fun g hg i j => by
    have b1 : (σ g).val = ((WD g).val.submatrix b b).map (fD p k).toRingHom := by rw [bk g hg, ← hW]; rfl
    have b2 : (c⁻¹).val = T⁻¹.val.map (fD p k).toRingHom := by rw [← map_inv]; rfl
    have b3 : c.val = T.val.map (fD p k).toRingHom := rfl
    rw [Units.val_mul, Units.val_mul, b1, b2, b3, ← Matrix.map_mul, ← Matrix.map_mul, hR]; rfl
  obtain ⟨f₀, hf₀, hne⟩ : ∃ f₀, d f₀ = 0 ∧ 1 - R f₀ 0 0 * w f₀ * inl (cy p k f₀)⁻¹ ≠ 0 := by
    by_contra! hn
    have r00 : ∀ g, d g = 0 → (R g 0 0).snd = 0 := fun g hg => by
      have a : R g 0 0 * R g 0 0 = inl (((W g).val.submatrix b b).det * cy p k g) := by
        rw [← inl_mul_inl, ← detR g hg]
        linear_combination -R g 0 0 * R g 1 1 * inl (cy p k g) * hn g hg -
          R g 0 0 ^ 2 * (R g 1 1 * w g) * ci g - R g 0 0 ^ 2 * hw g hg
      have b0 : (R g 0 0).fst ≠ 0 := fun z => by
        have := congrFun (congrFun (Rm g g⁻¹ hg (dinv g hg)) 0) 0
        rw [mul_inv_cancel, R1, Matrix.mul_apply, Fin.sum_univ_two, h10 g⁻¹ (dinv g hg), mul_zero, add_zero, one_apply_eq] at this
        have := congrArg fst this
        simp [z] at this
      have t : (2 : k) ≠ 0 := fun t => by
        have u : IsUnit ((2 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
          ((Nat.coprime_primes hp.out Nat.prime_two).2 (by omega)))
        exact (u.map (algebraMap ℤ_[p] k)).ne_zero (by rw [map_natCast, Nat.cast_ofNat, t])
      have a' := congrArg snd a
      rw [DualNumber.snd_mul, snd_inl] at a'
      by_contra z
      exact mul_ne_zero t (mul_ne_zero b0 z) (by linear_combination a')
    have hdS := hS (iD p k).toRingHom.range fun g hg => ⟨(R g 0 0).fst, TrivSqZeroExt.ext rfl (by
      change (0 : k) = _; exact (r00 g hg).symm)⟩
    have hd : ∀ g, ((α g).val.det).snd = 0 := fun g => by
      obtain ⟨z, hz⟩ := hdS g
      rw [← hz]; rfl
    have := nonconst h11 F₁ hd
    rw [hX] at this
    exact det_snd he hx this
  obtain ⟨e', he'⟩ := ex_e hne
  refine ⟨c, fun g hg => by rw [hc g hg, h10 g hg, fst_zero], fun g dg => ⟨by rw [hc g (hI g dg), h00 g dg, fst_one], ?_⟩,
    fun t => ?_⟩
  · rw [hc g (hI g dg), mul_comm]; simpa using congrArg fst (dc g dg)
  let S : Subgroup (PadicHodge.Γ p) :=
    { carrier := {g | d g = 0}
      mul_mem' := fun {a b} ha hb => dmul a b ha hb
      one_mem' := d1
      inv_mem' := fun {g} h => dinv g h }
  have key := unitS (χ := fun g => R g 0 0 * w g * inl (cy p k g)⁻¹) (C := fun g => R g 0 1 * w g) S (fun g dg => hI g dg)
    (fun g dg => by
      beta_reduce
      rw [h00 g dg]
      linear_combination ci g + inl (cy p k g)⁻¹ * inl (cy p k g) * hw g (hI g dg) - inl (cy p k g)⁻¹ * w g * dc g dg)
    (fun g hg h hh => by
      rw [m g h 0 hg hh, wm g h hg hh, ec]
      linear_combination (R g 0 1 * w g) * hw h hh - R g 0 0 * w g * R h 0 1 * w h * ci g)
    U hU (fun g a => by
      have : WD g = 1 := Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => by simpa [p0] using hu g a trivial i j))
      rw [R1g g this]; simp)
    (t ∘ₗ (sndHom k k).toAddMonoidHom.toZModLinearMap p ∘ₗ LinearMap.mulLeft (ZMod p) e') (f := f₀) hf₀
  refine un1_congr (fun g dg => ?_) key
  change t (e' * ((1 - R f₀ 0 0 * w f₀ * inl (cy p k f₀)⁻¹) * (R g 0 1 * w g))).snd =
    t ((c * σ g * c⁻¹).val 0 1 / (c * σ g * c⁻¹).val 1 1)
  rw [← mul_assoc, he', hc g (hI g dg), hc g (hI g dg), div_eq_mul_inv,
    ← eq_inv_of_mul_eq_one_right (b := (w g).fst) (by simpa using congrArg fst (hw g (hI g dg)))]
  simp
end DerivedPatching.FlatRankTwoStatements
end
end
