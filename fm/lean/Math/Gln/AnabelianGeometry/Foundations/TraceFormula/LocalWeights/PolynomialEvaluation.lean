import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
noncomputable section
open Classical Polynomial Matrix Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE

section
variable {F F' D : Type} [Field F] [Field F'] [CommRing D] [Algebra F F'] [Algebra F D] [Algebra F' D] [IsScalarTower F F' D]

theorem aeval_mul_mem_of_mul_mem (W : Submodule F' D) {z : D} (hz : ∀ w ∈ W, z * w ∈ W) (Q : F[X]) : ∀ w ∈ W, aeval z Q * w ∈ W := by
  induction Q using Polynomial.induction_on with
  | C a => intro w hw; rw [aeval_C, ← Algebra.smul_def]; exact W.smul_of_tower_mem a hw
  | add a b ha hb => intro w hw; rw [map_add, add_mul]; exact add_mem (ha w hw) (hb w hw)
  | monomial n a ih => intro w hw; rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_assoc]; exact ih _ (hz w hw)

theorem exists_aeval_eq_one_add_add_of_sq_mem {E : F[X]} (h0 : E.coeff 0 = 1) (h1 : E.coeff 1 = 1) (W : Submodule F' D) {z : D} (hz : ∀ w ∈ W, z * w ∈ W) (h2 : z * z ∈ W) :
    ∃ d ∈ W, aeval z E = 1 + z + d := by
  refine ⟨_, aeval_mul_mem_of_mul_mem W hz E.divX.divX _ h2, ?_⟩
  conv_lhs => rw [← E.divX_mul_X_add, ← E.divX.divX_mul_X_add, coeff_divX, zero_add, h0, h1]
  simp; ring

theorem exists_one_add_mul_eq_of_isNilpotent (W : Submodule F' D) {z : D} (hz : ∀ w ∈ W, z * w ∈ W) (hn : IsNilpotent z) {w : D} (hw : w ∈ W) : ∃ v ∈ W, (1 + z) * v = w := by
  obtain ⟨n, hn⟩ := hn.neg
  refine ⟨_, aeval_mul_mem_of_mul_mem (F := F') W hz (∑ i ∈ Finset.range n, (-X) ^ i) w hw, ?_⟩
  have := mul_neg_geom_sum (-z) n
  rw [hn, sub_zero, sub_neg_eq_add] at this
  simp only [map_sum, map_pow, map_neg, aeval_X]
  rw [← mul_assoc, this, one_mul]
end

variable {F R F' : Type} [Field F] [CommRing R] [Algebra F R] [Field F'] [Algebra F F']

theorem baseChange_le_of_one_tmul_mem {I : Submodule F R} {W : Submodule F' (F' ⊗[F] R)} (h : ∀ x ∈ I, (1 : F') ⊗ₜ[F] x ∈ W) : I.baseChange F' ≤ W := by
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem mul_mem_baseChange_of_mul_mem {I I0 : Submodule F R} (h : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I0) {a b : F' ⊗[F] R} (ha : a ∈ I.baseChange F') (hb : b ∈ I.baseChange F') :
    a * b ∈ I0.baseChange F' :=
  baseChange_le_of_one_tmul_mem (W := (I0.baseChange F').comap (LinearMap.mulRight F' b)) (fun x hx =>
    baseChange_le_of_one_tmul_mem (W := (I0.baseChange F').comap (LinearMap.mulLeft F' ((1 : F') ⊗ₜ[F] x))) (fun y hy => by
      simpa using Submodule.tmul_mem_baseChange_of_mem (1 : F') (h x hx y hy)) hb) ha

theorem isNilpotent_of_mem_baseChange {I : Submodule F R} (h : IsNilpotent I) {a : F' ⊗[F] R} (ha : a ∈ I.baseChange F') : IsNilpotent a := by
  obtain ⟨n, hn⟩ := h
  refine baseChange_le_of_one_tmul_mem (W := (nilradical (F' ⊗[F] R)).restrictScalars F') (fun x hx => ⟨n, ?_⟩) ha
  have := Submodule.pow_mem_pow I hx n
  rw [hn] at this
  simp [show x ^ n = 0 from this]

theorem exists_prod_aeval_tmul_eq_one_add {E : F[X]} (h0 : E.coeff 0 = 1) (h1 : E.coeff 1 = 1) {I : Submodule F R} (h : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I) {r : ℕ} {ε : Fin r → R}
    (hε : ∀ u, ε u ∈ I) (a : Fin r → F') : ∃ y ∈ I.baseChange F', ∏ u, aeval (a u ⊗ₜ[F] ε u) E = 1 + y := by
  refine Finset.prod_induction _ (fun z => ∃ y ∈ I.baseChange F', z = 1 + y) ?_ ⟨0, zero_mem _, by simp⟩ fun u _ => ?_
  · rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨_, add_mem (add_mem hy hz) (mul_mem_baseChange_of_mul_mem h hy hz), by ring⟩
  · have hz := Submodule.tmul_mem_baseChange_of_mem (a u) (hε u)
    obtain ⟨d, hd, e⟩ := exists_aeval_eq_one_add_add_of_sq_mem h0 h1 (I.baseChange F') (fun w hw => mul_mem_baseChange_of_mul_mem h hz hw) (mul_mem_baseChange_of_mul_mem h hz hz)
    exact ⟨_, add_mem hz hd, by rw [e, add_assoc]⟩

theorem existsUnique_prod_aeval_tmul_eq_one_add [Module.Finite F R] {E : F[X]} (h0 : E.coeff 0 = 1) (h1 : E.coeff 1 = 1) (I : Submodule F R) (h : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I) (hn : IsNilpotent I) :
    ∃ (r : ℕ) (ε : Fin r → R), (∀ u, ε u ∈ I) ∧ ∀ (F' : Type) [Field F'] [Algebra F F'], ∀ y ∈ I.baseChange F',
      ∃! a : Fin r → F', ∏ u, aeval (a u ⊗ₜ[F] ε u) E = 1 + y := by
  induction I using WellFoundedLT.induction with
  | ind I ih =>
  by_cases hI : I ≤ I * I
  · have hb : I = ⊥ := by
      obtain ⟨n, hn⟩ := hn
      have : ∀ m, I ≤ I ^ (m + 1) := fun m => by
        induction m with
        | zero => simp
        | succ m hm => rw [pow_succ]; exact hI.trans (mul_le_mul' hm le_rfl)
      have h3 := this n
      rw [pow_succ, hn, zero_mul] at h3
      exact le_bot_iff.1 h3
    subst hb
    refine ⟨0, Fin.elim0, fun u => u.elim0, fun F' _ _ y hy => ⟨Fin.elim0, ?_, fun _ _ => Subsingleton.elim _ _⟩⟩
    rw [Submodule.baseChange_bot] at hy
    simp [show y = 0 from hy]
  obtain ⟨e', he', he2⟩ := SetLike.not_le_iff_exists.1 hI
  obtain ⟨l, hl, hl2⟩ := Submodule.exists_le_ker_of_notMem he2
  obtain ⟨e, he, hle⟩ : ∃ e ∈ I, l e = 1 := ⟨(l e')⁻¹ • e', I.smul_mem _ he', by simp [hl]⟩
  let I0 := I ⊓ LinearMap.ker l
  have hm : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I0 := fun x hx y hy => ⟨h x hx y hy, hl2 (Submodule.mul_mem_mul hx hy)⟩
  have hm0 : ∀ x ∈ I0, ∀ y ∈ I0, x * y ∈ I0 := fun x hx y hy => hm x hx.1 y hy.1
  obtain ⟨r, ε, hε, H⟩ := ih I0 (lt_of_le_not_ge inf_le_left fun h' => hl (h' he').2) hm0 (by
    obtain ⟨n, hn⟩ := hn
    exact ⟨n, le_bot_iff.1 ((pow_le_pow_left' (inf_le_left : I0 ≤ I) n).trans hn.le)⟩)
  refine ⟨r + 1, Fin.cons e ε, fun u => Fin.cases he (fun u => (hε u).1) u, fun F' _ _ y hy => ?_⟩
  let L : F' ⊗[F] R →ₗ[F'] F' := (AlgebraTensorModule.rid F F' F').toLinearMap ∘ₗ l.baseChange F'
  have hL : ∀ a x, L (a ⊗ₜ x) = l x • a := fun a x => by simp [L]
  have hk : ∀ w ∈ I0.baseChange F', L w = 0 := baseChange_le_of_one_tmul_mem (W := LinearMap.ker L) fun x hx => by
    rw [LinearMap.mem_ker, hL, show l x = 0 from hx.2, zero_smul]
  have hle' : I0.baseChange F' ≤ I.baseChange F' := baseChange_le_of_one_tmul_mem fun x hx => Submodule.tmul_mem_baseChange_of_mem _ hx.1
  have hy0 : y - L y ⊗ₜ e ∈ I0.baseChange F' := by
    have := baseChange_le_of_one_tmul_mem (I := I) (W := (I0.baseChange F').comap (LinearMap.id - L.smulRight ((1 : F') ⊗ₜ[F] e))) (fun x hx => by
      have : x - l x • e ∈ I0 := ⟨sub_mem hx (I.smul_mem _ he), by simp [hle]⟩
      simpa [hL, tmul_sub] using Submodule.tmul_mem_baseChange_of_mem (1 : F') this) hy
    simpa [smul_tmul'] using this
  have hE : ∀ a : F', ∃ d ∈ I0.baseChange F', aeval (a ⊗ₜ[F] e) E = 1 + (a ⊗ₜ e + d) ∧ a ⊗ₜ e + d ∈ I.baseChange F' := fun a => by
    have hz := Submodule.tmul_mem_baseChange_of_mem a he
    obtain ⟨d, hd, e⟩ := exists_aeval_eq_one_add_add_of_sq_mem h0 h1 (I0.baseChange F') (fun w hw => mul_mem_baseChange_of_mul_mem hm hz (hle' hw)) (mul_mem_baseChange_of_mul_mem hm hz hz)
    exact ⟨d, hd, by rw [e, add_assoc], add_mem hz (hle' hd)⟩
  obtain ⟨d, hd, e1, hz⟩ := hE (L y)
  obtain ⟨v, hv, e2⟩ := exists_one_add_mul_eq_of_isNilpotent (I0.baseChange F') (fun w hw => mul_mem_baseChange_of_mul_mem hm hz (hle' hw)) (isNilpotent_of_mem_baseChange hn hz) (sub_mem hy0 hd)
  obtain ⟨a, ha, hu⟩ := H F' v hv
  have e3 : (1 + (L y ⊗ₜ e + d)) * (1 + v) = 1 + y := by rw [mul_add, e2]; ring
  refine ⟨Fin.cons (L y) a, by simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; rw [e1, ha, e3], fun a' ha' => ?_⟩
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at ha'
  have e4 : a' 0 = L y := by
    obtain ⟨d', hd', e5, hz'⟩ := hE (a' 0)
    obtain ⟨v', hv', e6⟩ := exists_prod_aeval_tmul_eq_one_add h0 h1 hm0 hε fun u => a' u.succ
    have : y = a' 0 ⊗ₜ e + (d' + v' + (a' 0 ⊗ₜ e + d') * v') := by rw [e5, e6] at ha'; linear_combination -ha'
    rw [this, map_add, hk _ (add_mem (add_mem hd' hv') (mul_mem_baseChange_of_mul_mem hm hz' (hle' hv'))), hL, hle, one_smul, add_zero]
  rw [e4, e1, ← e3, (isNilpotent_of_mem_baseChange hn hz).isUnit_one_add.mul_right_inj] at ha'
  rw [← e4, ← hu _ ha']
  exact (Fin.cons_self_tail a').symm

theorem localWeightPolynomialEvaluation_holds : OnePlusRadicalCoordinates := by
  intro F R _ _ _ _ J E ⟨n, hn⟩ h0 h1
  refine existsUnique_prod_aeval_tmul_eq_one_add h0 h1 (J.restrictScalars F) (fun x _ y hy => J.mul_mem_left x hy) ⟨n + 1, ?_⟩
  rw [← Submodule.restrictScalars_pow n.succ_ne_zero, pow_succ, hn, zero_mul]; rfl
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
