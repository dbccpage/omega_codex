import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.Levi
import Gln.GaussianModel.ArthurParameters.DualGroup.RootSpaces

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Spectrum.Induce
open Matrix _root_.ArthurParameters.DualLieAlgebra
variable {ι ι' L L' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {C : Cartan ι} {C' : Cartan ι'} (σ : C'.Embedding C)
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} (A : b.A = C.Aᵀ)
  [LieRing L'] [LieAlgebra ℂ L'] [FiniteDimensional ℂ L'] {H' : LieSubalgebra ℂ L'} {b' : LieAlgebra.Basis ι' H'} (A' : b'.A = C'.Aᵀ) {q : ℕ} {g : ι → ℂˣ}

def outside (i : ι) : ℤ := if ∃ j, σ j = i then 0 else 1

theorem det_cast_ne (C : Cartan ι) (K : Type) [Field K] [CharZero K] : (C.A.map (Int.cast : ℤ → K)).det ≠ 0 := by
  rw [← Int.cast_det]
  exact_mod_cast C.finite.det_pos.ne'

theorem exists_twist (g' : ι' → ℂˣ) {T : Set ℂ} (few : T.Countable) : ∃ (g : ι → ℂˣ) (c : ι' → ℝ), g ∘ σ = g' ∧
    (∀ i, Real.log ‖(g i : ℂ)‖ = ∑ j, c j * C.A (σ j) i) ∧ ∀ μ, value g μ ∈ T → μ ⬝ᵥ outside σ = 0 := by
  obtain ⟨c, e⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_cast_ne C' ℝ).isUnit) fun j => Real.log ‖(g' j : ℂ)‖
  let ex (z : ℂ) := Units.mk0 _ z.exp_ne_zero
  let g := Function.extend σ g' fun i => ex (∑ j, c j * C.A (σ j) i : ℝ)
  obtain ⟨θ, good⟩ := ((Set.countable_iUnion fun μ : {μ // μ ⬝ᵥ outside σ ≠ 0} =>
    (few.preimage (mul_right_injective₀ (a := value g μ) (by simp))).preimage_cexp.preimage
      ((mul_right_injective₀ (a := (μ ⬝ᵥ outside σ : ℤ) * Complex.I) (by simpa using μ.2)).comp Complex.ofReal_injective)).dense_compl ℝ).nonempty
  refine ⟨g * fun i => ex (outside σ i * .I * θ), c, by ext; simp [g, ex, outside, σ.injective.extend_apply], fun i => ?_,
    fun μ m => by_contra fun ne => good (Set.mem_iUnion.2 ⟨⟨μ, ne⟩, ?_⟩)⟩
  · obtain ⟨j, rfl⟩ | no := em (∃ j, σ j = i)
    · simp [g, ex, Complex.norm_exp, σ.injective.extend_apply, ← congrFun e j, vecMul, dotProduct, σ.map_A]
    · simp [g, ex, Complex.norm_exp, Function.extend_apply' _ _ _ no]
  · rw [value_mul, value.eq_1 fun _ => ex _] at m
    simpa [ex, ← Complex.exp_int_mul, ← Complex.exp_sum, dotProduct, Finset.sum_mul, mul_assoc] using m

include A in
theorem neutral_eq (σ : ι' → ι) {c : ι' → ℝ} (e : ∀ i, Real.log ‖(g i : ℂ)‖ = ∑ j, c j * C.A (σ j) i) :
    neutral C b q g = ∑ j, (c j / Real.log √q : ℂ) • b.h (σ j) := by
  obtain ⟨d, eq⟩ := (mem_cartan b).1 (H.sub_mem (neutral_mem q g (C := C) (b := b))
    (H.sum_mem (t := .univ) fun j _ => H.smul_mem (c j / Real.log √q : ℂ) ((mem_cartan b (x := b.h (σ j))).2 ⟨Pi.single (σ j) 1, by simp [Pi.single_apply]⟩)))
  obtain rfl : d = 0 := eq_zero_of_vecMul_eq_zero (det_cast_ne C ℂ) (funext fun i => by
    have := congr(⁅$eq, b.e i⁆)
    simp only [sub_lie, neutral_lie A, sum_lie, smul_lie, b.lie_h_e, A, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← Finset.sum_smul, ← sub_smul] at this
    refine (smul_left_injective ℂ (b.sl2 i).e_ne_zero this).trans ?_
    simp [height_apply, Real.logb, e, Finset.sum_div, div_mul_eq_mul_div])
  simpa [sub_eq_zero] using eq.symm

include A A'

theorem exists_inclusion : ∃ φ : L' →ₗ⁅ℂ⁆ L, Function.Injective φ ∧ ∀ j, φ (b'.e j) = b.e (σ j) ∧ φ (b'.f j) = b.f (σ j) ∧ φ (b'.h j) = b.h (σ j) := by
  have fin : b'.A.IsFiniteCartan := A' ▸ C'.finite.transpose
  obtain ⟨φ, e⟩ := exists_hom b' fin (b.h ∘ σ) (b.e ∘ σ) (b.f ∘ σ) (by simp [b.lie_h_h]) (by simp [b.lie_h_e, A, A', σ.map_A])
    (by simp [b.lie_h_f, A, A', σ.map_A]) fun i j => by
      split_ifs with e
      exacts [e ▸ (b.sl2 _).lie_e_f, b.lie_e_f_ne _ _ (σ.injective.ne e)]
  have h (j) : φ (b'.h j) = b.h (σ j) := by rw [← (b'.sl2 j).lie_e_f, φ.map_lie, (e j).1, (e j).2]; exact (b.sl2 _).lie_e_f
  refine ⟨φ, φ.ker_eq_bot.1 (ideal_eq_bot b' fin _ fun x z m => ?_), fun j => ⟨(e j).1, (e j).2, h j⟩⟩
  obtain ⟨c, rfl⟩ := (mem_cartan b').1 m
  simp [Fintype.linearIndependent_iff.1 (b.linInd.comp σ σ.injective) c (by simpa [h] using z)]

theorem exists_preimage {φ : L' →ₗ⁅ℂ⁆ L} (e : ∀ j, φ (b'.e j) = b.e (σ j) ∧ φ (b'.f j) = b.f (σ j)) {c : ℂ} (ne : c ≠ 1)
    (general : ∀ μ, value g μ = c → μ ⬝ᵥ outside σ = 0) {x} (h : turn A g x = c • x) : ∃ y, turn A' (g ∘ σ) y = c • y ∧ φ y = x := by
  have flat (y) : φ y ∈ part A (· ⬝ᵥ outside σ = 0) := gen_induction b' (fun j => (e j).1 ▸ mem_part A (e_mem A _) (by simp [outside]))
    (fun j => (e j).2 ▸ mem_part A (f_mem A _) (by simp [outside])) (by simp) (by simp +contextual [add_mem]) (by simp +contextual [Submodule.smul_mem])
    (fun _ _ p q => φ.map_lie .. ▸ lie_mem_part A p q (by simp +contextual)) y
  let Y := part A fun μ => μ = 0 ∨ μ ⬝ᵥ outside σ ≠ 0
  have span (s : ℤ) {f : ι → L} (old : ∀ j, ∃ y, φ y = f (σ j)) (new : ∀ i, (¬∃ j, σ j = i) → f i ∈ part A fun μ => 0 < s * μ ⬝ᵥ outside σ) {x}
      (m : x ∈ LieSubalgebra.lieSpan ℂ L (Set.range f)) : x ∈ LinearMap.range φ.toLinearMap ⊔ Y := by
    refine sup_le_sup_left (part_mono A fun μ (p : 0 < s * μ ⬝ᵥ outside σ) => .inr (right_ne_zero_of_mul p.ne')) _
      ((LieSubalgebra.lieSpan_le (K := ⟨LinearMap.range φ.toLinearMap ⊔ part A fun μ => 0 < s * μ ⬝ᵥ outside σ, fun p q => ?_⟩)).2
        (Set.range_subset_iff.2 fun i => (em (∃ j, σ j = i)).elim (fun ⟨j, e⟩ => Submodule.mem_sup_left (e ▸ old j)) fun no => Submodule.mem_sup_right (new i no)) m)
    obtain ⟨_, ⟨y, rfl⟩, z, r, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨_, ⟨y', rfl⟩, z', r', rfl⟩ := Submodule.mem_sup.1 q
    rw [add_lie, lie_add, lie_add, add_assoc]
    exact Submodule.add_mem_sup ⟨_, φ.map_lie y y'⟩ (add_mem (lie_mem_part A (flat y) r' (by simp +contextual))
      (add_mem (lie_mem_part A r (flat y') (by simp +contextual)) (lie_mem_part A r r' (by simp +contextual [mul_add, add_pos]))))
  have : x ∈ LinearMap.range φ.toLinearMap ⊔ Y := by
    refine LieSubmodule.iSup_induction _ (motive := (· ∈ LinearMap.range φ.toLinearMap ⊔ Y)) (b.iSup_cartan_borelLower_borelUpper_eq_top.ge (LieSubmodule.mem_top x))
      (fun i x m => ?_) (zero_mem _) fun _ _ => add_mem
    fin_cases i
    · obtain ⟨c, rfl⟩ := (mem_cartan b).1 m
      refine Submodule.mem_sup_right (sum_mem fun i _ => Submodule.smul_mem _ _ ((b.sl2 i).lie_e_f ▸ ?_))
      exact lie_mem_part A (mem_part A (S := (· = _)) (e_mem A i) rfl) (mem_part A (S := (· = _)) (f_mem A i) rfl) (by rintro _ _ rfl rfl; simp)
    · exact span (-1) (fun j => ⟨_, (e j).2⟩) (fun i no => mem_part A (f_mem A i) (by simp [outside, no])) m
    · exact span 1 (fun j => ⟨_, (e j).1⟩) (fun i no => mem_part A (e_mem A i) (by simp [outside, no])) m
  obtain ⟨y, same⟩ : ∃ y, Y.mkQ (φ y) = Y.mkQ x := by
    obtain ⟨_, ⟨y, rfl⟩, z, m, rfl⟩ := Submodule.mem_sup.1 this
    exact ⟨y, by simpa⟩
  have equi (y) : φ (turn A' (g ∘ σ) y) = turn A g (φ y) := by induction y using gen_induction b' <;> simp [*]
  obtain ⟨y, p, q⟩ := exists_eigen A' (g ∘ σ) (Y.mkQ ∘ₗ φ.toLinearMap) (Y.mapQ Y (turn A g) (iSup₂_le fun μ s x m =>
    by simpa [((mem_weight A).1 m g 0).1] using Y.smul_mem (value g μ) (mem_part A m s))) (fun y => congrArg Y.mkQ (equi y)) c (x := y)
      (by simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, same]; exact congrArg Y.mkQ h)
  refine ⟨y, p, sub_eq_zero.1 (eq_zero_of_part A (mem_part_value A (g := g) (c := c) ((Submodule.Quotient.eq Y).1 (q.trans same))
    (by simp [← equi, p, h, smul_sub])) fun μ ⟨s, e⟩ => s.elim (fun z => ne (by simp [← e, z])) (· (general μ e)))⟩

theorem hasArthurForm_comp (big : 1 < q) {c : ι' → ℝ} (log : ∀ i, Real.log ‖(g i : ℂ)‖ = ∑ j, c j * C.A (σ j) i)
    (general : ∀ μ, value g μ ∈ ({(q : ℂ), (q : ℂ)⁻¹} : Set ℂ) → μ ⬝ᵥ outside σ = 0) (h : HasArthurForm b q g) : HasArthurForm b' q (g ∘ σ) := by
  obtain ⟨φ, inj, gen⟩ := exists_inclusion σ A A'
  obtain ⟨-, _, _, p, r, lie⟩ := h.triple A big
  obtain ⟨e, sol, rfl⟩ := exists_preimage σ A A' (φ := φ) (by simp [gen]) (by simpa using big.ne') (fun μ e => general μ (.inl e)) p
  obtain ⟨f, -, rfl⟩ := exists_preimage σ A A' (φ := φ) (by simp [gen]) (by simpa using big.ne') (fun μ e => general μ (.inr e)) r
  refine hasArthurForm A' big sol (y := f) (inj ?_)
  simp [lie, neutral_eq A σ log, neutral_eq A' (g := g ∘ σ) (c := c) id (by simp [log, σ.map_A]), gen]

end ArthurParameters.Spectrum.Induce
