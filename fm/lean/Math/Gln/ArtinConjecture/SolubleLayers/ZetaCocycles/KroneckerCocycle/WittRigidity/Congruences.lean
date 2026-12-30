import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.CompleteDiscreteValuationRing
noncomputable section
open Filter Topology
namespace ArtinSoluble.Z.K.WittRigidity
open C.Rec
variable {p : ℕ} [hp : Fact p.Prime] {x y z w ϖ : ℂ_[p]} {r : ℝ}

variable (p) in
def PadicComplexIntegers₂ : Subring ℂ_[p] := (LF.O ℂ_[p]).toSubring

theorem mem_padicComplexIntegers_iff₂ : x ∈ PadicComplexIntegers₂ p ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem padicComplex_norm_add_le₄ (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
theorem padicComplex_norm_sub_le₂ (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by rw [sub_eq_add_neg]; exact padicComplex_norm_add_le₄ h (by simpa)
theorem ntr (h : ‖x - y‖ ≤ r) (k : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r := by simpa using padicComplex_norm_add_le₄ h k
theorem norm_sub_le_symm₂ (h : ‖x - y‖ ≤ r) : ‖y - x‖ ≤ r := by rwa [norm_sub_rev]
theorem nle (h : ‖x - y‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x‖ ≤ r := by simpa using padicComplex_norm_add_le₄ h k
theorem nmul (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ 1) : ‖x * y‖ ≤ r := by simpa only [mul_one] using norm_mul_le_of_le h k
theorem npow (h : ‖x‖ ≤ 1) (m : ℕ) : ‖x ^ m‖ ≤ 1 := (PadicComplexIntegers₂ p).pow_mem h m
theorem padicComplex_norm_sum_le₂ {I : Type} {s : Finset I} {u : I → ℂ_[p]} (r0 : 0 ≤ r) (h : ∀ i, ‖u i‖ ≤ r) : ‖∑ i ∈ s, u i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 fun i _ => h i
theorem padicComplex_norm_add_lt (h : ‖x‖ < r) (k : ‖y‖ < r) : ‖x + y‖ < r := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)
theorem norm_eq_one_of_norm_sub_lt_one (h : ‖x - y‖ < 1) (k : ‖x‖ = 1) : ‖y‖ = 1 := (LF.norm_eq_of_near (h.trans_eq k.symm)).trans k

structure Small (ϖ : ℂ_[p]) : Prop where
  le : ‖(p : ℂ_[p])‖ ≤ ‖ϖ‖
  lt : ‖ϖ‖ < 1

variable (p) in
theorem small_p : Small (p : ℂ_[p]) := ⟨le_rfl, LF.norm_p_lt p _⟩
theorem Small.pos (s : Small ϖ) : 0 < ‖ϖ‖ := (norm_pos_iff.2 (LF.p_ne p ℂ_[p])).trans_le s.le
theorem Small.ne (s : Small ϖ) : ϖ ≠ 0 := norm_pos_iff.1 s.pos
theorem Small.div (s : Small ϖ) : p / ϖ ∈ PadicComplexIntegers₂ p := mem_padicComplexIntegers_iff₂.2 (by rw [norm_div, div_le_one s.pos]; exact s.le)
theorem Small.tendsto (s : Small ϖ) : Tendsto (fun j : ℕ => ‖ϖ‖ ^ (j + 1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one s.pos.le s.lt).comp (tendsto_add_atTop_nat 1)

omit hp in
theorem dvd_pow_sub {R : Type} [CommRing R] {w a b : R} (h : w ∣ p) (k : w ∣ a - b) (j : ℕ) :
    w ^ (j + 1) ∣ a ^ p ^ j - b ^ p ^ j := by
  rw [← Ideal.mem_span_singleton] at h k ⊢
  rw [← SModEq.sub_mem] at k ⊢
  rw [← Ideal.span_singleton_pow]; exact SModEq.pow_pow_add_one h k j

theorem Small.pow (s : Small ϖ) (h : ‖x - y‖ ≤ ‖ϖ‖) (hy : ‖y‖ ≤ 1) (j : ℕ) : ‖x ^ p ^ j - y ^ p ^ j‖ ≤ ‖ϖ‖ ^ (j + 1) := by
  obtain ⟨c, e⟩ := dvd_pow_sub (p := p) (R := PadicComplexIntegers₂ p) (w := ⟨ϖ, s.lt.le⟩) (a := ⟨x, nle (h.trans s.lt.le) hy⟩) (b := ⟨y, hy⟩)
    ⟨⟨_, s.div⟩, Subtype.ext (mul_div_cancel₀ _ s.ne).symm⟩
    ⟨⟨(x - y) / ϖ, mem_padicComplexIntegers_iff₂.2 (by rwa [norm_div, div_le_one s.pos])⟩, Subtype.ext (mul_div_cancel₀ _ s.ne).symm⟩ j
  exact (congrArg (‖·.1‖) e).trans_le (nmul (norm_pow ϖ _).le c.2)

theorem frob_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (a : ℕ) : ‖(x + y) ^ p ^ a - (x ^ p ^ a + y ^ p ^ a)‖ ≤ ‖(p : ℂ_[p])‖ := by
  obtain ⟨c, e⟩ := exists_add_pow_prime_pow_eq hp.out (⟨x, hx⟩ : PadicComplexIntegers₂ p) ⟨y, hy⟩ a
  exact (congrArg (‖·.1‖) (sub_eq_of_eq_add' e)).trans_le (nmul (nmul (nmul le_rfl hx) hy) c.2)

theorem frob_sum {I : Type} (s : Finset I) {u : I → ℂ_[p]} (h : ∀ i, ‖u i‖ ≤ 1) :
    ‖(∑ i ∈ s, u i) ^ p - ∑ i ∈ s, u i ^ p‖ ≤ ‖(p : ℂ_[p])‖ := by
  induction s using Finset.cons_induction with
  | empty => simp [hp.out.ne_zero]
  | cons i s _ ih =>
    have := frob_add (h i) (padicComplex_norm_sum_le₂ (s := s) zero_le_one h) 1
    rw [pow_one] at this
    rw [Finset.sum_cons, Finset.sum_cons]; exact ntr this (by simpa)

variable (p) in
def Per {F : Type} [Field F] (x : F) : Prop := ∃ m : ℕ, x ^ p ^ (m + 1) = x

theorem Per.cases {F : Type} [Field F] {x : F} (h : Per p x) : x = 0 ∨ ∃ m, ¬ p ∣ m ∧ x ^ m = 1 := by
  obtain ⟨m, h⟩ := h
  obtain ⟨j, e⟩ := Nat.exists_eq_add_one.2 (pow_pos hp.out.pos (m + 1))
  refine or_iff_not_imp_left.2 fun x0 => ⟨j, fun d => hp.out.not_dvd_one ((Nat.dvd_add_right d).1 (e ▸ dvd_pow_self p m.succ_ne_zero)), ?_⟩
  rwa [e, pow_succ, mul_eq_right₀ x0] at h

omit hp in
theorem Per.map {F E : Type} [Field F] [Field E] {x : F} (h : Per p x) (f : F →+* E) : Per p (f x) :=
  h.imp fun _ h => by rw [← map_pow, h]

omit hp in
theorem Per.root {F : Type} [Field F] {x : F} (h : Per p x) : ∃ y, Per p y ∧ y ^ p = x :=
  let ⟨m, h⟩ := h; ⟨x ^ p ^ m, ⟨m, by rw [pow_right_comm, h]⟩, by rwa [← pow_mul]⟩

theorem Per.norm_le (h : Per p x) : ‖x‖ ≤ 1 :=
  let ⟨m, h⟩ := h; LF.norm_le_of_pow_eq (Nat.one_lt_pow m.succ_ne_zero hp.out.one_lt) h

theorem exists_per (h : ‖x‖ ≤ 1) : ∃ t : PadicAlgCl p, Per p t ∧ ‖x - algebraMap _ _ t‖ < 1 := by
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt x one_pos
  have hy : ‖x - algebraMap _ _ y‖ < 1 := by rwa [← dist_eq_norm]
  let K := IntermediateField.adjoin ℚ_[p] {y}
  let : NormedAlgebra ℚ_[p] K := ⟨fun c x => norm_smul_le c x.1⟩
  have : FiniteDimensional ℚ_[p] K := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  obtain ⟨U⟩ := LF.nonempty_unif p K
  obtain ⟨t, ⟨e, l⟩, -⟩ := LF.existsUnique_digit U (a := ⟨y, IntermediateField.mem_adjoin_simple_self _ y⟩)
    ((norm_algebraMap' ℂ_[p] y).ge.trans (LF.norm_le_of_near h hy))
  refine ⟨t, ⟨U.f - 1, by rw [Nat.sub_add_cancel (LF.f_pos U)]; exact congrArg Subtype.val e⟩,
    (LF.norm_sub_le_max _ _ _).trans_lt (max_lt hy ?_)⟩
  rw [← map_sub, norm_algebraMap']; exact l

end ArtinSoluble.Z.K.WittRigidity
