import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Blocks

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Boundary
open Matrix MvPolynomial

variable {g : ℕ} {R : Type} [CommRing R] {c : Fin g → ZMod 2} {M : Matrix (Fin g) (Fin g) ℤ}

theorem quadratic_add_smul (hM : M.IsSymm) (m e : Fin g → ℤ) (j : ℕ) :
    (m + j • e) ⬝ᵥ M *ᵥ (m + j • e) =
      m ⬝ᵥ M *ᵥ m + 2 * j * (e ⬝ᵥ M *ᵥ m) + j * j * (e ⬝ᵥ M *ᵥ e) := by
  have : m ⬝ᵥ M *ᵥ e = e ⬝ᵥ M *ᵥ m := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, this]
  ring

theorem exists_exponent (hM : M.IsSymm) :
    ∃ q : Level g 16 → ℕ, ∀ m, (q (toLevel 16 m) : ℤ) = m ⬝ᵥ M *ᵥ m % 32 := by
  choose l hl using toLevel_surjective (g := g) 16
  refine ⟨fun a => (l a ⬝ᵥ M *ᵥ l a % 32).toNat, fun m => ?_⟩
  obtain ⟨e, he⟩ := toLevel_eq_iff.1 (hl (toLevel 16 m))
  simp only [he, quadratic_add_smul hM]
  omega

theorem exists_isSymm_mulVec (hc : c ≠ 0) (χ : Fin g → ZMod 2) :
    ∃ M : Matrix (Fin g) (Fin g) ℤ, M.IsSymm ∧ M.map Int.cast *ᵥ c = χ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  obtain ⟨e, he⟩ : ∃ e, e ⬝ᵥ c = 1 := ⟨Pi.single i (c i)⁻¹, by
    rw [single_dotProduct, inv_mul_cancel₀ hi]⟩
  let N := vecMulVec e χ + vecMulVec χ e - (χ ⬝ᵥ c) • vecMulVec e e
  refine ⟨N.map ZMod.cast, IsSymm.map (by simp [N, Matrix.IsSymm, add_comm]) _, ?_⟩
  rw [show (N.map ZMod.cast).map (Int.cast : ℤ → ZMod 2) = N by ext; simp]
  simp [N, add_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec, he]

variable {q : Level g 16 → ℕ}

theorem exists_thetaSeries_twist (hM : M.IsSymm)
    (hq : ∀ m, (q (toLevel 16 m) : ℤ) = m ⬝ᵥ M *ᵥ m % 32) {ζ : ℂ} (hζ : ζ ^ 32 = 1)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : IsPeriodMatrix Ω) :
    ∃ Ω', IsPeriodMatrix Ω' ∧ ∀ a, thetaSeries 16 Ω' 0 a = ζ ^ q a * thetaSeries 16 Ω 0 a := by
  obtain ⟨j, -, rfl⟩ := (Complex.isPrimitiveRoot_exp 32 (by norm_num)).eq_pow_of_pow_eq_one hζ
  refine ⟨Ω + (j : ℂ) • M.map Int.cast, ⟨hΩ.1.add ((hM.map _).smul _), ?_⟩, fun a => ?_⟩
  · convert hΩ.2 using 1
    ext
    simp
  rw [thetaSeries_eq_tsum, thetaSeries_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  split_ifs with hm
  swap
  · rw [mul_zero]
  obtain ⟨d, hd⟩ : ∃ d, m ⬝ᵥ M *ᵥ m = q a + 32 * d := ⟨m ⬝ᵥ M *ᵥ m / 32, by rw [← hm, hq]; omega⟩
  have hcast : (fun i => (m i : ℂ)) ⬝ᵥ M.map Int.cast *ᵥ (fun i => (m i : ℂ)) = q a + 32 * d := by
    simpa [dotProduct, mulVec] using congrArg (Int.cast : ℤ → ℂ) hd
  simp only [thetaTerm, ← Complex.exp_nat_mul, ← Complex.exp_add, add_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, hcast, smul_eq_mul]
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨j * d, by push_cast; ring⟩

theorem isNull_twist (hM : M.IsSymm) (hq : ∀ m, (q (toLevel 16 m) : ℤ) = m ⬝ᵥ M *ᵥ m % 32) {ζ : R}
    (hζ : ζ ^ 32 = 1) {θ : Level g 16 → R} (hθ : IsNull θ) : IsNull fun a => ζ ^ q a * θ a := by
  intro P hP
  obtain ⟨Q, hdeg, hQ⟩ : ∃ Q : Polynomial (MvPolynomial (Level g 16) ℤ), Q.natDegree < 32 ∧
      ∀ (A : Type) [CommRing A] (ζ : A) (θ : Level g 16 → A), ζ ^ 32 = 1 →
        (Q.map (aeval θ).toRingHom).eval ζ = aeval (fun a => ζ ^ q a * θ a) P := by
    refine ⟨eval₂ (Int.castRingHom _) (fun a => .X ^ q a * .C (X a)) P %ₘ (.X ^ 32 - .C 1), ?_,
      fun A _ ζ θ hζ => ?_⟩
    · refine (Polynomial.natDegree_modByMonic_lt _ (Polynomial.monic_X_pow_sub_C _ (by norm_num))
        (ne_of_apply_ne Polynomial.natDegree ?_)).trans_eq Polynomial.natDegree_X_pow_sub_C
      rw [Polynomial.natDegree_X_pow_sub_C]
      simp
    rw [Polynomial.eval_map, Polynomial.eval₂_modByMonic_eq_self_of_root (by simp [hζ]),
      ← Polynomial.coe_eval₂RingHom, eval₂_comp_left, aeval_def]
    congr 1
    · exact Subsingleton.elim _ _
    · ext a
      simp [-Polynomial.X_pow_mul_C]
  suffices H : Q.map (aeval θ).toRingHom = 0 by rw [← hQ R ζ θ hζ, H, Polynomial.eval_zero]
  ext i
  refine (Polynomial.coeff_map _ _).trans (hθ _ fun Ω c hΩ => ?_)
  suffices H : Q.map (aeval (c • thetaSeries 16 Ω 0)).toRingHom = 0 from
    (Polynomial.coeff_map _ _).symm.trans (Polynomial.ext_iff.1 H i)
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    (Polynomial.nthRootsFinset 32 1) (fun ξ hξ => ?_) ?_
  · rw [Polynomial.mem_nthRootsFinset (by norm_num)] at hξ
    obtain ⟨Ω', hΩ', h⟩ := exists_thetaSeries_twist hM hq hξ hΩ
    refine (hQ ℂ ξ _ hξ).trans (.trans (congrArg (aeval · P) ?_) (hP Ω' c hΩ'))
    ext a
    simp only [Pi.smul_apply, h, smul_eq_mul, mul_left_comm]
  · rw [(Complex.isPrimitiveRoot_exp 32 (by norm_num)).card_nthRootsFinset]
    exact Polynomial.natDegree_map_le.trans_lt hdeg

theorem exists_twist (hc : c ≠ 0) (χ ψ : Fin g → ZMod 2) {ζ : R} (hζ : ζ ^ 16 = -1)
    {θ : Level g 16 → R} (hθ : IsNull θ) :
    ∃ ε : Level g 16 → R, (∀ a, ε a ^ 32 = 1) ∧ IsNull (ε * θ) ∧
      ∀ a, classPart (ε * θ) c ψ a = ε a * classPart θ c χ a := by
  obtain ⟨δ, rfl⟩ : ∃ δ, χ = ψ + δ := ⟨χ - ψ, by abel⟩
  obtain ⟨M, hM, hMc⟩ := exists_isSymm_mulVec hc δ
  obtain ⟨q, hq⟩ := exists_exponent hM
  have h32 : ζ ^ 32 = 1 := by rw [pow_mul ζ 16 2, hζ, neg_one_sq]
  refine ⟨fun a => ζ ^ q a, fun a => by rw [pow_right_comm, h32, one_pow], isNull_twist hM hq h32 hθ,
    (toLevel_surjective 16).forall.2 fun m => ?_⟩
  rw [classPart_apply, classPart_apply, parity_toLevel (by norm_num), mul_ite, mul_zero,
    Finset.mul_sum]
  refine ite_congr rfl (fun hm => Finset.sum_congr rfl fun η _ => ?_) fun _ => rfl
  suffices H : ζ ^ q (toLevel 16 m + shift 16 (16 / 2) η) = ζ ^ q (toLevel 16 m) * charSign δ η by
    rw [Pi.mul_apply, H, charSign_add_left]
    ring
  obtain ⟨e, rfl⟩ := toLevel_surjective 2 η
  have hval : ((δ ⬝ᵥ toLevel 2 e).val : ℤ) = e ⬝ᵥ M *ᵥ m % (2 : ℕ) := by
    rw [← ZMod.val_intCast, ← hMc, ← hm, dotProduct_comm]
    congr 2
    simp [dotProduct, mulVec, toLevel]
  rw [shift_toLevel (by norm_num), ← toLevel_add, charSign, ← hζ, ← pow_mul, ← pow_add,
    pow_eq_pow_mod (q _ + _) h32]
  have h₁ := hq m
  have h₂ := hq (m + (16 / 2) • e)
  rw [quadratic_add_smul hM] at h₂
  congr 1
  omega

theorem isPeriodMatrix_I : IsPeriodMatrix (Complex.I • 1 : Matrix (Fin g) (Fin g) ℂ) := by
  refine ⟨isSymm_one.smul _, ?_⟩
  convert PosDef.one (n := Fin g) (R := ℝ) using 1
  ext i j
  simp [one_apply, apply_ite Complex.im]

theorem re_thetaSeries_I_pos (a : Level g 16) : 0 < (thetaSeries 16 (Complex.I • 1) 0 a).re := by
  have hpos (m : Fin g → ℤ) : 0 < (thetaTerm 16 (Complex.I • 1) 0 m).re := by
    rw [thetaTerm, Complex.exp_re, smul_mulVec, one_mulVec]
    refine mul_pos (Real.exp_pos _) ?_
    simp [dotProduct]
  obtain ⟨m, rfl⟩ := toLevel_surjective 16 a
  refine hasSum_lt (i := m) (fun m' => ?_) (by simpa using hpos m) hasSum_zero
    (Complex.hasSum_re (hasSum_thetaSeries (by norm_num) isPeriodMatrix_I 0 (toLevel 16 m)))
  dsimp only
  split_ifs
  exacts [(hpos m').le, le_rfl]

theorem exists_classPart_notMem (hc : c ≠ 0) (χ : Fin g → ZMod 2) :
    ∃ a, classPart X c χ a ∉ nullIdeal g 16 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 16) (by norm_num)
  obtain ⟨ε, hε, hnull, hpart⟩ := exists_twist hc 0 χ hζ (isNull_thetaSeries isPeriodMatrix_I)
  obtain ⟨m, rfl⟩ := toLevel_surjective 2 c
  refine ⟨toLevel 16 m, fun h => ?_⟩
  have h0 := isNull_iff.1 hnull _ h
  rw [← AlgHom.coe_toRingHom, ← classPart_map] at h0
  simp only [Function.comp_def, RingHom.coe_coe, aeval_X] at h0
  refine mul_ne_zero (IsUnit.of_pow_eq_one (hε _) (by norm_num)).ne_zero
    (Complex.ne_zero_of_re_pos ?_) ((hpart _).symm.trans h0)
  rw [classPart_apply, ite_eq_left (parity_toLevel (by norm_num) m), Complex.re_sum]
  exact Finset.sum_pos (fun η _ => by simpa using re_thetaSeries_I_pos _) Finset.univ_nonempty

theorem natCast_notMem_nullIdeal {p : ℕ} (hp : p ≠ 0) : ↑p ∉ nullIdeal g 16 := fun h =>
  hp (by simpa using mem_nullIdeal.1 h _ 1 isPeriodMatrix_I)

theorem isPrime_nullIdeal (g : ℕ) : (nullIdeal g 16).IsPrime := by
  refine ⟨fun h => natCast_notMem_nullIdeal (g := g) one_ne_zero (h ▸ trivial), fun {P Q} h => ?_⟩
  simp only [mem_nullIdeal, map_mul] at h ⊢
  by_contra! H
  obtain ⟨⟨Ω₀, c₀, h₀, hP⟩, Ω₁, c₁, h₁, hQ⟩ := H
  let Ω (t : ℂ) := (1 - t) • Ω₀ + t • Ω₁
  let U := Complex.ofReal '' Set.Icc 0 1
  have hΩ : ∀ t ∈ U, IsPeriodMatrix (Ω t) := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(h₀.1.smul _).add (h₁.1.smul _), ?_⟩
    rw [show (Ω t).map Complex.im = (1 - t) • Ω₀.map Complex.im + t • Ω₁.map Complex.im by
      ext; simp [Ω]]
    rcases ht.1.eq_or_lt with rfl | hpos
    · simpa using h₀.2
    · exact .posSemidef_add (h₀.2.posSemidef.smul (sub_nonneg.2 ht.2)) (h₁.2.smul hpos)
  have han (P : MvPolynomial (Level g 16) ℤ) :
      AnalyticOnNhd ℂ (fun t => aeval (((1 - t) * c₀ + t * c₁) • thetaSeries 16 (Ω t) 0) P) U := by
    refine fun t ht => AnalyticAt.aeval_mvPolynomial (fun a => AnalyticAt.fun_mul (by fun_prop)
      (analyticAt_thetaSeries (by norm_num) (hΩ t ht) (fun i j => ?_) analyticAt_const a)) P
    change AnalyticAt ℂ (fun t => (1 - t) * Ω₀ i j + t * Ω₁ i j) t
    fun_prop
  rcases (han P).eq_zero_or_eq_zero_of_mul_eq_zero (han Q) (fun t ht => h _ _ (hΩ t ht))
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn) with h | h
  · exact hP (by simpa [Ω] using h 0 ⟨0, by simp, rfl⟩)
  · exact hQ (by simpa [Ω] using h 1 ⟨1, by simp, rfl⟩)

end MainClauses.AnabelianReciprocity.ProP.Family.Boundary
