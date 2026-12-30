import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RootsOfUnityReduction.FiniteLevel

noncomputable section

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Red

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0 Polynomial

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

variable (p) in
def padicIntToAlgClosure : ℤ_[p] →+* PadicAlgCl p :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

variable (p) in
def residuePowersIndependent : Prop :=
  ∀ M : ℕ, 0 < M → ¬ p ∣ M → ∀ ζ : PadicAlgCl p, IsPrimitiveRoot ζ M →
    ∃ P : Polynomial ℤ_[p], P.Monic ∧ P.eval₂ (padicIntToAlgClosure p) ζ = 0 ∧
      ∀ q : Polynomial ℤ_[p], q.degree < P.degree → ‖q.eval₂ (padicIntToAlgClosure p) ζ‖ < 1 →
        ∀ i, ‖q.coeff i‖ < 1

theorem padicIntToAlgClosure_mul (c : ℤ_[p]) (x : PadicAlgCl p) :
    padicIntToAlgClosure p c * x = (c : ℚ_[p]) • x := by
  rw [Algebra.smul_def]; rfl

theorem exists_eval_eq_of_mem_levelRootsIntegralSpan {M : ℕ} [NeZero M] {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ M)
    {b : PadicAlgCl p} (hb : b ∈ levelRootsIntegralSpan p M) :
    ∃ q : Polynomial ℤ_[p], b = q.eval₂ (padicIntToAlgClosure p) ζ := by
  refine AddSubgroup.closure_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_)
    (fun x _ hx => ?_) hb
  · obtain ⟨c, hc, u, hu, rfl⟩ := hx
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hu
    obtain ⟨c', rfl⟩ : ∃ c' : ℤ_[p], (c' : ℚ_[p]) = c := ⟨⟨c, hc⟩, rfl⟩
    refine ⟨C c' * X ^ i, ?_⟩
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, padicIntToAlgClosure_mul]
  · exact ⟨0, by rw [eval₂_zero]⟩
  · obtain ⟨q1, rfl⟩ := hx
    obtain ⟨q2, rfl⟩ := hy
    exact ⟨q1 + q2, by rw [eval₂_add]⟩
  · obtain ⟨q, rfl⟩ := hx
    exact ⟨-q, by rw [eval₂_neg]⟩

theorem padicInt_norm_coe_le_inv_of_lt_one {x : ℤ_[p]} (hx : ‖x‖ < 1) : ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have h := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).2 (by simpa using hx)
  rw [PadicInt.norm_def] at h
  simpa using h

theorem levelSpanReduction_of_Irr (h : residuePowersIndependent p) : levelSpanReduction p := by
  intro M hM hpM b hb hb1
  have : NeZero ((M : ℕ) : ℚ_[p]) := ⟨Nat.cast_ne_zero.2 hM.ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  have : HasEnoughRootsOfUnity (PadicAlgCl p) M :=
    AlgebraicClosure.hasEnoughRootsOfUnity ℚ_[p] M
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) M
  obtain ⟨P, hPm, hP0, hPind⟩ := h M hM hpM ζ hζ
  obtain ⟨q, rfl⟩ := exists_eval_eq_of_mem_levelRootsIntegralSpan hζ hb
  rw [← eval₂_modByMonic_eq_self_of_root (p := q) hP0] at hb1 ⊢
  have hc := hPind _ (degree_modByMonic_lt q hPm) hb1
  rw [eval₂_eq_sum_range, Finset.smul_sum]
  refine AddSubgroup.sum_mem _ (fun i _ => ?_)
  refine AddSubgroup.subset_closure ⟨(p : ℚ_[p])⁻¹ * ((q %ₘ P).coeff i : ℚ_[p]), ?_, ζ ^ i, ?_, ?_⟩
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    rw [norm_mul, norm_inv, Padic.norm_p, inv_inv]
    calc (p : ℝ) * ‖((q %ₘ P).coeff i : ℚ_[p])‖ ≤ p * (p : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (padicInt_norm_coe_le_inv_of_lt_one (hc i)) hp0.le
      _ = 1 := mul_inv_cancel₀ hp0.ne'
  · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · rw [padicIntToAlgClosure_mul, smul_smul]

theorem Red_of_Irr (h : residuePowersIndependent p) : integralSpanReduction p :=
  Red_of_RedM (levelSpanReduction_of_Irr h)

theorem K0_discrete_of_Irr (h : residuePowersIndependent p) :
    ∀ a ∈ maxUnramified p, a ≠ 0 → ∃ n : ℤ, ‖a‖ = (p : ℝ) ^ n :=
  discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ (Red_of_Irr h)

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Red
