import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
set_option autoImplicit false
open NumberField
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.RamanujanTotallyReal
open ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem two_mem {F : Type} [Field F] (τ : F →+* ℂ) : ∃ x : ArchimedeanLanglandsParameter.W τ, x.1.val = ((2 : ℂ) : Quaternion ℝ) := by
  have h2 : ((2 : ℝ) : Quaternion ℝ) ≠ 0 := fun h => by
    have := congrArg QuaternionAlgebra.re h
    simp only [Quaternion.re_coe] at this
    exact absurd (this.trans rfl) two_ne_zero
  let u : (Quaternion ℝ)ˣ := Units.mk0 _ h2
  have hc : ∀ y : (Quaternion ℝ)ˣ, y * u = u * y := fun y => Units.ext (by
    simp only [Units.val_mul, u, Units.val_mk0]
    exact (Quaternion.coe_commutes _ _).symm)
  have hx : u ∈ ArchimedeanLanglandsParameter.W τ := by
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [Subgroup.mem_set_normalizer_iff]
      intro h
      rw [← hc h, mul_inv_cancel_right]
    · rw [Subgroup.mem_centralizer_iff]
      intro h _
      exact hc h
  refine ⟨⟨u, hx⟩, ?_⟩
  show ((2 : ℝ) : Quaternion ℝ) = _
  ext <;> simp [Quaternion.coeComplex]

theorem re_zero {F : Type} [Field F] {τ : F →+* ℂ} {n : ℕ} (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ))
    {b b' : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {l l' : Fin n → ℤ} {u u' : Fin n → ℂ}
    (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b l u) (h' : ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b' l' u') (h0 : ∀ i, (u' i).re = 0) (i : Fin n) : (u i).re = 0 := by
  obtain ⟨x, hx⟩ := two_mem τ
  have hch : ∀ (m : ℤ) (s : ℂ), ArchimedeanLanglandsParameter.complexQuasiCharacter m s 2 = (2 : ℂ) ^ (2 * s) := by
    intro m s
    simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  have e1 := h.1 x 2 i hx
  have e2 : ∀ j, a x (b' j) = ArchimedeanLanglandsParameter.complexQuasiCharacter (l' j) (u' j) 2 • b' j := fun j => h'.1 x 2 j hx
  obtain ⟨j, hj⟩ : ∃ j, b'.repr (b i) j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact b.ne_zero i (b'.repr.injective (by ext j; simp [hc j]))
  have key : b'.repr (a x (b i)) j = ArchimedeanLanglandsParameter.complexQuasiCharacter (l' j) (u' j) 2 * b'.repr (b i) j := by
    have hs : a x (b i) = ∑ k, (b'.repr (b i) k * ArchimedeanLanglandsParameter.complexQuasiCharacter (l' k) (u' k) 2) • b' k := by
      conv_lhs => rw [← b'.sum_repr (b i)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, e2, smul_smul]
    have hr := congrFun (b'.repr_sum_self fun k => b'.repr (b i) k * ArchimedeanLanglandsParameter.complexQuasiCharacter (l' k) (u' k) 2) j
    rw [hs, hr]
    ring
  rw [e1, map_smul, Finsupp.smul_apply, smul_eq_mul] at key
  have heq : ArchimedeanLanglandsParameter.complexQuasiCharacter (l i) (u i) 2 = ArchimedeanLanglandsParameter.complexQuasiCharacter (l' j) (u' j) 2 := mul_right_cancel₀ hj key
  rw [hch, hch] at heq
  have hn := congrArg norm heq
  have two : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [two, Complex.norm_cpow_eq_rpow_re_of_pos two_pos, Complex.norm_cpow_eq_rpow_re_of_pos two_pos] at hn
  have hl := congrArg Real.log hn
  rw [Real.log_rpow two_pos, Real.log_rpow two_pos] at hl
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have := mul_right_cancel₀ hlog hl
  simp [h0 j] at this
  exact this

theorem bdd_of_iso {x : LocalCorrespondence.LF} {n : ℕ} {V U : WD x n} (h : V.Iso U) (hV : ArtinGalois.ConverseMainTheoremsReduction.Bdd V) :
    ∃ C : ℝ, ∀ w i j, ‖U.ρ w i j‖ ≤ C := by
  obtain ⟨Y, -, hρ⟩ := h
  obtain ⟨C, hC⟩ := hV
  obtain ⟨X, rfl⟩ : ∃ X, Y = X⁻¹ := ⟨Y⁻¹, (inv_inv Y).symm⟩
  refine ⟨∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ‖X⁻¹.val a b‖ * C * ‖X.val c d‖, fun w i j => ?_⟩
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC w i j)
  have e : U.ρ w = X⁻¹.val * V.ρ w * X.val := by
    rw [← hρ w, mul_assoc, Units.inv_mul, mul_one]
  calc ‖U.ρ w i j‖ = ‖∑ c, (∑ b, X⁻¹.val i b * V.ρ w b c) * X.val c j‖ := by
        rw [e]; simp [Matrix.mul_apply]
    _ ≤ ∑ c, ∑ b, ‖X⁻¹.val i b‖ * C * ‖X.val c j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [norm_mul, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (norm_nonneg _)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC w b c) (norm_nonneg _)
    _ = ∑ b, ∑ c, ‖X⁻¹.val i b‖ * C * ‖X.val c j‖ := Finset.sum_comm
    _ ≤ _ := by
        refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
          Finset.sum_nonneg fun d _ => mul_nonneg (mul_nonneg (norm_nonneg _) hC0) (norm_nonneg _)) (Finset.mem_univ i))
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
        exact Finset.single_le_sum (f := fun d => ‖X⁻¹.val i b‖ * C * ‖X.val c d‖)
          (fun d _ => mul_nonneg (mul_nonneg (norm_nonneg _) hC0) (norm_nonneg _)) (Finset.mem_univ j)

theorem main (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) : ArtinGalois.ConverseMainTheoremsReduction.RamanujanRealPlaceRational := by
  intro a ε r hL f φ hf hb w hw c hc
  obtain ⟨v, hv⟩ := hb
  obtain ⟨n, fin, re, co, dimR, dimC, unr⟩ := φ
  obtain ⟨h, π, ψ, hπ, hrec, hX⟩ := hf
  simp only at h hv hc
  subst h
  obtain ⟨hfin, hre, -⟩ := hX
  simp only at hfin hre
  have hMain := hLent.fn.1
  obtain ⟨-, -, -, hCC⟩ := hMain.2.2 a ε r hL
  have hR : AutomorphicRepresentation.Ramanujan ℚ r := (hCC ℚ).2.2.1
  obtain ⟨C, hC⟩ := bdd_of_iso (hfin v) hv
  obtain ⟨-, hT, -⟩ := hR _ π ψ hπ.1 hπ.2.1 hrec (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨v, C, hC⟩)
  have key : ∀ (τ : ℚ →+* ℂ) (hτ : (InfinitePlace.mk τ).IsReal), ∀ c ∈ re (InfinitePlace.mk τ) hτ, c.2 = 0 := by
    intro τ hτ c hc
    obtain ⟨b, l, u, e, j, -, hW, -, hP⟩ := hre τ hτ
    obtain ⟨b', l', u', hW', h0⟩ := hT.2 τ
    rw [hP, Multiset.mem_sum] at hc
    obtain ⟨i, -, hi⟩ := hc
    have hu := re_zero (ψ.inf τ) hW hW' h0 i
    split_ifs at hi with h1 h2
    · rw [Multiset.mem_singleton.1 hi]; exact hu
    · rw [Multiset.mem_singleton.1 hi]; exact hu
    · exact absurd hi (Multiset.notMem_zero _)
  have hm : InfinitePlace.mk w.embedding = w := InfinitePlace.mk_embedding w
  have : ∀ w' (e : InfinitePlace.mk w.embedding = w') hw', ∀ c ∈ re w' hw', c.2 = 0 := by
    intro w' e hw'
    subst e
    exact key _ hw'
  exact this w hm hw c hc

end ArtinGaloisProofs.RamanujanTotallyReal

theorem ArtinGalois.ComparisonReductions.ramanujan_totally_real_reduction : ArtinGalois.ComparisonReductions.RamanujanRationalOfLocalGlobal := by
  unfold ArtinGalois.ComparisonReductions.RamanujanRationalOfLocalGlobal ArtinGalois.GaloisBaseChangeReductions.RamanujanRationalReduction
  exact fun _ hLent _ => ArtinGaloisProofs.RamanujanTotallyReal.main hLent
