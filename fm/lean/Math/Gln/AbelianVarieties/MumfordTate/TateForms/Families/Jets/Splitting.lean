import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.RegularRepresentation

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
section
variable {R S P Q β G : Type} [CommRing R] [CommRing S] [CommRing P] [CommRing Q] [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (y : R →+* S) (ev : R →+* P) (fr : β → S) (ind : ∀ p : β → R, ∑ i, y (p i) * fr i = 0 → p = 0)
  (loc : ∀ f, ∃ q, IsUnit (ev q) ∧ ∃ p : β → R, y q * f = ∑ i, y (p i) * fr i)
include ind loc
theorem exists_conjugate_diagonalizable_representation [Nonempty β] {d : ℕ} (e : β ≃ G × Fin d) (γ : P →+* Q) (hγ : Function.Injective γ) (T : G → S →+* Q) (hT : ∀ σ p, T σ (y p) = γ (ev p))
    (a : S) (a₀ : P) (ha : ∀ σ, T σ a = γ a₀) (b : G → S) (hb : ∀ x, fr x = b (e x).1 * a ^ ((e x).2 : ℕ)) (B : Matrix G G Q) (hB : ∀ σ i, B σ i = T σ (b i))
    (uB : IsUnit B) (𝒜 : Polynomial R) (r₀ : 𝒜.eval₂ y a = 0) (r₁ : IsUnit (𝒜.derivative.eval₂ ev a₀)) (s : Matrix G β P)
    (hs : ∀ i x, s i x = if i = (e x).1 then a₀ ^ ((e x).2 : ℕ) else 0) :
    ∃ (A : S →+* Matrix β β P) (u : β → P) (Λ : S →+* Matrix G G P) (s' : Matrix β G P), (∀ p, A (y p) = ev p • 1) ∧ (∀ x, A (fr x) *ᵥ u = Pi.single x 1) ∧
      (∀ p, Λ (y p) = ev p • 1) ∧ s * s' = 1 ∧ ∀ f, s * A f = Λ f * s ∧ s' * Λ f = A f * s' ∧ B * (Λ f).map γ = diagonal (T · f) * B := by
  classical
  obtain ⟨A, u, hAy, hAu, hAT⟩ := exists_regular_representation_of_frame (Q := Q) y ev fr ind loc
  obtain ⟨x0⟩ := ‹Nonempty β›
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, (i : ℕ) = 0 := ⟨⟨0, (e x0).2.pos⟩, rfl⟩
  have hBs : ∀ σ i, (B * s.map γ) σ i = T σ (fr i) := by
    intro σ i
    rw [Matrix.mul_apply, Finset.sum_eq_single (e i).1]
    · simp [hs, hB, hb, ha]
    · intro j _ hj; simp [hs, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hK : ∀ f, B * (s * A f).map γ = diagonal (fun σ => T σ f) * (B * s.map γ) := by
    intro f
    ext σ x
    rw [Matrix.map_mul, ← Matrix.mul_assoc, Matrix.mul_apply, diagonal_mul]
    simp_rw [hBs, Matrix.map_apply]
    rw [← hAT γ (T σ) (hT σ) f x, map_mul]
  have h2 : (T (e x0).1).comp y = γ.comp ev := RingHom.ext (hT (e x0).1)
  have hroot : (𝒜.map ev).IsRoot a₀ := by
    have h1 := congrArg (T (e x0).1) r₀
    rw [Polynomial.hom_eval₂, ha, map_zero, h2, ← Polynomial.hom_eval₂] at h1
    show (𝒜.map ev).eval a₀ = 0
    rw [Polynomial.eval_map]
    exact hγ (h1.trans (map_zero γ).symm)
  obtain ⟨𝒜₂, hfac⟩ : ∃ q, (Polynomial.X - Polynomial.C a₀) * q = 𝒜.map ev :=
    ⟨_, Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot⟩
  have hu2 : IsUnit (𝒜₂.eval a₀) := by
    have h3 : (𝒜.map ev).derivative.eval a₀ = 𝒜₂.eval a₀ := by
      rw [← hfac]; simp
    rw [← h3, Polynomial.derivative_map, Polynomial.eval_map]; exact r₁
  have hAroot : Polynomial.aeval (A a) (𝒜.map ev) = 0 := by
    have h1 := congrArg A r₀
    have h4 : A.comp y = (algebraMap P (Matrix β β P)).comp ev := by
      ext1 p; rw [RingHom.comp_apply, RingHom.comp_apply, hAy, Algebra.algebraMap_eq_smul_one]
    rw [Polynomial.hom_eval₂, map_zero, h4] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h1
  have hEA : Polynomial.aeval (A a) 𝒜₂ * A a = a₀ • Polynomial.aeval (A a) 𝒜₂ := by
    have h5 : Polynomial.aeval (A a) (𝒜₂ * (Polynomial.X - Polynomial.C a₀)) = 0 := by
      rw [mul_comm, hfac, hAroot]
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_sub, sub_eq_zero] at h5
    rw [h5, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
  have hcA : ∀ f, Commute (A f) (A a) := fun f => by
    show A f * A a = A a * A f
    rw [← map_mul, ← map_mul, mul_comm]
  have hcomm : ∀ f (q : Polynomial P), A f * Polynomial.aeval (A a) q = Polynomial.aeval (A a) q * A f := by
    intro f q
    refine Polynomial.induction_on' q (fun p q hp hq => ?_) (fun n c => ?_)
    · rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul, ((hcA f).pow_right n).eq]
  have hsa : s * A a = a₀ • s := by
    have h6 : B * (s * A a).map γ = B * (a₀ • s).map γ := by
      have h7 : (a₀ • s).map γ = γ a₀ • s.map γ := by ext i x; simp
      rw [hK a, h7, Matrix.mul_smul]; ext σ x; simp [Matrix.diagonal_mul, ha]
    obtain ⟨U, hU⟩ := uB
    obtain ⟨V, hVB⟩ : ∃ V : Matrix G G Q, V * B = 1 := ⟨((U⁻¹ : (Matrix G G Q)ˣ) : Matrix G G Q), by rw [← hU]; exact U.inv_mul⟩
    have h8 : (s * A a).map γ = (a₀ • s).map γ := by
      calc (s * A a).map γ = (V * B) * (s * A a).map γ := by rw [hVB, Matrix.one_mul]
        _ = V * (B * (s * A a).map γ) := by rw [Matrix.mul_assoc]
        _ = V * (B * (a₀ • s).map γ) := by rw [h6]
        _ = (a₀ • s).map γ := by rw [← Matrix.mul_assoc, hVB, Matrix.one_mul]
    exact Matrix.map_injective hγ h8
  have hsn : ∀ n : ℕ, s * A a ^ n = a₀ ^ n • s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ (A a), ← Matrix.mul_assoc, ih, Matrix.smul_mul, hsa, smul_smul, pow_succ a₀]
  have hsq : ∀ q : Polynomial P, s * Polynomial.aeval (A a) q = q.eval a₀ • s := by
    intro q
    refine Polynomial.induction_on' q (fun p q hp hq => ?_) (fun n c => ?_)
    · rw [map_add, Matrix.mul_add, hp, hq, Polynomial.eval_add, add_smul]
    · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, hsn, smul_smul, Polynomial.eval_monomial]
  obtain ⟨ε, hε⟩ : ∃ ε : Matrix β β P, ε = (↑hu2.unit⁻¹ : P) • Polynomial.aeval (A a) 𝒜₂ := ⟨_, rfl⟩
  have hsε : s * ε = s := by
    rw [hε, Matrix.mul_smul, hsq, smul_smul, IsUnit.val_inv_mul, one_smul]
  have hεc : ∀ f, ε * A f = A f * ε := by
    intro f; rw [hε, Matrix.smul_mul, Matrix.mul_smul, hcomm]
  have hεA : ε * A a = a₀ • ε := by
    rw [hε, Matrix.smul_mul, hEA, smul_comm]
  have hεAn : ∀ n : ℕ, ε * A a ^ n = a₀ ^ n • ε := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ (A a), ← Matrix.mul_assoc, ih, Matrix.smul_mul, hεA, smul_smul, pow_succ a₀]
  obtain ⟨ι₀, hι⟩ : ∃ M : Matrix β G P, ∀ x σ, M x σ = if x = e.symm (σ, i₀) then 1 else 0 :=
    ⟨Matrix.of fun x σ => if x = e.symm (σ, i₀) then 1 else 0, fun _ _ => rfl⟩
  have hsι : s * ι₀ = 1 := by
    ext τ σ
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm (σ, i₀))]
    · simp [hι, hs, Matrix.one_apply, hi₀]
    · intro x _ hx; simp [hι, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfr0 : ∀ x, fr x = a ^ ((e x).2 : ℕ) * fr (e.symm ((e x).1, i₀)) := by
    intro x; rw [hb, hb, Equiv.apply_symm_apply]; simp [hi₀, mul_comm]
  have hcol : ∀ x, (Pi.single x (1 : P) : β → P) = A a ^ ((e x).2 : ℕ) *ᵥ Pi.single (e.symm ((e x).1, i₀)) 1 := by
    intro x
    rw [← hAu, ← hAu, Matrix.mulVec_mulVec, ← map_pow, ← map_mul, ← hfr0]
  have hει : ε * ι₀ * s = ε := by
    have hkey : ∀ x, (ε * ι₀ * s) *ᵥ Pi.single x 1 = ε *ᵥ Pi.single x 1 := by
      intro x
      have hsx : s *ᵥ Pi.single x (1 : P) = a₀ ^ ((e x).2 : ℕ) • Pi.single (e x).1 1 := by
        ext τ; simp [Matrix.mulVec_single_one, hs, Pi.single_apply]
      have hιx : ι₀ *ᵥ Pi.single (e x).1 (1 : P) = Pi.single (e.symm ((e x).1, i₀)) 1 := by
        ext z; simp [Matrix.mulVec_single_one, hι, Pi.single_apply]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsx, Matrix.mulVec_smul, hιx, Matrix.mulVec_smul,
        hcol x, Matrix.mulVec_mulVec, hεAn, Matrix.smul_mulVec]
    ext i x
    have := congrFun (hkey x) i
    simpa [Matrix.mulVec_single_one] using this
  have hε2 : ε * ε = ε := by
    calc ε * ε = ε * ι₀ * s * ε := by rw [hει]
      _ = ε * ι₀ * (s * ε) := by simp only [Matrix.mul_assoc]
      _ = ε := by rw [hsε, hει]
  have hss' : s * (ε * ι₀) = 1 := by rw [← Matrix.mul_assoc, hsε, hsι]
  have hint : ∀ f, s * A f * (ε * ι₀) * s = s * A f := by
    intro f
    calc s * A f * (ε * ι₀) * s = s * A f * (ε * ι₀ * s) := by simp only [Matrix.mul_assoc]
      _ = s * (ε * A f) := by rw [hει, hεc, Matrix.mul_assoc]
      _ = s * A f := by rw [← Matrix.mul_assoc, hsε]
  let Λ : S →+* Matrix G G P :=
    { toFun := fun f => s * A f * (ε * ι₀)
      map_one' := by simp only [map_one, Matrix.mul_one]; exact hss'
      map_mul' := fun f g => by
        simp only [map_mul]
        conv_lhs => rw [← Matrix.mul_assoc s (A f) (A g), ← hint f]
        simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun f g => by simp [Matrix.mul_add, Matrix.add_mul] }
  have hΛ : ∀ f, Λ f = s * A f * (ε * ι₀) := fun f => rfl
  refine ⟨A, u, Λ, ε * ι₀, hAy, hAu, fun p => ?_, hss', fun f => ⟨?_, ?_, ?_⟩⟩
  · rw [hΛ, hAy, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hss']
  · rw [hΛ, hint]
  · rw [hΛ]
    calc ε * ι₀ * (s * A f * (ε * ι₀)) = ε * ι₀ * s * A f * (ε * ι₀) := by simp only [Matrix.mul_assoc]
      _ = A f * (ε * ε) * ι₀ := by rw [hει, hεc]; simp only [Matrix.mul_assoc]
      _ = A f * (ε * ι₀) := by rw [hε2, Matrix.mul_assoc]
  · rw [hΛ, Matrix.map_mul, ← Matrix.mul_assoc, hK f, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, hss',
      Matrix.map_one _ (map_zero γ) (map_one γ), Matrix.mul_one]
end
end MumfordTateTateForms.LU
