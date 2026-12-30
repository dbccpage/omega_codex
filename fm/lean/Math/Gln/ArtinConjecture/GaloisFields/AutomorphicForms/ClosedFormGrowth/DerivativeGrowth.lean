import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedFormGrowth.EntryBounds
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix Complex ArtinGalois.Z Filter Topology
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.z6eta
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem rho_bd (Cξ : (K →+* ℂ) → ℝ) (Dξ mξ : (K →+* ℂ) → ℕ) (hC0 : ∀ σ, 0 ≤ Cξ σ)
    (hten : ∀ (γ : GL (Fin N) K) (b b' : ℝ), 0 ≤ b' → (∀ σ : K →+* ℂ, ∀ i j, ‖σ (γ.val i j)‖ ≤ b) →
      (∀ σ : K →+* ℂ, ∀ i j, ‖σ ((γ⁻¹).val i j)‖ ≤ b') →
      ∀ p q, ‖X.tensorRepMatrix (fun σ => γ.val.map σ) p q‖ ≤ ∏ σ, Cξ σ * (1 + b') ^ Dξ σ * ((N.factorial : ℝ) * b ^ N) ^ mξ σ)
    (dual : Bool) (g : GL (Fin N) K) {K₀ s : ℝ} {q : ℕ} (K0 : 0 ≤ K₀) (hs : 1 ≤ s)
    (hg : ∀ σ : K →+* ℂ, ∀ i j, ‖σ (g.val i j)‖ ≤ K₀ * s ^ q)
    (hgi : ∀ σ : K →+* ℂ, ∀ i j, ‖σ ((g⁻¹).val i j)‖ ≤ K₀ * s ^ q) :
    ‖mv (X.ρ dual g)‖ ≤ Fintype.card X.δ * ((∏ σ, Cξ σ * (1 + K₀) ^ Dξ σ * ((N.factorial : ℝ) * K₀ ^ N) ^ mξ σ) *
      s ^ (∑ σ, q * (Dξ σ + N * mξ σ))) := by
  have hsq : 1 ≤ s ^ q := one_le_pow₀ hs
  have hb0 : 0 ≤ K₀ * s ^ q := by positivity
  have hprod : (∏ σ, Cξ σ * (1 + K₀ * s ^ q) ^ Dξ σ * ((N.factorial : ℝ) * (K₀ * s ^ q) ^ N) ^ mξ σ) ≤
      (∏ σ, Cξ σ * (1 + K₀) ^ Dξ σ * ((N.factorial : ℝ) * K₀ ^ N) ^ mξ σ) * s ^ (∑ σ, q * (Dξ σ + N * mξ σ)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun σ _ => by have := hC0 σ; positivity) fun σ _ => ?_
    have h1 : 1 + K₀ * s ^ q ≤ (1 + K₀) * s ^ q := by nlinarith
    have hC := hC0 σ
    calc Cξ σ * (1 + K₀ * s ^ q) ^ Dξ σ * ((N.factorial : ℝ) * (K₀ * s ^ q) ^ N) ^ mξ σ ≤
        Cξ σ * ((1 + K₀) * s ^ q) ^ Dξ σ * ((N.factorial : ℝ) * (K₀ * s ^ q) ^ N) ^ mξ σ := by gcongr
      _ = _ := by rw [mul_pow (1 + K₀) (s ^ q) (Dξ σ), pow_mul, pow_add, pow_mul]; ring
  refine mv_norm _ (mul_nonneg (Finset.prod_nonneg fun σ _ => by have := hC0 σ; positivity) (by positivity)) fun P Q => ?_
  cases dual
  · exact (hten g _ _ hb0 hg hgi P Q).trans hprod
  · show ‖(X.tensorRepMatrix fun σ => (g⁻¹).val.map σ) Q P‖ ≤ _
    exact (hten g⁻¹ _ _ hb0 hgi (by simpa using hg) Q P).trans hprod

theorem main (n : ℕ) : ∃ M : ℕ, ∀ k : ℕ, ∀ dual (η : X.ValuedDifferentialForm n), X.Closed dual η → ∀ a, ∃ C : ℝ,
    ∀ x ∈ X.cone, ‖iteratedFDeriv ℝ k (η · a) x‖ ≤ C * X.sz x ^ (M + k) := by
  obtain ⟨Cξ, Dξ, mξ, hC0, hten⟩ := norm_tensor_entry_le X
  obtain ⟨Mρ, hMρ⟩ : ∃ m, m = ∑ σ, (N * Fintype.card X.Φ + 1) * (Dξ σ + N * mξ σ) := ⟨_, rfl⟩
  refine ⟨Mρ + n, fun k dual η hη a => ?_⟩
  obtain ⟨C, A, hC, hCc, hsupp⟩ := hη.cpt
  obtain ⟨c', K₀, c'0, K0, hrep⟩ := rep_bd X hC hCc A a
  have hsm : ∀ b, ∀ y ∈ X.cone, ContDiffAt ℝ ∞ (η · b) y := fun b y hy =>
    (hη.smooth b).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hy)
  have hk : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  have hB1 : ∀ b : FiniteAdelicGeneralLinear₂ K N, ∃ B : ℝ, ∀ x₀ ∈ C, ‖iteratedFDeriv ℝ k (η · b) x₀‖ ≤ B := fun b =>
    hC.exists_bound_of_continuousOn fun y hy => ((hsm b y (hCc hy)).continuousAt_iteratedFDeriv hk).continuousWithinAt
  choose B hB using hB1
  obtain ⟨Bk, hBkd⟩ : ∃ t, t = ∑ b ∈ A, max (B b) 0 := ⟨_, rfl⟩
  have Bk0 : 0 ≤ Bk := hBkd ▸ Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hBk : ∀ b ∈ A, ∀ x₀ ∈ C, ‖iteratedFDeriv ℝ k (η · b) x₀‖ ≤ Bk := fun b hb x₀ hx₀ =>
    (hB b x₀ hx₀).trans ((le_max_left _ _).trans (hBkd ▸ Finset.single_le_sum (f := fun b => max (B b) 0)
      (fun _ _ => le_max_right _ _) hb))
  obtain ⟨Kρ, hKρ⟩ : ∃ t, t = ∏ σ, Cξ σ * (1 + K₀) ^ Dξ σ * ((N.factorial : ℝ) * K₀ ^ N) ^ mξ σ := ⟨_, rfl⟩
  have Kρ0 : 0 ≤ Kρ := hKρ ▸ Finset.prod_nonneg fun σ _ => by have := hC0 σ; positivity
  have Cst0 : 0 ≤ Fintype.card X.δ * Kρ * (4 * N ^ 2 / c') ^ (n + k) * Bk := by positivity
  refine ⟨Fintype.card X.δ * Kρ * (4 * N ^ 2 / c') ^ (n + k) * Bk, ?_⟩
  have key : ∀ x ∈ X.cone, η x a ≠ 0 → ‖iteratedFDeriv ℝ k (η · a) x‖ ≤
      Fintype.card X.δ * Kρ * (4 * N ^ 2 / c') ^ (n + k) * Bk * X.sz x ^ (Mρ + n + k) := by
    intro x hx hne
    obtain ⟨g, r, hr, x₀, hx₀, a₀, ha₀, u, hu, hxe, hae⟩ := hsupp x hx a hne
    obtain ⟨hgb, hgib, hL2⟩ := hrep g r hr x₀ hx₀ a₀ ha₀ u hu hae
    subst hxe
    obtain ⟨hs1, -⟩ := sz_ge X (r • X.act g x₀)
    have hLx : ScaledInverseActionEquiv X g r hr (r • X.act g x₀) = x₀ := by
      rw [Lq_apply, act_smul, ← ArtinGaloisProofs.z6quo.act_mul, inv_mul_cancel, ArtinGaloisProofs.z6quo.act_one, smul_smul,
        inv_mul_cancel₀ hr.ne', one_smul]
    have back : ∀ z, X.act g (r • ScaledInverseActionEquiv X g r hr z) = z := fun z => by
      rw [Lq_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel,
        ArtinGaloisProofs.z6quo.act_one]
    let L : X.H →L[ℝ] X.H := (ScaledInverseActionEquiv X g r hr : X.H →L[ℝ] X.H)
    have hTb : ∀ w0 : X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ),
        ‖(mv (X.ρ dual g)).compContinuousAlternatingMap (w0.compContinuousLinearMap L)‖ ≤
          ‖mv (X.ρ dual g)‖ * ‖L‖ ^ n * ‖w0‖ := fun w0 => by
      calc _ ≤ ‖mv (X.ρ dual g)‖ * ‖w0.compContinuousLinearMap L‖ :=
            ContinuousLinearMap.norm_compContinuousAlternatingMap_le _ _
        _ ≤ ‖mv (X.ρ dual g)‖ * (‖w0‖ * ‖L‖ ^ Fintype.card (Fin n)) :=
            mul_le_mul_of_nonneg_left (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _)
              (norm_nonneg (mv (X.ρ dual g)))
        _ = _ := by rw [Fintype.card_fin]; ring
    let T0 := (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ X.H (X.δ → ℂ) (X.δ → ℂ) (Fin n)
        (mv (X.ρ dual g))).comp (ContinuousAlternatingMap.compContinuousLinearMapCLM (F := X.δ → ℂ) (ι := Fin n) L)
    let T :=
      LinearMap.mkContinuous (E := X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ)) (F := X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ))
        T0.toLinearMap (‖mv (X.ρ dual g)‖ * ‖L‖ ^ n) hTb
    have hid : ∀ y ∈ X.cone, η y a = T (η (ScaledInverseActionEquiv X g r hr y) a₀) := by
      intro y hy
      have hy' : ScaledInverseActionEquiv X g r hr y ∈ X.cone := by
        rw [Lq_apply]; exact ArtinGaloisProofs.z6quo.smul_cone X (inv_pos.2 hr) (ArtinGaloisProofs.z6quo.act_cone X g⁻¹ hy)
      refine ContinuousAlternatingMap.ext fun v => ?_
      have h1 := hη.eqv g (r • ScaledInverseActionEquiv X g r hr y) (ArtinGaloisProofs.z6quo.smul_cone X hr hy') (a₀ * u) (fun i => r • ScaledInverseActionEquiv X g r hr (v i))
      simp only [back] at h1
      rw [← mul_assoc, ← hae] at h1
      show η y a v = X.ρ dual g *ᵥ η (ScaledInverseActionEquiv X g r hr y) a₀ (fun i => ScaledInverseActionEquiv X g r hr (v i))
      rw [h1, ← hη.lev u hu (ScaledInverseActionEquiv X g r hr y) hy' a₀]
      exact congrArg (fun w => X.ρ dual g *ᵥ w) (hη.scale r hr (ScaledInverseActionEquiv X g r hr y) hy' (a₀ * u) (fun i => ScaledInverseActionEquiv X g r hr (v i)))
    have hev : (η · a) =ᶠ[𝓝 (r • X.act g x₀)] T ∘ ((η · a₀) ∘ ScaledInverseActionEquiv X g r hr) := by
      filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy
      exact hid y hy
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    have hfL : ContDiffAt ℝ ∞ ((η · a₀) ∘ ScaledInverseActionEquiv X g r hr) (r • X.act g x₀) := by
      have := hsm a₀ (ScaledInverseActionEquiv X g r hr (r • X.act g x₀)) (by rw [hLx]; exact hCc hx₀)
      exact this.comp _ (ScaledInverseActionEquiv X g r hr).contDiff.contDiffAt
    have h1 := ContinuousLinearMap.iteratedFDeriv_comp_left (F := X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ))
      (G := X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ)) T hfL hk
    have hTc : ‖iteratedFDeriv ℝ k (T ∘ ((η · a₀) ∘ ScaledInverseActionEquiv X g r hr)) (r • X.act g x₀)‖ ≤
        ‖mv (X.ρ dual g)‖ * ‖L‖ ^ n * ‖iteratedFDeriv ℝ k ((η · a₀) ∘ ScaledInverseActionEquiv X g r hr) (r • X.act g x₀)‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
      have e : iteratedFDeriv ℝ k (T ∘ ((η · a₀) ∘ ScaledInverseActionEquiv X g r hr)) (r • X.act g x₀) m =
          T (iteratedFDeriv ℝ k ((η · a₀) ∘ ScaledInverseActionEquiv X g r hr) (r • X.act g x₀) m) := by rw [h1]; rfl
      rw [e]
      calc _ ≤ ‖mv (X.ρ dual g)‖ * ‖L‖ ^ n * ‖iteratedFDeriv ℝ k ((η · a₀) ∘ ScaledInverseActionEquiv X g r hr) (r • X.act g x₀) m‖ :=
            hTb _
        _ ≤ ‖mv (X.ρ dual g)‖ * ‖L‖ ^ n * (‖iteratedFDeriv ℝ k ((η · a₀) ∘ ScaledInverseActionEquiv X g r hr) (r • X.act g x₀)‖ *
            ∏ i, ‖m i‖) := mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ m) (by positivity)
        _ = _ := by ring
    have h2 : iteratedFDeriv ℝ k ((η · a₀) ∘ ScaledInverseActionEquiv X g r hr) (r • X.act g x₀) =
        (iteratedFDeriv ℝ k (η · a₀) (ScaledInverseActionEquiv X g r hr (r • X.act g x₀))).compContinuousLinearMap fun _ => L := by
      have := (ScaledInverseActionEquiv X g r hr).iteratedFDerivWithin_comp_right (η · a₀) uniqueDiffOn_univ
        (Set.mem_univ (ScaledInverseActionEquiv X g r hr (r • X.act g x₀))) k
      rwa [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at this
    have h3 : ‖iteratedFDeriv ℝ k ((η · a₀) ∘ ScaledInverseActionEquiv X g r hr) (r • X.act g x₀)‖ ≤ Bk * ‖L‖ ^ k := by
      rw [h2]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hLx]
      exact mul_le_mul_of_nonneg_right (hBk a₀ ha₀ x₀ hx₀) (by positivity)
    have hLn : ‖L‖ ≤ 4 * N ^ 2 / c' * X.sz (r • X.act g x₀) := by
      have := Lq_norm X g hr (b := r * X.sz (r • X.act g x₀) / c') (by positivity) hL2
      calc _ ≤ 4 * N ^ 2 * (r * X.sz (r • X.act g x₀) / c' / r) := this
        _ = _ := by field_simp
    have hρn := rho_bd X Cξ Dξ mξ hC0 hten dual g K0 hs1 hgb hgib
    rw [← hMρ, ← hKρ] at hρn
    calc _ ≤ ‖mv (X.ρ dual g)‖ * ‖L‖ ^ n * ‖iteratedFDeriv ℝ k ((η · a₀) ∘ ScaledInverseActionEquiv X g r hr) (r • X.act g x₀)‖ := hTc
      _ ≤ (‖mv (X.ρ dual g)‖ * ‖L‖ ^ n) * (Bk * ‖L‖ ^ k) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (Fintype.card X.δ * (Kρ * X.sz (r • X.act g x₀) ^ Mρ) * (4 * N ^ 2 / c' * X.sz (r • X.act g x₀)) ^ n) *
          (Bk * (4 * N ^ 2 / c' * X.sz (r • X.act g x₀)) ^ k) := by gcongr
      _ = Fintype.card X.δ * Kρ * (4 * N ^ 2 / c') ^ (n + k) * Bk * X.sz (r • X.act g x₀) ^ (Mρ + n + k) := by ring
  intro x hx
  by_cases hcl : x ∈ closure {y | y ∈ X.cone ∧ η y a ≠ 0}
  · have hne : (𝓝[{y | y ∈ X.cone ∧ η y a ≠ 0}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hc1 : ContinuousAt (fun y => ‖iteratedFDeriv ℝ k (η · a) y‖) x :=
      ((hsm a x hx).continuousAt_iteratedFDeriv hk).norm
    have hc2 : ContinuousAt (fun y => Fintype.card X.δ * Kρ * (4 * N ^ 2 / c') ^ (n + k) * Bk *
        X.sz y ^ (Mρ + n + k)) x := continuousAt_const.mul ((sz_cont X hx).pow _)
    exact le_of_tendsto_of_tendsto (hc1.tendsto.mono_left nhdsWithin_le_nhds) (hc2.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y (hy : y ∈ {y | y ∈ X.cone ∧ η y a ≠ 0}) => key y hy.1 hy.2)
  · have h0 : (η · a) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl, (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy hyc
      show η y a = 0
      by_contra h
      exact hy (subset_closure ⟨hyc, h⟩)
    rw [(h0.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg Cst0 (pow_nonneg (zero_le_one.trans (sz_ge X x).1) _)

end ArtinGaloisProofs.z6eta
