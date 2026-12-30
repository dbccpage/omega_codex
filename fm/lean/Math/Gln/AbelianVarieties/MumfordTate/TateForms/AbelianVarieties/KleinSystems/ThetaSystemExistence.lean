import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.GaloisRepresentation
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.EntireFunctions.ZeroSetNull

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

noncomputable def bsysF (Θ : Klein K n g ι Rel) (x : Fin n → ℂ) (b : Fin g → ℂ) : ℂ :=
  -(1 / 2) * ((Θ.η *ᵥ x) ⬝ᵥ (Θ.P *ᵥ x)) - (Θ.η *ᵥ x) ⬝ᵥ b

noncomputable def bsysT (Θ : Klein K n g ι Rel) (F : (Fin g → ℂ) → ℂ) (x : Fin n → ℂ)
    (b : Fin g → ℂ) : ℂ := exp (bsysF Θ x b) * F (Θ.P *ᵥ x + b)

theorem differentiable_of_entire {F : (Fin g → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ) : Differentiable ℂ F :=
  fun b => (hF b trivial).differentiableAt

theorem analyticOnNhd_univ_partialDeriv {F : (Fin g → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ) (k) :
    AnalyticOnNhd ℂ (pd k F) Set.univ := fun b _ =>
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1 : Fin g → ℂ)).analyticAt _).comp
    (hF.fderiv b trivial)

theorem partialDeriv_twistedTranslate (Θ : Klein K n g ι Rel) {F : (Fin g → ℂ) → ℂ} (hF : Differentiable ℂ F) (x k) :
    pd k (bsysT Θ F x) = bsysT Θ (fun z => pd k F z - (Θ.η *ᵥ x) k * F z) x := by
  ext b
  let L : (Fin g → ℂ) →L[ℂ] ℂ := ∑ j, (Θ.η *ᵥ x) j • ContinuousLinearMap.proj j
  have hL : ∀ b, L b = (Θ.η *ᵥ x) ⬝ᵥ b := fun b => by simp [L, dotProduct]
  have h1 : HasFDerivAt (bsysF Θ x) (-L) b := by
    have := (L.hasFDerivAt (x := b)).const_sub (-(1 / 2) * ((Θ.η *ᵥ x) ⬝ᵥ (Θ.P *ᵥ x)))
    simp only [hL] at this
    exact this
  have h2 : HasFDerivAt (fun b => F (Θ.P *ᵥ x + b)) (fderiv ℂ F (Θ.P *ᵥ x + b)) b := by
    exact (hF (Θ.P *ᵥ x + b)).hasFDerivAt.comp b ((hasFDerivAt_id b).const_add (Θ.P *ᵥ x))
  rw [pd, show fderiv ℂ (bsysT Θ F x) b = _ from (h1.cexp.mul h2).fderiv]
  simp [hL, bsysT, pd]
  ring

theorem partialDeriv_sub_const_mul {F G : (Fin g → ℂ) → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (c : ℂ) (k z) : pd k (fun z => F z - c * G z) z = pd k F z - c * pd k G z := by
  rw [pd, show fderiv ℂ (fun z => F z - c * G z) z = _ from
    ((hF z).hasFDerivAt.sub ((hG z).hasFDerivAt.const_mul c)).fderiv]
  simp [pd]

theorem analyticOnNhd_twistedTranslate_theta (Θ : Klein K n g ι Rel) (i) : AnalyticOnNhd ℂ
    (fun p : (Fin n → ℂ) × (Fin g → ℂ) => bsysT Θ (Θ.θ i) p.1 p.2) Set.univ := by
  intro p _
  have hx : ∀ a, AnalyticAt ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => p.1 a) p := fun a =>
    ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin g → ℂ)) :
      _ →L[ℂ] ℂ).analyticAt p
  have hb : ∀ a, AnalyticAt ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => p.2 a) p := fun a =>
    ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin g → ℂ)) :
      _ →L[ℂ] ℂ).analyticAt p
  have hM : ∀ (M : Matrix (Fin g) (Fin n) ℂ) k,
      AnalyticAt ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => (M *ᵥ p.1) k) p := fun M k => by
    simp only [mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul (hx a)
  refine AnalyticAt.mul (AnalyticAt.cexp (AnalyticAt.sub (analyticAt_const.mul ?_) ?_)) ?_
  · exact Finset.analyticAt_fun_sum _ fun k _ => (hM _ k).mul (hM _ k)
  · exact Finset.analyticAt_fun_sum _ fun k _ => (hM _ k).mul (hb k)
  · exact (Θ.an i _ trivial).comp (f := fun p : (Fin n → ℂ) × (Fin g → ℂ) => Θ.P *ᵥ p.1 + p.2)
      (analyticAt_pi_iff.2 fun k => (hM _ k).add (hb k))

theorem twistedTranslate_theta_quasiperiodic (Θ : Klein K n g ι Rel) (i) (l : Fin n → ℤ) : ∃ ε : ℂ, ‖ε‖ = 1 ∧
    ((∀ a, 8 ∣ l a) → ε = 1) ∧ ∀ x b, bsysT Θ (Θ.θ i) (x + zc l) b
      = ε * exp (Real.pi * I * IntMatrixBilinearForm Θ.E x (zc l)) * bsysT Θ (Θ.θ i) x b := by
  obtain ⟨ε, h1, h2, h3⟩ := Θ.per i l
  refine ⟨ε, h1, h2, fun x b => ?_⟩
  have e : bsysF Θ (x + zc l) b + (Θ.η *ᵥ zc l) ⬝ᵥ (Θ.P *ᵥ x + b + (1 / 2 : ℂ) • Θ.P *ᵥ zc l)
      = Real.pi * I * IntMatrixBilinearForm Θ.E x (zc l) + bsysF Θ x b := by
    simp only [bsysF, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linear_combination (1 / 2) * Θ.leg x (zc l)
  have e' := congrArg exp e
  rw [exp_add, exp_add] at e'
  rw [bsysT, bsysT, mulVec_add, add_right_comm, h3]
  linear_combination ε * Θ.θ i (Θ.P *ᵥ x + b) * e'

theorem exists_twistedTranslate_theta_eq_mul_exp (Θ : Klein K n g ι Rel) (i) (a : Fin n) : ∃ (b : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧
    ∀ x, bsysT Θ (Θ.θ i) x b = κ * exp (2 * Real.pi * I * x a) * bsysT Θ (Θ.θ i) x 0 := by
  obtain ⟨l, hl⟩ : ∃ l : Fin n → ℤ, Θ.E *ᵥ l = Pi.single a 1 := by
    obtain ⟨E', hE⟩ := Θ.unit.exists_right_inv
    exact ⟨E' *ᵥ Pi.single a 1, by rw [mulVec_mulVec, hE, one_mulVec]⟩
  have hE : ∀ x, IntMatrixBilinearForm Θ.E x (zc l) = x a := fun x => by
    have : ∀ i, ∑ j, x i * (Θ.E i j : ℂ) * zc l j = x i * ((Θ.E *ᵥ l) i : ℤ) := fun i => by
      simp [mulVec, dotProduct, zc, Finset.mul_sum, mul_assoc]
    simp [IntMatrixBilinearForm, this, hl, Pi.single_apply]
  obtain ⟨ε, h1, -, h3⟩ := Θ.per i l
  have hε : ε ≠ 0 := by rintro rfl; simp at h1
  refine ⟨Θ.P *ᵥ zc l, ε * exp ((1 / 2) * ((Θ.η *ᵥ zc l) ⬝ᵥ (Θ.P *ᵥ zc l))),
    mul_ne_zero hε (exp_ne_zero _), fun x => ?_⟩
  have e : bsysF Θ x (Θ.P *ᵥ zc l) + (Θ.η *ᵥ zc l) ⬝ᵥ (Θ.P *ᵥ x + (1 / 2 : ℂ) • Θ.P *ᵥ zc l)
      = (1 / 2) * ((Θ.η *ᵥ zc l) ⬝ᵥ (Θ.P *ᵥ zc l)) + 2 * Real.pi * I * x a + bsysF Θ x 0 := by
    simp only [bsysF, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero, ← hE x]
    linear_combination Θ.leg x (zc l)
  have e' := congrArg exp e
  rw [exp_add, exp_add, exp_add] at e'
  rw [bsysT, bsysT, h3, add_zero]
  linear_combination ε * Θ.θ i (Θ.P *ᵥ x) * e'

theorem klein_theta_zero_mem [NumberField K] (Θ : Klein K n g ι Rel) (i) : Θ.θ i 0 ∈ K := by
  refine fixed_mem_int K fun σ hσ => ?_
  obtain ⟨U, -, h, -⟩ := Θ.law σ hσ 1 one_ne_zero
  have h0 : rq 1 (0 : Fin n → ℤ) = 0 := by ext; simp [rq]
  simpa [h0] using h 0 i

theorem exists_klein_additionFormula [NumberField K] (Θ : Klein K n g ι Rel) (i j) : ∃ B : ι → ι → ι → ι → K,
    ∀ z c, Θ.θ i (z + c) * Θ.θ j (z - c)
      = ∑ p, ∑ q, ∑ r, ∑ s, (B p q r s : ℂ) * (Θ.θ p z * Θ.θ q z * (Θ.θ r c * Θ.θ s c)) := by
  classical
  obtain ⟨p₀, q₀, κ, hp, hq, h⟩ := Θ.riemannTheta₂ i j
  choose J w hw using Θ.even
  refine ⟨fun p q r s => ∑ u, if J u = s then κ p q r u * w u /
    (⟨_, klein_theta_zero_mem Θ p₀⟩ * ⟨_, klein_theta_zero_mem Θ q₀⟩) else 0, fun z c => ?_⟩
  rw [eq_div_of_mul_eq (mul_ne_zero hp hq) (h z c 0)]
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  simp only [IntermediateField.coe_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (J u) (fun s _ hs => by simp [hs.symm]) (by simp)]
  simp only [zero_add, zero_sub, hw, if_true]
  push_cast
  ring

theorem Klein.exists_thetaSystem_of_klein [NumberField K] (Θ : Klein K n g ι Rel) (hn : n ≠ 0) (hJ : Θ.Jets) :
    ∃ X : GalRep K n, Nonempty (ThetaSystem₂ X g ι) ∧ ∀ (γ : ℂ ≃ₐ[K] ℂ) (N : ℕ), N ≠ 0 →
      ∃ U, Rel γ.toRingEquiv N U ∧ U.map (Int.cast : ℤ → ZMod N) = X.r N γ := by
  obtain ⟨X, hχ, hX⟩ := Θ.exists_rep hn
  have law : ∀ (γ : ℂ ≃ₐ[K] ℂ) (N : ℕ), N ≠ 0 → ∃ U, Rel γ.toRingEquiv N U ∧
      U.map (Int.cast : ℤ → ZMod N) = X.r N γ ∧ ∀ m i, γ (bsysT Θ (Θ.θ i) (rq N m) 0)
        = bsysT Θ (Θ.θ i) (rq N (U *ᵥ m)) 0 := by
    intro γ N hN
    obtain ⟨U, h1, h2, -⟩ := Θ.law γ.toRingEquiv (fun z hz => γ.commutes ⟨z, hz⟩) N hN
    have h3 : ∀ m i, γ (bsysT Θ (Θ.θ i) (rq N m) 0) = bsysT Θ (Θ.θ i) (rq N (U *ᵥ m)) 0 := by
      intro m i
      simp only [bsysT, bsysF, dotProduct_zero, sub_zero, add_zero]
      exact h2 m i
    refine ⟨U, h1, hX γ N hN U fun m => ⟨(γ (exp (bsysF Θ (rq N m) 0)))⁻¹ *
      exp (bsysF Θ (rq N (U *ᵥ m)) 0), fun i => ?_⟩, h3⟩
    have h4 := h3 m i
    simp only [bsysT, add_zero, map_mul] at h4
    have h5 : γ (exp (bsysF Θ (rq N m) 0)) ≠ 0 := by simp
    rw [mul_assoc, ← h4, inv_mul_cancel_left₀ h5]
  refine ⟨X, ?_, fun γ N hN => (law γ N hN).imp fun U h => ⟨h.1, h.2.1⟩⟩
  choose W hW using hJ.1
  choose H hH using hJ.2
  choose B hB using exists_klein_additionFormula Θ
  choose Nu hNu using Θ.null
  have hd := fun i => differentiable_of_entire (Θ.an i)
  have hdd := fun i k => differentiable_of_entire (analyticOnNhd_univ_partialDeriv (Θ.an i) k)
  have quad : ∀ (c : ι → ι → K) x b, ∑ p, ∑ q, (c p q : ℂ) *
      (bsysT Θ (Θ.θ p) x b * bsysT Θ (Θ.θ q) x b) = exp (bsysF Θ x b) ^ 2 * ∑ p, ∑ q, (c p q : ℂ) *
        (Θ.θ p (Θ.P *ᵥ x + b) * Θ.θ q (Θ.P *ᵥ x + b)) := fun c x b => by
    simp only [bsysT, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  refine ⟨{
    o := Θ.o
    Y := fun i => bsysT Θ (Θ.θ i)
    an := analyticOnNhd_twistedTranslate_theta Θ
    E := Θ.E
    per := fun i l x b => ?_
    per_o := fun l => (twistedTranslate_theta_quasiperiodic Θ Θ.o l).imp fun ε h => ⟨h.1, h.2.2⟩
    W := W
    wr := fun k i j x b => ?_
    H := H
    hs := fun k l x b => ?_
    B := B
    fe := fun i j x x' b b' => ?_
    Nu := Nu
    null := fun i x b => ?_
    shift := exists_twistedTranslate_theta_eq_mul_exp Θ Θ.o
    law := fun γ N hN => (law γ N hN).imp fun U h => h.2
    nz := fun x => (Θ.nz _).imp fun i h => mul_ne_zero (exp_ne_zero _) h
    ne := ?_
    inj := fun N hN m m' c h a => ?_
    chi := hχ }⟩
  · obtain ⟨ε, -, h2, h3⟩ := twistedTranslate_theta_quasiperiodic Θ i (8 • l)
    have : IntMatrixBilinearForm Θ.E x (zc (8 • l)) = 8 * IntMatrixBilinearForm Θ.E x (zc l) := by
      simp only [IntMatrixBilinearForm, zc, Finset.mul_sum, Pi.smul_apply, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by push_cast; ring
    rw [h3, h2 (fun a => by simp), this, one_mul]
    congr 2; ring
  · rw [quad, ← hW, partialDeriv_twistedTranslate Θ (hd i), partialDeriv_twistedTranslate Θ (hd j)]
    simp only [bsysT]; ring
  · rw [quad, ← hH, partialDeriv_twistedTranslate Θ (hd _) x k, partialDeriv_twistedTranslate Θ (hd _) x l,
      partialDeriv_twistedTranslate Θ (F := fun z => pd l (Θ.θ Θ.o) z - (Θ.η *ᵥ x) l * Θ.θ Θ.o z)
        ((hdd _ l).sub ((hd _).const_mul _))]
    simp only [bsysT, partialDeriv_sub_const_mul (hdd _ l) (hd _)]; ring
  · have e : bsysF Θ (x + x') (b + b') + bsysF Θ (x - x') (b - b')
        = bsysF Θ x b + bsysF Θ x b + (bsysF Θ x' b' + bsysF Θ x' b') := by
      simp only [bsysF, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
        dotProduct_sub]
      ring
    have e' := congrArg exp e
    simp only [exp_add] at e'
    have a1 : Θ.P *ᵥ (x + x') + (b + b') = Θ.P *ᵥ x + b + (Θ.P *ᵥ x' + b') := by
      rw [mulVec_add]; abel
    have a2 : Θ.P *ᵥ (x - x') + (b - b') = Θ.P *ᵥ x + b - (Θ.P *ᵥ x' + b') := by
      rw [mulVec_sub]; abel
    simp only [bsysT]
    rw [mul_mul_mul_comm, e', a1, a2, hB]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  · have e : bsysF Θ (x + x) (b + b) = (4 : ℕ) * bsysF Θ x b := by
      simp only [bsysF, mulVec_add, add_dotProduct, dotProduct_add]
      push_cast; ring
    have a1 : Θ.P *ᵥ (x + x) + (b + b) = Θ.P *ᵥ x + b + (Θ.P *ᵥ x + b) := by
      rw [mulVec_add]; abel
    simp only [bsysT]
    rw [mul_pow, hNu, e, exp_nat_mul, a1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  · obtain ⟨z, hz⟩ := Θ.ne
    obtain ⟨x, rfl⟩ := Θ.onto z
    exact ⟨x, mul_ne_zero (exp_ne_zero _) (by simpa using hz)⟩
  · have hr : ∀ m : Fin n → ℤ, rc (fun a => (m a : ℝ) / N) = rq N m := fun m => by
      ext a; simp [rc, rq]
    obtain ⟨t, ht⟩ := Θ.inj (fun a => (m a : ℝ) / N) (fun a => (m' a : ℝ) / N)
      ((exp (bsysF Θ (rq N m) 0))⁻¹ * (c * exp (bsysF Θ (rq N m') 0))) (fun i => by
        have h4 := h i
        simp only [bsysT, add_zero] at h4
        rw [hr, hr, mul_assoc, mul_assoc, ← h4, inv_mul_cancel_left₀ (exp_ne_zero _)]) a
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have : m a = m' a + N * t := by
      have : (m a : ℝ) = m' a + N * t := by rw [← ht]; field_simp; ring
      exact_mod_cast this
    simp [this]

end MumfordTateTateForms
