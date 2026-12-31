import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.RationalPolynomials
set_option autoImplicit false
noncomputable section
open Matrix
namespace ArtinAllFieldsLemmas.RationalPolynomialFunctions
open ArtinAllFieldsProofs.P3_11

variable {N : ℕ}

theorem eq_zero_of_rat {f : GL (Fin N) ℂ → ℂ}
    (hf : ∃ (D : ℕ) (P : MvPolynomial (Fin N × Fin N) ℂ), ∀ x : GL (Fin N) ℂ,
      f x * x.val.det ^ D = MvPolynomial.eval (fun z => x.val z.1 z.2) P)
    (h0 : ∀ h : GL (Fin N) ℚ, f (rationalToComplexGL h) = 0) : ∀ x, f x = 0 := by
  obtain ⟨D, P, hP⟩ := hf
  let dC : MvPolynomial (Fin N × Fin N) ℂ := MvPolynomial.map (algebraMap ℚ ℂ) rationalDetPoly
  have hd : ∀ a, MvPolynomial.eval a dC = (Matrix.of fun i j => a (i, j)).det := fun a => by
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, aeval_rationalDetPoly]
  have h : P * dC = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap ℚ ℂ))
      (fun _ => Set.infinite_range_of_injective (algebraMap ℚ ℂ).injective) fun a ha => ?_
    rw [map_zero, map_mul, hd]
    choose q hq using fun z => ha z (Set.mem_univ z)
    by_cases hdet : (Matrix.of fun i j => q (i, j)).det = 0
    · refine mul_eq_zero_of_right _ ?_
      have e : (Matrix.of fun i j => a (i, j)) = (Matrix.of fun i j => q (i, j)).map (algebraMap ℚ ℂ) := by
        ext i j; exact (hq (i, j)).symm
      rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_zero]
    · refine mul_eq_zero_of_left ?_ _
      let h := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
      have e : (fun z => (rationalToComplexGL h).val z.1 z.2) = a := by
        funext z; exact hq z
      rw [← e, ← hP, h0, zero_mul]
  intro x
  have := congrArg (MvPolynomial.eval fun z => x.val z.1 z.2) h
  rw [map_mul, map_zero, hd, ← hP] at this
  exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (det_ne x))).resolve_right (pow_ne_zero _ (det_ne x))

theorem exists_basis_matrix_of_span_eq_top {d : ℕ} (S : Set (Fin d → ℂ)) (h : Submodule.span ℂ S = ⊤) :
    ∃ M : Matrix (Fin d) (Fin d) ℂ, IsUnit M.det ∧ ∀ j, M j ∈ S := by
  obtain ⟨b, hb, hs, hli⟩ := exists_linearIndependent ℂ S
  let B : Module.Basis b ℂ (Fin d → ℂ) := Module.Basis.mk hli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs, h])
  let e : b ≃ Fin d := B.indexEquiv (Pi.basisFun ℂ (Fin d))
  refine ⟨Matrix.of fun j => ((e.symm j : b) : Fin d → ℂ), ?_, fun j => hb (e.symm j).2⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e.symm e.symm.injective

structure Normal (c : Fin N → ℤ) {d : ℕ} (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (P P' : Matrix (Fin d) (Fin d) ℂ)
    (i0 : Fin d) : Prop where
  inv : P' * P = 1
  rat : ∀ i j, RatPol fun g => (P' * ξ g * P) i j
  upper : ∀ b : GL (Fin N) ℂ, Up b.val → ∀ i, (P' * ξ b * P) i i0 = if i = i0 then chi c b.val else 0
  lower : ∀ b : GL (Fin N) ℂ, Lo b.val → ∀ j, (P' * ξ b * P) i0 j = if j = i0 then chi c b.val else 0

set_option maxHeartbeats 800000 in
theorem normal_exists (hBW : BorelWeil) {n d : ℕ} (c : Fin (n + 1) → ℤ) (hc : Antitone c)
    (ξ : GL (Fin (n + 1)) ℂ →* WeilDeligneTheory.Mat d ℂ) (hξ : DefiniteUnitaryGroup.IsHighestWeightRep c ξ) :
    ∃ P P' i0, Normal c ξ P P' i0 := by
  obtain ⟨⟨D, Pξ, hPξ⟩, ⟨hd, hirr⟩, v, hv, hvb⟩ := hξ
  obtain ⟨f, hf, f1, fu, fl⟩ := good_anti c hc
  have hid : ∀ x : GL (Fin (n + 1)) ℂ, Matrix.GeneralLinearGroup.map (RingHom.id ℂ) x = x := fun x =>
    Units.ext (by ext i j; rfl)
  let τ : Fin 1 → ℂ →+* ℂ := fun _ => RingHom.id ℂ
  let v' : (∀ _ : Fin 1, Fin d) → ℂ := fun p => v (p 0)
  let eq : (∀ _ : Fin 1, Fin d) ≃ Fin d := Equiv.funUnique (Fin 1) (Fin d)
  have hact : ∀ x, BorelWeilPolynomials.act τ (fun _ => ξ) x v' = fun p => (ξ x *ᵥ v) (p 0) := by
    intro x; funext p
    refine Fintype.sum_equiv eq _ _ fun q => ?_
    simp only [BorelWeilPolynomials.ent, τ, v', hid, Fin.prod_univ_one]
    rfl
  have hlam : ∀ t : GL (Fin (n + 1)) ℂ, BorelWeilPolynomials.lam τ (fun _ => c) t = chi c t.val := fun t => by
    simp [BorelWeilPolynomials.lam, chi, τ]
  obtain ⟨D₁, P₁, hP₁⟩ := hf
  have polarization_condition : BorelWeilPolynomials.IsPol τ f := by
    refine ⟨D₁, MvPolynomial.rename (fun z => ((0 : Fin 1), z.1, z.2)) (MvPolynomial.map (algebraMap ℚ ℂ) P₁), fun x => ?_⟩
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    simp only [τ, Fin.prod_univ_one, RingHom.id_apply]
    exact hP₁ x
  have hf : RatPol f := ⟨D₁, P₁, hP₁⟩
  have heqv : BorelWeilPolynomials.IsEqv τ (fun _ => c) f := by
    refine ⟨fun x m hm h1 => ?_, fun x t ht => ?_⟩
    · rw [fu x m hm]; simp [chi, h1]
    · rw [fu x t (fun i j hij => ht (ne_of_gt hij)), hlam]
  obtain ⟨ℓ, hℓ⟩ := (hBW ℂ (n + 1) 1 τ (fun a b _ => Subsingleton.elim a b) (fun _ => c) (fun _ => d) (fun _ => ξ)
    (fun _ => ⟨⟨D, Pξ, hPξ⟩, ⟨hd, hirr⟩, v, hv, hvb⟩) v'
    (fun h => hv (funext fun i => congrFun h fun _ => i))
    (fun b hb => by rw [hact, hlam, hvb b hb]; rfl) f).1 ⟨polarization_condition, heqv⟩
  let L : (Fin d → ℂ) →ₗ[ℂ] ℂ := ℓ ∘ₗ LinearMap.funLeft ℂ ℂ (fun p => p 0)
  have hL : ∀ x, f x = L (ξ x *ᵥ v) := fun x => by rw [hℓ x, hact]; rfl
  have hmul : ∀ x y w, ξ x *ᵥ (ξ y *ᵥ w) = ξ (x * y) *ᵥ w := fun x y w => by rw [mulVec_mulVec, map_mul]
  have hLv : L v = 1 := by rw [← f1, hL, map_one, one_mulVec]
  have horb : ∀ φ : (Fin d → ℂ) →ₗ[ℂ] ℂ, (∀ g, φ (ξ g *ᵥ v) = 0) → φ = 0 := by
    intro φ hφ
    rcases hirr (Submodule.span ℂ (Set.range fun g => ξ g *ᵥ v)) (fun g w hw => by
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨g', rfl⟩ := hw; exact Submodule.subset_span ⟨g * g', (hmul _ _ _).symm⟩
      | zero => simp
      | add a b _ _ ha hb => rw [mulVec_add]; exact add_mem ha hb
      | smul s a _ ha => rw [mulVec_smul]; exact Submodule.smul_mem _ _ ha) with h | h
    · exact absurd (h.le (Submodule.subset_span ⟨1, by simp⟩) : v ∈ (⊥ : Submodule ℂ (Fin d → ℂ))) (by simpa using hv)
    · refine LinearMap.ext_on h ?_
      rintro _ ⟨g, rfl⟩; exact hφ g
  have hpol' : ∀ (φ : (Fin d → ℂ) →ₗ[ℂ] ℂ) (w : Fin d → ℂ), ∃ (D : ℕ) (P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ),
      ∀ x : GL (Fin (n + 1)) ℂ, φ (ξ x *ᵥ w) * x.val.det ^ D = MvPolynomial.eval (fun z => x.val z.1 z.2) P := by
    intro φ w
    refine ⟨D, ∑ i, ∑ j, MvPolynomial.C (φ (Pi.single i 1) * w j) * Pξ i j, fun x => ?_⟩
    have e : φ (ξ x *ᵥ w) = ∑ i, φ (Pi.single i 1) * ∑ j, ξ x i j * w j := by
      conv_lhs => rw [pi_eq_sum_univ' (ξ x *ᵥ w)]
      simp [map_sum, mulVec, dotProduct, mul_comm]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, ← hPξ, e, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let S : Set (Fin d → ℂ) := insert v (Set.range fun h => ξ (rationalToComplexGL h) *ᵥ v - f (rationalToComplexGL h) • v)
  have hS : Submodule.span ℂ S = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun w => ?_
    by_contra hw
    obtain ⟨φ, hφw, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
    have h0 : ∀ s ∈ S, φ s = 0 := fun s hs => by
      have := Submodule.mem_map_of_mem (f := φ) (Submodule.subset_span (R := ℂ) hs)
      rwa [hφ, Submodule.mem_bot] at this
    have hv0 : φ v = 0 := h0 v (Set.mem_insert _ _)
    refine hφw (by rw [horb φ (eq_zero_of_rat (hpol' φ v) fun h => by
      simpa [hv0] using h0 _ (Set.mem_insert_of_mem _ ⟨h, rfl⟩))]; rfl)
  obtain ⟨U, hU, hUS⟩ := exists_basis_matrix_of_span_eq_top S hS
  obtain ⟨i0, hi0⟩ : ∃ i, U i = v := by
    by_contra hne
    simp only [not_exists] at hne
    have h0 : ∀ i, L (U i) = 0 := fun i => by
      rcases hUS i with h | ⟨h, hh⟩
      · exact absurd h (hne i)
      · rw [← hh]; simp [hL, hLv]
    have : L v = 0 := by
      rw [show v = (v ᵥ* U⁻¹) ᵥ* U by rw [vecMul_vecMul, nonsing_inv_mul _ hU, vecMul_one], vecMul_eq_sum, map_sum]
      simp [h0]
    rw [hLv] at this; exact one_ne_zero this
  have hLU : ∀ i, L (U i) = if i = i0 then 1 else 0 := by
    intro i
    by_cases hi : i = i0
    · rw [if_pos hi, hi, hi0, hLv]
    · rw [if_neg hi]
      rcases hUS i with h | ⟨h, hh⟩
      · exact absurd ((Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hU)).injective
          (show U i = U i0 by rw [hi0, h])) hi
      · rw [← hh]; simp [hL, hLv]
  let Lg : GL (Fin (n + 1)) ℂ → Fin d → ℂ := fun g j => L (ξ g *ᵥ Pi.single j 1)
  have hLg : ∀ g w, Lg g ⬝ᵥ w = L (ξ g *ᵥ w) := by
    intro g w
    conv_rhs => rw [pi_eq_sum_univ' w, mulVec_sum, map_sum]
    simp [Lg, dotProduct, mulVec_smul, mul_comm, -mulVec_single]
  have hS2 : Submodule.span ℂ (Set.range fun h => Lg (rationalToComplexGL h)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => ?_
    by_contra hy
    obtain ⟨φ, hφy, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
    let w : Fin d → ℂ := fun j => φ (Pi.single j 1)
    have hw : ∀ y, φ y = y ⬝ᵥ w := fun y => by
      conv_lhs => rw [pi_eq_sum_univ' y]
      simp [w, dotProduct]
    have h0 : ∀ g, L (ξ g *ᵥ w) = 0 := eq_zero_of_rat (hpol' L w) fun h => by
      have := Submodule.mem_map_of_mem (f := φ) (Submodule.subset_span (R := ℂ)
        (show Lg (rationalToComplexGL h) ∈ Set.range (fun h => Lg (rationalToComplexGL h)) from ⟨h, rfl⟩))
      rwa [hφ, Submodule.mem_bot, hw, hLg] at this
    let Z : Submodule ℂ (Fin d → ℂ) := ⨅ g, LinearMap.ker (L ∘ₗ Matrix.mulVecLin (ξ g))
    have hZ : ∀ x, x ∈ Z ↔ ∀ g, L (ξ g *ᵥ x) = 0 := fun x => by simp [Z, Submodule.mem_iInf]
    rcases hirr Z (fun g x hx => (hZ _).2 fun g' => by rw [hmul]; exact (hZ _).1 hx _) with h | h
    · have hw0 : w = 0 := by simpa [h] using (hZ w).2 h0
      exact hφy (by rw [hw, hw0, dotProduct_zero])
    · have := (hZ v).1 (h ▸ Submodule.mem_top) 1
      rw [map_one, one_mulVec, hLv] at this
      exact one_ne_zero this
  obtain ⟨Ψ, hΨ, hΨS⟩ := exists_basis_matrix_of_span_eq_top _ hS2
  choose k hk using hΨS
  let P := Uᵀ
  have hP : IsUnit P.det := by rwa [Matrix.det_transpose]
  have hent : ∀ g i j, (Ψ * ξ g * P) i j = L (ξ (rationalToComplexGL (k i) * g) *ᵥ U j) := by
    intro g i j
    rw [← hmul, ← hLg]
    show _ = (fun h => Lg (rationalToComplexGL h)) (k i) ⬝ᵥ _
    rw [hk i, Matrix.mul_assoc]
    rfl
  have hA : ∀ i j, RatPol fun g => (Ψ * ξ g * P) i j := by
    intro i j
    rcases hUS j with h | ⟨h, hh⟩
    · refine (hf.transl (k i) 1).of_eq fun g => ?_
      rw [hent, h, map_one, mul_one, hL]
    · obtain ⟨q, hq⟩ := hf.at_rat h
      refine ((hf.transl (k i) h).add ((RatPol.const (-q)).mul (hf.transl (k i) 1))).of_eq fun g => ?_
      rw [hent, ← hh, mulVec_sub, mulVec_smul, map_sub, map_smul, hmul, ← hL, ← hL, hq, map_one, mul_one]
      simp [smul_eq_mul]; ring
  choose G hG using fun i j => (hA i j).at_rat 1
  let Gq : Matrix (Fin d) (Fin d) ℚ := Matrix.of G
  have hGq : Ψ * P = Gq.map (algebraMap ℚ ℂ) := by
    ext i j
    have := hG i j
    simp only [map_one, Matrix.mul_one] at this
    rw [this]; simp [Gq]
  have hGd : IsUnit Gq.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have : IsUnit (Ψ * P).det := by rw [Matrix.det_mul]; exact hΨ.mul hP
    rw [hGq, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at this
    exact not_isUnit_zero this
  refine ⟨P, P⁻¹, i0, ⟨nonsing_inv_mul _ hP, fun i j => ?_, fun b hb i => ?_, fun b hb j => ?_⟩⟩
  · refine (RatPol.sum Finset.univ fun l _ => (RatPol.const (Gq⁻¹ i l)).mul (hA l j)).of_eq fun g => ?_
    have e : P⁻¹ * ξ g * P = Gq⁻¹.map (algebraMap ℚ ℂ) * (Ψ * ξ g * P) := by
      have e1 : Gq⁻¹.map (algebraMap ℚ ℂ) * (Ψ * P) = 1 := by
        rw [hGq, ← Matrix.map_mul, nonsing_inv_mul _ hGd, Matrix.map_one _ (map_zero _) (map_one _)]
      have e2 : P⁻¹ = Gq⁻¹.map (algebraMap ℚ ℂ) * Ψ :=
        Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc, e1])
      rw [e2]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_apply]
    simp
  · have h1 : (ξ b * P) *ᵥ Pi.single i0 1 = chi c b.val • v := by
      rw [← mulVec_mulVec, mulVec_single_one, show P.col i0 = v from hi0, hvb b hb]; rfl
    have h2 : P⁻¹ *ᵥ v = Pi.single i0 1 := by
      rw [← hi0, show U i0 = P *ᵥ Pi.single i0 1 by rw [mulVec_single_one]; rfl, mulVec_mulVec,
        nonsing_inv_mul _ hP, one_mulVec]
    have h3 : (P⁻¹ * ξ b * P) *ᵥ Pi.single i0 1 = chi c b.val • Pi.single i0 1 := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, h1, mulVec_smul, h2]
    have := congrFun h3 i
    rw [mulVec_single_one] at this
    simpa [Pi.single_apply] using this
  · have hrow : ∀ w, (P⁻¹ *ᵥ w) i0 = L w := by
      intro w
      have e : w = P *ᵥ (P⁻¹ *ᵥ w) := by rw [mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec]
      conv_rhs => rw [e, mulVec_eq_sum, map_sum]
      simp [P, hLU]
    have hlow : ∀ w, L (ξ b *ᵥ w) = chi c b.val * L w := by
      intro w
      have h := horb (L ∘ₗ Matrix.mulVecLin (ξ b) - chi c b.val • L) fun g => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Matrix.mulVecLin_apply,
          smul_eq_mul]
        rw [hmul, ← hL, ← hL, fl b g hb, sub_self]
      simpa [sub_eq_zero] using LinearMap.congr_fun h w
    have e : (P⁻¹ * ξ b * P) i0 j = (P⁻¹ *ᵥ (ξ b *ᵥ U j)) i0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]; rfl
    rw [e, hrow, hlow, hLU]
    split_ifs <;> simp

end ArtinAllFieldsLemmas.RationalPolynomialFunctions
