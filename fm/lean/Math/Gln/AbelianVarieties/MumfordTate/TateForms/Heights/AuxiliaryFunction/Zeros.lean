import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateTensors.ConjugateTensors
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Holomorphy
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.Angle
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.ProductDecay
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelSpace.RationalReductionCred
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.ZerosConjugates
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.ZerosSizeBound

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}
variable {T : Type} {ν r p j : ℕ} [Fact p.Prime]

theorem Pt.zeros (hF : Facts g) (hg : 0 < g) (P : Pt g) {W : Submodule ℚ (Ten ℚ J (g + g))}
    (hW : AllFix P.X j W) : ∃ a : ℕ, ∀ (Q : ℝ) (ν r : ℕ) (S : Sys (g + g) ν r) (e : Fin r → ℤ)
      (ψ₀ : T → Ten (ZMod (p ^ ν)) J (g + g)), a ≤ Q → S.IsAdmissibleSystem₂ p Q → (∀ i, |e i| ≤ 1) →
      (∀ τ (ψ : T → Ten ℤ J (g + g)) s, IsSymplecticMatrix s → nm s ≤ Q ^ a → (∀ t i, |(ψ t i : ℝ)| ≤ Q ^ a) →
        ‖S.fe j ψ₀ e (tw τ (per (cx s))) (md _ ψ)‖ ≤ Real.exp (-Q ^ a)) →
      ∀ (γ : Mat ℚ (g + g)) (d : ℕ) (w : T → Ten ℚ J (g + g)) (ψ : T → Ten ℤ J (g + g)), IsSymplecticMatrix γ →
        Den d γ → d ≤ Real.exp Q → (∀ t, w t ∈ W) → (∀ t i, |(w t i : ℝ)| ≤ Q) →
        (∀ t, ev (w t) γ = fun i => (ψ t i : ℚ)) →
        S.fe j ψ₀ e (X0 (per (cx (P.k * qr γ)))) (md _ ψ) = 0 := by
  classical
  haveI := P.fin
  obtain ⟨C₁, hC₁0, hC₁⟩ := Sys.auxiliaryFunction_bound₂ (T := T) (J := J) g p
  obtain ⟨c₂, C₂, hc₂, hC₂, hdec⟩ := decay_prod hF
  obtain ⟨C₃, hred⟩ := exists_reduced g
  set nK : ℕ := Module.finrank ℚ P.K with hnK
  set A₁ : ℝ := 2 * ((g + g : ℕ) : ℝ) + |P.H| + 1 with hA₁
  set B₁ : ℝ := (((nK : ℝ) + 1) * (C₁ + ((g + g : ℕ) : ℝ)) * A₁ + C₂ + 1) / c₂ with hB₁
  set B₂ : ℝ := 5 * ((g + g : ℕ) : ℝ) * A₁ + ((g + g : ℕ) : ℝ) * A₁ +
    nK * (C₁ + ((g + g : ℕ) : ℝ)) * A₁ + 2 with hB₂
  set κ : ℝ := nm P.k⁻¹ with hκ
  set aJ : ℕ := 1 + (3 * C₃ + 1) * Fintype.card J with haJ
  set a : ℕ := 5 + 3 * C₃ + aJ + ⌈κ⌉₊ + (⌈B₁⌉₊ + 1) + ⌈B₂⌉₊ with ha_def
  refine ⟨a, ?_⟩
  intro Q ν r S e ψ₀ haQ hS he hyp γ d w ψ hγ hd hdQ hwW hwQ hψ
  have hcast : ∀ m : ℕ, m ≤ a → (m : ℝ) ≤ Q := fun m hm => le_trans (by exact_mod_cast hm) haQ
  have hQ5 : (5 : ℝ) ≤ Q := by exact_mod_cast hcast 5 (by omega)
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have hκQ : κ ≤ Q := (Nat.le_ceil κ).trans (hcast _ (by omega))
  have hB₁Q : B₁ < Q := by
    have := hcast (⌈B₁⌉₊ + 1) (by omega)
    push_cast at this
    linarith [Nat.le_ceil B₁]
  have hB₂Q : B₂ ≤ Q := (Nat.le_ceil B₂).trans (hcast _ (by omega))
  have h3C : 3 * C₃ ≤ a := by omega
  have haJa : aJ ≤ a := by omega
  have ha5 : 5 ≤ a := by omega
  have hpν : p ^ ν ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hN₁ : 12 * p ^ ν ≠ 0 := Nat.mul_ne_zero (by norm_num) hpν
  have hk : IsSymplecticMatrix (P.k * qr γ) := P.sp.mul (hγ.map (Rat.castHom ℝ))
  set Ω := per (cx (P.k * qr γ)) with hΩdef
  have hΩ : Sieg Ω := InU.sieg ⟨_, hk, Sim.refl _⟩
  obtain ⟨α, hα0, hαSm, hconj⟩ := P.exists_conj hF hW hγ hd
  set L : ℝ := ((g + g : ℕ) : ℝ) * (Q + 1) + |P.H| + 1 with hLdef
  have hk0 : (0 : ℝ) ≤ ((g + g : ℕ) : ℝ) := Nat.cast_nonneg _
  have hL1 : 1 ≤ L := by nlinarith [abs_nonneg P.H]
  have hLA : L ≤ A₁ * Q := by nlinarith [abs_nonneg P.H]
  have hM₀ : (2 * (d : ℝ)) ^ (g + g) * P.H ≤ Real.exp L := by
    by_cases hH : P.H ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hH).trans (Real.exp_pos _).le
    push_neg at hH
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2d : 2 * (d : ℝ) ≤ Real.exp (Q + 1) := by
      rw [Real.exp_add, mul_comm (Real.exp Q)]
      exact mul_le_mul he1 hdQ (Nat.cast_nonneg _) (by positivity)
    have hp : (2 * (d : ℝ)) ^ (g + g) ≤ Real.exp (((g + g : ℕ) : ℝ) * (Q + 1)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2d _
    have hHe : P.H ≤ Real.exp (|P.H| + 1) := by
      have := Real.add_one_le_exp (|P.H| + 1)
      linarith [le_abs_self P.H]
    calc (2 * (d : ℝ)) ^ (g + g) * P.H
        ≤ Real.exp (((g + g : ℕ) : ℝ) * (Q + 1)) * Real.exp (|P.H| + 1) :=
          mul_le_mul hp hHe hH.le (Real.exp_pos _).le
      _ = Real.exp L := by rw [← Real.exp_add, hLdef]; ring_nf
  have hαSm' : ∀ (N : ℕ) m, N ≠ 0 → IsSmallAlgebraicInteger (Real.exp L) (α * thetaConstantWithChar Ω (rr N m)) :=
    fun N m hN => (hαSm N m hN).mono hM₀
  have hβ : ∀ i0 : Fin (g + g), ∃ β : CharacteristicVector₂ (g + g), thetaConstantWithChar Ω (rr 12 (th i0 β)) ≠ 0 := by
    intro i0
    obtain ⟨β, hβ⟩ := hF.nz Ω hΩ (fun i => if i = i0 then 1 / 3 else 0)
    refine ⟨β, ?_⟩
    convert hβ using 2
    funext i
    simp only [rr, th, ch, Pi.add_apply]
    split_ifs <;> push_cast <;> ring
  choose β hβ using hβ
  set E : ℕ := 5 * (g + g) * ν * S.D with hE
  set Pz : ℂ := ∏ i0, (α • thetaConstantWithChar Ω) (rr 12 (th i0 (β i0))) with hPz
  have hPz0 : Pz ≠ 0 := Finset.prod_ne_zero_iff.2 fun i0 _ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hα0 (hβ i0)
  have hfe : S.fe j ψ₀ e (α • X0 Ω) (md _ ψ) = α ^ E * S.fe j ψ₀ e (X0 Ω) (md _ ψ) :=
    Sys.auxiliaryFunction_smul α
  suffices hx : S.fe j ψ₀ e (α • X0 Ω) (md _ ψ) * Pz = 0 by
    rw [hfe] at hx
    rcases mul_eq_zero.1 hx with h | h
    · exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hα0)
    · exact absurd h hPz0
  have hSmfe : IsSmallAlgebraicInteger (Real.exp (C₁ * Q ^ 3 * L)) (S.fe j ψ₀ e (α • X0 Ω) (md _ ψ)) :=
    (hC₁ ν r j S ψ₀ (md _ ψ) e (α • X0 Ω) Q L hS hQ1 hL1 he).2 fun β m =>
      (small_smul_theta_value_of_small hαSm' hpν β m).mono (by rw [one_mul])
  have hSmPz : IsSmallAlgebraicInteger (Real.exp L ^ (g + g)) Pz := by
    have := small_finset_prod₂ Finset.univ (H := Real.exp L)
      (x := fun i0 => (α • thetaConstantWithChar Ω) (rr 12 (th i0 (β i0)))) (fun i0 _ => hαSm' 12 _ (by norm_num))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hHx : 1 ≤ Real.exp (C₁ * Q ^ 3 * L) * Real.exp L ^ (g + g) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (one_le_pow₀ (Real.one_le_exp (by linarith)))
  have hGen : ∀ σ : ℂ ≃ₐ[P.K] ℂ, ‖σ (S.fe j ψ₀ e (α • X0 Ω) (md _ ψ) * Pz)‖ ≤
      Real.exp (C₁ * Q ^ 3 * L) * (C₂ * Real.exp L ^ (g + g) * Real.exp (-c₂ * (Q ^ 3) ^ 2)) +
        Real.exp L ^ E * Real.exp (-Q ^ a) * Real.exp L ^ (g + g) := by
    intro σ
    obtain ⟨γ', U, χ, G, hγ', hGs, hGM, hC, hψ'⟩ := hconj σ (12 * p ^ ν) hN₁
    have hGM' : ∀ x, ‖G x‖ ≤ Real.exp L := fun x => (hGM x).trans hM₀
    have hψ'' : ∀ t, ∃ ψt : Ten ℤ J (g + g), (ev (w t) γ' = fun i => (ψt i : ℚ)) ∧
        ∀ i, ((12 * p ^ ν : ℕ) : ℤ) ∣ ev ψt U i - χ ^ j * ψ t i :=
      fun t => hψ' (w t) (hwW t) (ψ t) (hψ t)
    choose ψ' hψ'1 hψ'2 using hψ''
    have hk' : IsSymplecticMatrix (P.k * qr γ') := P.sp.mul (hγ'.map (Rat.castHom ℝ))
    have hpc : ((((p ^ ν : ℕ) : ℤ)) : ℝ) ≠ 0 := by exact_mod_cast hpν
    have hσx : σ (S.fe j ψ₀ e (α • X0 Ω) (md _ ψ) * Pz) =
        σ (S.fe j ψ₀ e (α • X0 Ω) (md _ ψ)) * ∏ i0, G (rr 12 (U *ᵥ th i0 (β i0))) := by
      rw [map_mul, hPz, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i0 _ => ?_
      have := hC.1 (((p ^ ν : ℕ) : ℤ) • th i0 (β i0))
      simp only [Matrix.mulVec_smul,
        divVector_smul_cancel _ (12 * p ^ ν) 12 hpc (by push_cast; ring)] at this
      exact this
    by_cases hcase : ∀ l : Fin (g + g) → ℤ, l ≠ 0 → 1 ≤ Q ^ 3 * ‖(P.k * qr γ') *ᵥ zr l‖
    · have hQ3 : (2 : ℝ) ≤ Q ^ 3 := by
        have : Q ≤ Q ^ 3 := by simpa using pow_le_pow_right₀ hQ1 (show 1 ≤ 3 by norm_num)
        linarith
      obtain ⟨b, hb, hbn⟩ := hred (P.k * qr γ') (Q ^ 3) hk' hQ3 hcase
      set binv : Mat ℤ (g + g) := -(StandardAlternatingMatrix₂ ℤ g * bᵀ * StandardAlternatingMatrix₂ ℤ g) with hbinv
      have hbinv_eq : b⁻¹ = binv := hb.inv_eq
      have hbb : b * binv = 1 := by
        rw [← hbinv_eq]
        exact Matrix.mul_nonsing_inv b ((Matrix.isUnit_iff_isUnit_det b).1 hb.isUnit)
      have hbinvSp : IsSymplecticMatrix binv := by rw [← hbinv_eq]; exact hb.inv
      set s := P.k * qr γ' * b.map (Int.cast : ℤ → ℝ) with hs
      have hsSp : IsSymplecticMatrix s := hk'.mul (hb.map (Int.castRingHom ℝ))
      have hC' : Conj σ.toRingEquiv (12 * p ^ ν) (α • thetaConstantWithChar Ω)
          (fun x => G (b.map (Int.cast : ℤ → ℝ) *ᵥ x)) (binv * U) χ := by
        refine ⟨fun m => ?_, hC.2.1, fun i k => ?_⟩
        · rw [hC.1 m]; show _ = G _; rw [map_intCast_mulVec_divVector, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hbb,
            Matrix.one_mul]
        · have e : (binv * U)ᵀ * StandardAlternatingMatrix₂ ℤ g * (binv * U) = Uᵀ * StandardAlternatingMatrix₂ ℤ g * U := by
            rw [Matrix.transpose_mul]
            calc Uᵀ * binvᵀ * StandardAlternatingMatrix₂ ℤ g * (binv * U) = Uᵀ * (binvᵀ * StandardAlternatingMatrix₂ ℤ g * binv) * U := by
                  simp only [Matrix.mul_assoc]
              _ = _ := by rw [show binvᵀ * StandardAlternatingMatrix₂ ℤ g * binv = StandardAlternatingMatrix₂ ℤ g from hbinvSp]
          rw [e]; exact hC.2.2 i k
      have hψs : ∀ t i, ((12 * p ^ ν : ℕ) : ℤ) ∣ ev (ev (ψ' t) b) (binv * U) i - χ ^ j * ψ t i := by
        intro t i
        rw [ev_mul, ← Matrix.mul_assoc, hbb, Matrix.one_mul]
        exact hψ'2 t i
      obtain ⟨c, τ, hc, -, hσfe⟩ := auxiliaryFunction_conjugate_eq hF P hg hS ψ₀ e σ α hsSp
        (signSection_comp_mulVec hF hk' hb hGs) (M := Real.exp L) (fun x => hGM' _) hC' hψs
      have hnm_s : nm s ≤ Q ^ a := by
        refine hbn.trans ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ hQ1 h3C
      have hdetk : IsUnit P.k.det := (Matrix.isUnit_iff_isUnit_det _).1 P.sp.isUnit
      have hK : qr γ' * b.map (Int.cast : ℤ → ℝ) = P.k⁻¹ * s := by
        rw [hs, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hdetk]
      have hnmK : nm (P.k⁻¹ * s) ≤ Q * Q ^ (3 * C₃) := by
        refine (matrixNorm_mul_le₄ _ _).trans ?_
        refine mul_le_mul hκQ ?_ (matrixNorm_nonneg₅ _) hQ0
        exact hbn.trans (by rw [← pow_mul])
      have hψb : ∀ t i, |((ev (ψ' t) b i : ℤ) : ℝ)| ≤ Q ^ a := by
        intro t i
        refine (abs_tensorAction_le_mul_entrySumNorm_pow (hψ'1 t) b hK (hwQ t) hQ0 i).trans ?_
        calc Q * nm (P.k⁻¹ * s) ^ Fintype.card J ≤ Q * (Q * Q ^ (3 * C₃)) ^ Fintype.card J :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (matrixNorm_nonneg₅ _) hnmK _) hQ0
          _ = Q ^ aJ := by rw [haJ]; ring
          _ ≤ Q ^ a := pow_le_pow_right₀ hQ1 haJa
      have hyp' := hyp τ (fun t => ev (ψ' t) b) s hsSp hnm_s hψb
      have h1 : ‖σ (S.fe j ψ₀ e (α • X0 Ω) (md _ ψ))‖ ≤ Real.exp L ^ E * Real.exp (-Q ^ a) := by
        rw [hσfe, Sys.auxiliaryFunction_smul, norm_mul, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc E) hyp' (norm_nonneg _)
          (by positivity)
      have h2 : ‖∏ i0, G (rr 12 (U *ᵥ th i0 (β i0)))‖ ≤ Real.exp L ^ (g + g) := by
        rw [norm_prod]
        calc ∏ i0, ‖G (rr 12 (U *ᵥ th i0 (β i0)))‖ ≤ ∏ _i0 : Fin (g + g), Real.exp L :=
              by gcongr with i0 _; exact hGM' _
          _ = _ := by simp
      rw [hσx, norm_mul]
      calc _ ≤ Real.exp L ^ E * Real.exp (-Q ^ a) * Real.exp L ^ (g + g) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · push_neg at hcase
      obtain ⟨l, hl0, hl⟩ := hcase
      obtain ⟨c, τ, -, hX', hσfe⟩ := auxiliaryFunction_conjugate_eq hF P hg hS ψ₀ e σ α hk' hGs hGM' hC hψ'2
      have h1 : ‖σ (S.fe j ψ₀ e (α • X0 Ω) (md _ ψ))‖ ≤ Real.exp (C₁ * Q ^ 3 * L) := by
        rw [hσfe]
        exact ((hC₁ ν r j S ψ₀ (md _ ψ') e _ Q L hS hQ1 hL1 he).1 hX').1
      have hcop3 : IsCoprime U.det 3 :=
        (hC.coprime hN₁).2.of_isCoprime_of_dvd_right ⟨8 * (p : ℤ) ^ ν, by push_cast; ring⟩
      have h2 := hdec (P.k * qr γ') G (Real.exp L) (Q ^ 3) l U β hk' hGs hGM'
        (pow_pos (by linarith) 3) hl0 hl.le hcop3
      rw [hσx, norm_mul]
      calc _ ≤ Real.exp (C₁ * Q ^ 3 * L) *
            (C₂ * Real.exp L ^ (g + g) * Real.exp (-c₂ * (Q ^ 3) ^ 2)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hEQ : (E : ℝ) ≤ 5 * ((g + g : ℕ) : ℝ) * Q ^ 2 := by
    have hν : (ν : ℝ) ≤ Q := hS.2.2.1
    have hD : (S.D : ℝ) ≤ Q := hS.2.2.2.1
    rw [hE]; push_cast
    have := mul_le_mul hν hD (Nat.cast_nonneg _) hQ0
    nlinarith
  refine eq_zero_of_small_over (K := P.K) (hSmfe.mul hSmPz) hHx hGen ?_
  have i1 := exp_mul_gaussian_mul_pow_lt_half (k := g + g) (m := nK) hC₁0 hc₂ hC₂ hQ1 hL1 hLA hB₁Q
  have i2 := exp_pow_mul_exp_neg_pow_mul_lt_half (k := g + g) (m := nK) (E := E) (a := a) hC₁0 hQ1 hL1 hLA ha5 hEQ hB₂Q
  rw [add_mul]
  linarith

end MumfordTateTateForms
