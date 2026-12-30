import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.EtaleChart.Part01

noncomputable section

namespace NonPolarizableAndCovers.ChartAux

open Polynomial

variable {n : ℕ}

def chgInv (a lam : Fin n → ℂ) (z₀ : ℂ) :
    Polynomial (MvPolynomial (Fin n) ℂ) →+* Polynomial (MvPolynomial (Fin n) ℂ) :=
  sub (fun i => MvPolynomial.X i - MvPolynomial.C (a i) + MvPolynomial.C (lam i * z₀))
    (fun i => MvPolynomial.C (-lam i)) (-z₀)

theorem chg_chgInv (a lam : Fin n → ℂ) (z₀ : ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    chg a lam z₀ (chgInv a lam z₀ F) = F := by
  have key : (chg a lam z₀).comp (chgInv a lam z₀) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro r
      have h2 : ((chg a lam z₀).comp (chgInv a lam z₀)).comp Polynomial.C =
          (RingHom.id _).comp Polynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [chg, chgInv]
        · intro i
          simp only [RingHom.comp_apply, chgInv, chg, etaleChart_lemma14, sub_X, map_add, map_sub, map_mul, map_neg,
            sub_CC, RingHom.id_apply, MvPolynomial.algebraMap_eq, Polynomial.C_add, Polynomial.C_sub,
            Polynomial.C_mul, Polynomial.C_neg, MvPolynomial.C_mul, MvPolynomial.C_neg]
          ring
      exact RingHom.congr_fun h2 r
    · simp only [RingHom.comp_apply, chgInv, chg, sub_X, map_add, sub_CC, RingHom.id_apply,
        MvPolynomial.algebraMap_eq, map_neg, Polynomial.C_neg, MvPolynomial.C_neg]
      ring
  exact RingHom.congr_fun key F

theorem chgInv_chg (a lam : Fin n → ℂ) (z₀ : ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    chgInv a lam z₀ (chg a lam z₀ F) = F := by
  have key : (chgInv a lam z₀).comp (chg a lam z₀) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro r
      have h2 : ((chgInv a lam z₀).comp (chg a lam z₀)).comp Polynomial.C =
          (RingHom.id _).comp Polynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [chg, chgInv]
        · intro i
          simp only [RingHom.comp_apply, chgInv, chg, etaleChart_lemma14, sub_X, map_add, map_sub, map_mul, map_neg,
            sub_CC, RingHom.id_apply, MvPolynomial.algebraMap_eq, Polynomial.C_add, Polynomial.C_sub,
            Polynomial.C_mul, Polynomial.C_neg, MvPolynomial.C_mul, MvPolynomial.C_neg]
          ring
      exact RingHom.congr_fun h2 r
    · simp only [RingHom.comp_apply, chgInv, chg, sub_X, map_add, sub_CC, RingHom.id_apply,
        MvPolynomial.algebraMap_eq, map_neg, Polynomial.C_neg, MvPolynomial.C_neg]
      ring
  exact RingHom.congr_fun key F

theorem etaleChart_lemma7 (a lam : Fin n → ℂ) (z₀ : ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    evp a z₀ (chgInv a lam z₀ F) = evp 0 0 F := by
  have key : (evp a z₀).comp (chgInv a lam z₀) = evp 0 0 := by
    apply Polynomial.ringHom_ext
    · intro r
      have h2 : ((evp a z₀).comp (chgInv a lam z₀)).comp Polynomial.C = (evp 0 0).comp Polynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [chgInv, evp]
        · intro i; simp [chgInv, evp]
      exact RingHom.congr_fun h2 r
    · simp [chgInv, evp]
  exact RingHom.congr_fun key F

theorem etaleChart_lemma8 (h : MvPolynomial (Fin n) ℂ) : evp 0 0 (Polynomial.C h) = MvPolynomial.eval 0 h := by
  simp [evp]

theorem etaleChart_lemma10 {f : Polynomial (MvPolynomial (Fin n) ℂ)} (ζ : AdjoinRoot f →+* ℂ)
    (hζC : ∀ c : ℂ, ζ (AdjoinRoot.of f (MvPolynomial.C c)) = c) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ζ (AdjoinRoot.mk f F) = evp (fun i => ζ (AdjoinRoot.of f (MvPolynomial.X i))) (ζ (AdjoinRoot.root f)) F := by
  have key : ζ.comp (AdjoinRoot.mk f) =
      evp (fun i => ζ (AdjoinRoot.of f (MvPolynomial.X i))) (ζ (AdjoinRoot.root f)) := by
    apply Polynomial.ringHom_ext
    · intro r
      have h2 : (ζ.comp (AdjoinRoot.mk f)).comp Polynomial.C =
          (evp (fun i => ζ (AdjoinRoot.of f (MvPolynomial.X i))) (ζ (AdjoinRoot.root f))).comp Polynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [evp, AdjoinRoot.mk_C, hζC]
        · intro i; simp [evp, AdjoinRoot.mk_C]
      exact RingHom.congr_fun h2 r
    · simp [evp, AdjoinRoot.mk_X]
  exact RingHom.congr_fun key F

theorem core {f g : Polynomial (MvPolynomial (Fin n) ℂ)} (hfm : f.Monic)
    (hcond : ∃ (p₁ p₂ : Polynomial (MvPolynomial (Fin n) ℂ)) (k : ℕ), Polynomial.derivative f * p₁ + f * p₂ = g ^ k)
    (ζ : AdjoinRoot f →+* ℂ) (hζC : ∀ c : ℂ, ζ (AdjoinRoot.of f (MvPolynomial.C c)) = c)
    (hζg : ζ (AdjoinRoot.mk f g) ≠ 0) :
    ∃ (Gh : Polynomial (MvPolynomial (Fin n) ℂ)) (h : MvPolynomial (Fin n) ℂ) (P : Polynomial (MvPolynomial (Fin n) ℂ)),
      g ∣ Gh ∧ ζ (AdjoinRoot.mk f Gh) ≠ 0 ∧ h ≠ 0 ∧ P.Monic ∧
      IsUnit (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) P.discr) ∧
      ∃ μ : AdjoinRoot f →+* AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h))),
        (∀ c : ℂ, μ (AdjoinRoot.of f (MvPolynomial.C c)) = algebraMap ℂ _ c) ∧
        IsUnit (μ (AdjoinRoot.mk f Gh)) ∧
        (∀ t, ∃ (F : Polynomial (MvPolynomial (Fin n) ℂ)) (k : ℕ),
          t * μ (AdjoinRoot.mk f Gh) ^ k = μ (AdjoinRoot.mk f F)) ∧
        (∀ F, μ (AdjoinRoot.mk f F) = 0 → ∃ k : ℕ, f ∣ Gh ^ k * F) := by
  classical
  set a : Fin n → ℂ := fun i => ζ (AdjoinRoot.of f (MvPolynomial.X i)) with ha
  set z₀ : ℂ := ζ (AdjoinRoot.root f) with hz₀
  have hev : ∀ F, ζ (AdjoinRoot.mk f F) = evp a z₀ F := etaleChart_lemma10 ζ hζC
  have hf0 : evp a z₀ f = 0 := by rw [← hev, AdjoinRoot.mk_self, map_zero]
  have hg0 : evp a z₀ g ≠ 0 := by rw [← hev]; exact hζg
  have hf1 : evp a z₀ (Polynomial.derivative f) ≠ 0 := by
    obtain ⟨p₁, p₂, k, hk⟩ := hcond
    intro h0
    have := congrArg (evp a z₀) hk
    rw [map_add, map_mul, map_mul, h0, hf0, map_pow] at this
    simp only [zero_mul, add_zero] at this
    exact pow_ne_zero k hg0 this.symm
  have hfne : f ≠ 0 := hfm.ne_zero
  obtain ⟨s, hsp, hsa⟩ := UniqueFactorizationMonoid.exists_prime_factors f hfne
  obtain ⟨q, hqs, hq0⟩ : ∃ q ∈ s, evp a z₀ q = 0 := by
    obtain ⟨u, hu⟩ := hsa
    have h1 : evp a z₀ s.prod * evp a z₀ (u : Polynomial (MvPolynomial (Fin n) ℂ)) = 0 := by
      rw [← map_mul, hu, hf0]
    have h2 : evp a z₀ (u : Polynomial (MvPolynomial (Fin n) ℂ)) ≠ 0 := (u.isUnit.map (evp a z₀)).ne_zero
    have h3 : evp a z₀ s.prod = 0 := (mul_eq_zero.1 h1).resolve_right h2
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h3
    obtain ⟨q, hq, hq0⟩ := h3
    exact ⟨q, hq, hq0⟩
  have hq : Prime q := hsp q hqs
  obtain ⟨r, hfr⟩ : q ∣ f := (Multiset.dvd_prod hqs).trans hsa.dvd
  have hd : evp a z₀ (Polynomial.derivative f) = evp a z₀ (Polynomial.derivative q) * evp a z₀ r := by
    rw [hfr, Polynomial.derivative_mul, map_add, map_mul, map_mul, hq0, zero_mul, add_zero]
  have hq1 : evp a z₀ (Polynomial.derivative q) ≠ 0 := fun h0 => hf1 (by rw [hd, h0, zero_mul])
  have hr0 : evp a z₀ r ≠ 0 := fun h0 => hf1 (by rw [hd, h0, mul_zero])
  set G := g * r with hGdef
  have hG : evp a z₀ G ≠ 0 := by rw [hGdef, map_mul]; exact mul_ne_zero hg0 hr0
  obtain ⟨lam, hlc, hroots⟩ := exists_dir a z₀ hq hq0 hq1 hG
  obtain ⟨hdeg, hcoeff⟩ := chg_deg a lam z₀ q
  set c := MvPolynomial.eval lam (bl a z₀ q).leadingCoeff with hc
  set D := (bl a z₀ q).natDegree with hD
  set Q := chg a lam z₀ q with hQdef
  have hcne : c ≠ 0 := hlc
  have hφne : bl a z₀ q ≠ 0 := by
    intro h0; apply hq.ne_zero; apply etaleChart_lemma5 a z₀; rw [map_zero]; exact h0
  have hD1 : D ≠ 0 := by
    intro h0
    have h1 : bl a z₀ q = Polynomial.C ((bl a z₀ q).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [etaleChart_lemma2, hq0, map_zero, Polynomial.C_0] at h1
    exact hφne h1
  have hQdeg : Q.natDegree = D :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hcoeff]; exact fun h0 => hcne (by simpa using h0))
  obtain ⟨P, hPdef⟩ : ∃ P : Polynomial (MvPolynomial (Fin n) ℂ), P = Polynomial.C (MvPolynomial.C c⁻¹) * Q :=
    ⟨_, rfl⟩
  have hCc : (MvPolynomial.C c⁻¹ : MvPolynomial (Fin n) ℂ) ≠ 0 := by simpa using inv_ne_zero hcne
  have hPdeg : P.natDegree = D := by rw [hPdef, Polynomial.natDegree_C_mul hCc, hQdeg]
  have hPm : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hPdeg, hPdef, Polynomial.coeff_C_mul, hcoeff, ← map_mul,
      inv_mul_cancel₀ hcne, map_one]
  have hQP : Q = Polynomial.C (MvPolynomial.C c) * P := by
    rw [hPdef, ← mul_assoc, ← Polynomial.C_mul, ← map_mul, mul_inv_cancel₀ hcne, map_one, Polynomial.C_1, one_mul]
  have hP0 : P.map (MvPolynomial.eval 0) = Polynomial.C c⁻¹ * sub a lam z₀ q := by
    rw [hPdef, Polynomial.map_mul, Polynomial.map_C, hQdef, chg_map_eval0, MvPolynomial.eval_C]
  have hP0m : (P.map (MvPolynomial.eval 0)).Monic := hPm.map _
  have hP0deg : (P.map (MvPolynomial.eval 0)).natDegree = D := by rw [hPm.natDegree_map, hPdeg]
  have hroots0 : (P.map (MvPolynomial.eval 0)).roots = (sub a lam z₀ q).roots := by
    rw [hP0, Polynomial.roots_C_mul _ (inv_ne_zero hcne)]
  set Gt := chg a lam z₀ G with hGt
  set ρ₁ := P.resultant (Polynomial.derivative P) D (D - 1) with hρ₁
  set ρ₂ := P.resultant Gt D Gt.natDegree with hρ₂
  have e1 : MvPolynomial.eval 0 ρ₁ = ((P.map (MvPolynomial.eval 0)).roots.map
      (fun x => (Polynomial.derivative (P.map (MvPolynomial.eval 0))).eval x)).prod := by
    rw [hρ₁, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map, ← hP0deg,
      Polynomial.resultant_eq_prod_eval _ _ _ (Polynomial.natDegree_derivative_le _) (IsAlgClosed.splits _),
      hP0m.leadingCoeff, one_pow, one_mul]
  have e2 : MvPolynomial.eval 0 ρ₂ = ((P.map (MvPolynomial.eval 0)).roots.map
      (fun x => (Gt.map (MvPolynomial.eval 0)).eval x)).prod := by
    rw [hρ₂, ← Polynomial.resultant_map_map, ← hP0deg,
      Polynomial.resultant_eq_prod_eval _ _ _ Polynomial.natDegree_map_le (IsAlgClosed.splits _),
      hP0m.leadingCoeff, one_pow, one_mul]
  have hρ₁0 : MvPolynomial.eval 0 ρ₁ ≠ 0 := by
    rw [e1]
    refine Multiset.prod_ne_zero ?_
    intro h0
    obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
    rw [hroots0] at hx
    rw [hP0, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C] at hx0
    exact mul_ne_zero (inv_ne_zero hcne) (hroots x hx).1 hx0
  have hρ₂0 : MvPolynomial.eval 0 ρ₂ ≠ 0 := by
    rw [e2]
    refine Multiset.prod_ne_zero ?_
    intro h0
    obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
    rw [hroots0] at hx
    rw [hGt, chg_map_eval0] at hx0
    exact (hroots x hx).2 hx0
  set Δ := ρ₁ * ρ₂ with hΔ
  have hΔ0 : MvPolynomial.eval 0 Δ ≠ 0 := by rw [hΔ, map_mul]; exact mul_ne_zero hρ₁0 hρ₂0
  have hΔne : Δ ≠ 0 := fun h0 => hΔ0 (by rw [h0, map_zero])
  set ι := algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away Δ) with hιdef
  have hι : Function.Injective ι :=
    IsLocalization.injective (M := Submonoid.powers Δ) (Localization.Away Δ)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hΔne)
  have hιΔ : IsUnit (ι Δ) := IsLocalization.Away.algebraMap_isUnit Δ
  have hιρ₁ : IsUnit (ι ρ₁) := isUnit_of_mul_isUnit_left (by rw [← map_mul, ← hΔ]; exact hιΔ)
  have hιρ₂ : IsUnit (ι ρ₂) := isUnit_of_mul_isUnit_right (by rw [← map_mul, ← hΔ]; exact hιΔ)
  have hdisc : IsUnit (ι P.discr) := by
    have hdeg0 : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPdeg]; exact_mod_cast Nat.pos_of_ne_zero hD1
    have e := Polynomial.resultant_deriv hdeg0
    rw [hPm.leadingCoeff, mul_one, hPdeg] at e
    have h1 : ι ρ₁ = ι ((-1) ^ (D * (D - 1) / 2)) * ι P.discr := by rw [hρ₁, e, map_mul]
    rw [h1] at hιρ₁
    exact isUnit_of_mul_isUnit_right hιρ₁
  let ν : Polynomial (MvPolynomial (Fin n) ℂ) →+* AdjoinRoot (P.map ι) :=
    (AdjoinRoot.mk (P.map ι)).comp ((Polynomial.mapRingHom ι).comp (chg a lam z₀))
  have hν : ∀ F, ν F = AdjoinRoot.mk (P.map ι) ((chg a lam z₀ F).map ι) := fun F => rfl
  have hνq : ν q = 0 := by
    rw [hν, ← hQdef, hQP, Polynomial.map_mul, Polynomial.map_C, map_mul, AdjoinRoot.mk_self, mul_zero]
  have hνf : ν f = 0 := by rw [hfr, map_mul, hνq, zero_mul]
  have hνG : IsUnit (ν G) := by
    obtain ⟨p₁, p₂, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (m := D) (n := Gt.natDegree) P Gt
      hPdeg.le le_rfl (Or.inl hD1)
    have h1 := congrArg (fun F => AdjoinRoot.mk (P.map ι) (F.map ι)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_add, map_mul, AdjoinRoot.mk_self,
      zero_mul, zero_add] at h1
    have hu : IsUnit (AdjoinRoot.mk (P.map ι) (Polynomial.C (ι ρ₂))) := by
      rw [AdjoinRoot.mk_C]; exact hιρ₂.map _
    rw [← h1] at hu
    exact isUnit_of_mul_isUnit_left hu
  set H := chgInv a lam z₀ (Polynomial.C Δ) with hH
  have hνH : ν H = AdjoinRoot.of (P.map ι) (ι Δ) := by
    rw [hν, hH, chg_chgInv, Polynomial.map_C, AdjoinRoot.mk_C]
  have hνHu : IsUnit (ν H) := by rw [hνH]; exact hιΔ.map _
  set Gh := G * H with hGh
  have hνGh : IsUnit (ν Gh) := by rw [hGh, map_mul]; exact hνG.mul hνHu
  have hevH : evp a z₀ H ≠ 0 := by rw [hH, etaleChart_lemma7, etaleChart_lemma8]; exact hΔ0
  have heval : ∀ F : Polynomial (MvPolynomial (Fin n) ℂ),
      F.eval₂ (ν.comp Polynomial.C) (ν Polynomial.X) = ν F := by
    intro F
    have key : Polynomial.eval₂RingHom (ν.comp Polynomial.C) (ν Polynomial.X) = ν := by
      apply Polynomial.ringHom_ext <;> intros <;> simp
    exact RingHom.congr_fun key F
  let μ := AdjoinRoot.lift (ν.comp Polynomial.C) (ν Polynomial.X) (by rw [heval]; exact hνf)
  have hμ : ∀ F, μ (AdjoinRoot.mk f F) = ν F := fun F => by
    simp only [μ, AdjoinRoot.lift_mk]; exact heval F
  refine ⟨Gh, Δ, P, ⟨r * H, by rw [hGh, hGdef]; ring⟩, ?_, hΔne, hPm, hdisc, μ, ?_, ?_, ?_, ?_⟩
  · rw [hev, hGh, hGdef, map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hg0 hr0) hevH
  · intro c'
    rw [← AdjoinRoot.mk_C, hμ, hν]
    have e : chg a lam z₀ (Polynomial.C (MvPolynomial.C c')) = Polynomial.C (MvPolynomial.C c') := by simp [chg]
    rw [e, Polynomial.map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
      IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (Localization.Away Δ), MvPolynomial.algebraMap_eq]
  · rw [hμ]; exact hνGh
  · intro t
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective t
    obtain ⟨b, hb, hbp⟩ := IsLocalization.integerNormalization_spec (Submonoid.powers Δ) p
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hb
    rw [← hιdef] at hbp
    refine ⟨chgInv a lam z₀ (IsLocalization.integerNormalization (Submonoid.powers Δ) p) * G ^ k, k, ?_⟩
    have h1 : ν (chgInv a lam z₀ (IsLocalization.integerNormalization (Submonoid.powers Δ) p)) =
        ν H ^ k * AdjoinRoot.mk (P.map ι) p := by
      rw [hν, chg_chgInv, hbp, ← algebraMap_smul (Localization.Away Δ), Polynomial.smul_eq_C_mul, map_mul,
        hνH, ← hιdef]
      simp only [map_pow, AdjoinRoot.mk_C]
    rw [hμ, hμ]
    have h2 : ν (chgInv a lam z₀ (IsLocalization.integerNormalization (Submonoid.powers Δ) p) * G ^ k) =
        ν H ^ k * AdjoinRoot.mk (P.map ι) p * ν G ^ k := by
      rw [map_mul ν, h1, map_pow]
    rw [h2, hGh, map_mul ν, mul_pow]
    ring
  · intro F hF
    rw [hμ, hν, AdjoinRoot.mk_eq_zero] at hF
    have h1 : ((chg a lam z₀ F) %ₘ P).map ι = 0 := by
      rw [Polynomial.map_modByMonic ι hPm]; exact (Polynomial.modByMonic_eq_zero_iff_dvd (hPm.map ι)).2 hF
    have h2 : chg a lam z₀ F %ₘ P = 0 := by
      apply Polynomial.map_injective ι hι; rw [h1, Polynomial.map_zero]
    obtain ⟨K, hK⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).1 h2
    have h3 : F = q * chgInv a lam z₀ (Polynomial.C (MvPolynomial.C c⁻¹) * K) := by
      have h4 := congrArg (chgInv a lam z₀) hK
      rw [chgInv_chg] at h4
      rw [h4, hPdef, hQdef]
      simp only [map_mul, chgInv_chg]
      ring
    refine ⟨1, ?_⟩
    rw [pow_one, hfr, hGh, hGdef, h3]
    exact ⟨g * H * chgInv a lam z₀ (Polynomial.C (MvPolynomial.C c⁻¹) * K), by ring⟩

end NonPolarizableAndCovers.ChartAux
