import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.Transport
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LangTheoremOverTilt
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.PeriodRingTensorProducts
section

open Matrix PadicHodge Ideal
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dvd_of_norm_le_integers (E : PadicCoeffField p) {a b : OE E} (h : ‖(b : Qp p)‖ ≤ ‖(a : Qp p)‖) : a ∣ b := by
  by_cases h0 : (a : Qp p) = 0
  · rw [h0, norm_zero, norm_le_zero_iff] at h
    exact ⟨0, Subtype.ext (by simpa using h)⟩
  refine ⟨⟨(b : Qp p) / a, div_mem b.2.1 a.2.1, ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
  · change (b : Qp p) = a * (b / a); field_simp

theorem isDiscreteValuationRing_integers₄ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : IsDiscreteValuationRing (OE E) := by
  have hv : ValuationRing (OE E) := ValuationRing.iff_dvd_total.2 ⟨fun a b =>
    (le_total ‖(b : Qp p)‖ ‖(a : Qp p)‖).imp (dvd_of_norm_le_integers E) (dvd_of_norm_le_integers E)⟩
  have : IsNoetherianRing (OE E) := isNoetherian_of_tower ℤ_[p] inferInstance
  have hf : ¬ IsField (OE E) := fun hF => by
    obtain ⟨u, hu⟩ := hF.mul_inv_cancel (a := (p : OE E)) (fun e => by
      have := congrArg (fun x : OE E => ‖(x : Qp p)‖) e
      simp [npQ, norm_eq_zero] at this
      exact (Fact.out : p.Prime).ne_zero this)
    have := congrArg (fun x : OE E => ‖(x : Qp p)‖) hu
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one, norm_mul, norm_one] at this
    have h1 : ‖((p : OE E) : Qp p)‖ < 1 := by push_cast; rw [npQ]; exact norm_p_lt
    nlinarith [u.2.2, norm_nonneg ((u : OE E) : Qp p), norm_nonneg (((p : OE E)) : Qp p)]
  exact ((IsDiscreteValuationRing.TFAE (OE E) hf).out 1 2).2 hv

theorem p1O (E : PadicCoeffField p) : ¬ IsUnit (p : OE E) := fun ⟨u, hu⟩ => by
  have := congrArg (fun x : OE E => ‖(x : Qp p)‖) (u.mul_inv)
  simp only [Subalgebra.coe_mul, Subalgebra.coe_one, norm_mul, norm_one, hu] at this
  have h1 : ‖((p : OE E) : Qp p)‖ < 1 := by push_cast; rw [npQ]; exact norm_p_lt
  nlinarith [(u⁻¹ : (OE E)ˣ).val.2.2, norm_nonneg (((u⁻¹ : (OE E)ˣ) : OE E) : Qp p), norm_nonneg (((p : OE E)) : Qp p)]
end
end TameTaylorWilesSystems.FB
end
section

open Matrix PadicHodge Ideal
namespace TameTaylorWilesSystems
open FB
variable (p : ℕ) [Fact p.Prime]

theorem dvd_ppow {O : Type} [CommRing O] [Algebra ℤ_[p] O] [IsDomain O] [IsDiscreteValuationRing O]
    (hA : Coef p O) (p1 : ¬ IsUnit (p : O)) {o : O} (ho : o ≠ 0) : ∃ k w, (p : O) ^ k = o * w := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have p0 : (p : O) ≠ 0 := fun e => by
    have := hA.1 1 (by rw [e, zero_mul]); exact one_ne_zero this
  obtain ⟨k, u, hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ho hϖ
  obtain ⟨l, v, hl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible p0 hϖ
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 fun e => p1 (by rw [hl, e, pow_zero, mul_one]; exact v.isUnit)
  refine ⟨k, ↑u⁻¹ * ϖ ^ (k * l - k) * ↑v ^ k, ?_⟩
  have e : ϖ ^ (l * k) = ϖ ^ k * ϖ ^ (k * l - k) := by
    rw [← pow_add]; congr 1
    have := Nat.le_mul_of_pos_right k hl1
    rw [Nat.add_sub_cancel' this, mul_comm]
  rw [hk, hl, mul_pow, ← pow_mul, e, show (↑u : O) * ϖ ^ k * (↑u⁻¹ * ϖ ^ (k * l - k) * ↑v ^ k) =
    (↑u * ↑u⁻¹) * (ϖ ^ k * ϖ ^ (k * l - k) * ↑v ^ k) by ring, Units.mul_inv, one_mul]
  ring

theorem fLess (hcore : T.HodgeFiltrationCoefficientRational p) : T.FontaineLaffailleEssentialSurjectivity p := by
  intro n h E ρ hE hp _ hadm
  obtain ⟨P, Q, hinv, hPQ⟩ := hadm
  haveI := hE
  haveI fO : Module.Finite ℤ_[p] (OE E) := W.fin_OE E
  haveI : Module.Free ℤ_[p] (OE E) := W.free_coeffFieldIntegers E
  have hO := integers_isCoefficientRing E
  have := isDiscreteValuationRing_integers₄ E
  have p1 := p1O (p := p) E
  have p0 : (p : OE E) ≠ 0 := fun e => p1 (by rw [e]; exact (by
    have := hO.1 1 (by rw [e, zero_mul]); exact absurd this one_ne_zero))
  have pu := isUnit_p_bmaxPlusWithCoefficients (p := p) (A := OE E)
  have fa : ∀ x : OE E, BreuilKisin.fB (OE E) (BreuilKisin.aB (p := p) (OE E) x) = BreuilKisin.aB (p := p) (OE E) x := fun x => BreuilKisin.GaloisInvariantsOfPeriods.frobenius_coefficient _
  obtain ⟨β, hβ, hq⟩ := ex_beta (p := p) hO
  have hinv' : BreuilKisin.Inv (⊥ : PadicCoeffField p).fixingSubgroup ρ P := fun g _ => hinv g trivial
  obtain ⟨a, ha1, ha2⟩ := (BreuilKisin.iv' (p := p) (OE E) ⊥ ⟨fO, W.free_coeffFieldIntegers E⟩ inferInstance).phi n h ρ P Q
    hinv' hPQ
  choose c a' hca using fun i j => K0_bot (ha2 i j).1
  set e := ∑ i, ∑ j, c i j
  have ce : ∀ i j, c i j ≤ e := fun i j => (Finset.single_le_sum (f := fun j => c i j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, c i j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i))
  let a0 : Matrix (Fin n) (Fin n) (OE E) := Matrix.of fun i j => (p : OE E) ^ (e - c i j) * a' i j
  have hphi : (p : BmaxPlusWithCoefficients p (OE E)) ^ e • P.map (BreuilKisin.fB (OE E)) = P * a0.map (BreuilKisin.aB (p := p) (OE E)) := by
    rw [ha1, ← Matrix.mul_smul]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, a0, Matrix.of_apply, map_mul, map_pow, map_natCast, smul_eq_mul]
    rw [← hca, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (ce i j)]
  obtain ⟨γ0, lam, M0, h0, hM0⟩ := hcore n h E ρ P Q hE hinv hPQ
  rw [← coe_bmaxToDeRham_eq_iota hO] at hM0
  have ioa : ∀ x : OE E, io hO (BreuilKisin.aB (p := p) (OE E) x) = coeffAinfToBdRPlus p (OE E) (aR p (OE E) x) := fun x => io_rB_eq_rD hO _
  have colD : ∀ (γ : Matrix (Fin n) (Fin n) (OE E)) i j, io hO ((P *ᵥ (BreuilKisin.aB (p := p) (OE E) ∘ fun i => γ i j)) i) =
      (P.map (io hO) * γ.map (coeffAinfToBdRPlus p (OE E) ∘ aR p (OE E))) i j := fun γ i j => by
    simp only [mulVec, dotProduct, mul_apply, map_sum, map_mul, Matrix.map_apply, Function.comp_apply, ioa]
  have hl : ∀ j, Fil' hO P (lam j) fun i => γ0 i j := fun j i => by
    rw [colD, hM0, mul_diagonal]; exact dvd_mul_left _ _
  have hh : h ≤ p - 1 := by omega
  obtain ⟨γ, X, μ, hγ, hμ, hF, hsum, ha⟩ := basis hO p1 hPQ hh hβ hq hphi h0 hl
  have hlh : ∀ j, lam j ≤ h := fun j => wt_le hO hPQ p1 (hl j) (col_ne h0 j)
  have hX := isUnit_det_of_frobenius_relation hO p1 hPQ hphi hγ hμ hF ha hlh hsum h0 hM0
  obtain ⟨XG, rfl⟩ := (Matrix.isUnit_iff_isUnit_det X).2 hX
  have hA : IsFiniteLocalPadicAlgebra p (OE E) := ⟨fO, inferInstance⟩
  obtain ⟨ρ1, Y1, F1⟩ := (TameTaylorWilesSystems.fLex p n h (OE E) XG μ hA (by omega) hμ).1
  obtain ⟨P1, Q1, M1, hP1, hPQ1, hφ1, hι1⟩ := TameTaylorWilesSystems.fLper p n h E XG μ ρ1 Y1 hE (by omega) F1
  rw [← coe_bmaxToDeRham_eq_iota hO] at hι1
  have tn : ∀ k, tB p (OE E) ^ k ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)) := fun k => pow_mem (PadicHodge.max _ hO).t_nzd k
  set Pi := P * γ.map (BreuilKisin.aB (p := p) (OE E)) with hPi_def
  have gfix : ∀ g (M : Matrix (Fin n) (Fin n) (OE E)), (M.map (BreuilKisin.aB (p := p) (OE E))).map (BreuilKisin.gB (OE E) g) =
      M.map (BreuilKisin.aB (p := p) (OE E)) := fun g M => Matrix.ext fun _ _ => W.σ_a g _
  have ffix : ∀ M : Matrix (Fin n) (Fin n) (OE E), (M.map (BreuilKisin.aB (p := p) (OE E))).map (BreuilKisin.fB (OE E)) =
      M.map (BreuilKisin.aB (p := p) (OE E)) := fun M => Matrix.ext fun _ _ => fa _
  have hPi : BreuilKisin.Inv ⊤ ρ Pi := fun g _ => by
    rw [hPi_def, Matrix.map_mul, gfix, ← Matrix.mul_assoc, hinv g trivial]
  have XpB : (XG.val * diagonal fun j => (p : OE E) ^ (μ j + e)) =
      (p : OE E) ^ e • (XG.val * diagonal fun j => (p : OE E) ^ μ j) := by
    ext i j; simp [mul_diagonal, pow_add]; ring
  have hφPi : Pi.map (BreuilKisin.fB (OE E)) = Pi * (XG.val * diagonal fun j => (p : OE E) ^ μ j).map (BreuilKisin.aB (p := p) (OE E)) := by
    have e1 : (p : BmaxPlusWithCoefficients p (OE E)) ^ e • Pi.map (BreuilKisin.fB (OE E)) =
        (p : BmaxPlusWithCoefficients p (OE E)) ^ e • (Pi * (XG.val * diagonal fun j => (p : OE E) ^ μ j).map (BreuilKisin.aB (p := p) (OE E))) := by
      rw [hPi_def, Matrix.map_mul, ffix, ← Matrix.smul_mul, hphi, Matrix.mul_assoc, ← Matrix.map_mul, ha,
        Matrix.mul_assoc, Matrix.map_mul, XpB, map_smul_ringHom, map_pow, map_natCast, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_assoc]
    ext i j; exact (pu.pow e).mul_left_cancel (congrFun (congrFun e1 i) j)
  set C := Pi * Q1 with hC
  have tphi := (PadicHodge.max _ hO).t_phi
  have ht : (tB p (OE E) ^ h • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)))).map (BreuilKisin.fB (OE E)) =
      ((p : BmaxPlusWithCoefficients p (OE E)) * tB p (OE E)) ^ h • 1 := by
    ext i j; by_cases hij : i = j <;> simp [one_apply, hij, BreuilKisin.fB, tphi]
  have hQ1φ : (XG.val * diagonal fun j => (p : OE E) ^ μ j).map (BreuilKisin.aB (p := p) (OE E)) * Q1.map (BreuilKisin.fB (OE E)) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ h • Q1 := BreuilKisin.GaloisInvariantsOfPeriods.left_cancel (tn h) hPQ1 (by
    rw [← Matrix.mul_assoc, ← hφ1, ← Matrix.map_mul, hPQ1, ht, Matrix.mul_smul, hPQ1, smul_smul, mul_pow])
  have hφC : ∀ i j, BreuilKisin.fB (OE E) (C i j) = (p : BmaxPlusWithCoefficients p (OE E)) ^ h * C i j := by
    have : C.map (BreuilKisin.fB (OE E)) = (p : BmaxPlusWithCoefficients p (OE E)) ^ h • C := by
      rw [hC, Matrix.map_mul, hφPi, Matrix.mul_assoc, hQ1φ, Matrix.mul_smul]
    intro i j; exact congrFun (congrFun this i) j
  have hξC : ∀ i j, xiD p (OE E) ^ h ∣ io hO (C i j) := by
    choose N hN using fun i k => hF k i
    have e1 : Pi.map (io hO) = Matrix.of N * diagonal fun k => xiD p (OE E) ^ μ k := by
      ext i k; rw [mul_diagonal, of_apply, mul_comm, ← hN]; rfl
    have e2 : (M1.val * diagonal fun k => xiD p (OE E) ^ μ k) * Q1.map (io hO) = io hO (tB p (OE E)) ^ h • 1 := by
      rw [← hι1, ← Matrix.map_mul, hPQ1, map_smul_ringHom, map_pow, Matrix.map_one _ (map_zero _) (map_one _)]
    have e3 : (diagonal fun k => xiD p (OE E) ^ μ k) * Q1.map (io hO) = M1⁻¹.val * (io hO (tB p (OE E)) ^ h • 1) := by
      rw [← e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have e4 : C.map (io hO) = io hO (tB p (OE E)) ^ h • (Matrix.of N * M1⁻¹.val) := by
      rw [hC, Matrix.map_mul, e1, Matrix.mul_assoc, e3, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
    obtain ⟨u, hu⟩ := associated_io_tB_xiD hO
    intro i j
    have := congrFun (congrFun e4 i) j
    rw [Matrix.map_apply] at this
    rw [this, Matrix.smul_apply, smul_eq_mul, show io hO (tB p (OE E)) = xiD p (OE E) * ↑u⁻¹ by
      rw [← hu, Units.mul_inv_cancel_right], mul_pow, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨c, k, hck⟩ := ex_cm hO hφC hξC
  have hPi1 : (p : BmaxPlusWithCoefficients p (OE E)) ^ k • Pi = c.map (BreuilKisin.aB (p := p) (OE E)) * P1 := by
    have e : C * P1 = tB p (OE E) ^ h • Pi := by
      rw [hC, Matrix.mul_assoc, BreuilKisin.GaloisInvariantsOfPeriods.swap (tn h) hPQ1, Matrix.mul_smul, Matrix.mul_one]
    refine BreuilKisin.GaloisInvariantsOfPeriods.smul_cancel (tn h) ?_
    calc tB p (OE E) ^ h • ((p : BmaxPlusWithCoefficients p (OE E)) ^ k • Pi) = (p : BmaxPlusWithCoefficients p (OE E)) ^ k • (C * P1) := by rw [e, smul_comm]
      _ = ((p : BmaxPlusWithCoefficients p (OE E)) ^ k • C) * P1 := (Matrix.smul_mul _ _ _).symm
      _ = (tB p (OE E) ^ h • c.map (BreuilKisin.aB (p := p) (OE E))) * P1 := by rw [hck]
      _ = tB p (OE E) ^ h • (c.map (BreuilKisin.aB (p := p) (OE E)) * P1) := Matrix.smul_mul _ _ _
  have hc := intertwiner_relation hO hPi hP1 hPQ1 hPi1
  have nt := periodRing_nontrivial₃ (p := p) hO
  obtain ⟨kk, w, hw⟩ := dvd_ppow p hO p1 hγ
  have uγ : IsUnit (BreuilKisin.aB (p := p) (OE E) γ.det) := isUnit_of_mul_isUnit_left (x := _) (y := BreuilKisin.aB (p := p) (OE E) w)
    (by rw [← map_mul, ← hw, map_pow, map_natCast]; exact pu.pow kk)
  have dc : c.det ≠ 0 := by
    intro z
    have := congrArg det hPi1
    rw [det_smul, det_mul, det_mul, det_map_periodRing, det_map_periodRing, z, map_zero, zero_mul] at this
    have hdP : P.det ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)) := (mul_mem_nonZeroDivisors.1 (show P.det * Q.det ∈ _ by
      rw [← det_mul, hPQ, det_smul, det_one, mul_one]; exact pow_mem (tn h) _)).1
    have h2 := mem_nonZeroDivisors_iff_right.1 hdP (BreuilKisin.aB (p := p) (OE E) γ.det * ((p : BmaxPlusWithCoefficients p (OE E)) ^ k) ^ Fintype.card (Fin n))
      (by rw [← this]; ring)
    exact ((uγ.mul ((pu.pow k).pow _)).ne_zero) h2
  have hc' : ∀ g, (ρ1 g).val * c.adjugate = c.adjugate * (ρ g).val := fun g => by
    apply smul_right_injective (Matrix (Fin n) (Fin n) (OE E)) dc
    simp only
    calc c.det • ((ρ1 g).val * c.adjugate) = (c.adjugate * c) * (ρ1 g).val * c.adjugate := by
          rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = c.adjugate * ((ρ g).val * c) * c.adjugate := by rw [hc g, Matrix.mul_assoc c.adjugate]
      _ = c.det • (c.adjugate * (ρ g).val) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  exact lat (TameTaylorWilesSystems.fLex p) (TameTaylorWilesSystems.fLmor p) p0 p1 (by omega) ρ c.adjugate.det (by
    rw [det_adjugate]; exact pow_ne_zero _ dc) XG μ ρ1 Y1 c.adjugate rfl F1 hc'
theorem fLsub' : T.FontaineLaffailleSubobjects p := fLsub p (TameTaylorWilesSystems.fLex p) (TameTaylorWilesSystems.fLmor p)
end TameTaylorWilesSystems
end
section

open Matrix PadicHodge BreuilKisin.ART
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {G R A T₀ T : Type} [Group G] [CommRing R] [CommRing A] [Algebra R A] [CommRing T₀] [CommRing T]
  {d : ℕ} {e : Module.Basis (Fin d) R A} {z : R →+* T₀} {σ₀ : G → T₀ →+* T₀}

theorem res (X : TensorByCoordinates e z σ₀ T) (n : ℕ) : ∃ (c : (Fin n → T) ≃+ (Fin (n * d) → T₀))
    (ρ : Matrix (Fin n) (Fin n) T →+* Matrix (Fin (n * d)) (Fin (n * d)) T₀),
    (∀ P v, ρ P *ᵥ c v = c (P *ᵥ v)) ∧ (∀ b v, c (X.j b • v) = b • c v) ∧
    (∀ P g, ρ (P.map (X.σ g)) = (ρ P).map (σ₀ g)) ∧
    ∀ x : Fin n → A, c (X.a ∘ x) = fun a => z (e.repr (x (finProdFinEquiv.symm a).1) (finProdFinEquiv.symm a).2) := by
  let := X.j.toAlgebra
  let c₀ : T ≃ₗ[T₀] (Fin d → T₀) := (AddEquiv.toLinearEquiv X.co X.co_smul).symm
  let c : (Fin n → T) ≃ₗ[T₀] (Fin (n * d) → T₀) := ((LinearEquiv.piCongrRight fun _ => c₀).trans
    (LinearEquiv.curry T₀ T₀ _ _).symm).trans (LinearEquiv.funCongrLeft T₀ T₀ finProdFinEquiv.symm)
  have hc : ∀ v a, c v a = X.co.symm (v (finProdFinEquiv.symm a).1) (finProdFinEquiv.symm a).2 :=
    fun _ _ => rfl
  let ρ (P : Matrix (Fin n) (Fin n) T) := LinearMap.toMatrix'
    (c.toLinearMap ∘ₗ (P.mulVecLin.restrictScalars T₀) ∘ₗ c.symm.toLinearMap)
  have h1 : ∀ P v, ρ P *ᵥ c v = c (P *ᵥ v) := fun P v => by simp [ρ]
  have ext : ∀ P Q : Matrix (Fin (n * d)) (Fin (n * d)) T₀, (∀ v, P *ᵥ c v = Q *ᵥ c v) → P = Q :=
    fun P Q h => Matrix.ext_of_mulVec_single fun i => by simpa using h (c.symm (Pi.single i 1))
  have cσ : ∀ g v, c (X.σ g ∘ v) = σ₀ g ∘ c v := fun g v => funext fun a => by
    simp only [hc, Function.comp_apply]
    obtain ⟨b, hb⟩ := X.co.surjective (v (finProdFinEquiv.symm a).1)
    rw [← hb, X.co_σ]; simp
  refine ⟨c.toAddEquiv, ⟨⟨⟨ρ, ext _ _ fun v => by simp [h1]⟩, fun P Q => ext _ _ fun v => by
    simp [h1, ← Matrix.mulVec_mulVec]⟩, ext _ _ fun v => by simp [h1], fun P Q => ext _ _ fun v => by
    simp [h1, Matrix.add_mulVec]⟩, h1, fun b v => c.map_smul b v,
    fun P g => Matrix.ext_of_mulVec_single fun i => ?_, fun x => funext fun a => ?_⟩
  · obtain ⟨v, hv⟩ := c.surjective (Pi.single i 1)
    have e1 : σ₀ g ∘ Pi.single i (1 : T₀) = Pi.single i 1 := funext fun k => by
      by_cases h : k = i <;> simp [h]
    change ρ _ *ᵥ _ = (ρ P).map _ *ᵥ _
    have e2 : ∀ {k : ℕ} {S : Type} [CommRing S] (f : S →+* S) (P : Matrix (Fin k) (Fin k) S) v,
        P.map f *ᵥ (f ∘ v) = f ∘ (P *ᵥ v) := fun f P v => funext fun k => (f.map_mulVec P v k).symm
    rw [← e1, e2, ← hv, h1, ← cσ, h1, ← cσ, e2]
  · change c _ a = _
    rw [hc, Function.comp_apply, show X.a (x (finProdFinEquiv.symm a).1) = X.a (x (finProdFinEquiv.symm a).1) * X.j 1
      by rw [map_one, mul_one], X.co_pure, AddEquiv.symm_apply_apply, mul_one]
end
end TameTaylorWilesSystems.FB
end
section

open Matrix PadicHodge PadicHodge.G BreuilKisin.ART
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ}

theorem exists_pow_mul_eq_padicInt₄ (r : ℚ_[p]) : ∃ (m : ℕ) (w : ℤ_[p]), (p : ℚ_[p]) ^ m * r = w := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖r‖ hp
  refine ⟨m, ⟨(p : ℚ_[p]) ^ m * r, ?_⟩, rfl⟩
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
  exact hm.le

theorem core_coord (hA : Coef p A) {e : Module.Basis (Fin d) ℤ_[p] A} (F : BreuilKisin.T.FiniteFlatCoefficientCoordinates p A e)
    {PD Q' : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {h : ℕ} (hPQ : PD * Q' = xiD p A ^ h • 1)
    (hg : ∀ g : Γ p, ∃ r : GL (Fin n) (BdRPlusWithCoefficients p A), r.val * PD.map (gD A g) = PD) :
    ∃ (x : Fin (n * d) → Fin n → A) (lam : Fin (n * d) → ℕ) (m : ℕ) (N : Fin (n * d) → Fin n → BdRPlusWithCoefficients p A),
      (∀ l, PD *ᵥ (fun i => coeffAinfToBdRPlus p A (aR p A (x l i))) = ((p : BdRPlusWithCoefficients p A) ^ m * xiD p A ^ lam l) • N l) ∧
      ∀ v, v ∈ Submodule.span (BdRPlusWithCoefficients p A) (Set.range N) := by
  let X := deRhamPlusTensor hA F
  obtain ⟨c, ρ, h1, h2, h3, h4⟩ := res X n
  have hs : ∀ b, ρ (jD p A b • 1) = b • 1 := fun b => Matrix.ext_of_mulVec_single fun i => by
    obtain ⟨v, hv⟩ := c.surjective (Pi.single i 1)
    rw [← hv]
    rw [h1, smul_mulVec, one_mulVec, smul_mulVec, one_mulVec]; exact h2 b v
  have ci : ∀ b w, c.symm (b • w) = jD p A b • c.symm w := fun b w => c.injective (by
    rw [AddEquiv.apply_symm_apply, show jD p A b • c.symm w = X.j b • c.symm w from rfl, h2,
      AddEquiv.apply_symm_apply])
  obtain ⟨γ, M, lam, -, hγ, hM⟩ := PadicHodge.core (bdRPlusProperties_holds p) (n * d) h ⊤ (ρ PD) (ρ Q') isOpen_univ (by
      rw [← map_mul, hPQ, show xiD p A = jD p A (aD p (xi p)) from (jD_aD_eq_rD_iR _).symm, ← map_pow, hs]) fun g _ => by
    obtain ⟨r, hr⟩ := hg g
    refine ⟨Units.map ρ.toMonoidHom r, ?_⟩
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, ← h3, ← map_mul]
    change ρ (r.val * PD.map (gD A g)) = ρ PD
    rw [hr]
  choose r hr using fun a b => (InfiniteGalois.mem_bot_iff_fixed (k := ℚ_[p]) (γ.val a b)).2 fun g =>
    congrFun (congrFun (hγ g trivial) a) b
  choose mm w hw using fun a b => exists_pow_mul_eq_padicInt₄ (p := p) (r a b)
  set m := ∑ a, ∑ b, mm a b
  have mle : ∀ a b, mm a b ≤ m := fun a b => (Finset.single_le_sum (f := fun b => mm a b) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, mm a b) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a))
  let W : Fin (n * d) → Fin (n * d) → ℤ_[p] := fun a b => (p : ℤ_[p]) ^ (m - mm a b) * w a b
  have hW : ∀ a b, ((W a b : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ m * r a b := fun a b => by
    simp only [W]; push_cast; rw [← hw, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (mle a b)]
  let x : Fin (n * d) → Fin n → A := fun l i => ∑ k, W (finProdFinEquiv (i, k)) l • e k
  have hx : ∀ l, c (X.a ∘ x l) = (p : BdRPlus p) ^ m • fun a => algClosureToBdRPlus p (γ.val a l) := fun l => by
    have key : ∀ i k, e.repr (x l i) k = W (finProdFinEquiv (i, k)) l := fun i k => by
      simp only [x, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [h4]; funext a
    rw [Pi.smul_apply, smul_eq_mul, RingHom.comp_apply, key, Prod.mk.eta, Equiv.apply_symm_apply, ← coe_algClosureToBdRPlus, ← hr, show (algebraMap ℤ_[p] (Qp p) (W a l)) = algebraMap ℚ_[p] (Qp p) ((W a l : ℤ_[p]) : ℚ_[p])
      from rfl, hW, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
    rfl
  refine ⟨x, lam, m, fun l => c.symm fun a => M.val a l, fun l => ?_, fun v => ?_⟩
  · have e1 : c (PD *ᵥ (X.a ∘ x l)) = ((p : BdRPlus p) ^ m * aD p (xi p) ^ lam l) • fun a => M.val a l := by
      rw [← h1, hx, mulVec_smul]
      funext a
      have := congrFun (congrFun hM a) l
      rw [mul_diagonal] at this
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, show (ρ PD *ᵥ fun a => algClosureToBdRPlus p (γ.val a l)) a =
        (ρ PD * γ.val.map (algClosureToBdRPlus p)) a l from rfl, this]; ring
    have e2 : ((p : BdRPlusWithCoefficients p A) ^ m * xiD p A ^ lam l) = jD p A ((p : BdRPlus p) ^ m * aD p (xi p) ^ lam l) := by
      rw [map_mul, map_pow, map_natCast, map_pow, jD_aD_eq_rD_iR]; rfl
    show PD *ᵥ (X.a ∘ x l) = _
    rw [e2, ← ci, ← e1, AddEquiv.symm_apply_apply]
  · have e1 : c v = ∑ l, (M⁻¹.val *ᵥ c v) l • fun a => M.val a l := by
      conv_lhs => rw [← one_mulVec (c v), ← Units.mul_inv M, ← mulVec_mulVec]
      funext a
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [← AddEquiv.symm_apply_apply c v, e1, map_sum]
    exact Submodule.sum_mem _ fun l _ => by
      rw [ci]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
end
end TameTaylorWilesSystems.FB
end
section

open Matrix PadicHodge PadicHodge.G BreuilKisin.ART
namespace TameTaylorWilesSystems
open FB
variable (p : ℕ) [Fact p.Prime]

theorem coreE : T.HodgeFiltrationCoefficientRational p := by
  classical
  intro n h E ρ P Q hE hinv hPQ
  haveI := hE
  haveI fO : Module.Finite ℤ_[p] (OE E) := W.fin_OE E
  haveI fr : Module.Free ℤ_[p] (OE E) := W.free_coeffFieldIntegers E
  haveI := isDiscreteValuationRing_integers₄ E
  have hO := integers_isCoefficientRing E
  have p1 := p1O (p := p) E
  let e := Module.finBasis ℤ_[p] (OE E)
  have F := (BreuilKisin.fn p (OE E) ⟨fO, fr⟩).2 _ e
  obtain ⟨Q', hQ'⟩ := (map_mul_map_eq_smul_one hO hPQ).2
  obtain ⟨x, lam', m, N, hx, hspan⟩ := core_coord hO F hQ' fun g =>
    ⟨Matrix.GeneralLinearGroup.map ((io hO).comp (BreuilKisin.aB (p := p) (OE E))) (ρ g), map_io_mul_map_gD_eq hO (hinv g trivial)⟩
  let Adm : (Fin n → ℕ) → Prop := fun μ => ∃ γ : Matrix (Fin n) (Fin n) (OE E), γ.det ≠ 0 ∧
    ∀ j, Fil' hO P (μ j) fun i => γ i j
  obtain ⟨mx, hm, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun m : Fin n → Fin (h + 1) => Adm fun j => m j) (fun m => ∑ j, (m j : ℕ))
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, by simp, fun j k => by simp⟩⟩
  set μ : Fin n → ℕ := fun j => mx j with hμ
  obtain ⟨γ, hγ, hF⟩ := (Finset.mem_filter.1 hm).2
  have C1 : ∀ i ≤ h, ∀ y, Fil' hO P i y → ∀ j, μ j < i → γ.cramer y j = 0 := by
    intro i hi y hy j hj
    by_contra hc
    have := hmax (Function.update mx j ⟨i, by omega⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      γ.updateCol j y, by rwa [← cramer_apply], fun k => by
        rw [col_update]
        by_cases hk : k = j
        · subst hk; simpa using hy
        · simpa [hk] using hF k⟩)
    have : ∑ k, (mx k : ℕ) < ∑ k, (Function.update mx j ⟨i, by omega⟩ k : ℕ) :=
      Finset.sum_lt_sum (fun k _ => by
          by_cases hk : k = j
          · subst hk; simp only [hμ] at hj; simp; omega
          · simp [hk]) ⟨j, Finset.mem_univ _, by simp only [hμ] at hj; simp; omega⟩
    simp only [hμ] at *; omega
  have ioP : ∀ (y : Fin n → OE E) j, io hO ((P *ᵥ (BreuilKisin.aB (p := p) (OE E) ∘ y)) j) =
      (P.map (io hO) *ᵥ fun i => coeffAinfToBdRPlus p _ (aR p _ (y i))) j := fun y j => by
    rw [RingHom.map_mulVec]; congr 1; funext i; exact io_rB_eq_rD hO _
  have hxF : ∀ l, Fil' hO P (lam' l) (x l) := fun l j => by
    rw [ioP, hx l]; simp only [Pi.smul_apply, smul_eq_mul]; exact ⟨(p : BdRPlusWithCoefficients p (OE E)) ^ m * N l j, by ring⟩
  choose Nq hNq using fun i j => hF j i
  have hPM : P.map (io hO) * γ.map (coeffAinfToBdRPlus p _ ∘ aR p _) = Matrix.of Nq * diagonal fun j => xiD p (OE E) ^ μ j := by
    ext i j; rw [mul_diagonal, of_apply, mul_comm, ← hNq, ioP]; rfl
  have hD := PadicHodge.drs (OE E) hO
  have hN : ∀ l, N l ∈ LinearMap.range (Matrix.of Nq).mulVecLin := fun l => by
    have nzd : ∀ k : ℕ, (p : BdRPlusWithCoefficients p (OE E)) ^ m * xiD p (OE E) ^ k ∈ nonZeroDivisors (BdRPlusWithCoefficients p (OE E)) := fun k =>
      mul_mem (hD.p_unit.pow m).mem_nonZeroDivisors (pow_mem hD.nzd k)
    by_cases hx0 : x l = 0
    · have e0 : ((p : BdRPlusWithCoefficients p (OE E)) ^ m * xiD p (OE E) ^ lam' l) • N l = 0 := by
        rw [← hx l, hx0]; simp only [Pi.zero_apply, map_zero]; exact mulVec_zero _
      have : N l = 0 := funext fun j => (mul_cancel_left_mem_nonZeroDivisors (nzd (lam' l))).1 (by
        have := congrFun e0 j; rw [Pi.smul_apply, smul_eq_mul] at this; rw [this, Pi.zero_apply, mul_zero])
      rw [this]; exact Submodule.zero_mem _
    have hlh : lam' l ≤ h := wt_le hO hPQ p1 (hxF l) hx0
    have hc := C1 _ hlh _ (hxF l)
    let y : Fin n → BdRPlusWithCoefficients p (OE E) := fun j => if μ j < lam' l then 0 else
      xiD p (OE E) ^ (μ j - lam' l) * coeffAinfToBdRPlus p _ (aR p _ (γ.cramer (x l) j))
    have e2 : (coeffAinfToBdRPlus p _ (aR p _ γ.det) * ((p : BdRPlusWithCoefficients p (OE E)) ^ m * xiD p (OE E) ^ lam' l)) • N l =
        xiD p (OE E) ^ lam' l • ((Matrix.of Nq) *ᵥ y) := by
      rw [mul_smul, ← hx l]
      have e1 := mulVec_cramer γ (x l)
      have e4 : (fun i => coeffAinfToBdRPlus p (OE E) (aR p _ ((γ *ᵥ γ.cramer (x l)) i))) =
          γ.map (coeffAinfToBdRPlus p _ ∘ aR p _) *ᵥ fun j => coeffAinfToBdRPlus p _ (aR p _ (γ.cramer (x l) j)) :=
        funext fun i => RingHom.map_mulVec ((coeffAinfToBdRPlus p (OE E)).comp (aR p _)) γ _ i
      calc coeffAinfToBdRPlus p _ (aR p _ γ.det) • (P.map (io hO) *ᵥ fun i => coeffAinfToBdRPlus p _ (aR p _ (x l i))) =
            P.map (io hO) *ᵥ (fun i => coeffAinfToBdRPlus p (OE E) (aR p _ ((γ *ᵥ γ.cramer (x l)) i))) := by
            rw [e1, ← mulVec_smul]; congr 1; funext i; simp [map_mul]
        _ = (P.map (io hO) * γ.map (coeffAinfToBdRPlus p _ ∘ aR p _)) *ᵥ (fun j => coeffAinfToBdRPlus p _ (aR p _ (γ.cramer (x l) j))) := by
            rw [e4, mulVec_mulVec]
        _ = xiD p (OE E) ^ lam' l • ((Matrix.of Nq) *ᵥ y) := by
            rw [hPM, ← mulVec_mulVec, ← mulVec_smul]
            congr 1; funext j
            rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
            simp only [y]
            split_ifs with hj
            · rw [hc j hj, map_zero, map_zero, mul_zero, mul_zero]
            · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
    have u : IsUnit (coeffAinfToBdRPlus p _ (aR p _ γ.det) * (p : BdRPlusWithCoefficients p (OE E)) ^ m) := (isUnit_image_of_ne_zero hO p1 hγ).mul (hD.p_unit.pow m)
    refine ⟨u.unit⁻¹.val • y, ?_⟩
    rw [mulVecLin_apply, mulVec_smul]
    have e5 : (coeffAinfToBdRPlus p _ (aR p _ γ.det) * (p : BdRPlusWithCoefficients p (OE E)) ^ m) • N l = (Matrix.of Nq) *ᵥ y := funext fun j => by
      have := congrFun e2 j
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem hD.nzd (lam' l))).1 (by rw [← this]; ring)
    rw [← e5, smul_smul, IsUnit.val_inv_mul, one_smul]
  have hMu : IsUnit (Matrix.of Nq) := Matrix.mulVec_surjective_iff_isUnit.1 fun v => by
    obtain ⟨y, hy⟩ := (Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hN l) : _ ≤ LinearMap.range _) (hspan v)
    exact ⟨y, hy⟩
  exact ⟨γ, μ, hMu.unit, hγ, by rw [← coe_bmaxToDeRham_eq_iota hO, IsUnit.unit_spec]; exact hPM⟩
end TameTaylorWilesSystems
end
section

namespace TameTaylorWilesSystems
variable (p : ℕ) [Fact p.Prime]
theorem fLess' : T.FontaineLaffailleEssentialSurjectivity p := fLess p (coreE p)
end TameTaylorWilesSystems
end
