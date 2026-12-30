import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.EigensectionSubspace.TorsionPointValues

namespace AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem expSeries_natCast_mul {CC : Type} [NontriviallyNormedField CC] [CharZero CC] (y : CC) (n : ℕ) :
    es ((n : CC) * y) = es y ^ n := by
  induction n with
  | zero => simp [expSeries_zero₅]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, expSeries_add₅, ih, pow_succ]

theorem eigensection_SG2 : MinorLogDerivativeReduction p := by
  intro hF hDER g0 h R m G β T xs ws E La g Γ hβ hβF hB hS hT hE hLa hΓ hg L x0 F hL D x hD hx h0
  have H := holomorphicClosureProperties_of_disc hF G β hβ
  have hle := gaussField_le_of_genOver G hL
  have hsm : ∀ (c : ℤ_[p]) a, β (c • a) = G.zp c * β a := fun c a => by
    rw [hβ (c • a), hβ a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  obtain ⟨μ, w, hμ, hw, hwL, hind, hsp⟩ := exists_eigensection_basis_coeff_mem H (G.ext hL) hB (fun a => hle (hβF a))
    (fun a => by rw [← neg_one_smul ℤ_[p] a, hsm]; simp) (fun i j n => hle (hT i j n)) (fun i j n => hle (hE i j n))
    (fun i j n => hle (hLa i j n)) (fun n => hle (hg n)) x hx h0
  refine ⟨μ, hμ, fun k C hC ⟨g', hg', hDg⟩ hc => ?_⟩
  have hDk : isSubfieldDerivation₃ L (D k) := ⟨(hD k).2.1, (hD k).2.2.1⟩
  have hDE := (hDER g0 h G β L x0 F hL D hD hβ hβF).2
  have hne : es x * es (-x) = 1 := by rw [mul_comm, expSeries_neg_mul_expSeries]
  let f : Fin μ → Fin m → PowerSeries G.CC := fun l => La.mulVec (es (-x) • w l)
  have hf : ∀ l, La.mulVec (w l) = es x • f l := fun l => by
    simp only [f, Matrix.mulVec_smul, smul_smul, hne, one_smul]
  have hfS : ∀ l j, f l j ∈ subfieldCoeffSeries₂ L := fun l j =>
    show ∑ r, La j r * (es (-x) * w l r) ∈ subfieldCoeffSeries₂ L from
      sum_mem fun r _ => mul_mem (fun n => hle (hLa j r n)) (hwL l r)
  have hc1 : ∀ u : PowerSeries G.CC, es (-x) * (es x * u) = u := fun u => by rw [← mul_assoc, expSeries_neg_mul_expSeries, one_mul]
  have hφ : ∀ l j, Hol β (es x * f l j) := fun l j => by
    have := hol_mulVec_of_closure H hS.2.2.2.1 (hw l).1.1 j
    rwa [hf] at this
  have hd1 : ∀ u : PowerSeries G.CC, PowerSeries.derivative (R := G.CC) (es x * u) =
      es x * PowerSeries.derivative (R := G.CC) u + PowerSeries.C x * (es x * u) := fun u => by
    simp only [Derivation.leibniz, smul_eq_mul, derivative_expSeries_eq]; ring
  have hder : ∀ u, Hol β (es x * u) → Hol β (es x * PowerSeries.derivative (R := G.CC) u) := fun u hu => by
    have := hol_sub_of_closure H (H.der hu) (H.mul (H.C x) hu)
    rwa [hd1, add_sub_cancel_right] at this
  have hA := fun l j => hDE x _ hx (hφ l j) (by rw [hc1]; exact hfS l j) k
  simp only [hc1] at hA
  have hφD : ∀ l j, Hol β (es x * CoefficientwiseDerivation₂ (D k) (f l j)) := fun l j => (hA l j).1
  have hCf : ∀ l j, Hol β (es x * C.mulVec (f l) j) := fun l j => by
    have := hol_mulVec_of_closure H hC (hφ l) j
    rwa [show (fun j => es x * f l j) = es x • f l from rfl, Matrix.mulVec_smul] at this
  have hΞ : ∀ l, ∃ c : Fin μ → G.CC, ∀ j, g * (es x * CoefficientwiseDerivation₂ (D k) (f l j)) - PowerSeries.X * (g' * (es x * f l j)) +
      PowerSeries.X * (es x * C.mulVec (f l) j) = g * ∑ l', PowerSeries.C (c l') * (es x * f l' j) := by
    intro l
    have e : ∀ j, es x * (g • (fun j => CoefficientwiseDerivation₂ (D k) (f l j)) - CoefficientwiseDerivation₂ (D k) g • f l +
        (PowerSeries.X : PowerSeries G.CC) • C.mulVec (f l)) j = g * (es x * CoefficientwiseDerivation₂ (D k) (f l j)) -
        PowerSeries.X * (g' * (es x * f l j)) + PowerSeries.X * (es x * C.mulVec (f l) j) := fun j => by
      simp only [hDg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    obtain ⟨w', h1, h2⟩ := exists_derived_eigensection H hB hS hDk (fun i j n => hle (hΓ i j n)) (fun n => hle (hg n)) (hw l) (f l)
      (hf l) (hfS l) C hc _ rfl (fun j => by
        rw [e]
        exact H.add (hol_sub_of_closure H (H.mul hS.2.1 (hφD l j)) (H.mul H.X (H.mul hg' (hφ l j)))) (H.mul H.X (hCf l j)))
    obtain ⟨c, hc'⟩ := hsp w' h1
    refine ⟨c, fun j => ?_⟩
    have := congrFun h2 j
    rw [Pi.smul_apply, smul_eq_mul, e, hc'] at this
    rw [this]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hf, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      PowerSeries.smul_eq_C_mul]
  choose c hc2 using hΞ
  refine ⟨(Matrix.of fun l' l => c l l').trace, fun ψ n hψ hψn hgψ => ?_⟩
  obtain ⟨-, -, h3, h4, h5, h6⟩ := (hF G.CC G.io h β G.io_norm hβ).2.1 ψ hψ
  have V : torsionValueProperties β (val β ψ) := ⟨fun a b => (h3 _ _ a b).1, fun a b => (h3 _ _ a b).2, h4, h5⟩
  have hφ0 : ∀ l j, val β ψ (es x * f l j) = 0 := fun l j => by
    have := v_mv H V hS.2.2.2.1 (hw l).1.1 j
    rw [hf] at this
    refine this.trans ?_
    simp [torsionValue_eigensection_eq_zero H V hB.1.1 hS hgψ (hw l)]
  have hφD0 : ∀ l j, val β ψ (es x * CoefficientwiseDerivation₂ (D k) (f l j)) = 0 := fun l j => ((hA l j).2 ψ n hψ hψn).2.2.1 (hφ0 l j)
  have hCf0 : ∀ l j, val β ψ (es x * C.mulVec (f l) j) = 0 := fun l j => by
    have := v_mv H V hC (hφ l) j
    rw [show (fun j => es x * f l j) = es x • f l from rfl, Matrix.mulVec_smul] at this
    exact this.trans (by simp [hφ0])
  have hv1 : ∀ u, Hol β (es x * u) → val β ψ (es x * u) = 0 →
      val β ψ (PowerSeries.derivative (R := G.CC) (es x * u)) = val β ψ (es x * PowerSeries.derivative (R := G.CC) u) :=
    fun u hu h0 => by rw [hd1, V.add (hder u hu) (H.mul (H.C x) hu), V.mul (H.C x) hu, h0, mul_zero, add_zero]
  have hv2 : ∀ a b, Hol β a → Hol β b → val β ψ b = 0 →
      val β ψ (PowerSeries.derivative (R := G.CC) (a * b)) = val β ψ a * val β ψ (PowerSeries.derivative (R := G.CC) b) :=
    fun a b ha hb h0 => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, V.add (H.mul ha (H.der hb)) (H.mul hb (H.der ha)),
        V.mul ha (H.der hb), V.mul hb (H.der ha), h0, zero_mul, add_zero]
  let A : Matrix (Fin m) (Fin μ) G.CC := fun j l => val β ψ (es x * PowerSeries.derivative (R := G.CC) (f l j))
  have hsum : ∀ (c : Fin μ → G.CC) j, Hol β (∑ l', PowerSeries.C (c l') * (es x * f l' j)) ∧
      val β ψ (∑ l', PowerSeries.C (c l') * (es x * f l' j)) = 0 ∧
      val β ψ (PowerSeries.derivative (R := G.CC) (∑ l', PowerSeries.C (c l') * (es x * f l' j))) = ∑ l', c l' * A j l' :=
    fun c j => ⟨hol_sum_of_closure H _ fun l' => H.mul (H.C _) (hφ l' j), by
      rw [torsionValue_sum H V _ fun l' => H.mul (H.C _) (hφ l' j)]
      simp only [fun l' => V.mul (H.C (c l')) (hφ l' j), hφ0, mul_zero, Finset.sum_const_zero], by
      rw [map_sum, torsionValue_sum H V _ fun l' => H.der (H.mul (H.C _) (hφ l' j))]
      exact Finset.sum_congr rfl fun l' _ => by
        rw [hv2 _ _ (H.C _) (hφ l' j) (hφ0 l' j), V.C, hv1 _ (hφ l' j) (hφ0 l' j)]⟩
  have hAD : ∀ l j, val β ψ (es x * CoefficientwiseDerivation₂ (D k) (PowerSeries.derivative (R := G.CC) (f l j))) = ∑ l', c l l' * A j l' := by
    intro l j
    have h7 := congrArg (fun u => val β ψ (PowerSeries.derivative (R := G.CC) u)) (hc2 l j)
    have a1 := H.mul hS.2.1 (hφD l j)
    have a2 := H.mul hg' (hφ l j)
    simp only [map_add, map_sub] at h7
    rw [V.add (hol_sub_of_closure H (H.der a1) (H.der (H.mul H.X a2))) (H.der (H.mul H.X (hCf l j))),
      torsionValue_sub H V (H.der a1) (H.der (H.mul H.X a2)), hv2 _ _ hS.2.1 (hφD l j) (hφD0 l j),
      hv2 _ _ H.X a2 (by rw [V.mul hg' (hφ l j), hφ0, mul_zero]), hv2 _ _ H.X (hCf l j) (hCf0 l j), V.X,
      hv2 _ _ hS.2.1 (hsum _ j).1 (hsum _ j).2.1, (hsum _ j).2.2, hv1 _ (hφD l j) (hφD0 l j),
      ← coeffDerivation_derivative_comm hDk (hfS l j), zero_mul, zero_mul, sub_zero, add_zero] at h7
    exact mul_left_cancel₀ hgψ h7
  obtain ⟨ι, b, -, hb, -⟩ := exists_echelon_basis₂ (⊤ : Submodule G.CC (Fin μ → G.CC))
    (fun j => (LinearMap.proj j).comp A.mulVecLin) (fun c _ hc => by
      apply hind
      have hm : IsEigensectionInSubspace p β T E La g x (∑ l, c l • w l) :=
        show ∑ l, c l • w l ∈ eigensectionSubmodule₂ hB E La g x from sum_mem fun l _ => Submodule.smul_mem _ _ (hw l)
      refine eigensection_eq_zero_of_val_derivative H hB hS ψ hψ V h6 hgψ hm fun j => ?_
      have e : La.mulVec (∑ l, c l • w l) j = ∑ l', PowerSeries.C (c l') * (es x * f l' j) := by
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hf, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          PowerSeries.smul_eq_C_mul]
      rw [e, (hsum c j).2.2, ← hc j]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _) μ (by simp)
  let F1 : Matrix (Fin μ) (Fin μ) (PowerSeries G.CC) := fun r l => PowerSeries.derivative (R := G.CC) (f l (ι r))
  have hF1 : ∀ r l, F1 r l ∈ subfieldCoeffSeries₂ L := fun r l => derivative_mem_subfieldCoeffSeries L (hfS l (ι r))
  have hdet : ∀ M : Matrix (Fin μ) (Fin μ) (PowerSeries G.CC), es ((μ : G.CC) * x) * M.det = (es x • M).det :=
    fun M => by rw [Matrix.det_smul, expSeries_natCast_mul, Fintype.card_fin]
  have hH1 : ∀ r l, Hol β ((es x • F1) r l) := fun r l => hder _ (hφ l (ι r))
  have hA1 : (es x • F1).map (val β ψ) = A.submatrix ι id := rfl
  obtain ⟨h8, h9⟩ := torsionValue_det H V _ hH1
  rw [← hdet] at h8 h9
  have ha : (A.submatrix ι id).det ≠ 0 := by
    have : A.submatrix ι id * Matrix.of (fun l k => b k l) = 1 := by
      ext r k'
      rw [Matrix.one_apply, ← hb r k']
      rfl
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, this, Matrix.det_one])
  have hc3 : ∀ u : PowerSeries G.CC, es (-((μ : G.CC) * x)) * (es ((μ : G.CC) * x) * u) = u :=
    fun u => by rw [← mul_assoc, expSeries_neg_mul_expSeries, one_mul]
  have hmu : ∀ (σ : isometricAutFixing L) b, σ.1 x = x + β b → σ.1 ((μ : G.CC) * x) = μ * x + β ((μ : ℤ_[p]) • b) :=
    fun σ b hb => by rw [map_mul, map_natCast, hb, hsm, map_natCast, mul_add]
  obtain ⟨b1, b2, -, b4⟩ := (hDE ((μ : G.CC) * x) _ (fun σ => by
    obtain ⟨b, hb⟩ := hx σ
    exact ⟨_, hmu σ b hb⟩) h8 (by
      rw [hc3, Matrix.det_apply']
      exact show _ ∈ subfieldCoeffSeries₂ L from sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => hF1 _ _)) k).2
      ψ n hψ hψn
  rw [hc3, derivation_det_eq_sum_updateCol₂ (subfieldCoeffSeries₂ L) _ (coeffDerivation_zero hDk) (coeffDerivation_one hDk) (coeffDerivation_neg_one hDk) (coeffDerivation_add_of_mem hDk) (coeffDerivation_mul_of_mem hDk) F1 hF1,
    Finset.mul_sum] at b4
  simp only [hdet] at b4
  have hH2 : ∀ l r l', Hol β ((es x • F1.updateCol l fun r => CoefficientwiseDerivation₂ (D k) (F1 r l)) r l') := fun l r l' => by
    rw [Matrix.smul_apply, Matrix.updateCol_apply]
    split_ifs
    · show Hol β (es x * CoefficientwiseDerivation₂ (D k) (PowerSeries.derivative (R := G.CC) _))
      rw [coeffDerivation_derivative_comm hDk (hfS _ _)]
      exact hder _ (hφD _ _)
    · exact hH1 r l'
  have hA2 : ∀ l, (es x • F1.updateCol l fun r => CoefficientwiseDerivation₂ (D k) (F1 r l)).map (val β ψ) =
      (A.submatrix ι id).updateCol l fun r => ∑ l', (Matrix.of fun l' l => c l l') l' l * A.submatrix ι id r l' := by
    intro l
    ext r l'
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.updateCol_apply, Matrix.updateCol_apply]
    split_ifs
    · exact hAD l (ι r)
    · rfl
  rw [torsionValue_sum H V _ fun l => (torsionValue_det H V _ (hH2 l)).1] at b4
  simp only [fun l => (torsionValue_det H V _ (hH2 l)).2, hA2, sum_det_updateCol_eq_trace_mul_det] at b4
  rw [← hdet, h9, hA1] at b4
  rw [h9, hA1] at b1 b2
  refine ⟨_, ha, b2, fun σ b hb => ?_, mul_right_cancel₀ ha (b4.trans (by ring))⟩
  rw [b1 σ _ (hmu σ b hb), Nat.cast_smul_eq_nsmul, AddChar.map_nsmul_eq_pow]

end
end AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
