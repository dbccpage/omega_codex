import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerTwoPlaces.TorusValues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTwoPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]
variable {c : k} {S T : Finset (Pl k)} {u₀ : Pl k} {δ ϖ₀ : (u₀.adicCompletion k)ˣ} {M : (Ad k)ˣ} {a : Sys k} {Θ Θβ : G k (m + 1) → ℂ} {aw : G k m → ℂ}

theorem whittakerCoeff_scalar_pow_eq_zero_of_lt (hk : AdelicBasicFacts) (hyp510 : ShintaniWhittakerFormula) (V : PrescribedWeightTypedVector c S T u₀ δ ϖ₀ M a Θ Θβ aw) (hm : 0 < m) {u₁ : Pl k} (h1 : u₁ ∉ S) (h0 : (0 : ℂ) ∉ a u₁)
    (ϖ₁ : (u₁.adicCompletion k)ˣ) (hϖ₁ : Unif u₁ ϖ₁) (j₀ j : ℕ) (hj : j₀ < j) :
    co c 0 Θ (uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁ ^ j₀)) * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j))) = 0 := by
  have hc := hk.cmp k (m + 1)
  have M1 : MatApi (u₁.adicCompletion k) (m + 1) := hk.mat _ _
  set l : Fin (m + 1) → ℤ := fun i => if i.val < m then (j₀ : ℤ) - j else 0 with hl
  have e : (uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁ ^ j₀)) * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j)) : G k (m + 1)) = finitePlaceEmbedding u₁ (dg fun i => ϖ₁ ^ l i) := by
    rw [← map_mul, ← map_mul, adelicBlockEmbed_localEmbed_eq hc (hk.cmp k m), map_mul, map_pow, map_pow, blockEmbed_scalar_eq_diagonal M1, blockEmbed_scalar_eq_diagonal M1, diagonal_pow₂ M1, diagonal_pow₂ M1, ← M1.dg.1]
    congr 2
    funext i
    simp only [Pi.mul_apply, Pi.pow_apply, hl]
    split_ifs
    · rw [_root_.zpow_sub, zpow_natCast, zpow_natCast, inv_pow]
    · simp
  rw [e]
  have w := V.w 1 (finitePlaceEmbedding u₁ (dg fun i => ϖ₁ ^ l i)) (fun u _ => map_one _) (fun u hu => (hc.jF u₁ _).2.2 u (fun e => h1 (e ▸ hu))) (hc.jF u₁ _).1
  rw [map_one, one_mul] at w
  rw [w]
  obtain ⟨r, hr⟩ := V.mgβ.1
  obtain ⟨s, hs, -, H⟩ := hyp510 k (m + 1) c u₁ ϖ₁ (a u₁) Θβ (unramified_compl_singleton_of_notMem V.un (fun h => h1 h.1)) hϖ₁ hr.1 V.mgβ.2 (V.sat u₁ h1).2 h0
  have hna : ¬ Antitone l := by
    intro h
    have := h (Fin.zero_le (Fin.last m))
    simp only [hl, Fin.val_last, lt_irrefl, if_false, Fin.val_zero, hm, if_true] at this
    omega
  have h2 := H 1 (map_one _) l
  rw [one_mul, hs.zero l hna, zero_mul] at h2
  have hq : (√(q u₁) : ℂ) ≠ 0 := by
    have : 0 < q u₁ := lt_of_lt_of_le (by norm_num) ((hk.q1 k).1 u₁)
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rw [h3, mul_zero]
  · exact absurd h3 (zpow_ne_zero _ hq)

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → HeckePolynomialsAreTranslateSums → HeckeSumsFiniteRepresentatives → HeckeSumOnWhittakerFunction → ShintaniWhittakerFormula → St_p2n → St_wd := by
  intro hk hC hcoL hpeR hepR hepW hyp510 hp2n k _ _ _ _ m c S T u₀ δ ϖ₀ M a Θ Θβ aw v u₁ u₂ u₃ p p' f₂ f₃ P₁ d₁ P₂ d₂ ϖ ϖ₁ ϖ₂ ϖ₃ Q hm V Ch ha hϖ hϖ₁ hϖ₂ hϖ₃ hQ
  obtain ⟨vT, u2T, u3T, v2, v3, h23⟩ := Ch.vT
  have hc := hk.cmp k (m + 1)
  have hc' := hk.cmp k m
  have v1 : v ≠ u₁ := fun e => Ch.u1 (e ▸ V.sub vT)
  have u21 : u₂ ≠ u₁ := fun e => Ch.u1 (e ▸ V.sub u2T)
  have u31 : u₃ ≠ u₁ := fun e => Ch.u1 (e ▸ V.sub u3T)
  obtain ⟨r, hr, -⟩ := V.mg
  obtain ⟨μ, hμ, Hμ⟩ := (hpeR k m u₂ u₃ ϖ₂ ϖ₃ hϖ₂ hϖ₃ h23).2 P₂
  have hop : op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ = act μ Θ := (Hμ Θ (V.kH u₂ u2T) (V.kH u₃ u3T)).2.2
  have hcont : Continuous (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ) := by rw [hop]; exact act_cont μ hr.1
  refine ⟨fun y hy hyv l => ?_, ?_⟩
  · have hyS : y ∈ CentreMirabolicLocus S := ⟨hy.1, fun u hu => hy.2 u (Finset.mem_insert_of_mem hu)⟩
    unfold EigenvectorFromZeros.sq d0
    by_cases hl : l = 0
    · subst hl; rw [uniformiserPower_zero_eq_one, mul_one, if_pos rfl]; simp
    · rw [if_neg hl, zero_mul, whittakerCoeff_polynomialOperator hcoL c u₁ ϖ₁ Q _ hcont, Finset.sum_eq_zero, zero_mul]
      intro j _
      rw [hop, hcoL k (m + 1) c 0 μ Θ hr.1]
      unfold act Finsupp.sum
      rw [Finset.sum_eq_zero, mul_zero]
      intro x hx
      obtain ⟨h, hh, rfl⟩ := hμ x hx
      have hv1 : gv v ((finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j) : G k m) * h) = 1 := by
        rw [map_mul, (hc'.jF u₁ _).2.2 v v1, hh.2 v (by simp [v2, v3]), mul_one]
      have e : y * pw v ϖ l * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j)) * uh h = (y * uh ((finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j) : G k m) * h)) * pw v ϖ l := by
        unfold pw
        rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, comm_v hc' v _ _ hv1, map_mul _ (_ * h), ← mul_assoc]
      simp only
      rw [e, whittakerCoeff_uniformiserPower_eq_zero hk hC V vT ϖ hϖ (mul_adelicBlockEmbed_mem_centreMirabolicSet hk.mat hyS _) (by rw [map_mul, hyv, localComponent_adelicBlockEmbed₂, hv1, map_one, mul_one]) l hl, mul_zero]
  · obtain ⟨l, hl⟩ := hp2n m P₂ Ch.n2
    set j₀ := Q.natTrailingDegree with hj₀
    have tY : ∀ (S' : Finset (Pl k)) (h : G k m), (uh h : G k (m + 1)) ∈ CentreMirabolicLocus S' := fun S' h => by
      have := mul_adelicBlockEmbed_mem_centreMirabolicSet hk.mat (one_mem_centreMirabolicSet S') h; rwa [one_mul] at this
    have gY : ∀ (w : Pl k) (D : GL (Fin m) (u₁.adicCompletion k)), w ≠ u₁ → gv w (uh (finitePlaceEmbedding u₁ D) : G k (m + 1)) = 1 := fun w D hw => by
      rw [localComponent_adelicBlockEmbed₂, (hc'.jF u₁ D).2.2 w hw, map_one]
    have m1 : uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁ ^ j₀)) * pw u₃ ϖ₃ l.2 ∈ CentreMirabolicLocus (insert u₁ S) := mul_adelicBlockEmbed_mem_centreMirabolicSet hk.mat (tY _ _) _
    have m2 : uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁ ^ j₀)) * pw u₃ ϖ₃ l.2 * pw u₂ ϖ₂ l.1 ∈ CentreMirabolicLocus (insert u₁ S) := mul_adelicBlockEmbed_mem_centreMirabolicSet hk.mat m1 _
    refine ⟨_, m2, by rw [map_mul, map_mul, gY v _ v1, localComponent_pw_eq_one_of_ne hk.cmp v3, localComponent_pw_eq_one_of_ne hk.cmp v2, mul_one, mul_one], ?_⟩
    rw [whittakerCoeff_polynomialOperator hcoL c u₁ ϖ₁ Q _ hcont]
    have term : ∀ j, co c 0 (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ) (uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁ ^ j₀)) * pw u₃ ϖ₃ l.2 * pw u₂ ϖ₂ l.1 * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j))) * pz u₂ l.1 * pz u₃ l.2 =
        peL (L2 m) (Sum.elim (fun i : Fin m => EsL (i.val + 1)) fun i : Fin m => EsR (i.val + 1)) P₂ (fun x => d0 x.1 * d0 x.2) l *
          co c 0 Θ (uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁ ^ j₀)) * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j))) := by
      intro j
      have hy0 : (uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁ ^ j₀)) * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j)) : G k (m + 1)) ∈ CentreMirabolicLocus S := mul_adelicBlockEmbed_mem_centreMirabolicSet hk.mat (tY _ _) _
      have K := key hk hC hcoL hpeR hepR hepW V u2T u3T h23 ϖ₂ ϖ₃ hϖ₂ hϖ₃ P₂ hy0 (by rw [map_mul, gY _ _ u21, gY _ _ u21, mul_one]) (by rw [map_mul, gY _ _ u31, gY _ _ u31, mul_one]) l
      simp only [TT] at K
      rw [← K]
      have c3 : pw u₃ ϖ₃ l.2 * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j)) = uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j)) * pw u₃ ϖ₃ l.2 := by
        unfold pw; rw [← map_mul, comm_ne hk.cmp u31, map_mul]
      have c2 : pw u₂ ϖ₂ l.1 * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j)) = uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j)) * pw u₂ ϖ₂ l.1 := by
        unfold pw; rw [← map_mul, comm_ne hk.cmp u21, map_mul]
      rw [mul_assoc _ (pw u₂ ϖ₂ l.1), c2, ← mul_assoc, mul_assoc _ (pw u₃ ϖ₃ l.2), c3, ← mul_assoc]
    have one : (uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁ ^ j₀)) * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j₀)) : G k (m + 1)) = 1 := by
      rw [← map_mul, ← map_mul, partialScalar_inv₃, inv_pow, mul_inv_cancel, map_one, map_one]
    have w1 : co c 0 Θ 1 = aw 1 * co c 0 Θβ 1 := by
      have := V.w 1 1 (fun u _ => map_one _) (fun u _ => map_one _) (map_one _)
      rwa [map_one, one_mul] at this
    intro hz
    have Sx := congrArg (fun z => z * pz u₂ l.1 * pz u₃ l.2) hz
    simp only [zero_mul] at Sx
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single j₀] at Sx
    · rw [mul_assoc, mul_assoc, ← mul_assoc (co c 0 _ _), term, one, w1] at Sx
      have hcq : Q.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.1 (Polynomial.natTrailingDegree_mem_support_of_nonzero hQ)
      exact (mul_ne_zero hcq (mul_ne_zero hl (mul_ne_zero V.a1 V.ne))) Sx
    · intro j hj hne
      have : j₀ < j := lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp j hj) (Ne.symm hne)
      rw [mul_assoc, mul_assoc, ← mul_assoc (co c 0 _ _), term, whittakerCoeff_scalar_pow_eq_zero_of_lt hk hyp510 V hm Ch.u1 (ha u₁ Ch.u1) ϖ₁ hϖ₁ j₀ j this]
      simp
    · intro h
      exact absurd (Polynomial.natTrailingDegree_mem_support_of_nonzero hQ) h

end GeneralLinearForms.Proofs₂.WhittakerTwoPlaces
