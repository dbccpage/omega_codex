import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PairingAndZeta.Linearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BlockZetaTerms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] {K : Type} [NormedField K]
theorem hj1 (hb : AllBlockMatrixIdentities) (ι : K →ₙ+* Ad k) (i l : ℕ) (a : GL (Fin i) K) :
    ((emb ι).comp (bL hb i l) : GL (Fin i) K →* G k (i + l)) a = bl (emb ι a) 1 := by
  show emb ι (bl a 1) = _
  rw [(((hb K i l).map (Ad k) a 1).2 ι).1, map_one]
theorem hj2 (hb : AllBlockMatrixIdentities) (ι : K →ₙ+* Ad k) (i l : ℕ) (d : GL (Fin l) K) :
    ((emb ι).comp (bR hb i l) : GL (Fin l) K →* G k (i + l)) d = bl 1 (emb ι d) := by
  show emb ι (bl 1 d) = _
  rw [(((hb K i l).map (Ad k) 1 d).2 ι).1, map_one]
theorem embed_blockDiagonal_eq_mul (hb : AllBlockMatrixIdentities) (ι : K →ₙ+* Ad k) (i l : ℕ) (a : GL (Fin i) K) (d : GL (Fin l) K) :
    (emb ι (bl a d) : G k (i + l)) = ((emb ι).comp (bR hb i l)) d * ((emb ι).comp (bL hb i l)) a := by
  show _ = emb ι (bl 1 d) * emb ι (bl a 1)
  rw [← map_mul, ← blockDiag_eq_mul₂ hb]
theorem hm1 (hb : AllBlockMatrixIdentities) (ι : K →ₙ+* Ad k) (i l : ℕ) (h : IsPolynomialHeightHom (emb ι : GL (Fin (i + l)) K →* G k (i + l))) :
    IsPolynomialHeightHom ((emb ι).comp (bL hb i l) : GL (Fin i) K →* G k (i + l)) := by
  obtain ⟨h1, C, c, hC⟩ := h
  exact ⟨h1.comp continuous_blockDiag_one_right, C, c, fun x D hD hx => hC (bl x 1) D hD (entryBound_blockDiag₂ hD x 1 hx (entryBound_one₃ hD))⟩
theorem hm2 (hb : AllBlockMatrixIdentities) (ι : K →ₙ+* Ad k) (i l : ℕ) (h : IsPolynomialHeightHom (emb ι : GL (Fin (i + l)) K →* G k (i + l))) :
    IsPolynomialHeightHom ((emb ι).comp (bR hb i l) : GL (Fin l) K →* G k (i + l)) := by
  obtain ⟨h1, C, c, hC⟩ := h
  exact ⟨h1.comp continuous_blockDiag_one_left, C, c, fun x D hD hx => hC (bl 1 x) D hD (entryBound_blockDiag₂ hD 1 x (entryBound_one₃ hD) hx)⟩
theorem apply_blockDiag_mul_embedding_unipotent_mul (hb : AllBlockMatrixIdentities) (ι : K →ₙ+* Ad k) {i l : ℕ} {z : (Ad k)ˣ} {c : ℂ} {Θ : G k (i + l) → ℂ} (h : PP z c Θ) (a : G k i) (d : G k l)
    (u : Blk (i + l) i → K) (x : GL (Fin (i + l)) K) : Θ (bl a d * emb ι (uni u * x)) = Θ (bl a d * emb ι x) := by
  obtain ⟨γ, hγ⟩ := ((hb (Ad k) i l).val a d).2.2.2
  have h1 := hγ (Ad k) (RingHom.id _) (ι ∘ u)
  rw [GeneralLinearGroup.map_id] at h1
  simp only [MonoidHom.id_apply] at h1
  rw [map_mul, (((hb K i l).map (Ad k) 1 1).2 ι).2.2 u, ← mul_assoc, h1, mul_assoc, h.1]
end

theorem term (hht : St_ht) (hb : AllBlockMatrixIdentities) (hzmg : ZetaIntegralModerateGrowth) (hdn1 : ConstantTermPairingProperties) (hdz1 : FirstBlockZetaIntegral) (hdz2 : St_dz2)
    (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) Kp Ts (ι : K →ₙ+* Ad k) π S (hL : Lc μ Kp Ts) (hG : Gl Kp Ts ι π S)
    i l r z c w y ω S' b (L : ℂ → ℂ) (e : G k i → ℂ) (Θ : G k (i + l) → ℂ) (hCp : CentralExponentRelation i l z c w y ω) (hV : ModerateHeckeVector S' b ω e) (hM : HasModerateGrowthOfOrder r Θ) (hP : PP z c Θ)
    (hyp : ∀ A ∈ Ts i, ∃ (N : ℕ) (E : Fin N → ℂ → ℂ) (f : Fin N → G k i → ℂ) (σ : ℝ), (∀ r, Differentiable ℂ (E r) ∧ ModerateHeckeVector S' b ω (f r)) ∧
      ∀ s : ℂ, σ < s.re → ∀ g, L s * LocalGodementJacquetZeta μ (emb ι) A e s g = ∑ r, E r s * f r g)
    (A : Mx i K → ℂ) (hA : A ∈ Ts i) (D : Mx l K → ℂ) (hD : D ∈ Ts l) :
    ∃ (N : ℕ) (E : Fin N → ℂ → ℂ) (f : Fin N → G k i → ℂ) (σ : ℝ), (∀ r, Differentiable ℂ (E r) ∧ ModerateHeckeVector S' b ω (f r)) ∧
      ∀ s : ℂ, σ < s.re → ∀ d,
        Integrable (dnI y e (LocalGodementJacquetZeta μ ((emb ι).comp (bR hb i l)) D (LocalGodementJacquetZeta μ ((emb ι).comp (bL hb i l)) A Θ (s - l / 2)) (s + i / 2)) d) (mb k i w) ∧
        L (s + y) * dn w y e (LocalGodementJacquetZeta μ ((emb ι).comp (bR hb i l)) D (LocalGodementJacquetZeta μ ((emb ι).comp (bL hb i l)) A Θ (s - l / 2)) (s + i / 2)) d =
          ∑ q, E q s * LocalGodementJacquetZeta μ (emb ι) D (dn w y (f q) Θ) s d := by
  obtain ⟨-, σ₁, z1⟩ := hzmg k K μ Kp Ts ι π S hL hG i (i + l) r _ (hm1 hb ι i l (hG.hm _))
  obtain ⟨-, σ₂, z2⟩ := hzmg k K μ Kp Ts ι π S hL hG l (i + l) r _ (hm2 hb ι i l (hG.hm _))
  obtain ⟨r', d1⟩ := hdn1 k i l r z c w y ω hCp
  obtain ⟨-, σ₃, z3⟩ := hzmg k K μ Kp Ts ι π S hL hG l l r' _ (hG.hm l)
  obtain ⟨σ₄, z4⟩ := hdz1 k K μ Kp Ts ι π S hL hG i l r z c w y ω _ hCp (hj1 hb ι i l) S' b e hV
  obtain ⟨σ₅, z5⟩ := hdz2 k K μ Kp Ts ι π S hL hG i l r z c w y ω _ hCp (hj2 hb ι i l)
  obtain ⟨N, E, f, σ₆, hE, z6⟩ := hyp _ ((hL.dec i A hA).2.2.1)
  refine ⟨N, fun q s => E q (s + y), f, |σ₁| + l / 2 + |σ₂| + |σ₃| + |σ₄| + |σ₅| + |σ₆| + |y|, fun q => ⟨?_, (hE q).2⟩, ?_⟩
  · exact (hE q).1.comp (differentiable_id.add_const _)
  intro s hs d
  have hl : (0 : ℝ) ≤ l / 2 := by positivity
  have hi : (0 : ℝ) ≤ i / 2 := by positivity
  have a1 := abs_nonneg σ₁; have a2 := abs_nonneg σ₂; have a3 := abs_nonneg σ₃; have a4 := abs_nonneg σ₄
  have a5 := abs_nonneg σ₅; have a6 := abs_nonneg σ₆; have a7 := abs_nonneg y
  have b1 := le_abs_self σ₁; have b2 := le_abs_self σ₂; have b3 := le_abs_self σ₃; have b4 := le_abs_self σ₄
  have b5 := le_abs_self σ₅; have b6 := le_abs_self σ₆; have b7 := neg_abs_le y
  have e1 : (s - l / 2).re = s.re - l / 2 := by simp
  have e2 : (s + i / 2).re = s.re + i / 2 := by simp
  have e3 : (s + y).re = s.re + y := by simp
  have m1 := (z1 (s - l / 2) (by rw [e1]; linarith) A hA Θ hM).1
  have p1 : PP z c (LocalGodementJacquetZeta μ ((emb ι).comp (bL hb i l)) A Θ (s - l / 2)) := pairingCondition_localZeta μ _ _ _ hP
  have m2 := (z2 (s + i / 2) (by rw [e2]; linarith) D hD _ m1).1
  have p2 := pairingCondition_localZeta μ ((emb ι).comp (bR hb i l)) D (s + i / 2) p1
  refine ⟨(d1 _ e m2 p2 hV.mg.1 hV.sp.1.1 hV.rd hV.sp.2.1).1 d, ?_⟩
  rw [z5 s (by linarith) S' b e hV D hD _ m1 p1, z4 s (by linarith) A hA Θ hM hP]
  have h6 : L (s + y) • LocalGodementJacquetZeta μ (emb ι) (fun x => A fun a b => x b a) e (s + y) = ∑ q, E q (s + y) • f q := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact z6 (s + y) (by rw [e3]; linarith) g
  have dq := fun q => d1 Θ (f q) hM hP (hE q).2.mg.1 (hE q).2.sp.1.1 (hE q).2.rd (hE q).2.sp.2.1
  have h7 : dn w y (∑ q, E q (s + y) • f q) Θ = ∑ q, E q (s + y) • dn w y (f q) Θ := by
    funext d'
    rw [blockPairing_sum_left _ _ _ (fun q => (dq q).1 d')]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have h8 := localGodementJacquetZeta_sum μ (emb ι) D s (HasModerateGrowthOfOrder r') (fun c Φ Φ' h h' => (z3 s (by linarith) D hD Φ h).2.2 c Φ' h')
    (fun t c F hF => hasModerateGrowthOfOrder_sum t c F hF) Finset.univ (fun q => E q (s + y)) (fun q => dn w y (f q) Θ) (fun q => (dq q).2.1)
  have h9 : L (s + y) • LocalGodementJacquetZeta μ (emb ι) D (dn w y (LocalGodementJacquetZeta μ (emb ι) (fun x => A fun a b => x b a) e (s + y)) Θ) s =
      ∑ q, E q (s + y) • LocalGodementJacquetZeta μ (emb ι) D (dn w y (f q) Θ) s := by
    rw [← localGodementJacquetZeta_smul, ← blockPairing_smul_left, h6, h7, h8]
  have h10 := congrFun h9 d
  simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using h10

end GeneralLinearForms.GodementJacquet.BlockZetaTerms
