import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.JetsAtOrigin
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.Statement

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Jets
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Sn MvPowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_jet_basis_at_origin_atEveryPrime (hJ : ThetaEigenvalueOnJetsAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (t u)
    (hL : isLogHodgeTateDecomposition p M.d M.e s.c s.up t u) (k : ℕ) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
    ∃ (N : ℕ) (V : Fin N → Fin M.R → padicComplexPowerSeries p M.h) (w : Fin N → ℕ),
      (∀ σ ∈ H, ∀ l r, ∀ I, multiIndexTotalDegree I ≤ k → coeff I (semilinearVectorAction₂ p s.act s.U σ (V l) r -
        C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) * V l r) = 0) ∧
      (∀ l r, ∀ I, multiIndexTotalDegree I ≤ k → coeff I ((senDerivation₂ p M.d M.e s.c t (V l r) + M.T.mulVec (V l) r) -
        (w l : padicComplexPowerSeries p M.h) * V l r) = 0) ∧
      ∀ x : Fin M.R → padicComplexPowerSeries p M.h, ∃ a : Fin N → ℂ_[p], ∀ r, ∀ I, multiIndexTotalDegree I ≤ k →
        coeff I (x r - ∑ l, C (a l) * V l r) = 0 := by
  classical
  have hp3 : 2 ≤ p := by
    have h1 := X.hyp.1.1
    have h2 := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨Hz, hHzo, -, -, Nk, Kk, cc, mm, w, -, heigJ, hspanJ⟩ :=
    s.gal.2.2.2.2 (0 + 1) (0 : Fin M.h → ℂ_[p]) (fun i => by simp) k
  set V : Fin Nk → Fin M.R → padicComplexPowerSeries p M.h :=
    fun l r => ∑ q, C (cc l q) * MvPowerSeries.map (rankOneBaseCp p).ι (mm l q r) with hMdef
  have hMσ : ∀ σ ∈ Hz, ∀ l r, ∀ I, multiIndexTotalDegree I ≤ k → coeff I (semilinearVectorAction₂ p s.act s.U σ (V l) r -
      C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) * V l r) = 0 := by
    intro σ hσ l r' J hJ
    have hE := congrFun (congrFun (heigJ σ hσ l) r') J
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, padicSeriesVecJet, if_pos hJ, integral_taylor_zero_eq_iota_coeff] at hE
    rw [map_sub, coeff_C_mul, sub_eq_zero, hMdef, vectorAction_sum_C_mul]
    simp only [semilinearVectorAction_map_iota, map_sum, coeff_C_mul, coeff_map]
    exact hE
  refine ⟨Hz, hHzo, Nk, V, w, hMσ, fun l r J hJ' => ?_, fun x => ?_⟩
  · have hyp : ∀ σ ∈ Hz, ∀ r I, multiIndexTotalDegree I ≤ k → coeff I (semilinearVectorAction₂ p s.act s.U σ (V l) r) =
        chi p (σ : padicAbsGaloisGroup p) ^ ((w l : ℕ) : ℤ) * coeff I (V l r) := by
      intro σ hσ r I hI
      have := hMσ σ hσ l r I hI
      rw [map_sub, sub_eq_zero] at this
      rw [this, coeff_C_mul, zpow_natCast, chi_inertia_eq_iota_chi]
    have := hJ hp3 M.d M.e M.R s.act s.c s.up s.U M.T ⟨s.ht, s.H0, s.H1, s.n1, s.c', s.gal, s.sen⟩ Hz (V l) (w l) k
      hHzo hyp t u hL r J hJ'
    rw [map_sub, this, ← map_natCast (C : ℂ_[p] →+* padicComplexPowerSeries p M.h), coeff_C_mul]
    push_cast
    ring
  · set J0 : Fin M.R → (Fin M.h →₀ ℕ) → ℂ_[p] := fun r' I' => if multiIndexTotalDegree I' ≤ k then coeff I' (x r') else 0 with hJ0
    have hsupp : ∀ r' I', k < multiIndexTotalDegree I' → J0 r' I' = 0 := fun r' I' hI' => by simp [hJ0, not_le.2 hI']
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hspanJ J0 hsupp)
    refine ⟨a, fun r' I' hI' => ?_⟩
    have := congrFun (congrFun ha r') I'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, padicSeriesVecJet, if_pos hI', integral_taylor_zero_eq_iota_coeff, hJ0] at this
    rw [map_sub, sub_eq_zero, ← this, hMdef]
    simp only [map_sum, coeff_C_mul, coeff_map]

theorem jets_at_origin_statement_atEveryPrime (p : ℕ) [Fact p.Prime] : Jets_Cut_atEveryPrime p := by
  classical
  intro hJ X M z s ho
  obtain ⟨t, u, hL⟩ := s.sen.2.2.2.2.1
  choose Hk hHk N V w h1 h2 h3 using exists_jet_basis_at_origin_atEveryPrime hJ s t u hL
  refine ⟨Hk 1, hHk 1, fun H hH b hres k => ?_⟩
  obtain ⟨j, hj, hjC⟩ := ho.1
  have hD : ∀ f, (∀ I, multiIndexTotalDegree I ≤ k → coeff I f = 0) → Deg k (j f) := fun f hf => by
    rw [hj]; exact ho.2.2.2.2.2.2.2.1 k f hf
  let H' : Subgroup H := (Hk k).comap (s.O.res.comp H.subtype)
  have hfin : H'.FiniteIndex := by
    have := s.S.G_compact
    have : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
    have : Finite (H ⧸ H') := Subgroup.quotient_finite_of_isOpen H'
      ((hHk k).preimage (s.O.res_cont.comp continuous_subtype_val))
    exact Subgroup.finiteIndex_of_finite_quotient
  have hb : s.β (Pi.single ⟨0, by simp [ModAtEveryPrime.h]⟩ 1) ≠ 0 := fun h0 => by
    obtain ⟨c, hc, hl⟩ := b.β_low
    have := hl (Pi.single ⟨0, by simp [ModAtEveryPrime.h]⟩ 1)
    rw [h0, norm_zero, Pi.norm_single, norm_one, mul_one] at this
    exact absurd hc (not_lt.mpr this)
  let y : IteratedPowerSeries s.G.CC := PowerSeries.C PowerSeries.X
  let e := (finProdFinEquiv : Fin (k + 1) × Fin (N k) ≃ Fin ((k + 1) * N k))
  refine ⟨H', hfin, fun hk => ?_, (k + 1) * N k, fun l r => y ^ ((e.symm l).1 : ℕ) * j (V k (e.symm l).2 r),
    fun l => w k (e.symm l).2, fun σ hσ l r => ?_, fun l r => ?_, fun x => ?_⟩
  · subst hk
    exact eq_top_iff.mpr fun σ _ => hres σ σ.2
  · have hy : s.a2 σ y = y := by
      ext1 i
      rcases i with _ | i <;> simp [y, SrcAtEveryPrime.a2, coeffMapRescale, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    have ha : ∀ f, j (semilinearSeriesAction₂ p s.act (s.O.res σ) f) = s.a2 σ (j f) := fun f => by
      rw [hj, hj]; exact ho.2.2.2.2.2.1 σ f
    have hck : j (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (s.O.res σ)) ^ w k (e.symm l).2)) = kC (s.ck σ ^ w k (e.symm l).2) := by
      rw [hjC, map_pow, SrcAtEveryPrime.ck, s.O.chi_eq, Top.rankOneBaseCp_iota₂]
    convert degreeVanishing_mul_of_right (y ^ ((e.symm l).1 : ℕ)) (hD _ (h1 k (s.O.res σ) hσ (e.symm l).2 r)) using 1
    rw [map_sub, map_mul, hck, mul_sub, mul_left_comm]
    congr 1
    simp only [semilinearVectorAction₂, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow, hy, Finset.mul_sum, Matrix.map_apply,
      cocycleOverPadicComplex, ← hj, ha, SrcAtEveryPrime.iwasawaToPlane, Top.rankOneBaseCp_iota₂]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · have hE : ∀ n : ℕ, PlaneEulerOperator (y ^ n) = 0 := fun n => by rw [← map_pow]; exact eulerDerivation_C _
    convert degreeVanishing_mul_of_right (y ^ ((e.symm l).1 : ℕ)) (hD _ (h2 k (e.symm l).2 r)) using 1
    rw [map_sub, map_add, map_mul, map_natCast, hj (senDerivation₂ _ _ _ _ _ _), ho.2.2.2.2.1 t u hL, ← hj, ThP, planeEulerOperator_mul, hE]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, SrcAtEveryPrime.T, Matrix.map_apply, ← hj, mul_sub, mul_add,
      Finset.mul_sum, zero_mul, zero_add]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
  · obtain ⟨a, ha⟩ := exists_degreeVanishing_sub_sum_pow_mul (k := k) j (V k) (fun v => by
      obtain ⟨a, ha⟩ := h3 k v
      refine ⟨fun l => s.G.io (a l), fun r => ?_⟩
      have := hD _ (ha r)
      simpa only [map_sub, map_sum, map_mul, hjC] using this) hb _ ((hj _).trans (ho.2.1 _)) x
    refine ⟨fun l => a (e.symm l), fun r => ?_⟩
    rw [Equiv.sum_comp e.symm (fun l => kC (a l) * (y ^ (l.1 : ℕ) * j (V k l.2 r)))]
    exact ha r

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Jets

end
