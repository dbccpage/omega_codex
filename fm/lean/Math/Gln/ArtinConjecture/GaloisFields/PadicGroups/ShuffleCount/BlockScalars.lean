import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.GeneratorScalars
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter MeasureTheory SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
open scoped Classical Pointwise Matrix ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv ArtinGaloisProofs.f43
open ArtinGaloisProofs.JacquetOperatorsCommute (Lev LeviIntegralPoints₃ LeviDoubleCoset hfn)

variable {x : LocalCorrespondence.LF} {n i c : ℕ} {C : Fin n → (x.Kˣ →* ℂˣ)} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

theorem det_v1 {m : ℕ} {g : GL (Fin m) x.K} (hg : g ∈ RamanujanSelberg.KO x.v m) : Valued.v g.val.det = 1 := by
  refine le_antisymm (det_int (mem_integralGL_iff_hasIntegralEntries.1 hg).1) ?_
  have e : g.val.det * (g⁻¹).val.det = 1 := by rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have e' := congrArg Valued.v e
  rw [map_mul, map_one] at e'
  rw [← e']
  exact mul_le_of_le_one_right' (det_int (mem_integralGL_iff_hasIntegralEntries.1 (inv_mem hg)).1)

theorem det_ord {m : ℕ} {j : GL (Fin m) x.K} {o : Fin m → ℤ} {b : GL (Fin m) x.K} (hu : b.val.BlockTriangular id)
    (hk : b⁻¹ * j ∈ RamanujanSelberg.KO x.v m) (hv : ∀ a, Valued.v (b.val a a) = WithZero.exp (-o a)) :
    Valued.v j.val.det = WithZero.exp (-∑ a, o a) := by
  have : j.val.det = b.val.det * (b⁻¹ * j).val.det := by rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel_left]
  rw [this, map_mul, det_v1 hk, mul_one, Matrix.det_of_upperTriangular hu, map_prod]
  simp only [hv]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← WithZero.exp_add, neg_add]

theorem nu_blk (h : Stab (PS C)) (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {w : Shuffle₂ n i} (hadm : Adm C χ w) {m m' s : ℕ}
    {e : Fin m ⊕ Fin m' ≃ Fin n} (hS : Side e i) (he : ∀ k, (e (.inl k)).val = s + k.val) {r : ℕ} (hr : r ≤ m)
    [NeZero m] (l : Lev x n i) (hl : l.1 = emb e (ArtinGalois.CyclicBaseChangeInputs.lp r ϖ)) :
    nu C χ w l = ((SymplecticTransfer.qv x.v ^ (-(((n : ℝ) - m) / 2 - s) * r) * Real.sqrt (SymplecticTransfer.qv x.v) ^ (r * (m - r)) : ℝ) : ℂ) *
      (Finset.univ.val.map fun k => par C ϖ w (e (.inl k))).esymm r := by
  obtain ⟨k1, k2, J, h1, h2, he0, hJ⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := m) ϖ hχ.1 r hr
  have hlp : (ArtinGalois.CyclicBaseChangeInputs.lp r ϖ : GL (Fin m) x.K) = k1 * SymplecticTransfer.tμ m x.v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r)) * k2 := by
    rw [← he0]
    refine Units.ext (Matrix.ext fun a b => ?_)
    by_cases hab : a = b
    · subst hab; simp [ArtinGalois.CyclicBaseChangeInputs.lp, diagonalGL₂, RamanujanSelberg.blockScalarDiagonal]; split_ifs <;> rfl
    · simp [ArtinGalois.CyclicBaseChangeInputs.lp, diagonalGL₂, RamanujanSelberg.blockScalarDiagonal, hab]
  have hJ' : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO x.v m) (ArtinGalois.CyclicBaseChangeInputs.lp r ϖ) J := ArtinGaloisProofs.a12_satake.reps_congr h1 h2 hlp hJ
  have el : l = embL hS (ArtinGalois.CyclicBaseChangeInputs.lp r ϖ) := Subtype.ext hl
  subst el
  have hF : ∀ a k, IsLev i a → k ∈ IntegralLeviSubgroup i → Phi C χ w (a * k) = Phi C χ w a := fun a k => Phi_right h hχ hc hadm
  refine (sum_reps hS hJ' (Phi C χ w) hF).trans ?_
  set t : Fin m → ℂ := fun k => par C ϖ w (e (.inl k)) with ht
  have sc : ∀ j ∈ J, Phi C χ w (emb e j) =
      ((SymplecticTransfer.qv x.v ^ (-(((n : ℝ) - m) / 2 - s) * r) : ℝ) : ℂ) * iwasawaSphericalFunction (v := x.v) t j := fun j hj => by
    rw [Phi_sph h hχ hc hadm (emb_lev hS j)]
    obtain ⟨o, b, hu, hk, hv⟩ := ArtinGaloisProofs.a12_satake.exists_iwasawa_exponent x.v j
    have hor : ∑ a, o a = (r : ℤ) := by
      obtain ⟨u, hu', v, hv', ej⟩ := hJ'.1 j hj
      have d1 := det_ord hu hk hv
      rw [ej, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, det_v1 hu', det_v1 hv',
        one_mul, mul_one] at d1
      have d2 : Valued.v (ArtinGalois.CyclicBaseChangeInputs.lp (x := x) (n := m) r ϖ).val.det = WithZero.exp (-(r : ℤ)) := by
        simp only [ArtinGalois.CyclicBaseChangeInputs.lp, diagonalGL₂, Matrix.det_diagonal, map_prod]
        rw [show ∀ f : Fin m → WithZero (Multiplicative ℤ), (∀ a, f a = if a.val < r then WithZero.exp (-1 : ℤ) else 1) →
          ∏ a, f a = WithZero.exp (-(r : ℤ)) from fun f hf => ?_]
        · intro a; split_ifs
          · exact hχ.1
          · simp
        · simp only [hf, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
          rw [show (Finset.univ.filter fun a : Fin m => a.val < r).card = r from by
            rw [Fin.card_filter_val_lt]; exact min_eq_right hr, ← WithZero.exp_nsmul]
          simp
      rw [d2] at d1
      have := WithZero.exp_inj.1 d1
      omega
    let O : Fin n → ℤ := fun a => Sum.elim o 0 (e.symm a)
    have hI : ArtinGalois.AutomorphicAnalyticInputs.InIwasawaCell x.v (emb e j) O := by
      refine ⟨emb e b, fun p q hpq => ?_, by rw [← map_inv, ← map_mul]; exact emb_int hk, fun a => ?_⟩
      · obtain ⟨p, rfl⟩ := e.surjective p
        obtain ⟨q, rfl⟩ := e.surjective q
        rw [emb_apply]
        rcases p with p | p <;> rcases q with q | q
        · have h0 : (e (.inl q)).val < (e (.inl p)).val := hpq
          rw [he, he] at h0
          exact hu (show q < p from Fin.lt_def.2 (by omega))
        · rfl
        · rfl
        · rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, if_neg]
          rintro rfl; exact lt_irrefl _ hpq
      · obtain ⟨p, rfl⟩ := e.surjective a
        rw [emb_apply]
        rcases p with p | p <;> simp [O, hv]
    rw [ArtinGaloisProofs.a12_satake.sphericalFunction_eq_of_iwasawa x.v _ hI, ArtinGaloisProofs.a12_satake.sphericalFunction_eq_of_iwasawa x.v t ⟨b, hu, hk, hv⟩, ← mul_assoc, ← Complex.ofReal_mul]
    congr 1
    · congr 1
      rw [δnh, δnh, ← Equiv.prod_comp e, Fintype.prod_sum_type]
      have q0 : 0 < SymplecticTransfer.qv x.v := residueCard_pos₃ x.v
      simp only [O, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Int.cast_zero, mul_zero,
        Real.rpow_zero, Finset.prod_const_one, mul_one]
      rw [← Real.rpow_sum_of_pos q0, ← Real.rpow_sum_of_pos q0, ← Real.rpow_add q0]
      congr 1
      rw [show (r : ℝ) = ∑ a, (o a : ℝ) by exact_mod_cast hor.symm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show ((e (.inl a)).val : ℝ) = s + a.val by exact_mod_cast he a]
      ring
    · rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
      simp [O, t]
  rw [Finset.sum_congr rfl sc, ← Finset.mul_sum]
  have hJK : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup x.v (Fin m)) (SymplecticTransfer.tμ m x.v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r))) J := by
    rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ
  have hcc := (ArtinGaloisProofs.a12_satake.isHeckeEigenfunction_sphericalFunction (v := x.v) (t := t) fun k => by
    simp only [t, par, characterOnField_coe]; exact Units.ne_zero _).2 r hr J hJK 1
  simp only [one_mul, iwasawaSphericalFunction_of_integral (one_mem _), mul_one] at hcc
  rw [hcc, ArtinGaloisProofs.a12_satake.cc, Finset.esymm_map_val, RamanujanSelberg.HeckeCosetSatake.delta r hr, Complex.ofReal_mul, mul_assoc]
  rfl

end ArtinGaloisProofs.ShuffleOrbitFiltration
