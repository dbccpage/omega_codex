import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.PeriodMatrixInvertibility.TensorIsomorphism
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.PeriodMatrixInvertibility.Norm
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.PeriodMatrixInvertibility.NormOfDeterminant
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
open PadicHodge PadicHodge.W PadicHodge.G BreuilKisin
open scoped TensorProduct
noncomputable section
namespace ArtinAllFieldsProofs.BmaxCoefficientTensor
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algM algB

theorem mem_nonZeroDivisors_of_dvd {R : Type} [CommRing R] {a b : R} (h : a ∣ b) (hb : b ∈ nonZeroDivisors R) :
    a ∈ nonZeroDivisors R := by
  obtain ⟨c, rfl⟩ := h
  refine mem_nonZeroDivisors_iff_right.2 fun x hx => (mem_nonZeroDivisors_iff_right.1 hb) x ?_
  rw [← mul_assoc, hx, zero_mul]

theorem det_mem_nonZeroDivisors (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {N : ℕ} (Y : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E)))
    (Z : Matrix (Fin N) (Fin N) (BdRPlusWithCoefficients p (OE E))) (c : ℕ)
    (hZ : Z * Y.map (iota p (OE E)) = iota p (OE E) (tB p (OE E)) ^ c • (1 : Matrix (Fin N) (Fin N) _)) :
    Y.det ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)) := by
  have D := drs (p := p) (OE E) (integers_isCoefficientRing E)
  obtain ⟨ι, -, hι⟩ := D.iota
  have e2 : (Y.map ι).det = ι Y.det := (RingHom.map_det ι Y).symm
  have hd : Z.det * ι Y.det = (ι (tB p (OE E)) ^ c) ^ N := by
    have := congrArg Matrix.det hZ
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← hι, e2] at this
    exact this
  have ht : ι (tB p (OE E)) ∈ nonZeroDivisors (BdRPlusWithCoefficients p (OE E)) := by
    obtain ⟨u, hu⟩ := D.iota_t
    rw [← hι] at hu
    exact mem_nonZeroDivisors_of_dvd ⟨u, hu.symm⟩ D.nzd
  have hι1 : ι Y.det ∈ nonZeroDivisors (BdRPlusWithCoefficients p (OE E)) :=
    mem_nonZeroDivisors_of_dvd (Dvd.intro_left _ hd) (pow_mem (pow_mem ht c) N)
  refine mem_nonZeroDivisors_iff_right.2 fun x hx => ?_
  have h1 : ι x * ι Y.det = 0 := by rw [← map_mul, hx, map_zero]
  have h2 := (mem_nonZeroDivisors_iff_right.1 hι1) _ h1
  exact D.iota_inj (by rw [← hι, h2, map_zero])

theorem char_step {R : Type} [CommRing R] (z : ℤ_[p] →+* R) (hp : IsUnit (p : R)) {X Y : ℕ} (χ a : ℤ_[p])
    (η : ℤ_[p]ˣ) (n s : R) (h : z χ ^ X * (n * z a) = (p : R) ^ Y * s) (hD : a * η = (p : ℤ_[p]) ^ Y) :
    s = z (((η⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * χ ^ X) * n := by
  have hP : z a * z η = (p : R) ^ Y := by rw [← map_mul, hD, map_pow, map_natCast]
  have h2 : z χ ^ X * n = s * z η :=
    (hp.pow Y).mul_left_cancel (by linear_combination (z η) * h - (z χ ^ X * n) * hP)
  have hinv : z ((η⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * z η = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  rw [map_mul, map_pow]
  linear_combination (-s) * hinv - z ((η⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * h2

theorem am (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (x : BmaxPlusWithCoefficients p ℤ_[p]) :
    x ⊗ₜ[ℤ_[p]] (1 : OE E) = algebraMap (BmaxPlusWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p] ⊗[ℤ_[p]] OE E) x := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

theorem det_dvd_t (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {N : ℕ} (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p)))
    (m : ℕ) (ρ : Γ p → GL (Fin N) (Qp p)) (hρ : IsRepL H ρ) (hρE : ∀ g ∈ H, ∀ i j, (ρ g).val i j ∈ E)
    (Y : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (hA : ArtinAllFieldsProofs.CrystallineAdmissibility.ActOnU E H m ρ Y)
    (hδ : Y.det ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E))) :
    ∃ (w : BmaxPlusWithCoefficients p (OE E)) (d : ℕ), w * Y.det = tB p (OE E) ^ d := by
  obtain ⟨F, k1, k2⟩ := ex_F E
  have fz : ∀ a, F (zB p (OE E) a) = zB p ℤ_[p] a ⊗ₜ 1 := fun a => by rw [← Bk_zB_tmul_one E a, k2]
  have fa : ∀ a, F (rB p _ (aR p _ a)) = 1 ⊗ₜ a := fun a => by rw [← Bk_one_tmul_eq_rB E a, k2]
  have fσ : ∀ g y, F ((mσ (OE E) g).B y) = Algebra.TensorProduct.map (sZ g) (AlgHom.id ℤ_[p] (OE E)) (F y) :=
    fun g y => by
      have := k2 (Algebra.TensorProduct.map (sZ g) (AlgHom.id ℤ_[p] (OE E)) (F y))
      rw [Bk_galois_equivariant, k1] at this
      exact this
  set δ := Y.det with hδd
  set δ' := F δ with hδ'd
  have hδ' : δ' ∈ nonZeroDivisors (BmaxPlusWithCoefficients p ℤ_[p] ⊗[ℤ_[p]] OE E) :=
    mem_nonZeroDivisors_iff_right.2 fun s hs => by
      have : PeriodRingTensorMap E s * δ = 0 := by rw [← k1 δ, ← map_mul, hs, map_zero]
      rw [← k2 s, (mem_nonZeroDivisors_iff_right.1 hδ) _ this, map_zero]
  obtain ⟨K, fd, rfl⟩ := GaloisInvariantsOfPeriods.ex_K hH
  have R := PeriodModulesAndTowers.regMax (PeriodModulesAndTowers.sen p) (PeriodModulesAndTowers.frac p) K fd
  have : IsDomain (PeriodModulesAndTowers.Bmax p) := R.dom
  have : IsDomain (BmaxPlusWithCoefficients p ℤ_[p]) := Function.Injective.isDomain (bT p ℤ_[p]) (bT_injective coef_padicInt₂)
  set n := Algebra.norm (BmaxPlusWithCoefficients p ℤ_[p]) δ' with hnd
  have hn : n ≠ 0 := norm_ne_zero δ' hδ'
  have : ∀ g, ∃ M : GL (Fin N) E, g ∈ K.fixingSubgroup →
      Matrix.GeneralLinearGroup.map (algebraMap E (Qp p)) M = ρ g := fun g => by
    by_cases hg : g ∈ K.fixingSubgroup
    · let M : Matrix (Fin N) (Fin N) E := Matrix.of fun i j => ⟨_, hρE g hg i j⟩
      have : M.det ≠ 0 := fun h0 => (ρ g).det_ne_zero (by
        have := (algebraMap E (Qp p)).map_det M
        rw [h0, map_zero] at this
        exact this.symm)
      exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M this, fun _ => Units.ext rfl⟩
    · exact ⟨1, fun a => (hg a).elim⟩
  choose ρ' hρ' using this
  obtain ⟨η, hηm, hηc, hηχ⟩ := PeriodModulesAndTowers.FontainePeriodRegularity.ex_eta hρ E ρ' hρ'
  set e := Module.finrank ℤ_[p] (OE E) with hed
  have he : Module.finrank (BmaxPlusWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p] ⊗[ℤ_[p]] OE E) = e := Module.finrank_baseChange
  let cy : Γ p → ℤ_[p]ˣ := fun g => cyclotomicCharacter (Qp p) p g.toRingEquiv
  let lam : Γ p → ℤ_[p]ˣ := fun g => (η g)⁻¹ * cy g ^ (e * (m * N))
  have key : ∀ g ∈ K.fixingSubgroup, (mσ ℤ_[p] g).B n = zB p ℤ_[p] (lam g) * n := by
    intro g hg
    obtain ⟨r, k, hr, eq⟩ := hA g hg
    have e1 := congrArg Matrix.det eq
    rw [Matrix.det_smul, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, RingHom.comp_apply] at e1
    have e2 := congrArg F e1
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_natCast, fσ, fa] at e2
    rw [show rB p (OE E) (iR p (OE E) (algebraMap ℤ_[p] (Ainf p)
      ((cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p])))) = zB p (OE E) (cy g : ℤ_[p]) from rfl, fz,
      am] at e2
    have e3 := congrArg (Algebra.norm (BmaxPlusWithCoefficients p ℤ_[p])) e2
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, Algebra.norm_algebraMap, he,
      norm_one_tmul, norm_map, ← map_natCast (algebraMap (BmaxPlusWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p] ⊗[ℤ_[p]] OE E)),
      Algebra.norm_algebraMap, he, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at e3
    have hD := norm_det_eta E (ρ' g).val r k (fun i j => by
      have h1 : (((ρ' g).val i j : E) : Qp p) = (ρ g).val i j := by
        rw [← hρ' g hg]; rfl
      rw [h1, hr]
      rfl) (η g) (hηχ g hg)
    have := char_step (zB p ℤ_[p]) isUnit_p_bmaxPlusWithCoefficients (X := e * (m * N)) (Y := e * (k * N)) (cy g : ℤ_[p])
      (Algebra.norm ℤ_[p] r.det) (η g) n ((mσ ℤ_[p] g).B n) e3
      hD
    rw [this]
    simp [lam, Units.val_mul, Units.val_pow_eq_pow_val]
  have hu : IsUnit (bT p ℤ_[p] n) := by
    refine R.line lam (bT p ℤ_[p] n) (fun a ha b hb => ?_) ?_
      (fun h0 => hn (bT_injective coef_padicInt₂ (by rw [h0, map_zero]))) fun g hg => ?_
    · simp only [lam, cy]
      rw [hηm a ha b hb, show (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv from rfl, map_mul, mul_inv,
        mul_pow, mul_mul_mul_comm]
    · have c1 : ContinuousOn (fun g => (((η g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) K.fixingSubgroup :=
        Topology.IsInducing.subtypeVal.continuousOn_iff.2
          ((ContinuousOn.inv₀ (continuous_subtype_val.comp_continuousOn hηc)
            (fun g _ => by
              intro h
              exact (η g).ne_zero (Subtype.ext h))).congr fun g _ => eq_inv_of_mul_eq_one_left (by
              change (((((η g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((η g : ℤ_[p]ˣ) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = 1
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]; rfl))
      have c2 : Continuous fun g : Γ p => ((cy g ^ (e * (m * N)) : ℤ_[p]ˣ) : ℤ_[p]) :=
        Units.continuous_val.comp ((cyclotomicCharacter.continuous p ℚ_[p] (Qp p)).pow _)
      exact (c1.mul c2.continuousOn).congr fun g _ => Units.val_mul _ _
    · rw [PeriodModulesAndTowers.σM_alg, key g hg, map_mul, Algebra.smul_def]
      rfl
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨d, y, hy⟩ := clear (A := ℤ_[p]) (fun _ : Unit => v)
  have e1 : n * y () = tB p ℤ_[p] ^ d := bT_injective coef_padicInt₂ (by
    rw [map_mul, hy, map_pow]; linear_combination (bT p _ (tB p _)) ^ d * hv)
  obtain ⟨s, hs⟩ := dvd_norm δ'
  refine ⟨PeriodRingTensorMap E s * (mx (xO E)).B (y ()), d, ?_⟩
  have h1 := congrArg (PeriodRingTensorMap E) hs
  rw [map_mul, k1, ← am, Bk_tmul_one_eq_mx] at h1
  calc PeriodRingTensorMap E s * (mx (xO E)).B (y ()) * δ = (δ * PeriodRingTensorMap E s) * (mx (xO E)).B (y ()) := by ring
    _ = (mx (xO E)).B n * (mx (xO E)).B (y ()) := by rw [← h1]
    _ = tB p (OE E) ^ d := by rw [← map_mul, e1, map_pow, coeffMap_period_t]

theorem exists_mul_eq_period_pow_smul_one (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {N : ℕ} (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p)))
    (m : ℕ) (ρ : Γ p → GL (Fin N) (Qp p)) (hρ : IsRepL H ρ) (hρE : ∀ g ∈ H, ∀ i j, (ρ g).val i j ∈ E)
    (Y : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (hA : ArtinAllFieldsProofs.CrystallineAdmissibility.ActOnU E H m ρ Y)
    (Z : Matrix (Fin N) (Fin N) (BdRPlusWithCoefficients p (OE E))) (c : ℕ)
    (hZ : Z * Y.map (iota p (OE E)) = iota p (OE E) (tB p (OE E)) ^ c • (1 : Matrix (Fin N) (Fin N) _)) :
    ∃ (Y' : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (c' : ℕ),
      Y * Y' = tB p (OE E) ^ c' • (1 : Matrix (Fin N) (Fin N) _) := by
  obtain ⟨w, d, hw⟩ := det_dvd_t E H hH m ρ hρ hρE Y hA (det_mem_nonZeroDivisors E Y Z c hZ)
  exact ⟨w • Y.adjugate, d, by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hw]⟩

end ArtinAllFieldsProofs.BmaxCoefficientTensor
