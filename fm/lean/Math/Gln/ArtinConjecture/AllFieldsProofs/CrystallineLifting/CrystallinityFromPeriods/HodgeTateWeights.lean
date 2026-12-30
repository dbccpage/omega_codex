import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallinityFromPeriods.Admissibility
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallinityFromPeriods.MatrixAlgebra
set_option autoImplicit false
open PadicHodge PadicHodge.W PadicHodge.G
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineAdmissibility
variable {p : ℕ} [Fact p.Prime]

theorem zpow_fix {K L : Type} [Field K] [Field L] [Algebra K L] (γ : L ≃ₐ[K] L) (z : L) (h : γ z = z)
    (k : ℤ) : (γ ^ k) z = z := by
  have hn : ∀ n : ℕ, (γ ^ n) z = z := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]
  cases k with
  | ofNat n => exact hn n
  | negSucc n =>
    rw [zpow_negSucc, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    exact (hn (n + 1)).symm

theorem idem01 (x : BdRPlus p) (h : x * x = x) : x = 0 ∨ x = 1 := by
  obtain ⟨_, -⟩ := (bdRPlusProperties_holds p).dom
  exact IsIdempotentElem.iff_eq_zero_or_one.1 h

theorem ht_of_lat (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {N : ℕ} (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p)))
    (m : ℕ) (ρ : Γ p → GL (Fin N) (Qp p)) (hρ : IsRepL H ρ) (hρE : ∀ g ∈ H, ∀ i j, (ρ g).val i j ∈ E)
    (Y : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) (hA : ActOnU E H m ρ Y)
    (V : GL (Fin N) (BdRPlusWithCoefficients p (OE E))) (d : Fin N → BdRPlusWithCoefficients p (OE E)) (Xf : Matrix (Fin N) (Fin N) (BdRPlusWithCoefficients p (OE E)))
    (hXf : ∀ g ∈ H, Xf.map (gD (OE E) g) = Xf)
    (hlat : Matrix.diagonal d * Xf * Y.map (iota p (OE E)) = iota p (OE E) (tB p (OE E)) ^ m • V.val)
    (lam : Sg E → Fin N → ℕ) (hd : ∀ τ l, piD τ (d l) = xiBdRPlus p ^ lam τ l) (γ : Γ p) :
    HasHT H ρ γ (Finset.univ.val.map fun l => (lam (((γ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val) l : ℤ)) := by
  classical
  obtain ⟨_, -⟩ := (bdRPlusProperties_holds p).dom
  have hA' := integers_isCoefficientRing E
  have hio : ⇑(io hA') = iota p (OE E) := coe_bmaxToDeRham_eq_iota hA'
  set Yd := Y.map (iota p (OE E)) with hYd
  set t := iota p (OE E) (tB p (OE E)) with htd
  obtain ⟨tB', htass, htσ, htj⟩ := (bdRPlusProperties_holds p).t
  have hjt : jD p (OE E) tB' = t := htj (OE E) hA'
  have hpt : ∀ τ : Sg E, piD τ t = tB' := fun τ => by rw [← hjt, deRhamProj_inclusion]
  have t0 : tB' ≠ 0 := htass.ne_zero_iff.2 xB_ne_zero
  have tnzd : t ∈ nonZeroDivisors (BdRPlusWithCoefficients p (OE E)) := mem_nonZeroDivisors_iff_right.2 fun x hx => deRhamProj_ext fun τ => by
    have := congrArg (piD τ) hx
    rw [map_mul, hpt, map_zero] at this
    rw [map_zero]; exact (mul_eq_zero.1 this).resolve_right t0
  have pu : IsUnit (p : BdRPlusWithCoefficients p (OE E)) := by
    have := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := OE E)).map (io hA'); rwa [map_natCast] at this
  set Z := V⁻¹.val * (Matrix.diagonal d * Xf) with hZd
  have hZY : Z * Yd = t ^ m • (1 : Matrix (Fin N) (Fin N) _) := by
    rw [hZd, Matrix.mul_assoc, hlat, Matrix.mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinv : ∀ g ∈ H, ∃ (r : Matrix (Fin N) (Fin N) (OE E)) (k : ℕ),
      (ρ g).val = ((p : Qp p) ^ k)⁻¹ • r.map (fun x => (x : Qp p)) ∧
      r.map ((coeffAinfToBdRPlus p _).comp (aR p _)) * Z.map (gD (OE E) g) = (p : BdRPlusWithCoefficients p (OE E)) ^ k • Z := by
    intro g hg
    obtain ⟨r, k, hr, e⟩ := hA g hg
    refine ⟨r, k, hr, ?_⟩
    set chD := coeffAinfToBdRPlus p (OE E) (iR p (OE E) (algebraMap ℤ_[p] (Ainf p)
      (cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]))) with hchD
    set RD := r.map ((coeffAinfToBdRPlus p (OE E)).comp (aR p (OE E))) with hRD
    have a1 : ∀ y, io hA' ((mσ _ g).B y) = gD _ g (io hA' y) := fun y => io_naturality hA' hA' _ _ y
    have f2 : (r.map ((rB p (OE E)).comp (aR p (OE E)))).map (io hA') = RD := by
      ext i j; simp [hRD, io_rB_eq_rD]
    have f3 : (Y.map (mσ (OE E) g).B).map (io hA') = Yd.map (gD _ g) := by
      ext i j; simp only [Matrix.map_apply, hYd]; rw [a1, hio]
    have f1 : Y.map (io hA') = Yd := by rw [hio]
    have f4 : io hA' (rB p (OE E) (iR p (OE E) (algebraMap ℤ_[p] (Ainf p)
        (cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p])))) = chD := io_rB_eq_rD hA' _
    have e1 : chD ^ m • (Yd * RD) = (p : BdRPlusWithCoefficients p (OE E)) ^ k • Yd.map (gD _ g) := by
      have := congrArg (·.map (io hA')) e
      simp only [Matrix.map_smul' _ _ _ (map_mul (io hA')), Matrix.map_mul, map_pow, map_natCast, f1, f2, f3,
        f4] at this
      exact this
    have htg : gD _ g t = chD * t := by
      have := congrArg (io hA') (t_σ (A := OE E) g)
      rw [a1, map_mul, f4, hio] at this
      exact this
    have chu : IsUnit chD := ((Units.isUnit _).map (algebraMap ℤ_[p] (Ainf p))).map _ |>.map _
    set Aa := Z.map (gD (OE E) g) with hAa
    have hAY : Aa * Yd.map (gD _ g) = (chD * t) ^ m • (1 : Matrix (Fin N) (Fin N) _) := by
      rw [hAa, ← Matrix.map_mul, hZY, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
        map_pow, htg]
    have h1 : chD ^ m • (Aa * Yd * RD) = chD ^ m • (((p : BdRPlusWithCoefficients p (OE E)) ^ k * t ^ m) • (1 : Matrix (Fin N) (Fin N) _)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_smul, e1, Matrix.mul_smul, hAY, smul_smul, smul_smul, mul_pow]
      congr 1; ring
    have h2 : Aa * Yd * RD = ((p : BdRPlusWithCoefficients p (OE E)) ^ k * t ^ m) • (1 : Matrix (Fin N) (Fin N) _) := by
      obtain ⟨v, hv⟩ := chu.pow m
      have := congrArg (((v⁻¹ : (BdRPlusWithCoefficients p (OE E))ˣ) : BdRPlusWithCoefficients p (OE E)) • ·) h1
      simpa only [smul_smul, ← hv, ← mul_assoc, Units.inv_mul, one_mul, one_smul] using this
    have snzd : (p : BdRPlusWithCoefficients p (OE E)) ^ k * t ^ m ∈ nonZeroDivisors (BdRPlusWithCoefficients p (OE E)) :=
      mul_mem (pu.pow k).mem_nonZeroDivisors (pow_mem tnzd m)
    have h3 : (Yd * RD) * Aa = ((p : BdRPlusWithCoefficients p (OE E)) ^ k * t ^ m) • (1 : Matrix (Fin N) (Fin N) _) :=
      mul_eq_smul_one_comm_of_mem_nonZeroDivisors (Yd * RD) Aa _ snzd (by rw [← Matrix.mul_assoc]; exact h2)
    have h4 : t ^ m • (RD * Aa) = t ^ m • ((p : BdRPlusWithCoefficients p (OE E)) ^ k • Z) := by
      have := congrArg (Z * ·) h3
      simp only [Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc] at this
      rw [hZY] at this
      simp only [Matrix.smul_mul, Matrix.one_mul] at this
      rw [this, smul_smul, mul_comm]
    exact smul_cancel _ (pow_mem tnzd m) _ _ h4
  set δ := Xf.det with hδ
  set P := V⁻¹.val * Matrix.diagonal d with hPd
  have hZa : Z * Xf.adjugate = δ • P := by
    rw [hZd, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, hPd]
  have hδfix : ∀ g ∈ H, gD (OE E) g δ = δ := fun g hg => by
    rw [hδ, RingHom.map_det, RingHom.mapMatrix_apply, hXf g hg]
  have hadj : ∀ g ∈ H, Xf.adjugate.map (gD (OE E) g) = Xf.adjugate := fun g hg => by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hXf g hg]
  have hinvP : ∀ g ∈ H, ∃ (r : Matrix (Fin N) (Fin N) (OE E)) (k : ℕ),
      (ρ g).val = ((p : Qp p) ^ k)⁻¹ • r.map (fun x => (x : Qp p)) ∧
      r.map ((coeffAinfToBdRPlus p _).comp (aR p _)) * (δ • P).map (gD (OE E) g) = (p : BdRPlusWithCoefficients p (OE E)) ^ k • (δ • P) := by
    intro g hg
    obtain ⟨r, k, hr, e⟩ := hinv g hg
    refine ⟨r, k, hr, ?_⟩
    rw [← hZa, Matrix.map_mul, hadj g hg, ← Matrix.mul_assoc, e, Matrix.smul_mul]
  set τ : Sg E := ((γ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val with hτ
  obtain ⟨U, hU, hUf⟩ := open_fix E
  have hcont : Continuous (MulAut.conj γ).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hH' : IsOpen ((H ⊓ U.comap (MulAut.conj γ).toMonoidHom : Subgroup (Γ p)) : Set (Γ p)) :=
    hH.inter (hU.preimage hcont)
  have e1 : ∀ h ∈ H ⊓ U.comap (MulAut.conj γ).toMonoidHom, (h : Qp p →ₐ[ℚ_[p]] Qp p).comp τ = τ :=
    fun h hh => AlgHom.ext fun a => by
      have := hUf _ (show γ * h * γ⁻¹ ∈ U from hh.2) a a.2
      exact γ.eq_symm_apply.2 this
  have e2 : ∀ h ∈ H ⊓ U.comap (MulAut.conj γ).toMonoidHom, ∀ y, piD τ (gD _ h y) = σDp h (piD τ y) :=
    fun h hh y => by conv_lhs => rw [← e1 h hh, deRhamProj_galois]
  have hxδfix : ∀ h ∈ H ⊓ U.comap (MulAut.conj γ).toMonoidHom, σDp h (piD τ δ) = piD τ δ :=
    fun h hh => by rw [← e2 h hh, hδfix h hh.1]
  have hxδ0 : piD τ δ ≠ 0 := by
    intro h0
    have hdet : Z.det * Yd.det = (t ^ m) ^ N := by
      rw [← Matrix.det_mul, hZY, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hZdet : Z.det = V⁻¹.val.det * ((Matrix.diagonal d).det * δ) := by
      rw [hZd, Matrix.det_mul, Matrix.det_mul]
    have := congrArg (piD τ) hdet
    rw [hZdet, map_mul, map_mul, map_mul, h0, mul_zero, mul_zero, zero_mul, map_pow, map_pow, hpt] at this
    exact pow_ne_zero _ (pow_ne_zero _ t0) this.symm
  have hθδ : thD p (piD τ δ) ≠ 0 := by
    intro h0
    have h1 := PadicHodge.Z.t_dvd h0
    have hall : ∀ k : ℕ, PadicHodge.Z.tD p ^ k ∣ piD τ δ := fun k =>
      PadicHodge.Z.tate_dvd hH' 0 k (piD τ δ) (fun g hg => by rw [hxδfix g hg, pow_zero, one_mul, sub_self]; exact dvd_zero _)
        k le_rfl (.inr (by rw [zero_add, pow_one]; exact h1))
    exact hxδ0 (haus_dvd (xiBdRPlus p) fun k => (PadicHodge.Z.associated_tBdRPlus_xi.symm.pow_pow (n := k)).dvd.trans (hall k))
  obtain ⟨u, hu⟩ := htass
  set xδ := piD τ δ with hxδd
  set Vτ := V⁻¹.val.map (piD τ) with hVτ
  set Nm := xδ • (Vτ * Matrix.diagonal fun l => (u : BdRPlus p) ^ lam τ l) with hNm
  have hPτ : (δ • P).map (piD τ) = Nm * Matrix.diagonal fun l => tB' ^ lam τ l := by
    rw [Matrix.map_smul' _ _ _ (map_mul _), hPd, Matrix.map_mul, Matrix.diagonal_map (map_zero _), hNm,
      Matrix.smul_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 3
    funext l
    rw [hd, ← mul_pow, mul_comm (u : BdRPlus p), hu]
  set W := Nm.map (thD p) with hWd
  have hWu : IsUnit W := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hWd, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hNm,
      Matrix.det_smul, Matrix.det_mul, Matrix.det_diagonal, Fintype.card_fin, map_mul, map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ hθδ) (mul_ne_zero ?_ ?_)
    · have : IsUnit Vτ.det := by
        rw [hVτ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact ((Units.isUnit V⁻¹).map Matrix.detMonoidHom).map (piD τ)
      exact (this.map (thD p)).ne_zero
    · exact Finset.prod_ne_zero_iff.2 fun l _ => ((u.isUnit.pow _).map (thD p)).ne_zero
  refine hasHT_of_invariant_columns γ hH hρ.2.1 hU (fun v hv g hg => Matrix.ext fun i j => hUf v hv _ (hρE g hg i j)) hH'
    inf_le_left W hWu _ fun h hh l => ?_
  obtain ⟨r, k, hr, e⟩ := hinvP h hh.1
  have e4 : ((δ • P).map (gD (OE E) h)).map (piD τ) = ((δ • P).map (piD τ)).map (σDp h) := by
    rw [Matrix.map_map, Matrix.map_map]; congr 1; funext y; exact e2 h hh y
  have e3 : (r.map ((coeffAinfToBdRPlus p _).comp (aR p _)) * (δ • P).map (gD (OE E) h)).map (piD τ) =
      ((p : BdRPlusWithCoefficients p (OE E)) ^ k • (δ • P)).map (piD τ) := by rw [e]
  rw [Matrix.map_mul, e4, hPτ, Matrix.map_smul' _ _ _ (map_mul _), hPτ, map_pow, map_natCast, Matrix.map_mul,
    Matrix.diagonal_map (map_zero _)] at e3
  have hRτ : (r.map ((coeffAinfToBdRPlus p (OE E)).comp (aR p (OE E)))).map (piD τ) =
      r.map (fun x => fD p (τ (toE E x))) := by
    ext i j; simp [deRhamProj_coeff]
  rw [hRτ] at e3
  ext i
  have e5 := congrFun (congrFun e3 i) l
  rw [← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.mul_diagonal] at e5
  simp only [map_pow, htσ, ← coe_algClosureToBdRPlus] at e5
  rw [mul_pow, ← mul_assoc, smul_eq_mul, ← mul_assoc] at e5
  have e6 := congrArg (thD p) (mul_right_cancel₀ (pow_ne_zero _ t0) e5)
  simp only [map_mul, map_pow, thetaBdR_algClosureToBdRPlus, Matrix.mul_apply, map_sum, Matrix.map_apply, thetaBdR_galois, map_natCast] at e6
  simp only [twistedSemilinearAction, zpow_natCast, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.col_apply]
  have hent : ∀ x, (ρ h).val.map (fun a => cA (γ⁻¹ a)) i x =
      ((p : ℂ_[p]) ^ k)⁻¹ * ((τ (toE E (r i x)) : Qp p) : ℂ_[p]) := by
    intro x
    rw [hr, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_mul, map_mul, map_inv₀, map_inv₀,
      map_pow, map_pow, map_natCast, map_natCast, PadicComplex.coe_eq]
    rfl
  simp only [hent]
  have hp0 : ((p : ℂ_[p]) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hW : ∀ x, W x l = thD p (Nm x l) := fun x => rfl
  simp only [hW]
  calc eC h ^ lam τ l * ∑ x, ((p : ℂ_[p]) ^ k)⁻¹ * ((τ (toE E (r i x)) : Qp p) : ℂ_[p]) * σC h (thD p (Nm x l))
      = ((p : ℂ_[p]) ^ k)⁻¹ * ((∑ x, ((τ (toE E (r i x)) : Qp p) : ℂ_[p]) * σC h (thD p (Nm x l))) *
          eC h ^ lam τ l) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; congr 1; funext x; ring
    _ = thD p (Nm i l) := by
        rw [show eC h = (((epsL h : Qp p)) : ℂ_[p]) from rfl, e6, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]


open Classical in
theorem embeddingComponent_idempotent (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (hK0 : ∀ z : Qp p, z ^ (p ^ 2 - 1) = 1 → z ∈ E)
    (e₀ e₁ : AinfWithCoefficients p (OE E)) (idem : e₀ * e₀ = e₀) (sum : e₀ + e₁ = 1) (phi : (mφ p (OE E)).R e₀ = e₁)
    (s0 : ∀ (z : OE E) (ζ : Fl p), (z : Qp p) ^ (p ^ 2 - 1) = 1 → ζ ^ (p ^ 2 - 1) = 1 →
      ((PreTilt.untilt ζ : PadicComplexIntegers₃ p) : ℂ_[p]) = ((z : Qp p) : ℂ_[p]) →
      aR p (OE E) z * e₀ = iR p (OE E) (tm ζ) * e₀) (γ : Γ p) :
    piD (((γ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val) (coeffAinfToBdRPlus p _ e₀) =
      if (∀ z : Qp p, z ^ (p ^ 2 - 1) = 1 → γ z = z) then 1 else 0 := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hP2 : 2 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p hp2
  set q := p ^ 2 - 1 with hqd
  have hq1 : 1 < q := by omega
  set τ : Sg E := ((γ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val with hτ
  have hτa : ∀ z : OE E, τ (toE E z) = (γ⁻¹ : Γ p) (z : Qp p) := fun z => rfl
  set π₀ := piD τ (coeffAinfToBdRPlus p (OE E) e₀) with hπ0d
  set π₁ := piD τ (coeffAinfToBdRPlus p (OE E) e₁) with hπ1d
  have h01 : π₀ + π₁ = 1 := by rw [hπ0d, hπ1d, ← map_add, ← map_add, sum, map_one, map_one]
  have hπ0 := idem01 π₀ (by rw [hπ0d, ← map_mul, ← map_mul, idem])
  have s1 : ∀ (z : OE E) (ζ : Fl p), (z : Qp p) ^ q = 1 → ζ ^ q = 1 →
      ((PreTilt.untilt ζ : PadicComplexIntegers₃ p) : ℂ_[p]) = ((z : Qp p) : ℂ_[p]) →
      aR p (OE E) z * e₁ = iR p (OE E) (tm (ζ ^ p)) * e₁ := by
    intro z ζ hz hζ hu
    have := congrArg (mφ p (OE E)).R (s0 z ζ hz hζ hu)
    rw [map_mul, map_mul, Mor.morphism_map_coeff, Mor.morphism_map_ainf, phi] at this
    simpa [mφ, frobenius_teichmuller_ainf] using this
  have comp : ∀ (e : AinfWithCoefficients p (OE E)) (z : OE E) (b : Ainf p), aR p (OE E) z * e = iR p (OE E) b * e →
      fD p (τ (toE E z)) * piD τ (coeffAinfToBdRPlus p (OE E) e) = aD p b * piD τ (coeffAinfToBdRPlus p (OE E) e) := by
    intro e z b h
    have := congrArg (fun x => piD τ (coeffAinfToBdRPlus p (OE E) x)) h
    simp only [map_mul] at this
    rwa [deRhamProj_coeff, ← jD_aD_eq_rD_iR, deRhamProj_inclusion] at this
  have θeq : ∀ (y : Qp p) (ζ : Fl p) (x : ℂ_[p]), fD p y = aD p (tm ζ) →
      ((PreTilt.untilt ζ : PadicComplexIntegers₃ p) : ℂ_[p]) = x → (y : ℂ_[p]) = x := by
    intro y ζ x h hx
    have := congrArg (thD p) h
    rw [thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂] at this
    rw [this, hx]
  have coe_inj : Function.Injective (fun y : Qp p => (y : ℂ_[p])) := by
    intro a b h; simp only [PadicComplex.coe_eq] at h; exact (algebraMap (Qp p) ℂ_[p]).injective h
  have exζ : ∀ z : Qp p, z ^ q = 1 → ∃ ζ : Fl p, ζ ^ q = 1 ∧
      ((PreTilt.untilt ζ : PadicComplexIntegers₃ p) : ℂ_[p]) = (z : ℂ_[p]) := by
    intro z hz
    have hzc : ((z : ℂ_[p])) ^ q = 1 := by rw [PadicComplex.coe_eq, ← map_pow, hz, map_one]
    have hn : ‖(z : ℂ_[p])‖ ≤ 1 := by
      have := congrArg norm hzc
      rw [norm_pow, norm_one] at this
      exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this)
    let zC : PadicComplexIntegers₃ p := ⟨(z : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 hn⟩
    have hzC : zC ^ q = 1 := Subtype.ext (by simp [zC, hzc])
    have hzC2 : zC ^ p ^ 2 = zC := by
      rw [show p ^ 2 = q + 1 by omega, pow_succ, hzC, one_mul]
    obtain ⟨x, hx⟩ := ex_seq (fun n => zC ^ p ^ n) fun n => by
      rw [← pow_mul, pow_succ, mul_assoc, ← pow_two, mul_comm, pow_mul, hzC2]
    refine ⟨x, tilt_ext_untilt_rt fun n => ?_, ?_⟩
    · rw [map_pow, map_pow, hx, map_one, map_one, ← pow_mul, mul_comm, pow_mul, hzC, one_pow]
    · have := hx 0
      rw [tiltRoot_zero, pow_zero, pow_one] at this
      rw [this]
  have hOE : ∀ z : Qp p, z ^ q = 1 → ∃ zO : OE E, (zO : Qp p) = z := by
    intro z hz
    have hn : ‖z‖ ≤ 1 := by
      have := congrArg norm hz
      rw [norm_pow, norm_one] at this
      exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this)
    exact ⟨⟨z, hK0 z hz, hn⟩, rfl⟩
  split_ifs with hγ
  · rcases hπ0 with h0 | h0
    · exfalso
      have hπ1 : π₁ = 1 := by rw [h0, zero_add] at h01; exact h01
      haveI : NeZero (q : Qp p) := ⟨by exact_mod_cast (show q ≠ 0 by omega)⟩
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic q (Qp p)) (by
        rw [Polynomial.degree_cyclotomic]
        exact_mod_cast (Nat.totient_pos.2 (by omega)).ne')
      have hzp : IsPrimitiveRoot z q := Polynomial.isRoot_cyclotomic_iff.1 hz
      have hzq : z ^ q = 1 := hzp.pow_eq_one
      obtain ⟨zO, hzO⟩ := hOE z hzq
      obtain ⟨ζ, hζq, hζu⟩ := exζ z hzq
      have h1 := comp e₁ zO (tm (ζ ^ p)) (s1 zO ζ (by rw [hzO]; exact hzq) hζq (by rw [hzO]; exact hζu))
      rw [← hπ1d, hπ1, mul_one, mul_one] at h1
      have h2 : ((τ (toE E zO) : Qp p) : ℂ_[p]) = ((z ^ p : Qp p) : ℂ_[p]) := by
        refine θeq _ _ _ h1 ?_
        rw [map_pow, Subring.coe_pow, hζu]
        simp [PadicComplex.coe_eq]
      have h3 : τ (toE E zO) = z := by
        rw [hτa, hzO, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]; exact (hγ z hzq).symm
      rw [h3] at h2
      have h4 : z ^ p = z := (coe_inj h2).symm
      have hz0 : z ≠ 0 := hzp.ne_zero (by omega)
      have h5 : z ^ (p - 1) = 1 := by
        have : z ^ (p - 1) * z = 1 * z := by rw [← pow_succ, Nat.sub_add_cancel (by omega), h4, one_mul]
        exact mul_right_cancel₀ hz0 this
      have := Nat.le_of_dvd (by omega) ((hzp.pow_eq_one_iff_dvd _).1 h5)
      omega
    · exact h0
  · rcases hπ0 with h0 | h0
    · exact h0
    · exfalso
      apply hγ
      intro x hx
      obtain ⟨xO, hxO⟩ := hOE x hx
      obtain ⟨ζ, hζq, hζu⟩ := exζ x hx
      have h1 := comp e₀ xO (tm ζ) (s0 xO ζ (by rw [hxO]; exact hx) hζq (by rw [hxO]; exact hζu))
      rw [← hπ0d, h0, mul_one, mul_one] at h1
      have h2 := coe_inj (θeq _ _ _ h1 hζu)
      rw [hτa, hxO, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at h2
      exact h2.symm


end ArtinAllFieldsProofs.CrystallineAdmissibility
