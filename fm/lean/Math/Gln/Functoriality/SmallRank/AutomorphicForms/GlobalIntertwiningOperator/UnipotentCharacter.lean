import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.HeightIntegrability
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
open AdelicThetaCover E6
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

variable (C M) in
def SignElementLift : AdelicMetaplecticGroup C M := liftH C M (ιG S0 (mS (dSign n F)))
variable (C M) in
def WeylElementLiftInv : AdelicMetaplecticGroup C M := (SignElementLift M C)⁻¹ * (longWeylElementLift C M)⁻¹
def γ0 (n : ℕ) (F : Type) [Field F] : Sp n F := (mS (dSign n F))⁻¹ * (mS (Jn n F) * wSp n F)⁻¹
theorem prH_YH_eq_gamma0 : prH C M (WeylElementLiftInv M C) = ιG S0 (γ0 n F) := by
  simp only [WeylElementLiftInv, SignElementLift, longWeylElementLift, γ0, metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_lift, ιG_mul, ιG_inv]
theorem γ0_triv (β a b) (h : γ0 n F * nS β * (γ0 n F)⁻¹ = mS a * nS b) : nS β = 1 := by
  have h1 := low_triv (β := symCongruence (Jn n F)⁻¹.val β) (a := dSign n F * a) (b := b) (a' := (dSign n F)⁻¹) (by
    rw [← siegelLevi_conj_siegelUnipotent, siegelLevi_mul, mul_assoc (mS _) (mS a), ← h, γ0, siegelLevi_inv, siegelLevi_inv]; group)
  rw [← siegelLevi_conj_siegelUnipotent, mul_inv_eq_one, mul_eq_left] at h1
  exact h1
def αA (a : AdelicGL F S0 (Fin n)) : AdelicGL F S0 (Fin n) := (rationalToAdelicGL₃ (dSign n F))⁻¹ * adelicContragredient a * rationalToAdelicGL₃ (dSign n F)
def βA (a : AdelicGL F S0 (Fin n)) : AdelicGL F S0 (Fin n) := adelicContragredient (rationalToAdelicGL₃ (dSign n F) * a * (rationalToAdelicGL₃ (dSign n F))⁻¹)
theorem αA_mul (a b : AdelicGL F S0 (Fin n)) : αA (a * b) = αA a * αA b := by simp [αA, adelicContragredient_mul, mul_assoc]
theorem αβ (a : AdelicGL F S0 (Fin n)) : αA (βA a) = a := by simp [αA, βA, adelicContragredient_involutive, mul_assoc]
theorem βα (a : AdelicGL F S0 (Fin n)) : βA (αA a) = a := by simp [αA, βA, adelicContragredient_involutive, mul_assoc]
theorem rationalGL_diagonalSign : (rationalToAdelicGL₃ (dSign n F) : AdelicGL F S0 (Fin n)) = (dSign n _, dSign n _) := by simp [rationalToAdelicGL₃, map_dSign]
theorem αA_eq (a : AdelicGL F S0 (Fin n)) : αA a = (dSign n _ * starGL a.1 * (dSign n _)⁻¹,
    dSign n _ * starGL a.2 * (dSign n _)⁻¹) := by
  simp [αA, rationalGL_diagonalSign, adelicContragredient, dSign_inv]
theorem αA_N (a) (h : a ∈ LeviUnipotentRadical F S0 n) : αA a ∈ LeviUnipotentRadical F S0 n := by
  rw [αA_eq]; exact leviUnipotentRadical_mem_iff.2 ⟨(leviUnipotentRadical_mem_iff.1 h).1.star.conj_diagonalGL _, (leviUnipotentRadical_mem_iff.1 h).2.star.conj_diagonalGL _⟩
theorem βA_N (a) (h : a ∈ LeviUnipotentRadical F S0 n) : βA a ∈ LeviUnipotentRadical F S0 n := by
  rw [βA, rationalGL_diagonalSign]; exact leviUnipotentRadical_mem_iff.2 ⟨((leviUnipotentRadical_mem_iff.1 h).1.conj_diagonalGL _).star, ((leviUnipotentRadical_mem_iff.1 h).2.conj_diagonalGL _).star⟩
theorem ψL_α (a) (h : a ∈ LeviUnipotentRadical F S0 n) : ψL ψ (αA a) = ψL ψ a := by
  have : NeZero 1 := inferInstance
  simp only [αA_eq, ψL, superdiagonalSum_signDiagonal_conj, superdiagonalSum_starGL (leviUnipotentRadical_mem_iff.1 h).1, superdiagonalSum_starGL (leviUnipotentRadical_mem_iff.1 h).2, neg_neg]
def αN : LeviUnipotentRadical F S0 n ≃ₜ* LeviUnipotentRadical F S0 n where
  toFun a := ⟨αA a.1, αA_N _ a.2⟩
  invFun a := ⟨βA a.1, βA_N _ a.2⟩
  left_inv a := Subtype.ext (βα _)
  right_inv a := Subtype.ext (αβ _)
  map_mul' a b := Subtype.ext (αA_mul _ _)
  continuous_toFun := ((continuous_const.mul (continuous_adelicContragredient.comp continuous_subtype_val)).mul
    continuous_const).subtype_mk _
  continuous_invFun := (continuous_adelicContragredient.comp ((continuous_const.mul continuous_subtype_val).mul
    continuous_const)).subtype_mk _
theorem int_α {J : LeviUnipotentRadical F S0 n → ℂ} (hJ : ∀ γ : LeviUnipotentRadical F S0 n, γ.1 ∈ ΓL F S0 (Fin n) → ∀ u, J (γ * u) = J u) :
    ∫ a in l.E, J (αN a) ∂l.ν = ∫ a in l.E, J a ∂l.ν := by
  have h := l.q.iso (Γ' := ΓL F S0 (Fin n)) αN fun u => by
    constructor
    · intro h
      obtain ⟨γ, e⟩ := mem_ΓL.1 h
      exact mem_ΓL.2 ⟨(dSign n F)⁻¹ * starGL γ * dSign n F, by
        rw [rationalGL_mul, rationalGL_mul, rationalGL_inv, ← adelicContragredient_rational, e]; rfl⟩
    · intro h
      obtain ⟨γ, e⟩ := mem_ΓL.1 h
      exact mem_ΓL.2 ⟨starGL (dSign n F * γ * (dSign n F)⁻¹), by
        rw [← adelicContragredient_rational, rationalGL_mul, rationalGL_mul, rationalGL_inv, e]; exact βα _⟩
  rw [l.q.integral_eq h hJ]
  exact (integral_transport αN.toHomeomorph J).symm
theorem Y_conj (a : AdelicGL F S0 (Fin n)) : prH C M (WeylElementLiftInv M C) * mA a = mA (αA a) * prH C M (WeylElementLiftInv M C) := by
  have h : ιG S0 (mS (Jn n F) * wSp n F) * mA (adelicContragredient a) = mA a * ιG S0 (mS (Jn n F) * wSp n F) := by
    have k : ∀ {A : Type} [CommRing A] (f : F →+* A) (b : GL (Fin n) A), spMap f (mS (Jn n F) * wSp n F) *
      mS (starGL b) = mS b * spMap f (mS (Jn n F) * wSp n F) := fun f b => by
        rw [spMap_mul, spMap_siegelLevi, map_antidiagonalMatrix, spMap_wSp, w0_conj]; simp
    refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_)) (k _ _)
    · exact (congrArg (fun b => _ * mS b) (map_starGL _ _)).trans (k _ _)
    · exact (congrArg (fun b => _ * mS b) (map_starGL _ _)).trans (k _ _)
  rw [prH_YH_eq_gamma0, γ0, ιG_mul, ιG_inv, ιG_inv, αA, adelicSiegelLevi_mul, adelicSiegelLevi_mul, adelicSiegelLevi_inv, mA_ratGL_eq_siegelLevi, eq_mul_inv_of_mul_eq h.symm]
  group
theorem flatSection_genuine {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) (s) (z e x) (hz : IsKernelSign C M z e) :
    fl C M s f (z * x) = e * fl C M s f x := by
  simp only [fl, metaplecticProjection_mul, hz.1, one_mul, h.1 z e x hz]; ring
theorem norm_flatSection (s : ℂ) (f : AdelicMetaplecticGroup C M → ℂ) (x) : ‖fl C M s f x‖ = AdelicIwasawaHeight (prH C M x) ^ s.re * ‖f x‖ := by
  rw [fl, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (adelicHeight_pos _)]
theorem adelicIwasawaHeight_leviUnipotent_mul {a} (h : a ∈ LeviUnipotentRadical F S0 n) (g : GA F S0 n) : AdelicIwasawaHeight (mA a * g) = AdelicIwasawaHeight g := by
  simpa [abDet_N h] using adelicHeight_siegelParabolic_mul a (one_mem _) g
theorem continuous_adelicIwasawaHeight_cpow (s : ℂ) : Continuous fun g : GA F S0 n => (AdelicIwasawaHeight g : ℂ) ^ s :=
  Continuous.cpow (Complex.continuous_ofReal.comp continuous_adelicHeight) continuous_const
    fun _ => Complex.ofReal_mem_slitPlane.2 (adelicHeight_pos _)
theorem ψL_rat [NeZero n] {γ a : LeviUnipotentRadical F S0 n} (hγ : γ.1 ∈ ΓL F S0 (Fin n)) : ψL ψ (γ.1 * a.1) = ψL ψ a.1 := by
  obtain ⟨δ, hδ⟩ := mem_ΓL.1 hγ
  have hu := leviUnipotentRadical_mem_iff.1 γ.2
  rw [E2.ψL_eq, E2.ψL_eq, Prod.fst_mul, Prod.snd_mul, superdiagonalSum_mul hu.1 (leviUnipotentRadical_mem_iff.1 a.2).1,
    superdiagonalSum_mul hu.2 (leviUnipotentRadical_mem_iff.1 a.2).2, ψ.semilocalChar_add, ψ.finiteAdelicChar_add, mul_mul_mul_comm, ← hδ]
  have := ψ.semilocalChar_mul_finiteAdelicChar_eq_one (supA δ.val)
  rw [← superdiagonalSum_map₂, ← superdiagonalSum_map₂] at this
  exact (congrArg (· * _) this).trans (one_mul _)
theorem ψL_inv_cont [NeZero n] : Continuous fun a : LeviUnipotentRadical F S0 n => (ψL ψ a.1)⁻¹ :=
  ((E2.ψL_cont ψ).comp continuous_subtype_val).inv₀ fun a => by
    rw [← norm_ne_zero_iff]; simp [E2.ψL_norm]
end SymplecticTransfer.GlobalIntertwining
