import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.KirillovInjectivity
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.LocalField
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace TotallyRealModularity.CasselmanNewVector₂
def HasUnitConductor {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} (ψ : AddChar (AdelicSymplecticBasics.Fv F v) Circle) : Prop :=
  (∀ x : AdelicSymplecticBasics.Fv F v, Valued.v x ≤ 1 → ψ x = 1) ∧
  ∀ t : AdelicSymplecticBasics.Fv F v, Valued.v t = WithZero.exp (1 : ℤ) → ∃ b : AdelicSymplecticBasics.Fv F v, Valued.v b ≤ 1 ∧ ψ (t * b) ≠ 1
def LocalNewVector : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) (ρ : Rp (GLv (Fin 2) v))
  (ψ : AddChar (AdelicSymplecticBasics.Fv F v) Circle) (Λ : ρ.Y →ₗ[ℂ] ℂ) (a : ℕ), LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ → HasUnitConductor ψ →
  (∀ z : (AdelicSymplecticBasics.Fv F v)ˣ, ρ.π (GT.diag z z) = 1) → 2 ≤ a →
  (∀ τ : Rp (GLv (Fin 1) v), τ.Good → ∃ P Pd ε, AutomorphicRepresentationsGL.LEpsilonFactorsOfLt ρ τ ψ P Pd ε) →
  (∀ τ : Rp (GLv (Fin 1) v), τ.Good → τ.Sph → ∃ (c : ℂ) (ε : ℂ → ℂ), c ≠ 0 ∧ AutomorphicRepresentationsGL.LEpsilonFactorsOfLt ρ τ ψ 1 1 ε ∧
    ∀ s, ε s = c * LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs v s ^ a) →
  ∃ y : ρ.Y, y ≠ 0 ∧ EllipticConductor.FixY (fun g => ρ.π g) a y ∧ EllipticConductor.IsUOperatorEigenvectorOf (fun g => ρ.π g) 0 y
def NewVectorOfLocalNewVector : Prop := AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → EllipticConductor.EpsilonExponentProperties → EllipticConductor.EpsilonExponentArtinConductor → EllipticConductor.RamificationGroupProperties → LocalNewVector → EllipticConductor.CasselmanNewVectorExists
end TotallyRealModularity.CasselmanNewVector₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.CasselmanNewVector₂.KirillovModel
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

def lowerUnipotent (c : Fv F v) : GL (Fin 2) (Fv F v) :=
  ⟨!![1, 0; c, 1], !![1, 0; -c, 1], by simp [one_fin_two], by simp [one_fin_two]⟩

theorem J2_val : (Jn 2 (Fv F v)).val = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jn_val, Fin.rev]

def glOne (x : (Fv F v)ˣ) : GG 1 v := dg fun _ => x

theorem det_e1 (x : (Fv F v)ˣ) : GeneralLinearGroup.det (glOne x) = x := Units.ext (by
  simp [glOne, diagonalGL_val, det_diagonal])

theorem emb_eq (t : GG 1 v) : emb (Nat.le_succ 1) t = GT.diag (GeneralLinearGroup.det t) 1 := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [emb_val, upperLeftEmbedMatrix_apply, GT.diag, det_fin_one])

theorem sup_n (x : Fv F v) : supA (GT.n x).val = x := by
  simp [supA, Fin.sum_univ_two, GT.n]

theorem uniT_n (x : Fv F v) : UniT (GT.n x) := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp_all [GT.n]

theorem diag_n (x : (Fv F v)ˣ) (c : Fv F v) : GT.diag x 1 * GT.n c = GT.n (x * c) * GT.diag x 1 :=
  Units.ext (by simp [GT.diag, GT.n, Matrix.mul_fin_two])

theorem diag_mul (x a : (Fv F v)ˣ) : GT.diag x 1 * GT.diag a 1 = GT.diag (x * a) 1 :=
  Units.ext (by simp [GT.diag, Matrix.mul_fin_two])

theorem diag_split (a d : (Fv F v)ˣ) : GT.diag a d = GT.diag d d * GT.diag (a * d⁻¹) 1 :=
  Units.ext (by simp [GT.diag]; field_simp)

theorem J_n_J (c : Fv F v) : Jn 2 (Fv F v) * GT.n c * Jn 2 (Fv F v) = lowerUnipotent c :=
  Units.ext (by simp [Units.val_mul, J2_val, GT.n, lowerUnipotent, Matrix.mul_fin_two])

theorem diag_J (x : (Fv F v)ˣ) : GT.diag x 1 * Jn 2 (Fv F v) = Jn 2 (Fv F v) * GT.diag x x * GT.diag x⁻¹ 1 :=
  Units.ext (by simp [Units.val_mul, J2_val, GT.diag, Matrix.mul_fin_two])

theorem Jn_mul_invT_diag (x : (Fv F v)ˣ) :
    Jn 2 (Fv F v) * invTranspose (GT.diag x 1) = GT.diag x⁻¹ x⁻¹ * (GT.diag x 1 * Jn 2 (Fv F v)) :=
  Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Units.val_mul, J2_val, GT.diag, invTranspose, Matrix.mul_apply, Fin.sum_univ_two])

theorem eq_lowerUnipotent_mul_diag_mul_n (g : GL (Fin 2) (Fv F v)) (h : g.val 0 0 ≠ 0) :
    g = lowerUnipotent (g.val 1 0 / g.val 0 0) * GT.diag (Units.mk0 _ h)
      (Units.mk0 (g.val.det / g.val 0 0) (div_ne_zero g.det_ne_zero h)) * GT.n (g.val 0 1 / g.val 0 0) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, lowerUnipotent, GT.diag, GT.n, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two] <;> field_simp; ring

section kir
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin 2) (Fv F v)) V}
  {Λ : V →ₗ[ℂ] ℂ} {ψ : AddChar (Fv F v) Circle}

def kirillovFunction (π : Representation ℂ (GL (Fin 2) (Fv F v)) V) (Λ : V →ₗ[ℂ] ℂ) (y : V) (x : (Fv F v)ˣ) : ℂ :=
  Λ (π (GT.diag x 1) y)

theorem kf_wf (y : V) (t : GG 1 v) :
    Wf π Λ y (emb (Nat.le_succ 1) t) = kirillovFunction π Λ y (GeneralLinearGroup.det t) := by
  rw [Wf, emb_eq]; rfl

theorem eq_zero_of_kirillovFunction_eq_zero (S : WhittakerFunctionalData π ψ Λ) {y : V} (h : ∀ x, kirillovFunction π Λ y x = 0) : y = 0 :=
  BaseChangeAndInduction.S1.kirillov_injective₂ (m := 1) one_pos S fun g => by rw [kf_wf]; exact h _

theorem pi_mul' (a b : GL (Fin 2) (Fv F v)) (y : V) : π (a * b) y = π a (π b y) := by
  rw [map_mul]; rfl

theorem kf_n (S : IsWhittakerFunctionalGL π ψ Λ) (c : Fv F v) (y : V) (x) : kirillovFunction π Λ (π (GT.n c) y) x = ψ (x * c) * kirillovFunction π Λ y x := by
  rw [kirillovFunction, ← pi_mul', diag_n, pi_mul', S _ (uniT_n _), sup_n]; rfl

theorem kf_d (a : (Fv F v)ˣ) (y : V) (x) : kirillovFunction π Λ (π (GT.diag a 1) y) x = kirillovFunction π Λ y (x * a) := by
  rw [kirillovFunction, ← pi_mul', diag_mul]; rfl

theorem kf_sub (y y' : V) (x) : kirillovFunction π Λ (y - y') x = kirillovFunction π Λ y x - kirillovFunction π Λ y' x := by simp [kirillovFunction]

theorem kf_sum {ι : Type} (s : Finset ι) (y : ι → V) (x) : kirillovFunction π Λ (∑ i ∈ s, y i) x = ∑ i ∈ s, kirillovFunction π Λ (y i) x := by
  simp [kirillovFunction]

theorem cenRed (hz : ∀ z, π (GT.diag z z) = 1) (a d : (Fv F v)ˣ) (y : V) :
    π (GT.diag a d) y = π (GT.diag (a * d⁻¹) 1) y := by
  rw [diag_split, pi_mul', hz]; rfl

theorem fix_n (S : WhittakerFunctionalData π ψ Λ) {y : V} {c : Fv F v} (h : ∀ x, kirillovFunction π Λ y x ≠ 0 → ψ (x * c) = 1) :
    π (GT.n c) y = y := by
  refine sub_eq_zero.1 (eq_zero_of_kirillovFunction_eq_zero S fun x => ?_)
  rw [kf_sub, kf_n S.w]
  by_cases e : kirillovFunction π Λ y x = 0
  · simp [e]
  · rw [h x e]; simp
end kir

theorem psi_int {ψ : AddChar (Fv F v) Circle} (hψ : HasUnitConductor ψ) {x : Fv F v} (h : ‖x‖ ≤ 1) : ψ x = 1 :=
  hψ.1 x ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 ((mem_int_iff x).2 h))

theorem val_q {t : Fv F v} (h : ‖t‖ = qv v) : Valued.v t = WithZero.exp (1 : ℤ) := by
  have t0 : t ≠ 0 := fun z => by rw [z, norm_zero] at h; exact (residueCard_pos₃ v).ne h
  have e := ((GT.locF F v).2.1 (Units.mk0 t t0)⁻¹).1.2 (by rw [Units.val_inv_eq_inv_val, norm_inv]; simp [h])
  rw [((GT.locF F v).2.1 _).2] at e
  rw [Units.val_inv_eq_inv_val, map_inv₀] at e
  rw [show (1 : ℤ) = -(-1) by rfl, WithZero.exp_neg, ← e]; simp

theorem exists_addChar_mul_ne_one {ψ : AddChar (Fv F v) Circle} (hψ : HasUnitConductor ψ) {t : Fv F v} (h : ‖t‖ = qv v) :
    ∃ b : Fv F v, ‖b‖ ≤ 1 ∧ ψ (t * b) ≠ 1 := by
  obtain ⟨b, hb, e⟩ := hψ.2 t (val_q h)
  exact ⟨b, (mem_int_iff b).1 ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hb), e⟩

end TotallyRealModularity.CasselmanNewVector₂.KirillovModel
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.CasselmanNewVector₂.ZetaIntegralTrivialCharacter
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.MirabolicRankinSelberg SymplecticTransfer.E2 TotallyRealModularity.CasselmanNewVector₂.KirillovModel
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ψ : AddChar (Fv F v) Circle}

abbrev trivialRepGL1 (v : Pl F) : Rp (GLv (Fin 1) v) := ⟨ℂ, 1⟩

theorem trivialRepGL1_apply (g : GLv (Fin 1) v) (z : ℂ) : (trivialRepGL1 v).π g z = z := rfl

theorem trivialRepGL1_good : (trivialRepGL1 v).Good :=
  ⟨fun z => by
      rw [show {h | (trivialRepGL1 v).π h z = z} = Set.univ from Set.eq_univ_of_forall fun h => trivialRepGL1_apply h z]; exact isOpen_univ,
    ⟨inferInstance, fun W _ => Ideal.eq_bot_or_top W⟩⟩

theorem trivialRepGL1_spherical : (trivialRepGL1 v).Sph := ⟨(1 : ℂ), one_ne_zero, fun k _ => rfl⟩

theorem WS_tau0_inv_id (hc : Continuous ψ) (h1 : ψ ≠ 1) : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData (trivialRepGL1 v).π ψ⁻¹ LinearMap.id :=
  ⟨cont_inv hc, inv_ne_one.2 h1, trivialRepGL1_good.1, trivialRepGL1_good.2, fun u hu y => by
    simp [trivialRepGL1_apply, supA, CovBy], fun e => one_ne_zero (LinearMap.congr_fun e (1 : ℂ))⟩

section zeta
variable {ρ : Rp (GLv (Fin 2) v)} {Λ : ρ.Y →ₗ[ℂ] ℂ}

def kirillovZetaIntegral (ρ : Rp (GLv (Fin 2) v)) (Λ : ρ.Y →ₗ[ℂ] ℂ) (y : ρ.Y) : ℂ → ℂ :=
  QuotientZetaIntegral (1 / 2) (f0 ρ.π Λ (trivialRepGL1 v).π LinearMap.id (Nat.le_succ 1) (y, 1))

theorem f0_app (y : ρ.Y) (g : GG 1 v) :
    f0 ρ.π Λ (trivialRepGL1 v).π LinearMap.id (Nat.le_succ 1) (y, 1) g = Λ (ρ.π (emb (Nat.le_succ 1) g) y) := by
  simp [f0, Wf, trivialRepGL1_apply]

theorem cv0 (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) (y : ρ.Y) : Cv (f0 ρ.π Λ (trivialRepGL1 v).π LinearMap.id (Nat.le_succ 1) (y, 1)) :=
  convergent_f0 S (WS_tau0_inv_id S.c S.c1) (Nat.lt_succ_self 1) (y, 1)

theorem normDetPow_one (s : ℂ) : nd s (1 : GG 1 v) = 1 := by simp [SymplecticTransfer.E2.nd]

theorem kirillovZetaIntegral_translate_add (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) (y w : ρ.Y) {k : GG 1 v} (hk : k ∈ IntegralGLSubgroup v (Fin 1)) :
    ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ (ρ.π (emb (Nat.le_succ 1) k) y + w) s = kirillovZetaIntegral ρ Λ w s + kirillovZetaIntegral ρ Λ y s := by
  filter_upwards [Zt_linear_quasi_invariant (cv0 S (ρ.π (emb (Nat.le_succ 1) k) y + w)) (cv0 S w) (cv0 S y) 1 1 (1 / 2) k
    fun g => by simp [f0, Wf, map_mul, Module.End.mul_apply]; ring] with s e
  rw [kirillovZetaIntegral, kirillovZetaIntegral, kirillovZetaIntegral, e, SymplecticTransfer.E2.normDetPow_of_mem_integralGL _ hk]; ring

theorem kirillovZetaIntegral_zero (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) : ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ 0 s = 0 := by
  filter_upwards [Zt_linear_quasi_invariant (cv0 S 0) (cv0 S 0) (cv0 S 0) 0 0 (1 / 2) 1 fun g => by simp [f0, Wf]] with s e
  rw [kirillovZetaIntegral, e]; ring

theorem kirillovZetaIntegral_smul (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) (c : ℂ) (y : ρ.Y) : ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ (c • y) s = c * kirillovZetaIntegral ρ Λ y s := by
  filter_upwards [Zt_linear_quasi_invariant (cv0 S (c • y)) (cv0 S y) (cv0 S y) c 0 (1 / 2) 1 fun g => by simp [f0, Wf]] with s e
  rw [kirillovZetaIntegral, kirillovZetaIntegral, e]; ring

def zetaIntegralSpan (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {Ψ | ∃ y, ∀ᶠ s in lR, Ψ s = kirillovZetaIntegral ρ Λ y s}
  add_mem' := by
    rintro Ψ Φ ⟨y, hy⟩ ⟨w, hw⟩
    refine ⟨ρ.π (emb (Nat.le_succ 1) 1) y + w, ?_⟩
    filter_upwards [hy, hw, kirillovZetaIntegral_translate_add S y w (one_mem _)] with s a b c
    rw [Pi.add_apply, a, b, c, add_comm]
  zero_mem' := ⟨0, (kirillovZetaIntegral_zero S).mono fun s e => e.symm⟩
  smul_mem' := by
    rintro c Ψ ⟨y, hy⟩
    refine ⟨c • y, ?_⟩
    filter_upwards [hy, kirillovZetaIntegral_smul S c y] with s a b
    rw [Pi.smul_apply, a, b, smul_eq_mul]

theorem exists_zetaIntegral_eventually_eq_one (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) {Pd ε} (L : AutomorphicRepresentationsGL.LEpsilonFactorsOfLt ρ (trivialRepGL1 v) ψ 1 Pd ε) :
    ∃ y, ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ y s = 1 := by
  obtain ⟨Ψ, hΨ, q⟩ := L.1.2.2
  have S' := WS_tau0_inv_id (v := v) S.c S.c1
  have sub : Submodule.span ℂ {Ψ | ∃ W ∈ AutomorphicRepresentationsGL.Wh ρ ψ, ∃ W' ∈ AutomorphicRepresentationsGL.Wh (trivialRepGL1 v) ψ⁻¹, Ψ = AutomorphicRepresentationsGL.PsiJ ψ 0 W W'} ≤ zetaIntegralSpan S :=
      Submodule.span_le.2 fun Ψ' h => by
    obtain ⟨W, hW, W', hW', rfl⟩ := h
    obtain ⟨y, rfl⟩ := S.wh.1 hW
    obtain ⟨z, rfl⟩ := S'.wh.1 hW'
    refine ⟨z • y, .of_forall fun s => ?_⟩
    rw [LocalHarmonicAnalysis.Ja.psi_half, kirillovZetaIntegral]
    congr 1; funext g
    simp [f0, Wf, trivialRepGL1_apply, mul_comm]
  obtain ⟨y, hy⟩ := sub hΨ
  obtain ⟨x, hx⟩ := q.2
  refine ⟨y, ?_⟩
  filter_upwards [hy, ev_lR.2 ⟨x, hx⟩] with s a b
  rw [← a]; simpa using b.symm

def unitTorusStabilizer (ρ : Rp (GLv (Fin 2) v)) (y : ρ.Y) : Subgroup (IntegralGLSubgroup v (Fin 1)) where
  carrier := {k | ρ.π (emb (Nat.le_succ 1) k.1) y = y}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, map_mul, Module.End.mul_apply] at *
    rw [hb, ha]
  one_mem' := by simp
  inv_mem' {a} ha := by
    show ρ.π (emb _ (a⁻¹ : IntegralGLSubgroup v (Fin 1)).1) y = y
    have ha' : ρ.π (emb (Nat.le_succ 1) a.1) y = y := ha
    calc _ = ρ.π (emb _ (a⁻¹ : IntegralGLSubgroup v (Fin 1)).1) (ρ.π (emb (Nat.le_succ 1) a.1) y) := by rw [ha']
      _ = y := by rw [← Module.End.mul_apply, ← map_mul, ← map_mul]; simp

theorem isOpen_unitTorusStabilizer (hs : Smooth ρ.π) (y : ρ.Y) : IsOpen (unitTorusStabilizer ρ y : Set (IntegralGLSubgroup v (Fin 1))) :=
  (hs y).preimage ((emb_cont (Nat.le_succ 1)).comp continuous_subtype_val)

def unitTorusAverage (ρ : Rp (GLv (Fin 2) v)) (y : ρ.Y) : ρ.Y :=
  ∑ᶠ q : IntegralGLSubgroup v (Fin 1) ⧸ unitTorusStabilizer ρ y, ρ.π (emb (Nat.le_succ 1) (q.out : IntegralGLSubgroup v (Fin 1)).1) y

theorem avg_inv (hs : Smooth ρ.π) (y : ρ.Y) {k : GG 1 v} (hk : k ∈ IntegralGLSubgroup v (Fin 1)) :
    ρ.π (emb (Nat.le_succ 1) k) (unitTorusAverage ρ y) = unitTorusAverage ρ y := by
  have := Subgroup.quotient_finite_of_isOpen _ (isOpen_unitTorusStabilizer hs y)
  let κ : IntegralGLSubgroup v (Fin 1) := ⟨k, hk⟩
  rw [unitTorusAverage, map_finsum (ρ.π (emb (Nat.le_succ 1) k)) (Set.toFinite _)]
  conv_rhs => rw [← finsum_comp_equiv (MulAction.toPerm κ)]
  refine finsum_congr fun q => ?_
  show ρ.π (emb _ k) (ρ.π (emb _ q.out.1) y) = ρ.π (emb _ (κ • q).out.1) y
  have e : (QuotientGroup.mk (κ * q.out) : IntegralGLSubgroup v (Fin 1) ⧸ unitTorusStabilizer ρ y) = QuotientGroup.mk (κ • q).out := by
    rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
  have h : ρ.π (emb (Nat.le_succ 1) ((κ * q.out)⁻¹ * (κ • q).out).1) y = y := QuotientGroup.eq.1 e
  calc ρ.π (emb _ k) (ρ.π (emb _ q.out.1) y) = ρ.π (emb (Nat.le_succ 1) (κ * q.out).1) y := by
        rw [Subgroup.coe_mul, map_mul, map_mul, Module.End.mul_apply]
    _ = ρ.π (emb (Nat.le_succ 1) (κ * q.out).1) (ρ.π (emb (Nat.le_succ 1) ((κ * q.out)⁻¹ * (κ • q).out).1) y) := by
        rw [h]
    _ = _ := by rw [← Module.End.mul_apply, ← map_mul, ← map_mul, ← Subgroup.coe_mul, mul_inv_cancel_left]

theorem kirillovZetaIntegral_unitTorusAverage (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) (y : ρ.Y) :
    ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ (unitTorusAverage ρ y) s = Nat.card (IntegralGLSubgroup v (Fin 1) ⧸ unitTorusStabilizer ρ y) * kirillovZetaIntegral ρ Λ y s := by
  classical
  have := Subgroup.quotient_finite_of_isOpen _ (isOpen_unitTorusStabilizer S.s y)
  let _ := Fintype.ofFinite (IntegralGLSubgroup v (Fin 1) ⧸ unitTorusStabilizer ρ y)
  have key : ∀ t : Finset (IntegralGLSubgroup v (Fin 1) ⧸ unitTorusStabilizer ρ y), ∀ᶠ s in lR,
      kirillovZetaIntegral ρ Λ (∑ q ∈ t, ρ.π (emb (Nat.le_succ 1) (q.out : IntegralGLSubgroup v (Fin 1)).1) y) s = t.card * kirillovZetaIntegral ρ Λ y s := by
    intro t
    induction t using Finset.induction_on with
    | empty => filter_upwards [kirillovZetaIntegral_zero S] with s e; simpa using e
    | insert a t ha ih =>
      filter_upwards [ih, kirillovZetaIntegral_translate_add S y (∑ q ∈ t, ρ.π (emb (Nat.le_succ 1) (q.out : IntegralGLSubgroup v (Fin 1)).1) y) a.out.2]
        with s q1 q2
      rw [Finset.sum_insert ha, q2, q1, Finset.card_insert_of_notMem ha]; push_cast; ring
  rw [unitTorusAverage, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact key _

theorem exists_y0 (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) {Pd ε} (L : AutomorphicRepresentationsGL.LEpsilonFactorsOfLt ρ (trivialRepGL1 v) ψ 1 Pd ε) :
    ∃ y₀ : ρ.Y, (∀ k ∈ IntegralGLSubgroup v (Fin 1), ρ.π (emb (Nat.le_succ 1) k) y₀ = y₀) ∧
      ∃ C : ℂ, C ≠ 0 ∧ ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ y₀ s = C := by
  obtain ⟨y, hy⟩ := exists_zetaIntegral_eventually_eq_one S L
  have := Subgroup.quotient_finite_of_isOpen _ (isOpen_unitTorusStabilizer S.s y)
  refine ⟨unitTorusAverage ρ y, fun k hk => avg_inv S.s y hk, Nat.card (IntegralGLSubgroup v (Fin 1) ⧸ unitTorusStabilizer ρ y),
    Nat.cast_ne_zero.2 Nat.card_pos.ne', ?_⟩
  filter_upwards [kirillovZetaIntegral_unitTorusAverage S y, hy] with s a b
  rw [a, b, mul_one]
end zeta
end TotallyRealModularity.CasselmanNewVector₂.ZetaIntegralTrivialCharacter
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.CasselmanNewVector₂.KirillovDualSupport
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.MirabolicRankinSelberg SymplecticTransfer.E2 TotallyRealModularity.CasselmanNewVector₂.KirillovModel TotallyRealModularity.CasselmanNewVector₂.ZetaIntegralTrivialCharacter
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ψ : AddChar (Fv F v) Circle}

theorem e1_mem {u : (Fv F v)ˣ} (hu : ‖(u : Fv F v)‖ = 1) : glOne u ∈ IntegralGLSubgroup v (Fin 1) :=
  mem_integralGL_iff_norm_det.2 ⟨fun i j => by fin_cases i; fin_cases j; simp [glOne, diagonalGL_val, hu], by simp [glOne, diagonalGL_val, det_diagonal, hu]⟩

theorem tμ_e1 (N : ℤ) : tμ 1 v (fun _ => N) = glOne (unif v ^ N) := rfl

theorem δ_ne (N : ℤ) : (((δnh v (fun _ : Fin 1 => N) ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
  have : 0 < δnh v (fun _ : Fin 1 => N) := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (residueCard_pos₃ v) _
  exact Complex.ofReal_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 this.ne'))

theorem cN_eq_value_at_uniformizer_pow {f : GG 1 v → ℂ} (h : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin 1), f (g * k) = f g) (N : ℤ) :
    LocalHarmonicAnalysis.WhittakerTypeLFactors.cN f N = ((δnh v (fun _ : Fin 1 => N) ^ 2)⁻¹ : ℝ) * f (tμ 1 v fun _ => N) := by
  rw [LocalHarmonicAnalysis.WhittakerTypeLFactors.cN, tsum_eq_single (⟨fun _ => N, by simp⟩ : (fun μ : Fin 1 → ℤ => ∑ i, μ i) ⁻¹' {N})]
  · have : LocallyCompactSpace (IntegralGLSubgroup v (Fin 1)) := locallyCompactSpace_closed_subgroup integralGLSubgroup_compact.isClosed
    have : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v (Fin 1)) Set.univ) := haarN_univ_prob
    rw [LocalHarmonicAnalysis.WhittakerTypeLFactors.aμ]
    congr 1
    rw [show (fun κ : IntegralGLSubgroup v (Fin 1) => f (tμ 1 v (fun _ => N) * κ.1)) = fun _ => f (tμ 1 v fun _ => N) from
      funext fun κ => h _ _ κ.2]
    simp
  · intro b hb
    exfalso; apply hb
    refine Subtype.ext (funext fun i => ?_)
    have := b.2
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.sum_univ_one] at this
    rw [Subsingleton.elim i 0]; exact this

section supp
variable {ρ : Rp (GLv (Fin 2) v)} {Λ : ρ.Y →ₗ[ℂ] ℂ}

theorem supp_of {w : ρ.Y} (hw : ∀ u : (Fv F v)ˣ, ‖(u : Fv F v)‖ = 1 → ρ.π (GT.diag u 1) w = w)
    {f : GG 1 v → ℂ} (hf : ∀ g, f g = kirillovFunction ρ.π Λ w (GeneralLinearGroup.det g)) {N₀ : ℤ}
    (h0 : ∀ N, N ≠ N₀ → LocalHarmonicAnalysis.WhittakerTypeLFactors.cN f N = 0) {x : (Fv F v)ˣ} (hx : kirillovFunction ρ.π Λ w x ≠ 0) :
    ‖(x : Fv F v)‖ = qv v ^ (-N₀) := by
  obtain ⟨N, u, hu, rfl⟩ := exists_unif_zpow x
  have e : kirillovFunction ρ.π Λ w (unif v ^ N * u) = kirillovFunction ρ.π Λ w (unif v ^ N) := by rw [← kf_d, hw u hu]
  have fi : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin 1), f (g * k) = f g := fun g k hk => by
    rw [hf, hf, map_mul, ← kf_d, hw _ (by rw [GeneralLinearGroup.val_det_apply]; exact norm_det_integralGLSubgroup hk)]
  by_cases hN : N = N₀
  · rw [hN, Units.val_mul, norm_mul, hu, mul_one, norm_unif_zpow]
  · have := h0 N hN
    rw [cN_eq_value_at_uniformizer_pow fi, hf, tμ_e1, det_e1] at this
    exact absurd ((mul_eq_zero.1 this).resolve_left (δ_ne N)) (e ▸ hx)

theorem inv_of (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 1), ρ.π (emb (Nat.le_succ 1) k) y₀ = y₀) {u : (Fv F v)ˣ}
    (hu : ‖(u : Fv F v)‖ = 1) : ρ.π (GT.diag u 1) y₀ = y₀ := by
  have := hy _ (e1_mem hu)
  rwa [emb_eq, det_e1] at this

theorem supp_y0 (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) {y₀ : ρ.Y} (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 1), ρ.π (emb (Nat.le_succ 1) k) y₀ = y₀)
    {C : ℂ} (hC : ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ y₀ s = C) {x : (Fv F v)ˣ} (hx : kirillovFunction ρ.π Λ y₀ x ≠ 0) : ‖(x : Fv F v)‖ = 1 := by
  have := supp_of (N₀ := 0) (f := f0 ρ.π Λ (trivialRepGL1 v).π LinearMap.id (Nat.le_succ 1) (y₀, 1))
    (fun u hu => inv_of hy hu) (fun g => by rw [f0_app, emb_eq]; rfl)
    (fun N hN => by
      rw [BaseChangeAndInduction.S1.coef (cv0 S y₀) (c := 1 / 2) (C := C) (D := 0) (hC.mono fun s e => by rw [kirillovZetaIntegral] at e; rw [e]; simp) N,
        if_neg hN]) hx
  simpa using this

theorem dualIntegrand_eq_kirillovFunction (hz : ∀ z, ρ.π (GT.diag z z) = 1) (y : ρ.Y) (g : GG 1 v) :
    f0 (tρ ρ.π) (tΛ ρ.π Λ) (tρ (trivialRepGL1 v).π) (tΛ (trivialRepGL1 v).π LinearMap.id) (Nat.le_succ 1) (y, 1) g =
      kirillovFunction ρ.π Λ (ρ.π (Jn 2 (Fv F v)) y) (GeneralLinearGroup.det g) := by
  simp only [f0, Wf, tΛ, tρ_app, LinearMap.comp_apply, trivialRepGL1_apply, LinearMap.id_apply, mul_one]
  rw [emb_eq, ← pi_mul', Jn_mul_invT_diag, pi_mul', hz, Module.End.one_apply, pi_mul']; simp [kirillovFunction]

theorem diag_unit_fixes_translated_vector (hz : ∀ z, ρ.π (GT.diag z z) = 1) {y₀ : ρ.Y}
    (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 1), ρ.π (emb (Nat.le_succ 1) k) y₀ = y₀) {u : (Fv F v)ˣ} (hu : ‖(u : Fv F v)‖ = 1) :
    ρ.π (GT.diag u 1) (ρ.π (Jn 2 (Fv F v)) y₀) = ρ.π (Jn 2 (Fv F v)) y₀ := by
  rw [← pi_mul', diag_J, pi_mul', inv_of hy (by rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]), pi_mul', hz,
    Module.End.one_apply]

theorem norm_eq_of_kirillovFunction_Jn_ne_zero (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) (hz : ∀ z, ρ.π (GT.diag z z) = 1) {y₀ : ρ.Y}
    (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 1), ρ.π (emb (Nat.le_succ 1) k) y₀ = y₀) {C : ℂ} (hC : ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ y₀ s = C)
    {ε : ℂ → ℂ} (L : AutomorphicRepresentationsGL.LEpsilonFactorsOfLt ρ (trivialRepGL1 v) ψ 1 1 ε) {c : ℂ} {a : ℕ} (hε : ∀ s, ε s = c * Xs v s ^ a)
    {x : (Fv F v)ˣ} (hx : kirillovFunction ρ.π Λ (ρ.π (Jn 2 (Fv F v)) y₀) x ≠ 0) : ‖(x : Fv F v)‖ = qv v ^ (a : ℤ) := by
  have fe := BaseChangeAndInduction.S1.zeta_coefficient_eq_of_functional_equation (m := 1) (LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerTypeFunctional_of_mirabolic S) (LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerTypeFunctional_of_mirabolic (WS_tau0_inv_id S.c S.c1)) L y₀ (1 : ℂ) (a := C)
    (b := c * C) (D := 0) (f := (a : ℤ)) (hC.mono fun s e => by rw [kirillovZetaIntegral] at e; rw [e]; simp)
    (fun s => by rw [hε]; simp; ring)
  have := supp_of (N₀ := -(a : ℤ))
    (f := f0 (tρ ρ.π) (tΛ ρ.π Λ) (tρ (trivialRepGL1 v).π) (tΛ (trivialRepGL1 v).π LinearMap.id) (Nat.le_succ 1) (y₀, 1))
    (fun u hu => diag_unit_fixes_translated_vector hz hy hu) (fun g => dualIntegrand_eq_kirillovFunction hz y₀ g)
    (fun N hN => by rw [fe N, BaseChangeAndInduction.S1.kap, if_neg (by simpa using hN)]; simp) hx
  simpa using this
end supp
end TotallyRealModularity.CasselmanNewVector₂.KirillovDualSupport
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.CasselmanNewVector₂.LocalNewVectorEigen
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.MirabolicRankinSelberg SymplecticTransfer.E2 TotallyRealModularity.CasselmanNewVector₂.KirillovModel TotallyRealModularity.CasselmanNewVector₂.ZetaIntegralTrivialCharacter TotallyRealModularity.CasselmanNewVector₂.KirillovDualSupport
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ψ : AddChar (Fv F v) Circle}

theorem lt_of_max {x : v.adicCompletionIntegers F} (hx : x ∈ IsLocalRing.maximalIdeal _) :
    ‖(x : Fv F v)‖ < 1 := by
  by_contra h
  have h1 : ‖(x : Fv F v)‖ ≤ 1 := (mem_int_iff _).1 x.2
  have e : ‖(x : Fv F v)‖ = 1 := le_antisymm h1 (not_lt.1 h)
  have x0 : (x : Fv F v) ≠ 0 := fun z => by simp [z] at e
  have hi : (x : Fv F v)⁻¹ ∈ v.adicCompletionIntegers F := (mem_int_iff _).2 (by rw [norm_inv, e, inv_one])
  exact (IsLocalRing.mem_maximalIdeal _).1 hx ⟨⟨x, ⟨_, hi⟩, Subtype.ext (by simp [x0]), Subtype.ext (by simp [x0])⟩, rfl⟩

theorem pow_max (a : ℕ) {x : v.adicCompletionIntegers F} (hx : x ∈ IsLocalRing.maximalIdeal _ ^ a) :
    ‖(x : Fv F v)‖ ≤ (qv v)⁻¹ ^ a := by
  induction a generalizing x with
  | zero => simpa using (mem_int_iff _).1 x.2
  | succ a ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun p hp m hm => ?_) (fun p q hp hq => ?_)
    · rw [Subring.coe_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih hp) ((norm_lt_one_iff _).1 (lt_of_max hm)) (norm_nonneg _) (pow_nonneg (inv_nonneg.2 (residueCard_pos₃ v).le) _)
    · rw [Subring.coe_add]; exact norm_add_le_of_le_local hp hq

theorem char_sum {ι : Type} [Fintype ι] {bt : ι → Fv F v} (R : GT.Reps bt) (hψ : HasUnitConductor ψ) {t : Fv F v}
    (ht : ‖t‖ = qv v) : ∑ i, (ψ (t * bt i) : ℂ) = 0 := by
  obtain ⟨z, hz1, hz⟩ := exists_addChar_mul_ne_one hψ ht
  choose σ hσ using fun i => (R.2 (bt i + z) (norm_add_le_of_le_local (R.1 i) hz1)).exists
  have inj : Function.Injective σ := fun i i' e => by
    have d : ‖bt i' - bt i‖ < 1 := by
      have := norm_sub_le_of_le_local ((norm_lt_one_iff _).1 (hσ i')) ((norm_lt_one_iff _).1 (hσ i))
      rw [e] at this
      exact (norm_lt_one_iff _).2 (by convert this using 2; ring)
    exact (R.2 (bt i') (R.1 i')).unique d (by rw [sub_self, norm_zero]; exact one_pos)
  have key : ∀ i, (ψ (t * bt (σ i)) : ℂ) = ψ (t * bt i) * ψ (t * z) := fun i => by
    have h1 : ψ (t * (bt i + z - bt (σ i))) = 1 := psi_int hψ (by
      rw [norm_mul, ht]
      calc qv v * ‖bt i + z - bt (σ i)‖ ≤ qv v * (qv v)⁻¹ :=
            mul_le_mul_of_nonneg_left ((norm_lt_one_iff _).1 (hσ i)) (residueCard_pos₃ v).le
        _ = 1 := mul_inv_cancel₀ (residueCard_ne_zero₄ v))
    have eq1 : t * bt i + t * z = t * bt (σ i) + t * (bt i + z - bt (σ i)) := by ring
    have := congrArg (fun w : Circle => (w : ℂ)) (congrArg ψ eq1)
    simp only [AddChar.map_add_eq_mul, h1, mul_one, Circle.coe_mul] at this
    exact this.symm
  have s := Equiv.sum_comp (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj))
    fun i => (ψ (t * bt i) : ℂ)
  simp only [Equiv.ofBijective_apply, key, ← Finset.sum_mul] at s
  have n1 : (ψ (t * z) : ℂ) ≠ 1 := fun e => hz (Circle.ext (by simpa using e))
  have : (∑ i, (ψ (t * bt i) : ℂ)) * (ψ (t * z) - 1) = 0 := by linear_combination s
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 n1)

section main
variable {ρ : Rp (GLv (Fin 2) v)} {Λ : ρ.Y →ₗ[ℂ] ℂ} {y₀ : ρ.Y}

theorem diag_units_fixes (hz : ∀ z, ρ.π (GT.diag z z) = 1) (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 1), ρ.π (emb (Nat.le_succ 1) k) y₀ = y₀)
    {α d : (Fv F v)ˣ} (hα : ‖(α : Fv F v)‖ = 1) (hd : ‖(d : Fv F v)‖ = 1) : ρ.π (GT.diag α d) y₀ = y₀ := by
  rw [cenRed hz, inv_of hy (by rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hα, hd]; simp)]

theorem upperUnipotent_fixes (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) (hψ : HasUnitConductor ψ)
    (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 1), ρ.π (emb (Nat.le_succ 1) k) y₀ = y₀) {C : ℂ} (hC : ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ y₀ s = C)
    {x : Fv F v} (hx : ‖x‖ ≤ 1) : ρ.π (GT.n x) y₀ = y₀ :=
  fix_n S fun t ht => psi_int hψ (by rw [norm_mul, supp_y0 S hy hC ht, one_mul]; exact hx)

theorem lowerUnipotent_fixes (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) (hψ : HasUnitConductor ψ) (hz : ∀ z, ρ.π (GT.diag z z) = 1)
    (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 1), ρ.π (emb (Nat.le_succ 1) k) y₀ = y₀) {C : ℂ} (hC : ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ y₀ s = C)
    {ε : ℂ → ℂ} (L : AutomorphicRepresentationsGL.LEpsilonFactorsOfLt ρ (trivialRepGL1 v) ψ 1 1 ε) {c : ℂ} {a : ℕ} (hε : ∀ s, ε s = c * Xs v s ^ a)
    {x : Fv F v} (hx : ‖x‖ ≤ (qv v)⁻¹ ^ a) : ρ.π (lowerUnipotent x) y₀ = y₀ := by
  have h := fix_n (y := ρ.π (Jn 2 (Fv F v)) y₀) (c := x) S fun t ht => psi_int hψ (by
    rw [norm_mul, norm_eq_of_kirillovFunction_Jn_ne_zero S hz hy hC L hε ht]
    calc qv v ^ (a : ℤ) * ‖x‖ ≤ qv v ^ (a : ℤ) * (qv v)⁻¹ ^ a :=
          mul_le_mul_of_nonneg_left hx (zpow_pos (residueCard_pos₃ v) _).le
      _ = 1 := by rw [zpow_natCast, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (residueCard_ne_zero₄ v))])
  rw [← J_n_J, pi_mul', pi_mul', h, ← pi_mul', Jn_mul_self_eq_one, map_one, Module.End.one_apply]

theorem fixY (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) (hψ : HasUnitConductor ψ) (hz : ∀ z, ρ.π (GT.diag z z) = 1)
    (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 1), ρ.π (emb (Nat.le_succ 1) k) y₀ = y₀) {C : ℂ} (hC : ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ y₀ s = C)
    {ε : ℂ → ℂ} (L : AutomorphicRepresentationsGL.LEpsilonFactorsOfLt ρ (trivialRepGL1 v) ψ 1 1 ε) {c : ℂ} {a : ℕ} (hε : ∀ s, ε s = c * Xs v s ^ a) (ha : 1 ≤ a) :
    EllipticConductor.FixY (fun g => ρ.π g) a y₀ := by
  intro k hk
  set g := GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k with hg
  have gK : g ∈ IntegralGLSubgroup v (Fin 2) := ((GT.locF F v).2.2.2.2 g).2 ⟨k, rfl⟩
  have ent : ∀ i j, ‖g.val i j‖ ≤ 1 := (mem_integralGL_iff_norm_det.1 gK).1
  have det1 : ‖g.val.det‖ = 1 := norm_det_integralGLSubgroup gK
  have hγ : ‖g.val 1 0‖ ≤ (qv v)⁻¹ ^ a := pow_max a hk
  have hγ1 : ‖g.val 1 0‖ < 1 := lt_of_le_of_lt hγ
    (pow_lt_one₀ (inv_nonneg.2 (residueCard_pos₃ v).le) (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)) (by omega))
  have hα : ‖g.val 0 0‖ = 1 := by
    by_contra h
    have h1 : ‖g.val 0 0 * g.val 1 1‖ < 1 := by
      rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (lt_of_le_of_ne (ent 0 0) h) (ent 1 1)
    have h2 : ‖g.val 0 1 * g.val 1 0‖ < 1 := by
      rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (ent 0 1) (norm_nonneg _) hγ1
    have h3 : ‖g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0‖ < 1 := by
      rw [sub_eq_add_neg]; exact norm_add_lt_of_lt_local h1 (by rwa [norm_neg])
    rw [det_fin_two] at det1; linarith
  have α0 : g.val 0 0 ≠ 0 := fun z => by rw [z, norm_zero] at hα; exact zero_ne_one hα
  show ρ.π g y₀ = y₀
  rw [eq_lowerUnipotent_mul_diag_mul_n g α0, pi_mul', pi_mul', upperUnipotent_fixes S hψ hy hC (by rw [norm_div, hα, div_one]; exact ent 0 1),
    diag_units_fixes hz hy (by simp [hα]) (by simp [norm_div, det1, hα]),
    lowerUnipotent_fixes S hψ hz hy hC L hε (by rw [norm_div, hα, div_one]; exact hγ)]

theorem eigY (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) (hψ : HasUnitConductor ψ)
    (hy : ∀ k ∈ IntegralGLSubgroup v (Fin 1), ρ.π (emb (Nat.le_succ 1) k) y₀ = y₀) {C : ℂ} (hC : ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ y₀ s = C) :
    EllipticConductor.IsUOperatorEigenvectorOf (fun g => ρ.π g) 0 y₀ := by
  intro ϖ hϖ
  have := (GT.locF F v).2.2.2.1.1
  letI := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have R := (GT.locF F v).2.2.2.1.2
  have nϖ : ‖(ϖ : Fv F v)‖ = (qv v)⁻¹ := ((GT.locF F v).2.1 ϖ).1.1 (((GT.locF F v).2.1 ϖ).2.2 hϖ)
  rw [zero_smul, finsum_eq_sum_of_fintype]
  refine eq_zero_of_kirillovFunction_eq_zero S fun t => ?_
  rw [kf_sum]
  simp only [pi_mul', kf_n S.w, kf_d]
  rw [← Finset.sum_mul]
  by_cases h0 : kirillovFunction ρ.π Λ y₀ (t * ϖ) = 0
  · rw [h0, mul_zero]
  · have ht : ‖(t : Fv F v)‖ = qv v := by
      have := supp_y0 S hy hC h0
      rw [Units.val_mul, norm_mul, nϖ, mul_inv_eq_one₀ (residueCard_ne_zero₄ v)] at this
      exact this
    rw [char_sum R hψ ht, zero_mul]

theorem y0_ne (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) {C : ℂ} (hC0 : C ≠ 0) (hC : ∀ᶠ s in lR, kirillovZetaIntegral ρ Λ y₀ s = C) : y₀ ≠ 0 := by
  rintro rfl
  obtain ⟨s, h1, h2⟩ := (hC.and (kirillovZetaIntegral_zero S)).exists
  exact hC0 (h1.symm.trans h2)
end main
end TotallyRealModularity.CasselmanNewVector₂.LocalNewVectorEigen

namespace TotallyRealModularity.CasselmanNewVector₂
open TotallyRealModularity.CasselmanNewVector₂.ZetaIntegralTrivialCharacter TotallyRealModularity.CasselmanNewVector₂.LocalNewVectorEigen
theorem localNewVector_holds : LocalNewVector := by
  intro F _ _ v ρ ψ Λ a S hψ hz ha hall hsph
  obtain ⟨c, ε, hc, L, hε⟩ := hsph (trivialRepGL1 v) trivialRepGL1_good trivialRepGL1_spherical
  obtain ⟨y₀, hy, C, hC0, hC⟩ := exists_y0 S L
  exact ⟨y₀, y0_ne S hC0 hC, fixY S hψ hz hy hC L hε (by omega), eigY S hψ hy hC⟩
end TotallyRealModularity.CasselmanNewVector₂
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace TotallyRealModularity.EllipticConductor.LocalMatrixIdentities
open WeilDeligneTheory Zz
variable {F : Type} [Field F] [NumberField F]

theorem prod_natCast (f : Pl F → ℕ) (hs : (Function.support f).Finite) :
    ∏ᶠ v, (q v : ℝ) ^ (f v : ℝ) = ((∏ᶠ v, q v ^ f v : ℕ) : ℝ) := by
  have h : (Function.mulSupport fun v => q v ^ f v).Finite := hs.subset fun v hv => by
    simp only [Function.mem_mulSupport, Function.mem_support] at hv ⊢
    intro h0; exact hv (by rw [h0]; simp)
  refine Eq.trans (finprod_congr fun v => ?_) (MonoidHom.map_finprod (Nat.castRingHom ℝ : ℕ →* ℝ) h).symm
  simp

theorem add_red {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} {u : Pl K} (hg : ¬ Good W u)
    (hm : ¬ (minEq W u).HasMultiplicativeReduction (u.adicCompletionIntegers K)) :
    (minEq W u).HasAdditiveReduction (u.adicCompletionIntegers K) := by
  rcases WeierstrassCurve.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (R := u.adicCompletionIntegers K) (W := minEq W u) with h | h | h
  · exact (hg h).elim
  · exact (hm h).elim
  · exact h

theorem q_gt {k : Fld} [NumberField k] (u : Pl k) : (1 : ℝ) < (ptV k u).q := by
  rw [UnramifiedQuadraticLocalFactors.qpt]
  have := HasseBoundPowerSeries.q2 u
  exact_mod_cast (by omega : 1 < q u)

theorem finprod_residueCard_rpow_pos {k : Fld} [NumberField k] (m : Pl k → ℝ) : 0 < ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v :=
  finprod_induction _ one_pos (fun _ _ => mul_pos) fun v => Real.rpow_pos_of_pos (by linarith [q_gt v]) _

theorem a_prod {k : Fld} [NumberField k] (σ : k ≃+* F) (f : Pl F → ℕ) (hs : (Function.support f).Finite)
    (hP : {u : Pl k | nP u ≠ 0}.Finite) (hq : ∀ v, ((ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) = (q v : ℝ))
    (hd : ∏ᶠ u : Pl k, ((ptV k u).q : ℝ) ^ (nP u : ℝ) = |(discr k : ℝ)|) (hdisc : discr k = discr F) :
    ∏ᶠ u, ((ptV k u).q : ℝ) ^ ((f ((AutomorphicRepresentationsGL.plE σ).symm u) : ℝ) + 2 * nP (AutomorphicRepresentationsGL.plE σ ((AutomorphicRepresentationsGL.plE σ).symm u))) =
      ((discr F).natAbs : ℝ) ^ 2 * ∏ᶠ v, (q v : ℝ) ^ (f v : ℝ) := by
  rw [← finprod_comp_equiv (AutomorphicRepresentationsGL.plE σ)]
  simp only [Equiv.symm_apply_apply]
  have sp : ∀ v, ((ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) ^ ((f v : ℝ) + 2 * nP (AutomorphicRepresentationsGL.plE σ v)) =
      (((ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) ^ (nP (AutomorphicRepresentationsGL.plE σ v) : ℝ)) ^ 2 * (q v : ℝ) ^ (f v : ℝ) := fun v => by
    have h0 : (0 : ℝ) < (ptV k (AutomorphicRepresentationsGL.plE σ v)).q := by linarith [q_gt (AutomorphicRepresentationsGL.plE σ v)]
    rw [← hq, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
    congr 1; push_cast; ring
  simp_rw [sp]
  have f1 : (Function.mulSupport fun v => ((ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) ^ (nP (AutomorphicRepresentationsGL.plE σ v) : ℝ)).Finite :=
    (hP.preimage (AutomorphicRepresentationsGL.plE σ).injective.injOn).subset fun v hv => by
      simp only [Function.mem_mulSupport, Set.mem_preimage, Set.mem_setOf_eq] at hv ⊢
      intro h; exact hv (by rw [h]; simp)
  have f2 : (Function.mulSupport fun v => (q v : ℝ) ^ (f v : ℝ)).Finite :=
    hs.subset fun v hv => by
      simp only [Function.mem_mulSupport, Function.mem_support] at hv ⊢
      intro h; exact hv (by rw [h]; simp)
  rw [finprod_mul_distrib (f1.subset (Function.mulSupport_pow _ 2)) f2, ← finprod_pow f1,
    finprod_comp_equiv (AutomorphicRepresentationsGL.plE σ) (f := fun u => ((ptV k u).q : ℝ) ^ (nP u : ℝ)), hd, ← hdisc, sq_abs,
    Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem core (mf : ModularityTotallyRealSubfields) (ea : EpsilonExponentFunctionalEquation) (loz : LocalFactorIntegralJ) (lom : LocalFactorNonIntegralJ) (cc : CentralCharacterFromSatake) (gm : GoodModelsExist) (gt : GTr) (md : RamanujanSelberg.Mod)
    (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (me : ModularityAndHasseBound) (ex : ExpAll) (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ (k : Fld) (_ : NumberField k) (_ : IsTotallyReal k) (σ : k ≃+* F) (π : Cusp k (Fin 2)) (f : Pl F → ℕ),
      Match (W.map (σ.symm : F →+* k)) π ∧ IsCond W f ∧ (Function.support f).Finite ∧ FunEq W f ∧
      ∀ v, HasEpsilonExponent₂ π (AutomorphicRepresentationsGL.plE σ v) (f v + 2 * nP (AutomorphicRepresentationsGL.plE σ v)) := by
  obtain ⟨f0, k, _, _, _, x, s, σ, -, -, hk, -⟩ := md.1 ℚ F
  have : IsTotallyReal k := hk inferInstance
  obtain ⟨π, hW, hM⟩ := mf k (W.map (σ.symm : F →+* k))
  have hb' := (me k (W.map (σ.symm : F →+* k)) ⟨π, hW, hM⟩).2.2
  have hcc : π.IsCC (Hecke.one k) := cc k 2 π two_pos hW.1
    ((gm k (W.map (σ.symm : F →+* k))).2.mono fun u hu => by rw [(hM u hu).2, UnramifiedQuadraticLocalFactors.frobeniusRoots_prod_eq_one])
  have ho : ∀ v, AutomorphicRepresentationsGL.Over σ (AutomorphicRepresentationsGL.plE σ v) v := AutomorphicRepresentationsGL.over_placeTransport σ
  have hMt : Match (W.map (σ.symm : F →+* k)) π := ⟨hW, hcc, hM⟩
  obtain ⟨f, hC, hE⟩ := ex F k σ W π hMt
  let mF : Pl F → ℝ := fun v => f v + 2 * nP (AutomorphicRepresentationsGL.plE σ v)
  have hmF : ∀ v, HasEpsilonExponent₂ π (AutomorphicRepresentationsGL.plE σ v) (mF v) := hE
  let m : Pl k → ℝ := fun u => mF ((AutomorphicRepresentationsGL.plE σ).symm u)
  have hm : ∀ u, HasEpsilonExponent₂ π u (m u) := fun u => by
    have := hmF ((AutomorphicRepresentationsGL.plE σ).symm u); rwa [Equiv.apply_symm_apply] at this
  obtain ⟨hsupp, L, Λ, w, hL, hΛ, hw, hP, hf, he⟩ := ea.2 k π m hW hcc hm
  have hA : 0 < ∏ᶠ u, ((WeilDeligneTheory.ptV k u).q : ℝ) ^ m u := finprod_residueCard_rpow_pos m
  set A : ℝ := ∏ᶠ u, ((WeilDeligneTheory.ptV k u).q : ℝ) ^ m u with hAd
  have hbF : ∀ v, Good W v → |(a W v : ℝ)| ≤ 2 * √(q v) := fun v hv => by
    obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm gt (ho v) W
    have := hb' (AutomorphicRepresentationsGL.plE σ v) (g1.2 hv)
    rwa [g2 hv, g3] at this
  choose α β hps ha hb hg hn using fun v => HasseBoundPowerSeries.loc W v (hbF v)
  have key : ∀ v (s : ℂ), ParameterLFactorInv (Cusp.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)) π) (s - 1 / 2) =
      (1 - α v * (q v : ℂ) ^ (-s)) * (1 - β v * (q v : ℂ) ^ (-s)) := by
    intro v s
    obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm gt (ho v) W
    by_cases hv : Good W v
    · obtain ⟨hS, hsat⟩ := hM _ (g1.2 hv)
      have pu' := pu k ⟨⟨2, π⟩, two_pos, hW.1⟩ (AutomorphicRepresentationsGL.plE σ v)
      change ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters ⟨⟨2, π⟩, two_pos, hW.1⟩).fin (AutomorphicRepresentationsGL.plE σ v)) _ = _
      rw [UnramifiedQuadraticLocalFactors.parameterLFactorInv_of_unramified _ _ (pu'.1.1 hS), pu'.2 hS]
      change ((RamanujanSelberg.satR π (AutomorphicRepresentationsGL.plE σ v)).map fun z => 1 - z * ((WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℂ) ^ (-(s - 1 / 2))).prod = _
      rw [hsat, UnramifiedQuadraticLocalFactors.qpt, sE, g2 hv, g3]
      obtain ⟨h1, h2⟩ := hg v hv
      exact UnramifiedQuadraticLocalFactors.good_fac (q v) (by have := HasseBoundPowerSeries.q2 v; omega) (a W v) (α v) (β v) h1 h2 s
    · have hu : ¬ Good (W.map (σ.symm : F →+* k)) (AutomorphicRepresentationsGL.plE σ v) := fun h => hv (g1.1 h)
      obtain ⟨-, hn2⟩ := hn v hv
      by_cases hj : IsJIntegralAt₂ W v
      · rw [(loz k _ π hW hM (AutomorphicRepresentationsGL.plE σ v) (UnramifiedQuadraticLocalFactors.jIntegral_map_of_over σ (ho v) W hj) hu).2 (s - 1 / 2)]
        have a0 : α v = 0 := UnramifiedQuadraticLocalFactors.geo_eq hn2 (by rw [← hps v, UnramifiedQuadraticLocalFactors.ps_bad W v hv (UnramifiedQuadraticLocalFactors.not_mult W v hj), map_one])
        rw [a0, hn2]; simp
      · have hj' : ¬ IsJIntegralAt₂ (W.map (σ.symm : F →+* k)) (AutomorphicRepresentationsGL.plE σ v) := fun h => hj (jIntegral_of_map σ (ho v) W h)
        obtain ⟨t1, t2⟩ := Zz.tr σ (ho v) W
        rw [lom k _ π hW hM (AutomorphicRepresentationsGL.plE σ v) hj' (s - 1 / 2), g3, show s - 1 / 2 + 1 / 2 = s by ring, hn2]
        by_cases hS : (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers F)
        · rw [if_pos (t2.1 hS)]
          have a1 : α v = 1 := geo_eq2 (by rw [← hn2, ← hps v, ps_spl W v hv hS, hn2])
          rw [a1]; simp
        · rw [if_neg (fun g => hS (t2.2 g))]
          by_cases hM' : (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F)
          · rw [if_pos (t1.1 hM')]
            have a1 : α v = -1 := geo_eq2 (by rw [← hn2, ← hps v, ps_non W v hv hS hM', hn2])
            rw [a1]; simp
          · rw [if_neg (fun g => hM' (t1.2 g))]
            have a0 : α v = 0 := UnramifiedQuadraticLocalFactors.geo_eq hn2 (by rw [← hps v, UnramifiedQuadraticLocalFactors.ps_bad W v hv hM', map_one])
            rw [a0]; simp
  have hLS : ∀ s : ℂ, 3 / 2 < s.re → L (s - 1 / 2) = W.LSeries s := fun s hs => by
    have h2 := hP (s - 1 / 2) (by simp; linarith)
    have h3 := (AutomorphicRepresentationsGL.plE σ).hasProd_iff.2 h2
    simp only [Function.comp_def, key] at h3
    exact h3.unique (HasseBoundPowerSeries.euler W hps ha hb hs)
  obtain ⟨dΛ', hf', he'⟩ := UnramifiedQuadraticLocalFactors.functional_equation_shift_half L Λ A w (Module.finrank ℚ k) hL hΛ hA hf he
  have hd : Module.finrank ℚ k = Module.finrank ℚ F :=
    (AlgEquiv.ofRingEquiv (f := σ) fun x => by simp).toLinearEquiv.finrank_eq
  have hq : ∀ v, ((WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) = (q v : ℝ) := fun v => by
    rw [UnramifiedQuadraticLocalFactors.qpt, (UnramifiedQuadraticLocalFactors.good_iff σ gm gt (ho v) W).2.2]
  have hdisc : discr k = discr F := NumberField.discr_eq_discr_of_algEquiv (K := k)
    (AlgEquiv.ofRingEquiv (R := ℚ) (f := σ) fun x => by simp)
  have hfs : (Function.support f).Finite := (Filter.eventually_cofinite.1 (gm F W).2).subset fun v hv hg =>
    hv ((hC v).1 hg)
  have hP : {u : Pl k | nP u ≠ 0}.Finite := (hsupp.union (hfs.image (AutomorphicRepresentationsGL.plE σ))).subset fun u hu => by
    by_cases h0 : f ((AutomorphicRepresentationsGL.plE σ).symm u) = 0
    · refine Or.inl fun hm => hu ?_
      simpa [m, mF, h0] using hm
    · exact Or.inr ⟨_, h0, Equiv.apply_symm_apply _ _⟩
  have hAe : A = (((discr F).natAbs ^ 2 * ∏ᶠ v, q v ^ f v : ℕ) : ℝ) := by
    rw [hAd, Nat.cast_mul, ← prod_natCast f hfs, Nat.cast_pow]
    exact a_prod σ f hfs hP hq (ea.1 k) hdisc
  refine ⟨k, inferInstance, inferInstance, σ, π, f, hMt, hC, hfs,
    ⟨fun s => L (s - 1 / 2), fun s => (A : ℂ) ^ (1 / 4 : ℂ) * Λ (s - 1 / 2), w,
      hL.comp (differentiable_id.sub_const _), dΛ', hw, hLS, fun s hs => ?_, he'⟩, hE⟩
  dsimp only
  rw [hf' s hs, hd, hAe]
  norm_cast
end TotallyRealModularity.EllipticConductor.LocalMatrixIdentities
end
end
