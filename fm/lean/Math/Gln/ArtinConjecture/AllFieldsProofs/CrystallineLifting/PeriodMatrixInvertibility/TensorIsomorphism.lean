import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallinityFromPeriods.Admissibility
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LangTheoremOverTilt
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
open PadicHodge PadicHodge.W PadicHodge.G Ideal
open scoped TensorProduct
noncomputable section
namespace ArtinAllFieldsProofs.BmaxCoefficientTensor
variable {p : ℕ} [Fact p.Prime]

def padicIntToMA (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] : ℤ_[p] →+* AmaxWithCoefficients p A :=
  (aM p A).comp ((iR p A).comp (algebraMap ℤ_[p] (Ainf p)))
def algM (A : Type) [CommRing A] [Algebra ℤ_[p] A] : Algebra ℤ_[p] (AmaxWithCoefficients p A) := (padicIntToMA p A).toAlgebra
def algB (A : Type) [CommRing A] [Algebra ℤ_[p] A] : Algebra ℤ_[p] (BmaxPlusWithCoefficients p A) := (zB p A).toAlgebra
attribute [local instance] algM algB

theorem ringHom_ext_of_eq_on_ainf {T : Type} [CommRing T] (h0 : ∀ x : T, p * x = 0 → x = 0)
    (h1 : ∀ x : T, (∀ n, (p : T) ^ n ∣ x) → x = 0) (f g : AmaxWithCoefficients p ℤ_[p] →+* T)
    (hb : ∀ b, f (aM p _ (iR p _ b)) = g (aM p _ (iR p _ b))) (z) : f z = g z := by
  have co : TameTaylorWilesSystems.AinfFrobeniusEquations.IsCyclicDecomposition (fun _ : Fin 1 => (1 : ℤ_[p])) (fun _ => 0) :=
    ⟨fun a => ⟨fun _ => a, by simp⟩, fun z => by simp⟩
  have e1 : ∀ r, f (aM p _ r) = g (aM p _ r) := fun r => by
    obtain ⟨b, rfl⟩ := co.tensorSum_surjective r
    simp [TameTaylorWilesSystems.AinfFrobeniusEquations.ss_apply, hb]
  have e2 : ∀ y, f (m0 p _ y) = g (m0 p _ y) := fun y => by
    obtain ⟨n, hn⟩ := M0_rep y
    obtain ⟨j, -, e⟩ := hn n le_rfl
    have := e1 j
    rw [← m0_a0, ← e] at this
    simp only [map_mul, map_pow, map_natCast] at this
    exact sub_eq_zero.1 (Reg.eq_zero_of_pow_mul_eq_zero₃ (a := (p : T)) (b := 1) ⟨h0, by simp⟩ n _ (by linear_combination this))
  refine sub_eq_zero.1 (h1 _ fun n => ?_)
  obtain ⟨y, c, hc⟩ := M_dense z n
  exact ⟨f c - g c, by simp [sub_eq_iff_eq_add'.1 hc, e2]; ring⟩

variable (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]

def ainfToMAlgHom : Ainf p →ₐ[ℤ_[p]] AmaxWithCoefficients p ℤ_[p] := ⟨(aM p ℤ_[p]).comp (iR p ℤ_[p]), fun _ => rfl⟩
def aO : OE E →ₐ[ℤ_[p]] AmaxWithCoefficients p (OE E) :=
  ⟨(aM p (OE E)).comp (aR p (OE E)), fun c => by
    change aM p _ (aR p _ (algebraMap ℤ_[p] (OE E) c)) = aM p _ (iR p _ (algebraMap ℤ_[p] (Ainf p) c))
    rw [aR_alg]⟩
abbrev xO : ℤ_[p] →ₐ[ℤ_[p]] OE E := Algebra.ofId ℤ_[p] (OE E)
def xM : AmaxWithCoefficients p ℤ_[p] →ₐ[ℤ_[p]] AmaxWithCoefficients p (OE E) :=
  ⟨(mx (xO E)).M, fun c => by
    change (mx (xO E)).M (aM p _ (iR p _ (algebraMap ℤ_[p] (Ainf p) c))) =
      aM p _ (iR p _ (algebraMap ℤ_[p] (Ainf p) c))
    rw [Mor.M_alg, Mor.morphism_map_ainf]; rfl⟩
theorem xM_aM_iR (b : Ainf p) : xM E (aM p _ (iR p _ b)) = aM p _ (iR p _ b) := by
  change (mx (xO E)).M (aM p _ (iR p _ b)) = _
  rw [Mor.M_alg, Mor.morphism_map_ainf]; rfl

theorem exists_ringHom_to_tensor : ∃ F : AmaxWithCoefficients p (OE E) →+* OE E ⊗[ℤ_[p]] AmaxWithCoefficients p ℤ_[p],
    (∀ a, F (aM p _ (aR p _ a)) = a ⊗ₜ 1) ∧ (∀ b, F (aM p _ (iR p _ b)) = 1 ⊗ₜ aM p _ (iR p _ b)) := by
  have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
  obtain ⟨hc, ht⟩ := isAdicComplete_tensor_and_torsionFree (O := OE E) (C := AmaxWithCoefficients p ℤ_[p]) amax_eq_zero_of_p_mul_eq_zero₃
  obtain ⟨g0, g0t⟩ : ∃ g0 : AinfWithCoefficients p (OE E) →+* OE E ⊗[ℤ_[p]] AmaxWithCoefficients p ℤ_[p],
      ∀ a b, g0 (aR p _ a * iR p _ b) = a ⊗ₜ ainfToMAlgHom b :=
    ⟨(Algebra.TensorProduct.map (AlgHom.id ℤ_[p] (OE E)) ainfToMAlgHom).toRingHom.comp (eR E).symm.toRingHom,
      fun a b => by simp [← eR_tmul_eq_aR_mul_iR]⟩
  obtain ⟨G, Ga⟩ := ex_M ht g0 fun b hb => by
    obtain ⟨c, hc⟩ := iM_dvd (A := ℤ_[p]) hb
    have := g0t 1 b
    rw [map_one, one_mul] at this
    refine ⟨1 ⊗ₜ c, ?_⟩
    rw [this, show ainfToMAlgHom b = aM p _ (iR p _ b) from rfl, hc, ← nsmul_eq_mul, ← nsmul_eq_mul, TensorProduct.tmul_smul]
  refine ⟨G, fun a => ?_, fun b => ?_⟩
  · have := g0t a 1
    rwa [map_one, mul_one, map_one, ← Ga] at this
  · have := g0t 1 b
    rwa [map_one, one_mul, ← Ga] at this

def BkM : OE E ⊗[ℤ_[p]] AmaxWithCoefficients p ℤ_[p] →ₐ[ℤ_[p]] AmaxWithCoefficients p (OE E) := Algebra.TensorProduct.productMap (aO E) (xM E)
theorem tensorToPeriodRing_tmul (a : OE E) (z : AmaxWithCoefficients p ℤ_[p]) : BkM E (a ⊗ₜ z) = aM p _ (aR p _ a) * xM E z := by
  simp [BkM, aO]

theorem tensorToPeriodRing_leftInverse (F : AmaxWithCoefficients p (OE E) →+* OE E ⊗[ℤ_[p]] AmaxWithCoefficients p ℤ_[p])
    (a1 : ∀ a, F (aM p _ (aR p _ a)) = a ⊗ₜ 1) (a2 : ∀ b, F (aM p _ (iR p _ b)) = 1 ⊗ₜ aM p _ (iR p _ b)) :
    (∀ z, BkM E (F z) = z) ∧ ∀ z, F (xM E z) = 1 ⊗ₜ z := by
  have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
  obtain ⟨hc, ht⟩ := isAdicComplete_tensor_and_torsionFree (O := OE E) (C := AmaxWithCoefficients p ℤ_[p]) amax_eq_zero_of_p_mul_eq_zero₃
  refine ⟨fun z => M_ext E amax_eq_zero_of_p_mul_eq_zero₃ (fun _ h => M_haus h) ((BkM E).toRingHom.comp F) (RingHom.id _)
    (fun a => ?_) (fun b => ?_) z, fun z => ringHom_ext_of_eq_on_ainf ht (fun _ h => haus_dvd _ h) (F.comp (xM E).toRingHom)
    (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := OE E)).toRingHom (fun b => ?_) z⟩
  · simp [a1, tensorToPeriodRing_tmul]
  · simp [a2, tensorToPeriodRing_tmul, xM_aM_iR]
  · simp [xM_aM_iR, a2]

def periodRingBaseChange₃ : BmaxPlusWithCoefficients p ℤ_[p] →ₐ[ℤ_[p]] BmaxPlusWithCoefficients p (OE E) :=
  ⟨(mx (xO E)).B, fun c => by
    change (mx (xO E)).B (rB p _ (iR p _ (algebraMap ℤ_[p] (Ainf p) c))) =
      rB p _ (iR p _ (algebraMap ℤ_[p] (Ainf p) c))
    rw [Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl⟩
def aOB : OE E →ₐ[ℤ_[p]] BmaxPlusWithCoefficients p (OE E) :=
  ⟨(rB p (OE E)).comp (aR p (OE E)), fun c => by
    change rB p _ (aR p _ (algebraMap ℤ_[p] (OE E) c)) = rB p _ (iR p _ (algebraMap ℤ_[p] (Ainf p) c))
    rw [aR_alg]⟩
def mToBAlgHom : AmaxWithCoefficients p ℤ_[p] →ₐ[ℤ_[p]] BmaxPlusWithCoefficients p ℤ_[p] := ⟨mB p ℤ_[p], fun _ => rfl⟩
def PeriodRingTensorMap : BmaxPlusWithCoefficients p ℤ_[p] ⊗[ℤ_[p]] OE E →ₐ[ℤ_[p]] BmaxPlusWithCoefficients p (OE E) := Algebra.TensorProduct.productMap (periodRingBaseChange₃ E) (aOB E)
theorem Bk_tmul_eq_mul (y : BmaxPlusWithCoefficients p ℤ_[p]) (a : OE E) : PeriodRingTensorMap E (y ⊗ₜ a) = (mx (xO E)).B y * rB p _ (aR p _ a) := by
  simp [PeriodRingTensorMap, periodRingBaseChange₃, aOB]
def Phi : OE E ⊗[ℤ_[p]] AmaxWithCoefficients p ℤ_[p] →ₐ[ℤ_[p]] BmaxPlusWithCoefficients p ℤ_[p] ⊗[ℤ_[p]] OE E :=
  (Algebra.TensorProduct.comm ℤ_[p] (OE E) (BmaxPlusWithCoefficients p ℤ_[p])).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℤ_[p] (OE E)) (mToBAlgHom (p := p)))
theorem Phi_tmul (a : OE E) (z : AmaxWithCoefficients p ℤ_[p]) : Phi E (a ⊗ₜ z) = mB p _ z ⊗ₜ a := by
  simp [Phi, mToBAlgHom]; rfl
theorem Bk_Phi_eq_mB_BkM (w : OE E ⊗[ℤ_[p]] AmaxWithCoefficients p ℤ_[p]) : PeriodRingTensorMap E (Phi E w) = mB p _ (BkM E w) := by
  induction w with
  | zero => simp
  | tmul a z =>
    rw [Phi_tmul, Bk_tmul_eq_mul, tensorToPeriodRing_tmul, map_mul, mul_comm, Mor.B_alg]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem ex_F : ∃ F : BmaxPlusWithCoefficients p (OE E) →+* BmaxPlusWithCoefficients p ℤ_[p] ⊗[ℤ_[p]] OE E, (∀ y, PeriodRingTensorMap E (F y) = y) ∧ ∀ s, F (PeriodRingTensorMap E s) = s := by
  obtain ⟨FM, a1, a2⟩ := exists_ringHom_to_tensor E
  obtain ⟨i1, i2⟩ := tensorToPeriodRing_leftInverse E FM a1 a2
  have hu : IsUnit (((Phi E).toRingHom.comp FM) (p : AmaxWithCoefficients p (OE E))) := by
    rw [map_natCast]
    have : IsUnit (p : BmaxPlusWithCoefficients p ℤ_[p]) := isUnit_p_bmaxPlusWithCoefficients
    simpa using this.map (Algebra.TensorProduct.includeLeft (R := ℤ_[p]) (S := ℤ_[p]) (B := OE E))
  let F : BmaxPlusWithCoefficients p (OE E) →+* BmaxPlusWithCoefficients p ℤ_[p] ⊗[ℤ_[p]] OE E :=
    IsLocalization.Away.lift (p : AmaxWithCoefficients p (OE E)) (g := (Phi E).toRingHom.comp FM) hu
  have hF : ∀ z, F (mB p _ z) = Phi E (FM z) := fun z => IsLocalization.Away.lift_eq _ _ _
  have k1 : ∀ y, PeriodRingTensorMap E (F y) = y := fun y => RingHom.congr_fun (IsLocalization.ringHom_ext
    (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := (PeriodRingTensorMap E).toRingHom.comp F) (k := RingHom.id _)
    (RingHom.ext fun z => by
      change PeriodRingTensorMap E (F (mB p _ z)) = mB p _ z
      rw [hF, Bk_Phi_eq_mB_BkM, i1])) y
  have k2 : ∀ y, F ((mx (xO E)).B y) = y ⊗ₜ 1 := fun y => RingHom.congr_fun (IsLocalization.ringHom_ext
    (Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p])) (j := F.comp (mx (xO E)).B)
    (k := (Algebra.TensorProduct.includeLeft (R := ℤ_[p]) (S := ℤ_[p]) (B := OE E)).toRingHom)
    (RingHom.ext fun z => by
      change F ((mx (xO E)).B (mB p _ z)) = mB p _ z ⊗ₜ 1
      rw [Mor.B_alg, show (mx (xO E)).M z = xM E z from rfl, hF, i2, Phi_tmul])) y
  have k3 : ∀ a, F (rB p _ (aR p _ a)) = 1 ⊗ₜ a := fun a => by
    rw [show rB p _ (aR p _ a) = mB p _ (aM p _ (aR p _ a)) from rfl, hF, a1, Phi_tmul, map_one]
  refine ⟨F, k1, fun s => ?_⟩
  induction s with
  | zero => simp
  | tmul y a => rw [Bk_tmul_eq_mul, map_mul, k2, k3, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

def sZ (g : Γ p) : BmaxPlusWithCoefficients p ℤ_[p] →ₐ[ℤ_[p]] BmaxPlusWithCoefficients p ℤ_[p] := ⟨(mσ ℤ_[p] g).B, fun c => σ_z g c⟩
theorem Bk_galois_equivariant (g : Γ p) (s : BmaxPlusWithCoefficients p ℤ_[p] ⊗[ℤ_[p]] OE E) :
    PeriodRingTensorMap E (Algebra.TensorProduct.map (sZ g) (AlgHom.id ℤ_[p] (OE E)) s) = (mσ (OE E) g).B (PeriodRingTensorMap E s) := by
  induction s with
  | zero => simp
  | tmul y a =>
    rw [Algebra.TensorProduct.map_tmul, Bk_tmul_eq_mul, Bk_tmul_eq_mul, map_mul, σ_a, AlgHom.id_apply]
    congr 1
    exact (coeffMap_galois_comm (xO E) g y)
  | add x y hx hy => simp only [map_add, hx, hy]
theorem Bk_zB_tmul_one (c : ℤ_[p]) : PeriodRingTensorMap E (zB p ℤ_[p] c ⊗ₜ 1) = zB p (OE E) c := by
  rw [Bk_tmul_eq_mul, map_one, map_one, mul_one]
  simp [zB, Mor.morphism_map_toBmax, Mor.morphism_map_ainf, mx]
theorem Bk_one_tmul_eq_rB (a : OE E) : PeriodRingTensorMap E (1 ⊗ₜ a) = rB p _ (aR p _ a) := by
  rw [Bk_tmul_eq_mul, map_one, one_mul]
theorem Bk_tmul_one_eq_mx (y : BmaxPlusWithCoefficients p ℤ_[p]) : PeriodRingTensorMap E (y ⊗ₜ 1) = (mx (xO E)).B y := by
  rw [Bk_tmul_eq_mul, map_one, map_one, mul_one]

end ArtinAllFieldsProofs.BmaxCoefficientTensor
