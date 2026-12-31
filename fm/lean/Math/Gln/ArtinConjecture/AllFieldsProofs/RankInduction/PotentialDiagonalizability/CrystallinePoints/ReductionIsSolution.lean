import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.CrystallinePoints.CrystallineDatum
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerReduction.KummerInvariance
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerDescent.Integrality
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerDescent.FrobeniusDescent
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem reduction_isSolution (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) (hcl : ∀ z : Fl p, (∀ D : ℕ, ∃ s ∈ X.S, X.u ^ D ∣ z - s) → z ∈ X.S) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hn : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x)
    (hx : Exact (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) ((X.mat st h).map (algebraMap _ _)))
    (Y : GL (Fin n) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p)) (hY : Y.val.map (coeffTensorMap _ φW) = Y.val * (X.mat st h).map (coeffTensorMap _ ainfToWittTilt))
    (ρ : LRep p n) (ρV : Γ p → GL (Fin n) (OE E)) (hρV : ∀ g ∈ B.𝒦.fixingSubgroup, toL ρV g = ρ g)
    (hYg : (∀ g ∈ B.𝒦.fixingSubgroup, σF g B.x = B.x →
      (ρV g).val.map (algebraMap _ _) * Y.val.map (coeffTensorMap _ (σW g)) = Y.val)) (lρ : ResLiftQ B.𝒦 ρ) :
    (X.sf n st).Sol (X.red st h) := by
  classical
  have hn' : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := fun i a b => by rw [hX]; exact hn i a b
  refine ArtinAllFieldsProofs.KummerTowerFixesReductions.sol_of X st h hn' (fun ψ => Matrix.GeneralLinearGroup.map (wittTensorReduction ψ).toRingHom Y)
    (ArtinAllFieldsProofs.KummerTowerFixesReductions.hg_of X st h Y hY) ?_
  have inv : ∀ g ∈ B.𝒦.fixingSubgroup, σF g B.x = B.x → ∀ ψ : SpecialFibreComponents E,
      (Y.val.map (coeffTensorMap _ (σW g))).map (wittTensorReduction ψ) = Y.val.map (wittTensorReduction ψ) := fun g hg hx ψ =>
    ArtinAllFieldsProofs.KummerTowerFixesReductions.red_fix Y (ρV g) g (hYg g hg hx) (fun i j => by
      have e : (ρV g).val.map (OE E).val.toRingHom = (ρ g).val := congrArg Units.val (hρV g hg)
      rw [e]; exact lρ.2 g hg i j) ψ
  intro ψ i j
  have hfix : ∀ g ∈ B.𝒦.fixingSubgroup, σF g X.u = X.u → ∀ (ψ' : SpecialFibreComponents E) (a b : Fin n),
      ArtinAllFieldsProofs.FrobeniusIterationDescent.σC g ((Y.val.map (wittTensorReduction ψ')) a b) = (Y.val.map (wittTensorReduction ψ')) a b := fun g hg hu =>
    ArtinAllFieldsProofs.FrobeniusIterationDescent.ent_fix X Y g hg hu (inv g hg (by rw [← hX]; exact hu))
  have hun : BreuilKisin.Un B.𝒦 X.u := by rw [hX]; exact ArtinAllFieldsProofs.FrobeniusIterationDescent.base_x_tilt_uniformiser B
  obtain ⟨Np, hN⟩ := ArtinAllFieldsProofs.FrobeniusIterationDescent.int_pow X.u X.u0 X.u1 Y.val
  choose Z hZ using hN
  have algInj : Function.Injective (algebraMap (Fl p) (Cfl p)) := IsFractionRing.injective (Fl p) (Cfl p)
  have hu0 : algebraMap (Fl p) (Cfl p) (X.u ^ Np) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X.u0))
  have hZfix : ∀ (ψ' : SpecialFibreComponents E) (a b : Fin n), ∀ g ∈ B.𝒦.fixingSubgroup, σF g X.u = X.u →
      σF g (Z ψ' a b) = Z ψ' a b := by
    intro ψ' a b g hg hu
    apply algInj
    rw [← ArtinAllFieldsProofs.FrobeniusIterationDescent.σC_alg, hZ, map_mul, hfix g hg hu, ArtinAllFieldsProofs.FrobeniusIterationDescent.σC_alg, map_pow, hu]
  let Zm : SpecialFibreComponents E → Matrix (Fin n) (Fin n) (Fl p) := fun ψ' => Matrix.of (Z ψ')
  let A : SpecialFibreComponents E → Matrix (Fin n) (Fin n) (Fl p) := fun ψ' => (X.u ^ Np) ^ (p - 1) • (X.mat st h).map (red ψ')
  have hA : ∀ ψ' a b, A ψ' a b ∈ X.S := by
    intro ψ' a b
    have e := congrFun (congrFun (ArtinAllFieldsProofs.KummerTowerFixesReductions.mat_red X st h hn' ψ') a) b
    simp only [Matrix.map_apply] at e
    simp only [A, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [← e]
    exact mul_mem (pow_mem (pow_mem X.uS _) _) (SetLike.coe_mem _)
  have hgr : ∀ (ψ' : SpecialFibreComponents E) (a b : Fin n), (Y.val.map (wittTensorReduction (frobeniusInvComponent ψ'))) a b ^ p =
      ((Y.val.map (wittTensorReduction ψ')) * ((X.mat st h).map (red ψ')).map (algebraMap (Fl p) (Cfl p))) a b :=
    fun ψ' a b => ArtinAllFieldsProofs.KummerTowerFixesReductions.hg_of X st h Y hY ψ' a b
  have hpp : ∀ x : Cfl p, x ^ p = x * x ^ (p - 1) := fun x => by
    rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have hrel : ∀ ψ', (Zm (frobeniusInvComponent ψ')).map (frobenius (Fl p) p) = Zm ψ' * A ψ' := by
    intro ψ'
    ext a b
    apply algInj
    rw [Matrix.map_apply, frobenius_def, map_pow (algebraMap (Fl p) (Cfl p)) (Zm (frobeniusInvComponent ψ') a b) p]
    change (algebraMap (Fl p) (Cfl p) (Z (frobeniusInvComponent ψ') a b)) ^ p = _
    rw [hZ, mul_pow, hgr, Matrix.mul_apply, Matrix.mul_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ = algebraMap (Fl p) (Cfl p) (Z ψ' a l * ((X.u ^ Np) ^ (p - 1) * red ψ' (X.mat st h l b)))
    rw [map_mul, map_mul, hZ, map_pow (algebraMap (Fl p) (Cfl p)) (X.u ^ Np) (p - 1),
      hpp (algebraMap (Fl p) (Cfl p) (X.u ^ Np)), Matrix.map_apply, Matrix.map_apply]
    simp only [Matrix.map_apply]
    ring
  have hdetZ : ∀ ψ', (Zm ψ').det ≠ 0 := by
    intro ψ' e
    have e1 : (algebraMap (Fl p) (Cfl p)).mapMatrix (Zm ψ') =
        algebraMap (Fl p) (Cfl p) (X.u ^ Np) • Y.val.map (wittTensorReduction ψ') := by
      ext a b
      exact hZ ψ' a b
    have e2 := congrArg Matrix.det e1
    rw [← RingHom.map_det, e, map_zero, Matrix.det_smul] at e2
    have hY1 : IsUnit (Y.val.map (wittTensorReduction ψ')).det := by
      have e3 : (Y.val.map (wittTensorReduction ψ')).det = (wittTensorReduction ψ').toRingHom Y.val.det := by
        rw [RingHom.map_det]; rfl
      rw [e3]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 Y.isUnit).map _
    exact mul_ne_zero (pow_ne_zero _ hu0) hY1.ne_zero e2.symm
  have hA0 : ∀ ψ', (A ψ').det ≠ 0 := by
    intro ψ' e
    have e1 := congrArg Matrix.det (hrel ψ')
    rw [Matrix.det_mul, e, mul_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det, frobenius_def] at e1
    exact hdetZ (frobeniusInvComponent ψ') (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 e1)
  have hS : ∀ (ψ' : SpecialFibreComponents E) (a b : Fin n) (z : Fl p),
      algebraMap (Fl p) (Cfl p) z = algebraMap (Fl p) (Cfl p) (X.u ^ Np) * (Y.val.map (wittTensorReduction ψ')) a b →
        z ∈ X.S := by
    intro ψ' a b z hz
    have ez : z = Z ψ' a b := algInj (hz.trans (hZ ψ' a b).symm)
    rw [ez]
    apply hcl
    intro D
    exact ArtinAllFieldsProofs.FrobeniusIterationDescent.descent X ψ hun frobeniusInvComponent Zm A (fun j a b => hZfix j a b) hA hA0 hrel ψ' a b D
  obtain ⟨z, hz⟩ : ∃ z, algebraMap (Fl p) (Cfl p) z =
      algebraMap (Fl p) (Cfl p) (X.u ^ Np) * (Y.val.map (wittTensorReduction ψ)) i j := ⟨Z ψ i j, hZ ψ i j⟩
  refine ⟨algebraMap X.S (FractionRing X.S) ⟨z, hS ψ i j z hz⟩ /
    algebraMap X.S (FractionRing X.S) ⟨X.u ^ Np, pow_mem X.uS Np⟩, ?_⟩
  rw [map_div₀, ArtinAllFieldsProofs.KummerTowerFixesReductions.ι_alg, ArtinAllFieldsProofs.KummerTowerFixesReductions.ι_alg]
  change algebraMap (Fl p) (Cfl p) z / algebraMap (Fl p) (Cfl p) (X.u ^ Np) = (Y.val.map (wittTensorReduction ψ)) i j
  rw [hz, mul_div_cancel_left₀ _ hu0]
end ArtinAllFieldsProofs.PotentialDiagonalisability
