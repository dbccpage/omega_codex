import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Slope
import Gln.ArtinConjecture.AllFields.PadicFamilies.RefinedPairs.Characters.Lemmas
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TateSen.OneCharacter
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalTateDuality.Part01
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TateSen.Part02
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Characters.CrystallineAdmissible
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TriangularCrystalline.Tate
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Crystalline.ArtinianCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TypesByRanks

open PadicHodge Polynomial Matrix
noncomputable section
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace ArtinAllFieldsProofs.TriangularFamilyCrystalline
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {f n : ℕ}

theorem feqPos : @ArtinGalois.DeRhamFamilies.CrystallineExtensionPositiveWeights p _ :=
  ArtinGalois.DeRhamStatementsOfTateInputs.positiveWeightExtensionOfTateSen_holds (inpTateC p) (ArtinGalois.PadicHodgeTateDualityStatements.tateSenSemilinearTwistAllPrimes_holds p) (ArtinGalois.PadicHodgeTateDualityStatements.tateWeightUniqueAllPrimes_holds p)
    (ArtinGalois.PadicHodgeTateDualityStatements.fundamentalExactSeqAlgebraicAllPrimes_holds p) (ArtinGalois.PadicHodgeTateDualityStatements.fontaineRegularityCharactersAllPrimes_holds p)

theorem isExt_one (ho : IsOpen (H : Set (Γ p))) : ArtinSoluble.P.IsExt 1 H := by
  obtain ⟨d, -, hd⟩ := ArtinSoluble.P.exists_overHom p 1
  exact ⟨ho, fun g _ => (hd g 0).2 (Subsingleton.elim _ _)⟩

def Good (H : Subgroup (Γ p)) (f : ℕ) (χ : LRep p 1) (w : ℤ) (a : Qp p) : Prop :=
  Crys H χ ∧ (∀ γ, HasHT H χ γ {w}) ∧ EichlerShimuraIwahori.CyclotomicPeriodFrobenius.HasUnitPeriodEigenvalue H χ f a

theorem crys_mat {ρ : LRep p n} (ho : IsOpen (H : Set (Γ p)))
    (h : ArtinSoluble.P.IsCrys H (ArtinSoluble.P.ofMatrix fun g => (ρ g).val)) : Crys H ρ := by
  obtain ⟨τ, e, c⟩ := ArtinSoluble.Main.CrystallineBoundaryPoints.crys_basis h .id Function.injective_id (fun g _ v => rfl) (Pi.basisFun (Qp p) (Fin n))
  refine ((PadicHodge.local_admissibility_laws p).res n H H τ ρ 1 1 ho (fun g hg => by simpa using hg) fun g hg => Units.ext ?_).1 c
  simp only [inv_one, one_mul, mul_one]
  rw [e g hg, LinearMap.toMatrix_eq_toMatrix']
  exact (LinearMap.toMatrix'_toLin' _).symm

theorem isCrys_mat {ρ : LRep p n} (h : Crys H ρ) : ArtinSoluble.P.IsCrys H (ArtinSoluble.P.ofMatrix fun g => (ρ g).val) :=
  ⟨n, ρ, ⟨Pi.basisFun (Qp p) (Fin n), fun g _ => by
    rw [LinearMap.toMatrix_eq_toMatrix']; exact (LinearMap.toMatrix'_toLin' _).symm⟩, h⟩

theorem crys_step {ρ : LRep p (n + 1)} {σ : LRep p n} (hρ : IsRepL H ρ) (hσ : Crys H σ)
    (eσ : ∀ g ∈ H, (σ g).val = (ρ g).val.submatrix Fin.castSucc Fin.castSucc)
    (tri : ∀ g ∈ H, ∀ i j, j < i → (ρ g).val i j = 0) {χ : Fin (n + 1) → LRep p 1}
    (dia : ∀ g ∈ H, ∀ i, (ρ g).val i i = (χ i g).val 0 0)
    {w : Fin (n + 1) → ℤ} {a : Fin (n + 1) → Qp p} (good : ∀ i, Good H f (χ i) (w i) (a i))
    (hw : StrictMono w) (hn : ∀ i j, i < j → ‖a i‖ * ‖(p : Qp p)‖ ^ f ≠ ‖a j‖) : Crys H ρ := by
  classical
  have ho : IsOpen (H : Set (Γ p)) := hρ.1
  let μ : Γ p → (Qp p)ˣ := ArtinSoluble.P.Slope.chr (χ (Fin.last n))
  have hμc : ArtinSoluble.P.IsCrys H (ArtinSoluble.P.ofChar μ) := ArtinSoluble.P.Slope.isCrys (good _).1
  have hμ : ArtinSoluble.P.IsChar H μ := ArtinSoluble.P.Slope.isChar (good _).1.1
  have low : ∀ g ∈ H, ∀ j : Fin n, (ρ g).val (Fin.last n) j.castSucc = 0 := fun g hg j => tri g hg _ _ (Fin.castSucc_lt_last j)
  have ea : ∀ g ∈ H, (ρ g).val (Fin.last n) (Fin.last n) = (μ g : Qp p) := fun g hg => by
    rw [dia g hg, ← ArtinSoluble.P.Slope.val_chr]
  have m1 : μ 1 = 1 := by
    have := hμ.1 1 H.one_mem 1 H.one_mem
    rwa [mul_one, right_eq_mul] at this
  let b : Γ p → Qp p := fun g => (((μ g)⁻¹ : (Qp p)ˣ) : Qp p)
  let m : Γ p → Fin n → Qp p := fun g i => (ρ g).val i.castSucc (Fin.last n)
  let τ : Γ p → Module.End (Qp p) (Fin n → Qp p) := ArtinSoluble.P.ofMatrix fun g => b g • (σ g).val
  have τapp : ∀ g x, τ g x = b g • (σ g).val.mulVec x := fun g x => Matrix.smul_mulVec (b g) (σ g).val x
  have cb : ContinuousOn b H := by
    refine (hμ.2.inv₀ fun g _ => (μ g).ne_zero).congr fun g _ => ?_
    exact Units.val_inv_eq_inv_val _
  have co : ∀ {F : Γ p → Qp p}, ContinuousOn F H → ArtinGaloisProofs.CrystallineTensorDual.CoordinatewiseContinuousOn H F := fun {F} hF φ => by
    refine (hF.mul (continuousOn_const (c := φ 1))).congr fun g _ => ?_
    conv_lhs => rw [← mul_one (F g), ← smul_eq_mul, map_smul, smul_eq_mul]
    rfl
  have bm : ∀ x ∈ H, ∀ y ∈ H, b (x * y) = b x * b y := fun x hx y hy => by
    simp only [b, hμ.1 x hx y hy, mul_inv, Units.val_mul]
  have hτ : ArtinSoluble.P.IsRep H τ := by
    refine ArtinGaloisProofs.CrystallineTensorDual.rep_mat ?_ (fun x hx y hy => ?_) fun i j => co ?_
    · rw [PhiModuleTheory.T.SenMatrixLift.rep_one hσ.1, Units.val_one]; simp [b, m1]
    · rw [bm x hx y hy, hσ.1.2.1 x hx y hy, Units.val_mul, smul_mul_smul_comm]
    · exact cb.mul ((continuous_apply_apply i j).comp_continuousOn hσ.1.2.2)
  have hτc : ArtinSoluble.P.IsCrys H τ :=
    ArtinGaloisProofs.CrystallineTensorDual.crys_scale (μ := μ⁻¹) (ArtinGaloisProofs.CrystallineTensorDual.crys_char_inv hμc) (isCrys_mat hσ) fun g _ u => τapp g u
  let η : Fin n → Γ p → (Qp p)ˣ := fun i => ArtinSoluble.P.Slope.chr (χ i.castSucc) / μ
  have htri : ArtinGalois.DeRhamFamilies.Tri H τ η := by
    refine ⟨Pi.basisFun (Qp p) (Fin n), fun g hg => ?_⟩
    have e : LinearMap.toMatrix (Pi.basisFun (Qp p) (Fin n)) (Pi.basisFun (Qp p) (Fin n)) (τ g) = b g • (σ g).val := by
      rw [LinearMap.toMatrix_eq_toMatrix']; exact LinearMap.toMatrix'_toLin' _
    rw [e, eσ g hg]
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · show b g • (ρ g).val i.castSucc j.castSucc = 0
      rw [tri g hg i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij), smul_zero]
    · show b g • (ρ g).val i.castSucc i.castSucc = _
      rw [dia g hg, ← ArtinSoluble.P.Slope.val_chr, smul_eq_mul]
      simp [η, b, div_eq_inv_mul, Units.val_mul]
  have gen : ∀ i, ArtinSoluble.P.Generic H (ArtinSoluble.P.ofChar (η i)) := fun i => by_contra fun h =>
    hn _ _ (Fin.castSucc_lt_last i) (ArtinSoluble.P.Slope.norm_eq (good _).1.1 (good _).1.1 (good _).2.2 (good _).2.2 le_rfl ho h)
  have wts : ∀ (i : Fin (n + 1)) s, ArtinSoluble.P.wt (ArtinSoluble.P.Slope.chr (χ i)) s = ((-w i : ℤ) : Qp p) := fun i s => by
    rw [ArtinSoluble.P.weight_eq_neg_of_hodgeTateWeight ho (ArtinSoluble.P.Slope.isChar (good i).1.1) (fun g _ => (ArtinSoluble.P.Slope.val_chr g).symm) ((good i).2.1 s)]
    simp
  have hwt : ∀ i, ArtinGalois.DeRhamFamilies.WtAll (η i) (0 < ·) := fun i s => by
    have inv : ArtinSoluble.P.IsChar H μ⁻¹ := ⟨fun x hx y hy => by simp [hμ.1 x hx y hy, mul_comm], cb⟩
    refine ⟨w (Fin.last n) - w i.castSucc, sub_pos.2 (hw (Fin.castSucc_lt_last i)), ?_⟩
    rw [show η i = ArtinSoluble.P.Slope.chr (χ i.castSucc) * μ⁻¹ from div_eq_mul_inv _ _,
      ArtinSoluble.P.wt_mul ho (ArtinSoluble.P.Slope.isChar (good _).1.1) inv, ArtinSoluble.P.wt_inv ho hμ, wts, wts]
    push_cast; ring
  let c : Γ p → Fin n → Qp p := fun g => b g • m g
  have hc : c ∈ ArtinSoluble.P.Z1 H τ := by
    refine ⟨fun x hx y hy => funext fun i => ?_, fun φ => ?_⟩
    · have ab : (μ y : Qp p) * b y = 1 := Units.mul_inv _
      simp only [c, m, τapp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, eσ x hx,
        Matrix.submatrix_apply]
      rw [hρ.2.1 x hx y hy, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, ea y hy, bm x hx y hy]
      simp only [mul_left_comm _ (b y), ← Finset.mul_sum]
      linear_combination (b x * (ρ x).val i.castSucc (Fin.last n)) * ab
    · have e : ∀ g, φ (c g) = ∑ i, c g i * φ (Pi.single i 1) := fun g => by
        conv_lhs => rw [pi_eq_sum_univ' (c g)]
        simp [map_sum, map_smul]
      exact (continuousOn_finsetSum _ fun i _ =>
        (cb.mul ((continuous_apply_apply i.castSucc (Fin.last n)).comp_continuousOn hρ.2.2)).mul continuousOn_const).congr fun g _ => e g
  have hX := feqPos 1 H (Fin n → Qp p) τ n η Nat.one_pos (isExt_one ho) hτ htri hτc gen hwt c hc
  let J : (Fin n → Qp p) × Qp p →ₗ[Qp p] (Fin (n + 1) → Qp p) :=
    { toFun := fun z => Fin.snoc (α := fun _ => Qp p) z.1 z.2
      map_add' := fun z z' => funext fun i => Fin.lastCases (by simp) (by simp) i
      map_smul' := fun q z => funext fun i => Fin.lastCases (by simp) (by simp) i }
  have hJ : Function.Surjective J := fun v => ⟨(Fin.init v, v (Fin.last n)), Fin.snoc_init_self v⟩
  have hT : ArtinSoluble.P.IsCrys H (ArtinSoluble.P.ofMatrix fun g => b g • (ρ g).val) := by
    refine ArtinGaloisProofs.CrystallineTensorDual.crys_quot hX J hJ fun g hg z => funext fun i => ?_
    show Fin.snoc (α := fun _ => Qp p) (τ g z.1 + z.2 • c g) z.2 i =
      ((b g • (ρ g).val).mulVec (Fin.snoc (α := fun _ => Qp p) z.1 z.2)) i
    rw [τapp, Matrix.smul_mulVec]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, low g hg, zero_mul,
        Finset.sum_const_zero, zero_add, Fin.snoc_castSucc, ea g hg, smul_eq_mul]
      rw [← mul_assoc, show b g * (μ g : Qp p) = 1 from Units.inv_mul _, one_mul]
    · simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_castSucc, smul_eq_mul, c, m, eσ g hg, Matrix.submatrix_apply]
      ring
  refine crys_mat ho (ArtinGaloisProofs.CrystallineTensorDual.crys_scale (μ := μ) hμc hT fun g _ u => ?_)
  show (ρ g).val.mulVec u = (μ g : Qp p) • (b g • (ρ g).val).mulVec u
  rw [Matrix.smul_mulVec, smul_smul, show (μ g : Qp p) * b g = 1 from Units.mul_inv _, one_smul]

abbrev PeriodGaloisAction₂ (g : Γ p) : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p := coeffTensorMap (Qp p) (σB g)
abbrev PeriodFrobeniusPow (f : ℕ) : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p := EichlerShimuraIwahori.FrobeniusOnPeriodVectors.CoefficientLinearFrobenius p ^ f

theorem Ph_eq_self_of_Sg_fixed (ho : IsOpen (H : Set (Γ p))) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) {x : EichlerShimuraIwahori.BQ p} (h : ∀ g ∈ H, PeriodGaloisAction₂ g x = x) : PeriodFrobeniusPow f x = x := by
  rw [PeriodFrobeniusPow, AlgHom.coe_pow]; exact (EichlerShimuraIwahori.fixPhi p H f ho hf).1 x h

theorem charpoly_step {ρ : LRep p (n + 1)} {σ : LRep p n} {χ : LRep p 1} (ho : IsOpen (H : Set (Γ p))) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    (eσ : ∀ g ∈ H, (σ g).val = (ρ g).val.submatrix Fin.castSucc Fin.castSucc)
    (low : ∀ g ∈ H, ∀ j : Fin n, (ρ g).val (Fin.last n) j.castSucc = 0)
    (ea : ∀ g ∈ H, (ρ g).val (Fin.last n) (Fin.last n) = (χ g).val 0 0)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Qp p)} {B : Matrix (Fin n) (Fin n) (Qp p)} {a : Qp p}
    (hA : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) (hB : EichlerShimuraIwahori.HasFrobeniusMatrix H σ f B) (ha : EichlerShimuraIwahori.CyclotomicPeriodFrobenius.HasUnitPeriodEigenvalue H χ f a) : A.charpoly = B.charpoly * (X - C a) := by
  obtain ⟨W, hW, eW⟩ := hA
  obtain ⟨V, hV, eV⟩ := hB
  obtain ⟨u, hu, eu⟩ := ha
  rw [EichlerShimuraIwahori.PeriodMatrixDeterminant.matrix_map_frobenius_iterate] at eW eV
  replace eu : PeriodFrobeniusPow f u.1 = u.1 * algebraMap (Qp p) _ a := by rw [PeriodFrobeniusPow, AlgHom.coe_pow]; exact eu
  have hW' : ∀ g ∈ H, (ρ g).val.map (algebraMap _ _) * W.val.map (PeriodGaloisAction₂ g) = W.val := hW
  let T : Matrix (Fin (n + 1)) (Fin n) (EichlerShimuraIwahori.BQ p) := Matrix.of fun i j => Fin.lastCases 0 (fun k => V.val k j) i
  let Cc : Matrix (Fin (n + 1)) (Fin n) (EichlerShimuraIwahori.BQ p) := W⁻¹.val * T
  have WC : W.val * Cc = T := by rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have hT : ∀ g ∈ H, (ρ g).val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * (T.map (PeriodGaloisAction₂ g) : Matrix (Fin (n + 1)) (Fin n) (EichlerShimuraIwahori.BQ p)) = T := fun g hg => by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [T, low g hg]
    · have := congrFun (congrFun (hV g hg) k) j
      simp [PadicHodge.act, Matrix.mul_apply, eσ g hg] at this
      simp [T]
      exact this
  have hC : ∀ g ∈ H, Cc.map (PeriodGaloisAction₂ g) = Cc := fun g hg => by
    have e : W.val * Cc.map (PeriodGaloisAction₂ g) = W.val * Cc := by
      conv_lhs => rw [← hW' g hg]
      rw [Matrix.mul_assoc, ← EichlerShimuraIwahori.PeriodMatrixDeterminant.mm, WC, hT g hg]
    simpa [← Matrix.mul_assoc] using congrArg (W⁻¹.val * ·) e
  have hCf : Cc.map (PeriodFrobeniusPow f) = Cc := by
    ext i j; exact Ph_eq_self_of_Sg_fixed ho hf fun g hg => congrFun (congrFun (hC g hg) i) j
  have eT : T.map (PeriodFrobeniusPow f) = T * (B.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) : Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p)) := by
    ext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [T, Matrix.mul_apply]
    · simpa [T, Matrix.mul_apply] using congrFun (congrFun eV k) j
  let Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) (EichlerShimuraIwahori.BQ p) := W.val * A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * W⁻¹.val
  have e1 : Φ * T = T * (B.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) : Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p)) := by
    calc Φ * T = W.val.map (PeriodFrobeniusPow f) * Cc := by rw [eW, Matrix.mul_assoc]
      _ = W.val.map (PeriodFrobeniusPow f) * Cc.map (PeriodFrobeniusPow f) := by rw [hCf]
      _ = T.map (PeriodFrobeniusPow f) := by rw [← EichlerShimuraIwahori.PeriodMatrixDeterminant.mm, WC]
      _ = _ := eT
  have er : ∀ j, PeriodFrobeniusPow f (W.val (Fin.last n) j) = algebraMap (Qp p) _ a * W.val (Fin.last n) j := fun j => by
    have fx : PeriodFrobeniusPow f (u⁻¹.val * W.val (Fin.last n) j) = u⁻¹.val * W.val (Fin.last n) j := Ph_eq_self_of_Sg_fixed ho hf fun g hg => by
      have h1 := congrFun (congrFun (hW' g hg) (Fin.last n)) j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h1
      simp [low g hg, ea g hg, -Algebra.TensorProduct.algebraMap_apply] at h1
      have h2 : algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((χ g).val 0 0) * PeriodGaloisAction₂ g u.1 = u.1 := hu g hg
      have h3 : PeriodGaloisAction₂ g u.1 * PeriodGaloisAction₂ g u⁻¹.val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      have h4 : u.1 * u⁻¹.val = 1 := Units.mul_inv u
      rw [map_mul]
      linear_combination (-(PeriodGaloisAction₂ g u⁻¹.val * PeriodGaloisAction₂ g (W.val (Fin.last n) j))) * h4 - (u⁻¹.val * PeriodGaloisAction₂ g u⁻¹.val * PeriodGaloisAction₂ g (W.val (Fin.last n) j)) * h2 +
        (u⁻¹.val * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((χ g).val 0 0) * PeriodGaloisAction₂ g (W.val (Fin.last n) j)) * h3 + u⁻¹.val * h1
    have := congrArg (PeriodFrobeniusPow f) (show u.1 * (u⁻¹.val * W.val (Fin.last n) j) = W.val (Fin.last n) j from Units.mul_inv_cancel_left u _)
    rw [map_mul, eu, fx] at this
    rw [← this]
    linear_combination (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) a * W.val (Fin.last n) j) * Units.mul_inv u
  have e2 : ∀ j, Φ (Fin.last n) j = if j = Fin.last n then algebraMap (Qp p) _ a else 0 := fun j => by
    have : Φ (Fin.last n) j = ((algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) a • W.val) * W⁻¹.val) (Fin.last n) j := by
      simp only [Φ, ← eW]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.map_apply, er, Matrix.smul_apply, smul_eq_mul]
    rw [this, Matrix.smul_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.smul_apply, Matrix.one_apply]
    simp [eq_comm]
  let Pb := Φ.submatrix Fin.castSucc Fin.castSucc
  have e3 : Pb * V.val = V.val * B.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) := by
    ext i j
    have := congrFun (congrFun e1 i.castSucc) j
    simpa [Pb, T, Matrix.mul_apply, Fin.sum_univ_castSucc] using this
  have e4 : Pb.charpoly = (B.map (algebraMap _ (EichlerShimuraIwahori.BQ p))).charpoly := by
    rw [← Matrix.charpoly_units_conj V (B.map _), ← e3, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 V.isUnit), Matrix.mul_one]
  have e5 : Φ.charpoly = Pb.charpoly * (X - C (algebraMap (Qp p) _ a)) := by
    have e : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm Φ =
        Matrix.fromBlocks Pb (Matrix.of fun i _ => Φ i.castSucc (Fin.last n)) 0
          (Matrix.diagonal fun _ : Fin 1 => algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) a) := by
      ext (i | i) (j | j)
      · rfl
      · rw [j.eq_zero]; rfl
      · rw [i.eq_zero]; exact (e2 j.castSucc).trans (if_neg (Fin.castSucc_ne_last j))
      · rw [i.eq_zero, j.eq_zero]; exact (e2 (Fin.last n)).trans (if_pos rfl)
    rw [← Matrix.charpoly_reindex finSumFinEquiv.symm Φ, e, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_diagonal]
    simp
  have := EichlerShimuraIwahori.PeriodMatrixDeterminant.nt (p := p)
  refine Polynomial.map_injective _ (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)).injective ?_
  rw [← Matrix.charpoly_map, Polynomial.map_mul, ← Matrix.charpoly_map, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    ← e4, ← e5]
  simp only [Φ, Matrix.coe_units_inv]
  exact (Matrix.charpoly_units_conj W _).symm

theorem main : ∀ (n : ℕ) (ρ : LRep p n) (χ : Fin n → LRep p 1) (w : Fin n → ℤ) (a : Fin n → Qp p), EichlerShimuraIwahori.ResidueFieldDegreeDivides H f →
    IsRepL H ρ → (∀ g ∈ H, ∀ i j, j < i → (ρ g).val i j = 0) → (∀ g ∈ H, ∀ i, (ρ g).val i i = (χ i g).val 0 0) →
    (∀ i, Good H f (χ i) (w i) (a i)) → StrictMono w → (∀ i j, i < j → ‖a i‖ * ‖(p : Qp p)‖ ^ f ≠ ‖a j‖) →
    Crys H ρ ∧ (∀ γ, HasHT H ρ γ (Finset.univ.val.map w)) ∧
      ∀ A, EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A → A.charpoly = ∏ i, (X - C (a i)) := by
  intro n
  induction n with
  | zero =>
    intro ρ χ w a hf hρ _ _ _ _ _
    have e : ρ = 1 := funext fun g => Units.ext (Matrix.ext fun i => i.elim0)
    subst e
    refine ⟨((PadicHodge.local_admissibility_laws p).triv 0 H hρ.1).1, fun γ => ?_, fun A _ => ?_⟩
    · simpa using ((PadicHodge.local_admissibility_laws p).triv 0 H hρ.1).2 γ
    · simp [Matrix.charpoly, Matrix.det_isEmpty]
  | succ n ih =>
    intro ρ χ w a hf hρ tri dia good hw hn
    have low : ∀ g ∈ H, ∀ j : Fin n, (ρ g).val (Fin.last n) j.castSucc = 0 := fun g hg j => tri g hg _ _ (Fin.castSucc_lt_last j)
    obtain ⟨σ, rep, eσ⟩ := ArtinAllFields.SL.Loc.Ch.exists_rep hρ.1 (fun g => (ρ g).val.submatrix Fin.castSucc Fin.castSucc)
      (by rw [PhiModuleTheory.T.SenMatrixLift.rep_one hρ]; exact Matrix.submatrix_one _ (Fin.castSucc_injective _))
      (fun x hx y hy => by ext i j; simp [hρ.2.1 x hx y hy, Matrix.mul_apply, Fin.sum_univ_castSucc, low y hy])
      ((continuous_id.matrix_submatrix _ _).comp_continuousOn hρ.2.2)
    obtain ⟨cσ, tσ, pσ⟩ := ih σ (fun i => χ i.castSucc) (fun i => w i.castSucc) (fun i => a i.castSucc) hf rep
      (fun g hg i j h => by rw [eσ g hg]; exact tri g hg _ _ (Fin.castSucc_lt_castSucc_iff.2 h))
      (fun g hg i => by rw [eσ g hg]; exact dia g hg _) (fun i => good _) (fun i j h => hw (Fin.castSucc_lt_castSucc_iff.2 h))
      (fun i j h => hn _ _ (Fin.castSucc_lt_castSucc_iff.2 h))
    have cρ : Crys H ρ := crys_step hρ cσ eσ tri dia good hw hn
    refine ⟨cρ, fun γ => ?_, fun A hA => ?_⟩
    · obtain ⟨w', hw'⟩ := (((PhiModuleTheory.T.deRhamBasis_laws p).dR _ H ρ).1 ((PadicHodge.local_admissibility_laws p).cris_dR _ H ρ cρ)).2 γ
      have hb : PhiModuleTheory.T.Blk (n₁ := n) (n₂ := 1) H ρ σ (χ (Fin.last n)) := fun g hg => by
        refine ⟨fun i _ => (ρ g).val i.castSucc (Fin.last n), (Equiv.symm_apply_eq _).1 ?_⟩
        rw [eσ g hg]
        ext (i | i) (j | j)
        · rfl
        · rw [j.eq_zero]; rfl
        · rw [i.eq_zero]; exact low g hg j
        · rw [i.eq_zero, j.eq_zero]; exact dia g hg (Fin.last n)
      obtain ⟨w₁, w₂, h₁, h₂, e⟩ := (PhiModuleTheory.T.deRhamBasis_laws p).blk n 1 H ρ σ _ γ w' hρ hb hw'
      have e₁ := SemistableCompatibility.ConjugationStepCharacters.hodgeTateWeights_unique (((PhiModuleTheory.T.deRhamBasis_laws p).hb _ _ _ _ h₁).has rep) (tσ γ)
      have e₂ := SemistableCompatibility.ConjugationStepCharacters.hodgeTateWeights_unique (((PhiModuleTheory.T.deRhamBasis_laws p).hb _ _ _ _ h₂).has (good _).1.1) ((good _).2.1 γ)
      have := ((PhiModuleTheory.T.deRhamBasis_laws p).hb _ _ _ _ hw').has hρ
      rw [e, e₁, e₂] at this
      convert this using 1
      rw [Fin.univ_castSuccEmb]
      simp [Multiset.map_map, add_comm, Function.comp_def]
    · obtain ⟨B, hB⟩ := (EichlerShimuraIwahori.laws_holds p).ex _ _ _ f hf cσ
      rw [charpoly_step hρ.1 hf eσ low (fun g hg => dia g hg _) hA hB (good _).2.2, pσ B hB, Fin.prod_univ_castSucc]

end ArtinAllFieldsProofs.TriangularFamilyCrystalline
