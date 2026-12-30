import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.RankTwoExtensions.CrystallineCharacters

set_option autoImplicit false

open PadicHodge Filter Topology Polynomial
open scoped TensorProduct Matrix

noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline

variable {p : ℕ} [Fact p.Prime]

def jj : ArtinSoluble.P.Cris.BcrisScalarExtension p →ₐ[Qp p] ArtinSoluble.P.BdRScalarExtension p := coeffTensorMap (Qp p) (ArtinSoluble.P.Cris.incl p)

theorem periodInclusion_injective : Function.Injective (jj (p := p)) := by
  haveI : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])
  haveI : Module.Flat ℤ_[p] (Qp p) := Module.Flat.trans ℤ_[p] ℚ_[p] (Qp p)
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := Qp p) (ArtinSoluble.P.Cris.incl p).toLinearMap ArtinSoluble.P.Cris.incl_injective

theorem jj_tmap_eq_ga_jj (g : Γ p) (x : ArtinSoluble.P.Cris.BcrisScalarExtension p) : jj (algClosureTensorMap (σB g) x) = ArtinSoluble.P.DeRhamPeriods₂.ga g (jj x) :=
  ArtinSoluble.P.Cris.cmap_tmap_comm (fun b => ArtinSoluble.P.Cris.incl_σ g b) x

theorem lift {x : ArtinSoluble.P.BdRScalarExtension p} (hx : x ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) :
    ∃ X : ArtinSoluble.P.Cris.BcrisScalarExtension p, algClosureTensorMap φB X = X ∧ jj X = x := by
  have h := ArtinSoluble.P.DeRhamPeriods₂.mem_ee_iff_mem_span_frobeniusInvariants.1 hx
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨d, hd, rfl⟩ := ArtinSoluble.P.Cris.mem_bcrisFrobeniusInvariants_iff.1 hy
    exact ⟨1 ⊗ₜ d, by rw [ArtinSoluble.P.Cris.tensorMap_tmul, hd], rfl⟩
  | zero => exact ⟨0, map_zero _, map_zero _⟩
  | add u v hu hv ihu ihv =>
    obtain ⟨U, hU, eU⟩ := ihu (ArtinSoluble.P.DeRhamPeriods₂.mem_ee_iff_mem_span_frobeniusInvariants.2 hu)
    obtain ⟨V, hV, eV⟩ := ihv (ArtinSoluble.P.DeRhamPeriods₂.mem_ee_iff_mem_span_frobeniusInvariants.2 hv)
    exact ⟨U + V, by rw [map_add, hU, hV], by rw [map_add, eU, eV]⟩
  | smul a u hu ihu =>
    obtain ⟨U, hU, eU⟩ := ihu (ArtinSoluble.P.DeRhamPeriods₂.mem_ee_iff_mem_span_frobeniusInvariants.2 hu)
    exact ⟨a • U, by rw [map_smul, hU], by rw [map_smul, eU]⟩

theorem alg_inj : Function.Injective (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) := fun a b h =>
  ArtinSoluble.P.DeRhamPeriods₂.al.injective (by simpa using congrArg (ArtinSoluble.P.DeRhamPeriods₂.cp 1) h)

variable {H : Subgroup (Γ p)} {η : Γ p → (Qp p)ˣ} {c : Γ p → Qp p} {b : ArtinSoluble.P.BdRScalarExtension p}
  {B B' : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p)} {R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)}

def ExtensionMatrixOfCocycle (η : Γ p → (Qp p)ˣ) (c : Γ p → Qp p) (g : Γ p) : Matrix (Fin 2) (Fin 2) (Qp p) := !![(η g : Qp p), c g; 0, 1]

def IsExtensionInPeriodBasis (H : Subgroup (Γ p)) (η : Γ p → (Qp p)ˣ) (c : Γ p → Qp p) (B : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p))
    (R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)) : Prop :=
  ∀ g ∈ H, (ExtensionMatrixOfCocycle η c g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * B.map (ArtinSoluble.P.DeRhamPeriods₂.ga g) =
    B * (R g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p))

theorem map_ga_map_algebraMap (g : Γ p) (A : Matrix (Fin 2) (Fin 2) (Qp p)) :
    (A.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p))).map (ArtinSoluble.P.DeRhamPeriods₂.ga g) = A.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) := by
  ext i j; simp

theorem R_eq (hBB : B * B' = 1) (hI : IsExtensionInPeriodBasis H η c B R) {g : Γ p} (hg : g ∈ H) :
    B' * (ExtensionMatrixOfCocycle η c g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * B.map (ArtinSoluble.P.DeRhamPeriods₂.ga g) =
      (R g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) := by
  rw [Matrix.mul_assoc, hI g hg, ← Matrix.mul_assoc, mul_eq_one_comm.1 hBB, Matrix.one_mul]

theorem R_dual (hBB : B * B' = 1) (hI : IsExtensionInPeriodBasis H η c B R) {g : Γ p} (hg : g ∈ H) :
    (R g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * B'.map (ArtinSoluble.P.DeRhamPeriods₂.ga g) =
      B' * (ExtensionMatrixOfCocycle η c g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) := by
  rw [← R_eq hBB hI hg, Matrix.mul_assoc, ← Matrix.map_mul, hBB,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

theorem R_mul (hBB : B * B' = 1) (hI : IsExtensionInPeriodBasis H η c B R) (hW : ∀ a ∈ H, ∀ d ∈ H, ExtensionMatrixOfCocycle η c (a * d) = ExtensionMatrixOfCocycle η c a * ExtensionMatrixOfCocycle η c d)
    {a d : Γ p} (ha : a ∈ H) (hd : d ∈ H) : R (a * d) = R a * R d := by
  apply Matrix.map_injective alg_inj
  beta_reduce
  rw [Matrix.map_mul, ← R_eq hBB hI (mul_mem ha hd), hW a ha d hd, Matrix.map_mul]
  have e : B.map (ArtinSoluble.P.DeRhamPeriods₂.ga (a * d)) = (B.map (ArtinSoluble.P.DeRhamPeriods₂.ga d)).map (ArtinSoluble.P.DeRhamPeriods₂.ga a) := by
    ext i j
    exact ArtinSoluble.P.DeRhamPeriods₂.component_ext fun s => by simp [mul_assoc]
  have e2 : (ExtensionMatrixOfCocycle η c d).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * (B.map (ArtinSoluble.P.DeRhamPeriods₂.ga d)).map (ArtinSoluble.P.DeRhamPeriods₂.ga a) =
      ((B * (R d).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)))).map (ArtinSoluble.P.DeRhamPeriods₂.ga a) := by
    rw [← hI d hd, Matrix.map_mul, map_ga_map_algebraMap]
  rw [e, Matrix.mul_assoc, Matrix.mul_assoc, e2, Matrix.map_mul, map_ga_map_algebraMap, ← R_eq hBB hI ha]
  simp only [Matrix.mul_assoc]

theorem R_det (hBB : B * B' = 1) (hI : IsExtensionInPeriodBasis H η c B R) {g : Γ p} (hg : g ∈ H) : (R g).det ≠ 0 := by
  intro h
  have u : IsUnit ((R g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p))).det := by
    rw [← R_eq hBB hI hg, Matrix.det_mul, Matrix.det_mul]
    refine (IsUnit.mul ?_ ?_).mul ?_
    · exact IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, mul_eq_one_comm.1 hBB, Matrix.det_one])
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (IsUnit.mk0 _ (by simp [ExtensionMatrixOfCocycle, Matrix.det_fin_two])).map _
    · exact IsUnit.of_mul_eq_one ((B'.map (ArtinSoluble.P.DeRhamPeriods₂.ga g)).det) (by
        rw [← Matrix.det_mul, ← Matrix.map_mul, hBB, Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one])
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero] at u
  have : Nontrivial (ArtinSoluble.P.BdRScalarExtension p) := alg_inj.nontrivial
  exact not_isUnit_zero u

theorem exists_crystalline_rank_two_extension (ho : IsOpen (H : Set (Γ p))) {r : Qp p} (hη : IsCrystallineCharacterWithRoot H η r) (he : ArtinSoluble.P.DeRhamPeriods₂.IsBeCoboundary H η b c)
    (hB : ∀ i j, B i j ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) (hB' : ∀ i j, B' i j ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) (hBB : B * B' = 1) (hI : IsExtensionInPeriodBasis H η c B R) :
    ∃ ρ : LRep p 2, (∀ g ∈ H, (ρ g).val = R g) ∧ Crys H ρ ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H ρ 2 !![r, 0; 0, 1] := by
  classical
  have hχ := isChar_of hη.1.1
  have hz := ArtinSoluble.P.DeRhamPeriods₂.IsBeCoboundary.z1 he ho hχ
  have hW : ∀ a ∈ H, ∀ d ∈ H, ExtensionMatrixOfCocycle η c (a * d) = ExtensionMatrixOfCocycle η c a * ExtensionMatrixOfCocycle η c d := fun a ha d hd => by
    have e := (ArtinSoluble.P.DeRhamPeriods₂.mem_cocycles_ofChar_iff.1 hz).1 a ha d hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ExtensionMatrixOfCocycle, hχ.1 a ha d hd, e, add_comm]
  refine ⟨fun g => if hg : g ∈ H then Matrix.GeneralLinearGroup.mkOfDetNeZero (R g) (R_det hBB hI hg) else 1, ?_⟩
  set ρ : LRep p 2 := fun g => if hg : g ∈ H then Matrix.GeneralLinearGroup.mkOfDetNeZero (R g) (R_det hBB hI hg) else 1 with hρ
  have val : ∀ g ∈ H, (ρ g).val = R g := fun g hg => by rw [hρ]; simp only [dif_pos hg]; rfl
  have hrep : IsRepL H ρ := by
    refine ⟨ho, fun a ha d hd => Units.ext (by rw [Units.val_mul, val a ha, val d hd, val _ (mul_mem ha hd), R_mul hBB hI hW ha hd]), ?_⟩
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    refine ContinuousOn.congr ?_ (fun g hg => by rw [val g hg])
    refine (AddMonoidHomClass.isometry_of_norm ArtinSoluble.P.toPadicComplex₂ ArtinSoluble.P.norm_toCp_eq).comp_continuousOn_iff.1 ?_
    refine (((ArtinSoluble.P.DeRhamPeriods₂.DeRhamContinuousOn.const (ArtinSoluble.P.DeRhamPeriods₂.cp 1 (B' i 0))).mul
        (((ArtinSoluble.P.DeRhamPeriods₂.DeRhamContinuousOn.of (ArtinSoluble.P.DeRhamPeriods₂.continuousOnInFiniteExtension_char ho hχ)).mul (ArtinSoluble.P.DeRhamPeriods₂.cts_component_mul _ 1 (B 0 j))).add
          ((ArtinSoluble.P.DeRhamPeriods₂.DeRhamContinuousOn.of (ArtinSoluble.P.DeRhamPeriods₂.continuousOnInFiniteExtension_cocycle ho hχ hz)).mul (ArtinSoluble.P.DeRhamPeriods₂.cts_component_mul _ 1 (B 1 j))))).add
        ((ArtinSoluble.P.DeRhamPeriods₂.DeRhamContinuousOn.const (ArtinSoluble.P.DeRhamPeriods₂.cp 1 (B' i 1))).mul (ArtinSoluble.P.DeRhamPeriods₂.cts_component_mul _ 1 (B 1 j)))).lead (n := 0) fun g hg => ?_
    have e := congrArg (ArtinSoluble.P.DeRhamPeriods₂.cp 1) (congrFun (congrFun (R_eq hBB hI hg) i) j)
    simp [Matrix.mul_apply, Fin.sum_univ_two, ExtensionMatrixOfCocycle] at e
    have e2 := ArtinSoluble.P.DeRhamPeriods₂.leadingTerm_zero_al (R g i j)
    convert e2 using 1
    all_goals first | rfl | (rw [← e]; simp only [one_mul]; ring)
  obtain ⟨bb, hbφ, hbj⟩ := lift he.mem
  choose C hCφ hCj using fun i j => lift (hB i j)
  choose C' hC'φ hC'j using fun i j => lift (hB' i j)
  obtain ⟨V, hV, hVf⟩ := hη.2
  let P := V.val 0 0
  let P' := (V⁻¹).val 0 0
  have hPP : P * P' = 1 := by
    have := congrFun (congrFun V.mul_inv 0) 0
    rwa [PeriodModule.PeriodDataCongruence.matrix_fin_one_mul_apply₃] at this
  have hPσ : ∀ g ∈ H, algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (η g) * algClosureTensorMap (σB g) P = P := fun g hg => by
    have e := congrFun (congrFun (hV g hg) 0) 0
    simpa only [act, PeriodModule.PeriodDataCongruence.matrix_fin_one_mul_apply₃, Matrix.map_apply, PeriodModule.PeriodDataCongruence.ch1_val] using e
  have hPf : (coeffTensorMap (Qp p) φB)^[2] P = P * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) r := by
    have e := congrFun (congrFun hVf 0) 0
    simpa only [PeriodModule.PeriodDataCongruence.matrix_fin_one_mul_apply₃, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq] using e
  have hbσ : ∀ g ∈ H, algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (η g) * algClosureTensorMap (σB g) bb - bb = algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (c g) := fun g hg => by
    apply periodInclusion_injective
    refine Eq.trans ?_ (AlgHom.commutes jj (c g)).symm
    rw [map_sub, map_mul, AlgHom.commutes, jj_tmap_eq_ga_jj, hbj]
    exact ArtinSoluble.P.DeRhamPeriods₂.component_ext fun s => by simp [he.eq g hg s]
  let Cm : Matrix (Fin 2) (Fin 2) (EichlerShimuraIwahori.BQ p) := Matrix.of C
  let C'm : Matrix (Fin 2) (Fin 2) (EichlerShimuraIwahori.BQ p) := Matrix.of C'
  have hCC : C'm * Cm = 1 := by
    apply Matrix.map_injective (f := jj) periodInclusion_injective
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), show Cm.map jj = B from Matrix.ext hCj,
      show C'm.map jj = B' from Matrix.ext hC'j, mul_eq_one_comm.1 hBB]
  let X : Matrix (Fin 2) (Fin 2) (EichlerShimuraIwahori.BQ p) := !![P, -bb; 0, 1]
  let X' : Matrix (Fin 2) (Fin 2) (EichlerShimuraIwahori.BQ p) := !![P', P' * bb; 0, 1]
  have hXX : X * X' = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, X', hPP, ← mul_assoc]
  have hinv : (C'm * X) * (X' * Cm) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, hXX, Matrix.one_mul, hCC]
  let Wr : GL (Fin 2) (EichlerShimuraIwahori.BQ p) := ⟨C'm * X, X' * Cm, hinv, mul_eq_one_comm.1 hinv⟩
  have hfix : ∀ g ∈ H, act σB ρ g Wr.val = Wr.val := fun g hg => by
    have e1 : (R g).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * C'm.map (algClosureTensorMap (σB g)) = C'm * (ExtensionMatrixOfCocycle η c g).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) := by
      apply Matrix.map_injective (f := jj) periodInclusion_injective
      beta_reduce
      rw [Matrix.map_mul, Matrix.map_mul, show C'm.map jj = B' from Matrix.ext hC'j]
      convert R_dual hBB hI hg using 2
      · ext i j; exact AlgHom.commutes jj _
      · ext i j; show jj (algClosureTensorMap (σB g) (C' i j)) = _; rw [jj_tmap_eq_ga_jj, hC'j]; rfl
      · ext i j; exact AlgHom.commutes jj _
    have e2 : (ExtensionMatrixOfCocycle η c g).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * X.map (algClosureTensorMap (σB g)) = X := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ExtensionMatrixOfCocycle, X, Matrix.mul_apply, Fin.sum_univ_two, -Algebra.TensorProduct.algebraMap_apply]
      all_goals first | exact hPσ g hg | linear_combination -(hbσ g hg)
    show (ρ g).val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * (C'm * X).map (algClosureTensorMap (σB g)) = C'm * X
    rw [val g hg, Matrix.map_mul, ← Matrix.mul_assoc, e1, Matrix.mul_assoc, e2]
  refine ⟨val, ⟨hrep, Wr, hfix⟩, Wr, hfix, ?_⟩
  have hf1 : ∀ x : EichlerShimuraIwahori.BQ p, algClosureTensorMap φB x = x → (coeffTensorMap (Qp p) φB)^[2] x = x := fun x hx =>
    Function.iterate_fixed (f := coeffTensorMap (Qp p) φB) hx 2
  have hm : ∀ M : Matrix (Fin 2) (Fin 2) (EichlerShimuraIwahori.BQ p), M.map (coeffTensorMap (Qp p) φB)^[2] = (M.map (coeffTensorMap (Qp p) φB)).map (coeffTensorMap (Qp p) φB) :=
    fun M => rfl
  show (C'm * X).map (coeffTensorMap (Qp p) φB)^[2] = C'm * X * (!![r, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (Qp p)).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))
  have eC : C'm.map (coeffTensorMap (Qp p) φB)^[2] = C'm := Matrix.ext fun i j => hf1 _ (hC'φ i j)
  have eX : X.map (coeffTensorMap (Qp p) φB)^[2] = X * (!![r, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (Qp p)).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, hPf, hf1 bb hbφ, Matrix.mul_apply, Fin.sum_univ_two, Function.iterate_fixed, ← Algebra.TensorProduct.one_def, -Function.iterate_succ]
  rw [hm, Matrix.map_mul, Matrix.map_mul, ← hm, ← hm, eC, eX, Matrix.mul_assoc]

def IK (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : ArtinSoluble.P.BdRScalarExtension p) : Prop :=
  x ∈ Submodule.span ℤ_[p] {y : ArtinSoluble.P.BdRScalarExtension p | ∃ (a : Qp p) (b : BdR p), a ∈ K ∧ y = a ⊗ₜ b}

theorem coef {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (hBB : B * B' = 1) (hI : IsExtensionInPeriodBasis H η c B R)
    (hK : ∀ i j, IK K (B i j)) (hη : ∀ g ∈ H, (η g : Qp p) ∈ K) (hc : ∀ g ∈ H, c g ∈ K) :
    ∀ g ∈ H, ∀ i j, R g i j ∈ K := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K (Qp p)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K (Qp p)).injective)
  let L : Qp p →ₗ[ℤ_[p]] Qp p :=
    { toFun := fun x => (π x : Qp p)
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun z x => by
        have h1 : (z : ℤ_[p]) • x = (algebraMap ℚ_[p] K (z : ℚ_[p])) • x := by
          rw [Algebra.smul_def, Algebra.smul_def]; rfl
        rw [h1, map_smul, RingHom.id_apply, Algebra.smul_def (R := ℤ_[p])]; rfl }
  have hL : ∀ (a x : Qp p), a ∈ K → L (a * x) = a * L x := fun a x ha => by
    show ((π (a * x) : K) : Qp p) = a * (π x : Qp p)
    rw [show a * x = (⟨a, ha⟩ : K) • x from rfl, map_smul]; rfl
  have hL1 : L 1 = 1 := by
    have := congrArg (fun f : K →ₗ[K] K => ((f 1 : K) : Qp p)) hπ
    simpa [L] using this
  let Q : ArtinSoluble.P.BdRScalarExtension p →ₗ[ℤ_[p]] ArtinSoluble.P.BdRScalarExtension p := TensorProduct.map L LinearMap.id
  have hQm : ∀ x y, IK K x → Q (x * y) = x * Q y := fun x y hx => by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, d, ha, rfl⟩ := hz
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a' d' => simp [Q, Algebra.TensorProduct.tmul_mul_tmul, hL a a' ha]
      | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add, mul_add]
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul, map_add, hu, hv, add_mul]
    | smul z u _ hu => rw [smul_mul_assoc, map_smul, hu, smul_mul_assoc]
  have hQa : ∀ a, Q (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) a) = algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) (L a) := fun a => by
    simp [Q, Algebra.TensorProduct.algebraMap_apply]
  have hQ1 : ∀ x, IK K x → Q x = x := fun x hx => by
    have := hQm x 1 hx
    rwa [mul_one, ← map_one (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)), hQa, hL1, map_one, mul_one] at this
  have hga : ∀ g x, IK K x → IK K (ArtinSoluble.P.DeRhamPeriods₂.ga g x) := fun g x hx => by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, d, ha, rfl⟩ := hz
      exact Submodule.subset_span ⟨a, σD g d, ha, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul z u _ hu => rw [AlgHom.map_smul_of_tower]; exact Submodule.smul_mem _ z hu
  have hsc : ∀ a x, a ∈ K → IK K x → IK K (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) a * x) := fun a x ha hx => by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a', d, ha', rfl⟩ := hz
      exact Submodule.subset_span ⟨a * a', d, mul_mem ha ha', by simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul z u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ z hu
  intro g hg
  have hE : ∀ i j, IK K (((ExtensionMatrixOfCocycle η c g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * B.map (ArtinSoluble.P.DeRhamPeriods₂.ga g)) i j) := fun i j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    refine add_mem (hsc _ _ ?_ (hga _ _ (hK _ _))) (hsc _ _ ?_ (hga _ _ (hK _ _))) <;> fin_cases i <;>
      simp [ExtensionMatrixOfCocycle, hη g hg, hc g hg]
  have e : B * ((R g).map L).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) = B * (R g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) := by
    ext i j
    conv_rhs => rw [← hI g hg, ← hQ1 _ (hE i j), hI g hg]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, map_add, hQm _ _ (hK _ _), hQa]
  have e2 := congrArg (B' * ·) e
  simp only [← Matrix.mul_assoc, mul_eq_one_comm.1 hBB, Matrix.one_mul] at e2
  intro i j
  rw [← congrFun (congrFun (Matrix.map_injective alg_inj e2) i) j]
  exact (π _).2

end ArtinAllFieldsProofs.UnramifiedQuadraticCrystalline
